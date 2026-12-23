/-
The propagators of an alternating sum spliced from outer forms and blends of the members.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.MemberBlend
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.MemberLocality
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Splice

/-!
# Splicing over the members

On every manifold of an alternating sum an outer form, given at the pairs not in one small new
solid torus, and for each surgered member a form at the pairs of its piece make a propagator.  If
the outer forms extend forms of the manifold local in the members and the blends come from the
members alone, the propagators are carried into each other by the identifications of the pieces.

## Main results

* `Manifold3.KKT.GluedFamily.exists_splice`: the propagator.
* `Manifold3.KKT.GluedFamily.form_change_of_splice`: the locality.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev I₂ : ModelWithCorners ℝ (𝔼 × 𝔼) (ModelProd 𝔼 𝔼) := (𝓡 3).prod (𝓡 3)

namespace GluedFamily

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {O : Fin k → Set M.carrier}
  (P : GluedFamily κ O)

/-- The pieces are disjoint. -/
theorem eq_of_mem_piece {s : Finset (Fin k)} {o o' : Option (Fin k)} {x : (P.manifold s).carrier}
    (hx : x ∈ P.piece s o) (hx' : x ∈ P.piece s o') : o = o' := by
  rcases o with _ | i <;> rcases o' with _ | j
  · rfl
  · exact absurd (mem_iUnion.2 ⟨j, hx'⟩) hx
  · exact absurd (mem_iUnion.2 ⟨i, hx⟩) hx'
  · by_contra hne
    exact Set.disjoint_left.1
      ((P.gluing s).disjoint_piece (P.disjoint_nbhd fun e => hne (congrArg some e))) hx hx'

/-- The image of a point outside all neighbourhoods is in no piece of a member. -/
theorem map_notMem_piece {p : M.carrier} (hp : ∀ i, p ∉ O i) (s : Finset (Fin k)) (i : Fin k) :
    (P.gluing s).map p ∉ P.piece s (some i) := fun h => by
  have := P.eq_of_mem_piece h (P.mem_piece_none.2 ⟨p, hp, rfl⟩ : _ ∈ P.piece s none)
  cases this

/-- The identifications of the piece of a member compose. -/
theorem change_change {s t u : Finset (Fin k)} {i : Fin k} (h : SameState (some i) s t)
    (h' : SameState (some i) t u) (h'' : SameState (some i) s u) {x : (P.manifold s).carrier}
    (hx : x ∈ P.piece s (some i)) :
    P.change t u (some i) h' (P.change s t (some i) h x) = P.change s u (some i) h'' x := by
  show (P.gluing t).transfer (P.gluing u) ((P.gluing s).transfer (P.gluing t) x) =
    (P.gluing s).transfer (P.gluing u) x
  rcases hx with ⟨z, hz, rfl⟩ | ⟨c, hc, hcO, θ, rfl⟩
  · rw [(P.gluing s).transfer_map (P.gluing t) hz.2,
      (P.gluing t).transfer_map (P.gluing u) (ParallelGluing.notMem_coresOn_of_disjoint
        (P.disjoint_coresOn h) hz.1 hz.2), (P.gluing s).transfer_map (P.gluing u) hz.2]
  · have hct := ParallelGluing.mem_of_subset_of_disjoint (P.disjoint_coresOn h) hc hcO
    have hcu := ParallelGluing.mem_of_subset_of_disjoint (P.disjoint_coresOn h') hct hcO
    rw [(P.gluing s).transfer_core (P.gluing t) hc hct,
      (P.gluing t).transfer_core (P.gluing u) hct hcu,
      (P.gluing s).transfer_core (P.gluing u) hc hcu]

include P in
/-- A point outside all neighbourhoods is off the cores. -/
theorem notMem_coresOn {p : M.carrier} (hp : ∀ i, p ∉ O i) (s : Finset (Fin k)) :
    p ∉ coresOn (memberTubes κ) (memberSet S s) := fun h => by
  obtain ⟨c, -, t, rfl⟩ := mem_coresOn.1 h
  exact hp c.1 (P.support_subset _ (P.tube_mem c t 0 (by simp)))

/-- A point of a new unit solid torus is the image of no finite point outside the supports. -/
theorem tube_ne_map {p : M.carrier} (hp : ∀ i, p ∉ P.support i) {s : Finset (Fin k)}
    {c : memberCores S} (hc : c ∈ memberSet S s) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (P.gluing s).tube c (t, w) ≠ (P.gluing s).map p := by
  intro hq
  have hpc : p ∉ coresOn (memberTubes κ) (memberSet S s) := fun h0 => by
    obtain ⟨c', -, t', ht'⟩ := mem_coresOn.1 h0
    exact hp c'.1 (ht' ▸ P.tube_mem c' t' 0 (by simp))
  rcases eq_or_ne w 0 with rfl | hw0
  · exact (P.gluing s).tube_notMem c hc t (hq ▸ mem_image_of_mem _ hpc)
  · obtain ⟨u, θ, -, -, hu, hnm, he⟩ := (P.gluing s).exists_old_eq hc t hw0
    refine hp c.1 ((P.gluing s).injOn_map hnm hpc (he.symm.trans hq) ▸ P.tube_mem c θ _ ?_)
    rw [Complex.norm_exp]
    simpa [hu, Real.exp_log (norm_pos_iff.2 hw0)] using hw

/-- A point outside the open new solid tori of radius a half is the image of a point outside the
old ones. -/
theorem exists_map_eq_of_far {s : Finset (Fin k)} {x : (P.manifold s).carrier}
    (hx : ∀ c ∈ memberSet S s, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → (P.gluing s).tube c (t, w) ≠ x) :
    ∃ x₀, x₀ ∉ coresOn (memberTubes κ) (memberSet S s) ∧ (P.gluing s).map x₀ = x ∧
      ∀ c ∈ memberSet S s, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 / 2 → memberTubes κ c (t, z) ≠ x₀ := by
  rcases (P.gluing s).cover x with ⟨x₀, hx₀, rfl⟩ | ⟨c, hc, t, rfl⟩
  · refine ⟨x₀, hx₀, rfl, fun c hc t z hz e0 => ?_⟩
    have hz0 : z ≠ 0 := fun h0 => hx₀ (mem_coresOn.2 ⟨c, hc, t, by rw [← e0, h0]⟩)
    obtain ⟨⟨t', w⟩, hw, hq⟩ := (P.gluing s).map_mem_closedTorus hc t hz0 (le_refl ‖z‖)
    exact hx c hc t' w (lt_of_le_of_lt hw hz) (e0 ▸ hq)
  · exact absurd rfl (hx c hc t 0 (by norm_num))

/-- A small new solid torus lies in the blended region of its member. -/
theorem closedTorus_subset_blendRegion {s : Finset (Fin k)} {c : memberCores S} {ρ : ℝ}
    (hρ : ρ ≤ 19 / 20) : (P.gluing s).closedTorus c ρ ⊆ P.blendRegion s c.1 := by
  rintro _ ⟨q, hq, rfl⟩
  exact mem_iUnion₂.2
    ⟨c, mem_memberSet.2 (Finset.mem_singleton_self _), q, le_trans hq hρ, rfl⟩

variable {e : 𝔼 → M.carrier} {r : ℝ} {ρ : ℝ}

/-- The finite pairs not in one blended region are separated. -/
theorem mem_separatedPairs (hρ : ρ ≤ 1 / 4) {s : Finset (Fin k)}
    {q : (P.manifold s).carrier × (P.manifold s).carrier}
    (hq : q ∈ finitePairs ((P.gluing s).map ∘ e))
    (hV : ∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i) :
    q ∈ (P.gluing s).separatedPairs (e 0) ρ :=
  ⟨hq.1, hq.2.1, hq.2.2, fun c hc hcq => hV c.1 (mem_memberSet.1 hc)
    ⟨P.closedTorus_subset_blendRegion (by linarith) hcq.1,
      P.closedTorus_subset_blendRegion (by linarith) hcq.2⟩⟩

/-- A map which at the images of the points inverts the carried turned framing inverts the
framing of the subfamily outside the solid tori of radius a half. -/
theorem mfderiv_diag_of_far {U : Fin k → Set M.carrier}
    {τ : (p : M.carrier) → 𝔼 ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (D : MemberTurns κ U τ)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {s : Finset (Fin k)}
    {F : (P.manifold s).carrier × (P.manifold s).carrier → 𝔼}
    (hF : ∀ x ∈ finiteComplement (memberTubes κ) (memberSet S s) (e 0), ∀ v : 𝔼,
      mfderiv (𝓡 3) 𝓘(ℝ, 𝔼) (fun y => F ((P.gluing s).map x, y)) ((P.gluing s).map x)
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map x (turnFraming τ (D.product s) x v)) = v)
    {x : (P.manifold s).carrier} (hx0 : x ≠ (P.gluing s).map (e 0))
    (hx : ∀ c ∈ memberSet S s, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → (P.gluing s).tube c (t, w) ≠ x)
    (v : 𝔼) :
    mfderiv (𝓡 3) 𝓘(ℝ, 𝔼) (fun y => F (x, y)) x (D.framing (P.gluing s) x v) = v := by
  obtain ⟨x₀, hx₀, rfl, hfar⟩ := P.exists_map_eq_of_far hx
  rw [D.framing_map_turned (P.gluing s) hU hx₀ hfar v]
  exact hF x₀ (fun hc => hc.elim hx₀ fun hc => hx0 (congrArg _ (mem_singleton_iff.1 hc))) v

/-- A point in no piece of a surgered member is outside the solid tori of radius a half. -/
theorem tube_ne_of_notMem_piece {s : Finset (Fin k)} {x : (P.manifold s).carrier}
    (hxP : ∀ i ∈ s, x ∉ P.piece s (some i)) :
    ∀ c ∈ memberSet S s, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → (P.gluing s).tube c (t, w) ≠ x :=
  fun c hc t w hw hq => hxP c.1 (mem_memberSet.1 hc)
    (P.blendRegion_subset_piece (mem_memberSet.1 hc)
      (P.closedTorus_subset_blendRegion (by norm_num : (1 : ℝ) / 2 ≤ 19 / 20)
        ⟨(t, w), hw.le, hq⟩))

/-- **The spliced propagator** of a subfamily. -/
theorem exists_splice {s : Finset (Fin k)}
    {σ : (y : (P.manifold s).carrier) → 𝔼 ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hstd : IsStandardAtInfinity (P.manifold s).orientation ((P.gluing s).map ∘ e) r σ)
    (he0 : ∀ i, e 0 ∉ O i) (heK : ∀ i w, e w ∉ P.support i) (hρ : ρ ≤ 1 / 4)
    {θ : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothFormOn I₂ ((P.gluing s).separatedPairs (e 0) ρ) θ)
    (hθd : ∀ q ∈ (P.gluing s).separatedPairs (e 0) ρ, extDeriv I₂ θ q = 0)
    (hθs : ∀ q ∈ (P.gluing s).separatedPairs (e 0) ρ, pullback I₂ I₂ Prod.swap θ q = -θ q)
    {Dir : (P.manifold s).carrier × (P.manifold s).carrier → 𝔼}
    (hDs : ∀ q, Dir q.swap = -Dir q)
    (hDend : ∀ x y, x ∈ ((P.gluing s).map ∘ e) '' Metric.ball 0 (r / 16) ∨
        y ∈ ((P.gluing s).map ∘ e) '' Metric.ball 0 (r / 16) →
      Dir (x, y) = invertedEndField ((P.gluing s).map ∘ e) r y -
        invertedEndField ((P.gluing s).map ∘ e) r x)
    (hDd : ∀ x, x ≠ (P.gluing s).map (e 0) → (∀ i ∈ s, x ∉ P.piece s (some i)) → ∀ v : 𝔼,
      mfderiv (𝓡 3) 𝓘(ℝ, 𝔼) (fun y => Dir (x, y)) x (σ x v) = v)
    (hDdec : ∀ q : (P.manifold s).carrier × (P.manifold s).carrier,
      q.1 = q.2 ∨ q.1 = (P.gluing s).map (e 0) ∨ q.2 = (P.gluing s).map (e 0) →
      (q.1 = q.2 → ∀ c ∈ memberSet S s, q.1 ∉ (P.gluing s).closedTorus c (2 * ρ)) →
      ∃ (W : Set ((P.manifold s).carrier × (P.manifold s).carrier))
        (β' : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
          TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ q ∈ W ∧ IsSmoothFormOn I₂ W β' ∧
        (∀ z ∈ W, z.1 ≠ (P.gluing s).map (e 0) → z.2 ≠ (P.gluing s).map (e 0) →
          ContMDiffAt I₂ 𝓘(ℝ, 𝔼) ∞ Dir z) ∧
        (∀ z ∈ W, z ∈ finitePairs ((P.gluing s).map ∘ e) →
          z ∈ (P.gluing s).separatedPairs (e 0) ρ ∧ θ z = directionAngle I₂ Dir z + β' z) ∧
        (∀ y, ((P.gluing s).map (e 0), y) ∈ W →
          pullback (𝓡 3) I₂ (fun y => ((P.gluing s).map (e 0), y)) β' y = 0) ∧
        (∀ x, (x, (P.gluing s).map (e 0)) ∈ W →
          pullback (𝓡 3) I₂ (fun x => (x, (P.gluing s).map (e 0))) β' x = 0) ∧
        ∀ x, (x, x) ∈ W → pullback (𝓡 3) I₂ (fun x => (x, x)) β' x = 0)
    {ν : s → (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {D' : s → (P.manifold s).carrier × (P.manifold s).carrier → 𝔼}
    (hν : ∀ i : s, IsSmoothFormOn I₂
      (P.piece s (some i.1) ×ˢ P.piece s (some i.1) \ {q | q.1 = q.2}) (ν i))
    (hνd : ∀ i : s, ∀ q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1) \ {q | q.1 = q.2},
      extDeriv I₂ (ν i) q = 0)
    (hνs : ∀ i : s, ∀ q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1) \ {q | q.1 = q.2},
      pullback I₂ I₂ Prod.swap (ν i) q = -ν i q)
    (hνθ : ∀ i : s, ∀ q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1) \ {q | q.1 = q.2},
      q ∉ P.blendRegion s i ×ˢ P.blendRegion s i → ν i q = θ q)
    (hνD : ∀ i : s, ∀ q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1),
      q ∉ P.blendRegion s i ×ˢ P.blendRegion s i → D' i q = Dir q)
    (hD's : ∀ (i : s) (q : (P.manifold s).carrier × (P.manifold s).carrier),
      D' i q.swap = -D' i q)
    (hD'd : ∀ i : s, ∀ x ∈ P.piece s (some i.1), ∀ v : 𝔼,
      mfderiv (𝓡 3) 𝓘(ℝ, 𝔼) (fun y => D' i (x, y)) x (σ x v) = v)
    (hD'dec : ∀ i : s, ∀ x ∈ P.piece s (some i.1),
      ∃ (W : Set ((P.manifold s).carrier × (P.manifold s).carrier))
        (β : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
          TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ (x, x) ∈ W ∧ W ⊆ P.piece s (some i.1) ×ˢ P.piece s (some i.1) ∧
        IsSmoothFormOn I₂ W β ∧
        (∀ z ∈ W, ContMDiffAt I₂ 𝓘(ℝ, 𝔼) ∞ (D' i) z) ∧
        (∀ z ∈ W, z.1 ≠ z.2 → ν i z = directionAngle I₂ (D' i) z + β z) ∧
        ∀ y, (y, y) ∈ W → pullback (𝓡 3) I₂ (fun y => (y, y)) β y = 0) :
    ∃ η : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
        TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ,
      IsPropagator (P.manifold s).orientation ((P.gluing s).map ∘ e) r σ η ∧
      (∀ i : s, ∀ q ∈ finitePairs ((P.gluing s).map ∘ e) ∩
        P.piece s (some i.1) ×ˢ P.piece s (some i.1), η q = ν i q) ∧
      (∀ q ∈ finitePairs ((P.gluing s).map ∘ e),
        (∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i) → η q = θ q) ∧
      ∀ q ∉ finitePairs ((P.gluing s).map ∘ e), η q = 0 := by
  classical
  set e' := (P.gluing s).map ∘ e with he'
  have hinf : ∀ i, e' 0 ∉ P.piece s (some i) := fun i => P.map_notMem_piece he0 s i
  have hzero : ∀ F : (P.manifold s).carrier × (P.manifold s).carrier → 𝔼,
      (∀ q, F q.swap = -F q) → ∀ x, F (x, x) = 0 := fun F hF x =>
    (smul_eq_zero.1 ((two_smul ℝ (F (x, x))).trans
      (eq_neg_iff_add_eq_zero.1 (hF (x, x))))).resolve_left two_ne_zero
  set Gs : (P.manifold s).carrier × (P.manifold s).carrier → 𝔼 := fun q =>
    if hq : ∃ i : s, q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1) then D' hq.choose q
    else Dir q with hGs
  have hGi : ∀ i : s, ∀ q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1), Gs q = D' i q := by
    intro i q hq
    have hex : ∃ i : s, q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1) := ⟨i, hq⟩
    simp only [hGs, dif_pos hex]
    rw [show hex.choose = i from
      Subtype.ext (Option.some.inj (P.eq_of_mem_piece hex.choose_spec.1 hq.1))]
  have hGout : ∀ q, (∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i) → Gs q = Dir q := by
    intro q hq
    by_cases hex : ∃ i : s, q ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1)
    · obtain ⟨i, hi⟩ := hex
      rw [hGi i q hi]
      exact hνD i q hi (hq i.1 i.2)
    · simp only [hGs, dif_neg hex]
  have hGs0 : ∀ x, Gs (x, x) = 0 := fun x => by
    by_cases hex : ∃ i : s, (x, x) ∈ P.piece s (some i.1) ×ˢ P.piece s (some i.1)
    · obtain ⟨i, hi⟩ := hex
      rw [hGi i _ hi]
      exact hzero _ (hD's i) x
    · simp only [hGs, dif_neg hex]
      exact hzero _ hDs x
  have hball : ∀ x ∈ e' '' Metric.ball 0 (r / 16), ∀ i ∈ s, x ∉ P.blendRegion s i := by
    rintro _ ⟨w, -, rfl⟩ i hi hV
    obtain ⟨c, hc, ⟨t, z⟩, hz, hq⟩ := mem_iUnion₂.1 hV
    exact P.tube_ne_map (fun j => heK j w)
      (mem_memberSet.2 ((Finset.mem_singleton.1 (mem_memberSet.1 hc)).symm ▸ hi)) t
      (le_trans hz (by norm_num : (19 : ℝ) / 20 ≤ 1)) hq
  set VV := ⋃ i : s, P.blendRegion s i.1 ×ˢ P.blendRegion s i.1 with hVV
  have hclosed : IsClosed VV := isClosed_iUnion_of_finite fun i =>
    (P.isClosed_blendRegion i.2).prod (P.isClosed_blendRegion i.2)
  have hoff : ∀ q ∉ VV, ∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i :=
    fun q hq i hi hq' => hq (mem_iUnion.2 ⟨⟨i, hi⟩, hq'⟩)
  have hlocal : ∀ p : (P.manifold s).carrier × (P.manifold s).carrier,
      p.1 = p.2 ∨ p.1 = e' 0 ∨ p.2 = e' 0 →
      ∃ (W : Set ((P.manifold s).carrier × (P.manifold s).carrier))
        (β : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
          TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ p ∈ W ∧ IsSmoothFormOn I₂ W β ∧
        (∀ q ∈ W, q.1 ≠ e' 0 → q.2 ≠ e' 0 → ContMDiffAt I₂ 𝓘(ℝ, 𝔼) ∞ Gs q) ∧
        ((W ⊆ VVᶜ ∧ ∀ q ∈ W, q ∈ finitePairs e' → θ q = directionAngle I₂ Gs q + β q) ∨
          ∃ i : s, W ⊆ P.piece s (some i.1) ×ˢ P.piece s (some i.1) ∧
            ∀ q ∈ W, q ∈ finitePairs e' → ν i q = directionAngle I₂ Gs q + β q) ∧
        (∀ y, (e' 0, y) ∈ W → pullback (𝓡 3) I₂ (fun y => (e' 0, y)) β y = 0) ∧
        (∀ x, (x, e' 0) ∈ W → pullback (𝓡 3) I₂ (fun x => (x, e' 0)) β x = 0) ∧
        ∀ x, (x, x) ∈ W → pullback (𝓡 3) I₂ (fun x => (x, x)) β x = 0 := by
    intro p hp
    by_cases hex : p.1 = p.2 ∧ ∃ i : s, p.1 ∈ P.piece s (some i.1)
    · obtain ⟨h12, i, hi⟩ := hex
      obtain ⟨W, β, hW, hxW, hWP, hβ, hsm, hval, hd⟩ := hD'dec i p.1 hi
      have hev : ∀ q ∈ W, Gs =ᶠ[𝓝 q] D' i := fun q hq =>
        eventually_of_mem (hW.mem_nhds hq) fun z hz => hGi i z (hWP hz)
      refine ⟨W, β, hW, by rwa [show p = (p.1, p.1) from Prod.ext rfl h12.symm], hβ,
        fun q hq _ _ => (hsm q hq).congr_of_eventuallyEq (hev q hq),
        Or.inr ⟨i, hWP, fun q hq hqf => ?_⟩,
        fun y hy => absurd (hWP hy).1 (hinf i.1), fun x hx => absurd (hWP hx).2 (hinf i.1), hd⟩
      rw [directionAngle_congr (hev q hq)]
      exact hval q hq hqf.1
    · have hpV : ∀ i ∈ s, p ∉ P.blendRegion s i ×ˢ P.blendRegion s i := by
        intro i hi hq
        have h1 := P.blendRegion_subset_piece hi hq.1
        have h2 := P.blendRegion_subset_piece hi hq.2
        rcases hp with hp | hp | hp
        · exact hex ⟨hp, ⟨i, hi⟩, h1⟩
        · exact hinf i (hp ▸ h1)
        · exact hinf i (hp ▸ h2)
      obtain ⟨W, β, hW, hpW, hβ, hsm, hval, hl, hr, hd⟩ := hDdec p hp fun h12 c hc hxc =>
        hex ⟨h12, ⟨c.1, mem_memberSet.1 hc⟩, P.blendRegion_subset_piece (mem_memberSet.1 hc)
          (P.closedTorus_subset_blendRegion (by linarith) hxc)⟩
      have hW'o : IsOpen (W ∩ VVᶜ) := hW.inter hclosed.isOpen_compl
      have hev : ∀ q ∈ W ∩ VVᶜ, Gs =ᶠ[𝓝 q] Dir := fun q hq =>
        eventually_of_mem (hW'o.mem_nhds hq) fun z hz => hGout z (hoff z hz.2)
      refine ⟨W ∩ VVᶜ, β, hW'o, ⟨hpW, fun hq => ?_⟩, hβ.mono inter_subset_left,
        fun q hq h1 h2 => (hsm q hq.1 h1 h2).congr_of_eventuallyEq (hev q hq),
        Or.inl ⟨inter_subset_right, fun q hq hqf => ?_⟩, fun y hy => hl y hy.1,
        fun x hx => hr x hx.1, fun x hx => hd x hx.1⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact hpV i.1 i.2 hi
      · rw [directionAngle_congr (hev q hq)]
        exact (hval q hq.1 hqf).2
  have hθsub : finitePairs e' \ VV ⊆ (P.gluing s).separatedPairs (e 0) ρ := fun q hq =>
    P.mem_separatedPairs hρ hq.1 (hoff q hq.2)
  have hQsub : ∀ i : s, finitePairs e' ∩ P.piece s (some i.1) ×ˢ P.piece s (some i.1) ⊆
      P.piece s (some i.1) ×ˢ P.piece s (some i.1) \ {q | q.1 = q.2} := fun i q hq =>
    ⟨hq.2, hq.1.1⟩
  choose W β hW hpW hβ hsm hval hl hr hd using hlocal
  obtain ⟨η, hη, hηi, hηθ, hη0⟩ := exists_isPropagator_splice (A := s)
    (P := fun i : s => P.piece s (some i.1)) (V := fun i : s => P.blendRegion s i.1) (ν := ν)
    (G := Gs) (R := ⋃ (p) (hp), W p hp)
    hstd (fun i => (P.gluing s).isOpen_piece (P.isOpen_nbhd i.1))
    (fun i j hij => (P.gluing s).disjoint_piece (P.disjoint_nbhd fun h0 => hij (Subtype.ext h0)))
    (fun i => P.isClosed_blendRegion i.2) (fun i => P.blendRegion_subset_piece i.2)
    (hθ.mono hθsub) (fun q hq => hθd q (hθsub hq)) (fun q hq => hθs q (hθsub hq))
    (fun i => (hν i).mono (hQsub i)) (fun i q hq => hνd i q (hQsub i hq))
    (fun i q hq => hνs i q (hQsub i hq)) (fun i q hq hV => hνθ i q (hQsub i hq) hV)
    (isOpen_iUnion fun p => isOpen_iUnion fun hp => hW p hp)
    (fun p hp => mem_iUnion₂.2 ⟨p, hp, hpW p hp⟩)
    (fun q hq h1 h2 => by
      obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 hq
      exact hsm p hp q hq h1 h2)
    (fun x y _ hxy => (hGout (x, y) fun i hi hq => hxy.elim (fun h' => hball x h' i hi hq.1)
      fun h' => hball y h' i hi hq.2).trans (hDend x y hxy))
    hGs0 (fun x hx v => by
      by_cases hex : ∃ i : s, x ∈ P.piece s (some i.1)
      · obtain ⟨i, hi⟩ := hex
        have hev : (fun y => Gs (x, y)) =ᶠ[𝓝 x] fun y => D' i (x, y) :=
          eventually_of_mem (((P.gluing s).isOpen_piece (P.isOpen_nbhd i.1)).mem_nhds hi)
            fun y hy => hGi i (x, y) ⟨hi, hy⟩
        rw [hev.mfderiv_eq]
        exact hD'd i x hi v
      · rw [show (fun y => Gs (x, y)) = fun y => Dir (x, y) from funext fun y =>
          hGout (x, y) fun i hi hq => hex ⟨⟨i, hi⟩, P.blendRegion_subset_piece hi hq.1⟩]
        exact hDd x hx (fun i hi hxi => hex ⟨⟨i, hi⟩, hxi⟩) v)
    fun p hp => ⟨W p hp, β p hp, hW p hp, hpW p hp, hβ p hp, hval p hp, hl p hp, hr p hp, hd p hp⟩
  exact ⟨η, hη, hηi, fun q hq hV => hηθ q ⟨hq, fun h0 => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h0
    exact hV i.1 i.2 hi⟩, hη0⟩

/-- At the pairs of a member outside the square of its blended region the outer form is that of
the member alone. -/
theorem extension_change_singleton (he0 : ∀ i, e 0 ∉ O i) (hρ : ρ ≤ 1 / 4)
    {α : Finset (Fin k) → (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ∀ s t (q : M.carrier × M.carrier), q.1 ≠ q.2 →
      (∀ i, (i ∈ s ↔ i ∈ t) ∨ (q.1 ∉ P.support i ∧ q.2 ∉ P.support i)) → α s q = α t q)
    {θ : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ∀ s, IsSmoothFormOn I₂ ((P.gluing s).separatedPairs (e 0) ρ) (θ s))
    (hθe : ∀ s, ∀ q ∈ (P.gluing s).separatedPairs (e 0) ρ, q.1 ∈ (P.gluing s).oldImage →
      q.2 ∈ (P.gluing s).oldImage → θ s q = (P.gluing s).pushPairs (α s) q)
    {s : Finset (Fin k)} {i : Fin k} (hi : i ∈ s) :
    ∀ x ∈ P.piece s (some i), ∀ y ∈ P.piece s (some i), x ≠ y →
      (x, y) ∉ P.blendRegion s i ×ˢ P.blendRegion s i → ∀ A B : 𝔼 × 𝔼,
      θ {i} (P.change s {i} (some i) (sameState_singleton hi) x,
          P.change s {i} (some i) (sameState_singleton hi) y)
        ![(mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) x A.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) y A.2),
          (mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) x B.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) y B.2)] =
        θ s (x, y) ![A, B] := by
  intro x hx y hy hne hV A B
  set g := P.change s {i} (some i) (sameState_singleton hi)
  have hgx : g x ∈ P.piece {i} (some i) :=
    P.image_piece s {i} (some i) (sameState_singleton hi) ▸ mem_image_of_mem _ hx
  have hgy : g y ∈ P.piece {i} (some i) :=
    P.image_piece s {i} (some i) (sameState_singleton hi) ▸ mem_image_of_mem _ hy
  have hinf := fun s => P.map_notMem_piece he0 s i
  refine P.extension_change hα hθ hθe (sameState_singleton hi) (sameState_singleton hi) hx hy
    (P.mem_separatedPairs hρ (q := (x, y))
      ⟨hne, fun (h0 : x = (P.gluing s).map (e 0)) => hinf s (h0 ▸ hx),
        fun (h0 : y = (P.gluing s).map (e 0)) => hinf s (h0 ▸ hy)⟩ fun j hj hj' => ?_)
    (P.mem_separatedPairs hρ (q := (g x, g y))
      ⟨fun h0 => hne (g.toPartialEquiv.injOn hx hy h0),
        fun (h0 : g x = (P.gluing {i}).map (e 0)) => hinf {i} (h0 ▸ hgx),
        fun (h0 : g y = (P.gluing {i}).map (e 0)) => hinf {i} (h0 ▸ hgy)⟩ fun j hj hj' => ?_) A B
  · obtain rfl : i = j := Option.some.inj
      (P.eq_of_mem_piece hx (P.blendRegion_subset_piece hj hj'.1))
    exact hV hj'
  · obtain rfl := Finset.mem_singleton.1 hj
    exact hV ⟨(P.change_mem_blendRegion_iff hi hx).1 hj'.1,
      (P.change_mem_blendRegion_iff hi hy).1 hj'.2⟩

/-- **The spliced propagators are carried into each other.** -/
theorem form_change_of_splice (he0 : ∀ i, e 0 ∉ O i) (hρ : ρ ≤ 1 / 4)
    {α : Finset (Fin k) → (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ∀ s t (q : M.carrier × M.carrier), q.1 ≠ q.2 →
      (∀ i, (i ∈ s ↔ i ∈ t) ∨ (q.1 ∉ P.support i ∧ q.2 ∉ P.support i)) → α s q = α t q)
    {θ : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ∀ s, IsSmoothFormOn I₂ ((P.gluing s).separatedPairs (e 0) ρ) (θ s))
    (hθe : ∀ s, ∀ q ∈ (P.gluing s).separatedPairs (e 0) ρ, q.1 ∈ (P.gluing s).oldImage →
      q.2 ∈ (P.gluing s).oldImage → θ s q = (P.gluing s).pushPairs (α s) q)
    {ν : ∀ i, (q : (P.manifold {i}).carrier × (P.manifold {i}).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {η : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hηi : ∀ (s : Finset (Fin k)) (i : s), ∀ q ∈ finitePairs ((P.gluing s).map ∘ e) ∩
        P.piece s (some i.1) ×ˢ P.piece s (some i.1), η s q = pullback I₂ I₂
          (Prod.map (P.change s {i.1} (some i.1) (sameState_singleton i.2))
            (P.change s {i.1} (some i.1) (sameState_singleton i.2))) (ν i.1) q)
    (hηθ : ∀ s, ∀ q ∈ finitePairs ((P.gluing s).map ∘ e),
      (∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i) → η s q = θ s q)
    (hη0 : ∀ s, ∀ q ∉ finitePairs ((P.gluing s).map ∘ e), η s q = 0)
    (s t : Finset (Fin k)) (o o' : Option (Fin k)) (hst : SameState o s t)
    (hst' : SameState o' s t) :
    ∀ x ∈ P.piece s o, ∀ y ∈ P.piece s o', x ≠ y → ∀ A B : 𝔼 × 𝔼,
    η t (P.change s t o hst x, P.change s t o' hst' y)
      ![(mfderiv (𝓡 3) (𝓡 3) (P.change s t o hst) x A.1,
          mfderiv (𝓡 3) (𝓡 3) (P.change s t o' hst') y A.2),
        (mfderiv (𝓡 3) (𝓡 3) (P.change s t o hst) x B.1,
          mfderiv (𝓡 3) (𝓡 3) (P.change s t o' hst') y B.2)] =
      η s (x, y) ![A, B] := by
  intro x hx y hy hne A B
  have hmapsP : ∀ {o : Option (Fin k)} (hst : SameState o s t) {x},
      x ∈ P.piece s o → P.change s t o hst x ∈ P.piece t o := fun {o} hst x hx =>
    P.image_piece s t o hst ▸ mem_image_of_mem _ hx
  have hcx := hmapsP hst hx
  have hcy := hmapsP hst' hy
  have hne' : P.change s t o hst x ≠ P.change s t o' hst' y := fun h0 => by
    obtain rfl : o = o' := P.eq_of_mem_piece hcx (h0 ▸ hcy)
    exact hne ((P.change s t o hst).toPartialEquiv.injOn (P.piece_subset_source s t o hst hx)
      (P.piece_subset_source s t o hst hy) h0)
  have hfin : ∀ {o : Option (Fin k)} (hst : SameState o s t) {x}, x ∈ P.piece s o →
      (P.change s t o hst x = (P.gluing t).map (e 0) ↔ x = (P.gluing s).map (e 0)) := by
    intro o hst x hx
    rcases o with _ | i
    · have hsrc : (P.gluing s).map (e 0) ∈ (P.change s t none hst).source :=
        P.piece_subset_source s t none hst (P.mem_piece_none.2 ⟨e 0, he0, rfl⟩)
      have himg : P.change s t none hst ((P.gluing s).map (e 0)) = (P.gluing t).map (e 0) :=
        (P.gluing s).transfer_map (P.gluing t) (P.notMem_coresOn he0 s)
      refine ⟨fun h0 => (P.change s t none hst).toPartialEquiv.injOn
        (P.piece_subset_source s t none hst hx) hsrc (h0.trans himg.symm), ?_⟩
      rintro rfl
      exact himg
    · exact ⟨fun h0 => absurd (h0 ▸ hmapsP hst hx) (P.map_notMem_piece he0 t i),
        fun h0 => absurd (h0 ▸ hx) (P.map_notMem_piece he0 s i)⟩
  by_cases hf : (x, y) ∈ finitePairs ((P.gluing s).map ∘ e)
  swap
  · have hf' : (P.change s t o hst x, P.change s t o' hst' y) ∉
        finitePairs ((P.gluing t).map ∘ e) := fun h0 =>
      hf ⟨hne, fun h1 => h0.2.1 ((hfin hst hx).2 h1), fun h1 => h0.2.2 ((hfin hst' hy).2 h1)⟩
    rw [hη0 s _ hf, hη0 t _ hf']
    rfl
  have hf' : (P.change s t o hst x, P.change s t o' hst' y) ∈
      finitePairs ((P.gluing t).map ∘ e) :=
    ⟨hne', fun h1 => hf.2.1 ((hfin hst hx).1 h1), fun h1 => hf.2.2 ((hfin hst' hy).1 h1)⟩
  by_cases hmem : ∃ i, o = some i ∧ o' = some i ∧ i ∈ s
  · obtain ⟨i, rfl, rfl, hi⟩ := hmem
    have hit : i ∈ t := (hst i rfl).1 hi
    rw [hηi s ⟨i, hi⟩ (x, y) ⟨hf, hx, hy⟩, hηi t ⟨i, hit⟩ _ ⟨hf', hcx, hcy⟩]
    set gs := P.change s {i} (some i) (sameState_singleton hi)
    set gt := P.change t {i} (some i) (sameState_singleton hit)
    have hgs : ∀ z ∈ P.piece s (some i), ContMDiffAt (𝓡 3) (𝓡 3) ∞ gs z := fun z hz =>
      gs.contMDiffOn_toFun.contMDiffAt (gs.open_source.mem_nhds hz)
    have hgt : ∀ z ∈ P.piece t (some i), ContMDiffAt (𝓡 3) (𝓡 3) ∞ gt z := fun z hz =>
      gt.contMDiffOn_toFun.contMDiffAt (gt.open_source.mem_nhds hz)
    have hd : ∀ {z}, z ∈ P.piece s (some i) → ∀ u : 𝔼,
        (mfderiv (𝓡 3) (𝓡 3) gt (P.change s t (some i) hst z)
          (mfderiv (𝓡 3) (𝓡 3) (P.change s t (some i) hst) z u) : 𝔼) =
          mfderiv (𝓡 3) (𝓡 3) gs z u := by
      intro z hz u
      have hev : gt ∘ P.change s t (some i) hst =ᶠ[𝓝 z] gs :=
        eventually_of_mem (((P.gluing s).isOpen_piece (P.isOpen_nbhd i)).mem_nhds hz)
          fun w hw => P.change_change hst _ _ hw
      rw [← hev.mfderiv_eq, mfderiv_comp z
        ((hgt _ (hmapsP hst hz)).mdifferentiableAt (by simp))
        (((P.change s t (some i) hst).contMDiffOn_toFun.contMDiffAt
          ((P.change s t (some i) hst).open_source.mem_nhds hz)).mdifferentiableAt (by simp))]
      rfl
    obtain ⟨A₁, A₂⟩ := A
    obtain ⟨B₁, B₂⟩ := B
    refine (pullback_pairs_apply hgt hcx hcy _ _ _ _).trans
      (Eq.trans ?_ (pullback_pairs_apply hgs hx hy A₁ A₂ B₁ B₂).symm)
    have hgx : gt (P.change s t (some i) hst x) = gs x := P.change_change hst _ _ hx
    have hgy : gt (P.change s t (some i) hst' y) = gs y := P.change_change hst' _ _ hy
    erw [hgx, hgy]
    refine congrArg (ν i (gs x, gs y)) ?_
    exact congrArg₂ (fun a b : 𝔼 × 𝔼 => ![a, b]) (Prod.ext (hd hx A₁) (hd hy A₂))
      (Prod.ext (hd hx B₁) (hd hy B₂))
  · have hVs : ∀ j ∈ s, (x, y) ∉ P.blendRegion s j ×ˢ P.blendRegion s j := fun j hj hq =>
      hmem ⟨j, P.eq_of_mem_piece hx (P.blendRegion_subset_piece hj hq.1),
        P.eq_of_mem_piece hy (P.blendRegion_subset_piece hj hq.2), hj⟩
    have hVt : ∀ j ∈ t, (P.change s t o hst x, P.change s t o' hst' y) ∉
        P.blendRegion t j ×ˢ P.blendRegion t j := fun j hj hq => by
      have ho := P.eq_of_mem_piece hcx (P.blendRegion_subset_piece hj hq.1)
      exact hmem ⟨j, ho, P.eq_of_mem_piece hcy (P.blendRegion_subset_piece hj hq.2),
        (hst j ho).2 hj⟩
    rw [hηθ s _ hf hVs, hηθ t _ hf' hVt]
    exact P.extension_change hα hθ hθe hst hst'
      (P.piece_subset_source s t o hst hx) (P.piece_subset_source s t o' hst' hy)
      (P.mem_separatedPairs hρ hf hVs) (P.mem_separatedPairs hρ hf' hVt) A B

/-- At the images of two points of two members the spliced form is the form of the manifold. -/
theorem form_map_map (he0 : ∀ i, e 0 ∉ O i) (hρ : ρ ≤ 1 / 4) {s : Finset (Fin k)}
    {α : (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {θ η : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθe : ∀ q ∈ (P.gluing s).separatedPairs (e 0) ρ, q.1 ∈ (P.gluing s).oldImage →
      q.2 ∈ (P.gluing s).oldImage → θ q = (P.gluing s).pushPairs α q)
    (hηθ : ∀ q ∈ finitePairs ((P.gluing s).map ∘ e),
      (∀ i ∈ s, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i) → η q = θ q)
    {i j : Fin k} (hij : i ≠ j) {x y : M.carrier} (hx : x ∈ O i)
    (hxc : x ∉ coresOn (memberTubes κ) (memberSet S s)) (hy : y ∈ O j)
    (hyc : y ∉ coresOn (memberTubes κ) (memberSet S s)) (A B : 𝔼 × 𝔼) :
    η ((P.gluing s).map x, (P.gluing s).map y)
      ![(mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map x A.1, mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map y A.2),
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map x B.1,
          mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map y B.2)] =
      α (x, y) ![A, B] := by
  have hxP : (P.gluing s).map x ∈ P.piece s (some i) := (P.gluing s).map_mem_piece hx hxc
  have hyP : (P.gluing s).map y ∈ P.piece s (some j) := (P.gluing s).map_mem_piece hy hyc
  have hinf := fun i => P.map_notMem_piece he0 s i
  have hfin : ((P.gluing s).map x, (P.gluing s).map y) ∈ finitePairs ((P.gluing s).map ∘ e) :=
    ⟨fun h0 => hij (Option.some.inj
      (P.eq_of_mem_piece hxP ((show (P.gluing s).map x = (P.gluing s).map y from h0) ▸ hyP))),
      fun (h0 : (P.gluing s).map x = (P.gluing s).map (e 0)) => hinf i (h0 ▸ hxP),
      fun (h0 : (P.gluing s).map y = (P.gluing s).map (e 0)) => hinf j (h0 ▸ hyP)⟩
  have hV : ∀ m ∈ s, ((P.gluing s).map x, (P.gluing s).map y) ∉
      P.blendRegion s m ×ˢ P.blendRegion s m := fun m hm hq => hij (Option.some.inj
    ((P.eq_of_mem_piece hxP (P.blendRegion_subset_piece hm hq.1)).trans
      (P.eq_of_mem_piece hyP (P.blendRegion_subset_piece hm hq.2)).symm))
  rw [hηθ _ hfin hV, hθe _ (P.mem_separatedPairs hρ hfin hV) (mem_image_of_mem _ hxc)
    (mem_image_of_mem _ hyc)]
  exact (P.gluing s).pushPairs_pair hxc hyc A.1 A.2 B.1 B.2

end GluedFamily

end Manifold3.KKT

end
