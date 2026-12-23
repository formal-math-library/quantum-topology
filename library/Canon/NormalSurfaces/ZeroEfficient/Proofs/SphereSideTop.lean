/-
The top of a sweep: in a face the inner lifts of vertices are connected.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideTransport
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Mathlib.Topology.Connected.Clopen

/-!
# A face without its corners

Each point of a face of a tetrahedron other than a corner lies in a lifted simplex of the
subdivision with a vertex that is no corner, and the lifted simplices at nearby points contain
it.  A face without its corners being convex, the lifts in it other than the corners are joined by
lifted edges between them.

## Main results

* `NormalSurfaces.mem_chamber_of_sum_eq`: chambers meet in common faces.
* `NormalSurfaces.reachable_edgePos`: inner points of one face are joined off the corners.
-/

open Equiv Set Finset Topology Filter Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

/-- Chambers meet in common faces: the points with positive weights at a common point lie in
every chamber that holds it. -/
theorem mem_chamber_of_sum_eq {ι : Type*} {s : Finset ι} {l : ι → Fin 4 → ℝ} {w : ι → ℝ}
    {π ρ π' ρ' : Perm (Fin 4)} (hl : ∀ v ∈ s, l v ∈ chamber π ρ) (hw : ∀ v ∈ s, 0 < w v)
    (hz : ∑ v ∈ s, w v • l v ∈ chamber π' ρ') :
    ∀ v ∈ s, l v ∈ chamber π' ρ' := by
  -- a linear inequality of fixed sense on the points holds at each if it holds at their average
  have key : ∀ (F : (Fin 4 → ℝ) → Fin 4 → ℝ) (σ₀ σ₁ : Perm (Fin 4)),
      (∀ v ∈ s, Antitone (F (l v) ∘ σ₀)) →
      Antitone (F (∑ v ∈ s, w v • l v) ∘ σ₁) →
      (F (∑ v ∈ s, w v • l v) = ∑ v ∈ s, w v • F (l v)) →
      ∀ v ∈ s, Antitone (F (l v) ∘ σ₁) := by
    intro F σ₀ σ₁ h₀ h₁ hlin v hv i j hij
    set a := σ₀.symm (σ₁ i) with ha
    set b := σ₀.symm (σ₁ j) with hb
    have ei : σ₁ i = σ₀ a := by simp [ha]
    have ej : σ₁ j = σ₀ b := by simp [hb]
    simp only [Function.comp_apply, ei, ej]
    rcases le_total a b with hab | hab
    · exact h₀ v hv hab
    · have hterm : ∀ u ∈ s, 0 ≤ w u * (F (l u) (σ₀ b) - F (l u) (σ₀ a)) := fun u hu =>
        mul_nonneg (hw u hu).le (sub_nonneg.2 (h₀ u hu hab))
      have hsum : ∑ u ∈ s, w u * (F (l u) (σ₀ b) - F (l u) (σ₀ a)) = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg hterm)
        have hz' : F (∑ u ∈ s, w u • l u) (σ₀ b) ≤ F (∑ u ∈ s, w u • l u) (σ₀ a) :=
          ei ▸ ej ▸ h₁ hij
        simp only [hlin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz'
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum v hv
      simp [(hw v hv).ne', sub_eq_zero] at h0
      exact h0.le
  intro v hv
  have hπ' : ∀ u ∈ s, Antitone (l u ∘ π') := key id π π' (fun u hu => (hl u hu).2.1) hz.2.1 rfl
  have hsame : ∀ u ∈ s, toCentred (l u ∘ π') = toCentred (l u ∘ π) := fun u hu =>
    congrArg toCentred (Tuple.unique_antitone (hπ' u hu) (hl u hu).2.1)
  refine ⟨(hl v hv).1, hπ' v hv, key (fun y => toCentred (y ∘ π')) ρ ρ'
    (fun u hu => (hsame u hu).symm ▸ (hl u hu).2.2) hz.2.2 ?_ v hv⟩
  have hlin : ∀ y, toCentred (y ∘ π') =
      (TetrahedralGluing.toCentredLinear ∘ₗ LinearMap.funLeft ℝ ℝ π') y := fun y => rfl
  simp only [hlin, map_sum, map_smul]

/-- Chambers are closed. -/
theorem isClosed_chamber (π ρ : Perm (Fin 4)) : IsClosed (chamber π ρ) := by
  have hanti : ∀ (σ : Perm (Fin 4)), IsClosed {y : Fin 4 → ℝ | Antitone (y ∘ σ)} := fun σ => by
    simp only [antitone_iff_forall_lt, Set.ofPred_forall, Function.comp_apply]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter ((hanti π).inter ((hanti ρ).preimage
    ((TetrahedralGluing.toCentredLinear ∘ₗ
      LinearMap.funLeft ℝ ℝ π).continuous_of_finiteDimensional)))

variable {σ : Type} {K : TetrahedralGluing σ} [DecidableEq K.secondSubdivision.Vertices]
  [Fintype K.secondSubdivision.Vertices]
  {T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)}

/-- The lifted edges in a face that join lifts other than the corners. -/
def innerFaceGraph (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)) (t : σ)
    (a : Fin 4) : SimpleGraph (Fin 4 → ℝ) where
  Adj y z := IsLiftedEdge K T t y z ∧ BothOnFace a y z ∧
    (∀ c, y ≠ Pi.single c 1) ∧ ∀ c, z ≠ Pi.single c 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, ⟨h.2.1.2, h.2.1.1⟩, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A face of a tetrahedron without its corners. -/
def faceOffCorners (a : Fin 4) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y a = 0 ∧ ∀ c, y ≠ Pi.single c 1}

/-- A face without its corners is convex. -/
theorem convex_faceOffCorners (a : Fin 4) : Convex ℝ (faceOffCorners a) := by
  rintro u ⟨hu, hua, huc⟩ v ⟨hv, hva, hvc⟩ α β hα hβ hαβ
  refine ⟨convex_stdSimplex ℝ _ hu hv hα hβ hαβ, by simp [hua, hva], fun c hc => ?_⟩
  rcases hα.eq_or_lt with rfl | hα'
  · rw [zero_smul, zero_add, show β = 1 by linarith, one_smul] at hc
    exact hvc c hc
  refine huc c (funext fun i => ?_)
  have h0 : ∀ i, i ≠ c → u i = 0 := fun i hi => by
    have := congrFun hc i
    rw [Pi.single_eq_of_ne hi] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    nlinarith [hu.1 i, mul_nonneg hβ (hv.1 i)]
  rcases eq_or_ne i c with rfl | hi
  · rw [Pi.single_eq_same]
    exact (Fintype.sum_eq_single i h0).symm.trans hu.2
  · rw [Pi.single_eq_of_ne hi, h0 i hi]

/-- A lift of a vertex of the simplex through a point. -/
def IsLiftAt (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)) (t : σ)
    (z x : Fin 4 → ℝ) : Prop :=
  ∃ (π ρ : Perm (Fin 4)) (s : Finset (K.secondSubdivision.Vertices → ℝ)) (l : _ → Fin 4 → ℝ)
    (w : _ → ℝ), z ∈ chamber π ρ ∧ s ∈ T.faces ∧ spot K t z ∈ openFace s ∧
      (∀ v ∈ s, l v ∈ chamber π ρ ∧ spot K t (l v) = v ∧ 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧
      ∑ v ∈ s, w v • l v = z ∧ (∀ c, x ≠ Pi.single c 1) ∧ ∃ v ∈ s, l v = x

section

variable (hT : IsSubdivision T (subdivisionComplex K))
include hT

/-- Every point of a face other than a corner has a lift that is no corner. -/
theorem exists_isLiftAt {t : σ} {a : Fin 4} {z : Fin 4 → ℝ} (hz : z ∈ faceOffCorners a) :
    ∃ x, IsLiftAt T t z x := by
  obtain ⟨π, ρ, hzc⟩ := exists_mem_chamber hz.1
  obtain ⟨s, hs, hzs⟩ := Canon.exists_face_mem_openFace T (hT.space_eq.symm ▸ spot_mem_space K t z)
  obtain ⟨l, w, hl, hw₁, hwz⟩ := exists_lifts K T hT t hzc hs hzs
  by_contra! hno
  have hcor : ∀ v ∈ s, ∃ c, l v = Pi.single c 1 := fun v hv => by
    by_contra! h
    exact hno (l v) ⟨π, ρ, s, l, w, hzc, hs, hzs, hl, hw₁, hwz, h, v, hv, rfl⟩
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
  obtain ⟨c, hc⟩ := hcor v hv
  by_cases hone : ∀ u ∈ s, l u = l v
  · refine hz.2.2 c ?_
    rw [← hwz, ← hc, Finset.sum_congr rfl fun u hu => by rw [hone u hu], ← Finset.sum_smul, hw₁,
      one_smul]
  push Not at hone
  obtain ⟨u, hu, hne⟩ := hone
  obtain ⟨d, hd⟩ := hcor u hu
  -- the middle of an edge of the tetrahedron is a vertex
  have hcd : c ≠ d := fun e => hne (by rw [hc, hd, e])
  have he : IsLiftedEdge K T t (l v) (l u) := by
    refine ⟨hne.symm, ⟨π, ρ, (hl v hv).1, (hl u hu).1⟩, ?_⟩
    rw [(hl v hv).2.1, (hl u hu).2.1]
    exact T.down_closed hs (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hu))
      (Finset.insert_nonempty _ _)
  have hm := middle_mem_liftSet hT t hcd
  rcases he.eq_of_mem_segment (u := fun i => if i = c ∨ i = d then (1 / 2 : ℝ) else 0)
    (mem_segment_of_apply hcd (fun e h₁ h₂ => by simp [hc, hd, h₁, h₂]) he.mem_stdSimplex
      he.symm.mem_stdSimplex hm.1 (by
        rw [hc, hd, Pi.single_eq_same, Pi.single_eq_of_ne hcd, segment_symm,
          segment_eq_Icc zero_le_one]
        norm_num)) hm.2.2 with e | e
  · have := congrFun e c
    rw [hc, Pi.single_eq_same] at this
    norm_num at this
  · have := congrFun e c
    rw [hd, Pi.single_eq_of_ne hcd] at this
    norm_num at this

/-- Lifts at nearby points of a face are joined off the corners. -/
theorem eventually_reachable (hfin : T.faces.Finite) {t : σ} {a : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ faceOffCorners a) :
    ∀ᶠ z' in 𝓝[faceOffCorners a] z, ∀ x x', IsLiftAt T t z x → IsLiftAt T t z' x' →
      (innerFaceGraph T t a).Reachable x x' := by
  obtain ⟨s, hs, hzs⟩ := Canon.exists_face_mem_openFace T (hT.space_eq.symm ▸ spot_mem_space K t z)
  obtain ⟨U, hU, hzU, hstar⟩ := Canon.exists_star_nhds hfin hs hzs
  have hcont : ContinuousWithinAt (spot K t) (stdSimplex ℝ (Fin 4)) z :=
    (K.isPiecewiseAffineOn_secondWeights t).1 z hz.1
  have h₁ : ∀ᶠ z' in 𝓝[faceOffCorners a] z, spot K t z' ∈ U :=
    (hcont.mono fun y hy => hy.1) (hU.mem_nhds hzU)
  have h₂ : ∀ᶠ z' in 𝓝[faceOffCorners a] z, ∀ q : Perm (Fin 4) × Perm (Fin 4),
      z' ∈ chamber q.1 q.2 → z ∈ chamber q.1 q.2 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : z ∈ chamber q.1 q.2
    · exact Eventually.of_forall fun _ _ => hq
    · filter_upwards [nhdsWithin_le_nhds ((isClosed_chamber q.1 q.2).isOpen_compl.mem_nhds hq)]
        with z' h h' using absurd h' h
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with z' hz'U hz'c hz'F
  rintro x x' ⟨π, ρ, s₁, l, w, hzc, hs₁, hzs₁, hl, hw₁, hwz, hxc, v, hv, rfl⟩
    ⟨π', ρ', s', l', w', hzc', hs', hzs', hl', hw₁', hwz', hxc', v', hv', rfl⟩
  obtain rfl := Canon.face_eq_of_mem_openFace hs hs₁ hzs hzs₁
  obtain ⟨s'', hs'', hsub, hzs''⟩ :=
    hstar _ ⟨hT.space_eq.symm ▸ spot_mem_space K t z', hz'U⟩
  obtain rfl := Canon.face_eq_of_mem_openFace hs'' hs' hzs'' hzs'
  have hmem := mem_chamber_of_sum_eq (fun u hu => (hl u hu).1) (fun u hu => (hl u hu).2.2)
    (hwz.symm ▸ hz'c (π', ρ') hzc') v hv
  have hvv : l v = l' v :=
    injOn_spot K t π' ρ' hmem (hl' v (hsub hv)).1 ((hl v hv).2.1.trans (hl' v (hsub hv)).2.1.symm)
  by_cases heq : l v = l' v'
  · rw [heq]
  refine SimpleGraph.Adj.reachable ⟨?_, ⟨?_, ?_⟩, hxc, hxc'⟩
  · rw [hvv] at heq ⊢
    refine ⟨heq, ⟨π', ρ', (hl' v (hsub hv)).1, (hl' v' hv').1⟩, ?_⟩
    rw [(hl' v (hsub hv)).2.1, (hl' v' hv').2.1]
    exact T.down_closed hs' (Finset.insert_subset (hsub hv) (Finset.singleton_subset_iff.2 hv'))
      (Finset.insert_nonempty _ _)
  · exact eq_zero_of_sum_eq_zero (fun u hu => (hl u hu).1.1) (fun u hu => (hl u hu).2.2)
      (hwz.symm ▸ hz.2.1) hv
  · exact eq_zero_of_sum_eq_zero (fun u hu => (hl' u hu).1.1) (fun u hu => (hl' u hu).2.2)
      (hwz'.symm ▸ hz'F.2.1) hv'

/-- **The inner points of a face are joined off its corners.** -/
theorem reachable_edgePos (hfin : T.faces.Finite) {M : ℕ} {t : σ} {a : Fin 4}
    {p q : Point (2 * M)} (hp : p.OnFace a) (hpin : ∀ c, p.1 c ≠ 2 * M + 1) (hq : q.OnFace a)
    (hqin : ∀ c, q.1 c ≠ 2 * M + 1) :
    (innerFaceGraph T t a).Reachable (edgePos K T hfin M t p) (edgePos K T hfin M t q) := by
  have self : ∀ {x : Point (2 * M)}, x.OnFace a → (∀ c, x.1 c ≠ 2 * M + 1) →
      edgePos K T hfin M t x ∈ faceOffCorners a ∧
        IsLiftAt T t (edgePos K T hfin M t x) (edgePos K T hfin M t x) := by
    intro x hx hxi
    obtain ⟨hy, hz⟩ := edgePos_mem (hfin := hfin) hT t x
    have hnc : ∀ c, edgePos K T hfin M t x ≠ Pi.single c 1 := fun c e => by
      refine hxi c ((Fintype.sum_eq_single c fun d hd => (hz d).1 ?_).symm.trans x.2.1)
      rw [e, Pi.single_eq_of_ne hd]
    obtain ⟨π, ρ, hc⟩ := exists_mem_chamber hy.1
    refine ⟨⟨hy.1, (hz a).2 hx, hnc⟩, π, ρ, {spot K t (edgePos K T hfin M t x)},
      fun _ => edgePos K T hfin M t x, fun _ => 1, hc, hy.2.2, ?_, fun v hv => ?_, by simp,
      by simp, hnc, _, Finset.mem_singleton_self _, rfl⟩
    · rw [Canon.openFace_singleton]; rfl
    · exact ⟨hc, (Finset.mem_singleton.1 hv).symm, one_pos⟩
  obtain ⟨hpF, hpp⟩ := self hp hpin
  obtain ⟨hqF, hqq⟩ := self hq hqin
  exact (convex_faceOffCorners a).isPreconnected.induction₂
    (fun z z' => ∀ x x', IsLiftAt T t z x → IsLiftAt T t z' x' →
      (innerFaceGraph T t a).Reachable x x')
    (fun z hz => eventually_reachable hT hfin hz)
    (fun z₁ z₂ z₃ _ h₂ _ h h' x x' hx hx' =>
      let ⟨y, hy⟩ := exists_isLiftAt hT h₂
      (h x y hx hy).trans (h' y x' hy hx'))
    (fun _ _ _ _ h x x' hx hx' => (h x' x hx' hx).symm) hpF hqF _ _ hpp hqq

end

end NormalSurfaces
