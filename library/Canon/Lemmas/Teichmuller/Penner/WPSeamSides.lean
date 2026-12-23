/-
The sides of axes read from the components over the pieces.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsCoset
import Canon.Lemmas.Teichmuller.Penner.PantsLinked
import Canon.Lemmas.Teichmuller.Penner.WPAxesGlue
import Canon.Lemmas.Teichmuller.Penner.WPSideLine

/-!
# The components beside the curves

In a model at any point, the end of one axis is to the left of another exactly when the lift
belonging to the first is on the left side of the lift belonging to the second.  Hence an element
that keeps the component to the left of a curve carries its axis to the left of it, and no axis of
the system separates two axes of lifts in the boundary of one component.

## Main statements

* `Teichmuller.Penner.vecSide_translate_iff_mul_neg`: the side of an end in coordinates.
* `Teichmuller.Penner.exists_sides_vecSide`: the sides of a translate of a lift.
* `Teichmuller.Penner.exists_left_right_components`: the components on the two sides of a curve.
* `Teichmuller.Penner.vecSide_iff_of_component`: no axis separates a component.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing Topology Set
open scoped MatrixGroups UpperHalfPlane ContDiff

section Plane

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} [Finite κ] [T2Space S]

/-- A component of the part over the pieces begins at each point of a lift on each side. -/
theorem exists_component_beside (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {m : C(ℝ, ℍ)} (hm : ∀ s, p (m s) = turns (c i) s) {V : Set ℍ} (hV : Disjoint V (range m))
    (hmV : range m ⊆ closure V) :
    ∃ R : Set ℍ, IsOpen R ∧ IsPreconnected R ∧ R.Nonempty ∧
      (∀ z ∈ R, p z ∉ ⋃ i, range (c i)) ∧ (∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) ∧
      range m ⊆ frontier R ∧ (R ∩ V).Nonempty := by
  have hz : m 0 ∈ range m := mem_range_self 0
  obtain ⟨N, hN, hNfree⟩ := exists_nhds_free hp hc hm hz
  have : LocallyConnectedSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyConnectedSpace
  obtain ⟨O, hON, hO, hzO, hOc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this (m 0) N hN
  obtain ⟨w, hwO, hwV⟩ := mem_closure_iff.1 (hmV hz) O hO hzO
  obtain ⟨R, hwR, hRo, hRc, hfree, hfr⟩ := exists_component hp
    (fun h => disjoint_left.1 hV hwV (hNfree w (hON hwO) h))
  refine ⟨R, hRo, hRc, ⟨w, hwR⟩, hfree, hfr, ?_, w, hwR, hwV⟩
  obtain ⟨u, huO, hu⟩ : (O ∩ frontier R).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h := hOc.isPreconnected.subset_left_of_subset_union hRo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun u hu => ?_) ⟨w, hwO, hwR⟩ hzO
    · exact hfree _ h (by rw [hm]; exact mem_iUnion.2 ⟨i, _, rfl⟩)
    · by_contra hcon
      rw [mem_union, mem_compl_iff, not_or, not_not] at hcon
      exact (hemp ▸ ⟨hu, hcon.2, by rw [hRo.interior_eq]; exact hcon.1⟩ : u ∈ (∅ : Set ℍ))
  exact (exists_side_of_mem_frontier hp hc (fun b r hr => isLine_range_lift hp hc hr) hRo hRc
    hfree hfr hm ⟨u, hNfree u (hON huO) (hfr u hu), hu⟩).1

omit [T2Space S] [Finite κ] in
/-- A deck element that keeps a point of a component keeps its boundary. -/
theorem smul_mem_frontier_of_mem (hp : IsUniformization Δ p) {R : Set ℍ} (hR : IsOpen R)
    (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) {N : SL(2, ℝ)} (hN : N ∈ Δ) {z : ℍ}
    (hz : z ∈ R) (hNz : N • z ∈ R) {w : ℍ} (hw : w ∈ frontier R) : N • w ∈ frontier R := by
  have hmove : ∀ M ∈ Δ, M • z ∈ R → ∀ v ∈ R, M • v ∈ R := by
    intro M hM hMz v hv
    exact mem_of_isPreconnected hR hfr (hconn.image _ (continuous_const_smul M).continuousOn)
      (by rintro _ ⟨u, hu, rfl⟩; rw [hp.apply_smul hM]; exact hfree u hu)
      ⟨M • z, hMz, mem_image_of_mem _ hz⟩ (mem_image_of_mem _ hv)
  have himage : (Homeomorph.smul N : ℍ ≃ₜ ℍ) '' R = R := by
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hmove N hN hNz v hv) fun v hv => ?_
    refine ⟨N⁻¹ • v, hmove _ (Δ.inv_mem hN) ?_ v hv, smul_inv_smul N v⟩
    simpa using smul_mem_of_mem hp hR hconn hfree hfr hN hz hNz (-1)
  have h := (Homeomorph.smul N : ℍ ≃ₜ ℍ).image_frontier R
  rw [himage] at h
  exact h ▸ mem_image_of_mem _ hw

end Plane

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} (hS : Surface.IsPuncturedSurface j g₀ k₀)
  (hc : IsPantsSystem c) {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
  {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}
  (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x)
  {Δ : Subgroup SL(2, ℝ)} (hΔ : IsUniformization Δ (p ∘ Φ.symm))
  (hmem : ∀ N, N ∈ Δ ↔ ∃ a : G, ∀ d, mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
      pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
    mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
      -pennerVec T (fun i => Real.exp (y i)) B (a • d))
  {l : κ → C(ℝ, E)} (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
  {γ : κ → G} (hγ : ∀ i, γ i • l i 0 = l i 1)
  (hyp : ∀ i y, 2 < |ρ (γ i) y 0 0 + ρ (γ i) y 1 1|)

omit [TopologicalSpace Sbar] [Finite κ] in
include hdet hsgn in
/-- **The side of an end in coordinates.**  If `q` is a coordinate along a translate of the axis
of `γ i` and `g` one along the translate by `a` of the axis of `γ i'`, the attracting end of the
latter is on the left exactly when it is negative in `q`. -/
theorem vecSide_translate_iff_mul_neg {i i' : κ} (hyp : ∀ y, 2 < |ρ (γ i') y 0 0 + ρ (γ i') y 1 1|)
    {k : G ⧸ Subgroup.zpowers (γ i)} {a : G} (b : C) {q g : SL(2, ℝ)}
    (hqA : (q : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
      (q : Matrix (Fin 2) (Fin 2) ℝ).adjugate = axisAt ρ (γ i) y k)
    (hgA : (g : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
        (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate =
      ρ a y * axisMat (ρ (γ i') y) * (ρ a y).adjugate) :
    vecSide ρ (γ i) y k (ρ a y *ᵥ endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) ↔
      (q⁻¹ * g) 0 0 * (q⁻¹ * g) 1 0 < 0 := by
  -- the end in the coordinate of `g`
  have hlog : logVec T B y b ≠ 0 := fun e => by
    obtain ⟨a', b', _, hab, -, -⟩ := T.exists_three
    rcases eq_or_ne a' b with rfl | hab'
    · exact det_logVec_ne_zero (T := T) (B := B) y hab (by simp [e, det_pair])
    · exact det_logVec_ne_zero (T := T) (B := B) y hab' (by simp [e, det_pair])
  set A := axisMat (ρ (γ i') y)
  obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet (γ i') y) (hyp y)
  have hAe := mulVec_endPlus (axisMat_trace (ρ (γ i') y)) hA2 (logVec T B y b)
  set e := endPlus A (logVec T B y b)
  have he0 : e ≠ 0 := (endPlus_ne_zero (axisForm_ne_zero hdet hsgn
    hyp y b)).1
  set M : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) with hMdef
  set v := ρ a y *ᵥ e with hv
  set w := M.adjugate *ᵥ v with hw
  set D : Matrix (Fin 2) (Fin 2) ℝ := !![2⁻¹, 0; 0, -2⁻¹] with hD
  have hMv : M *ᵥ w = v := by
    rw [hw, mulVec_mulVec, Matrix.mul_adjugate, hMdef, g.det_coe, one_smul, one_mulVec]
  have hDw : D *ᵥ w = (1 / 2 : ℝ) • w := by
    have h1 : (M * D * M.adjugate) *ᵥ v = (1 / 2 : ℝ) • v := by
      rw [hgA, hv, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.mul_one,
        ← mulVec_mulVec, hAe, mulVec_smul]
    have h2 := congrArg (M.adjugate *ᵥ ·) h1
    simp only [mulVec_mulVec, mulVec_smul, ← Matrix.mul_assoc, Matrix.adjugate_mul, hMdef,
      g.det_coe, one_smul, Matrix.one_mul] at h2
    rw [hw, mulVec_mulVec]
    exact h2
  have hw1 : w 1 = 0 := by
    have h := congrFun hDw 1
    simp [hD, mulVec_pair] at h
    linarith
  have hw0 : w 0 ≠ 0 := fun h => he0 (by
    have hw' : w = 0 := funext fun i => by fin_cases i <;> simp [h, hw1]
    have hv0 : v = 0 := by rw [← hMv, hw', mulVec_zero]
    calc e = (ρ a y).adjugate *ᵥ v := by
          rw [hv, mulVec_mulVec, adjugate_mul, hdet, one_smul, one_mulVec]
      _ = 0 := by rw [hv0, mulVec_zero])
  set H : Matrix (Fin 2) (Fin 2) ℝ := ((q⁻¹ * g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) with hH
  have hqH : (q : Matrix (Fin 2) (Fin 2) ℝ) * H = M := by
    rw [hH, hMdef, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have hform : axisForm (axisAt ρ (γ i) y k) v = -(w 0 ^ 2 * (H 0 0 * H 1 0)) := by
    have e1 := axisForm_conj q.det_coe D (H *ᵥ w) (one_mul (1 : ℝ))
    rw [one_smul, mulVec_mulVec, hqH, hMv, hqA] at e1
    rw [e1, axisForm]
    simp [hD, det_pair, hw1]
    ring
  have hsq : 0 < w 0 ^ 2 := by positivity
  rw [vecSide, hform, neg_pos]
  exact ⟨fun h => neg_of_mul_neg_right h hsq.le, mul_neg_of_pos_of_neg hsq⟩

omit [TopologicalSpace Sbar] [Finite κ] in
include hl hγ in
/-- Translates by elements of one coset have the same image. -/
theorem range_smul_lift_eq (T : FareySet.IdealTriangulation G p cusp ι) {i : κ} {a a' : G} (h : (a : G ⧸ Subgroup.zpowers (γ i)) = a') :
    range (fun s => Φ (a • l i s)) = range fun s => Φ (a' • l i s) := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
  rw [show a' = a * γ i ^ z by rw [hz, mul_inv_cancel_left]]
  have e : ∀ s : ℝ, Φ ((a * γ i ^ z) • l i s) = Φ (a • l i (s + z)) := fun s => by
    rw [mul_smul, lift_add_intCast T (hl i) (hγ i)]
  simp only [e]
  exact ((Equiv.addRight (z : ℝ)).surjective.range_comp fun s => Φ (a • l i s)).symm

omit [TopologicalSpace Sbar] [Finite κ] in
include hc hl hγ in
/-- Different translates are disjoint. -/
theorem disjoint_range_smul_lift (T : FareySet.IdealTriangulation G p cusp ι) {i i' : κ} {a a' : G}
    (h : i' = i → (a' : G ⧸ Subgroup.zpowers (γ i)) ≠ a) :
    Disjoint (range fun s => Φ (a' • l i' s)) (range fun s => Φ (a • l i s)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s', rfl⟩ ⟨s, hs⟩
  obtain ⟨rfl, hk⟩ := eq_of_smul_lift_eq T hc hl hγ (Φ.injective hs)
  exact h rfl hk.symm

include hS hc hdet hsgn hx hΔ hmem hl hγ hyp

/-- **The sides of a translate of a lift.** -/
theorem exists_sides_vecSide (i : κ) (k : G ⧸ Subgroup.zpowers (γ i)) :
    ∃ V W : Set ℍ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧
      V ∪ W = (range fun s => Φ (k.out • l i s))ᶜ ∧
      (range fun s => Φ (k.out • l i s)) ⊆ closure V ∧
      (range fun s => Φ (k.out • l i s)) ⊆ closure W ∧
      ∀ (i' : κ) (a : G) (b : C), (i' = i → (a : G ⧸ Subgroup.zpowers (γ i)) ≠ k) →
        ((range fun s => Φ (a • l i' s)) ⊆ V ↔
          vecSide ρ (γ i) y k (ρ a y *ᵥ endPlus (axisMat (ρ (γ i') y)) (logVec T B y b))) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨m, N, q, t, k₁, hN, ht, hm, hmv, -, hq, hk, -, hqA⟩ :=
    exists_lift_frame hS hc hdet hsgn hx hΔ hmem (hl i) (hγ i) k.out
  obtain ⟨V, W, hV, hW, hd, hVW, hmV, hmW, hside⟩ := exists_sides_of_cone hΔ hc hm hk
  have hrange : (range fun s => Φ (k.out • l i s)) = range m := by simp only [← hmv]
  refine ⟨V, W, hV, hW, hd, hrange ▸ hVW, hrange ▸ hmV, hrange ▸ hmW, fun i' a b hne => ?_⟩
  obtain ⟨m', N', g, t', k₂, hN', ht', hm', hmv', hmz', hg, hk', htr, hgA⟩ :=
    exists_lift_frame hS hc hdet hsgn hx hΔ hmem (hl i') (hγ i') a
  have hrange' : (range fun s => Φ (a • l i' s)) = range m' := by simp only [← hmv']
  have hdisj : Disjoint (range m') (range m) := by
    rw [← hrange, ← hrange']
    exact disjoint_range_smul_lift hc hl hγ T fun e => by rw [QuotientGroup.out_eq']; exact hne e
  have hun := axes_unlinked hΔ hc hm hm'
    (fun e => disjoint_left.1 hdisj (e ▸ mem_range_self 0) (mem_range_self 0)) hN hN' ht.ne'
    ht'.ne' hq hg hk hk'
  have h0010 : (q⁻¹ * g) 0 0 * (q⁻¹ * g) 1 0 ≠ 0 := fun e => hun.ne' (by
    linear_combination (q⁻¹ * g) 0 1 * (q⁻¹ * g) 1 1 * e)
  rw [hrange', subset_left_iff hV hW hd hVW hside hdisj ht' hg hmz' h0010]
  exact (vecSide_translate_iff_mul_neg hdet hsgn (hyp i') b hqA hgA).symm

/-- **No axis separates a component**: the other axes see two axes of lifts in the boundary of
one component on one side. -/
theorem vecSide_iff_of_component {R : Set ℍ} (hR : IsOpen R) (hconn : IsPreconnected R)
    (hfree : ∀ z ∈ R, (p ∘ Φ.symm) z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, (p ∘ Φ.symm) z ∈ ⋃ i, range (c i)) {i i' : κ}
    (hR' : (range fun s => Φ (l i' s)) ⊆ frontier R) {h : G}
    (hh : ∃ z ∈ R, Φ (h • Φ.symm z) ∈ R) (b : C) {k : G ⧸ Subgroup.zpowers (γ i)}
    (hk : i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
    (hk' : i = i' → k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) :
    vecSide ρ (γ i) y k (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) ↔
      vecSide ρ (γ i) y k (ρ h y *ᵥ endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨z, hz, hhz⟩ := hh
  obtain ⟨V, W, hV, hW, hd, hVW, -, -, hiff⟩ :=
    exists_sides_vecSide hS hc hdet hsgn hx hΔ hmem hl hγ hyp i k
  have hh' : (range fun s => Φ (h • l i' s)) ⊆ frontier R := by
    rintro _ ⟨s, rfl⟩
    simp only [holonomy_smul_eq hdet hsgn hx]
    refine smul_mem_frontier_of_mem hΔ hR hconn hfree hfr
      ((hmem _).2 ⟨h, mobVec_holonomy hdet hsgn h y⟩) hz ?_ (hR' ⟨s, rfl⟩)
    rwa [holonomy_smul_eq hdet hsgn hx, Φ.apply_symm_apply] at hhz
  have hne1 : i' = i → ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ k := fun e e' => hk e.symm e'.symm
  have hneh : i' = i → (h : G ⧸ Subgroup.zpowers (γ i)) ≠ k := fun e e' => hk' e.symm (by
    rw [← e']
    show _ = ((h * 1 : G) : G ⧸ Subgroup.zpowers (γ i))
    rw [mul_one])
  have hd1 : Disjoint (range fun s => Φ ((1 : G) • l i' s)) (range fun s => Φ (k.out • l i s)) :=
    disjoint_range_smul_lift hc hl hγ T fun e => by rw [QuotientGroup.out_eq']; exact hne1 e
  have hdh : Disjoint (range fun s => Φ (h • l i' s)) (range fun s => Φ (k.out • l i s)) :=
    disjoint_range_smul_lift hc hl hγ T fun e => by rw [QuotientGroup.out_eq']; exact hneh e
  have e1 := hiff i' 1 b hne1
  have eh := hiff i' h b hneh
  rw [show (fun s => Φ ((1 : G) • l i' s)) = fun s => Φ (l i' s) by simp] at e1 hd1
  have hone : vecSide ρ (γ i) y k (ρ 1 y *ᵥ endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) ↔
      vecSide ρ (γ i) y k (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) := by
    rcases map_one_eq_or_neg (ρ := fun g => ρ g y) (fun g => hdet g y)
      (fun a b => holonomy_mul hsgn a b y) with e | e <;> rw [e]
    · rw [one_mulVec]
    · rw [neg_mulVec, one_mulVec, ← neg_one_smul ℝ (endPlus _ _),
        vecSide_smul_vec _ _ _ _ (by norm_num)]
  have hside : ∀ {A : Set ℍ}, Disjoint A (range fun s => Φ (k.out • l i s)) → A ⊆ closure R →
      (R ⊆ V → A ⊆ V) ∧ (R ⊆ W → A ⊆ W) := by
    intro A hA hAR
    refine ⟨fun hRV a ha => ?_, fun hRW a ha => ?_⟩ <;>
      rcases (hVW ▸ disjoint_left.1 hA ha : a ∈ V ∪ W) with h | h
    · exact h
    · exact absurd h (disjoint_left.1 (hd.closure_left hW) (closure_mono hRV (hAR ha)))
    · exact absurd h (disjoint_left.1 (hd.symm.closure_left hV) (closure_mono hRW (hAR ha)))
    · exact h
  have hmk : ∀ s, (p ∘ Φ.symm) (Φ (k.out • l i s)) = turns (c i) s := fun s => by
    simp only [turns, Function.comp_apply, Φ.symm_apply_apply]
    rw [T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨k.out, rfl⟩, hl]
  have hRk : Disjoint R (range fun s => Φ (k.out • l i s)) := disjoint_right.2 (by
    rintro _ ⟨s, rfl⟩ hsR
    exact hfree _ hsR (by rw [hmk]; exact mem_iUnion.2 ⟨i, _, rfl⟩))
  rw [← hone, ← e1, ← eh]
  have h1c := hR'.trans frontier_subset_closure
  have hhc := hh'.trans frontier_subset_closure
  rcases subset_or_subset_of_sides hV hW hd hVW hconn hRk with hs | hs
  · exact ⟨fun _ => (hside hdh hhc).1 hs, fun _ => (hside hd1 h1c).1 hs⟩
  · exact ⟨fun e => absurd (e ⟨0, rfl⟩) fun h' =>
      disjoint_left.1 hd h' ((hside hd1 h1c).2 hs ⟨0, rfl⟩),
      fun e => absurd (e ⟨0, rfl⟩) fun h' =>
      disjoint_left.1 hd h' ((hside hdh hhc).2 hs ⟨0, rfl⟩)⟩

/-- **The components on the two sides of a curve.**  An element that keeps the left one and moves
the axis carries it to the left, and the axis is to the left of the translate; likewise on the
right. -/
theorem exists_left_right_components (i : κ) :
    ∃ Rl Rr : Set ℍ,
      (∀ R ∈ ({Rl, Rr} : Set (Set ℍ)), IsOpen R ∧ IsPreconnected R ∧ R.Nonempty ∧
        (∀ z ∈ R, (p ∘ Φ.symm) z ∉ ⋃ i, range (c i)) ∧
        (∀ z ∈ frontier R, (p ∘ Φ.symm) z ∈ ⋃ i, range (c i)) ∧
        (range fun s => Φ (l i s)) ⊆ frontier R) ∧
      ∀ (h : G) (b : C),
        h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) →
        ((∃ z ∈ Rl, Φ (h • Φ.symm z) ∈ Rl) →
          vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
              (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
            vecSide ρ (γ i) y (h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
              (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) ∧
        ((∃ z ∈ Rr, Φ (h • Φ.symm z) ∈ Rr) →
          ¬vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
              (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
            ¬vecSide ρ (γ i) y (h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
              (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) := by
  have : T2Space S := hS.isOfType.t2Space
  set k₀ : G ⧸ Subgroup.zpowers (γ i) := ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) with hk₀
  obtain ⟨V, W, hV, hW, hd, hVW, hlV, hlW, hiff⟩ :=
    exists_sides_vecSide hS hc hdet hsgn hx hΔ hmem hl hγ hyp i k₀
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (l i s), Φ.continuous.comp (l i).continuous⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by simp [m, turns, hl]
  have hrange : (range fun s => Φ (k₀.out • l i s)) = range m := by
    rw [range_smul_lift_eq hl hγ T (a := k₀.out) (a' := 1) (QuotientGroup.out_eq' k₀)]
    simp [m]
  rw [hrange] at hVW hlV hlW
  have hVl : Disjoint V (range m) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_left)
  have hWl : Disjoint W (range m) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_right)
  obtain ⟨Rl, h1, h2, h3, h4, h5, h6, hlne⟩ := exists_component_beside hΔ hc hm hVl hlV
  obtain ⟨Rr, h1', h2', h3', h4', h5', h6', hrne⟩ := exists_component_beside hΔ hc hm hWl hlW
  have hRV : Rl ⊆ V := (subset_or_subset_of_sides hV hW hd hVW h2
    (disjoint_range_of_free h4 hm)).resolve_right fun h =>
      disjoint_left.1 hd hlne.some_mem.2 (h hlne.some_mem.1)
  have hRW : Rr ⊆ W := (subset_or_subset_of_sides hV hW hd hVW h2'
    (disjoint_range_of_free h4' hm)).resolve_left fun h =>
      disjoint_left.1 hd (h hrne.some_mem.1) hrne.some_mem.2
  refine ⟨Rl, Rr, ?_, fun h b hne => ?_⟩
  · rintro R (rfl | rfl)
    exacts [⟨h1, h2, h3, h4, h5, h6⟩, ⟨h1', h2', h3', h4', h5', h6'⟩]
  set e := endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)
  have hmove : ∀ {h : G}, h • k₀ ≠ k₀ → ∀ {R : Set ℍ}, IsOpen R → IsPreconnected R →
      (∀ z ∈ R, (p ∘ Φ.symm) z ∉ ⋃ i, range (c i)) →
      (∀ z ∈ frontier R, (p ∘ Φ.symm) z ∈ ⋃ i, range (c i)) → range m ⊆ frontier R →
      (∃ z ∈ R, Φ (h • Φ.symm z) ∈ R) →
      (R ⊆ V → vecSide ρ (γ i) y k₀ (ρ h y *ᵥ e)) ∧
        (R ⊆ W → ¬vecSide ρ (γ i) y k₀ (ρ h y *ᵥ e)) := by
    intro h hne R hRo hRc hRf hRfr hRm ⟨z, hz, hhz⟩
    have hneh : i = i → (h : G ⧸ Subgroup.zpowers (γ i)) ≠ k₀ := fun _ e' => hne (by
      rw [hk₀]
      show ((h * 1 : G) : G ⧸ Subgroup.zpowers (γ i)) = _
      rw [mul_one, e'])
    have hh' : (range fun s => Φ (h • l i s)) ⊆ closure R := by
      rintro _ ⟨s, rfl⟩
      simp only [holonomy_smul_eq hdet hsgn hx]
      refine frontier_subset_closure (smul_mem_frontier_of_mem hΔ hRo hRc hRf hRfr
        ((hmem _).2 ⟨h, mobVec_holonomy hdet hsgn h y⟩) hz ?_ (hRm ⟨s, rfl⟩))
      rwa [holonomy_smul_eq hdet hsgn hx, Φ.apply_symm_apply] at hhz
    have hdh : Disjoint (range fun s => Φ (h • l i s)) (range m) := by
      rw [← hrange]
      exact disjoint_range_smul_lift hc hl hγ T fun e => by
        rw [QuotientGroup.out_eq']; exact hneh e
    rw [← hiff i h b hneh]
    refine ⟨fun hR a ha => ?_, fun hR hsub => ?_⟩
    · rcases (hVW ▸ disjoint_left.1 hdh ha : a ∈ V ∪ W) with h | h
      · exact h
      · exact absurd h (disjoint_left.1 (hd.closure_left hW) (closure_mono hR (hh' ha)))
    · exact disjoint_left.1 (hd.symm.closure_left hV) (closure_mono hR (hh' ⟨0, rfl⟩))
        (hsub ⟨0, rfl⟩)
  have hinv : vecSide ρ (γ i) y (h • k₀) e ↔ vecSide ρ (γ i) y k₀ (ρ h⁻¹ y *ᵥ e) := by
    rw [← vecSide_smul hdet hsgn y h k₀ (ρ h⁻¹ y *ᵥ e), mulVec_mulVec]
    rcases map_inv_eq_or_neg (ρ := fun g => ρ g y) (fun g => hdet g y)
      (fun a b => holonomy_mul hsgn a b y) h with e' | e' <;> rw [e']
    · rw [mul_adjugate, hdet, one_smul, one_mulVec]
    · rw [Matrix.mul_neg, mul_adjugate, hdet, one_smul, neg_mulVec, one_mulVec,
        ← neg_one_smul ℝ e, vecSide_smul_vec _ _ _ _ (by norm_num)]
  have hne' : h⁻¹ • k₀ ≠ k₀ := fun e' => hne (by rw [← inv_smul_eq_iff.1 e'])
  have hback : ∀ {R : Set ℍ}, (∃ z ∈ R, Φ (h • Φ.symm z) ∈ R) →
      ∃ z ∈ R, Φ (h⁻¹ • Φ.symm z) ∈ R := fun {R} ⟨z, hz, hhz⟩ =>
    ⟨_, hhz, by rwa [Φ.symm_apply_apply, inv_smul_smul, Φ.apply_symm_apply]⟩
  refine ⟨fun hh => ⟨(hmove hne h1 h2 h4 h5 h6 hh).1 hRV, hinv.2 ?_⟩,
    fun hh => ⟨(hmove hne h1' h2' h4' h5' h6' hh).2 hRW, fun hv => ?_⟩⟩
  · exact (hmove hne' h1 h2 h4 h5 h6 (hback hh)).1 hRV
  · exact (hmove hne' h1' h2' h4' h5' h6' (hback hh)).2 hRW (hinv.1 hv)

end Teichmuller.Penner
