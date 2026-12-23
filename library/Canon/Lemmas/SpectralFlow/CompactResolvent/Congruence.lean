/-
Congruences of self-adjoint operators with compact resolvent and their spectral flows.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Segment
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Congruences

A bounded invertible map `Φ : 𝓗 → 𝓗'` which carries the domain of `T` onto that of an operator
with compact resolvent gives the congruent operator `Φ* T Φ`, again with compact resolvent and
with the image of the kernel as kernel.  The spectrum changes, but along a path of congruences
the kernels keep their dimension, so the spectral flows of congruent families agree.

## Main definitions and results

* `SpectralFlow.CompactResolvent.congruence`: the congruent operator.
* `SpectralFlow.CompactResolvent.compactResolvent_congruence`: it has compact resolvent.
* `SpectralFlow.CompactResolvent.segmentFlow_eq_of_homotopy`: homotopies with kernels of constant
  dimension at both ends keep the flow.
* `SpectralFlow.CompactResolvent.segmentFlow_congruence_path`: so do paths of congruences.
* `SpectralFlow.CompactResolvent.segmentFlow_congruence_isometry`: isometries keep the flow.
-/

open Module Filter Topology Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X X' 𝓗 𝓗' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A flow along a segment in the image of an affine map is a flow along the segment. -/
theorem segmentFlow_comp_affineMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : X →L[ℝ] 𝓗) (S : Y → X →L[ℝ] 𝓗) (f : Z →ᵃ[ℝ] Y) (x y : Z) :
    segmentFlow j (fun z => S (f z)) x y = segmentFlow j S (f x) (f y) := by
  simp only [segmentFlow, AffineMap.apply_lineMap]

/-- The flow along a segment depends only on the operators over the segment. -/
theorem segmentFlow_congr (j : X →L[ℝ] 𝓗) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Y → X →L[ℝ] 𝓗} {S' : Z → X →L[ℝ] 𝓗} {x y : Y} {x' y' : Z}
    (h : ∀ t : ℝ, S (lineMap x y t) = S' (lineMap x' y' t)) :
    segmentFlow j S x y = segmentFlow j S' x' y' := by
  simp only [segmentFlow, h]

namespace CompactResolvent

variable [CompleteSpace 𝓗] [CompleteSpace 𝓗']

/-- The operator `Φ* T Φ`. -/
def congruence (T : X' →L[ℝ] 𝓗') (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') : X →L[ℝ] 𝓗 :=
  adjoint Φ ∘L T ∘L ΦX

theorem inner_congruence_left (T : X' →L[ℝ] 𝓗') (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') (a : X)
    (y : 𝓗) : ⟪congruence T Φ ΦX a, y⟫ = ⟪T (ΦX a), Φ y⟫ :=
  adjoint_inner_left Φ y _

/-- A congruence with continuous data is continuous. -/
theorem _root_.ContinuousOn.congruence {Z : Type*} [TopologicalSpace Z] {T : Z → X' →L[ℝ] 𝓗'}
    {Φ : Z → 𝓗 →L[ℝ] 𝓗'} {ΦX : Z → X →L[ℝ] X'} {s : Set Z} (hT : ContinuousOn T s)
    (hΦ : ContinuousOn Φ s) (hΦX : ContinuousOn ΦX s) :
    ContinuousOn (fun z => SpectralFlow.CompactResolvent.congruence (T z) (Φ z) (ΦX z)) s :=
  ((adjoint : (𝓗 →L[ℝ] 𝓗') ≃ₗᵢ⋆[ℝ] _).continuous.comp_continuousOn hΦ).clm_comp
    (hT.clm_comp hΦX)

/-- The adjoint of an invertible map is injective. -/
theorem injective_adjoint_of_surjective {Φ : 𝓗 →L[ℝ] 𝓗'} (hΦ : Function.Surjective Φ) :
    Function.Injective (adjoint Φ) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨x, hx⟩ := hΦ y
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  nth_rw 2 [← hx]
  rw [← adjoint_inner_left, hy, inner_zero_left]

/-- The kernel of a congruence is the preimage of the kernel. -/
theorem eigenspace_congruence_zero {j : X →L[ℝ] 𝓗} {j' T : X' →L[ℝ] 𝓗'} (Φ : 𝓗 ≃L[ℝ] 𝓗')
    (ΦX : X ≃L[ℝ] X') (hj : ∀ a, j' (ΦX a) = Φ (j a)) (hinj' : Function.Injective j') :
    eigenspace (toPMap j (congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X'))) 0 =
      (eigenspace (toPMap j' T) 0).map (Φ.symm.toLinearEquiv : 𝓗' →ₗ[ℝ] 𝓗) := by
  have hinj : Function.Injective j := fun a b h => ΦX.injective (hinj' (by rw [hj, hj, h]))
  rw [eigenspace_toPMap hinj, eigenspace_toPMap hinj', ← Submodule.map_comp]
  have hadj := injective_adjoint_of_surjective (Φ := (Φ : 𝓗 →L[ℝ] 𝓗')) Φ.surjective
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, zero_smul, sub_zero, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ΦX a, hadj (ha.trans (map_zero _).symm), by rw [hj, Φ.symm_apply_apply]⟩
  · rintro ⟨a', ha, rfl⟩
    obtain ⟨a, rfl⟩ := ΦX.surjective a'
    exact ⟨a, by simp [congruence, ha], by rw [hj, Φ.symm_apply_apply]⟩

/-- A congruence keeps the dimension of the kernel. -/
theorem eigenCount_congruence_zero {j : X →L[ℝ] 𝓗} {j' T : X' →L[ℝ] 𝓗'} (Φ : 𝓗 ≃L[ℝ] 𝓗')
    (ΦX : X ≃L[ℝ] X') (hj : ∀ a, j' (ΦX a) = Φ (j a)) (hinj' : Function.Injective j') :
    eigenCount (toPMap j (congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X'))) {0} =
      eigenCount (toPMap j' T) {0} := by
  unfold eigenCount
  rw [← Icc_self (0 : ℝ), spectralSubspace_Icc_self, spectralSubspace_Icc_self,
    eigenspace_congruence_zero Φ ΦX hj hinj']
  exact LinearEquiv.finrank_map_eq Φ.symm.toLinearEquiv _

variable [CompleteSpace X] [CompleteSpace X']

omit [CompleteSpace X] in
/-- **A congruent operator has compact resolvent.** -/
theorem compactResolvent_congruence {j : X →L[ℝ] 𝓗} {j' T : X' →L[ℝ] 𝓗'}
    (h : CompactResolvent j' T) (Φ : 𝓗 ≃L[ℝ] 𝓗') (ΦX : X ≃L[ℝ] X')
    (hj : ∀ a, j' (ΦX a) = Φ (j a)) :
    CompactResolvent j (congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X')) := by
  have hΦ : ∀ a, j a = Φ.symm (j' (ΦX a)) := fun a => by rw [hj, Φ.symm_apply_apply]
  have hcpt : IsCompactOperator j := by
    rw [show j = (Φ.symm : 𝓗' →L[ℝ] 𝓗) ∘L j' ∘L (ΦX : X →L[ℝ] X') from
      ContinuousLinearMap.ext hΦ]
    exact (h.isCompactOperator.comp_clm (ΦX : X →L[ℝ] X')).clm_comp (Φ.symm : 𝓗' →L[ℝ] 𝓗)
  have hinj : Function.Injective j := fun a b hab =>
    ΦX.injective (h.injective (by rw [hj, hj, hab]))
  have hsymm : ∀ a b, ⟪congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') a, j b⟫ =
      ⟪j a, congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') b⟫ := fun a b => by
    rw [inner_congruence_left, real_inner_comm _ (j a), inner_congruence_left]
    simp only [ContinuousLinearEquiv.coe_coe, ← hj]
    rw [h.symm, real_inner_comm]
  -- the adjoint is invertible
  set Ψ : 𝓗 →L[ℝ] 𝓗' := adjoint (Φ.symm : 𝓗' →L[ℝ] 𝓗) with hΨ
  have hΨΦ : ∀ y, adjoint (Φ : 𝓗 →L[ℝ] 𝓗') (Ψ y) = y := fun y => by
    refine ext_inner_right ℝ fun z => ?_
    rw [adjoint_inner_left, hΨ, adjoint_inner_left]
    simp
  have hadj : Function.Bijective (adjoint (Φ : 𝓗 →L[ℝ] 𝓗')) :=
    ⟨injective_adjoint_of_surjective Φ.surjective, fun y => ⟨Ψ y, hΨΦ y⟩⟩
  set K : X' →L[ℝ] 𝓗' := Ψ ∘L j ∘L (ΦX.symm : X' →L[ℝ] X) with hK
  have hKc : IsCompactOperator K := (hcpt.comp_clm (ΦX.symm : X' →L[ℝ] X)).clm_comp Ψ
  have hKs : ∀ a b, ⟪K a, j' b⟫ = ⟪j' a, K b⟫ := fun a b => by
    obtain ⟨a, rfl⟩ := ΦX.surjective a
    obtain ⟨b, rfl⟩ := ΦX.surjective b
    simp only [hK, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hj, hΨ]
    rw [adjoint_inner_left, adjoint_inner_right]
    simp
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le
  have hbound : ∃ C', 0 ≤ C' ∧ ∀ a, ‖a‖ ≤
      C' * (‖congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') a‖ + ‖j a‖) := by
    refine ⟨‖(ΦX.symm : X' →L[ℝ] X)‖ * C * (‖Ψ‖ + ‖(Φ : 𝓗 →L[ℝ] 𝓗')‖), by positivity,
      fun a => ?_⟩
    set S := congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') with hS
    have h1 : T (ΦX a) = Ψ (S a) := hadj.1 (by rw [hΨΦ]; rfl)
    have h2 : ‖T (ΦX a)‖ + ‖j' (ΦX a)‖ ≤
        (‖Ψ‖ + ‖(Φ : 𝓗 →L[ℝ] 𝓗')‖) * (‖S a‖ + ‖j a‖) := by
      rw [h1, hj]
      have h3 := Ψ.le_opNorm (S a)
      have h4 := (Φ : 𝓗 →L[ℝ] 𝓗').le_opNorm (j a)
      simp only [ContinuousLinearEquiv.coe_coe] at h4
      nlinarith [norm_nonneg (S a), norm_nonneg (j a), norm_nonneg Ψ,
        norm_nonneg (Φ : 𝓗 →L[ℝ] 𝓗')]
    calc ‖a‖ = ‖(ΦX.symm : X' →L[ℝ] X) (ΦX a)‖ := by simp
      _ ≤ ‖(ΦX.symm : X' →L[ℝ] X)‖ * ‖ΦX a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(ΦX.symm : X' →L[ℝ] X)‖ *
          (C * ((‖Ψ‖ + ‖(Φ : 𝓗 →L[ℝ] 𝓗')‖) * (‖S a‖ + ‖j a‖))) :=
        mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left h2 hC0)) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨C', hC0', hC'⟩ := hbound
  obtain ⟨c, hc, hcn⟩ := (Set.Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (finite_setOf_eigenvalue hcpt hinj hsymm hC0' hC' 0 1)
  refine ⟨hcpt, hinj, hsymm, ?_⟩
  have hinjc : Function.Injective (congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - c • j) :=
    injective_sub_smul_iff.2 fun hex => hcn ⟨hc, hex⟩
  refine ⟨c, ?_⟩
  have heq : ⇑(congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - c • j) =
      adjoint (Φ : 𝓗 →L[ℝ] 𝓗') ∘ ⇑(T + -c • K) ∘ ΦX := by
    funext a
    simp [congruence, hK, hΨΦ, sub_eq_add_neg]
  rw [heq] at hinjc ⊢
  have hinjT : Function.Injective ⇑(T + -c • K) :=
    Function.Injective.of_comp_right hinjc.of_comp ΦX.surjective
  have hbij : Function.Bijective ⇑(T + -c • K) := by
    have hK' : ∀ a b, ⟪(-c • K) a, j' b⟫ = ⟪j' a, (-c • K) b⟫ := fun a b => by
      simp [real_inner_smul_left, real_inner_smul_right, hKs]
    have hT0 : T + -c • K - (0 : ℝ) • j' = T + -c • K := by simp
    rw [← hT0] at hinjT ⊢
    exact (h.add (hKc.smul (-c)) hK').bijective_of_injective hinjT
  exact hadj.comp (hbij.comp ΦX.bijective)

omit [CompleteSpace 𝓗'] [CompleteSpace X'] in
/-- **Homotopies keep the flow along segments** if the kernels at both ends keep their dimension. -/
theorem segmentFlow_eq_of_homotopy {j : X →L[ℝ] 𝓗} {G : ℝ × Y → X →L[ℝ] 𝓗} {C : Set Y}
    (hC : Convex ℝ C) (hG : ContinuousOn G (Icc 0 1 ×ˢ C))
    (hcr : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ C, CompactResolvent j (G q)) {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hker : ∀ z ∈ ({x, y} : Set Y), ∀ θ ∈ Icc (0 : ℝ) 1,
      eigenCount (toPMap j (G (θ, z))) {0} = eigenCount (toPMap j (G (0, z))) {0}) :
    segmentFlow j (fun z => G (0, z)) x y = segmentFlow j (fun z => G (1, z)) x y := by
  have hC' : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ C) := (convex_Icc 0 1).prod hC
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrow : ∀ θ : ℝ, segmentFlow j (fun z => G (θ, z)) x y = segmentFlow j G (θ, x) (θ, y) :=
    fun θ => segmentFlow_congr j fun t => congrArg G
      (Prod.ext (by simp [lineMap_apply_module, ← add_mul]) (by simp [lineMap_apply_module]))
  have hedge : ∀ z ∈ C, z ∈ ({x, y} : Set Y) → segmentFlow j G (0, z) (1, z) = 0 := by
    intro z hz hzxy
    refine segmentFlow_eq_zero hC' hG hcr ⟨h0, hz⟩ ⟨h1, hz⟩ fun t ht => ?_
    rw [show lineMap ((0 : ℝ), z) ((1 : ℝ), z) t = (t, z) from
      Prod.ext (by simp [lineMap_apply_module]) (by simp [lineMap_apply_module, ← add_smul])]
    exact hker z hzxy t ht
  have ha := segmentFlow_add hC' hG hcr (x := (0, x)) (y := (1, x)) (z := (1, y)) ⟨h0, hx⟩ ⟨h1, hx⟩
    ⟨h1, hy⟩
  have hb := segmentFlow_add hC' hG hcr (x := (0, x)) (y := (0, y)) (z := (1, y)) ⟨h0, hx⟩ ⟨h0, hy⟩
    ⟨h1, hy⟩
  rw [hedge x hx (mem_insert _ _), zero_add] at ha
  rw [hedge y hy (mem_insert_of_mem _ rfl), add_zero] at hb
  rw [hrow, hrow, ha, hb]

/-- **Congruences along a path keep the flow along segments.** -/
theorem segmentFlow_congruence_path {j : X →L[ℝ] 𝓗} {j' : X' →L[ℝ] 𝓗'}
    {S : Y → X' →L[ℝ] 𝓗'} {C : Set Y} (hC : Convex ℝ C) (hS : ContinuousOn S C)
    (hcr : ∀ p ∈ C, CompactResolvent j' (S p)) (Φ : ℝ → 𝓗 →L[ℝ] 𝓗') (ΦX : ℝ → X →L[ℝ] X')
    (hΦ : ContinuousOn Φ (Icc 0 1)) (hΦX : ContinuousOn ΦX (Icc 0 1))
    (hbij : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ θ) ∧ Function.Bijective (ΦX θ))
    (hj : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a, j' (ΦX θ a) = Φ θ (j a))
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow j (fun p => congruence (S p) (Φ 0) (ΦX 0)) x y =
      segmentFlow j (fun p => congruence (S p) (Φ 1) (ΦX 1)) x y := by
  have hE : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ (e : 𝓗 ≃L[ℝ] 𝓗') (eX : X ≃L[ℝ] X'),
      (e : 𝓗 →L[ℝ] 𝓗') = Φ θ ∧ (eX : X →L[ℝ] X') = ΦX θ ∧ ∀ a, j' (eX a) = e (j a) := fun θ hθ =>
    ⟨ContinuousLinearEquiv.ofBijective (Φ θ) (LinearMap.ker_eq_bot.2 (hbij θ hθ).1.1)
        (LinearMap.range_eq_top.2 (hbij θ hθ).1.2),
      ContinuousLinearEquiv.ofBijective (ΦX θ) (LinearMap.ker_eq_bot.2 (hbij θ hθ).2.1)
        (LinearMap.range_eq_top.2 (hbij θ hθ).2.2),
      ContinuousLinearMap.ext fun _ => rfl, ContinuousLinearMap.ext fun _ => rfl,
      fun a => hj θ hθ a⟩
  refine segmentFlow_eq_of_homotopy (G := fun q : ℝ × Y => congruence (S q.2) (Φ q.1) (ΦX q.1))
    hC ?_ (fun q hq => ?_) hx hy fun z hz θ hθ => ?_
  · exact ContinuousOn.congruence (hS.comp continuousOn_snd fun q hq => hq.2)
      (hΦ.comp continuousOn_fst fun q hq => hq.1) (hΦX.comp continuousOn_fst fun q hq => hq.1)
  · obtain ⟨e, eX, h1, h2, h3⟩ := hE q.1 hq.1
    simp only [← h1, ← h2]
    exact compactResolvent_congruence (hcr _ hq.2) e eX h3
  · have hzC : z ∈ C := by rcases hz with rfl | rfl <;> assumption
    have key : ∀ θ ∈ Icc (0 : ℝ) 1, eigenCount (toPMap j (congruence (S z) (Φ θ) (ΦX θ))) {0} =
        eigenCount (toPMap j' (S z)) {0} := fun θ hθ => by
      obtain ⟨e, eX, h1, h2, h3⟩ := hE θ hθ
      rw [← h1, ← h2]
      exact eigenCount_congruence_zero e eX h3 (hcr z hzC).injective
    exact (key θ hθ).trans (key 0 ⟨le_rfl, zero_le_one⟩).symm

omit [CompleteSpace X] in
/-- **Isometries keep the flow along segments.** -/
theorem segmentFlow_congruence_isometry {j : X →L[ℝ] 𝓗} {j' : X' →L[ℝ] 𝓗'}
    {S : Y → X' →L[ℝ] 𝓗'} {C : Set Y} (hC : Convex ℝ C) (hS : ContinuousOn S C)
    (hcr : ∀ p ∈ C, CompactResolvent j' (S p)) (W : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (WX : X ≃L[ℝ] X')
    (hj : ∀ a, j' (WX a) = W (j a)) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow j (fun p => congruence (S p) (W : 𝓗 →L[ℝ] 𝓗') (WX : X →L[ℝ] X')) x y =
      segmentFlow j' S x y := by
  have hinj : Function.Injective j := fun a b h =>
    WX.injective ((hcr x hx).injective (by rw [hj, hj, h]))
  have hW : ∀ y, W (adjoint (W : 𝓗 →L[ℝ] 𝓗') y) = y := fun y => by
    refine ext_inner_right ℝ fun z => ?_
    obtain ⟨z, rfl⟩ := W.surjective z
    rw [LinearIsometryEquiv.inner_map_map, adjoint_inner_left]
    rfl
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  refine segmentFlow_eq (IsSpectralFlow.congr_family
    (D := fun t => toPMap j (congruence (S (lineMap x y (c t))) (W : 𝓗 →L[ℝ] 𝓗') (WX : X →L[ℝ] X')))
    (fun t ht => by rw [hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map (D := fun t => toPMap j' (S (lineMap x y (c t))))
    W.symm.toLinearEquiv (fun t μ => ?_)
    ((isSpectralFlow_segmentFlow hC hS hcr hx hy).congr_family fun t ht => by rw [hc t ht])
  refine eigenspace_toPMap_map (hcr x hx).injective hinj WX.symm.toLinearEquiv _ (fun a => ?_)
    (fun a => ?_) W.symm.injective μ
  · obtain ⟨a, rfl⟩ := WX.surjective a
    simp [hj]
  · obtain ⟨a, rfl⟩ := WX.surjective a
    refine W.injective ?_
    simp [congruence]

end CompactResolvent

end SpectralFlow
