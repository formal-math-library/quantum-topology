import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.Proportional
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.SimpleForm
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightCohomology
import Canon.Lemmas.Unicity.Density

/-!
# Brackets of the rows of a bundle induced from a torus bundle

At a point of a torsor an adjoint row is a vector of the Lie algebra, and the derivation of a row
acts on the other rows by the bracket. So a functional on the first cohomology of the adjoint bundle
that lives on the simple roots, and is not zero on any of them, moves under all rows of positive
roots.

## Main definition

* `SatakeTheory.CoarseFunctor.rowVector`: the vector of an adjoint row at a point.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_rows_of_section`: the rows of a torsor with a section.
* `SatakeTheory.CoarseFunctor.rowVector_mapRows`: the bracket.
* `SatakeTheory.CoarseFunctor.eq_zero_of_forall_mapRows_eq_zero`
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule RightComodule.IsAlgebraCoaction WithConv
open BunUnipotent ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor IsReductive Pinning PointDerivation adjointCoact adjointComodule
  antipode)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Section

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}

/-- Rows of a torsor with a section are determined by their values on it, and these are
arbitrary. -/
theorem bijective_rows_of_section (hc : FDComod.IsComatrix (k := k) c) (s : T.A →ₐ[B] B) :
    Function.Bijective fun (v : T.rows c) (j : Fin n) ↦ s ((v : Fin n → T) j) := by
  obtain ⟨φ, hφ⟩ := AffineTorsor.exists_hom_unit_of_section T s
  have h₁ (a : T) : a = Algebra.TensorProduct.lift (T.baseMap.comp (s.restrictScalars k))
      φ.toAlgHom (fun _ _ ↦ .all _ _) (T.coaction.coact a) := by
    have h := (DFunLike.congr_fun hφ a).symm
    rwa [RightComodule.IsAlgebraCoaction.act_apply] at h
  refine ⟨fun v w h ↦ Subtype.ext (funext fun j ↦ ?_), fun w ↦ ?_⟩
  · rw [h₁ ((v : Fin n → T) j), h₁ ((w : Fin n → T) j),
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j,
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    exact congrArg (T.baseMap · * _) (congrFun h i)
  · have h₂ : toConv ((s.restrictScalars k).comp φ.toAlgHom) = 1 := by
      refine (T.isTorsor.existsUnique_act_eq (s.restrictScalars k) (s.restrictScalars k)
        fun _ ↦ rfl).unique ?_ (T.isAlgebraCoaction.act_one _)
      have h := T.isAlgebraCoaction.comp_act (s.restrictScalars k)
        (T.baseMap.comp (s.restrictScalars k)) (AffineTorsor.homPoint φ : WithConv (H →ₐ[k] T.A))
      rw [hφ] at h
      exact (congrArg (T.isAlgebraCoaction.act · _) (AlgHom.ext fun a ↦
        (s.commutes (s a)).symm)).trans h.symm
    have h₂ (i j) : s (φ.toAlgHom (c i j)) = if i = j then 1 else 0 := by
      refine (DFunLike.congr_fun (congrArg WithConv.ofConv h₂) (c i j)).trans ?_
      rw [AlgHom.convOne_apply, hc.2]
      split_ifs <;> simp
    refine ⟨⟨fun j ↦ ∑ i, w i • φ.toAlgHom (c i j),
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_⟩, funext fun j ↦ ?_⟩
    · have h₃ (i) : T.coaction.coact (w i • φ.toAlgHom (c i j)) =
          ∑ l, (w i • φ.toAlgHom (c i l)) ⊗ₜ c l j := by
        have h := (T.isAlgebraCoaction.isEquivariant_mulLeft
          (T.isTorsor.isInvariantOver (w i))).apply (φ.toAlgHom (c i j))
        rw [Algebra.smul_def]
        refine h.symm.trans ?_
        rw [show T.coaction.coact (φ.toAlgHom (c i j)) = _ from (φ.isEquivariant.apply _).symm,
          show (AffineTorsor.unit k H).coaction.coact (c i j) = _ from hc.1 i j]
        simp [Algebra.smul_def]
      simp only [map_sum, h₃, sum_tmul]
      exact Finset.sum_comm
    · simp [h₂]

end Section

section Vector

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}
  (b : Module.Basis (Fin n) k (PointDerivation k H)) (x : T.A →ₐ[k] k)

/-- The vector of the Lie algebra that an adjoint row gives at a point of a torsor. -/
def rowVector : T.rows c →ₗ[k] PointDerivation k H :=
  b.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun j ↦ x.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ
    (T.rows c).subtype.restrictScalars k

/-- The coordinates of the vector are the values of the row. -/
theorem rowVector_apply (v : T.rows c) : rowVector b x v = ∑ j, x ((v : Fin n → T) j) • b j :=
  b.equivFun_symm_apply _

variable [Algebra.FiniteType k H] {b} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The derivation of an adjoint row acts on adjoint rows by the opposite of the bracket. -/
theorem rowVector_mapRows (v w : T.rows fun i j ↦ antipode k (d j i)) :
    rowVector b x ((adjointDerivation T hd v).2.mapRows w) =
      -⁅rowVector b x v, rowVector b x w⁆ := by
  have h₁ (l i) : ⁅b l, b i⁆ = ∑ j, PointDerivation.toForm k H (b l) (d j i) • b j := by
    refine (HopfAlgebra.lieAction_adjointComodule _ _).symm.trans
      ((congrArg (fun z ↦ TensorProduct.rid k _ (LinearMap.lTensor _ _ z)) (hd i)).trans ?_)
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  have h₂ (j) : x ((((adjointDerivation T hd v).2.mapRows w : T.rows _) : Fin n → T) j) =
      ∑ i, ∑ l, x ((w : Fin n → T) i) * x ((v : Fin n → T) l) *
        -PointDerivation.toForm k H (b l) (d j i) := by
    show x ((adjointDerivation T hd v).1 ((w : Fin n → T) j)) = _
    rw [adjointDerivation_apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j]
    simp [formOfRow_apply, Finset.mul_sum, PointDerivation.toForm_antipode, mul_assoc, mul_comm]
  simp only [rowVector_apply, h₂, sum_lie, lie_sum, smul_lie, lie_smul, h₁, Finset.sum_smul,
    Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [mul_neg, neg_smul, mul_assoc]

variable {Λ : Type u} [IsAlgClosed k] [CharZero k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong P.torus (AlgHom.id k B) T U)

include hd in
/-- Rows of a weight give vectors of the opposite weight. -/
theorem rowVector_mem_weightSpace (y : U.A →ₐ[k] k) {α : Λ}
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ (-α)) :
    rowVector b (y.comp r.toAlgHom) v ∈ P.weightSpace α := by
  refine P.mem_weightSpace_iff_forall_lie.2 (HopfAlgebra.mem_weightSpace_adjointComodule_iff.1 ?_)
  have h (i : Fin n) : ∑ j, y (r.toAlgHom ((v : Fin n → T) j)) • P.torus (d i j) =
      y (r.toAlgHom ((v : Fin n → T) i)) • AddMonoidAlgebra.single α 1 := by
    have h := congrArg (fun z ↦ TensorProduct.lid k _ (TensorProduct.map y.toLinearMap
      (antipode k) z)) ((IsWeightLine.coact_toAlgHom r v i).symm.trans (hv i))
    have hS (a : AddMonoidAlgebra k Λ) : antipode k (antipode k a) = a := by
      induction a using AddMonoidAlgebra.induction_linear <;>
        simp_all [AddMonoidAlgebra.antipode_single]
    simpa [AddMonoidAlgebra.antipode_single, hS] using h
  show LinearMap.lTensor (PointDerivation k H) (P.torus : H →ₗ[k] AddMonoidAlgebra k Λ)
    (adjointCoact k H (rowVector b (y.comp r.toAlgHom) v)) =
      rowVector b (y.comp r.toAlgHom) v ⊗ₜ AddMonoidAlgebra.single α 1
  rw [rowVector_apply, map_sum, map_sum, sum_tmul]
  simp only [map_smul, hd, map_sum, LinearMap.lTensor_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← tmul_smul, ← tmul_sum]
  refine (congrArg (b i ⊗ₜ ·) (h i)).trans ?_
  rw [tmul_smul, smul_tmul']
  rfl

include hd in
/-- Sums of rows of weights give sums of vectors of the opposite weights. -/
theorem rowVector_mem_iSup_weightSpace (y : U.A →ₐ[k] k) {S : Set Λ}
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ ⨆ α ∈ S, weightRows r _ (-α)) :
    rowVector b (y.comp r.toAlgHom) v ∈ ⨆ α ∈ S, P.weightSpace α := by
  rw [iSup_subtype'] at hv
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => exact (map_add (rowVector b _) v w).symm ▸ add_mem hv hw
  | mem α v hv => exact Submodule.mem_iSup_of_mem α.1 (Submodule.mem_iSup_of_mem α.2
      (rowVector_mem_weightSpace hd r y hv))

end Vector

section Line

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ} {d : Fin m → Fin m → H}
  {α : Λ} {ε l : Fin m → k} {t : Multiplicative Λ →* C.A} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r : FamilyAlong π T U)
  (F : U.Frame (TwoChartTorsor.torusTransition t))

/-- Values of multiples of rows. -/
theorem overlapValue_smul {c : Fin m → Fin m → H} (l : Fin m → k) (a : C.A) (v : T.P.rows c) :
    overlapValue r F l ((1 ⊗ₜ a : k ⊗[k] C.A) • v) = a * overlapValue r F l v := by
  refine (congrArg (Algebra.TensorProduct.lid k C.A)
    (map_smul (rowValue r.hom F.over₀ l) (1 ⊗ₜ a : k ⊗[k] C.A) v)).trans ?_
  rw [smul_eq_mul, map_mul, Algebra.TensorProduct.lid_tmul, one_smul]
  rfl

/-- A functional on the first cohomology of a bundle is, on the rows of a weight with one line of
vectors, one on the first cohomology of the line. -/
theorem IsWeightLine.exists_functional (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) {θ : (T.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (hθ : ∀ x, θ (T.cech _ 0 x) = 0) : ∃ f : C.A →ₗ[k] k,
      (∀ v ∈ weightRows r.hom _ (-α), θ v = f (overlapValue r F l v)) ∧
        (∀ a, f (C.i₀ a) = 0) ∧ ∀ a, f (t (Multiplicative.ofAdd α) * C.i₁ a) = 0 := by
  obtain ⟨u, hu, hu'⟩ := h.exists_rowValue_eq r.hom hd F.over₀ 1
  let g : C.A →ₗ[k] T.P.rows fun i j ↦ antipode k (d j i) :=
    (LinearMap.toSpanSingleton (k ⊗[k] C.A) _ u).restrictScalars k ∘ₗ
      (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).toLinearMap
  have hg (a) : g a ∈ weightRows r.hom _ (-α) := Submodule.smul_mem _ _ hu
  have hg' (a) : overlapValue r F l (g a) = a := by
    refine (overlapValue_smul r F l a u).trans ?_
    rw [overlapValue, LinearMap.comp_apply, LinearMap.restrictScalars_apply, hu',
      AlgEquiv.toLinearMap_apply, map_one, mul_one]
  have h₁ (x) : θ (g (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
      (t (Multiplicative.ofAdd α)) x)) = 0 := by
    obtain ⟨y, hy⟩ := (h.mem_range_cech_iff r F hd (hg _)).2 ⟨x, (hg' _).symm⟩
    rw [← hy, hθ]
  refine ⟨θ ∘ₗ g, fun v hv ↦ congrArg θ (sub_eq_zero.1 (h.eq_zero r.hom hd F.over₀
    (sub_mem hv (hg _)) ?_)), fun a ↦ ?_, fun a ↦ ?_⟩
  · refine (Algebra.TensorProduct.lid k C.A).injective
      ((map_sub (overlapValue r F l) _ _).trans ?_)
    rw [hg', sub_self, map_zero]
  · simpa [lineDifference] using h₁ (a, 0)
  · simpa [lineDifference] using h₁ (0, a)

/-- The value of a form of a weight is zero on the rows of the other weights. -/
theorem IsWeightLine.overlapValue_eq_zero (h : IsWeightLine π d α ε l) {χ : Λ} (hχ : χ ≠ -α)
    {v : T.P.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r.hom _ χ) :
    overlapValue r F l v = 0 := by
  have h₁ : ∑ i, l i • r.hom.toAlgHom ((v : Fin m → T.P) i) ∈ torusWeight U.P χ :=
    Submodule.sum_mem _ fun i _ ↦ by
      rw [← algebraMap_smul (k ⊗[k] C.A)]
      exact Submodule.smul_mem _ _ (hv i)
  have h₂ := (reynolds_apply _ _ _).symm.trans (weightPart_eq_self (h.sum_mem_torusWeight r.hom v))
  rw [show U.P.coaction.coact _ = _ from h₁, LinearMap.lTensor_tmul, characterCoefficient_single,
    if_neg hχ, tmul_zero, map_zero] at h₂
  refine (congrArg (Algebra.TensorProduct.lid k C.A) (congrArg F.over₀ h₂.symm)).trans ?_
  rw [map_zero, map_zero]

/-- The form of a weight is zero on vectors of other weights. -/
theorem IsWeightLine.sum_mul_eq_zero (h : IsWeightLine π d α ε l) {M : FDComod k H}
    {b : Module.Basis (Fin m) k M} (hd : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ d i j) {χ : Λ}
    (hχ : χ ≠ α) {ξ : M} (hξ : ξ ∈ FDComod.weightSpace π M χ) : ∑ j, l j * b.repr ξ j = 0 := by
  classical
  have h₁ (i) : ε i * ∑ j, l j * b.repr ξ j = 0 := by
    have h₁ := congrArg (b.repr · i) (FDComod.act_weightFunctional_eq π M hξ α)
    rw [if_neg hχ, FDComod.act_apply, ← b.sum_repr ξ, map_sum] at h₁
    simp only [map_smul, hd, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, b.repr_self,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] at h₁
    refine Eq.trans ?_ h₁
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show FDComod.weightFunctional π α (d i j) = _ from h.coefficient i j]
    ring
  rw [← one_mul (∑ j, _), ← h.sum_mul, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, h₁, mul_zero]

end Line

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ} {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
  (r₀ : FamilyAlong P.torus T₀ U₀) {t : Multiplicative Λ →* C.A}
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition t)) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG F₀ in
/-- **A functional on the simple roots moves under all rows of positive roots.** -/
theorem eq_zero_of_forall_mapRows_eq_zero {θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (hθ : ∀ x, θ (T₀.cech _ 0 x) = 0)
    (h₁ : ∀ α ∈ P.simpleRoots, ∃ v ∈ weightRows r₀.hom _ (-α), θ v ≠ 0)
    (h₀ : ∀ χ, -χ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ χ, θ v = 0)
    {e : T₀.P.rows fun i j ↦ antipode k (d j i)}
    (he : e ∈ ⨆ α ∈ P.positiveRoots, weightRows r₀.hom _ (-α))
    (h : ∀ v, θ ((adjointDerivation T₀.P hd e).2.mapRows v) = 0) : e = 0 := by
  obtain ⟨I, _, R, D, β, hβ, -⟩ := P.toBorelTorus.exists_rootDecomposition hG
  have hs : P.simpleRoots = R.root '' β.support := D.simpleRoots_eq hβ
  have hc : FDComod.IsComatrix (k := k) d := isComatrix_of_coact (M := adjointComodule k H) hd
  have hl (i : I) : ∃ l, IsWeightLine P.torus d (R.root i) (b.repr (D.rootVec i)) l :=
    exists_isWeightLine (M := adjointComodule k H) hd (D.rootVec_ne_zero i)
      (D.rootVec_mem_weightSpace i) fun ξ hξ ↦ by
        rw [D.weightSpace_root] at hξ
        exact Submodule.mem_span_singleton.1 hξ
  choose l hl using hl
  choose f hf hf₀ hf₁ using fun i ↦ (hl i).exists_functional r₀ F₀ hc hθ
  have hθ' (v) : θ v = ∑ i : β.support, f i (overlapValue r₀ F₀ (l i) v) := by
    have hv : v ∈ ⨆ χ, weightRows r₀.hom (fun i j ↦ antipode k (d j i)) χ := by
      rw [iSup_weightRows r₀.hom hc.transpose_antipode]
      trivial
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => simp only [map_add, hv, hw, Finset.sum_add_distrib]
    | mem χ v hv =>
      by_cases hχ : -χ ∈ P.simpleRoots
      · obtain ⟨i, hi, hi'⟩ := hs ▸ hχ
        obtain rfl : χ = -R.root i := by rw [hi', neg_neg]
        rw [hf i v hv, Finset.sum_eq_single (⟨i, hi⟩ : β.support) (fun j _ hj ↦ ?_) (by simp)]
        rw [(hl j).overlapValue_eq_zero r₀ F₀ (fun h ↦ hj (Subtype.ext
          (R.root.injective (neg_injective h).symm))) hv, map_zero]
      · rw [h₀ χ hχ v hv]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        rw [(hl j).overlapValue_eq_zero r₀ F₀ (fun h ↦ hχ ?_) hv, map_zero]
        rw [h, neg_neg, hs]
        exact ⟨j, j.2, rfl⟩
  have hf' (i : β.support) : f i ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, hv'⟩ := h₁ (R.root i) (hs ▸ ⟨i, i.2, rfl⟩)
    exact hv' (by rw [hf i v hv, h, LinearMap.zero_apply])
  obtain ⟨g, hg, hg'⟩ := ClassicalLanglands.DetCohomology.Trace.exists_sum_mul_eq_zero (C := C)
    (t := fun i : β.support ↦ t.toHomUnits (Multiplicative.ofAdd (R.root i)))
    (l := fun i ↦ f i) hf' (fun i ↦ hf₀ i) fun i ↦ hf₁ i
  have key (v : T₀.P.rows fun i j ↦ antipode k (d j i)) : ∑ i : β.support,
      g i * overlapValue r₀ F₀ (l i) ((adjointDerivation T₀.P hd e).2.mapRows v) = 0 := by
    refine hg' _ fun a ↦ ?_
    have h₃ := (adjointDerivation T₀.P hd e).2.mapRows_smul (1 ⊗ₜ a : k ⊗[k] C.A) v
    rw [LinearMap.zero_apply, zero_smul, add_zero, AlgHom.id_apply] at h₃
    simp only [← overlapValue_smul, ← h₃]
    rw [← hθ', h]
  -- the values at the points of the overlap
  obtain ⟨F', hF'⟩ := F₀.exists_ofReduction r₀
  have hrow := bijective_rows_of_section hc.transpose_antipode F'.over₀
  refine hrow.1 (funext fun j ↦ (Algebra.TensorProduct.lid k C.A).injective ?_)
  by_contra hne
  have := C.finiteType
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) ↦ hg i) (sub_ne_zero.2 hne))
  rw [map_mul, map_prod] at hψ
  let y : U₀.P.A →ₐ[k] k := (ψ.comp (Algebra.TensorProduct.lid k C.A).toAlgHom).comp
    (F₀.over₀.restrictScalars k)
  let x := y.comp r₀.hom.toAlgHom
  have hx (a : T₀.P) : x a = ψ (Algebra.TensorProduct.lid k C.A (F'.over₀ a)) :=
    congrArg (fun z ↦ ψ (Algebra.TensorProduct.lid k C.A z)) (hF' a).symm
  let L : PointDerivation k H →ₗ[k] k := ∑ i : β.support, ψ (g i) • b.constr k (l i)
  have hl' (i) (ξ : PointDerivation k H) : b.constr k (l i) ξ = ∑ j, l i j * b.repr ξ j := by
    simp [Module.Basis.constr_apply_fintype, mul_comm]
  have hL (v : T₀.P.rows fun i j ↦ antipode k (d j i)) :
      L (rowVector b x v) = ψ (∑ i : β.support, g i * overlapValue r₀ F₀ (l i) v) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_
    rw [rowVector_apply, map_sum]
    refine Eq.trans ?_ (map_sum y _ _).symm
    simp [x, mul_comm]
  have hw {χ : Λ} {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace χ) :
      ξ ∈ FDComod.weightSpace P.torus (adjointComodule k H) χ :=
    HopfAlgebra.mem_weightSpace_adjointComodule_iff.2 (P.mem_weightSpace_iff_forall_lie.1 hξ)
  have hl₀ (i) {χ : Λ} (hχ : χ ≠ R.root i) {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace χ) :
      b.constr k (l i) ξ = 0 :=
    (hl' i ξ).trans ((hl i).sum_mul_eq_zero (M := adjointComodule k H) hd hχ (hw hξ))
  have h₂ : rowVector b x e = 0 := by
    refine eq_zero_of_forall_lie_eq_zero hG (P := P) (l := L) (fun α hα ↦ ?_) (fun χ hχ ξ hξ ↦ ?_)
      ?_ fun ξ ↦ ?_
    · obtain ⟨i, hi, rfl⟩ := hs ▸ hα
      have h₃ : D.rootVec i ∈ P.weightSpace (R.root i) :=
        P.mem_weightSpace_iff_forall_lie.2 fun l ↦ D.lie_torus l i
      refine ⟨D.rootVec i, h₃, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : β.support) (fun j _ hj ↦ ?_)
        (by simp)]
      · rw [LinearMap.smul_apply, hl', (hl i).sum_mul, smul_eq_mul, mul_one]
        exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hψ) ⟨i, hi⟩ (Finset.mem_univ _)
      · rw [LinearMap.smul_apply, hl₀ j (fun h ↦ hj (Subtype.ext (R.root.injective h).symm)) h₃,
          smul_zero]
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.smul_apply, hl₀ i (fun h ↦ hχ ?_) hξ, smul_zero]
      rw [h, hs]
      exact ⟨i, i.2, rfl⟩
    · exact rowVector_mem_iSup_weightSpace hd r₀.hom y he
    · obtain ⟨v, rfl⟩ : ∃ v : T₀.P.rows fun i j ↦ antipode k (d j i), rowVector b x v = ξ := by
        obtain ⟨v, hv⟩ := hrow.2 fun j ↦ algebraMap k _ (b.repr ξ j)
        have hv (j) : F'.over₀ ((v : Fin n → T₀.P) j) = algebraMap k _ (b.repr ξ j) :=
          congrFun hv j
        refine ⟨v, (rowVector_apply _ _ _).trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (b.sum_repr ξ))⟩
        rw [hx, hv, AlgEquiv.commutes, AlgHom.commutes]
        rfl
      rw [← neg_neg ⁅_, _⁆, ← rowVector_mapRows x hd, map_neg, hL, key, map_zero, neg_zero]
  refine right_ne_zero_of_mul hψ ?_
  have h₃ : x ((e : Fin n → T₀.P) j) = 0 := by
    simpa [Finsupp.single_apply] using
      congrArg (b.repr · j) ((rowVector_apply b x e).symm.trans h₂)
  rw [hx] at h₃
  simpa using h₃

end SatakeTheory.CoarseFunctor
