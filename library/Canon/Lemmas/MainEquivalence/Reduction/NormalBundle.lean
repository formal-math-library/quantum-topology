import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DifferentialRows
import Canon.Lemmas.MainEquivalence.Chart.Rows
import Canon.Lemmas.MainEquivalence.Reduction.Intertwiner
import Canon.Lemmas.MainEquivalence.Reduction.Lifting

/-!
# The normal bundle of a reduction

Let `P` be a closed subgroup of `G`. An adjoint form of a `G`-torsor with a reduction to `P` comes
from the reduction exactly when it vanishes in the bundle of the representation `Lie G / Lie P`.
When the Čech map of this bundle is onto, adjoint forms on a curve reduce, so that reductions lift
along thickenings.

## Main definitions

* `LanglandsSpectral.IsNormalMatrix`: a matrix of the map from `Lie G` onto `Lie G / Lie P`.

## Main results

* `LanglandsSpectral.HomAlong.exists_isReductionForm`: forms that come from a reduction.
* `LanglandsSpectral.FamilyAlong.Commutes.formsReduce`: adjoint forms on a curve reduce.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] {π : H →ₐc[k] H'} {n m : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {c : Fin n → Fin n → H}
  {d : Fin m → Fin m → H'} {M : Matrix (Fin n) (Fin m) k}

/-- The matrix `M` is that of a map from the Lie algebra with basis `b` and adjoint comatrix `c`
onto a representation `d` of a subgroup whose kernel lies in the Lie algebra of the subgroup. -/
structure IsNormalMatrix (π : H →ₐc[k] H') (b : Module.Basis (Fin n) k (PointDerivation k H))
    (c : Fin n → Fin n → H) (d : Fin m → Fin m → H') (M : Matrix (Fin n) (Fin m) k) : Prop where
  adjointCoact_basis : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j
  isComatrix : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (c j i)
  isComatrix_normal : FDComod.IsComatrix (k := k) d
  isIntertwiner : AffineTorsor.IsIntertwiner (fun i j ↦ π (antipode k (c j i))) d M
  exists_mul_eq_one : ∃ D : Matrix (Fin m) (Fin n) k, D * M = 1
  exists_eq_mulVec (f : H) (hf : π f = 0) :
    ∃ a : Fin m → k, (fun i ↦ PointDerivation.toForm k H (b i) f) = M.mulVec a

namespace HomAlong

variable {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {U : AffineTorsor k H' B}
  {r : HomAlong π (AlgHom.id k B) T U} {I : Ideal T.A} {J : Ideal U.A}

omit [Algebra.FiniteType k H] in
/-- An adjoint form comes from the reduction when it vanishes on the functions that vanish on the
subgroup. -/
theorem exists_isReductionForm (hπ : Function.Surjective π) (hJ : ∀ a ∈ I, r.toAlgHom a ∈ J)
    (δ : adjointForms T.coaction I) (h : ∀ f, π f = 0 → r.toAlgHom (δ.1 f) = 0) :
    ∃ ε : adjointForms U.coaction J, r.IsReductionForm δ ε := by
  let g : H →ₗ[k] H' := (π : H →ₐ[k] H').toLinearMap
  have hg : Function.Surjective g := hπ
  have hle : LinearMap.ker g ≤ LinearMap.ker (r.toAlgHom.toLinearMap ∘ₗ δ.1) := h
  let e : H' →ₗ[k] U.A :=
    (LinearMap.ker g).liftQ _ hle ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have he (f : H) : e (g f) = r.toAlgHom (δ.1 f) := by
    have : (g.quotKerEquivOfSurjective hg).symm (g f) = Submodule.Quotient.mk f :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    exact congrArg ((LinearMap.ker g).liftQ _ hle) this
  refine ⟨⟨e, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩, fun f ↦ (he f).symm⟩
  · obtain ⟨x, rfl⟩ := hg x
    obtain ⟨y, rfl⟩ := hg y
    have hc (z : H) : Coalgebra.counit (R := k) (g z) = Coalgebra.counit z :=
      CoalgHomClass.counit_comp_apply π z
    rw [hc, hc, he, he, show g x * g y = g (x * y) from (map_mul π x y).symm, he, δ.2.1 x y,
      map_add, map_smul, map_smul]
  · obtain ⟨x, rfl⟩ := hg x
    exact he x ▸ hJ _ (δ.2.2.1 x)
  · obtain ⟨x, rfl⟩ := hg x
    rw [he, r.coact_apply, δ.2.2.2 x]
    refine Eq.trans ?_ (congrArg (e.rTensor H') (inverseConjugation_bialgHom_apply x)).symm
    induction inverseConjugation (k := k) x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ _) (he x).symm

end HomAlong

/-- Forms of rows with one image in the normal bundle agree on the functions that vanish on the
subgroup. -/
theorem IsNormalMatrix.apply_formOfRow_eq {B : Type u} [CommRing B] [Algebra k B]
    {T : AffineTorsor k H B} {U : AffineTorsor k H' B} (hM : IsNormalMatrix π b c d M) {f : H}
    (hf : π f = 0) (r : HomAlong π (AlgHom.id k B) T U)
    {v w : T.rows fun i j ↦ antipode k (c j i)}
    (h : U.mulRows hM.isIntertwiner (r.mapRows v) = U.mulRows hM.isIntertwiner (r.mapRows w)) :
    r.toAlgHom (formOfRow b (v : Fin n → T.A) f) =
      r.toAlgHom (formOfRow b (w : Fin n → T.A) f) := by
  obtain ⟨e, he⟩ := hM.exists_eq_mulVec f hf
  have key (x : T.rows fun i j ↦ antipode k (c j i)) :
      r.toAlgHom (formOfRow b (x : Fin n → T.A) f) =
        ∑ j, e j • (U.mulRows hM.isIntertwiner (r.mapRows x) : Fin m → U.A) j := by
    simp only [formOfRow_apply, map_sum, map_smul, congrFun he _, Matrix.mulVec, dotProduct,
      AffineTorsor.coe_mulRows, HomAlong.mapRows_apply, Finset.sum_smul, Finset.smul_sum,
      smul_smul, mul_comm]
    exact Finset.sum_comm
  rw [key, key, h]

variable {C : TwoChartCurve k} {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀]
  [Algebra k R₀] {p : R →ₐ[k] R₀} {T : TwoChartTorsor H C R} {E₀ : TwoChartTorsor H C R₀}
  {U : TwoChartTorsor H' C R} {U₀ : TwoChartTorsor H' C R₀} {r : FamilyAlong π T U}
  {r₀ : FamilyAlong π E₀ U₀} {t : TwoChartTorsor.Hom p T E₀} {u : TwoChartTorsor.Hom p U U₀}

omit [Algebra.FiniteType k H] in
/-- The Čech maps of the adjoint bundle and of the normal bundle commute. -/
theorem FamilyAlong.mulRows_mapRows_cech {e : Fin n → Fin n → H}
    (hM : AffineTorsor.IsIntertwiner (fun i j ↦ π (e i j)) d M) (l : ℤ)
    (a : T.P₀.rows e × T.P₁.rows e) : U.P.mulRows hM (r.hom.mapRows (T.cech e l a)) =
      U.cech d l (U.P₀.mulRows hM (r.hom₀.mapRows a.1), U.P₁.mulRows hM (r.hom₁.mapRows a.2)) := by
  have h₀ : U.P.mulRows hM (r.hom.mapRows (T.ι₀.mapRows a.1)) =
      U.ι₀.mapRows (U.P₀.mulRows hM (r.hom₀.mapRows a.1)) := Subtype.ext (funext fun j ↦ by
    show ∑ i, M i j • r.hom.toAlgHom (T.ι₀.toAlgHom (a.1.1 i)) =
      U.ι₀.toAlgHom (∑ i, M i j • r.hom₀.toAlgHom (a.1.1 i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (M i j • ·) (DFunLike.congr_fun r.comm₀ _))
  have h₁ : U.P.mulRows hM (r.hom.mapRows (T.ι₁.mapRows a.2)) =
      U.ι₁.mapRows (U.P₁.mulRows hM (r.hom₁.mapRows a.2)) := Subtype.ext (funext fun j ↦ by
    show ∑ i, M i j • r.hom.toAlgHom (T.ι₁.toAlgHom (a.2.1 i)) =
      U.ι₁.toAlgHom (∑ i, M i j • r.hom₁.toAlgHom (a.2.1 i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (M i j • ·) (DFunLike.congr_fun r.comm₁ _))
  simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, h₀, h₁]

/-- Rows of the normal bundle over the overlap that vanish modulo the thickening are images of
Čech differences of adjoint rows that vanish modulo the thickening. -/
theorem FamilyAlong.exists_mulRows_mapRows_cech_eq (hM : IsNormalMatrix π b c d M)
    (hp : Function.Surjective p) (hU : Function.Surjective (U.cech d 0)) {y : U.P.rows d}
    (hy : u.homOverlap.mapRows y = 0) :
    ∃ a : T.P₀.rows (fun i j ↦ antipode k (c j i)) × T.P₁.rows (fun i j ↦ antipode k (c j i)),
      t.mapPair a = 0 ∧ U.P.mulRows hM.isIntertwiner (r.hom.mapRows (T.cech _ 0 a)) = y := by
  obtain ⟨D, hD⟩ := hM.exists_mul_eq_one
  refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) ⟨0, by simp, by simp⟩
    (fun x y _ _ hx hy ↦ ?_) (SatakeTheory.CoarseFunctor.mem_closure_of_mapRows_eq_zero
      hM.isComatrix_normal u.homOverlap hp (TwoChartTorsor.Hom.id U).homOverlap hy)
  · obtain ⟨i, v, hi, rfl⟩ := hx
    obtain ⟨⟨x₀, x₁⟩, rfl⟩ := hU v
    obtain ⟨y₀, rfl⟩ := U.P₀.surjective_mulRows (isComatrix_comp π hM.isComatrix)
      hM.isComatrix_normal hM.isIntertwiner hD x₀
    obtain ⟨y₁, rfl⟩ := U.P₁.surjective_mulRows (isComatrix_comp π hM.isComatrix)
      hM.isComatrix_normal hM.isIntertwiner hD x₁
    obtain ⟨a₀, rfl⟩ := (r.hom₀.bijective_mapRows hM.isComatrix).2 y₀
    obtain ⟨a₁, rfl⟩ := (r.hom₁.bijective_mapRows hM.isComatrix).2 y₁
    refine ⟨T.baseSMul _ i (a₀, a₁), ?_, ?_⟩
    · have h₀ : t.hom₀.mapRows ((i ⊗ₜ[k] (1 : C.A₀)) • a₀) = 0 := by
        rw [AffineTorsor.Hom.mapRows_smul, Algebra.TensorProduct.map_tmul, hi, zero_tmul, zero_smul]
      have h₁ : t.hom₁.mapRows ((i ⊗ₜ[k] (1 : C.A₁)) • a₁) = 0 := by
        rw [AffineTorsor.Hom.mapRows_smul, Algebra.TensorProduct.map_tmul, hi, zero_tmul, zero_smul]
      exact Prod.ext h₀ h₁
    · rw [T.cech_baseSMul, map_smul, map_smul, FamilyAlong.mulRows_mapRows_cech]
      rfl
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    exact ⟨a + a', by rw [map_add, ha, ha', add_zero], by simp only [map_add]⟩

/-- **Adjoint forms reduce when the normal bundle has no first cohomology.** -/
theorem FamilyAlong.Commutes.formsReduce (hr : r.Commutes r₀ t u) (hπ : Function.Surjective π)
    (hM : IsNormalMatrix π b c d M) (hp : Function.Surjective p)
    (hU : Function.Surjective (U.cech d 0)) :
    r.FormsReduce t u := fun δ ↦ by
  obtain ⟨v, rfl⟩ := (adjointFormsEquivRows b hM.adjointCoact_basis _ _).surjective δ
  let w : T.P.rows (fun i j ↦ antipode k (c j i)) :=
    ⟨v.1, (IsAlgebraCoaction.mem_equivariantRows _ _).2 v.2.2⟩
  have hw : u.homOverlap.mapRows (U.P.mulRows hM.isIntertwiner (r.hom.mapRows w)) = 0 := by
    refine Subtype.ext (funext fun j ↦ ?_)
    show u.map (∑ i, M i j • r.hom.toAlgHom (v.1 i)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv : t.map (v.1 i) = 0 := v.2.1 i
    rw [map_smul, show u.map (r.hom.toAlgHom (v.1 i)) = r₀.hom.toAlgHom (t.map (v.1 i)) from
      (DFunLike.congr_fun hr.comp _).symm, hv, map_zero, smul_zero]
  obtain ⟨a, ha, haw⟩ := FamilyAlong.exists_mulRows_mapRows_cech_eq (r := r) (t := t) hM hp hU hw
  have ha₀ : a.1.1 ∈ adjointRows c T.P₀.coaction t.hom₀.ker :=
    ⟨fun j ↦ congrFun (congrArg Subtype.val (congrArg Prod.fst ha :)) j,
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 a.1.2⟩
  have ha₁ : a.2.1 ∈ adjointRows c T.P₁.coaction t.hom₁.ker :=
    ⟨fun j ↦ congrFun (congrArg Subtype.val (congrArg Prod.snd ha :)) j,
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 a.2.2⟩
  refine ⟨adjointFormsEquivRows b hM.adjointCoact_basis _ _ ⟨_, ha₀⟩,
    adjointFormsEquivRows b hM.adjointCoact_basis _ _ ⟨_, ha₁⟩,
    HomAlong.exists_isReductionForm hπ (fun x hx ↦ ?_) _ fun f hf ↦ ?_⟩
  · have hx : t.map x = 0 := hx
    show u.map (r.hom.toAlgHom x) = 0
    rw [show u.map (r.hom.toAlgHom x) = r₀.hom.toAlgHom (t.map x) from
      (DFunLike.congr_fun hr.comp _).symm, hx, map_zero]
  · have hcech : formOfRow b (T.cech _ 0 a : Fin n → T.P.A) f =
        T.ι₀.toAlgHom (formOfRow b a.1.1 f) - T.ι₁.toAlgHom (formOfRow b a.2.1 f) := by
      have h (j : Fin n) : (T.cech _ 0 a : Fin n → T.P.A) j =
          T.ι₀.toAlgHom (a.1.1 j) - T.ι₁.toAlgHom (a.2.1 j) := by
        show T.ι₀.toAlgHom (a.1.1 j) -
          (↑(C.coord R ^ (0 : ℤ)) : R ⊗[k] C.A) • T.ι₁.toAlgHom (a.2.1 j) = _
        rw [zpow_zero, Units.val_one, one_smul]
      simp only [formOfRow_apply, h, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]
    show r.hom.toAlgHom (formOfRow b v.1 f -
      (T.ι₀.toAlgHom (formOfRow b a.1.1 f) - T.ι₁.toAlgHom (formOfRow b a.2.1 f))) = 0
    rw [← hcech, map_sub, hM.apply_formOfRow_eq hf r.hom haw, sub_self]

end LanglandsSpectral

end
