import Canon.Lemmas.ClassicalLanglands.JetScheme.Derivation
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Jets over a base

A group `G` acts on its jets by right translation, and a vector `v` of its Lie algebra gives fields
on the jets, which move the universal jet by `1 + ε v t ^ s`.  Both exist over every base.

## Main definitions

* `SatakeTheory.MainEquivalence.jetBase`: the functions on a base and on jets of arcs.
* `SatakeTheory.MainEquivalence.IsJetAction`, `SatakeTheory.MainEquivalence.IsJetField`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isJetAction`, `SatakeTheory.MainEquivalence.exists_isJetField`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{u} k)
  (m : ℕ)

/-- The functions on a base and on jets of arcs. -/
def jetBase : CommAlgCat.{u} k := .of k (R ⊗[k] JetAlgebra k H m)

/-- The functions on the base. -/
def ofBase : R ⟶ jetBase H R m := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- The functions on jets. -/
def ofJets : JetAlgebra k H m →ₐ[k] jetBase H R m := Algebra.TensorProduct.includeRight

variable {H R m}

/-- The coordinates of jets over a base. -/
def jetCoordinate (r : R) (n : ℕ) : H →ₗ[k] jetBase H R m where
  toFun a := (ofBase H R m).hom r * ofJets H R m (JetAlgebra.coordinate a n)
  map_add' a b := by rw [JetAlgebra.coordinate_add, map_add, mul_add]
  map_smul' c a := by rw [JetAlgebra.coordinate_smul, map_smul, mul_smul_comm]; rfl

/-- The group acts on jets over a base by right translation. -/
structure IsJetAction (A : RightComodule k H (jetBase H R m)) : Prop where
  isAlgebraCoaction : A.IsAlgebraCoaction
  coact_jetCoordinate (r : R) (a : H) (n : ℕ) :
    A.coact (jetCoordinate r n a) = (jetCoordinate r n).rTensor H (Coalgebra.comul a)

variable (R m) in
/-- The derivations of functions on jets over a base that move the universal jet by
`1 + ε v t ^ s`. -/
def IsJetField {B : Type u} [CommRing B] [Algebra k B] [Algebra (jetBase H R m) B]
    (v : PointDerivation k H) (s : ℕ) (δ : Derivation k B B) : Prop :=
  ∀ r a, ∀ n < m, δ (algebraMap (jetBase H R m) B (jetCoordinate (H := H) r n a)) =
    if s ≤ n then algebraMap (jetBase H R m) B
      (jetCoordinate r (n - s) (PointDerivation.leftInvariant v a)) else 0

/-- Vectors of the Lie algebra give fields on jets over a base. -/
theorem exists_isJetField (g : jetBase H R m) (B : Type u) [CommRing B] [Algebra k B]
    [Algebra (jetBase H R m) B] [IsScalarTower k (jetBase H R m) B] [IsLocalization.Away g B]
    (v : PointDerivation k H) (s : ℕ) : ∃ δ : Derivation k B B, IsJetField R m v s δ := by
  obtain ⟨δ, hδ⟩ := JetAlgebra.exists_derivation (m := m) (PointDerivation.leftInvariant v) s
  have : Algebra.FormallySmooth (jetBase H R m) B :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers g)
  let D : Derivation k (jetBase H R m) (jetBase H R m) := δ.onSecondFactor (A := R)
  have hD (r : R) (x : JetAlgebra k H m) : D ((ofBase H R m).hom r * ofJets H R m x) =
      (ofBase H R m).hom r * ofJets H R m (δ x) := by
    have h (x) : (ofBase H R m).hom r * ofJets H R m x = r ⊗ₜ[k] x :=
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
    rw [h, h]
    rfl
  obtain ⟨δ', hδ'⟩ := exists_derivation_algebraMap (B := B) D
  refine ⟨δ', fun r a n hn ↦ (hδ' _).trans ?_⟩
  rw [jetCoordinate, LinearMap.coe_mk, AddHom.coe_mk, hD, hδ a n hn]
  split_ifs
  · rfl
  · simp

/-- The fields of the action on coordinates. -/
theorem IsJetAction.field_jetCoordinate {A : RightComodule k H (jetBase H R m)} (hA : IsJetAction A)
    (v : PointDerivation k H) (r : R) (a : H) (n : ℕ) :
    hA.isAlgebraCoaction.field v (jetCoordinate r n a) =
      jetCoordinate r n (PointDerivation.leftInvariant v a) := by
  change TensorProduct.rid k _ ((PointDerivation.toForm k H v).lTensor _ (A.coact _)) =
    jetCoordinate r n (TensorProduct.rid k _ ((PointDerivation.toForm k H v).lTensor _
      (Coalgebra.comul a)))
  rw [hA.coact_jetCoordinate]
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- Multiplicative families of linear maps on tensor products. -/
private theorem rTensor_mul {J : Type*} [CommRing J] [Algebra k J] (c : ℕ → H →ₗ[k] J) {n : ℕ}
    (hc : ∀ a b, c n (a * b) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, c q.1 a * c q.2 b) (u v : H ⊗[k] H) :
    (c n).rTensor H (u * v) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, (c q.1).rTensor H u * (c q.2).rTensor H v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, Finset.sum_add_distrib]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, Finset.sum_add_distrib]
    | tmul a' b' => simp [hc, TensorProduct.sum_tmul]

/-- Homomorphisms of functions on jets over a base. -/
theorem jetBase_algHom_ext {C : Type u} [CommRing C] [Algebra k C] {f g : jetBase H R m →ₐ[k] C}
    (h : ∀ r, f ((ofBase H R m).hom r) = g ((ofBase H R m).hom r))
    (h' : ∀ a, ∀ n < m, f (jetCoordinate 1 n a) = g (jetCoordinate 1 n a)) : f = g := by
  refine Algebra.TensorProduct.ext (AlgHom.ext h) (JetAlgebra.algHom_ext fun a n hn ↦ ?_)
  have h1 (φ : jetBase H R m →ₐ[k] C) : φ (jetCoordinate 1 n a) =
      φ (ofJets H R m (JetAlgebra.coordinate a n)) := by simp [jetCoordinate]
  exact (h1 f).symm.trans ((h' a n hn).trans (h1 g))

variable (H R m) in
/-- The group acts on jets over a base by right translation. -/
theorem exists_isJetAction : ∃ A : RightComodule k H (jetBase H R m), IsJetAction A := by
  let c (n : ℕ) : H →ₗ[k] jetBase H R m := jetCoordinate 1 n
  have hc0 (a : H) (n : ℕ) : c n a = ofJets H R m (JetAlgebra.coordinate a n) := by
    simp [c, jetCoordinate]
  obtain ⟨ρ, hρ⟩ := JetAlgebra.exists_of_truncated (m := m) (C := jetBase H R m ⊗[k] H)
    (fun a : H ↦ PowerSeries.mk fun n ↦ (c n).rTensor H (Coalgebra.comul (R := k) a))
    (fun a b n _ ↦ by simp) (fun (r : k) a n _ ↦ by simp) (fun n hn ↦ by
      rw [PowerSeries.coeff_mk, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        LinearMap.rTensor_tmul, PowerSeries.coeff_one, hc0, JetAlgebra.coordinate_one hn]
      split_ifs <;> simp [Algebra.TensorProduct.one_def]) fun a b n hn ↦ by
      rw [PowerSeries.coeff_mk, Bialgebra.comul_mul, PowerSeries.coeff_mul]
      refine (rTensor_mul c (fun a b ↦ ?_) _ _).trans ?_
      · simp only [hc0, JetAlgebra.coordinate_mul a b hn, map_sum, map_mul]
      · simp only [PowerSeries.coeff_mk]
  let σ : jetBase H R m →ₐ[k] jetBase H R m ⊗[k] H := Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft.comp (ofBase H R m).hom) ρ fun _ _ ↦ Commute.all _ _
  have hσ0 (r : R) : σ ((ofBase H R m).hom r) = (ofBase H R m).hom r ⊗ₜ 1 :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ .all _ _) r
  have hσ1 (x : JetAlgebra k H m) : σ (ofJets H R m x) = ρ x :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ ↦ .all _ _) x
  have h (n : ℕ) : (c n).rTensor H ∘ₗ (RightComodule.self k H).coact = σ.toLinearMap ∘ₗ c n :=
    LinearMap.ext fun a ↦ by
      rcases lt_or_ge n m with hn | hn
      · refine ((hρ a n hn).trans (PowerSeries.coeff_mk _ _)).symm.trans ?_
        rw [← hσ1, ← hc0]
        rfl
      · have h : c n = 0 := LinearMap.ext fun a ↦ by
          rw [hc0, JetAlgebra.coordinate_of_le _ hn, map_zero, LinearMap.zero_apply]
        simp [h]
  have h' (a : H) (n : ℕ) := RightComodule.laws_apply_of_intertwine (RightComodule.self k H)
    (c n) σ.toLinearMap (h n) a
  refine ⟨.ofAlgHom σ ?_ ?_, RightComodule.isAlgebraCoaction_ofAlgHom _ _, fun r a n ↦ ?_⟩
  · have key : ((Algebra.TensorProduct.assoc k k k (jetBase H R m) H H).toAlgHom.comp
        (Algebra.TensorProduct.map σ (AlgHom.id k H))).comp σ =
          (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k H)).comp σ :=
      jetBase_algHom_ext (fun r ↦ by simp [hσ0, Algebra.TensorProduct.one_def])
        fun a n _ ↦ (h' a n).1
    exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p
  · have key : ((Algebra.TensorProduct.rid k k (jetBase H R m)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.counitAlgHom k H))).comp σ =
          AlgHom.id k _ := jetBase_algHom_ext (fun r ↦ by simp [hσ0]) fun a n _ ↦ (h' a n).2
    exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p
  · have h1 (a : H) : jetCoordinate r n a = (ofBase H R m).hom r * c n a := by
      rw [hc0]
      rfl
    have h2 (x : H ⊗[k] H) : ((ofBase H R m).hom r ⊗ₜ[k] (1 : H)) * (c n).rTensor H x =
        (jetCoordinate r n).rTensor H x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul a b => simp [h1]
    refine Eq.trans ?_ (h2 _)
    rw [h1]
    refine (map_mul σ _ _).trans ?_
    rw [hσ0]
    exact congrArg _ (LinearMap.congr_fun (h n) a).symm

end SatakeTheory.MainEquivalence
