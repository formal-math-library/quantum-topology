import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.MainEquivalence.Coefficients.LineValues
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.LineDirectImage

/-!
# Inverse images to a point of an affine line

Let `B` be the ring of polynomials in one variable `v` over a smooth algebra `S` over a field. The
derived inverse image of a complex of modules over the operators of `B` to the points where `v = c`
is the cone of `v - c`.

## Main results

* `DerivedGeometry.IsMonomialBasis.nonempty_derivedPullback_iso_coneDerived`: the inverse image.
-/

universe w w' v v' u u'

noncomputable section

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {U V G : B ⥤ A} [U.Additive] [V.Additive] [G.Additive] {u : U ⟶ V} {π : V ⟶ G}
  (w : u ≫ π = 0)

open CochainComplex

/-- The cone maps to the cokernel. -/
def coneToCokernelComplexes : coneComplexes u ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K := mappingCone.descShortComplex (kernelComplexes w K)
  naturality K L f := mappingCone.map_descShortComplex
    (kernelComplexes w K) (kernelComplexes w L)
    { τ₁ := (U.mapHomologicalComplex _).map f
      τ₂ := (V.mapHomologicalComplex _).map f
      τ₃ := (G.mapHomologicalComplex _).map f
      comm₁₂ := (NatTrans.mapHomologicalComplex u _).naturality f
      comm₂₃ := (NatTrans.mapHomologicalComplex π _).naturality f }

/-- On complexes of objects where the map is injective the cokernel is the cone. -/
theorem quasiIso_coneToCokernelComplexes_app {K : CochainComplex B ℤ} (hK : ∀ n, (ShortComplex.mk
    (u.app (K.X n)) (π.app (K.X n)) (NatTrans.congr_app w (K.X n))).ShortExact) :
    QuasiIso ((coneToCokernelComplexes w).app K) :=
  mappingCone.quasiIso_descShortComplex
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => hK n)

end DerivedCategory

namespace DerivedGeometry.IsMonomialBasis

open DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Joint

section Regular

variable {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] {b : Module.Basis ℕ S B}
  (hb : IsMonomialBasis b)

include hb

/-- The coefficients of a multiple of the variable. -/
theorem repr_variable_mul (y : B) (i : ℕ) : b.repr (b 1 * y) (i + 1) = b.repr y i := by
  refine induction_on_basis b (fun y => b.repr (b 1 * y) (i + 1) = b.repr y i) y (by simp)
    (fun s j => ?_) fun x y hx hy => ?_
  · rw [mul_smul_comm, ← hb.add_eq_mul, map_smul, map_smul, b.repr_self, b.repr_self, add_comm 1 j]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  · simp only [mul_add, map_add, Finsupp.add_apply, hx, hy]

/-- The variable minus a constant is not a zero divisor. -/
theorem eq_zero_of_variable_sub_mul (c : S) {y : B} (hy : (b 1 - algebraMap S B c) * y = 0) :
    y = 0 := by
  rw [sub_mul, sub_eq_zero, ← Algebra.smul_def] at hy
  have h (i n : ℕ) : b.repr y i = c ^ n * b.repr y (i + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, ← hb.repr_variable_mul, hy, map_smul, Finsupp.smul_apply, smul_eq_mul, pow_succ,
        mul_assoc, add_assoc]
  refine b.ext_elem fun i => ?_
  have hn : b.repr y (i + (b.repr y).support.sup id + 1) = 0 := Finsupp.notMem_support_iff.1
    fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      lia
  rw [h i ((b.repr y).support.sup id + 1), ← add_assoc, hn, mul_zero, map_zero, Finsupp.zero_apply]

end Regular

variable {k S B : Type u} [Field k] [CommRing S] [Algebra k S] [CommRing B] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B} (hb : IsMonomialBasis b) {c : k}

include hb in
/-- The variable minus a constant acts without torsion on free modules. -/
theorem eq_zero_of_mulOperator_smul {J : Type*} {m : J →₀ differentialOperators k B}
    (hm : (mulOperator (b 1 - algebraMap k B c) : differentialOperators k B) • m = 0) : m = 0 :=
  Finsupp.ext fun j => Subtype.ext (LinearMap.ext fun x =>
    hb.eq_zero_of_variable_sub_mul (algebraMap k S c) (by
      rw [← IsScalarTower.algebraMap_apply]
      exact LinearMap.congr_fun (congrArg Subtype.val (DFunLike.congr_fun hm j)) x))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k B]

open PointModels CochainComplex in
/-- **The inverse image to a point of the line** is the cone of the variable minus its value. -/
theorem nonempty_derivedPullback_iso_coneDerived {g : B →ₐ[k] S}
    (hg : ∀ s, g (algebraMap S B s) = s) (hc : g (b 1) = algebraMap k S c) :
    Nonempty (derivedPullback g ≅ DerivedCategory.coneDerived (hb.variableMap k c)) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback g
  let F := SemifreeResolution.functor (differentialOperators k B)
  let w := hb.variableMap_comp_value (k := k) (c := c) hg hc
  let u := hb.variableMap k c
  let t : F ⋙ DerivedCategory.coneComplexes u ⟶ F ⋙ inverseImageComplexes k B S :=
    Functor.whiskerLeft F (DerivedCategory.coneToCokernelComplexes w)
  have : ∀ K, IsIso ((Functor.whiskerRight t DerivedCategory.Q).app K) := fun K =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} (differentialOperators k S)) _).2
      (DerivedCategory.quasiIso_coneToCokernelComplexes_app w
        fun n => hb.shortExact_value hg hc _ fun m hm => hb.eq_zero_of_mulOperator_smul hm)
  have : IsIso (Functor.whiskerRight t DerivedCategory.Q) := NatIso.isIso_of_isIso_app _
  let α : F ⋙ DerivedCategory.coneComplexes u ⋙ DerivedCategory.Q ⟶
      DerivedCategory.coneComplexes u ⋙ DerivedCategory.Q :=
    Functor.whiskerRight (SemifreeResolution.augmentation (differentialOperators k B))
      (DerivedCategory.coneComplexes u ⋙ DerivedCategory.Q)
  have : ∀ K, IsIso (α.app K) := fun K =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} (differentialOperators k S)) _).2
      (have := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k B) K
      DerivedCategory.quasiIso_coneComplexes_map u _)
  have : IsIso α := NatIso.isIso_of_isIso_app _
  let i : DerivedCategory.Q ⋙ derivedPullback g ≅
      DerivedCategory.Q ⋙ DerivedCategory.coneDerived u :=
    e ≪≫ (asIso (Functor.whiskerRight t DerivedCategory.Q)).symm ≪≫ asIso α ≪≫
      (DerivedCategory.coneDerivedFactors u).symm
  exact ⟨Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ _ _ _ i⟩

end DerivedGeometry.IsMonomialBasis

end
