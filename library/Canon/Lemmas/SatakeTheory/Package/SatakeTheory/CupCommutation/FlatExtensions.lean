import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The extensions of the Chern class split on stalks over the functions

On a smooth scheme over a field of characteristic zero the stalks of `D` are free over the local
rings, hence those of the ideal `N` of operators that kill `1` are projective, the sequence of
`D` and that of a line bundle split on stalks, and the stalks of their terms are flat.

## Main results

* `SatakeTheory.free_stalk_unit`, `SatakeTheory.projective_stalk_augmentationIdeal`.
* `SatakeTheory.flat_stalk_logExtension`, and the sections of the two sequences.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

attribute [local instance 10] Pi.nonAssocSemiring

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An element is its product with the image of `1`. -/
private theorem mul_map_one {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (b : B) : b * f 1 = b := by
  rw [map_one, mul_one]

/-- The germ of `1` in the stalk of `D`. -/
def unitOne (x : X.left) : StalkModule X (unit (differentialOperatorSheaf X)) x :=
  moduleGerm X (unit (differentialOperatorSheaf X)) x (V := ⊤) trivial
    (1 : differentialOperatorsOn X ⊤)

theorem operatorGerm_smul_unitOne {x : X.left} {U : X.left.Opens} (hx : x ∈ U)
    (P : differentialOperatorsOn X U) :
    operatorGerm X x hx P • unitOne x =
      moduleGerm X (unit (differentialOperatorSheaf X)) x hx P := by
  rw [unitOne, ← moduleGerm_restrict X (unit (differentialOperatorSheaf X)) x (V := ⊤) trivial
    (le_top : U ≤ ⊤) hx (1 : differentialOperatorsOn X ⊤)]
  refine (moduleGerm_smul X (unit (differentialOperatorSheaf X)) x hx P _).symm.trans
    (congrArg _ ?_)
  exact mul_map_one (restrictOperators X (le_top : U ≤ ⊤)) P

/-- The stalk of `D` is free on the germ of `1` over the germs of operators. -/
theorem bijective_smul_unitOne (x : X.left) :
    Function.Bijective fun P : OperatorStalk X x => P • unitOne x := by
  constructor
  · intro P Q h
    obtain ⟨U, hU, a, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) (differentialOperatorSheaf X).obj P
    obtain ⟨U', hU', a', rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) (differentialOperatorSheaf X).obj Q
    have he := (operatorGerm_smul_unitOne hU a).symm.trans
      (h.trans (operatorGerm_smul_unitOne hU' a'))
    obtain ⟨W, hxW, i, j, hij⟩ := TopCat.Presheaf.germ_eq
      (unit (differentialOperatorSheaf X)).val.presheaf x hU hU' a a' he
    refine (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) (differentialOperatorSheaf X).obj i x
      hxW a).symm.trans (Eq.trans ?_ (TopCat.Presheaf.germ_res_apply (C := RingCat.{u})
        (differentialOperatorSheaf X).obj j x hxW a'))
    exact congrArg _ hij
  · intro t
    obtain ⟨U, hU, a, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (unit (differentialOperatorSheaf X)).val.presheaf t
    exact ⟨operatorGerm X x hU a, operatorGerm_smul_unitOne hU a⟩

variable [CharZero k] [Smooth X.hom]

/-- The stalks of `D` are free over the local rings. -/
theorem free_stalk_unit (x : X.left) :
    Module.Free (X.left.presheaf.stalk x)
      (StalkModule X (unit (differentialOperatorSheaf X)) x) := by
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
  let Φ := stalkFrame X hV c hxV
  let e : MvPolynomial (Fin n) (X.left.presheaf.stalk x) ≃+
      StalkModule X (unit (differentialOperatorSheaf X)) x :=
    (Φ.nf : MvPolynomial (Fin n) (X.left.presheaf.stalk x) ≃+ OperatorStalk X x).trans
      (AddEquiv.ofBijective (AddMonoidHom.mk' (fun P => P • unitOne x) fun P Q => add_smul P Q _)
      (bijective_smul_unitOne x))
  refine Module.Free.of_equiv (e.toLinearEquiv fun r s => ?_)
  show Φ.nf (r • s) • unitOne x = stalkCoeff X x r • Φ.nf s • unitOne x
  rw [← MvPolynomial.C_mul', Φ.nf_C_mul, mul_smul]
  rfl

omit [CharZero k] [Smooth X.hom] in
theorem exact_stalk {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hS : S.ShortExact) (x : X.left) :
    Function.Injective (stalkLinearMap S.f x) ∧ Function.Surjective (stalkLinearMap S.g x) ∧
      Function.Exact (stalkLinearMap S.f x) (stalkLinearMap S.g x) :=
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  ⟨(AddCommGrpCat.mono_iff_injective _).1 hx.mono_f,
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g,
    (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact⟩

omit [CharZero k] [Smooth X.hom] in
/-- The sequence `0 → N → D → O → 0` splits on stalks, `O` being free on `1`. -/
theorem exists_augmentation_section (x : X.left) :
    ∃ σ : StalkModule X (augmentationSequence X).X₃ x →ₗ[X.left.presheaf.stalk x]
        StalkModule X (augmentationSequence X).X₂ x,
      stalkLinearMap (augmentationSequence X).g x ∘ₗ σ = LinearMap.id := by
  obtain ⟨e, he⟩ := (exact_stalk (augmentationSequence_shortExact X) x).2.1 (stalkOne X x)
  let c := stalkStructureEquiv X x
  refine ⟨LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ e ∘ₗ c.symm.toLinearMap,
    LinearMap.ext fun t => ?_⟩
  refine (map_smul (stalkLinearMap (augmentationSequence X).g x) (c.symm t) _).trans ?_
  exact (congrArg (c.symm t • ·) he).trans (c.apply_symm_apply t)

/-- The stalks of `N` are projective over the local rings. -/
theorem projective_stalk_augmentationIdeal (x : X.left) :
    Module.Projective (X.left.presheaf.stalk x) (StalkModule X (augmentationIdeal X) x) := by
  obtain ⟨hi, hs, hex⟩ := exact_stalk (augmentationSequence_shortExact X) x
  obtain ⟨l, hl⟩ := ((hex.split_tfae hi hs).out 0 1).1 (exists_augmentation_section x)
  have : Module.Free (X.left.presheaf.stalk x) (StalkModule X (augmentationSequence X).X₂ x) :=
    free_stalk_unit x
  exact Module.Projective.of_split (M := StalkModule X (augmentationSequence X).X₂ x)
    (stalkLinearMap (augmentationSequence X).f x) l hl

variable (L : X.left.Modules) (hL : HasFrames L)

include hL in
/-- The sequence of a line bundle splits on stalks. -/
theorem exists_log_section (x : X.left) :
    ∃ σ : StalkModule X (logSequence X L).X₃ x →ₗ[X.left.presheaf.stalk x]
        StalkModule X (logSequence X L).X₂ x,
      stalkLinearMap (logSequence X L).g x ∘ₗ σ = LinearMap.id := by
  have : Module.Projective (X.left.presheaf.stalk x) (StalkModule X (logSequence X L).X₃ x) :=
    projective_stalk_augmentationIdeal x
  exact Module.projective_lifting_property (stalkLinearMap (logSequence X L).g x) LinearMap.id
    (exact_stalk (logSequence_shortExact X L hL) x).2.1

include hL in
/-- The stalks of the extension of a line bundle are flat over the local rings. -/
theorem flat_stalk_logExtension (x : X.left) :
    Module.Flat (X.left.presheaf.stalk x) (StalkModule X (logExtension X L) x) := by
  obtain ⟨hi, hs, hex⟩ := exact_stalk (logSequence_shortExact X L hL) x
  obtain ⟨e, -, -⟩ := ((hex.split_tfae hi hs).out 0 2).1 (exists_log_section L hL x)
  have : Module.Projective (X.left.presheaf.stalk x) (StalkModule X (logSequence X L).X₃ x) :=
    projective_stalk_augmentationIdeal x
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (logSequence X L).X₁ x) :=
    Module.Flat.of_linearEquiv (stalkStructureEquiv X x).symm
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (logSequence X L).X₃ x) :=
    Module.Flat.of_projective
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (logSequence X L).X₁ x ×
      StalkModule X (logSequence X L).X₃ x) := Module.Flat.prod_of_flat
  exact Module.Flat.of_linearEquiv (M := StalkModule X (logSequence X L).X₁ x ×
    StalkModule X (logSequence X L).X₃ x) e

end SatakePackage.SatakeTheory

end
