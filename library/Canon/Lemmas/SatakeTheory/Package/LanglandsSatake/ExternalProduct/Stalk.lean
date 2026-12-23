import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AsTensor

/-!
# The stalks of the external product

At a point `z` over `(x, y)` the stalk of `M ⊠ N` is the tensor product over `O_z` of the base
changes `O_z ⊗ M_x` and `O_z ⊗ N_y`, and the germ of the product `m ⊠ n` is the product of the
germs of `m` and `n`.

## Main results

* `LanglandsSatake.exists_boxStalkEquiv`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [CharZero k] [Smooth X.hom]
  [Smooth Y.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- A bijection out of a tensor product composed with bijections on the factors. -/
theorem exists_tensor_congr {R : Type*} [CommRing R] {A A' B B' C : Type*} [AddCommGroup A]
    [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B']
    [Module R B'] [AddCommGroup C] (T : A' ⊗[R] B' →+ C) (hT : Function.Bijective T)
    (act : R → C → C) (hTr : ∀ r t, T (r • t) = act r (T t)) (f : A →+ A')
    (hf : Function.Bijective f) (hfr : ∀ (r : R) a, f (r • a) = r • f a) (g : B →+ B')
    (hg : Function.Bijective g) (hgr : ∀ (r : R) b, g (r • b) = r • g b) :
    ∃ e : A ⊗[R] B →+ C, Function.Bijective e ∧ (∀ r t, e (r • t) = act r (e t)) ∧
      ∀ a b, e (a ⊗ₜ b) = T (f a ⊗ₜ g b) := by
  let eM := AddEquiv.toLinearEquiv (R := R) (AddEquiv.ofBijective f hf) hfr
  let eN := AddEquiv.toLinearEquiv (R := R) (AddEquiv.ofBijective g hg) hgr
  exact ⟨T.comp (TensorProduct.congr eM eN).toLinearMap.toAddMonoidHom,
    hT.comp (TensorProduct.congr eM eN).bijective, fun r t =>
      (congrArg T (map_smul (TensorProduct.congr eM eN) r t)).trans (hTr r _), fun a b => rfl⟩

/-- The stalk of a copy of the tensor of the inverse images with its pairing. -/
private theorem exists_boxStalkEquiv_aux (z : (X ⨯ Y).left)
    (E : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
    (φ : DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N E)
    (h : (⟨E, φ⟩ : Σ' E : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)),
        DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N E) =
      ⟨tensorOverFunctions (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
          (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N),
        pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
          (transferUnit (prod.snd : X ⨯ Y ⟶ Y) N)⟩) :
    letI := zeta% clean% ((prod.fst : X ⨯ Y ⟶ X).left.stalkMap z).hom.toAlgebra
    letI := ((prod.snd : X ⨯ Y ⟶ Y).left.stalkMap z).hom.toAlgebra
    ∃ e : ((X ⨯ Y).left.presheaf.stalk z
        ⊗[X.left.presheaf.stalk ((prod.fst : X ⨯ Y ⟶ X).left z)]
          stalkObj M.val ((prod.fst : X ⨯ Y ⟶ X).left z)) ⊗[(X ⨯ Y).left.presheaf.stalk z]
        ((X ⨯ Y).left.presheaf.stalk z
        ⊗[Y.left.presheaf.stalk ((prod.snd : X ⨯ Y ⟶ Y).left z)]
          stalkObj N.val ((prod.snd : X ⨯ Y ⟶ Y).left z)) →+ stalkObj E.val z,
      Function.Bijective e ∧ (∀ r t, e (r • t) = stalkCoeff (X ⨯ Y) z r • e t) ∧
        ∀ {U : X.left.Opens} {V : Y.left.Opens} (hU : (prod.fst : X ⨯ Y ⟶ X).left z ∈ U)
          (hV : (prod.snd : X ⨯ Y ⟶ Y).left z ∈ V) (m : DSections M U) (n : DSections N V),
          e ((1 ⊗ₜ moduleGerm M.val U _ hU m) ⊗ₜ (1 ⊗ₜ moduleGerm N.val V _ hV n)) =
            moduleGerm E.val
              ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V) z
              ⟨hU, hV⟩ (φ.app U V m n) := by
  cases h
  let p : X ⨯ Y ⟶ X := prod.fst
  let q : X ⨯ Y ⟶ Y := prod.snd
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  have := isMultiplicative_smooth.{u}
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  have : Smooth (X ⨯ Y).hom := ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _
    ‹Smooth X.hom› ‹Smooth Y.hom›
  obtain ⟨e, hb, hs, ht⟩ := exists_tensor_congr
    (tensorStalkMap (transferPullback p M) (transferPullback q N) z)
    (bijective_tensorStalkMap (transferPullback p M) (transferPullback q N) z)
    (fun r c => stalkCoeff (X ⨯ Y) z r • c)
    (tensorStalkMap_smul (transferPullback p M) (transferPullback q N) z)
    ((transferUnit p M).stalkBaseChange z) (bijective_stalkBaseChange_transferUnit p M z)
    (stalkBaseChange_smul p _ z)
    ((transferUnit q N).stalkBaseChange z) (bijective_stalkBaseChange_transferUnit q N z)
    (stalkBaseChange_smul q _ z)
  refine ⟨e, hb, hs, fun {U V} hU hV m n => (ht _ _).trans ?_⟩
  refine Eq.trans ?_ (moduleGerm_sectionTensor (transferPullback p M) (transferPullback q N)
    (U := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) (show z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V from ⟨hU, hV⟩) _
        _).symm
  refine congrArg (tensorStalkMap _ _ z) (congrArg₂ (fun s t => s ⊗ₜ t) ?_ ?_)
  · exact (((transferUnit p M).stalkBaseChange_tmul z 1 _).trans (by rw [map_one, one_smul])).trans
      (moduleGerm_restrict_app p (transferUnit p M) inf_le_left ⟨hU, hV⟩ m).symm
  · exact (((transferUnit q N).stalkBaseChange_tmul z 1 _).trans (by rw [map_one, one_smul])).trans
      (moduleGerm_restrict_app q (transferUnit q N) inf_le_right ⟨hU, hV⟩ n).symm

/-- **The stalk of the external product** is the tensor product of the base changes, the germ of
`m ⊠ n` being the product of the germs of `m` and `n`. -/
theorem exists_boxStalkEquiv (z : (X ⨯ Y).left) :
    letI := ((prod.fst : X ⨯ Y ⟶ X).left.stalkMap z).hom.toAlgebra
    letI := ((prod.snd : X ⨯ Y ⟶ Y).left.stalkMap z).hom.toAlgebra
    ∃ e : ((X ⨯ Y).left.presheaf.stalk z
        ⊗[X.left.presheaf.stalk ((prod.fst : X ⨯ Y ⟶ X).left z)]
          stalkObj M.val ((prod.fst : X ⨯ Y ⟶ X).left z)) ⊗[(X ⨯ Y).left.presheaf.stalk z]
        ((X ⨯ Y).left.presheaf.stalk z
        ⊗[Y.left.presheaf.stalk ((prod.snd : X ⨯ Y ⟶ Y).left z)]
          stalkObj N.val ((prod.snd : X ⨯ Y ⟶ Y).left z)) →+
        stalkObj (((externalProduct X Y).obj M).obj N).val z,
      Function.Bijective e ∧ (∀ r t, e (r • t) = stalkCoeff (X ⨯ Y) z r • e t) ∧
        ∀ {U : X.left.Opens} {V : Y.left.Opens} (hU : (prod.fst : X ⨯ Y ⟶ X).left z ∈ U)
          (hV : (prod.snd : X ⨯ Y ⟶ Y).left z ∈ V) (m : DSections M U) (n : DSections N V),
          e ((1 ⊗ₜ moduleGerm M.val U _ hU m) ⊗ₜ (1 ⊗ₜ moduleGerm N.val V _ hV n)) =
            moduleGerm (((externalProduct X Y).obj M).obj N).val
              ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V) z
              ⟨hU, hV⟩ ((externalPairing X Y M N).app U V m n) :=
  exists_boxStalkEquiv_aux z _ (externalPairing X Y M N)
    (PSigma.ext (externalProduct_obj_obj_eq M N) (externalPairing_heq M N))

end SatakePackage.LanglandsSatake

end
