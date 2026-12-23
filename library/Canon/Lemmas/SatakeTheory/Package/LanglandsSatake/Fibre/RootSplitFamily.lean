import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.SumAmbient
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.ProductFlat
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationLocal

/-!
# Pairs of lattices at two distinct roots

Where `s` is invertible the pairs of lattices with roots `0` and `s` are a closed part of the
family of lattices with the roots `tᵃ (t - s)ᶜ`. The translation carries this part to the one with
the two levels exchanged, by the exchange of the factors over the involution of the parameters, and
so it carries modules pushed forward from the one to modules pushed forward from the other.

## Main results

* `LanglandsSatake.isClosedImmersion_familySumAmbient`: the closed part.
* `LanglandsSatake.isIso_swap_baseMap`: the exchange of the factors.
* `LanglandsSatake.nonempty_translation_sum_iso`: the translation on modules of the sums.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial
  ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b c : ℕ} {R : Type u} [CommRing R] [Algebra k R]

/-- The sum in the coordinates of the two levels, on all the factors. -/
theorem mono_sumFactors : Mono (Pi.lift fun j => sumFactor ρ a c j) := by
  have : IsClosedImmersion (Pi.lift fun j => sumFactor ρ a c j).left :=
    closedImmersionOver_pi_lift_prod
      (fun j => splitHom (1 : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j a ⊕ ρ.Slots j c) k)
        ⟨1, one_mul 1, one_mul 1⟩) fun _ => isClosedImmersion_splitHom _ _
  exact Over.mono_of_mono_left _

variable (P : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hP : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, P j * D = 1)

/-- The family of sums is a monomorphism. -/
theorem mono_familySumAmbient : Mono (familySumAmbient ρ P hP) := by
  constructor
  intro T g g' e
  have es : g ≫ prod.snd = g' ≫ prod.snd := by
    have := congrArg (· ≫ prod.snd) e
    simpa only [Category.assoc, familySumAmbient_snd] using this
  refine Limits.prod.hom_ext ((mono_sumFactors ρ).right_cancellation _ _
    (Pi.hom_ext _ _ fun j => ?_)) es
  have hf := congrArg (· ≫ prod.fst ≫ latticeProj ρ b j) e
  simp only [Category.assoc, familySumAmbient_factor] at hf
  have hm := (mono_matrixImageHom (k := k) (squareRows (P j))
    (exists_rightInverse_squareRows (hP j))).right_cancellation
      (g ≫ prod.map (sumFactor ρ a c j) (𝟙 _)) (g' ≫ prod.map (sumFactor ρ a c j) (𝟙 _))
      (Limits.prod.hom_ext (by simpa only [Category.assoc] using hf)
        (by simp only [Category.assoc, matrixImageHom_snd, prod.map_snd, Category.comp_id, es]))
  have := congrArg (· ≫ prod.fst) hm
  simpa only [Category.assoc, prod.map_fst, Pi.lift_π] using this

/-- **The pairs of lattices at the two roots are a closed part of the family.** -/
theorem isClosedImmersion_familySumAmbient :
    IsClosedImmersion (familySumAmbient ρ P hP).left := by
  let X := ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k
  have := mono_familySumAmbient ρ P hP
  have hX : IsProper X.hom := by
    have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsProper
    exact ObjectProperty.prop_prod (MorphismProperty.overObj @IsProper) _ _
      (ρ.isProper_latticeAmbient a k) (ρ.isProper_latticeAmbient c k)
  have : IsProper (prod.snd : X ⨯ baseOver k R ⟶ baseOver k R).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_prod_left X (baseOver k R)) hX
  have : IsSeparated (prod.snd : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ baseOver k R).left :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_prod_left _ (baseOver k R))
      (haveI := ρ.isProper_latticeAmbient b k; inferInstance)
  have : IsProper ((familySumAmbient ρ P hP).left ≫
      (prod.snd : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ baseOver k R).left) := by
    rw [← Over.comp_left, familySumAmbient_snd]
    infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).2
    ⟨IsProper.of_comp _ (prod.snd : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ baseOver k R).left,
      inferInstance⟩

variable {σ : R →ₐ[k] R} (hσ : σ.comp σ = AlgHom.id k R)

include hσ in
/-- The exchange of the factors over the involution is an isomorphism. -/
theorem isIso_swap_baseMap (X Y : Over (Spec (CommRingCat.of k))) :
    IsIso (prod.map (prod.lift prod.snd prod.fst) (baseMap k σ) :
      (X ⨯ Y) ⨯ baseOver k R ⟶ (Y ⨯ X) ⨯ baseOver k R).left := by
  have h : baseMap k σ ≫ baseMap k σ = 𝟙 _ := by
    rw [baseMap_comp_baseMap, hσ]
    exact Over.OverMorphism.ext (Spec.map_id _)
  let e : baseOver k R ≅ baseOver k R := ⟨baseMap k σ, baseMap k σ, h, h⟩
  exact inferInstanceAs (IsIso ((Over.forget _).map (prod.mapIso (prod.braiding X Y) e).hom))

variable {s : R} (hs : σ s = -s) [CharZero k]

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

include hσ hs in
/-- **The translation on modules of the sums**: for rows `P` at the roots `0, s` and `Q` at the
same roots with the levels exchanged it carries the pushforward of a module along the sums of `Q`
to that of the exchanged module along the sums of `P`. -/
theorem nonempty_translation_sum_iso (hsu : IsUnit s) (hb : a + c = b) {r q r' q' : R[X]}
    (h : IsRootMultiplier a c s r q) (h' : IsRootMultiplier c a s r' q')
    [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R).hom]
    [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
    [Smooth ((ρ.latticeAmbient c k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R).hom] :
    haveI := isIso_swap_baseMap hσ (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)
    Nonempty (pushforwardDModule (familySumAmbient ρ (slotRootSplit ρ c a b s r' q')
          (fun j => (exists_inverse_slotRootSplit ρ hsu h' (by omega) j).imp fun _ e => e.1)) ⋙
        restrictDModules (productTranslation ρ b hσ hs).hom ≅
      restrictDModules (prod.map (prod.lift prod.snd prod.fst) (baseMap k σ) :
          (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶ _) ⋙
        pushforwardDModule (familySumAmbient ρ (slotRootSplit ρ a c b s r q)
          (fun j => (exists_inverse_slotRootSplit ρ hsu h hb j).imp fun _ e => e.1))) := by
  have := isIso_swap_baseMap hσ (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)
  have : IsIso (productTranslation ρ b hσ hs).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (productTranslation ρ b hσ hs).hom))
  have := isClosedImmersion_familySumAmbient ρ (slotRootSplit ρ c a b s r' q')
    (fun j => (exists_inverse_slotRootSplit ρ hsu h' (by omega) j).imp fun _ e => e.1)
  have := isClosedImmersion_familySumAmbient ρ (slotRootSplit ρ a c b s r q)
    (fun j => (exists_inverse_slotRootSplit ρ hsu h hb j).imp fun _ e => e.1)
  exact nonempty_pushforwardDModule_restrictDModules_iso _ _ _ _
    (familySumAmbient_slotRootSplit_exchange ρ hσ hs hsu hb h h')

end SatakePackage.LanglandsSatake

end
