import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportedClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportFunctor

/-!
# Exchange on a torsor over part of the base

Let `Z ⟶ B` have the self product `Z ×_B Z`, and `γ : W ⟶ Z ×_B Z` be closed with projections
`f` and `a`.  If `γ` meets every point over two points off an open `U` of `Z`, and `a` and `f`
have the same preimage of `U`, then on complexes from `B` the part supported off `U` of the direct
image followed by the inverse image to `Z` is `f_* f^!`.

## Main results

* `LanglandsSatake.nonempty_supportedExchange`
* `LanglandsSatake.nonempty_supportedExchange_hol`: for holonomic complexes.
-/

universe w u v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open ClassicalLanglands.ProperComparison _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X : SmoothVariety k} {U V : X.obj.left.Opens}

/-- The supported part of an object vanishing on a second open vanishes on it. -/
theorem vanishesOn_supportFunctor_obj {M : H X} (hM : O.vanishesOn X V M) :
    O.vanishesOn X V ((supportFunctor O U).obj M) := by
  have h := (isSupportPart_supportι O U M).pull (openInclusion X V)
  have := h.isIso_of_vanishesOn ((O.pull _).map_isZero hM)
  exact hM.of_iso (asIso ((O.pull (openInclusion X V)).map ((supportι O U).app M)))

/-- Taking the supported part twice is taking it once. -/
def supportFunctorTwiceIso : supportFunctor O U ⋙ supportFunctor O U ≅ supportFunctor O U :=
  haveI : ∀ M, IsIso ((supportι O U).app ((supportFunctor O U).obj M)) := fun M =>
    (isSupportPart_supportι O U _).isIso_of_vanishesOn (isSupportPart_supportι O U M).vanishesOn
  NatIso.ofComponents (fun M => asIso ((supportι O U).app ((supportFunctor O U).obj M)))
    fun _ => (supportι O U).naturality _

variable {B Z T W : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : W ⟶ T} {f a : W ⟶ Z}
  {U : Z.obj.left.Opens}

/-- **The exchange.** -/
theorem nonempty_supportedExchange
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a) (hq : a ≫ q = f ≫ q)
    (hU : toSchemeHom a ⁻¹ᵁ U = toSchemeHom f ⁻¹ᵁ U) (adj : O.push γ ⊣ O.pull γ)
    (hcounit : ∀ M, O.vanishesOn T (toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U) M →
      IsIso (adj.counit.app M)) :
    Nonempty (O.pull q ⋙ supportFunctor O U ⋙ O.push q ⋙ O.pull q ⋙ supportFunctor O U ≅
      O.pull q ⋙ supportFunctor O U ⋙ O.pull f ⋙ O.push f) := by
  obtain ⟨bc⟩ := O.baseChange p₂ p₁ q q h
  obtain ⟨ea⟩ := O.pullComp γ p₂
  obtain ⟨ef⟩ := O.pushComp γ p₁
  obtain ⟨ca⟩ := O.pullComp a q
  obtain ⟨cf⟩ := O.pullComp f q
  rw [ha] at ea
  rw [hf] at ef
  rw [hq] at ca
  let S := supportFunctor O U
  let S₁ := supportFunctor O (toSchemeHom p₁ ⁻¹ᵁ U)
  let F := O.pull q ⋙ S ⋙ O.pull p₂ ⋙ S₁
  have hF : ∀ M, IsIso (adj.counit.app (F.obj M)) := fun M => hcounit _ <| vanishesOn_sup O
    (isSupportPart_supportι O _ _).vanishesOn
    (vanishesOn_supportFunctor_obj O (O.vanishesOn_pull p₂
      (isSupportPart_supportι O _ _).vanishesOn))
  -- the left side comes from `γ`
  let e₀ : F ⋙ O.pull γ ⋙ O.push γ ≅ F :=
    NatIso.ofComponents (fun M => asIso (adj.counit.app (F.obj M)))
      fun g => adj.counit.naturality (F.map g)
  let e₁ : O.pull q ⋙ S ⋙ O.push q ⋙ O.pull q ⋙ S ≅ F ⋙ O.pull γ ⋙ O.push f :=
    Functor.isoWhiskerLeft (O.pull q ⋙ S) (Functor.isoWhiskerRight bc S) ≪≫
      Functor.isoWhiskerLeft (O.pull q ⋙ S ⋙ O.pull p₂) (supportPushIso O p₁ U).symm ≪≫
      Functor.isoWhiskerRight e₀.symm (O.push p₁) ≪≫
      Functor.isoWhiskerLeft (F ⋙ O.pull γ) ef
  -- inverse images along the two projections agree
  have hγ : toSchemeHom γ ⁻¹ᵁ (toSchemeHom p₁ ⁻¹ᵁ U) = toSchemeHom f ⁻¹ᵁ U := by
    subst hf
    rfl
  let S' := supportFunctor O (toSchemeHom f ⁻¹ᵁ U)
  let e₂ : S ⋙ O.pull a ≅ O.pull a ⋙ S' :=
    supportPullIso O a U ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (supportFunctor O) hU))
  let e₃ : S₁ ⋙ O.pull γ ≅ O.pull γ ⋙ S' :=
    supportPullIso O γ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (supportFunctor O) hγ))
  let e₄ : F ⋙ O.pull γ ≅ O.pull q ⋙ S ⋙ O.pull f :=
    Functor.isoWhiskerLeft (O.pull q ⋙ S ⋙ O.pull p₂) e₃ ≪≫
      Functor.isoWhiskerLeft (O.pull q ⋙ S) (Functor.isoWhiskerRight ea S') ≪≫
      Functor.isoWhiskerLeft (O.pull q) (Functor.isoWhiskerRight e₂ S') ≪≫
      Functor.isoWhiskerRight (ca ≪≫ cf.symm) (S' ⋙ S') ≪≫
      Functor.isoWhiskerLeft (O.pull q ⋙ O.pull f) (supportFunctorTwiceIso O) ≪≫
      Functor.isoWhiskerLeft (O.pull q) (supportPullIso O f U).symm
  exact ⟨e₁ ≪≫ Functor.isoWhiskerRight e₄ (O.push f)⟩

section Holonomic

open DerivedGeometry _root_.DerivedGeometry ClassicalLanglands _root_.ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {B Z T W : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : W ⟶ T} {f a : W ⟶ Z}
  {U : Z.obj.left.Opens}

include I in
/-- The counit of a closed immersion is invertible at the objects vanishing off it. -/
theorem isIso_counit_of_vanishesOn {X Y : SmoothVariety k} (g : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom g)] (adj : P.holPush g ⊣ P.holPull g) [IsIso adj.unit]
    (V : Y.obj.left.Opens) (hV : ∀ p, p ∈ V ∨ p ∈ Set.range (toSchemeHom g)) (M : Hol.{w} Y)
    (hM : I.operations.vanishesOn Y V M) : IsIso (adj.counit.app M) := by
  let hff := adj.fullyFaithfulLOfIsIsoUnit
  have := hff.full
  have := hff.faithful
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn P I g V hV (M := M) hM
  exact adj.isIso_counit_app_of_iso e.symm

/-- **The exchange for holonomic complexes**, `γ` being closed and covering what is over two
points off the open. -/
theorem nonempty_supportedExchange_hol
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a) (hq : a ≫ q = f ≫ q)
    (hU : toSchemeHom a ⁻¹ᵁ U = toSchemeHom f ⁻¹ᵁ U) [IsClosedImmersion (toSchemeHom γ)]
    (hcover : ∀ p, p ∈ toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U ∨
      p ∈ Set.range (toSchemeHom γ)) :
    Nonempty (P.holPull q ⋙ supportFunctor I.operations U ⋙ P.holPush q ⋙ P.holPull q ⋙
        supportFunctor I.operations U ≅
      P.holPull q ⋙ supportFunctor I.operations U ⋙ P.holPull f ⋙ P.holPush f) := by
  obtain ⟨adj, hu⟩ := I.closedAdj γ ‹_›
  exact nonempty_supportedExchange (H := fun X : SmoothVariety k => Hol.{w} X) (U := U)
    I.operations h hf ha hq hU adj
    (isIso_counit_of_vanishesOn I γ adj (toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U) hcover)

end Holonomic

end SatakePackage.LanglandsSatake

end
