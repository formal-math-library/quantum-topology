import Canon.Lemmas.SatakeTheory.CompactDeRham.ImmersionPart
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Extension by zero and the direct image with proper supports

Let `i : S ⟶ X` be an immersion of smooth varieties with image `Z` and `f : X ⟶ Y` a map of smooth
varieties. For a holonomic module `M` the maps from the extension by zero `M_Z` to `f^! T` are the
maps from `(f i)_! i^* M` to `T`.

## Main results

* `CategoryTheory.exists_homEquiv_of_adjunctions`: the composition of the adjunctions.
* `CategoryTheory.linearEquivOfNatural`: linearity of natural bijections.
* `SatakeTheory.exists_extendByZero_bangEquiv`: maps `M_Z ⟶ f^! T`.
-/

universe w u v t

open CategoryTheory

noncomputable section

namespace CategoryTheory

section

variable {M D E H H' : Type*} [Category M] [Category D] [Category E] [Category H] [Category H']

/-- Maps into the sections supported on a piece `S` of `X`, as maps out of the direct image with
proper supports along `S ⟶ X ⟶ Y` of the restriction. -/
theorem exists_homEquiv_of_adjunctions {ι : E ⥤ D} (hι : ι.FullyFaithful) {A : M ⥤ D} {s : M ⥤ E}
    {star pull : E ⥤ H} {push : H ⥤ E} (adj : star ⊣ push) {f : H' ⥤ E} {bang : H ⥤ H'}
    {g : H' ⥤ H} (adj' : bang ⊣ g) (c : f ⋙ pull ≅ g)
    (Λ : ∀ m B, (A.obj m ⟶ ι.obj B) ≃ (ι.obj (s.obj m) ⟶ ι.obj (push.obj (pull.obj B))))
    (h₁ : ∀ ⦃m m'⦄ (φ : m ⟶ m') B (y : A.obj m' ⟶ ι.obj B),
      Λ m B (A.map φ ≫ y) = ι.map (s.map φ) ≫ Λ m' B y)
    (h₂ : ∀ m ⦃B B'⦄ (b : B ⟶ B') (y : A.obj m ⟶ ι.obj B),
      Λ m B' (y ≫ ι.map b) = Λ m B y ≫ ι.map (push.map (pull.map b))) :
    ∃ Θ : ∀ m T, (A.obj m ⟶ ι.obj (f.obj T)) ≃ (bang.obj (star.obj (s.obj m)) ⟶ T),
      (∀ ⦃m m'⦄ (φ : m ⟶ m') T (y : A.obj m' ⟶ ι.obj (f.obj T)),
        Θ m T (A.map φ ≫ y) = bang.map (star.map (s.map φ)) ≫ Θ m' T y) ∧
      ∀ m ⦃T T'⦄ (b : T ⟶ T') (y : A.obj m ⟶ ι.obj (f.obj T)),
        Θ m T' (y ≫ ι.map (f.map b)) = Θ m T y ≫ b := by
  refine ⟨fun m T => (Λ m (f.obj T)).trans (hι.homEquiv.symm.trans
    ((adj.homEquiv _ _).symm.trans ((c.app T).homToEquiv.trans (adj'.homEquiv _ _).symm))),
    fun m m' φ T y => ?_, fun m T T' b y => ?_⟩
  · have h : hι.preimage (ι.map (s.map φ) ≫ Λ m' (f.obj T) y) =
        s.map φ ≫ hι.preimage (Λ m' (f.obj T) y) := hι.map_injective (by simp)
    simp [h₁, h, Functor.FullyFaithful.homEquiv, Adjunction.homEquiv_naturality_left_symm]
  · have h : hι.preimage (Λ m (f.obj T) y ≫ ι.map (push.map (pull.map (f.map b)))) =
        hι.preimage (Λ m (f.obj T) y) ≫ push.map (pull.map (f.map b)) := hι.map_injective (by simp)
    have hc : push.map (pull.map (f.map b)) ≫ push.map (c.hom.app T') =
        push.map (c.hom.app T) ≫ push.map (g.map b) := by
      rw [← push.map_comp, ← push.map_comp]
      exact congrArg push.map (c.hom.naturality b)
    simp [h₂, h, hc, Functor.FullyFaithful.homEquiv, ← Adjunction.homEquiv_naturality_right_symm]

end

section Linear

variable {k : Type t} [CommRing k] {D H : Type*} [Category D] [Category H] [Preadditive D]
  [Preadditive H] [Linear k D] [Linear k H] {Q : ObjectProperty H}

/-- Bijections natural in a target of a full subcategory are linear when the functor is additive and
keeps scalars. -/
def linearEquivOfNatural {F : H ⥤ D} [F.Additive] {A : D} {L : Q.FullSubcategory}
    (e : ∀ T : Q.FullSubcategory, (A ⟶ F.obj T.obj) ≃ (L ⟶ T))
    (he : ∀ ⦃T T' : Q.FullSubcategory⦄ (b : T ⟶ T') (y : A ⟶ F.obj T.obj),
      e T' (y ≫ F.map b.hom) = e T y ≫ b) (T : Q.FullSubcategory)
    (hF : ∀ c : k, F.map (c • 𝟙 T.obj) = c • 𝟙 (F.obj T.obj)) :
    (A ⟶ F.obj T.obj) ≃ₗ[k] (L.obj ⟶ T.obj) :=
  let h : ∀ z : L ⟶ T, (e T).symm z = (e L).symm (𝟙 L) ≫ F.map z.hom := fun z =>
    (e T).injective (by rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp])
  LinearEquiv.symm
  { toFun z := (e L).symm (𝟙 L) ≫ F.map z
    invFun y := (e T y).hom
    left_inv z := congrArg (fun g => g.hom)
      (((congrArg (e T) (h (ObjectProperty.homMk z))).symm.trans ((e T).apply_symm_apply _)))
    right_inv y := (h (e T y)).symm.trans ((e T).symm_apply_apply y)
    map_add' z z' := by rw [F.map_add, Preadditive.comp_add]
    map_smul' c z := by
      have hz : c • z = z ≫ (c • 𝟙 T.obj) := by simp
      rw [hz, F.map_comp, hF]
      simp }

end Linear

end CategoryTheory

namespace SatakeTheory

open Limits DerivedCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Holonomic modules as complexes in degree zero. -/
abbrev holonomicSingle (X : SmoothVariety k) :
    (IsHolonomicDModule (X := X.obj)).FullSubcategory ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift (IsHolonomicDModule.ι ⋙ singleFunctor _ 0)
    fun M => holonomicComplexes_single _ M.property

variable [IsAlgClosed k] {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {X S Y : SmoothVariety k} {Z : Set X.obj.left.toTopCat} (hZ : IsLocallyClosed Z)

include I in
/-- For an immersion `i` with image `Z` and a map `f` of smooth varieties the maps `M_Z ⟶ f^! T` are
the maps `(f i)_! i^* M ⟶ T`. -/
theorem exists_extendByZero_bangEquiv (i : S ⟶ X) [IsImmersion (toSchemeHom i)]
    (hi : Set.range (toSchemeHom i) = Z) (f : X ⟶ Y) :
    ∃ Θ : ∀ (M : (IsHolonomicDModule (X := X.obj)).FullSubcategory) (T : Hol.{w} Y),
        ((singleFunctor _ 0).obj ((extendByZero hZ).obj M.obj) ⟶ ((P.holPull f).obj T).obj) ≃
          ((P.holBang (i ≫ f)).obj ((P.holStar i).obj ((holonomicSingle X).obj M)) ⟶ T),
      (∀ ⦃M M' : (IsHolonomicDModule (X := X.obj)).FullSubcategory⦄ (φ : M ⟶ M') (T : Hol.{w} Y)
        (y : (singleFunctor _ 0).obj ((extendByZero hZ).obj M'.obj) ⟶ ((P.holPull f).obj T).obj),
        Θ M T ((singleFunctor _ 0).map ((extendByZero hZ).map φ.hom) ≫ y) =
          (P.holBang (i ≫ f)).map ((P.holStar i).map ((holonomicSingle X).map φ)) ≫ Θ M' T y) ∧
      ∀ (M : (IsHolonomicDModule (X := X.obj)).FullSubcategory) ⦃T T' : Hol.{w} Y⦄ (b : T ⟶ T')
        (y : (singleFunctor _ 0).obj ((extendByZero hZ).obj M.obj) ⟶ ((P.holPull f).obj T).obj),
        Θ M T' (y ≫ ((P.holPull f).map b).hom) = Θ M T y ≫ b := by
  obtain ⟨Λ, h₁, h₂⟩ := exists_extendByZero_homEquiv I hZ i hi
  obtain ⟨c⟩ := P.nonempty_holPullComp i f
  exact exists_homEquiv_of_adjunctions (ι := (holonomicComplexes X.obj).ι)
    (holonomicComplexes X.obj).fullyFaithfulι
    (A := IsHolonomicDModule.ι ⋙ extendByZero hZ ⋙ singleFunctor _ 0)
    (s := holonomicSingle X) (star := P.holStar i) (pull := P.holPull i) (push := P.holPush i)
    (I.nonempty_adjunctions i).2.some (f := P.holPull f) (bang := P.holBang (i ≫ f))
    (g := P.holPull (i ≫ f)) (I.nonempty_adjunctions (i ≫ f)).1.some c
    (fun M B => Λ M.obj B) (fun M M' φ B y => h₁ φ.hom B y) (fun M B B' b y => h₂ M.obj b y)

end SatakeTheory
