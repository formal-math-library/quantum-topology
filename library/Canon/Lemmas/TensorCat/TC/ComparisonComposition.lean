/-
Composition agrees for any two presentations of the 3-category of finite tensor categories.
-/
import Canon.Lemmas.CategoryTheory.SpanLabels
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.TC.Comparison

/-!
# Composition in presentations of the 3-category of finite tensor categories

Let `P` and `P'` be presentations of two functors `A` and `A'` as the symmetric monoidal 3-category
of finite tensor categories. The equivalences between the homotopy categories of `A` and `A'` that
carry the cells with a label in `A` to those with the same label in `A'` commute with composition:
with that of 1-morphisms and 2-morphisms along objects, and with that of 2-morphisms and 3-morphisms
along 1-morphisms.

## Main definitions and results

* `TensorCat.LabelComparison.CommutesWithComposition`: functors between the homotopy categories of
  spaces of arrows that commute with composition.
* `TensorCat.LabelComparison.exists_equivalence_composition`: composition along objects.
* `TensorCat.LabelComparison.exists_equivalence_composition_two`: composition along 1-morphisms.
-/

universe w

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat.LabelComparison

open TCPresentation (IsNaturalComposite)

section Spaces

variable {n : ℕ}

/-- Let `E₁`, `E₂` and `E₃` be functors between the homotopy categories of the arrows from `x` to
`y`, from `y` to `z` and from `x` to `z` of `X` and those of the arrows between the corresponding
objects of `X'`. They commute with composition when the homotopy categories of the composition
witnesses of `X` and `X'` over these objects are equivalent in such a way that, up to natural
isomorphism, the two sides of a witness and its composite are carried to one another by `E₁`, `E₂`
and `E₃`. -/
def CommutesWithComposition {X X' : NUpleSimplicialSpace.{w} (n + 2)} {x y z : X.Obj}
    {x' y' z' : X'.Obj} (E₁ : hoCat (X.homSpace x y) ⥤ hoCat (X'.homSpace x' y'))
    (E₂ : hoCat (X.homSpace y z) ⥤ hoCat (X'.homSpace y' z'))
    (E₃ : hoCat (X.homSpace x z) ⥤ hoCat (X'.homSpace x' z')) : Prop :=
  ∃ Z : hoCat (X.compSpace x y z) ≌ hoCat (X'.compSpace x' y' z'),
    Nonempty (Z.functor ⋙ hoCat.map (X'.compFirst x' y' z') ≅
      hoCat.map (X.compFirst x y z) ⋙ E₁) ∧
    Nonempty (Z.functor ⋙ hoCat.map (X'.compSecond x' y' z') ≅
      hoCat.map (X.compSecond x y z) ⋙ E₂) ∧
    Nonempty (Z.functor ⋙ hoCat.map (X'.compComposite x' y' z') ≅
      hoCat.map (X.compComposite x y z) ⋙ E₃)

/-- Composition that is given naturally by arrows is given on labels in the homotopy categories. -/
theorem nonempty_spanLabels {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {T : Type*} {S : T → T → Type*}
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (h : IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km) :
    Nonempty (SpanLabels (S := S) ((hoCat.map φ₁).prod' (hoCat.map φ₂)) (hoCat.map φ₃)
      (H := fun τ => (hoCat.mk (F τ), hoCat.mk (G τ))) (K := fun τ => hoCat.mk (K τ))
      (fun _ _ s => Prod.mkHom (hoCat.homMk (Fm s)) (hoCat.homMk (Gm s)))
      (fun _ _ s => hoCat.homMk (Km s))) := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  have iso : ∀ {V : NUpleSimplicialSpace.{w} (n + 1)} {x y : V.Obj} {f : (V.homSpace x y).Obj},
      TCPresentation.IsInvertibleArrow V f → IsIso (hoCat.homMk f) := fun hf =>
    FurtherTheory.FusionLoops.HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hf
  choose u h₁ h₂ h₃ using fun (τ τ' : T) (s : S τ τ') => hnat s
  have sq : ∀ {V V' : NUpleSimplicialSpace.{w} (n + 1)} (φ : V ⟶ V') {x y : V.Obj}
      {v : (V.homSpace x y).Obj} {x' y' : V'.Obj} {f : (V'.homSpace (objMap φ x) x').Obj}
      {g : (V'.homSpace (objMap φ y) y').Obj} {r : (V'.homSpace x' y').Obj},
      TCPresentation.IsCommutingSquare V' (objMap (homSpaceMap φ x y) v) g f r →
        (hoCat.map φ).map (hoCat.homMk v) ≫ hoCat.homMk g = hoCat.homMk f ≫ hoCat.homMk r := by
    intro V V' φ x y v x' y' f g r hs
    exact (congrArg (· ≫ hoCat.homMk g) (hoCat.map_map_homMk φ v)).trans
      (FurtherTheory.FusionLoops.HigherCat.hoCat_homMk_comp_eq_of_isCommutingSquare hs)
  exact ⟨{ obj := fun τ => hoCat.mk (t τ)
           fst := fun τ => (@asIso _ _ _ _ _ (iso (hinv τ).1)).prod
             (@asIso _ _ _ _ _ (iso (hinv τ).2.1))
           snd := fun τ => @asIso _ _ _ _ _ (iso (hinv τ).2.2)
           map := fun {τ τ'} s => hoCat.homMk (u τ τ' s)
           map_fst := fun {τ τ'} s => Prod.ext (sq φ₁ (h₁ τ τ' s)) (sq φ₂ (h₂ τ τ' s))
           map_snd := fun {τ τ'} s => sq φ₃ (h₃ τ τ' s) }⟩

/-- Let composition be given naturally by labelled arrows in two families of complete spaces, and
let witnesses have the homotopy categories of pairs of arrows. Equivalences of homotopy categories
of arrows that carry labels to labels then commute with composition. -/
theorem exists_equivalence_of_isNaturalComposite
    {W V₁ V₂ V₃ W' V₁' V₂' V₃' : NUpleSimplicialSpace.{w} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {φ₁' : W' ⟶ V₁'} {φ₂' : W' ⟶ V₂'} {φ₃' : W' ⟶ V₃'}
    [((hoCat.map φ₁).prod' (hoCat.map φ₂)).IsEquivalence]
    [((hoCat.map φ₁').prod' (hoCat.map φ₂')).IsEquivalence]
    (hV₁ : IsCompleteNFoldSegal V₁) (hV₂ : IsCompleteNFoldSegal V₂)
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    {F' : T → V₁'.Obj} {G' : T → V₂'.Obj} {K' : T → V₃'.Obj}
    {Fm' : ∀ {τ τ' : T}, S τ τ' → (V₁'.homSpace (F' τ) (F' τ')).Obj}
    {Gm' : ∀ {τ τ' : T}, S τ τ' → (V₂'.homSpace (G' τ) (G' τ')).Obj}
    {Km' : ∀ {τ τ' : T}, S τ τ' → (V₃'.homSpace (K' τ) (K' τ')).Obj}
    (h : IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km)
    (h' : IsNaturalComposite φ₁' φ₂' φ₃' F' G' K' Fm' Gm' Km')
    (hT : ∀ (a : V₁.Obj) (b : V₂.Obj), ∃ τ, IsEquivalentObj _ (F τ) a ∧ IsEquivalentObj _ (G τ) b)
    (hS : ∀ {τ τ' : T} (a : (V₁.homSpace (F τ) (F τ')).Obj) (b : (V₂.homSpace (G τ) (G τ')).Obj),
      ∃ s : S τ τ', IsEquivalentObj _ (Fm s) a ∧ IsEquivalentObj _ (Gm s) b)
    (E₁ : hoCat V₁ ≌ hoCat V₁') (E₂ : hoCat V₂ ≌ hoCat V₂') (E₃ : hoCat V₃ ⥤ hoCat V₃')
    (e₁ : ∀ τ, E₁.functor.obj (hoCat.mk (F τ)) ≅ hoCat.mk (F' τ))
    (e₂ : ∀ τ, E₂.functor.obj (hoCat.mk (G τ)) ≅ hoCat.mk (G' τ))
    (e₃ : ∀ τ, E₃.obj (hoCat.mk (K τ)) ≅ hoCat.mk (K' τ))
    (he₁ : ∀ {τ τ' : T} (s : S τ τ'), E₁.functor.map (hoCat.homMk (Fm s)) ≫ (e₁ τ').hom =
      (e₁ τ).hom ≫ hoCat.homMk (Fm' s))
    (he₂ : ∀ {τ τ' : T} (s : S τ τ'), E₂.functor.map (hoCat.homMk (Gm s)) ≫ (e₂ τ').hom =
      (e₂ τ).hom ≫ hoCat.homMk (Gm' s))
    (he₃ : ∀ {τ τ' : T} (s : S τ τ'), E₃.map (hoCat.homMk (Km s)) ≫ (e₃ τ').hom =
      (e₃ τ).hom ≫ hoCat.homMk (Km' s)) :
    ∃ Z : hoCat W ≌ hoCat W',
      Nonempty (Z.functor ⋙ hoCat.map φ₁' ≅ hoCat.map φ₁ ⋙ E₁.functor) ∧
      Nonempty (Z.functor ⋙ hoCat.map φ₂' ≅ hoCat.map φ₂ ⋙ E₂.functor) ∧
      Nonempty (Z.functor ⋙ hoCat.map φ₃' ≅ hoCat.map φ₃ ⋙ E₃) := by
  obtain ⟨L⟩ := nonempty_spanLabels h
  obtain ⟨L'⟩ := nonempty_spanLabels h'
  let P := ((hoCat.map φ₁).prod' (hoCat.map φ₂)).asEquivalence
  let P' := ((hoCat.map φ₁').prod' (hoCat.map φ₂')).asEquivalence
  let Z := P.trans ((E₁.prod E₂).trans P'.symm)
  let θ : Z.functor ⋙ P'.functor ≅ P.functor ⋙ (E₁.prod E₂).functor :=
    Functor.isoWhiskerLeft (P.functor ⋙ (E₁.prod E₂).functor) P'.counitIso
  refine ⟨Z, ⟨Functor.isoWhiskerRight θ (CategoryTheory.Prod.fst _ _)⟩,
    ⟨Functor.isoWhiskerRight θ (CategoryTheory.Prod.snd _ _)⟩,
    L.exists_natIso L' ?_ ?_ (E := (E₁.prod E₂).functor) (fun τ => (e₁ τ).prod (e₂ τ)) e₃ ?_ he₃ θ⟩
  · rintro ⟨a, b⟩
    obtain ⟨τ, h₁, h₂⟩ := hT a.as b.as
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj h₁
    obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj h₂
    exact ⟨τ, ⟨i.prod j⟩⟩
  · rintro τ τ' ⟨φ, ψ⟩
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq
      (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hV₁).1 φ
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq
      (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hV₂).1 ψ
    obtain ⟨s, h₁, h₂⟩ := hS a b
    exact ⟨s, Prod.ext (hoCat.homMk_eq_of_isEquivalentObj h₁)
      (hoCat.homMk_eq_of_isEquivalentObj h₂)⟩
  · exact fun s => Prod.ext (he₁ s) (he₂ s)

variable {X : NUpleSimplicialSpace.{w} (n + 2)}

open FurtherTheory.FusionLoops in
/-- The two sides of composition witnesses are levelwise an equivalence to pairs of arrows. -/
theorem isWeakEquivalence_compEdges (hX : IsCompleteNFoldSegal X) (x y z : X.Obj)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((X.compEdges x y z).app K) := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.1.isSegalSpace_curry_comp_evaluation K.unop
  let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
    (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have key : IsWeakEquivalence (CartesianMonoidalCategory.lift
      (compSpace.first S (p x) (p y) (p z)) (compSpace.second S (p x) (p y) (p z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ S
      (HigherCat.IsSegalSpace.isHomotopyPullback_δ h).isWeakEquivalence_lift _ _ _ _
  exact key

open FurtherTheory.FusionLoops in
/-- In a complete fold Segal space composition witnesses have the homotopy category of pairs of
composable arrows. -/
theorem isEquivalence_sides (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    ((hoCat.map (X.compFirst x y z)).prod' (hoCat.map (X.compSecond x y z))).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_prod'_map (hX.1.compSpace x y z) (hX.1.homSpace x y)
    (hX.1.homSpace y z) _ _ (isWeakEquivalence_compEdges hX x y z)

end Spaces

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

section Labels

variable (P : TCPresentation k A)

/-- The spaces of 1-morphisms between labelled objects are complete. -/
theorem complete_one (C D : FinTensorCat.{w, w, w + 1} k) :
    IsCompleteNFoldSegal (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) :=
  FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace P.complete _ _

/-- The spaces of 2-morphisms between labelled 1-morphisms are complete. -/
theorem complete_two {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D) :
    IsCompleteNFoldSegal (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) :=
  FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace (complete_one P C D) _ _

end Labels

/-- **Composition along objects** is the same for any two presentations `P` and `P'` of the
3-category of finite tensor categories. The homotopy categories of 1-morphisms between the objects
of finite tensor categories are equivalent, by equivalences that carry the 1-morphism of every
bimodule category and the 2-morphism of every bimodule functor to those with the same label, and
that commute with composition along objects. -/
theorem exists_equivalence_composition (P : TCPresentation k A) (P' : TCPresentation k A') :
    ∃ (E : ∀ C D, hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) ≌
        hoCat (oneHom (A'.obj (1 : ℕ)) (P'.obj C) (P'.obj D)))
      (e : ∀ {C D} (M : FinBimodCat k C D),
        (E C D).functor.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M)),
      (∀ {C D} {M N : FinBimodCat k C D} (f : M ⟶ N),
        (E C D).functor.map (hoCat.homMk (P.two f)) ≫ (e N).hom =
          (e M).hom ≫ hoCat.homMk (P'.two f)) ∧
      ∀ B C D, CommutesWithComposition (E B C).functor (E C D).functor (E B D).functor := by
  choose E e he using exists_equivalence_one P P'
  refine ⟨E, fun {C D} => e C D, fun {C D _ _} => he C D, fun B C D => ?_⟩
  have := isEquivalence_sides P.complete (P.obj B) (P.obj C) (P.obj D)
  have := isEquivalence_sides P'.complete (P'.obj B) (P'.obj C) (P'.obj D)
  refine exists_equivalence_of_isNaturalComposite (complete_one P B C) (complete_one P C D)
    (P.composite B C D) (P'.composite B C D) (fun a b => ?_) (fun {τ τ'} a b => ?_)
    (E B C) (E C D) (E B D).functor
    (fun τ => e B C τ.1) (fun τ => e C D τ.2.1) (fun τ => e B D τ.2.2.1)
    (fun s => he B C s.1.1) (fun s => he C D s.1.2.1) (fun s => he B D s.1.2.2)
  · obtain ⟨M, hM⟩ := P.one_essSurj a
    obtain ⟨N, hN⟩ := P.one_essSurj b
    obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
    exact ⟨⟨M, N, Q, c⟩, hM, hN⟩
  · obtain ⟨M, N, Q, c⟩ := τ
    obtain ⟨M', N', Q', c'⟩ := τ'
    obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    obtain ⟨h, hh⟩ : ∃ h, c.IsInduced c' f g h :=
      c.isRelativeDeligneProduct.exists_isInducedFunctor Q'.isFiniteAbelian.abelian
        c.isBimoduleBalanced c'.isBimoduleBalanced Q.leftAction_bilinear.1
        Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1 f g
    exact ⟨⟨(f, g, h), hh⟩, hf, hg⟩

/-- **Composition along 1-morphisms** is the same for any two presentations `P` and `P'` of the
3-category of finite tensor categories. The homotopy categories of 2-morphisms between the
1-morphisms of bimodule categories are equivalent, by equivalences that carry the 2-morphism of
every bimodule functor and the 3-morphism of every bimodule transformation to those with the same
label, and that commute with composition along 1-morphisms. -/
theorem exists_equivalence_composition_two (P : TCPresentation k A) (P' : TCPresentation k A')
    (C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ (E : ∀ M N : FinBimodCat k C D, hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) ≌
        hoCat (twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N)))
      (e : ∀ {M N : FinBimodCat k C D} (f : M ⟶ N),
        (E M N).functor.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f)),
      (∀ {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g),
        (E M N).functor.map (hoCat.homMk (P.three η)) ≫ (e g).hom =
          (e f).hom ≫ hoCat.homMk (P'.three η)) ∧
      ∀ M N Q, CommutesWithComposition (E M N).functor (E N Q).functor (E M Q).functor := by
  choose E e he using fun M N : FinBimodCat k C D => exists_equivalence_two P P' M N
  refine ⟨E, fun {M N} => e M N, fun {M N _ _} => he M N, fun M N Q => ?_⟩
  have := isEquivalence_sides (complete_one P C D) (P.one M) (P.one N) (P.one Q)
  have := isEquivalence_sides (complete_one P' C D) (P'.one M) (P'.one N) (P'.one Q)
  refine exists_equivalence_of_isNaturalComposite (complete_two P M N) (complete_two P N Q)
    (P.three_hcomp M N Q) (P'.three_hcomp M N Q) (fun a b => ?_) (fun {τ τ'} a b => ?_)
    (E M N) (E N Q) (E M Q).functor (fun τ => e M N τ.1) (fun τ => e N Q τ.2)
    (fun τ => e M Q (τ.1 ≫ τ.2)) (fun s => he M N s.1) (fun s => he N Q s.2) (fun s => he M Q _)
  · obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    exact ⟨(f, g), hf, hg⟩
  · obtain ⟨η, hη⟩ := P.three_surjective a
    obtain ⟨θ, hθ⟩ := P.three_surjective b
    exact ⟨(η, θ), hη, hθ⟩

end TensorCat.LabelComparison
