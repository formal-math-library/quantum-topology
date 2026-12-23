import Canon.Lemmas.MainEquivalence.DegreeParts.KeptInvariants
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedTorusStep
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Kernels of invariants

A finite group acts on a prestack `P` over `P'` and on a sheaf `K` on it.  The invariants `K'` of
the direct image of `K` receive a universal invariant arrow `κ` from `K` to inverse images from
`P'`.  It stays universal after products with sheaves from `P'` and after base change.  So the
images of sheaves under a functor with kernel `K` have universal invariant arrows to the images
under the functor with kernel `K'`.

See more: Grothendieck, *Sur quelques points d'algèbre homologique*, Chapter 5.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedSheaf.tensor`: products of sheaves with actions.

## Main results

* `ActedSheaf.exists_isUniversalInvariant`: the invariants of a direct image.
* `IsUniversalInvariant.whiskerLeft`, `IsUniversalInvariant.pullback`: the projection formula and
  base change.
* `HasKernel.exists_isUniversalInvariant`, `comp_map_of_kernel`: functors with kernels.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Products of inverse images along maps that compose. -/
theorem restrictArrow_μ {A B C : Prestack k} {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C} (h : σ ≫ s = j)
    (X Y : sheafColours C) :
    μ (colourPullback σ) ((colourPullback s).obj X) ((colourPullback s).obj Y) ≫
        restrictArrow (colourPullback σ) (colourPullback_of_comp h) (μ (colourPullback s) X Y) =
      (eqToHom (Functor.congr_obj (colourPullback_of_comp h) X) ⊗ₘ
        eqToHom (Functor.congr_obj (colourPullback_of_comp h) Y)) ≫ μ (colourPullback j) X Y := by
  subst h
  obtain ⟨e, he, he'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp σ s
  have h₁ (A) : e.hom.app A = eqToHom (Functor.congr_obj (colourPullback_of_comp rfl) A) :=
    (he' A).choose_spec
  have := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  rw [h₁, h₁, h₁, Functor.LaxMonoidal.comp_μ] at this
  exact (Category.assoc _ _ _).symm.trans this

/-- **Arrows to the images under a kernel of invariants are natural.** -/
theorem comp_map_of_kernel {P P' X X' Y : Prestack k} {r : P ⟶ P'} {a' : P' ⟶ Y} {b' : P' ⟶ X'}
    {b : P ⟶ X} {q : X ⟶ X'} {K' : sheafColours P'} {Φ : sheafColours Y ⥤ sheafColours X'}
    (w : b ≫ q = r ≫ b')
    (η' : colourPullback a' ⋙ tensorRight K' ⟶ Φ ⋙ colourPullback b') {L : sheafColours P}
    (κ : L ⟶ (colourPullback r).obj K') {F F₂ : sheafColours Y} {f : F ⟶ F₂}
    {N N₂ : sheafColours X} {n : N ⟶ N₂}
    {η : (colourPullback r).obj ((colourPullback a').obj F) ⊗ L ⟶ (colourPullback b).obj N}
    (hη : (colourPullback b).IsUniversalArrowTo η)
    {η₂ : (colourPullback r).obj ((colourPullback a').obj F₂) ⊗ L ⟶ (colourPullback b).obj N₂}
    (hn : η ≫ (colourPullback b).map n =
      (colourPullback r).map ((colourPullback a').map f) ▷ L ≫ η₂)
    {ν : N ⟶ (colourPullback q).obj (Φ.obj F)} {ν₂ : N₂ ⟶ (colourPullback q).obj (Φ.obj F₂)}
    (hν : η ≫ squareArrow ((colourPullback_of_comp w).trans (colourPullback_comp rfl)) ν =
      ((colourPullback r).obj ((colourPullback a').obj F) ◁ κ ≫ μ (colourPullback r) _ K') ≫
        (colourPullback r).map (η'.app F))
    (hν₂ : η₂ ≫ squareArrow ((colourPullback_of_comp w).trans (colourPullback_comp rfl)) ν₂ =
      ((colourPullback r).obj ((colourPullback a').obj F₂) ◁ κ ≫ μ (colourPullback r) _ K') ≫
        (colourPullback r).map (η'.app F₂)) :
    ν ≫ (colourPullback q).map (Φ.map f) = n ≫ ν₂ := by
  let s := (colourPullback_of_comp w).trans (colourPullback_comp rfl)
  have hs {x y : N ⟶ (colourPullback q).obj (Φ.obj F₂)}
      (h : η ≫ squareArrow s x = η ≫ squareArrow s y) : x = y := by
    refine (hη _).1 ((cancel_mono (eqToHom (Functor.congr_obj s (Φ.obj F₂)))).1 ?_)
    simpa [squareArrow] using h
  refine hs ?_
  have h₁ : squareArrow s (n ≫ ν₂) = (colourPullback b).map n ≫ squareArrow s ν₂ := by
    simp [squareArrow]
  have h₂ : (colourPullback a').map f ▷ K' ≫ η'.app F₂ =
      η'.app F ≫ (colourPullback b').map (Φ.map f) := η'.naturality f
  have h₃ := μ_natural_left (colourPullback r) ((colourPullback a').map f) K'
  rw [squareArrow_comp, ← Category.assoc, hν, h₁, ← Category.assoc, hn, Category.assoc _ η₂, hν₂]
  rw [Category.assoc, ← Functor.map_comp, ← h₂, Functor.map_comp, Category.assoc, ← reassoc_of% h₃]
  simp only [Category.assoc, whisker_exchange_assoc]

variable {H : Type*} [Group H]

section Maps

variable [Finite H] {X Y : Prestack k} {B C : Type*} [Category* B] [Category* C]
  {R : sheafColours X ⥤ B} {R' : sheafColours Y ⥤ C} {c : B} {c' : C}

/-- Universal invariant arrows to values of a functor of sheaves. -/
theorem exists_isUniversalInvariant_sheaf (a : ArrowAction R c H) {Z : sheafColours X}
    {u : c ⟶ R.obj Z} (hu : R.IsUniversalArrowTo u) :
    ∃ (N : sheafColours X) (κ : c ⟶ R.obj N),
      IsUniversalInvariant (fun _ : Unit => a) fun _ => κ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ : Preadditive (sheafColours X) := RankOne.preadditiveColours hm X
  have := CoarseFunctor.isIdempotentComplete_colours hm X
  exact a.exists_isUniversalInvariant hu fun _ hn => isIso_nsmul_id_sheafColours hn

/-- **Functors of sheaves that keep sums keep universal invariant arrows** if they keep a universal
arrow. -/
theorem IsUniversalInvariant.map_sheaf {a : ArrowAction R c H} {a' : ArrowAction R' c' H}
    {Z : sheafColours X} {u : c ⟶ R.obj Z} (hu : R.IsUniversalArrowTo u) {N : sheafColours X}
    {κ : c ⟶ R.obj N} (hκ : IsUniversalInvariant (fun _ : Unit => a) fun _ => κ)
    (F : sheafColours X ⥤ sheafColours Y) [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    (ρ : ∀ {M}, (c ⟶ R.obj M) → (c' ⟶ R'.obj (F.obj M)))
    (hρ : ∀ {M M'} (x : c ⟶ R.obj M) (φ : M ⟶ M'), ρ (x ≫ R.map φ) = ρ x ≫ R'.map (F.map φ))
    (hρ' : ∀ {M} (σ : H) (x : c ⟶ R.obj M), a'.act σ (ρ x) = ρ (a.act σ x))
    (hu' : R'.IsUniversalArrowTo (ρ u)) :
    IsUniversalInvariant (fun _ : Unit => a') fun _ => ρ κ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ (Y : Prestack k) : Preadditive (sheafColours Y) := RankOne.preadditiveColours hm Y
  have (Y : Prestack k) := RankOne.hasZeroObjectColours hm Y
  have := CoarseFunctor.isIdempotentComplete_colours hm X
  have := CoarseFunctor.hasCoproductsColours hm X
  have (J : Type) : HasColimitsOfShape (Discrete J) (sheafColours X) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have : PreservesColimitsOfShape (Discrete Unit) F :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  have : HasBinaryBiproducts (sheafColours X) := .of_hasBinaryCoproducts
  have : F.Additive := additive_of_preservesCoproducts.{u}
  exact hκ.map hu (fun _ hn => isIso_nsmul_id_sheafColours hn) F ρ hρ hρ' hu'

end Maps

variable {P P' : Prestack k} {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)}

namespace ActedSheaf

/-- The product of two sheaves with actions. -/
def tensor (M N : ActedSheaf ht) : ActedSheaf ht where
  obj := M.obj ⊗ N.obj
  move σ := (M.move σ ⊗ᵢ N.move σ) ≪≫ Functor.Monoidal.μIso (colourPullback (t σ)) M.obj N.obj
  move_mul σ τ := by
    have h := restrictArrow_μ (ht σ τ) M.obj N.obj
    simp only [restrictArrow] at h
    simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, M.move_mul, N.move_mul,
      restrictArrow, Functor.map_comp, Category.assoc, ← tensorHom_comp_tensorHom, ← h,
      μ_natural_assoc]

variable {r : P ⟶ P'} (hr : ∀ σ, t σ ≫ r = r)

/-- An inverse image from a base on which the group does not act. -/
abbrev ofBase (G : sheafColours P') : ActedSheaf ht :=
  ActedObject.ofFixed (fun σ => colourPullback_of_comp (hr σ)) G

/-- The action on arrows from a sheaf to inverse images from a base. -/
abbrev toBase (K : ActedSheaf ht) : ArrowAction (colourPullback r) K.obj H :=
  K.onArrows fun σ => colourPullback_of_comp (hr σ)

/-- The action on the product of an arrow with a sheaf from the base. -/
theorem act_whiskerLeft (K : ActedSheaf ht) (G : sheafColours P') (σ : H) {X : sheafColours P'}
    (x : K.obj ⟶ (colourPullback r).obj X) :
    (((ofBase hr G).tensor K).toBase hr).act σ
        ((colourPullback r).obj G ◁ x ≫ μ (colourPullback r) G X) =
      (colourPullback r).obj G ◁ (K.toBase hr).act σ x ≫ μ (colourPullback r) G X := by
  have h := restrictArrow_μ (hr σ) G X
  have h' := μ_natural_right (colourPullback (t σ)) ((colourPullback r).obj G) x
  have e := Functor.congr_obj (colourPullback_of_comp (hr σ)) G
  simp only [restrictArrow] at h
  change ((eqToHom e.symm ⊗ₘ (K.move σ).hom) ≫ μ (colourPullback (t σ)) _ _) ≫
    (colourPullback (t σ)).map (_ ◁ x ≫ _) ≫ eqToHom _ =
      _ ◁ ((K.move σ).hom ≫ (colourPullback (t σ)).map x ≫ eqToHom _) ≫ _
  rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% h', h]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_trans,
    eqToHom_refl]

end ActedSheaf

variable [Finite H] {r : P ⟶ P'} (hr : ∀ σ, t σ ≫ r = r) (hr' : IsUniversallyLeftAdjointable r)

include hr'

/-- **The invariants of a direct image**: a sheaf with an action of a finite group has a universal
invariant arrow to inverse images from a base. -/
theorem ActedSheaf.exists_isUniversalInvariant (K : ActedSheaf ht) :
    ∃ (K' : sheafColours P') (κ : K.obj ⟶ (colourPullback r).obj K'),
      IsUniversalInvariant (fun _ : Unit => K.toBase hr) fun _ => κ := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hr'
  exact exists_isUniversalInvariant_sheaf _
    ((Adjunction.ofIsRightAdjoint (colourPullback r)).isUniversalArrowTo_unit K.obj)

variable {K : ActedSheaf ht} {K' : sheafColours P'} {κ : K.obj ⟶ (colourPullback r).obj K'}
  (hκ : IsUniversalInvariant (fun _ : Unit => K.toBase hr) fun _ => κ)

include hκ

/-- **The projection formula** for the invariants of a direct image. -/
theorem IsUniversalInvariant.whiskerLeft (G : sheafColours P') :
    IsUniversalInvariant (fun _ : Unit => ((ActedSheaf.ofBase hr G).tensor K).toBase hr)
      fun _ => (colourPullback r).obj G ◁ κ ≫ μ (colourPullback r) G K' := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hr'
  have hu := (Adjunction.ofIsRightAdjoint (colourPullback r)).isUniversalArrowTo_unit K.obj
  have := Tori.preservesCoproducts_tensorLeft (hq := isCoCartesianFamily_moduleFamilyProj k) G
  exact hκ.map_sheaf hu (tensorLeft G)
    (fun x => (colourPullback r).obj G ◁ x ≫ μ (colourPullback r) G _) (fun x φ => by simp)
    (fun σ x => K.act_whiskerLeft hr G σ x) (isUniversalArrowTo_whiskerLeft hr' hu G)

/-- **Base change** for the invariants of a direct image. -/
theorem IsUniversalInvariant.pullback {Q Q' : Prestack k} {h : Q ⟶ P} {x : Q' ⟶ P'} {v : Q ⟶ Q'}
    (w : colourPullback r ⋙ colourPullback h = colourPullback x ⋙ colourPullback v)
    (hw : ∀ {M N} {η : M ⟶ (colourPullback r).obj N}, (colourPullback r).IsUniversalArrowTo η →
      (colourPullback v).IsUniversalArrowTo (MainEquivalence.squareArrow w η)) {t' : H → (Q ⟶ Q)}
    (ht' : ∀ σ τ, t' σ ≫ t' τ = t' (σ * τ)) (hh : ∀ σ, t' σ ≫ h = h ≫ t σ)
    (hv : ∀ σ, t' σ ≫ v = v) :
    IsUniversalInvariant (fun _ : Unit => (K.pullback ht' h hh).toBase hv)
      fun _ => MainEquivalence.squareArrow w κ := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hr'
  have hu := (Adjunction.ofIsRightAdjoint (colourPullback r)).isUniversalArrowTo_unit K.obj
  have := Tori.preservesCoproducts_pullbackColourMap
    (hq := isCoCartesianFamily_moduleFamilyProj k) x
  exact hκ.map_sheaf hu (colourPullback x) (fun x => MainEquivalence.squareArrow w x)
    (fun x φ => squareArrow_comp w x φ) (fun σ x => K.act_squareArrow w _ _ _ σ x) (hw hu)

/-- **Functors with kernels of invariants**: if `N` is the image of the inverse image of `F` under
the kernel `K`, then it has a universal invariant arrow to the image of `F` under the kernel of
invariants `K'`. -/
theorem HasKernel.exists_isUniversalInvariant {X X' Y : Prestack k} {a' : P' ⟶ Y} {b' : P' ⟶ X'}
    {Φ : sheafColours Y ⥤ sheafColours X'} (hΦ : HasKernel a' b' K' Φ) {b : P ⟶ X} {q : X ⟶ X'}
    (w : b ≫ q = r ≫ b') {s : H → (X ⟶ X)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
    (hq : ∀ σ, s σ ≫ q = q) (hb : ∀ σ, t σ ≫ b = b ≫ s σ) :
    ∃ η' : colourPullback a' ⋙ tensorRight K' ⟶ Φ ⋙ colourPullback b',
      ∀ (F : sheafColours Y) (N : ActedSheaf hs)
        {η : ((ActedSheaf.ofBase hr ((colourPullback a').obj F)).tensor K).obj ⟶
          (colourPullback b).obj N.obj}, (colourPullback b).IsUniversalArrowTo η →
        (∀ σ, (((ActedSheaf.ofBase hr ((colourPullback a').obj F)).tensor K).move σ).hom ≫
          (colourPullback (t σ)).map η = η ≫ ((N.pullback ht b hb).move σ).hom) →
        ∃ ν : N.obj ⟶ (colourPullback q).obj (Φ.obj F),
          IsUniversalInvariant (fun _ : Unit => N.toBase hq) (fun _ => ν) ∧
            η ≫ squareArrow ((colourPullback_of_comp w).trans (colourPullback_comp rfl)) ν =
              ((colourPullback r).obj ((colourPullback a').obj F) ◁ κ ≫ μ (colourPullback r) _ K') ≫
                (colourPullback r).map (η'.app F) := by
  obtain ⟨η', hη'⟩ := hΦ
  exact ⟨η', fun F N η hη h => ActedObject.exists_isUniversalInvariant_image _ _ _ _
    ((ActedSheaf.ofBase hr ((colourPullback a').obj F)).tensor K) N hη h
      (hκ.whiskerLeft hr hr' _) (hη' F)⟩

end SatakeTheory.MainEquivalence

end
