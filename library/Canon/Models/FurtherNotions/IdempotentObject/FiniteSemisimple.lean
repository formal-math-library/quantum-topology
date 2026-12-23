/-
The objects with idempotents of a finite semisimple 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Models.FurtherNotions.IdempotentObject.Adjoint

/-!
# Finite semisimple 2-categories of objects with idempotents

The objects with idempotents of a finite semisimple 2-category form a finite semisimple 2-category.
A simple object has the idempotent zero or one, so there are twice as many simple objects.

## Main results

* `CategoryTheory.Bicategory.IdempotentObject.isFiniteSemisimpleTwoCategory`
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace CategoryTheory.Bicategory.IdempotentObject

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)]

instance homPreadditive (X Y : IdempotentObject B) : Preadditive (X ⟶ Y) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.1 ⟶ g.1))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp (C := X.obj ⟶ Y.obj) _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add (C := X.obj ⟶ Y.obj) _ _ _ _ _ _

instance homLinear (X Y : IdempotentObject B) : Linear k (X ⟶ Y) where
  homModule f g := inferInstanceAs (Module k (f.1 ⟶ g.1))
  smul_comp _ _ _ _ _ _ := Linear.smul_comp (C := X.obj ⟶ Y.obj) _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := Linear.comp_smul (C := X.obj ⟶ Y.obj) _ _ _ _ _ _

instance locallyLinear [LocallyLinear k B] : LocallyLinear k (IdempotentObject B) where
  homFinite X Y := ⟨fun f g =>
    (LocallyLinear.homFinite (k := k) X.obj Y.obj).finiteDimensional_hom f.1 g.1⟩
  whiskerLeft_add f _ _ η θ := LocallyLinear.whiskerLeft_add (k := k) (B := B) f.1 η θ
  whiskerLeft_smul f _ _ c η := LocallyLinear.whiskerLeft_smul (B := B) f.1 c η
  add_whiskerRight η θ h := LocallyLinear.add_whiskerRight (k := k) (B := B) η θ h.1
  smul_whiskerRight c η h := LocallyLinear.smul_whiskerRight (B := B) c η h.1

/-- The inclusion of the intertwining 1-morphisms. -/
def forgetHom (X Y : IdempotentObject B) : (X ⟶ Y) ⥤ (X.obj ⟶ Y.obj) where
  obj f := f.1
  map η := η

instance (X Y : IdempotentObject B) : (forgetHom X Y).Full := ⟨fun η => ⟨η, rfl⟩⟩

instance (X Y : IdempotentObject B) : (forgetHom X Y).Faithful := ⟨fun h => h⟩

instance (X Y : IdempotentObject B) : (forgetHom X Y).Additive := ⟨rfl⟩

instance (X Y : IdempotentObject B) : (forgetHom X Y).Linear k := ⟨fun _ _ => rfl⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A retract of an intertwining 1-morphism intertwines. -/
theorem exists_of_retract {X Y : IdempotentObject B} (f : X ⟶ Y) (g : X.obj ⟶ Y.obj)
    (h : Retract g ((forgetHom X Y).obj f)) : ∃ g' : X ⟶ Y, Nonempty ((forgetHom X Y).obj g' ≅ g) :=
  ⟨⟨g, by
    have := h.retract
    have key : ∀ a b : g ⟶ g, h.i ≫ h.r ≫ a = h.i ≫ h.r ≫ b → a = b := fun a b hab => by
      simpa using hab
    refine key _ _ ?_
    rw [← actLeft_naturality, ← actRight_naturality]
    exact congrArg (fun t => h.i ≫ t ≫ h.r) f.2⟩, ⟨Iso.refl _⟩⟩

/-- The categories of 1-morphisms are finite semisimple. -/
theorem isFiniteSemisimple_hom (h : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
    (X Y : IdempotentObject B) : Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  have := (h X.obj Y.obj).1
  refine HigherFusion.Reduction.isFiniteSemisimple_of_closed (forgetHom X Y) exists_of_retract
    (fun f => ⟨⟨⨁ fun i => (f i).1, biproduct.hom_ext' _ _ fun i => ?_⟩, biproduct.bicone _,
      ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩) (h X.obj Y.obj)
  rw [← actLeft_naturality, ← actRight_naturality, (f i).2]

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The 1-morphisms have adjoints. -/
theorem hasAdjoints (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) {X Y : IdempotentObject B}
    (f : X ⟶ Y) : HasAdjoints f := by
  obtain ⟨⟨g, ⟨adj⟩⟩, ⟨g', ⟨adj'⟩⟩⟩ := h f.1
  exact ⟨⟨⟨g, intertwines_rightAdjoint adj f.2⟩, ⟨adjunctionMk adj⟩⟩,
    ⟨⟨g', intertwines_leftAdjoint adj' f.2⟩, ⟨adjunctionMk adj'⟩⟩⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Separable monads split. -/
theorem separableMonadsSplit (h : SeparableMonadsSplit B) :
    SeparableMonadsSplit (IdempotentObject B) := by
  intro X p _ ⟨c, h₁, h₂, h₃⟩
  let : MonObj (C := EndMonoidal X.obj) p.1 :=
    { one := MonObj.one (X := p)
      mul := MonObj.mul (X := p)
      one_mul := MonObj.one_mul p
      mul_one := MonObj.mul_one p
      mul_assoc := MonObj.mul_assoc p }
  obtain ⟨b, l, r, S, ⟨⟨s⟩⟩⟩ := h X.obj p.1 ⟨c, h₁, h₂, h₃⟩
  have he : actLeft X.idem (l ≫ r) = actRight (l ≫ r) X.idem := by
    rw [← cancel_mono S.ψ.hom, actLeft_naturality, actRight_naturality, p.2]
  let Z : IdempotentObject B :=
    ⟨b, splitEnd S.adj s.section_ X.idem, splitEnd_comp_self S.adj s.id he X.idem_comp⟩
  have hr : actLeft Z.idem r = actRight r X.idem := actLeft_splitEnd S.adj s.id he
  let l' : X ⟶ Z := ⟨l, intertwines_leftAdjoint S.adj hr⟩
  let r' : Z ⟶ X := ⟨r, hr⟩
  exact ⟨Z, l', r',
    { adj := adjunctionMk (f := l') (g := r') S.adj
      ψ := isoMk S.ψ
      unit_ψ := S.unit_ψ
      mul_ψ := S.mul_ψ }, IsSplitEpi.mk' ⟨s.section_, s.id⟩⟩

/-- An intertwining 1-morphism is zero when it is zero in `B`. -/
theorem isZero_hom {X Y : IdempotentObject B} {f : X ⟶ Y} (h : IsZero f.1) : IsZero f :=
  (IsZero.iff_id_eq_zero f).2 ((IsZero.iff_id_eq_zero f.1).1 h)

section DirectSum

variable {X₁ X₂ : B} (S : BinaryDirectSum X₁ X₂) (e₁ : 𝟙 X₁ ⟶ 𝟙 X₁) (e₂ : 𝟙 X₂ ⟶ 𝟙 X₂)

/-- The endomorphism of the identity of a direct sum given by endomorphisms on the summands. -/
def sumEnd : 𝟙 S.pt ⟶ 𝟙 S.pt :=
  S.biconeIso.inv ≫ (S.bicone.fst ≫ S.π₁ ◁ actLeft e₁ S.ι₁ ≫ S.bicone.inl +
    S.bicone.snd ≫ S.π₂ ◁ actLeft e₂ S.ι₂ ≫ S.bicone.inr) ≫ S.biconeIso.hom

theorem inl_sumEnd : (S.bicone.inl ≫ S.biconeIso.hom) ≫ sumEnd S e₁ e₂ =
    S.π₁ ◁ actLeft e₁ S.ι₁ ≫ S.bicone.inl ≫ S.biconeIso.hom := by
  simp [sumEnd]

theorem inr_sumEnd : (S.bicone.inr ≫ S.biconeIso.hom) ≫ sumEnd S e₁ e₂ =
    S.π₂ ◁ actLeft e₂ S.ι₂ ≫ S.bicone.inr ≫ S.biconeIso.hom := by
  simp [sumEnd]

theorem sumEnd_comp_self (h₁ : e₁ ≫ e₁ = e₁) (h₂ : e₂ ≫ e₂ = e₂) :
    sumEnd S e₁ e₂ ≫ sumEnd S e₁ e₂ = sumEnd S e₁ e₂ := by
  have k₁ : S.π₁ ◁ actLeft e₁ S.ι₁ ≫ S.π₁ ◁ actLeft e₁ S.ι₁ = S.π₁ ◁ actLeft e₁ S.ι₁ := by
    rw [← whiskerLeft_comp, ← comp_actLeft, h₁]
  have k₂ : S.π₂ ◁ actLeft e₂ S.ι₂ ≫ S.π₂ ◁ actLeft e₂ S.ι₂ = S.π₂ ◁ actLeft e₂ S.ι₂ := by
    rw [← whiskerLeft_comp, ← comp_actLeft, h₂]
  simp [sumEnd, reassoc_of% k₁, reassoc_of% k₂]

end DirectSum

/-- There are direct sums of objects. -/
theorem nonempty_binaryDirectSum (X Y : IdempotentObject B)
    (S : BinaryDirectSum X.obj Y.obj) : Nonempty (BinaryDirectSum X Y) := by
  let P : IdempotentObject B := ⟨S.pt, sumEnd S X.idem Y.idem,
    sumEnd_comp_self S _ _ X.idem_comp Y.idem_comp⟩
  have hl := inl_sumEnd S X.idem Y.idem
  have hr := inr_sumEnd S X.idem Y.idem
  have ml : Mono (S.bicone.inl ≫ S.biconeIso.hom) := inferInstance
  have mr : Mono (S.bicone.inr ≫ S.biconeIso.hom) := inferInstance
  let ι₁ : X ⟶ P := ⟨S.ι₁, intertwines_inclusion S.ιπ₁ hl⟩
  let ι₂ : Y ⟶ P := ⟨S.ι₂, intertwines_inclusion S.ιπ₂ hr⟩
  let π₁ : P ⟶ X := ⟨S.π₁, intertwines_projection S.ιπ₁ hl⟩
  let π₂ : P ⟶ Y := ⟨S.π₂, intertwines_projection S.ιπ₂ hr⟩
  let q₁ : 𝟙 S.pt ⟶ S.π₁ ≫ S.ι₁ := S.biconeIso.inv ≫ S.bicone.fst
  let q₂ : 𝟙 S.pt ⟶ S.π₂ ≫ S.ι₂ := S.biconeIso.inv ≫ S.bicone.snd
  let j₁ : S.π₁ ≫ S.ι₁ ⟶ 𝟙 S.pt := S.bicone.inl ≫ S.biconeIso.hom
  let j₂ : S.π₂ ≫ S.ι₂ ⟶ 𝟙 S.pt := S.bicone.inr ≫ S.biconeIso.hom
  have h₁₁ : j₁ ≫ q₁ = 𝟙 _ := by simp [j₁, q₁]
  have h₁₂ : j₁ ≫ q₂ = 0 := by simp [j₁, q₂]
  have h₂₁ : j₂ ≫ q₁ = 0 := by simp [j₂, q₁]
  have h₂₂ : j₂ ≫ q₂ = 𝟙 _ := by simp [j₂, q₂]
  have total : q₁ ≫ j₁ + q₂ ≫ j₂ = 𝟙 (𝟙 S.pt) := by
    have h := IsBilimit.binary_total S.isBilimit
    have h' := congrArg (fun t => S.biconeIso.inv ≫ t ≫ S.biconeIso.hom) h
    simpa [q₁, q₂, j₁, j₂] using h'
  let b : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂) :=
    { pt := 𝟙 P
      fst := q₁
      snd := q₂
      inl := j₁
      inr := j₂
      inl_fst := h₁₁
      inl_snd := h₁₂
      inr_fst := h₂₁
      inr_snd := h₂₂ }
  exact ⟨{
    pt := P
    ι₁ := ι₁
    ι₂ := ι₂
    π₁ := π₁
    π₂ := π₂
    ιπ₁ := isoMk S.ιπ₁
    ιπ₂ := isoMk S.ιπ₂
    isZero_ι₁_π₂ := isZero_hom S.isZero_ι₁_π₂
    isZero_ι₂_π₁ := isZero_hom S.isZero_ι₂_π₁
    bicone := b
    isBilimit := isBinaryBilimitOfTotal b total
    biconeIso := Iso.refl _ }⟩

/-- The identity of an object with an idempotent is simple when that of the object is. -/
theorem simple_id_iff (X : IdempotentObject B) [IsPresemisimple (X.obj ⟶ X.obj)] :
    Simple (𝟙 X) ↔ Simple (𝟙 X.obj) :=
  (HigherFusion.Reduction.simple_iff_of_closed (forgetHom X X) exists_of_retract (𝟙 X)).symm

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- An equivalence that intertwines. -/
theorem nonempty_equivalence {X Y : IdempotentObject B} (e : Bicategory.Equivalence X.obj Y.obj)
    (h : actLeft X.idem e.hom = actRight e.hom Y.idem) :
    Nonempty (Bicategory.Equivalence X Y) := by
  have h' : actLeft Y.idem e.inv = actRight e.inv X.idem :=
    intertwines_rightAdjoint ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ h
  let f : X ⟶ Y := ⟨e.hom, h⟩
  let g : Y ⟶ X := ⟨e.inv, h'⟩
  exact ⟨.mkOfAdjointifyCounit (f := f) (g := g) (isoMk e.unit) (isoMk e.counit)⟩

section Linear

variable (k) [LocallyLinear k B]

include k

theorem zero_actLeft {a b : B} (f : a ⟶ b) : actLeft (0 : 𝟙 a ⟶ 𝟙 a) f = 0 := by
  rw [actLeft, LocallyLinear.zero_whiskerRight k, zero_comp, comp_zero]

theorem actRight_zero {a b : B} (f : a ⟶ b) : actRight f (0 : 𝟙 b ⟶ 𝟙 b) = 0 := by
  rw [actRight, LocallyLinear.whiskerLeft_zero k, zero_comp, comp_zero]

/-- There are finitely many classes of simple objects: each has the idempotent zero or one. -/
theorem finite_equivalenceClasses (hss : ∀ a b : B, IsSemisimpleCategory (a ⟶ b))
    (h : Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1))) :
    Finite (Quot fun X Y : {X : IdempotentObject B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  let one (X : B) : IdempotentObject B := ⟨X, 𝟙 _, Category.comp_id _⟩
  let zero (X : B) : IdempotentObject B := ⟨X, 0, comp_zero⟩
  let φ : (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) × Bool →
      Quot fun X Y : {X : IdempotentObject B // Simple (𝟙 X)} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1) := fun c => bif c.2 then
      Quot.lift (fun X => Quot.mk _ ⟨one X.1, (simple_id_iff (one X.1)).2 X.2⟩)
        (fun X Y ⟨e⟩ => Quot.sound (nonempty_equivalence (X := one X.1) (Y := one Y.1) e
          ((one_actLeft _).trans (actRight_one _).symm))) c.1
    else
      Quot.lift (fun X => Quot.mk _ ⟨zero X.1, (simple_id_iff (zero X.1)).2 X.2⟩)
        (fun X Y ⟨e⟩ => Quot.sound (nonempty_equivalence (X := zero X.1) (Y := zero Y.1) e
          ((zero_actLeft k _).trans (actRight_zero k _).symm))) c.1
  refine Finite.of_surjective φ fun c => ?_
  induction c using Quot.ind with
  | mk X =>
    obtain ⟨⟨X, e, he⟩, hX⟩ := X
    have hX' : Simple (𝟙 X) := (simple_id_iff ⟨X, e, he⟩).1 hX
    by_cases h0 : e = 0
    · subst h0
      exact ⟨(Quot.mk _ ⟨X, hX'⟩, false), rfl⟩
    · have := IsPresemisimple.isIso_of_simple h0
      obtain rfl : e = 𝟙 _ := by rw [← cancel_epi e, he, Category.comp_id]
      exact ⟨(Quot.mk _ ⟨X, hX'⟩, true), rfl⟩

/-- The objects with idempotents of a finite semisimple 2-category form one too. -/
theorem isFiniteSemisimpleTwoCategory (h : IsFiniteSemisimpleTwoCategory B k) :
    IsFiniteSemisimpleTwoCategory (IdempotentObject B) k where
  isFiniteSemisimple := isFiniteSemisimple_hom h.isFiniteSemisimple
  hasAdjoints := hasAdjoints h.hasAdjoints
  hasFiniteDirectSums :=
    { homBiproducts := fun X Y =>
        (isFiniteSemisimple_hom h.isFiniteSemisimple X Y).1.toHasFiniteBiproducts
      whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
      add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
      exists_isZero :=
        let ⟨Z, hZ⟩ := h.hasFiniteDirectSums.exists_isZero
        ⟨⟨Z, 𝟙 _, Category.comp_id _⟩, isZero_hom hZ⟩
      nonempty_binaryDirectSum := fun X Y => nonempty_binaryDirectSum X Y
        (h.hasFiniteDirectSums.nonempty_binaryDirectSum X.obj Y.obj).some }
  separableMonadsSplit := separableMonadsSplit h.separableMonadsSplit
  finite_equivalenceClasses :=
    finite_equivalenceClasses k (fun a b => (h.isFiniteSemisimple a b).1) h.finite_equivalenceClasses

end Linear

end CategoryTheory.Bicategory.IdempotentObject
