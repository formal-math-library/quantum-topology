import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Canon.Lemmas.MainEquivalence.SingularSupport.ShiftedPower
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Iterated fibres of endomorphisms

An object `Y` is an iterated fibre of `X` if it is reached from `X` by taking fibres of
endomorphisms of some degrees finitely often.  Then `Y` lies in every triangulated subcategory with
`X`; if the endomorphisms are nilpotent, then `X` lies in every one with `Y` that is closed under
retracts.

If pullback along a bundle has a universal arrow from each value to the value of the fibre of an
endomorphism, then pullback along a tower of such bundles has universal arrows to the values of
iterated fibres.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsIteratedFibre`: iterated fibres.
* `SatakeTheory.MainEquivalence.IsIteratedFibre.prop_of_nilpotent`: an object is built from its
  iterated fibres.
* `SatakeTheory.MainEquivalence.HasIteratedFibres`: universal arrows to values of iterated fibres.
* `SatakeTheory.MainEquivalence.HasIteratedFibres.comp`: they compose.
* `SatakeTheory.MainEquivalence.HasIteratedFibres.of_square`: they do not see equivalences.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The iterated fibres of an object, with the degrees of the endomorphisms. -/
inductive IsIteratedFibre (X : C) : List ℤ → C → Prop
  /-- An isomorphic object. -/
  | of_iso {Y : C} (e : X ≅ Y) : IsIteratedFibre X [] Y
  /-- The fibre of an endomorphism of some degree of an iterated fibre. -/
  | fibre {l : List ℤ} {Y Z : C} {m : ℤ} {p : Z ⟶ Y} {φ : ShiftedHom Y Y m}
      {δ : Y⟦m⟧ ⟶ Z⟦(1 : ℤ)⟧} (h : IsIteratedFibre X l Y)
      (hT : Triangle.mk p φ δ ∈ distTriang C) : IsIteratedFibre X (m :: l) Z

namespace IsIteratedFibre

variable {X Y : C} {l : List ℤ}

/-- An iterated fibre lies in every triangulated subcategory with the object. -/
theorem prop (h : IsIteratedFibre X l Y) (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hX : Q X) : Q Y := by
  induction h with
  | of_iso e => exact Q.prop_of_iso e hX
  | fibre _ hT ih => exact Q.ext_of_isTriangulatedClosed₁ _ hT ih (Q.le_shift _ _ ih)

/-- Objects isomorphic to an iterated fibre are iterated fibres. -/
theorem trans_iso (h : IsIteratedFibre X l Y) {Z : C} (e : Y ≅ Z) : IsIteratedFibre X l Z := by
  cases h with
  | of_iso e' => exact .of_iso (e' ≪≫ e)
  | @fibre _ W _ _ p φ δ h hT =>
    refine .fibre h (isomorphic_distinguished _ hT
      (Triangle.mk (e.inv ≫ p) φ (δ ≫ e.hom⟦(1 : ℤ)⟧' )) ?_)
    have h₃ : (δ ≫ e.hom⟦(1 : ℤ)⟧' ) ≫ e.inv⟦(1 : ℤ)⟧' = 𝟙 _ ≫ δ := by simp
    exact Triangle.isoMk _ _ e.symm (Iso.refl W) (Iso.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) h₃

/-- Iterated fibres of iterated fibres are iterated fibres. -/
theorem trans (h : IsIteratedFibre X l Y) {l' : List ℤ} {Z : C} (h' : IsIteratedFibre Y l' Z) :
    IsIteratedFibre X (l' ++ l) Z := by
  induction h' with
  | of_iso e => exact h.trans_iso e
  | fibre _ hT ih => exact .fibre ih hT

end IsIteratedFibre

/-- **Iterated fibres of given degrees have a common lower bound** for a t-structure. -/
theorem exists_ge_of_isIteratedFibre (t : TStructure C) (l : List ℤ) (n : ℤ) :
    ∃ m : ℤ, ∀ ⦃X Y : C⦄, IsIteratedFibre X l Y → t.ge n X → t.ge m Y := by
  induction l with
  | nil => exact ⟨n, fun X Y h hX => by cases h with | of_iso e => exact (t.ge n).prop_of_iso e hX⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨min m (m - a + 1), fun X Y h hX => ?_⟩
    cases h with
    | @fibre _ W _ _ p φ δ h hT =>
      have h₁ : t.IsGE W m := ⟨hm h hX⟩
      have h₂ : t.IsGE (W⟦a⟧) (m - a) := t.isGE_shift W m a _
      have h₃ : t.IsGE (W⟦a⟧⟦(-1 : ℤ)⟧) (m - a + 1) := t.isGE_shift _ (m - a) (-1) _
      exact (t.isGE₂ _ (inv_rot_of_distTriang _ hT) (min m (m - a + 1))
        (t.isGE_of_ge (W⟦a⟧⟦(-1 : ℤ)⟧) _ _ (min_le_right _ _))
        (t.isGE_of_ge W _ _ (min_le_left _ _))).ge

variable [IsTriangulated C]

/-- Powers of an endomorphism of some degree whose cone lies in a triangulated subcategory have
their cones there. -/
theorem trW_shiftedPow (Q : ObjectProperty C) [Q.IsTriangulated] {X : C} {m : ℤ}
    {φ : ShiftedHom X X m} (h : Q.trW φ) (n : ℕ) : Q.trW (shiftedPow φ n) := by
  induction n with
  | zero =>
    have : IsIso (shiftedPow φ 0) := by
      dsimp only [shiftedPow, ShiftedHom.mk₀]
      infer_instance
    exact Q.trW_of_isIso _
  | succ n ih => exact Q.trW.comp_mem _ _ ih (Q.trW.comp_mem _ _ (h.shift _) (Q.trW_of_isIso _))

/-- **An object with a nilpotent endomorphism of some degree is built from the fibre.** -/
theorem prop_of_shiftedPow_eq_zero {Y X : C} {m : ℤ} {p : Y ⟶ X} {φ : ShiftedHom X X m}
    {δ : X⟦m⟧ ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk p φ δ ∈ distTriang C) {n : ℕ}
    (hφ : shiftedPow φ n = 0) (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hY : Q Y) : Q X := by
  have h : Q.trW (shiftedPow φ n) := trW_shiftedPow Q (ObjectProperty.trW.mk' Q hT hY) n
  rw [hφ, Q.trW_iff'] at h
  obtain ⟨Z, f, h, hZ, hQ⟩ := h
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hZ (𝟙 X) comp_zero
  exact Q.prop_of_retract ⟨s, f, hs.symm⟩ hQ

/-- **An object is built from its iterated fibres** if it lies in a triangulated subcategory on
which all endomorphisms of positive degree are nilpotent. -/
theorem IsIteratedFibre.prop_of_nilpotent {X Y : C} {l : List ℤ} (h : IsIteratedFibre X l Y)
    (hl : ∀ m ∈ l, 0 < m) (S : ObjectProperty C) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (hS : ∀ Z, S Z → ∀ m, 0 < m → ∀ φ : ShiftedHom Z Z m, ∃ n, shiftedPow φ n = 0) (hX : S X)
    (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts] (hY : Q Y) : Q X := by
  induction h with
  | of_iso e => exact Q.prop_of_iso e.symm hY
  | fibre h hT ih =>
    obtain ⟨n, hn⟩ := hS _ (h.prop S hX) _ (hl _ List.mem_cons_self) _
    exact ih (fun m hm => hl m (List.mem_cons_of_mem _ hm)) (prop_of_shiftedPow_eq_zero hT hn Q hY)

end

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (H : C ⥤ D) [H.CommShift ℤ] [H.IsTriangulated] (K : D ⥤ E)

/-- A morphism of distinguished triangles from a triangle of `D` to the image of a triangle of `C`
whose last two components are universal arrows has a universal first component. -/
theorem isUniversalArrowTo_obj₁ {X₁ X₂ X₃ : D} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {h : X₃ ⟶ X₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang D) {L₁ L₂ L₃ : C} {a : L₁ ⟶ L₂}
    {b : L₂ ⟶ L₃} {δ : L₃ ⟶ L₁⟦(1 : ℤ)⟧} (hL : Triangle.mk a b δ ∈ distTriang C)
    {η₁ : X₁ ⟶ H.obj L₁} {η₂ : X₂ ⟶ H.obj L₂} {η₃ : X₃ ⟶ H.obj L₃}
    (hη₂ : H.IsUniversalArrowTo η₂) (hη₃ : H.IsUniversalArrowTo η₃)
    (ha : f ≫ η₂ = η₁ ≫ H.map a) (hb : g ≫ η₃ = η₂ ≫ H.map b)
    (hδ : h ≫ η₁⟦(1 : ℤ)⟧' = η₃ ≫ H.map δ ≫ (H.commShiftIso (1 : ℤ)).hom.app L₁) :
    H.IsUniversalArrowTo η₁ := by
  refine (Functor.IsUniversalArrowTo.map_equivalence_iff (K := shiftFunctor D (1 : ℤ))
    (U := shiftFunctor C (1 : ℤ)) (H.commShiftIso (1 : ℤ)).symm η₁).1 ?_
  have h₁ : h ≫ η₁⟦(1 : ℤ)⟧' ≫ (H.commShiftIso (1 : ℤ)).inv.app L₁ = η₃ ≫ H.map δ := by
    rw [reassoc_of% hδ]
    simp
  have h₂ : (-f⟦(1 : ℤ)⟧' ) ≫ η₂⟦(1 : ℤ)⟧' = (η₁⟦(1 : ℤ)⟧' ≫ (H.commShiftIso (1 : ℤ)).inv.app L₁) ≫
      H.map (-a⟦(1 : ℤ)⟧' ) ≫ (H.commShiftIso (1 : ℤ)).hom.app L₂ := by
    rw [Preadditive.neg_comp, ← Functor.map_comp, ha]
    simp
  exact H.bijective_comp_map_obj₃ (rot_of_distTriang _ hT) (rot_of_distTriang _ hL) hη₂ hη₃ hb h₁ h₂

variable {H}

/-- **Iterated fibres of an object with a universal arrow** to the value of an exact functor have
universal arrows to the values of iterated fibres. -/
theorem IsIteratedFibre.exists_isUniversalArrowTo {M N : D} {l : List ℤ}
    (h : IsIteratedFibre M l N) {Y : C} {η : M ⟶ H.obj Y} (hη : H.IsUniversalArrowTo η) :
    ∃ (Z : C) (θ : N ⟶ H.obj Z), H.IsUniversalArrowTo θ ∧ IsIteratedFibre Y l Z := by
  induction h with
  | of_iso e => exact ⟨Y, e.inv ≫ η, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη,
      .of_iso (Iso.refl Y)⟩
  | @fibre _ _ _ m _ φ _ _ hT ih =>
    obtain ⟨Z, θ, hθ, hZ⟩ := ih
    obtain ⟨φ', hφ⟩ : ∃ φ' : Z ⟶ Z⟦m⟧, θ ≫ H.map φ' = φ ≫ θ⟦m⟧' ≫ (H.commShiftIso m).inv.app Z :=
      (hθ (Z⟦m⟧)).2 _
    obtain ⟨W, p, δ, hW⟩ := distinguished_cocone_triangle₁ φ'
    obtain ⟨θ', h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hT
      (H.map_distinguished _ hW) θ (θ⟦m⟧' ≫ (H.commShiftIso m).inv.app Z) hφ.symm
    exact ⟨W, θ', isUniversalArrowTo_obj₁ H hT hW hθ (hθ.shift m) h₁ hφ.symm h₂, .fibre hZ hW⟩

/-- The values of a functor have universal arrows to it from iterated fibres of given degrees. -/
def HasIteratedFibres (F : C ⥤ E) (l : List ℤ) : Prop :=
  ∀ X, ∃ (Y : C) (η : F.obj X ⟶ F.obj Y), F.IsUniversalArrowTo η ∧ IsIteratedFibre X l Y

/-- **Universal arrows to iterated fibres compose.** -/
theorem HasIteratedFibres.comp {l l' : List ℤ} (hH : HasIteratedFibres H l)
    (hK : HasIteratedFibres K l') : HasIteratedFibres (H ⋙ K) (l' ++ l) := fun X => by
  obtain ⟨Y, η, hη, hY⟩ := hH X
  obtain ⟨Z, ζ, hζ, hZ⟩ := hK (H.obj X)
  obtain ⟨W, θ, hθ, hW⟩ := hZ.exists_isUniversalArrowTo hη
  exact ⟨W, ζ ≫ K.map θ, (Functor.IsUniversalArrowTo.comp_iff hζ θ).2 hθ, hY.trans hW⟩

end

namespace HasIteratedFibres

variable {B C D D' : Type*} [Category* B] [Category* C] [Category* D] [Category* D']
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {H : C ⥤ D} {S : D ⥤ D'} [S.Full] [S.Faithful] {l : List ℤ}

/-- A functor has universal arrows to values of iterated fibres if its composite with a fully
faithful one does. -/
theorem of_comp (h : HasIteratedFibres (H ⋙ S) l) : HasIteratedFibres H l := fun X => by
  obtain ⟨Y, η, hη, hY⟩ := h X
  obtain ⟨η, rfl⟩ := S.map_surjective η
  have e (Z : C) : (fun f : Y ⟶ Z => S.map η ≫ (H ⋙ S).map f) = S.map ∘ fun f => η ≫ H.map f :=
    funext fun f => (S.map_comp η (H.map f)).symm
  exact ⟨Y, η, fun Z => (Function.Bijective.of_comp_iff'
    ((Functor.FullyFaithful.ofFullyFaithful S).map_bijective _ _) _).1 (e Z ▸ hη Z), hY⟩

/-- Fully faithful functors have universal arrows to their own values. -/
theorem of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] : HasIteratedFibres F [] := fun X =>
  ⟨X, 𝟙 _, fun Z => by
    simpa using (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Z, .of_iso (Iso.refl X)⟩

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] {T : C ⥤ B} [T.CommShift ℤ] [T.IsTriangulated] [T.Full] [T.Faithful]
  {H' : B ⥤ D'}

/-- Universal arrows to values of iterated fibres do not depend on equivalences. -/
theorem of_square (h : HasIteratedFibres H' l) (e : H ⋙ S ≅ T ⋙ H') :
    HasIteratedFibres H l := by
  have h' := (of_fullyFaithful T).comp H' h
  rw [List.append_nil] at h'
  refine of_comp (S := S) fun X => ?_
  obtain ⟨Y, η, hη, hY⟩ := h' X
  exact ⟨Y, e.hom.app X ≫ η ≫ e.inv.app Y, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.comp_iso_iff e.symm _).2 hη), hY⟩

end HasIteratedFibres

end SatakeTheory.MainEquivalence
