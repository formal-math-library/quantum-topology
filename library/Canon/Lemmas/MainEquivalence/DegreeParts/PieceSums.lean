import Canon.Lemmas.MainEquivalence.DegreeParts.InvariantArrows
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Universal arrows on disjoint unions

On a disjoint union of copies of one stratum a universal arrow is a sum over the copies.  If a group
permutes them, then invariant arrows are determined by one copy from each orbit.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30.

## Main definitions

* `SatakeTheory.MainEquivalence.restrictArrow`: the image of an arrow to the value of a functor.

## Main results

* `SatakeTheory.MainEquivalence.bijective_restrictArrow_of_pieces`: the sum over the copies.
* `SatakeTheory.MainEquivalence.existsUnique_on_stratum`: invariant arrows on a stratum.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A B M U : Type*} [Category* A] [Category* B] [Category* M] [Category* U]

/-- The restriction of an arrow `F ⟶ s G` along a functor. -/
def restrictArrow (σ : B ⥤ U) {s : A ⥤ B} {j : A ⥤ U} (h : s ⋙ σ = j) {F : B} {G : A}
    (η : F ⟶ s.obj G) : σ.obj F ⟶ j.obj G :=
  σ.map η ≫ eqToHom (Functor.congr_obj h G)

theorem restrictArrow_comp (σ : B ⥤ U) {s : A ⥤ B} {j : A ⥤ U} (h : s ⋙ σ = j) {F : B} {G G' : A}
    (η : F ⟶ s.obj G) (φ : G ⟶ G') :
    restrictArrow σ h (η ≫ s.map φ) = restrictArrow σ h η ≫ j.map φ := by
  subst h
  simp [restrictArrow]

/-- A universal arrow in terms of `restrictArrow`. -/
theorem isUniversalArrowTo_restrictArrow {s : A ⥤ B} {a : B ⥤ M} {q : U ⥤ M} {j : A ⥤ U}
    (w : s ⋙ a = j ⋙ q) {F : B} {G : A} {η : F ⟶ s.obj G} {e : a.obj (s.obj G) = q.obj (j.obj G)}
    (h : q.IsUniversalArrowTo (M := a.obj F) (N := j.obj G) (a.map η ≫ eqToHom e)) :
    q.IsUniversalArrowTo (M := a.obj F) (N := j.obj G) (restrictArrow a w η) :=
  h

/-- Arrows on a disjoint union are families of arrows on the pieces, also after an equivalence of
the pieces. -/
theorem bijective_map_pi {I : Type*} {V : Type*} [Category* V] {ρ₀ : I → (M ⥤ V)} {T : V ⥤ U}
    {ρ : I → (M ⥤ U)} (h : ∀ i, ρ₀ i ⋙ T = ρ i) (h₀ : (Functor.pi' ρ₀).IsEquivalence)
    (hT : T.IsEquivalence) (x y : M) :
    Function.Bijective fun (ψ : x ⟶ y) i => (ρ i).map ψ := by
  obtain rfl : (fun i => ρ₀ i ⋙ T) = ρ := funext h
  exact (Equiv.piCongrRight fun i => (Functor.FullyFaithful.ofFullyFaithful T).homEquiv).bijective
    |>.comp ⟨(Functor.pi' ρ₀).map_injective, (Functor.pi' ρ₀).map_surjective⟩

/-- **A universal arrow on a disjoint union is a sum over the pieces**: the category `M` is the
product of copies of `U` by the functors `ρ`, and `q` is the diagonal. -/
theorem bijective_restrictArrow_of_pieces {I J : Type*} (e : I ≃ J) {s : A ⥤ B} {a : B ⥤ M}
    {q : U ⥤ M} {j : A ⥤ U} (w : s ⋙ a = j ⋙ q) {F : B} {G : A} {η : F ⟶ s.obj G}
    (hη : q.IsUniversalArrowTo (restrictArrow a w η)) {ρ : I → (M ⥤ U)}
    (hρ : ∀ x y, Function.Bijective fun (ψ : x ⟶ y) i => (ρ i).map ψ) (hq : ∀ i, q ⋙ ρ i = 𝟭 U)
    {σ : J → (B ⥤ U)}
    (hσ : ∀ i, a ⋙ ρ i = σ (e i)) (h : ∀ i, s ⋙ σ i = j) (Z : U) :
    Function.Bijective fun (φ : j.obj G ⟶ Z) i => restrictArrow (σ i) (h i) η ≫ φ := by
  have hF (i : I) : (ρ i).obj (a.obj F) = (σ (e i)).obj F := Functor.congr_obj (hσ i) F
  have hZ (i : I) : (ρ i).obj (q.obj Z) = Z := Functor.congr_obj (hq i) Z
  let T : (∀ i, (σ i).obj F ⟶ Z) ≃ ∀ i, (ρ i).obj (a.obj F) ⟶ (ρ i).obj (q.obj Z) :=
    (Equiv.piCongrLeft (fun i => (σ i).obj F ⟶ Z) e).symm.trans
      (Equiv.piCongrRight fun i => (eqToIso (hF i).symm).homCongr (eqToIso (hZ i).symm))
  refine (Function.Bijective.of_comp_iff' T.bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => funext fun i => ?_)).mpr
    ((hρ _ _).comp (hη Z))
  have e₁ : (ρ i).map (a.map η) = _ := Functor.congr_hom (hσ i) η
  have e₂ : (ρ i).map (q.map φ) = _ := Functor.congr_hom (hq i) φ
  change eqToHom (hF i) ≫ (restrictArrow (σ (e i)) (h (e i)) η ≫ φ) ≫ eqToHom (hZ i).symm =
    (ρ i).map ((a.map η ≫ eqToHom _) ≫ q.map φ)
  rw [Functor.map_comp, Functor.map_comp, e₁, e₂, restrictArrow, eqToHom_map]
  simp

/-- **Invariant arrows on one stratum**: there the object with a universal arrow is the sum over
the finite set `E`, permuted by the group, and `b` is the sum over representatives of orbits. -/
theorem existsUnique_on_stratum {I : Type*} {B : I → Type*} [∀ m, Category* (B m)]
    {R : ∀ m, A ⥤ B m} {F : ∀ m, B m} {H : I → Type*} [∀ m, Group (H m)]
    (a : ∀ m, ArrowAction (R m) (F m) (H m)) {G : I → A} {u : ∀ m, F m ⟶ (R m).obj (G m)}
    (hu : ∀ m, (R m).IsUniversalArrowTo (u m)) {b : A} {w : ∀ m, F m ⟶ (R m).obj b}
    (hw : ∀ m, (a m).IsInvariant (w m)) {J : A ⥤ U} {E : I → Type*} {S : ∀ m, E m → (B m ⥤ U)}
    (hS : ∀ m f, R m ⋙ S m f = J)
    (hE : ∀ m Z, Function.Bijective fun (φ : J.obj (G m) ⟶ Z) f =>
      restrictArrow (S m f) (hS m f) (u m) ≫ φ)
    {L : I → Type*} (r : ∀ m, L m → E m)
    (hr : ∀ m f, ∃ (l : L m) (σ : H m) (t : (S m (r m l)).obj (F m) ⟶ (S m f).obj (F m)),
      IsIso t ∧ ∀ (X : A) (x : F m ⟶ (R m).obj X),
        restrictArrow (S m (r m l)) (hS m _) ((a m).act σ x) =
          t ≫ restrictArrow (S m f) (hS m f) x)
    (hb : ∀ Z, Function.Bijective fun (φ : J.obj b ⟶ Z) (l : Σ m, L m) =>
      restrictArrow (S l.1 (r l.1 l.2)) (hS _ _) (w l.1) ≫ φ) (Z : U)
    (ψ : ∀ m, J.obj (G m) ⟶ Z) (hψ : ∀ m σ, J.map ((a m).move (hu m) σ) ≫ ψ m = ψ m) :
    ∃! φ : J.obj b ⟶ Z, ∀ m (ω : G m ⟶ b), u m ≫ (R m).map ω = w m → J.map ω ≫ φ = ψ m := by
  have key (m) (ω : G m ⟶ b) (hω : u m ≫ (R m).map ω = w m) (f : E m) :
      restrictArrow (S m f) (hS m f) (w m) =
        restrictArrow (S m f) (hS m f) (u m) ≫ J.map ω := by
    rw [← restrictArrow_comp, hω]
  obtain ⟨φ, hφ⟩ := (hb Z).2 fun l => restrictArrow (S l.1 (r l.1 l.2)) (hS _ _) (u l.1) ≫ ψ l.1
  have hφ' (m) (l : L m) : restrictArrow (S m (r m l)) (hS _ _) (w m) ≫ φ =
      restrictArrow (S m (r m l)) (hS _ _) (u m) ≫ ψ m := congrFun hφ ⟨m, l⟩
  refine ⟨φ, fun m ω hω => (hE m Z).1 (funext fun f => ?_), fun φ' hφ'' => (hb Z).1 ?_⟩
  · obtain ⟨l, σ, t, ht, h⟩ := hr m f
    refine (cancel_epi t).1 ?_
    have h₁ := h _ (w m)
    rw [hw m σ] at h₁
    have h₂ := h _ (u m)
    rw [← (a m).comp_move (hu m), restrictArrow_comp] at h₂
    beta_reduce
    rw [← Category.assoc (restrictArrow _ _ _), ← key m ω hω, ← Category.assoc, ← h₁, hφ',
      ← Category.assoc, ← h₂, Category.assoc, hψ]
  · refine Eq.trans (funext fun l => ?_) hφ.symm
    obtain ⟨ω, hω⟩ := (hu l.1 b).2 (w l.1)
    simp only at hω ⊢
    rw [key l.1 ω hω, Category.assoc, hφ'' l.1 ω hω]

end SatakeTheory.MainEquivalence
