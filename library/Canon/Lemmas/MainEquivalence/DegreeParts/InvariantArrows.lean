import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Invariant arrows under a finite group

A finite group acts on the arrows from an object `F` to the values of a functor `R`.  If there is a
universal such arrow, to `R G`, then the group acts on `G`, and the invariants of this action, a
direct summand, receive the universal invariant arrow.  An object is the sum of such invariants when
it is so on strata that detect isomorphisms.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories: The Joy of Cats, Definition
8.30.

## Main definitions

* `SatakeTheory.MainEquivalence.ArrowAction`: groups that act on arrows, and
  `ArrowAction.IsInvariant`, `ArrowAction.move`: invariant arrows, the action on `G`.

## Main results

* `ArrowAction.exists_invariants`: the summand of invariants.
* `SatakeTheory.MainEquivalence.existsUnique_of_strata`: sums of invariants are detected on strata.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A B : Type*} [Category* A] [Category* B]

/-- An action of a group on the arrows from an object to the values of a functor. -/
structure ArrowAction (R : A ⥤ B) (F : B) (H : Type*) [Group H] where
  /-- The action. -/
  act (σ : H) {X : A} (x : F ⟶ R.obj X) : F ⟶ R.obj X
  act_comp (σ : H) {X Y : A} (x : F ⟶ R.obj X) (φ : X ⟶ Y) :
    act σ (x ≫ R.map φ) = act σ x ≫ R.map φ
  act_mul (σ τ : H) {X : A} (x : F ⟶ R.obj X) : act (σ * τ) x = act σ (act τ x)

/-- Arrows that a finite family of endomorphisms fixes factor uniquely through the summand that
their mean projects to. -/
theorem existsUnique_comp_eq {U H : Type*} [Category* U] [Preadditive U] [Fintype H] {G G' : U}
    {i : G' ⟶ G} {p : G ⟶ G'} (hip : i ≫ p = 𝟙 G') {m : H → (G ⟶ G)}
    (hm : Fintype.card H • (p ≫ i) = ∑ σ, m σ) (hG : IsIso (Fintype.card H • 𝟙 G)) {Z : U}
    (ψ : G ⟶ Z) (hψ : ∀ σ, m σ ≫ ψ = ψ) : ∃! φ : G' ⟶ Z, p ≫ φ = ψ := by
  refine ⟨i ≫ ψ, ?_, fun φ hφ => ?_⟩
  · refine (cancel_epi (Fintype.card H • 𝟙 G)).1 ?_
    simp only [Preadditive.nsmul_comp, Category.id_comp]
    rw [← Category.assoc, ← Preadditive.nsmul_comp, hm, Preadditive.sum_comp,
      Finset.sum_congr rfl fun σ _ => hψ σ, Finset.sum_const, Finset.card_univ]
  · rw [← hφ, ← Category.assoc, hip, Category.id_comp]

namespace ArrowAction

variable {R : A ⥤ B} {F : B} {H : Type*} [Group H] (a : ArrowAction R F H)

/-- An arrow that the group fixes. -/
def IsInvariant {X : A} (x : F ⟶ R.obj X) : Prop :=
  ∀ σ, a.act σ x = x

variable {a} in
theorem IsInvariant.comp {X Y : A} {x : F ⟶ R.obj X} (hx : a.IsInvariant x) (φ : X ⟶ Y) :
    a.IsInvariant (x ≫ R.map φ) := fun σ => by
  rw [a.act_comp, hx σ]

variable {G : A} {u : F ⟶ R.obj G} (hu : R.IsUniversalArrowTo u)

/-- The group acts on the object with a universal arrow. -/
noncomputable def move (σ : H) : G ⟶ G :=
  ((hu G).2 (a.act σ u)).choose

theorem comp_move (σ : H) : u ≫ R.map (a.move hu σ) = a.act σ u :=
  ((hu G).2 (a.act σ u)).choose_spec

theorem act_eq (σ : H) {X : A} (φ : G ⟶ X) :
    a.act σ (u ≫ R.map φ) = u ≫ R.map (a.move hu σ ≫ φ) := by
  rw [a.act_comp, ← a.comp_move hu, Functor.map_comp, Category.assoc]

theorem move_mul (σ τ : H) : a.move hu (σ * τ) = a.move hu σ ≫ a.move hu τ := by
  refine (hu G).1 ?_
  change u ≫ R.map _ = u ≫ R.map _
  rw [a.comp_move hu, a.act_mul, ← a.comp_move hu τ, a.act_eq hu]

theorem isInvariant_iff {X : A} (φ : G ⟶ X) :
    a.IsInvariant (u ≫ R.map φ) ↔ ∀ σ, a.move hu σ ≫ φ = φ :=
  forall_congr' fun σ => by
    rw [a.act_eq hu]
    exact (hu X).1.eq_iff

variable [Fintype H] [Preadditive A]

/-- **The invariants of a finite group** on the object with a universal arrow are a direct
summand. -/
theorem exists_invariants [IsIdempotentComplete A] (hG : IsIso (Fintype.card H • 𝟙 G)) :
    ∃ (G' : A) (i : G' ⟶ G) (p : G ⟶ G'), i ≫ p = 𝟙 G' ∧ (∀ σ, a.move hu σ ≫ p = p) ∧
      Fintype.card H • (p ≫ i) = ∑ σ, a.move hu σ := by
  let s := ∑ σ, a.move hu σ
  let n := Fintype.card H
  have hs (σ : H) : a.move hu σ ≫ s = s := by
    simp only [s, Preadditive.comp_sum, ← a.move_mul hu]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl
  have hss : s ≫ s = n • s := by
    nth_rw 1 [show s = ∑ σ, a.move hu σ from rfl]
    rw [Preadditive.sum_comp, Finset.sum_congr rfl fun σ _ => hs σ, Finset.sum_const,
      Finset.card_univ]
  let v := inv (n • 𝟙 G)
  have hnv : n • v = 𝟙 G := by
    rw [← Category.id_comp v, ← Preadditive.nsmul_comp]
    exact IsIso.hom_inv_id _
  have hv (f : G ⟶ G) : v ≫ f = f ≫ v := by
    rw [IsIso.inv_comp_eq, Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
      hnv, Category.comp_id]
  obtain ⟨G', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split G (s ≫ v) (by
    rw [Category.assoc, ← Category.assoc v, hv, ← Category.assoc, ← Category.assoc, hss,
      Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, hnv, Category.comp_id])
  refine ⟨G', i, p, hip, fun σ => ?_, ?_⟩
  · rw [← Category.comp_id p, ← hip, ← Category.assoc p, hpi, Category.assoc, ← Category.assoc,
      hs, ← Category.assoc]
  · rw [hpi, ← Preadditive.comp_nsmul, hnv, Category.comp_id]

end ArrowAction

section Sums

open Limits

variable {A M : Type*} [Category* A] [Preadditive A] [IsIdempotentComplete A]
  [HasColimitsOfShape (Discrete M) A] {B : M → Type*} [∀ m, Category* (B m)] {R : ∀ m, A ⥤ B m}
  {F : ∀ m, B m} {H : M → Type*} [∀ m, Group (H m)] [∀ m, Fintype (H m)]
  (a : ∀ m, ArrowAction (R m) (F m) (H m)) {G : M → A} {u : ∀ m, F m ⟶ (R m).obj (G m)}
  (hu : ∀ m, (R m).IsUniversalArrowTo (u m)) (hG : ∀ m, IsIso (Fintype.card (H m) • 𝟙 (G m)))
  {b : A} {w : ∀ m, F m ⟶ (R m).obj b} (hw : ∀ m, (a m).IsInvariant (w m))
  {κ : Type*} {U : κ → Type*} [∀ s, Category* (U s)] (J : ∀ s, A ⥤ U s)
  [∀ s, PreservesColimitsOfShape (Discrete M) (J s)]

include hu hG hw in
/-- **Sums of invariant arrows are detected on strata.** -/
theorem existsUnique_of_strata
    (hJ : ∀ {X Y : A} (f : X ⟶ Y), (∀ s, IsIso ((J s).map f)) → IsIso f)
    (hs : ∀ s Z (ψ : ∀ m, (J s).obj (G m) ⟶ Z),
      (∀ m σ, (J s).map ((a m).move (hu m) σ) ≫ ψ m = ψ m) → ∃! φ : (J s).obj b ⟶ Z,
        ∀ m (ω : G m ⟶ b), u m ≫ (R m).map ω = w m → (J s).map ω ≫ φ = ψ m)
    {X : A} (x : ∀ m, F m ⟶ (R m).obj X) (hx : ∀ m, (a m).IsInvariant (x m)) :
    ∃! φ : b ⟶ X, ∀ m, w m ≫ (R m).map φ = x m := by
  choose G' i p hip hp hm using fun m => (a m).exists_invariants (hu m) (hG m)
  choose ω hω using fun m => (hu m b).2 (w m)
  simp only at hω
  have hfac {Y : A} (m) (ψ : G m ⟶ Y) (hψ : (a m).IsInvariant (u m ≫ (R m).map ψ)) :
      ∃! φ : G' m ⟶ Y, p m ≫ φ = ψ :=
    existsUnique_comp_eq (hip m) (hm m) (hG m) ψ (((a m).isInvariant_iff (hu m) ψ).1 hψ)
  choose ω' hω' hω'' using fun m => hfac m (ω m) (by rw [hω]; exact hw m)
  let β : ∐ G' ⟶ b := Sigma.desc ω'
  have hβ (m) : Sigma.ι G' m ≫ β = ω' m := Sigma.ι_desc _ _
  have hω₁ (m) : ω m = p m ≫ Sigma.ι G' m ≫ β := by rw [hβ]; exact (hω' m).symm
  have : IsIso β := hJ β fun s => by
    have hc := isColimitOfHasCoproductOfPreservesColimit (J s) G'
    have hpe (m) : IsSplitEpi ((J s).map (p m)) :=
      ⟨⟨⟨(J s).map (i m), by
        rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]⟩⟩⟩
    have hJω (m) : (J s).map (ω m) =
        (J s).map (p m) ≫ (J s).map (Sigma.ι G' m) ≫ (J s).map β := by
      rw [hω₁, Functor.map_comp, Functor.map_comp]
    have hinv (m) (σ) {Z} (ψ : (J s).obj (G' m) ⟶ Z) :
        (J s).map ((a m).move (hu m) σ) ≫ (J s).map (p m) ≫ ψ = (J s).map (p m) ≫ ψ := by
      rw [← Category.assoc, ← Functor.map_comp, hp]
    have huniq {m} {ω₁ : G m ⟶ b} (h : u m ≫ (R m).map ω₁ = w m) : ω₁ = ω m :=
      (hu m b).1 (h.trans (hω m).symm)
    refine isIso_iff_coyoneda_map_bijective _ |>.2 fun Z => ⟨fun φ φ' h => ?_, fun χ => ?_⟩
    · refine (hs s Z (fun m => (J s).map (ω m) ≫ φ) fun m σ => ?_).unique (fun m ω₁ h₁ => ?_)
        fun m ω₁ h₁ => ?_
      · rw [hJω, Category.assoc, hinv]
      · rw [huniq h₁]
      · rw [huniq h₁, hJω, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        exact congrArg (fun t => _ ≫ _ ≫ t) h.symm
    · obtain ⟨φ, hφ, -⟩ := hs s Z (fun m => (J s).map (p m) ≫ (J s).map (Sigma.ι G' m) ≫ χ)
        fun m σ => hinv m σ _
      refine ⟨φ, Cofan.IsColimit.hom_ext hc _ _ fun m => ?_⟩
      have := hφ m (ω m) (hω m)
      rw [hJω, Category.assoc, Category.assoc] at this
      exact (cancel_epi ((J s).map (p m))).1 this
  have hx' (m) : ∃ ψ : G m ⟶ X, u m ≫ (R m).map ψ = x m := (hu m X).2 (x m)
  choose ψ hψ using hx'
  choose φ hφ hφ' using fun m => hfac m (ψ m) (by rw [hψ]; exact hx m)
  have hφ₁ (m) : p m ≫ φ m = ψ m := hφ m
  have hω₂ (m) {Y : A} (χ : b ⟶ Y) : w m ≫ (R m).map χ =
      u m ≫ (R m).map (p m ≫ Sigma.ι G' m ≫ β ≫ χ) := by
    rw [← hω m, Category.assoc, ← Functor.map_comp, hω₁, Category.assoc, Category.assoc]
  refine ⟨inv β ≫ Sigma.desc φ, fun m => ?_, fun χ hχ => ?_⟩
  · rw [hω₂, IsIso.hom_inv_id_assoc, Sigma.ι_desc, hφ₁, hψ]
  · refine (IsIso.eq_inv_comp β).2 (Sigma.hom_ext _ _ fun m => ?_)
    rw [Sigma.ι_desc]
    refine hφ' m _ ((hu m X).1 ?_)
    exact (hω₂ m χ).symm.trans ((hχ m).trans (hψ m).symm)

end Sums

end SatakeTheory.MainEquivalence
