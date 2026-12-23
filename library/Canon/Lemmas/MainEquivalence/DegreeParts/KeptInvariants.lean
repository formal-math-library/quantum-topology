import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.FixedArrows

/-!
# Functors keep universal invariant arrows

A finite group acts on the arrows from an object to the values of a functor that has universal
arrows.  Then there is a universal invariant arrow.  Additive functors that keep a universal arrow
keep the universal invariant arrow, and so do universal arrows that respect the actions.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories: The Joy of Cats, Definition
8.30; Stacks Project, Tag 09SE, Lemma 12.3.7.

## Main results

* `ArrowAction.exists_isUniversalInvariant`: existence.
* `IsUniversalInvariant.map`: additive functors.
* `ActedObject.exists_isUniversalInvariant_image`: images along universal arrows.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

section Map

variable {A B A₁ B₁ H : Type*} [Category* A] [Category* B] [Category* A₁] [Category* B₁] [Group H]
  [Finite H] {R : A ⥤ B} {R₁ : A₁ ⥤ B₁} {c : B} {c₁ : B₁} {a : ArrowAction R c H}
  {a₁ : ArrowAction R₁ c₁ H} {Z : A} {u : c ⟶ R.obj Z} (hu : R.IsUniversalArrowTo u)
  [Preadditive A] [IsIdempotentComplete A]

include hu in
/-- A finite group that acts on arrows has a universal invariant arrow if there is a universal
arrow. -/
theorem ArrowAction.exists_isUniversalInvariant (a : ArrowAction R c H)
    (hA : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X)) :
    ∃ (X : A) (κ : c ⟶ R.obj X), IsUniversalInvariant (fun _ : Unit => a) fun _ => κ := by
  have := Fintype.ofFinite H
  have hG := hA _ (Fintype.card_ne_zero (α := H)) Z
  obtain ⟨X, i, p, hip, hp, hm⟩ := a.exists_invariants hu hG
  refine ⟨X, _, IsInvariantSum.isUniversalInvariant (fun _ : Unit => a) (fun _ => hu)
    (ω := fun _ => p) ⟨fun _ => hp, fun Y x hx => ?_⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_comp_eq hip hm hG (x ()) (hx ())
  exact ⟨φ, fun _ => hφ, fun ψ hψ => hφ' ψ (hψ ())⟩

include hu in
/-- **Additive functors keep universal invariant arrows** if they keep a universal arrow. -/
theorem IsUniversalInvariant.map {X : A} {κ : c ⟶ R.obj X}
    (hκ : IsUniversalInvariant (fun _ : Unit => a) fun _ => κ)
    (hA : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X)) [HasColimitsOfShape (Discrete Unit) A]
    [Preadditive A₁] (F : A ⥤ A₁) [F.Additive] [PreservesColimitsOfShape (Discrete Unit) F]
    (ρ : ∀ {Y : A}, (c ⟶ R.obj Y) → (c₁ ⟶ R₁.obj (F.obj Y)))
    (hρ : ∀ {Y Y' : A} (x : c ⟶ R.obj Y) (φ : Y ⟶ Y'), ρ (x ≫ R.map φ) = ρ x ≫ R₁.map (F.map φ))
    (hρ' : ∀ {Y : A} (σ : H) (x : c ⟶ R.obj Y), a₁.act σ (ρ x) = ρ (a.act σ x))
    (hu₁ : R₁.IsUniversalArrowTo (ρ u)) :
    IsUniversalInvariant (fun _ : Unit => a₁) fun _ => ρ κ := by
  obtain ⟨p, rfl⟩ := (hu X).2 κ
  have hp : IsInvariantSum (fun _ : Unit => a.move hu) fun _ => p := by
    refine ⟨fun _ => (a.isInvariant_iff hu p).1 (hκ.1 ()), fun Y x hx => ?_⟩
    obtain ⟨φ, hφ, hφ'⟩ := hκ.2 (fun _ => u ≫ R.map (x ())) fun _ => (a.isInvariant_iff hu _).2
      (hx ())
    refine ⟨φ, fun _ => (hu Y).1 ?_, fun ψ hψ => hφ' ψ fun _ => ?_⟩
    · simpa using hφ ()
    · simp [← hψ ()]
  have hm (σ : H) : F.map (a.move hu σ) = a₁.move hu₁ σ := (hu₁ _).1 <| by
    simp only
    rw [a₁.comp_move, hρ', ← a.comp_move hu, hρ]
  have h := hp.map (fun _ => a.move_mul hu) hA F
  simp only [hm] at h
  exact (funext fun _ => (hρ u p).symm : (fun _ : Unit => ρ u ≫ R₁.map (F.map p)) = _) ▸
    h.isUniversalInvariant (fun _ : Unit => a₁) fun _ => hu₁

end Map

variable {B B' C C' H : Type*} [Category* B] [Category* B'] [Category* C] [Category* C'] [Group H]
  {P : H → B ⥤ B} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → C ⥤ C}
  {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} {r : B' ⥤ B} {b' : C' ⥤ B'} {q : C' ⥤ C} {b : C ⥤ B}

/-- **Images of universal invariant arrows** along universal arrows that respect the actions. -/
theorem ActedObject.exists_isUniversalInvariant_image (w : q ⋙ b = b' ⋙ r)
    (hr : ∀ σ, r ⋙ P σ = r) (hq : ∀ σ, q ⋙ Q σ = q) (hb : ∀ σ, Q σ ⋙ b = b ⋙ P σ)
    (M : ActedObject P hP) (N : ActedObject Q hQ) {η : M.obj ⟶ b.obj N.obj}
    (hη : b.IsUniversalArrowTo η)
    (hM : ∀ σ, (M.move σ).hom ≫ (P σ).map η = η ≫ ((N.map b (hQ := hP) hb).move σ).hom) {M' : B'}
    {κ : M.obj ⟶ r.obj M'}
    (hκ : IsUniversalInvariant (fun _ : Unit => M.onArrows hr) fun _ => κ) {N' : C'}
    {η' : M' ⟶ b'.obj N'} (hη' : b'.IsUniversalArrowTo η') :
    ∃ ν : N.obj ⟶ q.obj N', IsUniversalInvariant (fun _ : Unit => N.onArrows hq) (fun _ => ν) ∧
      η ≫ squareArrow w ν = κ ≫ r.map η' := by
  have hs (Y : C') : Function.Bijective fun x : N.obj ⟶ q.obj Y => η ≫ squareArrow w x := by
    refine (congrArg Function.Bijective (funext fun x => ?_)).mpr
      ((eqToIso (Functor.congr_obj w Y)).homToEquiv.bijective.comp (hη (q.obj Y)))
    simp [squareArrow]
  have hi {Y : C'} (x : N.obj ⟶ q.obj Y) :
      (M.onArrows hr).IsInvariant (η ≫ squareArrow w x) ↔ (N.onArrows hq).IsInvariant x := by
    refine forall_congr' fun σ => ?_
    have h : (M.onArrows hr).act σ (η ≫ squareArrow w x) =
        η ≫ squareArrow w ((N.onArrows hq).act σ x) :=
      (M.act_comp_of_equivariant (N.map b (hQ := hP) hb) hr (hM σ) (squareArrow w x)).trans
        (congrArg (η ≫ ·) (N.act_squareArrow w (hQ := hP) hb hq hr σ x))
    rw [h]
    exact (hs Y).1.eq_iff
  obtain ⟨ν, hν⟩ := (hs N').2 (κ ≫ r.map η')
  dsimp only at hν
  refine ⟨ν, ⟨fun _ => (hi ν).1 (hν ▸ (hκ.1 ()).comp η'), fun Y x hx => ?_⟩, hν⟩
  obtain ⟨y, hy, hy'⟩ := hκ.2 (fun _ => η ≫ squareArrow w (x ())) fun _ => (hi _).2 (hx ())
  obtain ⟨φ, rfl⟩ := (hη' Y).2 y
  have key (ψ : N' ⟶ Y) : η ≫ squareArrow w (ν ≫ q.map ψ) = κ ≫ r.map (η' ≫ b'.map ψ) := by
    rw [squareArrow_comp, ← Category.assoc, hν, Category.assoc, Functor.map_comp]
  exact ⟨φ, fun _ => (hs Y).1 ((key φ).trans (hy ())), fun ψ hψ => (hη' Y).1 (hy' _ fun _ =>
    (key ψ).symm.trans (congrArg (η ≫ squareArrow w ·) (hψ ())))⟩

end SatakeTheory.MainEquivalence
