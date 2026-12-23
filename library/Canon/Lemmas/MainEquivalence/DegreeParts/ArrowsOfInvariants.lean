import Canon.Lemmas.MainEquivalence.DegreeParts.KeptInvariants

/-!
# Universal arrows between invariants

A group acts on two objects, and a universal arrow from the first one to the values of a functor at
the second one respects the actions.  Then it induces a universal arrow between their invariants.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30; Surlykke, Beck-Chevalley Fibrations, arXiv:2603.06776.

## Main results

* `ActedObject.exists_isUniversalArrowTo_invariants`: the arrow between the invariants.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {B B' C C' H : Type*} [Category* B] [Category* B'] [Category* C] [Category* C'] [Group H]
  {P : H → B ⥤ B} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → C ⥤ C}
  {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} {r : B' ⥤ B} {b' : C' ⥤ B'} {q : C' ⥤ C} {b : C ⥤ B}

/-- **Universal arrows between invariants.** -/
theorem ActedObject.exists_isUniversalArrowTo_invariants (w : q ⋙ b = b' ⋙ r)
    (hr : ∀ σ, r ⋙ P σ = r) (hq : ∀ σ, q ⋙ Q σ = q) (hb : ∀ σ, Q σ ⋙ b = b ⋙ P σ)
    (M : ActedObject P hP) (N : ActedObject Q hQ) {η : M.obj ⟶ b.obj N.obj}
    (hη : b.IsUniversalArrowTo η)
    (hM : ∀ σ, (M.move σ).hom ≫ (P σ).map η = η ≫ ((N.map b (hQ := hP) hb).move σ).hom) {M' : B'}
    {κ : M.obj ⟶ r.obj M'}
    (hκ : IsUniversalInvariant (fun _ : Unit => M.onArrows hr) fun _ => κ) {N' : C'}
    {ν : N.obj ⟶ q.obj N'} (hν : IsUniversalInvariant (fun _ : Unit => N.onArrows hq) fun _ => ν) :
    ∃ η' : M' ⟶ b'.obj N', b'.IsUniversalArrowTo η' ∧ η ≫ squareArrow w ν = κ ≫ r.map η' := by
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
  obtain ⟨η', hη', -⟩ := hκ.2 (fun _ => η ≫ squareArrow w ν) fun _ => (hi ν).2 (hν.1 ())
  have h := hη' ()
  have key {Y : C'} (ψ : N' ⟶ Y) :
      κ ≫ r.map (η' ≫ b'.map ψ) = η ≫ squareArrow w (ν ≫ q.map ψ) := by
    rw [squareArrow_comp, ← Category.assoc, ← h, Category.assoc, Functor.map_comp]
  have ext {Y : B'} {y z : M' ⟶ Y} (e : κ ≫ r.map y = κ ≫ r.map z) : y = z :=
    (hκ.2 (fun _ => κ ≫ r.map z) fun _ => (hκ.1 ()).comp z).unique (fun _ => e) fun _ => rfl
  refine ⟨η', fun Y => ⟨fun φ ψ e => ?_, fun y => ?_⟩, h.symm⟩
  · have e' : ν ≫ q.map φ = ν ≫ q.map ψ := (hs Y).1 <| by
      simpa only [key] using congrArg (κ ≫ r.map ·) e
    exact (hν.2 (fun _ => ν ≫ q.map ψ) fun _ => (hν.1 ()).comp ψ).unique (fun _ => e') fun _ => rfl
  · obtain ⟨x, hx⟩ := (hs Y).2 (κ ≫ r.map y)
    dsimp only at hx
    obtain ⟨φ, hφ, -⟩ := hν.2 (fun _ => x) fun _ => (hi x).1 (hx ▸ (hκ.1 ()).comp y)
    exact ⟨φ, ext ((key φ).trans ((congrArg (η ≫ squareArrow w ·) (hφ ())).trans hx))⟩

end SatakeTheory.MainEquivalence
