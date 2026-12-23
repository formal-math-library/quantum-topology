import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Universal families of lifts

Let `g : R ⟶ P` and let `a` be a family of maps from `T` to `P`.  Over a map `w : W ⟶ T` the members
of `a` may have lifts along `g`.  If they are universal, `W` is the fibre product over `T` of the
pullbacks of `g` along the members of `a`.

## Main definitions and results

* `MainEquivalence.IsUniversalLifts g a w q`: the lifts `q` are universal.
* `MainEquivalence.IsUniversalLifts.option`: one more member.
* `MainEquivalence.IsUniversalLifts.isPullback`: base change.
-/

open CategoryTheory Limits

namespace MainEquivalence

variable {C : Type*} [Category* C] {R P T W : C} {K K' : Type*} {g : R ⟶ P}

/-- On `W` there are **universal lifts** `q` of the maps `a` along `g`. -/
structure IsUniversalLifts (g : R ⟶ P) (a : K → (T ⟶ P)) (w : W ⟶ T) (q : K → (W ⟶ R)) :
    Prop where
  comm : ∀ i, q i ≫ g = w ≫ a i
  existsUnique : ∀ {S : C} (s : S ⟶ T) (r : K → (S ⟶ R)), (∀ i, r i ≫ g = s ≫ a i) →
    ∃! m : S ⟶ W, m ≫ w = s ∧ ∀ i, m ≫ q i = r i

namespace IsUniversalLifts

/-- A family without members. -/
theorem of_isEmpty [IsEmpty K] (a : K → (T ⟶ P)) (q : K → (T ⟶ R)) :
    IsUniversalLifts g a (𝟙 T) q :=
  ⟨isEmptyElim, fun s _ _ => ⟨s, ⟨Category.comp_id s, isEmptyElim⟩, fun _ h =>
    (Category.comp_id _).symm.trans h.1⟩⟩

/-- Other names of the members. -/
theorem reindex {a : K → (T ⟶ P)} {w : W ⟶ T} {q : K → (W ⟶ R)} (h : IsUniversalLifts g a w q)
    (e : K' ≃ K) : IsUniversalLifts g (a ∘ e) w (q ∘ e) := by
  refine ⟨fun i => h.comm _, fun s r hr => ?_⟩
  simpa [e.forall_congr_left] using h.existsUnique s (r ∘ e.symm) fun i => by simp [hr]

/-- **One more member.** -/
theorem option {a : Option K → (T ⟶ P)} {w : W ⟶ T} {q : K → (W ⟶ R)}
    (h : IsUniversalLifts g (a ∘ some) w q) {W' : C} {w' : W' ⟶ W} {q' : W' ⟶ R}
    (sq : IsPullback w' q' (w ≫ a none) g) :
    IsUniversalLifts g a (w' ≫ w) fun i => i.rec q' fun i => w' ≫ q i := by
  refine ⟨fun i => ?_, fun s r hr => ?_⟩
  · cases i with
    | none => simpa using sq.w.symm
    | some i => simp [h.comm]
  · obtain ⟨m, ⟨h₁, h₂⟩, h₃⟩ := h.existsUnique s (r ∘ some) fun i => hr _
    refine ⟨sq.lift m (r none) (by rw [reassoc_of% h₁, hr]), ⟨by simp [h₁], fun i => ?_⟩,
      fun n hn => sq.hom_ext ?_ ?_⟩
    · cases i with
      | none => simp
      | some i => simpa using h₂ i
    · rw [sq.lift_fst]
      exact h₃ _ ⟨by simp [hn.1], fun i => by simpa using hn.2 (some i)⟩
    · rw [sq.lift_snd]
      exact hn.2 none

/-- Lifts along a base change of a map are lifts along the map. -/
theorem of_isPullback {B Z : C} {f : Z ⟶ B} {p : P ⟶ B} {p' : R ⟶ Z} (sq : IsPullback g p' p f)
    {a : K → (T ⟶ P)} {w : W ⟶ T} {q : K → (W ⟶ R)} (h : IsUniversalLifts g a w q) :
    IsUniversalLifts f (fun i => a i ≫ p) w fun i => q i ≫ p' := by
  refine ⟨fun i => by rw [Category.assoc, ← sq.w, reassoc_of% h.comm], fun s r hr => ?_⟩
  obtain ⟨m, ⟨h₁, h₂⟩, h₃⟩ := h.existsUnique s
    (fun i => sq.lift (s ≫ a i) (r i) (by simp [hr])) fun i => by simp
  refine ⟨m, ⟨h₁, fun i => by rw [reassoc_of% h₂, sq.lift_snd]⟩, fun n hn =>
    h₃ n ⟨hn.1, fun i => sq.hom_ext ?_ ?_⟩⟩
  · simp [h.comm, reassoc_of% hn.1]
  · simpa using hn.2 i

/-- **Base change** of universal lifts. -/
theorem isPullback {T' W' : C} {t : T ⟶ T'} {a : K → (T' ⟶ P)} {w : W ⟶ T} {q : K → (W ⟶ R)}
    (h : IsUniversalLifts g (fun i => t ≫ a i) w q) {w' : W' ⟶ T'} {q' : K → (W' ⟶ R)}
    (h' : IsUniversalLifts g a w' q') {m : W ⟶ W'} (hm : m ≫ w' = w ≫ t)
    (hm' : ∀ i, m ≫ q' i = q i) : IsPullback m w w' t := by
  have key (s : PullbackCone w' t) := h.existsUnique s.snd (fun i => s.fst ≫ q' i) fun i => by
    rw [Category.assoc, h'.comm, s.condition_assoc]
  choose l hl hl' using key
  refine ⟨⟨hm⟩, ⟨PullbackCone.IsLimit.mk _ l (fun s => ?_) (fun s => (hl s).1)
    fun s n h₁ h₂ => hl' s n ⟨h₂, fun i => by rw [← hm' i, reassoc_of% h₁]⟩⟩⟩
  refine (h'.existsUnique (s.snd ≫ t) (fun i => s.fst ≫ q' i) fun i => ?_).unique ⟨?_, fun i => ?_⟩
    ⟨s.condition, fun i => rfl⟩
  · rw [Category.assoc, h'.comm, s.condition_assoc, Category.assoc]
  · rw [Category.assoc, hm, reassoc_of% (hl s).1]
  · rw [Category.assoc, hm', (hl s).2]

/-- Universal lifts of the projections of a product are those of another. -/
theorem nonempty_isLimit {a : K → (T ⟶ P)} (hT : IsLimit (Fan.mk T a)) {w : W ⟶ T}
    {q : K → (W ⟶ R)} (h : IsUniversalLifts g a w q) : Nonempty (IsLimit (Fan.mk W q)) := by
  let c (s : Fan fun _ : K => R) := Fan.mk s.pt fun i => s.proj i ≫ g
  have key (s : Fan fun _ : K => R) := h.existsUnique (hT.lift (c s)) s.proj
    fun i => (hT.fac (c s) ⟨i⟩).symm
  choose l hl hl' using key
  refine ⟨Fan.IsLimit.mk _ l (fun s => (hl s).2) fun s m hm => hl' s m ⟨hT.hom_ext ?_, hm⟩⟩
  rintro ⟨i⟩
  refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (h.comm i).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hm i)).trans
    (hT.fac (c s) ⟨i⟩).symm)

end IsUniversalLifts

end MainEquivalence
