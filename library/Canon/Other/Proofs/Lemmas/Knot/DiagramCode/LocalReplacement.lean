import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction

/-!
# Replacing a pairing in a window

A state of a diagram is cut into circles by the edges `f` and the pairing `g` of the slots. When
two pairings differ only in a small window and there connect the outer slots in the same way,
without circles inside the window, they give as many circles. The conditions are about the window
alone, so they can be decided there.
-/

namespace Canon

variable {μ α : Type*}

section Window

variable [DecidableEq μ]

/-- `x` reaches `y` by at most four passages through the pairing `h` and an inner edge `j`. -/
def WindowJoined (j h : μ → μ) (x y : μ) : Prop :=
  ∃ i : Fin 5, y = (h ∘ j)^[i] x ∨ y = j ((h ∘ j)^[i] x)

instance (j h : μ → μ) (x y : μ) : Decidable (WindowJoined j h x y) :=
  inferInstanceAs (Decidable (∃ _ : Fin 5, _))

/-- Follows the pairing `h` from an inner slot through at most three inner edges; the outer slots,
which are the fixed points of `j`, stay put. -/
def windowExit (j h : μ → μ) : μ → μ :=
  (fun x => if j x = x then x else h (j x))^[3]

/-- The pairing `h` runs from every slot of the window out of it, and what it joins, `h'` joins
as well. -/
def WindowLE (j h h' : μ → μ) : Prop :=
  ∀ x, j (windowExit j h x) = windowExit j h x ∧ WindowJoined j h x (windowExit j h x) ∧
    WindowJoined j h' (windowExit j h x) (windowExit j h (h x)) ∧
    WindowJoined j h' (windowExit j h x) (windowExit j h (j x))

instance [Fintype μ] (j h h' : μ → μ) : Decidable (WindowLE j h h') :=
  inferInstanceAs (Decidable (∀ _, _))

theorem windowExit_of_fixed {j h : μ → μ} {x : μ} (hx : j x = x) : windowExit j h x = x :=
  Function.iterate_fixed (by simp [hx]) 3

end Window

variable [DecidableEq μ] {j h h' : μ → μ} {f g g' : α → α} {ε : μ → α}

theorem WindowJoined.rel (hf : ∀ m, j m ≠ m → f (ε m) = ε (j m))
    (hg : ∀ m, g (ε m) = ε (h m)) {x y : μ} (hxy : WindowJoined j h x y) :
    generatedSetoid f g (ε x) (ε y) := by
  have hj : ∀ m, generatedSetoid f g (ε m) (ε (j m)) := fun m => by
    by_cases hm : j m = m
    · rw [hm]
    · exact .rel _ _ (Or.inl (hf m hm))
  have hp : ∀ i, generatedSetoid f g (ε x) (ε ((h ∘ j)^[i] x)) := by
    intro i
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact .trans _ _ _ ih (.trans _ _ _ (hj _) (.rel _ _ (Or.inr (hg _))))
  obtain ⟨i, rfl | rfl⟩ := hxy
  exacts [hp i, .trans _ _ _ (hp i) (hj _)]

/-- Where `h` lets every slot out of the window and `h'` joins what it joins, sending the slots of
the window to their exits carries what `g` joins to what `g'` joins. -/
theorem WindowLE.generatedSetoid_extend (hε : ε.Injective) (hf : f.Involutive)
    (hjj : j.Involutive) (hj : ∀ m, j m ≠ m → f (ε m) = ε (j m))
    (hg : ∀ m, g (ε m) = ε (h m)) (hg' : ∀ m, g' (ε m) = ε (h' m))
    (hout : ∀ x, x ∉ Set.range ε → g x = g' x)
    (hout' : ∀ x, x ∉ Set.range ε → g x ∉ Set.range ε) (hle : WindowLE j h h') {x y : α}
    (hxy : generatedSetoid f g x y) :
    generatedSetoid f g' (Function.extend ε (ε ∘ windowExit j h) id x)
      (Function.extend ε (ε ∘ windowExit j h) id y) := by
  classical
  let R := Function.extend ε (ε ∘ windowExit j h) id
  have hR : ∀ m, R (ε m) = ε (windowExit j h m) := fun m => hε.extend_apply _ _ m
  have hR' : ∀ x, x ∉ Set.range ε → R x = x := fun x hx => Function.extend_apply' _ _ x hx
  -- an edge that is not inside the window joins points that stay put
  have hfix : ∀ x, (∀ m, x = ε m → j m = m) → R x = x := by
    intro x hx
    by_cases hr : x ∈ Set.range ε
    · obtain ⟨m, rfl⟩ := hr
      rw [hR, windowExit_of_fixed (hx m rfl)]
    · exact hR' x hr
  refine generatedSetoid_map R (fun z => ?_) (fun z => ?_) hxy
  · by_cases hz : ∀ m, z = ε m → j m = m
    · rw [hfix z hz, hfix (f z) fun m hm => ?_]
      · exact .rel _ _ (Or.inl rfl)
      · by_contra hne
        have hzm : z = ε (j m) := by rw [← hj m hne, ← hm, hf]
        exact hne (hjj.injective (hz _ hzm))
    · push Not at hz
      obtain ⟨m, rfl, hm⟩ := hz
      rw [hj m hm, hR, hR]
      exact (hle m).2.2.2.rel hj hg'
  · by_cases hr : z ∈ Set.range ε
    · obtain ⟨m, rfl⟩ := hr
      rw [hg, hR, hR]
      exact (hle m).2.2.1.rel hj hg'
    · rw [hR' z hr, hR' _ (hout' z hr), hout z hr]
      exact .rel _ _ (Or.inr rfl)

/-- Two pairings that agree outside a window and join its outer slots alike, with no circle
inside, give as many circles. -/
theorem card_quotient_eq_of_window (hε : ε.Injective) (hf : f.Involutive) (hjj : j.Involutive)
    (hj : ∀ m, j m ≠ m → f (ε m) = ε (j m)) (hg : ∀ m, g (ε m) = ε (h m))
    (hg' : ∀ m, g' (ε m) = ε (h' m)) (hout : ∀ x, x ∉ Set.range ε → g x = g' x)
    (hout' : ∀ x, x ∉ Set.range ε → g x ∉ Set.range ε)
    (h₁ : WindowLE j h h') (h₂ : WindowLE j h' h) :
    Nat.card (Quotient (generatedSetoid f g)) =
      Nat.card (Quotient (generatedSetoid f g')) := by
  classical
  -- sends a slot of the window to where the pairing leaves it
  have main : ∀ (g g' : α → α) (h h' : μ → μ), (∀ m, g (ε m) = ε (h m)) →
      (∀ m, g' (ε m) = ε (h' m)) → (∀ x, x ∉ Set.range ε → g x = g' x) →
      (∀ x, x ∉ Set.range ε → g x ∉ Set.range ε) → WindowLE j h h' →
      let R := Function.extend ε (ε ∘ windowExit j h) id
      (∀ x, generatedSetoid f g x (R x)) ∧
        ∀ x y, generatedSetoid f g x y → generatedSetoid f g' (R x) (R y) := by
    intro g g' h h' hg hg' hout hout' hle R
    refine ⟨fun x => ?_, fun x y => hle.generatedSetoid_extend hε hf hjj hj hg hg' hout hout'⟩
    by_cases hr : x ∈ Set.range ε
    · obtain ⟨m, rfl⟩ := hr
      simp only [R, hε.extend_apply, Function.comp_apply]
      exact (hle m).2.1.rel hj hg
    · simp only [R, Function.extend_apply' _ _ x hr, id]
      exact .refl _
  obtain ⟨a₁, b₁⟩ := main g g' h h' hg hg' hout hout' h₁
  obtain ⟨a₂, b₂⟩ := main g' g h' h hg' hg (fun x hx => (hout x hx).symm)
    (fun x hx => hout x hx ▸ hout' x hx) h₂
  have stay : ∀ (k k' : μ → μ), WindowLE j k k' → ∀ (k'' : μ → μ) x,
      Function.extend ε (ε ∘ windowExit j k'') id (Function.extend ε (ε ∘ windowExit j k) id x) =
        Function.extend ε (ε ∘ windowExit j k) id x := by
    intro k k' hk k'' x
    by_cases hr : x ∈ Set.range ε
    · obtain ⟨m, rfl⟩ := hr
      rw [hε.extend_apply, Function.comp_apply, hε.extend_apply, Function.comp_apply,
        windowExit_of_fixed (hk m).1]
    · rw [Function.extend_apply' _ _ x hr, id, Function.extend_apply' _ _ x hr, id]
  exact Nat.card_congr
    { toFun := Quotient.map' _ b₁
      invFun := Quotient.map' _ b₂
      left_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound'
        (by rw [stay h h' h₁]; exact .symm _ _ (a₁ x))
      right_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound'
        (by rw [stay h' h h₂]; exact .symm _ _ (a₂ x)) }

end Canon
