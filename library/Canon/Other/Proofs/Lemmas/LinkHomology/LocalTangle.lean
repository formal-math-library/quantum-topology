import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction

/-!
# Circles that differ inside a local tangle

A few slots of a diagram form a local picture: some of them, the inner ones, are joined by edges
to one another, the others lead out. If two local pictures induce the same connections between the
ends that lead out, the circles of the two diagrams correspond.
-/

namespace Canon.LinkHomology

variable {α L : Type*}

/-- The two maps `f`, `g` restrict on the image of `ι` to the local picture `fl`, `gl`, where
`fl` fixes the ends that lead out. -/
structure IsLocalPicture (f g : α → α) (ι : L → α) (fl gl : L → L) : Prop where
  injective : Function.Injective ι
  edge : ∀ l, fl l ≠ l → f (ι l) = ι (fl l)
  partner : ∀ l, g (ι l) = ι (gl l)

variable {f g₁ g₂ : α → α} {ι : L → α} {fl gl₁ gl₂ ψ χ : L → L}

open scoped Classical in
/-- A map of the local slots, extended by the identity. -/
noncomputable def extendLocal (ι : L → α) (ψ : L → L) (x : α) : α :=
  if h : ∃ l, ι l = x then ι (ψ h.choose) else x

theorem extendLocal_apply (hι : Function.Injective ι) (ψ : L → L) (l : L) :
    extendLocal ι ψ (ι l) = ι (ψ l) := by
  have h : ∃ m, ι m = ι l := ⟨l, rfl⟩
  rw [extendLocal, dif_pos h, hι h.choose_spec]

theorem extendLocal_of_not (ψ : L → L) {x : α} (hx : ∀ l, ι l ≠ x) : extendLocal ι ψ x = x :=
  dif_neg fun ⟨l, hl⟩ => hx l hl

theorem IsLocalPicture.rel {g : α → α} {gl : L → L} (h : IsLocalPicture f g ι fl gl) {l m : L}
    (hlm : generatedSetoid fl gl l m) : generatedSetoid f g (ι l) (ι m) :=
  generatedSetoid_map ι
    (fun l => by
      by_cases hl : fl l = l
      · rw [hl]
      · exact .rel _ _ (Or.inl (h.edge l hl)))
    (fun l => .rel _ _ (Or.inr (h.partner l))) hlm

/-- A map of the local slots that keeps the local connections and the ends that lead out carries
circles to circles. -/
theorem rel_extendLocal (h₁ : IsLocalPicture f g₁ ι fl gl₁) (h₂ : IsLocalPicture f g₂ ι fl gl₂)
    (hf : Function.Involutive f) (hout : ∀ x, (∀ l, ι l ≠ x) → g₁ x = g₂ x)
    (hg : Function.Involutive g₁) (hfix : ∀ l, fl l = l → ψ l = l)
    (hinner : ∀ l, fl l ≠ l → fl (fl l) ≠ fl l)
    (hψ : ∀ l m, generatedSetoid fl gl₁ l m → generatedSetoid fl gl₂ (ψ l) (ψ m)) {x y : α}
    (hxy : generatedSetoid f g₁ x y) :
    generatedSetoid f g₂ (extendLocal ι ψ x) (extendLocal ι ψ y) := by
  refine generatedSetoid_map _ (fun x => ?_) (fun x => ?_) hxy
  · by_cases hx : ∃ l, ι l = x
    · obtain ⟨l, rfl⟩ := hx
      by_cases hl : fl l = l
      · rw [extendLocal_apply h₁.injective, hfix l hl]
        refine .trans _ _ _ (.rel _ _ (Or.inl rfl)) ?_
        by_cases hm : ∃ m, ι m = f (ι l)
        · obtain ⟨m, hm⟩ := hm
          have hfm : fl m = m := by
            by_contra hne
            have := h₁.edge m hne
            rw [hm, hf] at this
            exact hinner m hne (by rw [← h₁.injective this, hl])
          rw [← hm, extendLocal_apply h₁.injective, hfix m hfm]
          exact .refl _
        · rw [extendLocal_of_not ψ fun m hm' => hm ⟨m, hm'⟩]
          exact .refl _
      · rw [h₁.edge l hl, extendLocal_apply h₁.injective, extendLocal_apply h₁.injective]
        exact h₂.rel (hψ _ _ (.rel _ _ (Or.inl rfl)))
    · rw [extendLocal_of_not ψ fun l hl => hx ⟨l, hl⟩]
      refine .trans _ _ _ (.rel _ _ (Or.inl rfl)) ?_
      by_cases hm : ∃ m, ι m = f x
      · obtain ⟨m, hm⟩ := hm
        have hfm : fl m = m := by
          by_contra hne
          exact hx ⟨fl m, by rw [← h₁.edge m hne, hm, hf]⟩
        rw [← hm, extendLocal_apply h₁.injective, hfix m hfm]
        exact .refl _
      · rw [extendLocal_of_not ψ fun m hm' => hm ⟨m, hm'⟩]
        exact .refl _
  · by_cases hx : ∃ l, ι l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [h₁.partner, extendLocal_apply h₁.injective, extendLocal_apply h₁.injective]
      exact h₂.rel (hψ _ _ (.rel _ _ (Or.inr rfl)))
    · have hgx : ∀ l, ι l ≠ g₁ x := fun l hl =>
        hx ⟨gl₁ l, by rw [← h₁.partner, hl, hg]⟩
      rw [extendLocal_of_not ψ fun l hl => hx ⟨l, hl⟩, extendLocal_of_not ψ hgx]
      exact .rel _ _ (Or.inr (hout x fun l hl => hx ⟨l, hl⟩).symm)

/-- If the local pictures connect their ends alike, the circles correspond. -/
theorem rel_iff_extendLocal (h₁ : IsLocalPicture f g₁ ι fl gl₁)
    (h₂ : IsLocalPicture f g₂ ι fl gl₂) (hf : Function.Involutive f)
    (hout : ∀ x, (∀ l, ι l ≠ x) → g₁ x = g₂ x) (hg₁ : Function.Involutive g₁)
    (hg₂ : Function.Involutive g₂) (hinner : ∀ l, fl l ≠ l → fl (fl l) ≠ fl l)
    (hψfix : ∀ l, fl l = l → ψ l = l) (hχfix : ∀ l, fl l = l → χ l = l)
    (hψ : ∀ l m, generatedSetoid fl gl₁ l m → generatedSetoid fl gl₂ (ψ l) (ψ m))
    (hχ : ∀ l m, generatedSetoid fl gl₂ l m → generatedSetoid fl gl₁ (χ l) (χ m))
    (hinv : ∀ l, generatedSetoid fl gl₁ (χ (ψ l)) l) {x y : α} :
    generatedSetoid f g₁ x y ↔ generatedSetoid f g₂ (extendLocal ι ψ x) (extendLocal ι ψ y) := by
  refine ⟨rel_extendLocal h₁ h₂ hf hout hg₁ hψfix hinner hψ, fun h => ?_⟩
  have h' := rel_extendLocal h₂ h₁ hf (fun x hx => (hout x hx).symm) hg₂ hχfix hinner hχ h
  have hback : ∀ z, generatedSetoid f g₁ (extendLocal ι χ (extendLocal ι ψ z)) z := by
    intro z
    by_cases hz : ∃ l, ι l = z
    · obtain ⟨l, rfl⟩ := hz
      rw [extendLocal_apply h₁.injective, extendLocal_apply h₁.injective]
      exact h₁.rel (hinv l)
    · rw [extendLocal_of_not ψ fun l hl => hz ⟨l, hl⟩,
        extendLocal_of_not χ fun l hl => hz ⟨l, hl⟩]
  exact .trans _ _ _ (.symm _ _ (hback x)) (.trans _ _ _ h' (hback y))

/-- A local loop, closed under both local maps and meeting no end that leads out, is a circle by
itself. -/
theorem IsLocalPicture.mem_loop_iff {g : α → α} {gl : L → L} (h : IsLocalPicture f g ι fl gl)
    (hf : Function.Involutive f) (hg : Function.Involutive g) {S : Set L}
    (hfl : ∀ l ∈ S, fl l ≠ l ∧ fl l ∈ S) (hgl : ∀ l ∈ S, gl l ∈ S) {x y : α}
    (hxy : generatedSetoid f g x y) : x ∈ ι '' S ↔ y ∈ ι '' S := by
  have hstep : ∀ x, x ∈ ι '' S → f x ∈ ι '' S ∧ g x ∈ ι '' S := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨⟨fl l, (hfl l hl).2, (h.edge l (hfl l hl).1).symm⟩,
      ⟨gl l, hgl l hl, (h.partner l).symm⟩⟩
  induction hxy with
  | rel x y r =>
    rcases r with rfl | rfl
    · exact ⟨fun hx => (hstep x hx).1, fun hy => hf x ▸ (hstep _ hy).1⟩
    · exact ⟨fun hx => (hstep x hx).2, fun hy => hg x ▸ (hstep _ hy).2⟩
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Canon.LinkHomology
