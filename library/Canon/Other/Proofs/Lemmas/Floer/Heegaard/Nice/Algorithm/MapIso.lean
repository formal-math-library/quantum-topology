import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Faces

/-!
# Isomorphisms of square maps

Faces, their sizes, planarity and covering are invariant under isomorphism, and isomorphic maps
have isomorphic fingers and slides.

## Main results

* `Canon.Floer.Heegaard.SquareMap.Iso.isPlanar`, `Canon.Floer.Heegaard.SquareMap.Iso.isCovered`;
* `Canon.Floer.Heegaard.SquareMap.Iso.finger`, `Canon.Floer.Heegaard.SquareMap.Iso.slide`.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap.Iso

variable {M N L : SquareMap}

attribute [simp] map_sA map_sB map_fA map_fB map_marked

/-- An isomorphism backwards. -/
def symm (I : M.Iso N) : N.Iso M where
  toEquiv := I.toEquiv.symm
  map_sA x := I.toEquiv.injective (by simp)
  map_sB x := I.toEquiv.injective (by simp)
  map_fA x := I.toEquiv.injective (by simp)
  map_fB x := I.toEquiv.injective (by simp)
  map_marked x := by
    conv_rhs => rw [← I.toEquiv.apply_symm_apply x]
    exact (I.map_marked _).symm

/-- Two isomorphisms in a row. -/
def trans (I : M.Iso N) (J : N.Iso L) : M.Iso L where
  toEquiv := I.toEquiv.trans J.toEquiv
  map_sA x := by simp
  map_sB x := by simp
  map_fA x := by simp
  map_fB x := by simp
  map_marked x := by simp

variable (I : M.Iso N)

theorem sameFace_map {x y : M.Dart} (h : M.SameFace x y) :
    N.SameFace (I.toEquiv x) (I.toEquiv y) :=
  h.lift I.toEquiv fun z _ => by simp [sameFace_sA, sameFace_sB]

theorem sameFace_iff {x y : M.Dart} : N.SameFace (I.toEquiv x) (I.toEquiv y) ↔ M.SameFace x y :=
  ⟨fun h => by simpa [symm] using I.symm.sameFace_map h, I.sameFace_map⟩

theorem half_eq (x : M.Dart) : N.half (I.toEquiv x) = M.half x := by
  have hs : Semiconj I.toEquiv M.rot N.rot := fun y => by simp [rot]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp [IsPeriodicPt, IsFixedPt, ← (hs.iterate_right n).eq x]

theorem reach {k : ℕ} {x : M.Dart} (h : M.Reach k x) : N.Reach k (I.toEquiv x) := by
  induction h with
  | marked h => exact .marked ((I.map_marked _).2 h)
  | face _ s ih => exact ih.face (s.imp (by rintro rfl; simp) (by rintro rfl; simp))
  | cross _ ih => simpa using ih.cross

include I in
theorem isCovered (h : M.IsCovered) : N.IsCovered := fun x => by
  obtain ⟨k, hk⟩ := h (I.toEquiv.symm x)
  exact ⟨k, by simpa using I.reach hk⟩

include I in
theorem isPlanar (h : M.IsPlanar) : N.IsPlanar := by
  intro z hA hf hcount
  have hpre : ∀ x : M.Dart,
      {y | M.SameFace x y ∧ I.toEquiv y ∈ z}.ncard =
        {y | N.SameFace (I.toEquiv x) y ∧ y ∈ z}.ncard := fun x => by
    rw [← Set.ncard_image_of_injective _ I.toEquiv.injective]
    congr 1
    ext y
    obtain ⟨y, rfl⟩ := I.toEquiv.surjective y
    simp [I.sameFace_iff]
  obtain ⟨col, hsB, hfA, hcol⟩ :=
      h (I.toEquiv ⁻¹' z) (fun x => by simp [hA]) (fun x => by simp [hf])
    (fun x => by simpa [hpre] using hcount (I.toEquiv x))
  refine ⟨col ∘ I.toEquiv.symm, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := I.toEquiv.surjective x
  · rw [← I.map_sB]
    simp [-map_sB, hsB]
  · rw [← I.map_fA]
    simp [-map_fA, hfA]
  · rw [← I.map_sA]
    simpa [-map_sA] using hcol x

/-! ### Moves -/

theorem parity_eq_iff (I : M.Iso N) {x y : M.Dart} (h : M.SameFace x y) :
    N.parity (I.toEquiv y) = N.parity (I.toEquiv x) ↔ M.parity y = M.parity x := by
  induction h with
  | refl => simp
  | tail _ s ih =>
    revert ih
    rcases s with rfl | rfl <;> simp <;> grind

theorem canFinger {t a : M.Dart} (h : M.CanFinger t a) :
    N.CanFinger (I.toEquiv t) (I.toEquiv a) where
  parity_eq := Bool.eq_not.2 fun he => by
    simpa [h.parity_eq] using (I.parity_eq_iff h.sameFace).1 he
  sameFace := I.sameFace_map h.sameFace
  not_marked := by simpa using h.not_marked
  ne_beyond_beta := by rw [← I.map_fB, I.sameFace_iff]; exact h.ne_beyond_beta
  ne_beyond_alpha := by rw [← I.map_fA, I.sameFace_iff]; exact h.ne_beyond_alpha

theorem image_side (e : M.Dart) (x : M.Dart) :
    I.toEquiv x ∈ N.side (I.toEquiv e) ↔ x ∈ M.side e := by
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift (p := fun x y => y = M.sB x ∨ y = M.fA x)
      I.toEquiv.symm (fun a b hab => hab.imp
        (by rintro rfl; exact I.toEquiv.injective (by simp))
        (by rintro rfl; exact I.toEquiv.injective (by simp))) _ _ h
    simpa [Function.onFun, side] using h'
  · exact fun h => Relation.ReflTransGen.lift I.toEquiv
      (fun a b hab => hab.imp (by rintro rfl; simp) (by rintro rfl; simp)) _ _ h

theorem betaEnd_map (t : M.Dart) (p : Bool × Bool) :
    betaEnd (I.toEquiv t) p = I.toEquiv (betaEnd t p) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [betaEnd]

theorem canSlide {t e : M.Dart} (h : M.CanSlide t e) :
    N.CanSlide (I.toEquiv t) (I.toEquiv e) where
  parity_eq := (I.parity_eq_iff h.sameFace).2 h.parity_eq
  sameFace := I.sameFace_map h.sameFace
  not_marked := by simpa using h.not_marked
  not_marked_side x hx := by
    obtain ⟨x, rfl⟩ := I.toEquiv.surjective x
    simpa using h.not_marked_side x ((I.image_side e x).1 hx)
  ne_beyond_beta := by rw [← I.map_fB, I.sameFace_iff]; exact h.ne_beyond_beta
  notMem_side p := by simpa [I.betaEnd_map, I.image_side] using h.notMem_side p

/-- Isomorphic maps have isomorphic fingers. -/
def finger {t a : M.Dart} (h : M.CanFinger t a) :
    (M.finger t a h).Iso (N.finger (I.toEquiv t) (I.toEquiv a) (I.canFinger h)) where
  toEquiv := I.toEquiv.sumCongr (Equiv.refl (Fin 1 × Bool × Bool × Bool))
  map_sA := by
    have he : ∀ p, alphaEnd (fun _ : Fin 1 => I.toEquiv a) p =
        I.toEquiv (alphaEnd (fun _ : Fin 1 => a) p) := by
      rintro ⟨i, _ | _, _ | _⟩ <;> simp [alphaEnd]
    intro x
    show Sum.map I.toEquiv id (pushSA t _ x) = pushSA _ _ (Sum.map I.toEquiv id x)
    rcases x with x | ⟨i, e, f, _ | _⟩
    · by_cases hx : ∃ p, alphaEnd (fun _ : Fin 1 => a) p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSA, ← he, (I.canFinger h).canPush.alphaEnd_injective.extend_apply,
          h.canPush.alphaEnd_injective.extend_apply]
      · have hx' : ¬∃ p, alphaEnd (fun _ : Fin 1 => I.toEquiv a) p = I.toEquiv x := by
          simpa [he] using hx
        simp [pushSA, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    · simp [pushSA, he]
    · simp [pushSA]
  map_sB := by
    intro x
    show Sum.map I.toEquiv id (pushSB t _ x) = pushSB _ _ (Sum.map I.toEquiv id x)
    rcases x with x | ⟨i, e, _ | _, k⟩
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSB, ← I.betaEnd_map, (betaEnd_injective _).extend_apply]
      · have hx' : ¬∃ p, betaEnd (I.toEquiv t) p = I.toEquiv x := by
          simpa [I.betaEnd_map] using hx
        simp [pushSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    all_goals obtain rfl : i = 0 := Fin.ext (by omega)
    · simp [pushSB, I.betaEnd_map]
    · rfl
  map_fA := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [congrArg Sum.inl (I.map_fA x), rfl]
  map_fB := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [congrArg Sum.inl (I.map_fB x), rfl]
  map_marked := by
    intro x
    show pushMarked _ _ (Sum.map I.toEquiv id x) ↔ pushMarked t _ x
    rcases x with x | ⟨i, e, _ | _, _ | _⟩ <;>
      simp only [pushMarked, Sum.map_inl, Sum.map_inr, id_eq, ← I.map_fA, ← I.map_fB,
        I.map_marked]

/-- Isomorphic maps have isomorphic slides. -/
def slide {t e : M.Dart} (h : M.CanSlide t e) :
    (M.slide t e h).Iso (N.slide (I.toEquiv t) (I.toEquiv e) (I.canSlide h)) where
  toEquiv := I.toEquiv.sumCongr
    ((I.toEquiv.subtypeEquiv fun x => (I.image_side e x).symm).prodCongr (Equiv.refl Bool))
  map_sA := by
    have hA := fun y => (I.map_sA y).symm
    intro x
    show Sum.map I.toEquiv _ (slideSA t e x) = slideSA _ _ (Sum.map I.toEquiv _ x)
    rcases x with x | ⟨⟨x, hx⟩, _ | _⟩
    · by_cases hx : x ∈ M.side e <;> by_cases hx' : M.sA x ∈ M.side e <;>
        simp [slideSA, hA, -map_sA, I.image_side, hx, hx']
    · by_cases hx' : M.sA x ∈ M.side e <;>
        simp [slideSA, hA, -map_sA, I.image_side, hx']
    · simp [slideSA]
  map_sB := by
    have hB := fun y => (I.map_sB y).symm
    intro x
    show Sum.map I.toEquiv _ (slideSB t e x) = slideSB _ _ (Sum.map I.toEquiv _ x)
    rcases x with x | ⟨⟨x, hx⟩, k⟩
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        cases b <;> simp [slideSB, slideEnd, ← I.betaEnd_map,
          (betaEnd_injective _).extend_apply]
      · have hx' : ¬∃ p, betaEnd (I.toEquiv t) p = I.toEquiv x := by
          simpa [I.betaEnd_map] using hx
        simp [slideSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    · by_cases h₁ : x = e
      · subst h₁
        simp [slideSB, I.betaEnd_map]
      by_cases h₂ : x = M.sB e
      · subst h₂
        simp [slideSB, I.betaEnd_map, M.sB_ne_self, N.sB_ne_self]
      · simp [slideSB, h₁, h₂, hB, -map_sB, I.toEquiv.injective.eq_iff]
  map_fA := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    exacts [congrArg Sum.inl (I.map_fA x),
      congrArg Sum.inr (Prod.ext (Subtype.ext (I.map_fA x)) rfl)]
  map_fB := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    exacts [congrArg Sum.inl (I.map_fB x), rfl]
  map_marked := by
    have hB := fun y => (I.map_sB y).symm
    have hfB := fun y => (I.map_fB y).symm
    intro x
    show slideMarked _ _ (Sum.map I.toEquiv _ x) ↔ slideMarked t e x
    rcases x with x | ⟨⟨x, hx⟩, _ | _⟩ <;>
      simp [slideMarked, hB, hfB, -map_sB, -map_fB, I.toEquiv.injective.eq_iff]

end Canon.Floer.Heegaard.SquareMap.Iso

end
