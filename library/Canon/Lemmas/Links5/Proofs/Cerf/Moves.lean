/-
The moves of attaching links and those of the nodes of the proof.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Main
import Canon.Lemmas.Links5.Proofs.Cerf.BirthOneTwo
import Canon.Lemmas.Links5.Proofs.Cerf.BirthTwoThree
import Canon.Lemmas.Links5.Proofs.Cerf.NodeOf
import Canon.Lemmas.Links5.Proofs.Cerf.SlideBack
import Canon.Lemmas.Links5.Proofs.Cerf.SlideForward

/-!
# Moves

A move of the proof between nodes which show attaching links gives moves between these.  Conversely
a move of attaching links gives moves of the proof, but for one condition: in the proof pairs of
indices one and two are born only where the part below the level is that of some Morse function.
For the attaching links of Morse functions this makes no difference, since all of them are joined by
moves.

## Main results

* `Links5.Cerf.exists_isSlide_iff`: attaching links differ by isotopies and one slide in both senses
  or in none.
* `Links5.Cerf.eqvGen_isMove_of_eqvGen`: moves of the proof give moves of attaching links.
* `Links5.Cerf.eqvGen_proofMove_of_isMove`: the converse.
* `Links5.Cerf.eqvGen_isMove_of_hasAttachingLink`: any two attaching links of Morse functions are
  joined by moves.
-/

open Set Function HandleCalculus.Cerf Canon
open scoped Manifold ContDiff

noncomputable section

namespace Links5.Cerf

open Relation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M}

omit [T2Space M] in
/-- Isotopies of nodes of the proof are moves. -/
theorem IsProofIsotopy.isMove (h : IsProofIsotopy A B) : A.IsMove B :=
  ⟨h.1, h.2.1, h.2.2.imp id fun h => h.imp id Or.inl⟩

/-- Isotopies of attaching links are moves. -/
theorem IsIsotopy.isMove (h : IsIsotopy N N') : N.IsMove N' :=
  h.imp id fun h => h.imp id Or.inl

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Isotopies of nodes of the proof keep the regular ones. -/
theorem isRegular_iff_of_eqvGen (h : EqvGen IsProofIsotopy A B) : A.IsRegular ↔ B.IsRegular := by
  induction h with
  | rel A B h => exact iff_of_true h.1 h.2.1
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

omit [T2Space M] in
/-- The condition on births of the proof is carried along by diffeomorphisms. -/
theorem hasMorseLow_of_image (hA : A.HasMorseLow) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M)
    (hlow : ψ '' A.low = B.low) (hlev : ψ '' A.level = B.level) : B.HasMorseLow := by
  obtain ⟨f, N₀, hf, hN₀, h1, h2⟩ := hA
  have hfψ : (f ∘ ψ.symm) ∘ ψ = f := funext fun x => by simp
  exact ⟨f ∘ ψ.symm, N₀.map ψ, ⟨hf.1.comp ψ.symm.contMDiff, fun y hy =>
    (hf.2 _ ((isCriticalPoint_comp_diffeomorph_iff ψ.symm).1 hy)).comp_isLocalDiffeomorphAt
      (ψ.symm.isLocalDiffeomorph y)⟩, IsNodeOf.map ψ (hf.1.comp ψ.symm.contMDiff) (hfψ.symm ▸ hN₀),
    by rw [Node.low_map, h1, hlow], by rw [Node.level_map, h2, hlev]⟩

omit [T2Space M] in
/-- The condition on births of the proof does not change under isotopies. -/
theorem hasMorseLow_of_eqvGen (h : EqvGen IsProofIsotopy A B) : A.HasMorseLow ↔ B.HasMorseLow := by
  induction h with
  | rel A B h =>
    obtain ⟨ψ, h1, h2⟩ := h.exists_diffeomorph
    have hinv : ∀ s, ψ.symm '' (ψ '' s) = s := fun s => by simp [image_image]
    exact ⟨fun h => hasMorseLow_of_image h ψ h1 h2, fun h => hasMorseLow_of_image h ψ.symm
      (by rw [← h1, hinv]) (by rw [← h2, hinv])⟩
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

variable [CompactSpace M]

/-- A regular node of the proof whose lower part is that of a Morse function shows an attaching
link. -/
theorem exists_shows_of_hasMorseLow (hA : A.IsRegular) (h : A.HasMorseLow) :
    ∃ N : Published5.Cerf.AttachingLink M, Shows A N := by
  obtain ⟨f, N₀, hf, hN₀, h1, h2⟩ := h
  obtain ⟨g, N, -, -, -, hneg, hzero, -⟩ := exists_isNodeOf_of_isNodeOf hf hN₀
  exact (exists_shows_of_image (N := N) hA (.refl _ _ _)
    ((image_id _).trans (h1 ▸ Set.ext hneg)) ((image_id _).trans (h2 ▸ Set.ext hzero))).imp
      fun _ h => h.1

omit [CompactSpace M] in
/-- Regular nodes of the proof with the level of one which shows an attaching link do so, too. -/
theorem Shows.exists_of_level_eq (hA : Shows A N) (hB : B.IsRegular) (h1 : B.low = A.low)
    (h2 : B.level = A.level) : ∃ N' : Published5.Cerf.AttachingLink M, Shows B N' :=
  (exists_shows_of_image (N := N) hB (.refl _ _ _)
    ((image_id _).trans (hA.low_eq.symm.trans h1.symm))
    ((image_id _).trans (hA.level_eq.symm.trans h2.symm))).imp fun _ h => h.1

/-- Moves of the proof keep the nodes which show attaching links. -/
theorem exists_shows_of_isMove (h : A.IsMove B) :
    (∃ N : Published5.Cerf.AttachingLink M, Shows A N) ↔
      ∃ N' : Published5.Cerf.AttachingLink M, Shows B N' := by
  obtain ⟨hA, hB, h⟩ := h
  have hsame : B.low = A.low → B.level = A.level →
      ((∃ N : Published5.Cerf.AttachingLink M, Shows A N) ↔
        ∃ N' : Published5.Cerf.AttachingLink M, Shows B N') := fun h1 h2 =>
    ⟨fun ⟨_, h⟩ => h.exists_of_level_eq hB h1 h2,
      fun ⟨_, h⟩ => h.exists_of_level_eq hA h1.symm h2.symm⟩
  rcases h with h | h | h | h | ⟨hlow, h⟩ | h
  · exact exists_shows_of_isProofIsotopy ⟨hA, hB, .inl h⟩
  · exact hsame h.1 h.2.1
  · exact hsame h.1 h.2.1
  · exact hsame h.1 h.2.1
  · have hN := exists_shows_of_hasMorseLow hA hlow
    refine iff_of_true hN ?_
    obtain ⟨N, hN⟩ := hN
    obtain ⟨-, N₂, B₂, -, -, hB₂, h₂⟩ := exists_born_link hN hB h
    exact (exists_shows_of_eqvGen h₂).1 ⟨N₂, hB₂⟩
  · exact hsame h.1 h.2.1

/-- **Slides are those of the proof**: two attaching links differ by isotopies and a slide if and
only if the nodes of the proof which show them do. -/
theorem exists_isSlide_iff (hA : Shows A N) (hB : Shows B N') :
    (∃ N₁ N₂, EqvGen IsIsotopy N N₁ ∧ N₁.IsSlide N₂ ∧ EqvGen IsIsotopy N₂ N') ↔
    ∃ A₁ B₁, EqvGen IsProofIsotopy A A₁ ∧ A₁.IsSlide B₁ ∧ EqvGen IsProofIsotopy B₁ B :=
  exists_iff_of_shows exists_isSlide exists_published_isSlide hA hB

/-- A move of the proof between nodes which show attaching links gives moves of these. -/
theorem eqvGen_isMove_of_isMove (hA : Shows A N) (hB : Shows B N') (h : A.IsMove B) :
    EqvGen Published5.Cerf.AttachingLink.IsMove N N' := by
  have hiso : ∀ {N N' : Published5.Cerf.AttachingLink M}, EqvGen IsIsotopy N N' →
      EqvGen Published5.Cerf.AttachingLink.IsMove N N' := fun h => h.mono fun _ _ h => h.isMove
  obtain ⟨hA', hB', h⟩ := h
  have hsame : A.IsAmbient B ∨ A.IsTubeIsotopy B ∨ A.IsReparam B →
      EqvGen Published5.Cerf.AttachingLink.IsMove N N' := fun h =>
    hiso ((eqvGen_isIsotopy_iff hA hB).2 (.rel _ _ ⟨hA', hB', h⟩))
  rcases h with h | h | h | h | ⟨-, h⟩ | h
  · exact hsame (.inl h)
  · exact hsame (.inr (.inl h))
  · exact hsame (.inr (.inr h))
  · obtain ⟨N₁, N₂, h₁, h, h₂⟩ := exists_published_isSlide hA hB h
    exact .trans _ _ _ (hiso h₁) (.trans _ _ _ (.rel _ _ (.inr (.inr (.inr (.inl h))))) (hiso h₂))
  · obtain ⟨N₁, N₂, h₁, h, h₂⟩ := exists_published_isBirthOneTwo hA hB h
    exact .trans _ _ _ (hiso h₁)
      (.trans _ _ _ (.rel _ _ (.inr (.inr (.inr (.inr (.inl h)))))) (hiso h₂))
  · obtain ⟨N₂, h, h₂⟩ := exists_published_isBirthTwoThree hA hB h
    exact .trans _ _ _ (.rel _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))) (hiso h₂)

/-- **Moves of the proof give moves of attaching links.** -/
theorem eqvGen_isMove_of_eqvGen (h : EqvGen Node.IsMove A B) (hA : Shows A N) (hB : Shows B N') :
    EqvGen Published5.Cerf.AttachingLink.IsMove N N' := by
  have key : ∀ {A B : Node M}, EqvGen Node.IsMove A B →
      ((∃ N : Published5.Cerf.AttachingLink M, Shows A N) ↔
        ∃ N' : Published5.Cerf.AttachingLink M, Shows B N') := fun h => by
    induction h with
    | rel A B h => exact exists_shows_of_isMove h
    | refl A => rfl
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans ih'
  induction h generalizing N N' with
  | rel A B h => exact eqvGen_isMove_of_isMove hA hB h
  | refl A => exact .rel _ _ (.inl (hA.isAmbientIsotopic_self hB))
  | symm A B _ ih => exact (ih hB hA).symm
  | trans A C B h _ ih ih' =>
    obtain ⟨N₀, hN₀⟩ := (key h).1 ⟨N, hA⟩
    exact .trans _ _ _ (ih hA hN₀) (ih' hN₀ hB)

/-- A slide or a birth of attaching links gives moves of the proof, if pairs of a 1-handle and a
2-handle are born only where the lower part is that of a Morse function. -/
theorem eqvGen_proofMove_of_isBirth (hA : Shows A N) (hB : Shows B N')
    (h : N.IsSlide N' ∨ (A.HasMorseLow ∧ N.IsBirthOneTwo N') ∨ N.IsBirthTwoThree N') :
    EqvGen Node.IsMove A B := by
  have hmove : ∀ {A₁ B₁ : Node M}, EqvGen IsProofIsotopy A A₁ → EqvGen IsProofIsotopy B₁ B →
      (A₁.IsSlide B₁ ∨ (A₁.HasMorseLow ∧ A₁.IsBirthOneTwo B₁) ∨ A₁.IsBirthTwoThree B₁) →
      EqvGen Node.IsMove A B := fun h₁ h₂ h =>
    .trans _ _ _ (h₁.mono fun _ _ h => h.isMove) (.trans _ _ _ (.rel _ _
      ⟨(isRegular_iff_of_eqvGen h₁).1 hA.isRegular, (isRegular_iff_of_eqvGen h₂).2 hB.isRegular,
        .inr (.inr (.inr h))⟩) (h₂.mono fun _ _ h => h.isMove))
  rcases h with h | ⟨hlow, h⟩ | h
  · obtain ⟨A₁, B₁, h₁, h, h₂⟩ := exists_isSlide hA hB h
    exact hmove h₁ h₂ (.inl h)
  · obtain ⟨A₁, B₁, h₁, h, h₂⟩ := exists_isBirthOneTwo hA hB h
    exact hmove h₁ h₂ (.inr (.inl ⟨(hasMorseLow_of_eqvGen h₁).1 hlow, h⟩))
  · obtain ⟨A₁, B₁, h₁, h, h₂⟩ := exists_isBirthTwoThree hA hB h
    exact hmove h₁ h₂ (.inr (.inr h))

/-- **A move of attaching links gives moves of the proof**, if pairs of a 1-handle and a 2-handle
are born or die only where the lower part is that of a Morse function. -/
theorem eqvGen_proofMove_of_isMove (hA : Shows A N) (hB : Shows B N') (h : N.IsMove N')
    (hlow : N.IsBirthOneTwo N' → A.HasMorseLow) (hlow' : N'.IsBirthOneTwo N → B.HasMorseLow) :
    EqvGen Node.IsMove A B := by
  have hsame : IsIsotopy N N' → EqvGen Node.IsMove A B := fun h =>
    ((eqvGen_isIsotopy_iff hA hB).1 (.rel _ _ h)).mono fun _ _ h => h.isMove
  rcases h with h | h | h | h | h | h | h | h
  · exact hsame (.inl h)
  · exact hsame (.inr (.inl h))
  · exact hsame (.inr (.inr h))
  · exact eqvGen_proofMove_of_isBirth hA hB (.inl h)
  · exact eqvGen_proofMove_of_isBirth hA hB (.inr (.inl ⟨hlow h, h⟩))
  · exact (eqvGen_proofMove_of_isBirth hB hA (.inr (.inl ⟨hlow' h, h⟩))).symm
  · exact eqvGen_proofMove_of_isBirth hA hB (.inr (.inr h))
  · exact (eqvGen_proofMove_of_isBirth hB hA (.inr (.inr h))).symm

/-- **Any two attaching links of Morse functions are joined by moves.** -/
theorem eqvGen_isMove_of_hasAttachingLink {f g : M → ℝ}
    (hf : Published5.Cerf.HasAttachingLink f N) (hg : Published5.Cerf.HasAttachingLink g N') :
    EqvGen Published5.Cerf.AttachingLink.IsMove N N' := by
  have hm : ∀ {f : M → ℝ} {N : Published5.Cerf.AttachingLink M},
      Published5.Cerf.HasAttachingLink f N → IsMorseFunction (𝓡 4) f := fun ⟨X, hX⟩ =>
    have h := hX.isPseudoGradient.isMorseFunction
    Export.Manifold3.isMorseFunction_of_nondegenerate h.contMDiff h.nondegenerate
  have hiso : ∀ {A B : Node M}, A.IsRegular → B.IsRegular → A.IsTubeIsotopy B → A.IsMove B :=
    fun hA hB h => ⟨hA, hB, .inr (.inl h)⟩
  obtain ⟨A, A', hA, -, hA', h₁⟩ := exists_isNodeOf hf
  obtain ⟨B, B', hB, -, hB', h₂⟩ := exists_isNodeOf hg
  exact eqvGen_isMove_of_eqvGen (.trans _ _ _ (.symm _ _ (.rel _ _
    (hiso hA.isRegular hA'.isRegular h₁))) (.trans _ _ _ (eqvGen_isMove_of_isNodeOf (hm hf) hA
      (hm hg) hB) (.rel _ _ (hiso hB.isRegular hB'.isRegular h₂)))) hA' hB'

end Links5.Cerf
