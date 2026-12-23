import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.MirrorDual

/-!
# Entries between mirror images, turned upside down

A surface of linked points between states of mirror images, turned upside down, is one between the
diagrams, and its value exchanges the two sets of labels and the two labels. So with the signs of
`mirrorEntry` entries that are turned upside down give the dual map of chains, up to the sign
`(-1)^(C(n, 2) + C(n', 2))` of the two numbers of crossings.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory KhovanovGenerator

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {hDm : (VirtualTangleDiagram.ofLinkDiagram D.mirror).IsPlanar}
  {hDm' : (VirtualTangleDiagram.ofLinkDiagram D'.mirror).IsPlanar}

theorem isPlanar_ofLinkDiagram_mirror (h : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    (VirtualTangleDiagram.ofLinkDiagram D.mirror).IsPlanar :=
  (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram D.mirror).toUnorientedVirtualTangleDiagram)).1
      ((D.isPlanar_rotate_iff _).2 (isPlanar_of_ofLinkDiagram h))

/-- A surface of linked points turned upside down. -/
theorem entryValue_pointSurface_flip
    (R : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint
        D'.mirror.toUnorientedDiagram → Prop)
    (g : KhovanovGenerator D.mirror.toUnorientedDiagram)
    (k : KhovanovGenerator D'.mirror.toUnorientedDiagram) :
    entryValue (hD := hD') (hD' := hD)
        (pointSurface ℤ hD' hD (mirrorGenerator D' k).state (mirrorGenerator D g).state
          fun p q => ∃ p₀ q₀, R p₀ q₀ ∧ mirrorPoint D p₀ = q ∧ mirrorPoint D' q₀ = p)
        (mirrorGenerator D' k).label (mirrorGenerator D g).label =
      entryValue (hD := hDm) (hD' := hDm') (pointSurface ℤ hDm hDm' g.state k.state R)
        g.label k.label := by
  classical
  obtain ⟨N, _, F, G, h⟩ := exists_isClassLabelling g.state k.state R
  let α : D.mirror.Circle g.state ≃ D.Circle (mirrorGenerator D g).state :=
    (SlotMatch.ofMirror D).circleEquiv g.state
  let β : D'.mirror.Circle k.state ≃ D'.Circle (mirrorGenerator D' k).state :=
    (SlotMatch.ofMirror D').circleEquiv k.state
  have hα : ∀ p, α (markedCircle p g.state) =
      markedCircle (mirrorPoint D p) (mirrorGenerator D g).state :=
    (SlotMatch.ofMirror D).circleEquiv_circleOf g.state
  have hβ : ∀ q, β (markedCircle q k.state) =
      markedCircle (mirrorPoint D' q) (mirrorGenerator D' k).state :=
    (SlotMatch.ofMirror D').circleEquiv_circleOf k.state
  have hflip : IsClassLabelling (B := (mirrorGenerator D' k).state)
      (B' := (mirrorGenerator D g).state)
      (fun p q => ∃ p₀ q₀, R p₀ q₀ ∧ mirrorPoint D p₀ = q ∧ mirrorPoint D' q₀ = p)
      (G ∘ β.symm) (F ∘ α.symm) := by
    refine ⟨fun n => ?_, ?_, fun {γ} φ ψ hlink a b hab => ?_⟩
    · obtain ⟨c | c, rfl⟩ := h.surjective n
      exacts [⟨.inr (α c), by simp⟩, ⟨.inl (β c), by simp⟩]
    · rintro _ _ ⟨p₀, q₀, hR, rfl, rfl⟩
      simp only [Function.comp_apply, ← hα, ← hβ, Equiv.symm_apply_apply]
      exact (h.link _ _ hR).symm
    · have key := h.join (fun c => ψ (α c)) (fun c => φ (β c)) fun p q hR => by
        simp only [hα, hβ]
        exact (hlink _ _ ⟨p, q, hR, rfl, rfl⟩).symm
      have hside : ∀ a : D'.Circle (mirrorGenerator D' k).state ⊕
          D.Circle (mirrorGenerator D g).state, ∃ a₀,
            Sum.elim (G ∘ β.symm) (F ∘ α.symm) a = Sum.elim F G a₀ ∧
              Sum.elim φ ψ a = Sum.elim (fun c => ψ (α c)) (fun c => φ (β c)) a₀ := by
        rintro (c | c)
        exacts [⟨.inr (β.symm c), rfl, by simp⟩, ⟨.inl (α.symm c), rfl, by simp⟩]
      obtain ⟨a₀, ha, ha'⟩ := hside a
      obtain ⟨b₀, hb, hb'⟩ := hside b
      rw [ha', hb']
      exact key a₀ b₀ (ha.symm.trans (hab.trans hb))
  rw [hflip.entryValue_eq, h.entryValue_eq]
  refine if_congr (forall_congr' fun n => ?_) rfl rfl
  have hswap : ∀ a : KhovanovLabel,
      (exchangeLabel a = .x ↔ a = .one) ∧ (exchangeLabel a = .one ↔ a = .x) := by decide
  have hlα : ∀ c, (mirrorGenerator D g).label (α c) = exchangeLabel (g.label c) := fun c => by
    obtain ⟨p, rfl⟩ := markedCircle_surjective (D := D.mirror.toUnorientedDiagram) g.state c
    rw [hα, mirrorGenerator_label]
  have hlβ : ∀ c, (mirrorGenerator D' k).label (β c) = exchangeLabel (k.label c) := fun c => by
    obtain ⟨p, rfl⟩ := markedCircle_surjective (D := D'.mirror.toUnorientedDiagram) k.state c
    rw [hβ, mirrorGenerator_label]
  simp only [Finset.sum_filter]
  rw [← α.sum_comp, ← β.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hlα, hlβ, hswap]
  rw [add_comm]

theorem choose_two_compl {n x : ℕ} (h : x ≤ n) :
    Even ((n - x).choose 2 + x * (n - 1) + n.choose 2 + x.choose 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have hsplit : ∀ x r : ℕ, (x + r).choose 2 = x.choose 2 + r.choose 2 + x * r := fun x r => by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.succ_add, Nat.choose_succ_succ', Nat.choose_succ_succ' x 1, Nat.choose_one_right,
        Nat.choose_one_right, ih]
      ring
  rw [hsplit]
  rcases x with _ | x
  · simp
  · rw [show x + 1 + r - 1 = x + r by omega]
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self x
    exact ⟨r.choose 2 + (x + 1).choose 2 + (x + 1) * r + m, by linear_combination hm⟩

theorem parity_flip {a b n n' p q la sa lb sb : ℕ} (h₁ : Even (p + (la + sa) + n + a))
    (h₂ : Even (q + (lb + sb) + n' + b)) :
    Even (q + p + (sb + sa)) ↔ Even (n + n' + (la + lb + (a + b))) := by
  simp only [Nat.even_iff] at *
  omega

variable (R : Type*) [CommRing R]

/-- Entries turned upside down give the dual of the map of chains. -/
theorem entryChains_mirrorEntry
    (l : Finset (Fin D.numCrossings) → Finset (Fin D'.numCrossings) → Option
      (MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint
          D'.mirror.toUnorientedDiagram → Prop)) :
    entryChains R (hD := hD') (hD' := hD) (fun B J => mirrorEntry ℤ hD' hD B J (l Jᶜ Bᶜ)) =
      (-1 : R) ^ (D.numCrossings.choose 2 + D'.numCrossings.choose 2) •
        mirrorAdjoint (entryChains R (hD := hDm) (hD' := hDm')
          (fun X Y => linkEntry ℤ hDm hDm' X Y (l X Y))) := by
  classical
  refine chains_ext R fun k' g' => ?_
  obtain ⟨k, rfl⟩ := (mirrorGenerator D').surjective k'
  obtain ⟨g, rfl⟩ := (mirrorGenerator D).surjective g'
  rw [entryChains_single, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hadj : ∀ T : (KhovanovGenerator D.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.mirror.toUnorientedDiagram → R),
      mirrorAdjoint T (Pi.single (mirrorGenerator D' k) 1) (mirrorGenerator D g) =
        (-1 : R) ^ (SlotMatch.laterCount g.state + SlotMatch.laterCount k.state) *
          T (Pi.single g 1) k := fun T => by
    show (signedReindex R (mirrorGenerator D) fun g => SlotMatch.laterCount g.state)
      (transposeMap T (mirrorEquiv R D' _)) (mirrorGenerator D g) = _
    rw [mirrorEquiv_single, map_smul, signedReindex_apply, Pi.smul_apply, transposeMap_single,
      smul_eq_mul, ← mul_assoc, ← pow_add]
  rw [hadj, entryChains_single]
  have hdeg : (mirrorGenerator D' k).homologicalDegree = (mirrorGenerator D g).homologicalDegree ↔
      g.homologicalDegree = k.homologicalDegree := by
    rw [(mirrorGenerator_degrees k).1, (mirrorGenerator_degrees g).1, neg_inj, eq_comm]
  by_cases hh : g.homologicalDegree = k.homologicalDegree
  swap
  · rw [if_neg (mt hdeg.1 hh), if_neg hh, mul_zero, mul_zero]
  rw [if_pos (hdeg.2 hh), if_pos hh]
  have hB : ((mirrorGenerator D' k).stateᶜ : Finset (Fin D'.numCrossings)) = k.state := by
    rw [mirrorGenerator_state]; exact compl_compl _
  have hJ : ((mirrorGenerator D g).stateᶜ : Finset (Fin D.numCrossings)) = g.state := by
    rw [mirrorGenerator_state]; exact compl_compl _
  simp only [mirrorEntry, hB, hJ, entryValue_smul]
  have hval : entryValue (hD := hD') (hD' := hD) (linkEntry ℤ hD' hD (mirrorGenerator D' k).state
      (mirrorGenerator D g).state ((l g.state k.state).map fun R p q =>
        ∃ q' p', R q' p' ∧ mirrorPoint D q' = q ∧ mirrorPoint D' p' = p))
      (mirrorGenerator D' k).label (mirrorGenerator D g).label =
      entryValue (hD := hDm) (hD' := hDm') (linkEntry ℤ hDm hDm' g.state k.state
        (l g.state k.state)) g.label k.label := by
    rcases l g.state k.state with _ | R₀
    · simp [linkEntry, entryValue_zero]
    · simp only [linkEntry, Option.map_some, Option.elim_some]
      exact entryValue_pointSurface_flip R₀ g k
  rw [hval]
  have hc : ∀ (E : LinkDiagram) (z : KhovanovGenerator E.mirror.toUnorientedDiagram),
      (mirrorGenerator E z).state.card = E.numCrossings - z.state.card ∧
        z.state.card ≤ E.numCrossings := fun E z =>
    ⟨(congrArg Finset.card (mirrorGenerator_state z)).trans
      ((Finset.card_compl _).trans (congrArg (· - _) (Fintype.card_fin _))),
      z.state.card_le_univ.trans (Fintype.card_fin _).le⟩
  have hl : ∀ (E : LinkDiagram) (z : KhovanovGenerator E.mirror.toUnorientedDiagram),
      SlotMatch.laterCount z.state + ∑ c ∈ z.state, (c : ℕ) =
        z.state.card * (E.numCrossings - 1) := fun E z => by
    rw [laterCount_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    show E.numCrossings - 1 - (c : ℕ) + c = _
    have := c.isLt
    change (c : ℕ) < E.numCrossings at this
    omega
  push_cast
  simp only [← mul_assoc, ← pow_add]
  congr 1
  refine neg_one_pow_congr ?_
  have e₁ := choose_two_compl (hc D g).2
  have e₂ := choose_two_compl (hc D' k).2
  rw [← (hc D g).1, ← hl D g] at e₁
  rw [← (hc D' k).1, ← hl D' k] at e₂
  exact parity_flip e₁ e₂

end Canon.LinkHomology

end
