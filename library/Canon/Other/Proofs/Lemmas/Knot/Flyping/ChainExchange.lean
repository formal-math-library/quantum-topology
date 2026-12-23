import Canon.Other.Proofs.Lemmas.Knot.Flyping.Chain
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Exchange

/-!
# Marked parts of one chain with the same classes have flype-related codes

A chain has one frame up to a renumbering and a turn over. Two arcs are in one class when a
function of the sides jumps just at them. When two oriented parts of a chain have as many arcs of
each class, their codes are flype-related.

## Main results

* `Canon.Flyping.ArcChain.IsFrame.flypeEquiv`, `Canon.Flyping.ArcChain.IsFrame.map`,
  `Canon.Flyping.ArcChain.IsFrame.mirror`
* `Canon.Flyping.ArcChain.flypeEquiv_of_marks`
-/

open Function

namespace Canon.Flyping

namespace ArcChain

variable {H H' : Type} {c : ArcChain H} {c' : ArcChain H'}

namespace IsFrame

variable {A : Type} {G : Frame A} {e : (A × Bool) × Bool ≃ H} (h : c.IsFrame G e)
include h

/-- Chains that correspond have the same frames. -/
theorem map (ψ : H ≃ H') (hturn : ∀ x, ψ (c.turn x) = c'.turn (ψ x))
    (hlink : ∀ x, ψ (c.link x) = c'.link (ψ x))
    (hacross : ∀ x, ψ (c.across x) = c'.across (ψ x)) : c'.IsFrame G (e.trans ψ) where
  across_eq k b := by simp [← hacross, h.across_eq]
  turn_eq k b := by simp [← hturn, h.turn_eq]
  link_eq k := by simp [← hlink, h.link_eq]

/-- Chains that correspond but for the sides of their arcs have mirrored frames. -/
theorem mirror (ψ : H ≃ H') (hturn : ∀ x, ψ (c.turn x) = c'.turn (ψ x))
    (hlink : ∀ x, ψ (c.link x) = c'.link (ψ x))
    (hacross : ∀ x, ψ (c.turn (c.across x)) = c'.across (ψ x)) :
    ∃ e', c'.IsFrame G.mirror e' := by
  let m : (A × Bool) × Bool ≃ (A × Bool) × Bool :=
    { toFun := fun z => if z.2 then (z.1, false) else (Frame.flip z.1, true)
      invFun := fun z => if z.2 then (Frame.flip z.1, false) else (z.1, true)
      left_inv := by rintro ⟨k, _ | _⟩ <;> simp
      right_inv := by rintro ⟨k, _ | _⟩ <;> simp }
  refine ⟨(m.trans e).trans ψ, fun k b => ?_, fun k b => ?_, fun k => ?_⟩
  · cases b <;> simp [m, ← hacross, h.turn_eq, h.across_eq]
  · cases b <;> simp [m, ← hturn, h.turn_eq]
  · simp only [m, Equiv.trans_apply, Equiv.coe_fn_mk, Bool.false_eq_true, if_false, if_true,
      ← hlink, Frame.mirror_whiteNext, EmbeddingLike.apply_eq_iff_eq]
    conv_rhs => rw [← c.link_link (e (G.under k, false)), h.link_eq]
    simp [Frame.whiteNext]

/-- **A chain has one code** up to flypes. -/
theorem flypeEquiv [Fintype A] {A' : Type} [Fintype A'] {G' : Frame A'}
    {e' : (A' × Bool) × Bool ≃ H} (h' : c.IsFrame G' e') (hp : G.code.IsPlanar)
    (hc : G.code.IsConnected) : G.code.FlypeEquiv G'.code := by
  cases isEmpty_or_nonempty A with
  | inl hA =>
    have hA' : IsEmpty A' := ⟨fun a => hA.false (e.symm (e' ((a, false), false))).1.1⟩
    exact Relation.EqvGen.rel _ _ (Or.inl (G.isIso_code (Equiv.equivOfIsEmpty A A')
      (fun _ => false) fun k => (hA.false k.1).elim))
  | inr hA =>
    let μ : A × Bool → (A' × Bool) × Bool := fun k => e'.symm (e (k, false))
    have hμ : ∀ k, e' (μ k) = e (k, false) := fun k => e'.apply_symm_apply _
    have hflip : ∀ k, μ (Frame.flip k) = (Frame.flip (μ k).1, (μ k).2) := fun k => by
      apply e'.injective
      rw [hμ, ← h'.turn_eq, Prod.mk.eta, hμ, h.turn_eq]
    have hflip' : ∀ k, (μ (Frame.flip k)).2 = (μ k).2 := fun k => by rw [hflip]
    have hnext : ∀ k, (μ (G.whiteNext k)).2 = (μ k).2 ∧
        G'.whiteNext (if (μ k).2 then (μ (G.whiteNext k)).1 else (μ k).1) =
          if (μ k).2 then (μ k).1 else (μ (G.whiteNext k)).1 := fun k => by
      have h₁ : c.link (e' (μ k)) = e' ((μ (G.whiteNext k)).1, !(μ (G.whiteNext k)).2) := by
        rw [hμ, h.link_eq, ← h'.across_eq, Prod.mk.eta, hμ, h.across_eq]
        rfl
      have h₂ : c.link (e' ((μ k).1, true)) = e' (G'.whiteNext.symm (μ k).1, false) := by
        conv_lhs => rw [← G'.whiteNext.apply_symm_apply (μ k).1, ← h'.link_eq, c.link_link]
      obtain ⟨l, b, hl⟩ : ∃ l b, μ k = (l, b) := ⟨_, _, rfl⟩
      rw [hl] at h₁ h₂ ⊢
      cases b
      · rw [h'.link_eq] at h₁
        have := e'.injective h₁
        simp only [Prod.ext_iff] at this
        exact ⟨by simpa using this.2.symm, Prod.ext this.1.1 this.1.2⟩
      · rw [h₂] at h₁
        have := e'.injective h₁
        simp only [Prod.ext_iff] at this
        refine ⟨by simpa using this.2.symm, ?_⟩
        simp only [if_true]
        rw [← Prod.ext_iff.2 this.1, Equiv.apply_symm_apply]
    obtain ⟨a₀⟩ := hA
    have hconst : ∀ k, (μ k).2 = (μ (a₀, false)).2 := fun k =>
      G.eq_of_isConnected_code hc (fun k => (μ k).2) (fun k => by
        have := (hnext (G.under k)).1
        simp only [Frame.whiteNext, Equiv.trans_apply, Equiv.symm_apply_apply] at this
        rw [← this, hflip']) hflip' k _
    let T := (μ (a₀, false)).2
    let m : A × Bool → A' × Bool := fun k => (μ k).1
    have hm : ∀ k, μ k = (m k, T) := fun k => Prod.ext rfl (hconst k)
    have hminj : Injective m := fun k l hkl => by
      have : μ k = μ l := (hm k).trans ((congrArg (·, T) hkl).trans (hm l).symm)
      simpa [μ] using this
    have hmsurj : Surjective m := fun l => by
      obtain ⟨k, b, hkb⟩ : ∃ k b, e.symm (e' (l, T)) = (k, b) := ⟨_, _, rfl⟩
      have hkb' : e (k, b) = e' (l, T) := by rw [← hkb, Equiv.apply_symm_apply]
      cases b
      · exact ⟨k, congrArg Prod.fst ((congrArg e'.symm hkb').trans (e'.symm_apply_apply _))⟩
      · refine absurd (congrArg Prod.snd (e'.injective
          (a₁ := (m k, !T)) (a₂ := (l, T)) ?_)) (by simp)
        rw [← hkb', ← h'.across_eq, ← hm, hμ, h.across_eq]
        rfl
    have hmflip : ∀ k, m (Frame.flip k) = Frame.flip (m k) := fun k =>
      congrArg Prod.fst (hflip k)
    let ε : A → A' := fun a => (m (a, false)).1
    let r : A → Bool := fun a => (m (a, false)).2
    have hmk : ∀ k, m k = (ε k.1, xor k.2 (r k.1)) := by
      rintro ⟨a, _ | _⟩
      · simp [ε, r]
      · exact (hmflip (a, false)).trans (Prod.ext rfl (by simp [r]))
    have hεbij : Bijective ε := by
      refine ⟨fun a b hab => ?_, fun a' => ?_⟩
      · have : ∃ i, m (a, i) = m (b, false) :=
          ⟨xor (r b) (r a), by rw [hmk, hmk, hab]; simp⟩
        exact congrArg Prod.fst (hminj this.choose_spec)
      · obtain ⟨k, hk⟩ := hmsurj (a', false)
        exact ⟨k.1, congrArg Prod.fst ((hmk k).symm.trans hk)⟩
    cases hT : T
    · refine Relation.EqvGen.rel _ _ (Or.inl (G.isIso_code (Equiv.ofBijective ε hεbij) r
        fun k => ?_))
      show G'.under (ε k.1, xor k.2 (r k.1)) = (ε (G.under k).1, xor _ (r (G.under k).1))
      rw [← hmk, ← hmk]
      have hk := (hnext (G.under k)).2
      rw [hm, hm, hT] at hk
      simp only [Bool.false_eq_true, if_false, Frame.whiteNext, Equiv.trans_apply,
        Equiv.symm_apply_apply, hmflip] at hk
      rw [← Equiv.eq_symm_apply]
      exact (Frame.flip.injective hk).symm
    · let K : Frame A := ⟨G.under.symm⟩
      refine Relation.EqvGen.trans _ _ _ (hp.flypeEquiv_turnedOver (D' := K.code) rfl
        (show Fintype.card A ≠ 0 from
          (Fintype.card_pos_iff.2 ⟨a₀⟩).ne') rfl (Equiv.refl _) fun d s => G.code_edge_symm d s) ?_
      refine Relation.EqvGen.rel _ _ (Or.inl (K.isIso_code (Equiv.ofBijective ε hεbij)
        (fun a => !r a) fun k => ?_))
      show G'.under (ε k.1, xor k.2 (!r k.1)) = (ε (K.under k).1, xor _ (!r (K.under k).1))
      have hf : ∀ l : A × Bool, (ε l.1, xor l.2 (!r l.1)) = Frame.flip (m l) := fun l => by
        rw [hmk]; simp
      rw [hf, hf]
      have hk := (hnext k).2
      rw [hm, hm, hT] at hk
      simp only [if_true, Frame.whiteNext, Equiv.trans_apply, hmflip] at hk
      have hk' := congrArg (fun x => G'.under (Frame.flip x)) hk
      simp only [Frame.flip_flip, Equiv.apply_symm_apply] at hk'
      exact hk'.symm

end IsFrame

/-- The numbers of marked halves by class are four times those of twisted arcs. -/
theorem IsRibbon.card_eq {A : Type} {t : H → Bool} {R : Ribbon A}
    {e : (A × Bool) × Bool ≃ H} (h : c.IsRibbon t R e) {K : Type*} {cls : H → K} {κ : A → K}
    (hcls : ∀ a i b, cls (e ((a, i), b)) = κ a) (k : K) :
    Nat.card {x // t x = true ∧ cls x = k} =
      4 * Nat.card {a // R.twist a = true ∧ κ a = k} := by
  let E : {z : (A × Bool) × Bool // R.twist z.1.1 = true ∧ κ z.1.1 = k} ≃
      (Bool × Bool) × {a // R.twist a = true ∧ κ a = k} :=
    { toFun := fun z => ((z.1.1.2, z.1.2), ⟨z.1.1.1, z.2⟩)
      invFun := fun z => ⟨((z.2.1, z.1.1), z.1.2), z.2.2⟩ }
  rw [show 4 = Nat.card (Bool × Bool) by simp, ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquiv e.symm fun x => ?_).trans E)
  obtain ⟨⟨⟨a, i⟩, b⟩, rfl⟩ := e.surjective x
  simp [h.label_eq, hcls]

/-- **Exchange.** Let two oriented markings of a chain have as many arcs of each class, any two
arcs of a class admitting a function of the sides that jumps just at them. Then their codes are
flype-related, if that of the first is planar, connected and reduced. -/
theorem flypeEquiv_of_marks [Finite H] {t t' η η' : H → Bool} (ht : c.IsLabel t)
    (ht' : c.IsLabel t') (hη : c.IsOrientation t η) (hη' : c.IsOrientation t' η')
    {K : Type*} {cls : H → K} (hK : c.IsLabel cls)
    (hcls : ∀ x y, cls x = cls y → ∃ g δ, c.IsJump δ g ∧
      ∀ z, δ z = true ↔ Xor (c.SameArc x z) (c.SameArc y z))
    (hcount : ∀ k, Nat.card {x // t x = true ∧ cls x = k} =
      Nat.card {x // t' x = true ∧ cls x = k})
    {B B' : Type} [Fintype B] [Fintype B'] {G : Frame B} {G' : Frame B'}
    {e : (B × Bool) × Bool ≃ {x // t x = true}} {e' : (B' × Bool) × Bool ≃ {x // t' x = true}}
    (hG : (c.restrict t ht).IsFrame G e) (hG' : (c.restrict t' ht').IsFrame G' e')
    (hp : G.code.IsPlanar) (hc : G.code.IsConnected) (hr : G.code.IsReduced) :
    G.code.FlypeEquiv G'.code := by
  obtain ⟨A, _, R, ε, hR⟩ := exists_isRibbon ht hη
  have hg := hη.isJump c hη'
  have hR' := hR.switch ht' hg
  have hcl : ∀ a i b, cls (ε ((a, i), b)) = cls (ε ((a, false), false)) := fun a i b => by
    have h₁ : ∀ i, cls (ε ((a, i), b)) = cls (ε ((a, i), false)) := fun i => by
      cases b
      · rfl
      · rw [← (hK (ε ((a, i), false))).2, hR.across_eq]; rfl
    rw [h₁]
    cases i
    · rfl
    · have h₂ := (hK (ε ((a, false), false))).1
      rw [hR.turn_eq] at h₂
      rw [← h₂]
      cases R.twist a
      · rw [← (hK (ε ((a, true), false))).2, hR.across_eq]; rfl
      · rfl
  have harc : ∀ a a' : A, ∀ i b, c.SameArc (ε ((a, false), false)) (ε ((a', i), b)) ↔ a' = a :=
    fun a a' i b => by
      simp only [SameArc, hR.turn_eq, hR.across_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        Frame.flip_apply]
      cases i <;> cases b <;> cases R.twist a <;> simp
  obtain ⟨e₁, hf₁, -⟩ := hR.exists_isFrame ht
  obtain ⟨e₂, hf₂, -⟩ := hR'.exists_isFrame ht'
  let _ := Fintype.ofFinite (Ribbon.Mem R.twist)
  let _ := Fintype.ofFinite (Ribbon.Mem (R.switch _ (hR.isSide_jump hg)).twist)
  have h₁ : G.code.FlypeEquiv R.code := hG.flypeEquiv hf₁ hp hc
  obtain ⟨-, -, -, hP, hRd, -⟩ := h₁.invariants
  have h₂ : R.code.FlypeEquiv (R.switch _ (hR.isSide_jump hg)).code :=
    R.flypeEquiv_code_switch (fun a => cls (ε ((a, false), false)))
      (fun a a' haa => by
        obtain ⟨g, δ, hgj, hδ⟩ := hcls _ _ haa
        refine ⟨_, hR.isSide_jump hgj, fun x => ?_⟩
        rw [show g (ε ((x, true), false)) =
          xor (g (ε ((x, false), false))) (δ (ε ((x, false), false))) from
            hR.jump_eq hgj (x, false)]
        have := hδ (ε ((x, false), false))
        rw [harc, harc] at this
        rw [← this]
        cases g (ε ((x, false), false)) <;> cases δ (ε ((x, false), false)) <;> simp)
      (hR.isSide_jump hg) (fun k => by
        have k₁ := hR.card_eq hcl k
        have k₂ := hR'.card_eq (cls := cls) (κ := fun a => cls (ε ((a, false), false)))
          (fun a i b => hcl a _ _) k
        rw [hcount k, k₂] at k₁
        exact (mul_left_cancel₀ (by norm_num) k₁).symm)
      (hP.1 hp) (h₁.isConnected_iff.1 hc) (hRd.1 hr)
  have h₁₂ : G.code.FlypeEquiv (R.switch _ (hR.isSide_jump hg)).code :=
    Relation.EqvGen.trans _ _ _ h₁ h₂
  obtain ⟨-, -, -, hP', -, -⟩ := h₁₂.invariants
  exact Relation.EqvGen.trans _ _ _ h₁₂
    (hf₂.flypeEquiv hG' (hP'.1 hp) (h₁₂.isConnected_iff.1 hc))

end ArcChain

end Canon.Flyping
