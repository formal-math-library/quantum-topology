import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Switch

/-!
# Switching the self-crossings of one component until it is an unknot

A height with one maximum and one minimum which takes different values at the two visits of every
self-crossing of a component fixes which branch has to be upper. Switching the self-crossings of
the component where this fails changes neither the other components nor any linking number, and
ends with the component, taken alone, unknotted.

## Main results

* `Canon.LinkDiagram.Visits.linkingNumber_switchCrossing`
* `Canon.Link.isUnknot_sublink_of_height`
* `Canon.Link.induction_selfSwitch`
-/

noncomputable section

open Set Function Real
open scoped ContDiff Topology

namespace Canon

/-- Switching a crossing of a component with itself keeps the linking numbers. -/
theorem LinkDiagram.Visits.linkingNumber_switchCrossing {D : LinkDiagram} {L L' : Link}
    (V : D.Visits L) {c : Fin D.numCrossings} (V' : (D.switchCrossing c).Visits L')
    (hn : L'.numComponents = L.numComponents)
    (hs : ∀ x, ((V'.strand x).1 : ℕ) = (V.strand (switchVisit c x)).1)
    (hc : (V.strand (c, false)).1 = (V.strand (c, true)).1) {j k : Fin L.numComponents}
    (hjk : j ≠ k) :
    L'.linkingNumber ((Fin.cast_injective hn.symm).ne hjk) = L.linkingNumber hjk := by
  rw [V.linkingNumber_eq_sum_sign hjk,
    V'.linkingNumber_eq_sum_sign ((Fin.cast_injective hn.symm).ne hjk)]
  refine Finset.sum_congr rfl fun (d : Fin D.numCrossings) _ => ?_
  simp only [Fin.ext_iff, Fin.val_cast, hs]
  by_cases hd : d = c
  · subst hd
    rw [if_neg, if_neg] <;> rintro ⟨h₁, h₂⟩ <;> refine hjk (Fin.ext ?_)
    · rw [← h₁, ← h₂, hc]
    · simp only [switchVisit, if_true, Bool.not_true, Bool.not_false, hc] at h₁ h₂
      rw [← h₁, ← h₂]
  · simp [switchVisit, hd, sign, switchCrossing]

namespace Link

variable {L : Link}

/-- A height with one maximum and one minimum tells apart finitely many given parameters. -/
theorem exists_turningHeight {F : Set ℝ} (hF : F.Finite) (h : F ⊆ Ico 0 1) :
    ∃ τ : CircleReparam, InjOn (fun t => SlabLink.turnCos (τ.toFun t)) F := by
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ F, t + η < 1 :=
    (Filter.eventually_all_finite hF).2 fun t ht =>
      ((continuous_const.add continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
        |>.eventually_lt_const (by simpa using (h ht).2)
  obtain ⟨η, hη, hη0⟩ := (hη.and self_mem_nhdsWithin).exists
  obtain ⟨φ, hφ⟩ := CircleReparam.exists_crowd (hF.image (· + η)) (by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨add_pos_of_nonneg_of_pos (h ht).1 hη0, hη t ht⟩)
  refine ⟨((CircleReparam.shift η).trans φ).trans (CircleReparam.shift (1 / 4)),
    fun s hs t ht e => ?_⟩
  have hcos : ∀ x : ℝ, SlabLink.turnCos (x + 1 / 4) = cos (2 * π * (3 / 4 - x)) := fun x => by
    rw [SlabLink.turnCos, ← cos_two_pi_sub]
    congr 1; ring
  have e' : cos (2 * π * (3 / 4 - φ.toFun (s + η))) = cos (2 * π * (3 / 4 - φ.toFun (t + η))) := by
    rw [← hcos, ← hcos]
    exact e
  have hs' := hφ _ ⟨s, hs, rfl⟩
  have ht' := hφ _ ⟨t, ht, rfl⟩
  simp only [mem_Ioo] at hs' ht'
  have h₁ := strictAntiOn_cos.injOn ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ e'
  have h₂ : φ.toFun (s + η) = φ.toFun (t + η) := by
    have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) h₁
    linarith
  simpa using φ.strictMono.injective h₂

/-- A component whose self-crossings have the upper branch where a height with one maximum and
one minimum is the greater is, taken alone, an unknot. -/
theorem isUnknot_sublink_of_height (hg : L.IsGeneric) (i : Fin L.numComponents)
    (τ : CircleReparam)
    (hord : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, L.shadow i s = L.shadow i t →
      L.curve i s 2 < L.curve i t 2 →
        SlabLink.turnCos (τ.toFun s) < SlabLink.turnCos (τ.toFun t)) :
    (L.sublink {i}).IsUnknot := by
  set K := L.sublink {i}
  have hK : ∀ k, K.curve k = L.curve i := fun k =>
    congrArg L.curve (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem {i} rfl k))
  have hS : ∀ k, K.shadow k = L.shadow i := fun k => funext fun t => by
    simp [Link.shadow, hK]
  have hsub : ∀ k k' : Fin K.numComponents, k = k' := fun k k' => by
    have h₁ := k.2
    have h₂ := k'.2
    simp only [K, sublink, Finset.card_singleton] at h₁ h₂
    exact Fin.ext (by omega)
  have hne : ∀ {p q : Fin K.numComponents × ℝ}, (i, p.2) = (i, q.2) → p = q := fun {p q} e =>
    Prod.ext (hsub _ _) (Prod.ext_iff.1 e).2
  have hgK : K.IsGeneric := by
    refine ⟨fun k t => hS k ▸ hg.immersed i t, fun p q r hp hq hr h₁ h₂ => ?_,
      fun p q hp hq hpq h₁ => ?_⟩
    · rw [hS, hS] at h₁ h₂
      exact (hg.double (i, p.2) (i, q.2) (i, r.2) hp hq hr h₁ h₂).imp hne (Or.imp hne hne)
    · rw [hS, hS] at h₁ ⊢
      exact hg.transverse (i, p.2) (i, q.2) hp hq (fun e => hpq (hne e)) h₁
  obtain ⟨K₁, h₁, e₁, hK₁⟩ := exists_isIsotopic_height hgK
    (f := fun _ t => SlabLink.turnCos (τ.toFun t))
    (fun _ => SlabLink.contDiff_turnCos.comp τ.smooth)
    (fun _ t => by simp [τ.map_add_one, SlabLink.turnCos_periodic _])
    fun p q hp hq hs hlt => hord _ hp _ hq (by simpa [hS] using hs) (by simpa [hK] using hlt)
  obtain ⟨K₂, h₂, e₂, hK₂⟩ := K₁.exists_isIsotopic_reparam fun _ => τ.symm
  have hn : K₂.numComponents = 1 :=
    (h₁.trans h₂).numComponents_eq.symm.trans (Finset.card_singleton i)
  have h₃ := SlabLink.isIsotopic_unlink K₂ (Equiv.refl _) fun j t => by
    rw [show K₂.curve j t = K₂.curve (e₂ (e₂.symm j)) t by simp, hK₂,
      show e₂.symm j = e₁ (e₁.symm (e₂.symm j)) by simp, hK₁,
      show ((Equiv.refl _ j : Fin K₂.numComponents) : ℕ) = 0 by
        show (j : ℕ) = 0
        have := j.2
        omega]
    simpa using congrArg SlabLink.turnCos (show τ.toFun (τ.symm.toFun t) = t from τ.toFun_symm t)
  rw [hn] at h₃
  exact ((h₁.trans h₂).trans h₃).isIsotopicUnoriented

/-- Switching crossings of a component with itself leads to a link in which that component, taken
alone, is an unknot, the other components and all linking numbers as they were. -/
theorem induction_selfSwitch (hg : L.IsGeneric) (i : Fin L.numComponents)
    {P : ∀ L' : Link, L'.numComponents = L.numComponents → Prop}
    (unknot : ∀ (L' : Link) (h : L'.numComponents = L.numComponents),
      (∀ j ≠ i, L'.curve (Fin.cast h.symm j) = L.curve j) →
      (∀ (j k : Fin L.numComponents) (hjk : j ≠ k),
        L'.linkingNumber ((Fin.cast_injective h.symm).ne hjk) = L.linkingNumber hjk) →
      (L'.sublink {Fin.cast h.symm i}).IsUnknot → P L' h)
    (switch : ∀ (L₁ : Link) (h₁ : L₁.numComponents = L.numComponents) (L₂ : Link)
      (h₂ : L₂.numComponents = L.numComponents) (D : LinkDiagram) (c : Fin D.numCrossings)
      (V₁ : D.Visits L₁) (V₂ : (D.switchCrossing c).Visits L₂),
      (∀ b, Fin.cast h₁ (V₁.strand (c, b)).1 = i) →
      (∀ x, ((V₂.strand x).1 : ℕ) = (V₁.strand (LinkDiagram.switchVisit c x)).1) →
      (∀ j ≠ i, L₁.curve (Fin.cast h₁.symm j) = L.curve j ∧
        L₂.curve (Fin.cast h₂.symm j) = L.curve j) →
      (∀ (j k : Fin L.numComponents) (hjk : j ≠ k),
        L₁.linkingNumber ((Fin.cast_injective h₁.symm).ne hjk) = L.linkingNumber hjk) →
      (∀ j, L₁.shadow (Fin.cast h₁.symm j) = L.shadow j) →
      (∀ j, L₂.shadow (Fin.cast h₂.symm j) = L.shadow j) →
      (∀ x, (V₂.strand x).2 = (V₁.strand (LinkDiagram.switchVisit c x)).2) →
      P L₂ h₂ → P L₁ h₁) :
    P L rfl := by
  classical
  let F : Set ℝ := Prod.snd '' {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}
  obtain ⟨τ, hτ⟩ := exists_turningHeight (hg.finite_doublePoints.image Prod.snd)
    (show F ⊆ Ico 0 1 from image_subset_iff.2 fun p hp => hp.1)
  let g : ℝ → ℝ := fun t => SlabLink.turnCos (τ.toFun t)
  suffices H : ∀ (m : ℕ) (L' : Link) (h : L'.numComponents = L.numComponents) (D : LinkDiagram)
      (V : D.Visits L'), (∀ j, L'.shadow (Fin.cast h.symm j) = L.shadow j) →
      (∀ j ≠ i, L'.curve (Fin.cast h.symm j) = L.curve j) →
      (∀ (j k : Fin L.numComponents) (hjk : j ≠ k),
        L'.linkingNumber ((Fin.cast_injective h.symm).ne hjk) = L.linkingNumber hjk) →
      (Finset.univ.filter fun c => (∀ b, Fin.cast h (V.strand (c, b)).1 = i) ∧
        ¬ g (V.strand (c, false)).2 < g (V.strand (c, true)).2).card = m → P L' h by
    obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
    obtain ⟨V⟩ := hD.nonempty_visits
    exact H _ L rfl D V (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
  intro m
  induction m with
  | zero =>
    intro L' h D V hsh hcur hlk hm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
    refine unknot L' h hcur hlk (isUnknot_sublink_of_height V.generic _ τ ?_)
    intro s hs t ht hst hlt
    have hne : s ≠ t := fun e => lt_irrefl _ (e ▸ hlt)
    obtain ⟨⟨c, b⟩, hcb⟩ := (V.mem_range (Fin.cast h.symm i, s)).2 ⟨hs, (Fin.cast h.symm i, t),
      ht, fun ⟨_, k, hk⟩ => hne <| by
        rw [← Int.fract_eq_self.2 hs, ← Int.fract_eq_self.2 ht, show s = t + k from hk,
          Int.fract_add_intCast], hst.symm⟩
    have hmem := fun x => ((V.mem_range _).1 ⟨x, rfl⟩).1
    have hcb' : V.strand (c, !b) = (Fin.cast h.symm i, t) := by
      have hm' : L'.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 =
          L'.shadow (V.strand (c, !b)).1 (V.strand (c, !b)).2 := by
        cases b
        exacts [(V.meets c).symm, V.meets c]
      rcases V.generic.double (V.strand (c, b)) (Fin.cast h.symm i, t) (V.strand (c, !b))
        (hmem _) ht (hmem _) (by rw [hcb]; exact hst) hm' with e | e | e
      · exact absurd (congrArg Prod.snd (hcb.symm.trans e)) hne
      · exact absurd (congrArg Prod.snd (V.injective e)) (by simp)
      · exact e.symm
    obtain rfl : b = false := by
      cases b
      · rfl
      · have := V.higher c
        rw [hcb, show V.strand (c, false) = _ from hcb'] at this
        exact absurd this hlt.not_gt
    by_contra hcon
    refine hm (Finset.mem_univ c) ⟨fun b => ?_, ?_⟩
    · cases b <;> simp [hcb, show V.strand (c, true) = _ from hcb']
    · rwa [hcb, show V.strand (c, true) = _ from hcb']
  | succ m ih =>
    intro L' h D V hsh hcur hlk hm
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (hm.trans_gt (Nat.succ_pos m))
    obtain ⟨hci, hbad⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨f, hf, hp, hsep, V', hoff, hstr⟩ := V.exists_switchCrossing c
    let L₂ := L'.withHeight V.generic f hf hp hsep
    have hcur₂ : ∀ j ≠ i, L₂.curve (Fin.cast h.symm j) = L.curve j := fun j hj => by
      rw [← hcur j hj]
      funext t
      have := hoff (Fin.cast h.symm j) (fun e => hj (by rw [← hci true, ← e]; simp)) t
      ext l
      fin_cases l
      · rfl
      · rfl
      · exact this
    have hlk₂ : ∀ (j k : Fin L.numComponents) (hjk : j ≠ k),
        L₂.linkingNumber ((Fin.cast_injective h.symm).ne hjk) = L.linkingNumber hjk :=
      fun j k hjk => (V.linkingNumber_switchCrossing V' rfl (fun x => by rw [hstr x])
        (Fin.cast_injective h ((hci false).trans (hci true).symm))
        ((Fin.cast_injective h.symm).ne hjk)).trans (hlk j k hjk)
    have hsh₂ : ∀ j, L₂.shadow (Fin.cast h.symm j) = L.shadow j := fun j => by
      rw [Link.shadow_withHeight]; exact hsh j
    refine switch L' h L₂ h D c V V' hci (fun x => by rw [hstr x])
      (fun j hj => ⟨hcur j hj, hcur₂ j hj⟩) hlk hsh hsh₂ (fun x => by rw [hstr x])
      (ih L₂ h _ V' hsh₂ hcur₂ hlk₂ ?_)
    -- the two visits of the switched crossing are told apart by the height
    have hsg : g (V.strand (c, false)).2 ≠ g (V.strand (c, true)).2 := by
      have hF : ∀ b, (V.strand (c, b)).2 ∈ F := fun b => by
        obtain ⟨hI, q, hq, hne, hsh'⟩ := (V.mem_range _).1 ⟨(c, b), rfl⟩
        refine ⟨(i, (V.strand (c, b)).2), ⟨hI, (Fin.cast h q.1, q.2), hq, fun ⟨e, k, hk⟩ =>
          hne ⟨Fin.cast_injective h (e.trans (hci b).symm), k, hk⟩, ?_⟩, rfl⟩
        rw [← hsh, ← hsh]
        show L'.shadow _ q.2 = L'.shadow (Fin.cast h.symm i) (V.strand (c, b)).2
        rw [← hci b]
        simpa using hsh'
      intro e
      have h2 := hτ (hF false) (hF true) e
      exact absurd (congrArg Prod.snd (V.injective
        (Prod.ext (Fin.cast_injective h ((hci false).trans (hci true).symm)) h2))) (by simp)
    have e : (Finset.univ.filter fun d : Fin D.numCrossings =>
        (∀ b, Fin.cast h (V'.strand (d, b)).1 = i) ∧
          ¬ g (V'.strand (d, false)).2 < g (V'.strand (d, true)).2) =
        (Finset.univ.filter fun d => (∀ b, Fin.cast h (V.strand (d, b)).1 = i) ∧
          ¬ g (V.strand (d, false)).2 < g (V.strand (d, true)).2).erase c := by
      ext d
      by_cases hd : d = c
      · subst hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, iff_false, hstr, LinkDiagram.switchVisit, if_true,
          Bool.not_true, Bool.not_false]
        exact fun hh => hh.2 ((not_lt.1 hbad).lt_of_ne hsg.symm)
      · simp [hstr, LinkDiagram.switchVisit, hd]
    exact (congrArg Finset.card e).trans ((Finset.card_erase_of_mem hc).trans (by omega))

end Link

end Canon

end
