import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.FrontOrdered

/-!
# The class of a link depends on the braid in the box alone

Two words for one braid, put between the same layers into the box of a link, give isotopic links:
blank layers may be left out, and the words of the relations of the braid group are drawn by
strands that can be straightened inside a smaller box.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.BraidWord

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M} {L L' : ProperLink J M c a} {m : ℕ} {e : V → M} {w : BraidWord m}

lemma isSigned_nil : IsSigned ([] : List (Layer m)) := fun l hl => by simp at hl

/-- A braid whose strands keep one order in depth is replaced by an isotopy. -/
theorem isIsotopic_of_frontOrdered {v : BraidWord m} {r : Fin m → ℤ} (hr : Injective r)
    (hv : FrontOrdered v r) (hp : BraidGroup.toPerm (BraidGroup.ofWord v) = 1)
    (h : L.ReplacesBraid o v L') : L.IsIsotopic L' := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := h
  have h : SeesBraidIn e v L := ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, hp, hin⟩
  obtain ⟨P, hsm, hh, hout, hmem, hends⟩ :=
    exists_boxFamily_of_frontOrdered (w := []) hr hv trivial (by simpa [BraidGroup.ofWord] using hp)
  have hout' : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z :=
    fun s p z hz => (hout s p z hz).trans (strand_eq_nil v hp p hz)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s) := fun s hs =>
    { height := hh s
      contDiff := fun p => (hsm p).comp (contDiff_const.prodMk contDiff_id)
      straight := hout' s
      mem := fun p z hz => (hmem s hs z hz).2 p
      injective := fun p q z hz e => (hmem s hs z hz).1 e }
  have h₀ : IsStrands (strand v) := funext₂ (fun p z => (hends p z).1) ▸ hs 0 (by simp)
  have key := h.relinkClass_family hsm hs hout'
  rw [funext₂ fun p z => (hends p z).1, funext₂ fun p z => (hends p z).2, h.relinkClass_eq h₀,
    h.relinkClass_eq isStrands_nil] at key
  have eL : h.relinkLink h₀ = L := by
    obtain ⟨circle, arc, hL⟩ := L
    simp only [SeesBraidIn.relinkLink, SeesBraidIn.relink_self]
  refine .trans _ _ _ (eL ▸ isIsotopic_of_type_eq key) ?_
  exact h.isIsotopic_relinkLink_nil hin' hag isStrands_nil

namespace Layer

/-- The depths of upper layers, a gap and lower layers: one of the two blocks moves at a time. -/
lemma gap_cases (pre post : List (Layer m)) {d u : ℝ} (hd : 0 ≤ d) :
    (∀ p, x pre p u + (x post (bottom pre p) (u - pre.length - d) - ((bottom pre p : ℝ) + 1)) =
        x pre p u ∧
      y pre p u + y post (bottom pre p) (u - pre.length - d) = y pre p u) ∨
    ∀ p, x pre p u + (x post (bottom pre p) (u - pre.length - d) - ((bottom pre p : ℝ) + 1)) =
        x post (bottom pre p) (u - pre.length - d) ∧
      y pre p u + y post (bottom pre p) (u - pre.length - d) =
        y post (bottom pre p) (u - pre.length - d) := by
  rcases le_or_gt u ((pre.length : ℝ) + d) with h | h
  · exact Or.inl fun p => by
      simp [x_above post _ (show u - pre.length - d ≤ 0 by linarith),
        y_above post _ (show u - pre.length - d ≤ 0 by linarith)]
  · exact Or.inr fun p => by
      simp [x_below pre p (show (pre.length : ℝ) ≤ u by linarith),
        y_below pre p (show (pre.length : ℝ) ≤ u by linarith)]

end Layer

namespace SeesBraidIn

variable (h : SeesBraidIn e w L)

include h

/-- Blank layers between other layers do not change the class. -/
theorem relinkClass_blank {pre post : List (Layer m)} (hpre : IsSigned pre) (hpost : IsSigned post)
    (hb : bottom post * bottom pre = 1) (k : ℕ) :
    h.relinkClass (Layer.strands (pre ++ List.replicate k none ++ post)) =
      h.relinkClass (Layer.strands (pre ++ post)) := by
  set ℓ : ℝ := (pre.length : ℝ) + post.length with hℓ
  set d : ℝ → ℝ := fun s => smoothTransition s * k with hd
  set X : ℝ → Fin m → ℝ → ℝ := fun s p u =>
    x pre p u + (x post (bottom pre p) (u - pre.length - d s) - ((bottom pre p : ℝ) + 1)) with hX
  set Y : ℝ → Fin m → ℝ → ℝ := fun s p u =>
    y pre p u + y post (bottom pre p) (u - pre.length - d s) with hY
  set P : ℝ → Fin m → ℝ → V := fun s => Layer.graph 1
    (fun p t => X s p ((ℓ + d s) * t)) fun p t => Y s p ((ℓ + d s) * t) with hP
  have h0 : P 0 = Layer.strands (pre ++ post) := by
    funext p z
    simp [hP, hX, hY, hd, Layer.strands, Layer.graph, hℓ, x_append, y_append]
  have h1 : P 1 = Layer.strands (pre ++ List.replicate k none ++ post) := by
    funext p z
    simp only [hP, hX, hY, hd, Layer.strands, Layer.graph, hℓ, List.append_assoc, x_append,
      y_append, x_replicate, y_replicate, bottom_replicate, Equiv.Perm.one_apply,
      List.length_append, List.length_replicate, Nat.cast_add, smoothTransition.one, one_mul]
    ring_nf
  have hd0 : ∀ s, 0 ≤ d s := fun s => mul_nonneg (smoothTransition.nonneg s) (Nat.cast_nonneg k)
  have hstraight : ∀ s p, ∀ t ∉ Ioo (0 : ℝ) 1,
      X s p ((ℓ + d s) * t) = (p : ℝ) + 1 ∧ Y s p ((ℓ + d s) * t) = 0 := by
    intro s p t ht
    have hp₀ : (0 : ℝ) ≤ pre.length := Nat.cast_nonneg _
    have hp₁ : (0 : ℝ) ≤ post.length := Nat.cast_nonneg _
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · have h₁ : (ℓ + d s) * t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hd0 s]) ht
      simp [hX, hY, x_above pre p h₁, y_above pre p h₁,
        x_above post _ (show (ℓ + d s) * t - pre.length - d s ≤ 0 by linarith [hd0 s]),
        y_above post _ (show (ℓ + d s) * t - pre.length - d s ≤ 0 by linarith [hd0 s])]
    · have h₁ : ℓ + d s ≤ (ℓ + d s) * t := le_mul_of_one_le_right (by linarith [hd0 s]) ht
      have hq : bottom post (bottom pre p) = p := by rw [← Equiv.Perm.mul_apply, hb]; rfl
      simp [hX, hY, x_below pre p (show (pre.length : ℝ) ≤ (ℓ + d s) * t by linarith [hd0 s]),
        y_below pre p (show (pre.length : ℝ) ≤ (ℓ + d s) * t by linarith [hd0 s]),
        x_below post _ (show (post.length : ℝ) ≤ (ℓ + d s) * t - pre.length - d s by linarith),
        y_below post _ (show (post.length : ℝ) ≤ (ℓ + d s) * t - pre.length - d s by linarith), hq]
      ring
  have hds : ContDiff ℝ ∞ fun q : ℝ × ℝ => d q.1 :=
    (smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const
  have hcd : ∀ p, ContDiff ℝ ∞ (fun q : ℝ × ℝ => X q.1 p ((ℓ + d q.1) * q.2)) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => Y q.1 p ((ℓ + d q.1) * q.2)) := fun p => by
    have harg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ℓ + d q.1) * q.2 :=
      (contDiff_const.add hds).mul contDiff_snd
    have harg' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ℓ + d q.1) * q.2 - pre.length - d q.1 :=
      (harg.sub contDiff_const).sub hds
    exact ⟨((contDiff_x pre p).comp harg).add
        (((contDiff_x post _).comp harg').sub contDiff_const),
      ((contDiff_y pre p).comp harg).add ((contDiff_y post _).comp harg')⟩
  have hsm : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 p q.2 := fun p => by
    have harg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 1 * (1 - q.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_snd))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [hP, Layer.graph]
    · simpa [Function.comp_def] using (hcd p).1.comp harg
    · simpa [Function.comp_def] using (hcd p).2.comp harg
    · exact contDiff_snd
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s) := fun s _ => by
    refine isStrands_graph zero_le_one
      (fun p => (hcd p).1.comp (contDiff_const.prodMk contDiff_id))
      (fun p => (hcd p).2.comp (contDiff_const.prodMk contDiff_id)) (hstraight s) (fun p t => ?_)
      fun p q t hx hy => ?_
    · rcases gap_cases pre post (u := (ℓ + d s) * t) (hd0 s) with h' | h' <;>
        simp only [hX, hY, (h' p).1, (h' p).2]
      · obtain ⟨hx, hy⟩ := bounds pre (fun l hl => (hpre l hl).le) p ((ℓ + d s) * t)
        exact ⟨hx, hy.trans (by norm_num)⟩
      · obtain ⟨hx, hy⟩ := bounds post (fun l hl => (hpost l hl).le) (bottom pre p)
          ((ℓ + d s) * t - pre.length - d s)
        exact ⟨hx, hy.trans (by norm_num)⟩
    · rcases gap_cases pre post (u := (ℓ + d s) * t) (hd0 s) with h' | h' <;>
        simp only [hX, hY, (h' p).1, (h' p).2, (h' q).1, (h' q).2] at hx hy
      · exact injective_of_coeff_ne_zero pre (fun l hl e => by simpa [e] using hpre l hl) hx hy
      · exact (bottom pre).injective
          (injective_of_coeff_ne_zero post (fun l hl e => by simpa [e] using hpost l hl) hx hy)
  rw [← h0, ← h1]
  exact (h.relinkClass_family hsm hs fun s p z hz => graph_straight zero_le_one (hstraight s) p hz)
    |>.symm

variable (hpos : Skein.IsPositiveEmbedding o e)

include hpos

/-- A braid whose strands keep one order in depth may be left out between other layers. -/
theorem relinkClass_frontOrdered {v : BraidWord m} {r : Fin m → ℤ} (hr : Injective r)
    (hv : FrontOrdered v r) (hp : BraidGroup.toPerm (BraidGroup.ofWord v) = 1)
    {pre post : List (Layer m)} (hpre : IsSigned pre) (hpost : IsSigned post)
    (hb : bottom post * bottom pre = 1) :
    h.relinkClass (Layer.strands (pre ++ Layer.ofWord v ++ post)) =
      h.relinkClass (Layer.strands (pre ++ post)) := by
  rcases eq_or_ne v [] with rfl | hne
  · simp [Layer.ofWord]
  have hwv : widen le_rfl v = Layer.ofWord v := by simp [widen]
  have hvb : bottom (Layer.ofWord v) = 1 := by rw [bottom_ofWord, hp, inv_one]
  have h₁ : IsStrands (Layer.strands (pre ++ widen le_rfl v ++ post)) :=
    isStrands_strands _ (by simp [bottom_append, hwv, hvb, hb])
      (show IsSigned _ from (hpre.append (isSigned_ofWord _)).append hpost)
  have h₀ : IsStrands (Layer.strands (pre ++ List.replicate v.length none ++ post)) :=
    isStrands_strands _ (by simp [bottom_append, bottom_replicate, hb])
      (show IsSigned _ from (hpre.append (isSigned_replicate _)).append hpost)
  rw [← h.relinkClass_blank hpre hpost hb v.length, ← hwv, h.relinkClass_eq h₁,
    h.relinkClass_eq h₀]
  exact Quot.eqvGen_sound (.rel _ _
    (isIsotopic_of_frontOrdered hr hv hp (h.replacesBraid_block hpos le_rfl hp hne pre post h₁ h₀)))

/-- Two words for one braid between the same layers give one class. -/
theorem relinkClass_congr {v v' : BraidWord m}
    (hvv' : BraidGroup.ofWord v = BraidGroup.ofWord v') {pre post : List (Layer m)}
    (hpre : IsSigned pre) (hpost : IsSigned post)
    (hb : bottom (pre ++ Layer.ofWord v ++ post) = 1) :
    h.relinkClass (Layer.strands (pre ++ Layer.ofWord v ++ post)) =
      h.relinkClass (Layer.strands (pre ++ Layer.ofWord v' ++ post)) := by
  classical
  let R : BraidWord m → BraidWord m → Prop := fun v v' =>
    bottom (Layer.ofWord v) = bottom (Layer.ofWord v') ∧ ∀ pre post : List (Layer m),
      IsSigned pre → IsSigned post → bottom (pre ++ Layer.ofWord v ++ post) = 1 →
        h.relinkClass (Layer.strands (pre ++ Layer.ofWord v ++ post)) =
          h.relinkClass (Layer.strands (pre ++ Layer.ofWord v' ++ post))
  have hofW : ∀ u v : BraidWord m,
      Layer.ofWord (u ++ v : BraidWord m) = Layer.ofWord u ++ Layer.ofWord v := fun u v =>
    List.map_append
  have hrefl : ∀ v, R v v := fun v => ⟨rfl, fun _ _ _ _ _ => rfl⟩
  have hsymm : ∀ {v v'}, R v v' → R v' v := fun hR => ⟨hR.1.symm, fun pre post h₁ h₂ h₃ =>
    (hR.2 pre post h₁ h₂ (by simpa [bottom_append, hR.1] using h₃)).symm⟩
  have htrans : ∀ {u v v'}, R u v → R v v' → R u v' := fun h₁ h₂ => ⟨h₁.1.trans h₂.1,
    fun pre post hp hq hb => (h₁.2 pre post hp hq hb).trans
      (h₂.2 pre post hp hq (by simpa [bottom_append, h₁.1] using hb))⟩
  have hcongr : ∀ {v v'} (a b : BraidWord m), R v v' → R (a ++ v ++ b) (a ++ v' ++ b) := by
    intro v v' a b hR
    refine ⟨by simp [hofW, bottom_append, hR.1], fun pre post hp hq hb => ?_⟩
    have := hR.2 (pre ++ Layer.ofWord a) (Layer.ofWord b ++ post)
      (hp.append (isSigned_ofWord a)) ((isSigned_ofWord b).append hq)
      (by simpa [hofW, List.append_assoc] using hb)
    simpa [hofW, List.append_assoc] using this
  have hord : ∀ (v : BraidWord m) (r : Fin m → ℤ), Injective r → FrontOrdered v r →
      BraidGroup.toPerm (BraidGroup.ofWord v) = 1 → R v [] := by
    intro v r hr hv hp
    have hvb : bottom (Layer.ofWord v) = 1 := by rw [bottom_ofWord, hp, inv_one]
    refine ⟨by rw [hvb]; simp [Layer.ofWord, bottom], fun pre post h₁ h₂ hb => ?_⟩
    rw [show Layer.ofWord ([] : BraidWord m) = [] from rfl, List.append_nil]
    exact h.relinkClass_frontOrdered hpos hr hv hp h₁ h₂
      (by simpa [bottom_append, hvb] using hb)
  have hneg : Injective fun p : Fin m => -(p : ℤ) := fun p q e => by
    simpa [Fin.val_inj] using e
  have hcancel : ∀ i b, R [(i, b), (i, !b)] [] := fun i b => by
    refine hord _ (fun p => (if b then -1 else 1) * (p : ℤ))
      (fun p q e => by cases b <;> simpa [Fin.val_inj] using e)
      (by cases b <;> simp [FrontOrdered, BraidGroup.left, BraidGroup.right]) ?_
    cases b <;> simp [BraidGroup.ofWord]
  have hcan : ∀ (u v : BraidWord m) i b, R (u ++ v) (u ++ [(i, b), (i, !b)] ++ v) :=
    fun u v i b => hsymm (by simpa using hcongr u v (hcancel i b))
  have hfar : ∀ i j : Fin (m - 1), (i : ℕ) + 2 ≤ j →
      R [(i, true), (j, true)] [(j, true), (i, true)] := by
    intro i j hij
    have hne : BraidGroup.left i ≠ BraidGroup.left j ∧ BraidGroup.left i ≠ BraidGroup.right j ∧
        BraidGroup.right i ≠ BraidGroup.left j ∧ BraidGroup.right i ≠ BraidGroup.right j := by
      simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hne
    have hrel : R [(i, true), (j, true), (i, false), (j, false)] [] := by
      refine hord _ (fun p => if (p : ℕ) ≤ i + 1 then -(p : ℤ) else 3 * m - (p : ℤ))
        (fun p q e => Fin.ext ?_) ?_ ?_
      · have := p.isLt
        have := q.isLt
        simp at e
        split_ifs at e <;> omega
      · simp [FrontOrdered, Equiv.swap_apply_of_ne_of_ne, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm,
          h₄, h₄.symm]
        simp [BraidGroup.left, BraidGroup.right]
        split_ifs <;> omega
      · have := congrArg BraidGroup.toPerm (BraidGroup.σ_comm hij)
        simp only [map_mul, BraidGroup.toPerm_σ] at this
        simp [BraidGroup.ofWord, ← mul_assoc]
        rw [this]
        simp [mul_assoc]
    have e₁ := hcan [(i, true), (j, true)] [] i false
    have e₂ := hcan [(i, true), (j, true), (i, false)] [(i, true)] j false
    have e₃ := hcongr [] [(j, true), (i, true)] hrel
    simpa using htrans e₁ (htrans (by simpa using e₂) (by simpa using e₃))
  have hbraid : ∀ i j : Fin (m - 1), (j : ℕ) = i + 1 →
      R [(i, true), (j, true), (i, true)] [(j, true), (i, true), (j, true)] := by
    intro i j hij
    have hj : BraidGroup.left j = BraidGroup.right i :=
      Fin.ext (by simp [BraidGroup.left, BraidGroup.right, hij])
    obtain ⟨h₁, h₂, h₃⟩ : BraidGroup.left i ≠ BraidGroup.right i ∧
        BraidGroup.right i ≠ BraidGroup.right j ∧ BraidGroup.left i ≠ BraidGroup.right j := by
      simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega
    have hrel : R [(i, true), (j, true), (i, true), (j, false), (i, false), (j, false)] [] := by
      refine hord _ _ hneg ?_ ?_
      · simp [FrontOrdered, hj, Equiv.swap_apply_of_ne_of_ne, h₁, h₂.symm, h₃, h₃.symm]
        simp [BraidGroup.left, BraidGroup.right, hij]
      · have := congrArg BraidGroup.toPerm (BraidGroup.σ_braid hij.symm)
        simp only [map_mul, BraidGroup.toPerm_σ] at this
        simp [BraidGroup.ofWord, ← mul_assoc]
        rw [this]
        simp [mul_assoc]
    have e₁ := hcan [(i, true), (j, true), (i, true)] [] j false
    have e₂ := hcan [(i, true), (j, true), (i, true), (j, false)] [(j, true)] i false
    have e₃ := hcan [(i, true), (j, true), (i, true), (j, false), (i, false)]
      [(i, true), (j, true)] j false
    have e₄ := hcongr [] [(j, true), (i, true), (j, true)] hrel
    simpa using htrans e₁ (htrans (by simpa using e₂)
      (htrans (by simpa using e₃) (by simpa using e₄)))
  -- the braid group acts on the words up to this relation
  let S : Setoid (BraidWord m) := ⟨R, hrefl, hsymm, htrans⟩
  let pre' : Fin (m - 1) × Bool → Quotient S → Quotient S := fun l =>
    Quotient.map (fun v => l :: v) fun v v' hR => show R _ _ by simpa using hcongr [l] [] hR
  have hinv : ∀ i b q, pre' (i, b) (pre' (i, !b) q) = q := fun i b q => by
    induction q using Quotient.inductionOn with
    | h v => exact Quotient.sound (show R _ _ by simpa using hcongr [] v (hcancel i b))
  let gen : Fin (m - 1) → Equiv.Perm (Quotient S) := fun i =>
    ⟨pre' (i, true), pre' (i, false), hinv i false, hinv i true⟩
  let φ : BraidGroup m →* Equiv.Perm (Quotient S) := BraidGroup.lift gen
    (fun i j hij => Equiv.ext fun q => Quotient.inductionOn q fun v =>
      Quotient.sound (show R _ _ by simpa using hcongr [] v (hfar i j hij)))
    (fun i j hij => Equiv.ext fun q => Quotient.inductionOn q fun v =>
      Quotient.sound (show R _ _ by simpa using hcongr [] v (hbraid i j hij.symm)))
  have heval : ∀ v, φ (BraidGroup.ofWord v) (Quotient.mk S []) = Quotient.mk S v := by
    intro v
    induction v with
    | nil => simp [BraidGroup.ofWord]
    | cons l v ih =>
      obtain ⟨i, b⟩ := l
      cases b <;> simp [φ, gen, pre', ← Equiv.Perm.inv_def] at ih ⊢ <;> rw [ih] <;> rfl
  exact (Quotient.exact ((heval v).symm.trans (by rw [hvv', heval]))).2 pre post hpre hpost hb

end SeesBraidIn

end Canon.BraidWord
