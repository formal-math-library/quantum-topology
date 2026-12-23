/-
Colours of the faces of A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.WebValue
import Canon.Lemmas.Skein.Spider.Drawing.Rows
import Mathlib.Data.ZMod.Basic

/-!
# Colours of the faces of A2 webs

The states of the state sum of an A2 web are its edge colourings with three colours. They are the
differences of colourings of the faces by the four elements of `ZMod 2 × ZMod 2`. A non-elliptic web
is determined by the states at its ends, hence by its drawing.

## Main results

* `Skein.A2.eq_of_image_drawing`: non-elliptic webs whose drawings are carried onto each other by a
  homeomorphism are isotopic.
-/

namespace Skein

open PlanarWebSignature PresentedBicategory

namespace A2Layers

open Finsupp

/-- The step from one region to the next across a strand with an end in a given state. -/
def crossing (e : End) : ZMod 2 × ZMod 2 :=
  match if e.1 then e.2 else e.2.rev with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

/-- The steps across the ends number `0` to `i - 1`. -/
def gapSum (π : List End) (i : ℕ) : ZMod 2 × ZMod 2 :=
  ((π.take i).map crossing).sum

/-- The regions on the two sides of a strand are different. -/
theorem crossing_ne_zero (e : End) : crossing e ≠ 0 := by
  revert e; decide

/-- A state is determined by its direction and its step. -/
theorem crossing_inj {x : Bool} {i j : Fin 3} (h : crossing (x, i) = crossing (x, j)) : i = j := by
  revert x i j; decide

/-- Every step is that of a state. -/
theorem exists_crossing (x : Bool) {a : ZMod 2 × ZMod 2} (h : a ≠ 0) :
    ∃ i, crossing (x, i) = a := by
  revert x a; decide

/-- A finite sum of natural numbers is not zero when a summand is not. -/
theorem mem_support_sum_iff {ι : Type*} [Fintype ι] {f : ι → List End →₀ ℕ} {τ : List End} :
    τ ∈ (∑ i, f i).support ↔ ∃ i, τ ∈ (f i).support := by
  simp [mem_support_iff, finsetSum_apply, Finset.sum_eq_zero_iff]

/-- The states of a piece are those with its letters and the same total step below and above. -/
theorem mem_support_loc_iff {k : Kind} {σ τ : List End} :
    τ ∈ (loc unitWeights k σ).support ↔ letters σ = k.dom ∧ letters τ = k.cod ∧
      (σ.map crossing).sum = (τ.map crossing).sum := by
  classical
  suffices H : letters σ = k.dom → letters τ = k.cod → (τ ∈ (loc unitWeights k σ).support ↔
      (σ.map crossing).sum = (τ.map crossing).sum) from
    ⟨fun h => have h' := letters_of_mem_support_loc _ h
      ⟨h'.1, h'.2.1, (H h'.1 h'.2.1).1 h⟩, fun ⟨h₁, h₂, h₃⟩ => (H h₁ h₂).2 h₃⟩
  intro h₁ h₂
  cases k with
  | cup x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using h₁
    obtain ⟨⟨y, i⟩, ⟨z, j⟩, rfl⟩ :=
      List.length_eq_two.1 (by simpa [Kind.cod] using congrArg List.length h₂)
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = !x := by simpa [Kind.cod] using h₂
    rw [loc, mem_support_sum_iff]
    simp only [mem_support_single, unitWeights, ne_eq, one_ne_zero, not_false_eq_true, and_true]
    clear h₁ h₂
    revert y i j; decide
  | cap x =>
    obtain rfl : τ = [] := by simpa [Kind.cod] using h₂
    obtain ⟨⟨y, i⟩, ⟨z, j⟩, rfl⟩ :=
      List.length_eq_two.1 (by simpa [Kind.dom] using congrArg List.length h₁)
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = !x := by simpa [Kind.dom] using h₁
    have : [] ∈ (loc unitWeights (.cap y) [(y, i), (!y, j)]).support ↔ j = i.rev := by
      simp only [loc, true_and]
      split_ifs with h <;> simp [h, unitWeights]
    rw [this]
    clear h₁ h₂ this
    revert y i j; decide
  | vert x =>
    obtain rfl : σ = [] := by simpa [Kind.dom] using h₁
    obtain ⟨⟨y, i⟩, ⟨z, j⟩, ⟨w, l⟩, rfl⟩ :=
      List.length_eq_three.1 (by simpa [Kind.cod] using congrArg List.length h₂)
    obtain ⟨rfl, rfl, rfl⟩ : y = x ∧ z = x ∧ w = x := by simpa [Kind.cod] using h₂
    have : [(w, i), (w, j), (w, l)] ∈ (loc unitWeights (.vert w) []).support ↔
        i ≠ j ∧ j ≠ l ∧ i ≠ l := by
      simp only [loc, mem_support_sum_iff, mem_support_single]
      simp [unitWeights]
    rw [this]
    clear h₁ h₂ this
    revert w i j l; decide

/-- The steps across the first ends. -/
theorem gapSum_append_left {a b : List End} {i : ℕ} (h : i ≤ a.length) :
    gapSum (a ++ b) i = gapSum a i := by
  rw [gapSum, gapSum, List.take_append_of_le_length h]

/-- The steps across the last ends. -/
theorem gapSum_append_right (a b : List End) (i : ℕ) :
    gapSum (a ++ b) (a.length + i) = gapSum a a.length + gapSum b i := by
  simp [gapSum, List.take_append, List.take_of_length_le]

/-- The steps across all ends. -/
theorem gapSum_length (a : List End) : gapSum a a.length = (a.map crossing).sum := by
  rw [gapSum, List.take_length]

/-- No step. -/
@[simp] theorem gapSum_zero (a : List End) : gapSum a 0 = 0 := by
  simp [gapSum]

/-- One step more. -/
theorem gapSum_cons_succ (e : End) (a : List End) (i : ℕ) :
    gapSum (e :: a) (i + 1) = crossing e + gapSum a i := by
  simp [gapSum]

/-- Regions on the two sides of a strand are different. -/
theorem gapSum_succ_ne {a : List End} {i : ℕ} (h : i < a.length) :
    gapSum a i ≠ gapSum a (i + 1) := by
  induction a generalizing i with
  | nil => simp at h
  | cons e a ih =>
    obtain _ | i := i
    · simpa [gapSum] using (crossing_ne_zero e).symm
    · rw [gapSum_cons_succ, gapSum_cons_succ]
      exact fun h' => ih (by simpa using h) (add_left_cancel h')

/-- Letters and regions determine the states. -/
theorem eq_of_gapSum {a b : List End} (hl : letters a = letters b)
    (h : ∀ i ≤ a.length, gapSum a i = gapSum b i) : a = b := by
  induction a generalizing b with
  | nil => exact (List.map_eq_nil_iff.1 hl.symm).symm
  | cons e a ih =>
    obtain _ | ⟨f, b⟩ := b
    · simp at hl
    obtain ⟨x, i⟩ := e
    obtain ⟨y, j⟩ := f
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain rfl : x = y := hl.1
    have h₁ := h 1 (by simp)
    rw [gapSum_cons_succ, gapSum_cons_succ, gapSum_zero, gapSum_zero, add_zero, add_zero] at h₁
    obtain rfl := crossing_inj h₁
    refine congrArg _ (ih hl.2 fun k hk => ?_)
    have h₂ := h (k + 1) (by simpa using hk)
    rw [gapSum_cons_succ, gapSum_cons_succ] at h₂
    exact add_left_cancel h₂

/-- Different neighbouring regions come from states. -/
theorem exists_gapSum {w : List Bool} {γ : ℕ → ZMod 2 × ZMod 2}
    (h : ∀ i < w.length, γ i ≠ γ (i + 1)) :
    ∃ π : List End, letters π = w ∧ ∀ i ≤ w.length, γ i = γ 0 + gapSum π i := by
  induction w generalizing γ with
  | nil => exact ⟨[], rfl, fun i hi => by obtain rfl := Nat.le_zero.1 hi; simp⟩
  | cons x w ih =>
    obtain ⟨π, rfl, hπ⟩ := ih (γ := fun i => γ (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    obtain ⟨j, hj⟩ := exists_crossing x (sub_ne_zero.2 (h 0 (by simp)).symm)
    refine ⟨(x, j) :: π, rfl, fun i hi => ?_⟩
    obtain _ | i := i
    · simp
    · rw [gapSum_cons_succ, hj, ← add_assoc, add_sub_cancel]
      exact hπ i (by simpa using hi)

/-- The colours of the gaps are the states of the state sum. -/
theorem isRow_iff_exists {s : List A2.signature.Colour} {d : List A2.signature.Layer}
    (hd : A2.signature.IsWeb [] s d) {γ : ℕ → ZMod 2 × ZMod 2} :
    (numbers ⟨d, hd⟩).IsRow γ ↔ ∃ π ∈ (amp unitWeights (strip d) (single [] 1)).support,
      ∀ i, γ i = γ 0 + gapSum π i := by
  classical
  induction d using List.reverseRecOn generalizing s γ with
  | nil =>
    simp [isRow_nil_iff, strip, gapSum]
  | append_singleton d x ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨m, hd', hx⟩ := A2.exists_isWeb_of_append hd
    obtain ⟨-, -, rfl, rfl⟩ := isDiag_cons_iff.1 hx
    simp only at hd'
    have hsup {π' : List End} :
        π' ∈ (amp unitWeights (strip (d ++ [(l, p, r)])) (single [] 1)).support ↔
          ∃ u n n' v, letters u = ups l ∧ letters v = ups r ∧ letters n = ups p.dom ∧
            letters n' = ups p.cod ∧ (n.map crossing).sum = (n'.map crossing).sum ∧
            u ++ n ++ v ∈ (amp unitWeights (strip d) (single [] 1)).support ∧
            π' = u ++ n' ++ v := by
      rw [strip_append, amp_append]
      have hstep {u n v : List End} (hu : letters u = ups l) (hn : letters n = ups p.dom) :
          amp unitWeights (strip [(l, p, r)]) (single (u ++ n ++ v) 1) =
            (loc unitWeights (stripPiece p) n).mapDomain fun n' => u ++ n' ++ v := by
        have hul : l.length = u.length := by simpa using (congrArg List.length hu).symm
        rw [← stepAt_append unitWeights u v (by
          rw [dom_stripPiece]; simpa using congrArg List.length hn), ← hul]
        exact (amp_cons_single _ _ _ _ _).trans (one_smul _ _)
      constructor
      · intro h
        obtain ⟨π, hπ, h⟩ := exists_of_mem_support_amp _ h
        have hl : letters π = ups l ++ ups p.dom ++ ups r := by
          have h₁ := letters_of_mem_support _ hπ
          have h₂ := exec_strip hd'
          simpa using Option.some.inj (h₁.symm.trans h₂)
        obtain ⟨u, n, v, rfl, hu, hn, hv⟩ := exists_of_letters_eq hl
        rw [hstep hu hn, mapDomain_support_of_injective (ctx_injective u v), Finset.mem_image] at h
        obtain ⟨n', hn', rfl⟩ := h
        obtain ⟨-, h₁, h₂⟩ := mem_support_loc_iff.1 hn'
        exact ⟨u, n, n', v, hu, hv, hn, h₁.trans (cod_stripPiece p), h₂, hπ, rfl⟩
      · rintro ⟨u, n, n', v, hu, hv, hn, hn', hs, hπ, rfl⟩
        refine mem_support_amp hπ ?_
        rw [hstep hu hn, mapDomain_support_of_injective (ctx_injective u v), Finset.mem_image]
        exact ⟨n', mem_support_loc_iff.2 ⟨hn.trans (dom_stripPiece p).symm,
          hn'.trans (cod_stripPiece p).symm, hs⟩, rfl⟩
    rw [isRow_concat_iff hd hd']
    constructor
    · rintro ⟨γ', h, ⟨h₁, h₂⟩, h₃⟩
      obtain ⟨π, hπ, h⟩ := (ih hd').1 h
      have hl : letters π = ups l ++ ups p.dom ++ ups r := by
        have e₁ := letters_of_mem_support _ hπ
        have e₂ := exec_strip hd'
        simpa using Option.some.inj (e₁.symm.trans e₂)
      obtain ⟨u, n, v, rfl, hu, hn, hv⟩ := exists_of_letters_eq hl
      obtain ⟨π', hl', hπ'⟩ := exists_gapSum (w := ups l ++ ups p.cod ++ ups r) (γ := γ)
        fun i hi => h₃ i (by simpa [add_assoc] using hi)
      obtain ⟨u', n', v', rfl, hu', hn', hv'⟩ := exists_of_letters_eq hl'
      have hul : u.length = l.length := by simpa using congrArg List.length hu
      have hnl : n.length = p.dom.length := by simpa using congrArg List.length hn
      have hvl : v.length = r.length := by simpa using congrArg List.length hv
      have hul' : u'.length = l.length := by simpa using congrArg List.length hu'
      have hnl' : n'.length = p.cod.length := by simpa using congrArg List.length hn'
      have hvl' : v'.length = r.length := by simpa using congrArg List.length hv'
      have h0 : γ 0 = γ' 0 := h₁ 0 (Nat.zero_le _)
      obtain rfl : u' = u := eq_of_gapSum (hu'.trans hu.symm) fun i hi => by
        have e₁ := hπ' i (by simp; omega)
        have e₂ := h i
        rw [List.append_assoc, gapSum_append_left hi] at e₁
        rw [List.append_assoc, gapSum_append_left (by omega), ← h₁ i (by simp; omega), ← h0,
          e₁] at e₂
        exact add_left_cancel e₂
      have key : ∀ j, γ (l.length + j + p.cod.length) =
          γ 0 + (gapSum (u' ++ n) (u' ++ n).length + gapSum v j) := fun j => by
        rw [h₂ _ (Nat.le_add_right _ _), h, h0, ← gapSum_append_right]
        congr 2
        simp [hul, hnl]
        omega
      have key' : ∀ j ≤ r.length, γ (l.length + j + p.cod.length) =
          γ 0 + (gapSum (u' ++ n') (u' ++ n').length + gapSum v' j) := fun j hj => by
        rw [hπ' _ (by simp; omega), ← gapSum_append_right]
        congr 2
        simp [hul, hnl']
        omega
      have hs : gapSum (u' ++ n) (u' ++ n).length = gapSum (u' ++ n') (u' ++ n').length := by
        simpa using (key 0).symm.trans (key' 0 (Nat.zero_le _))
      obtain rfl : v' = v := eq_of_gapSum (hv'.trans hv.symm) fun j hj => by
        have := (key j).symm.trans (key' j (by omega))
        rw [hs] at this
        exact (add_left_cancel (add_left_cancel this)).symm
      have hs' : (n.map crossing).sum = (n'.map crossing).sum := by
        rw [gapSum_length, gapSum_length] at hs
        simpa using hs
      refine ⟨u' ++ n' ++ v', hsup.2 ⟨u', n, n', v', hu', hv', hn, hn', hs', hπ, rfl⟩, fun i => ?_⟩
      rcases le_total i (l.length + p.cod.length + r.length) with hi | hi
      · exact hπ' i (by simpa [add_assoc] using hi)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show l.length + p.cod.length + r.length + j =
          l.length + (r.length + j) + p.cod.length by omega, key, hs, ← gapSum_append_right]
        congr 2
        simp [hul, hnl']
        omega
    · rintro ⟨π', hπ', h⟩
      obtain ⟨u, n, n', v, hu, hv, hn, hn', hnn, hπ, rfl⟩ := hsup.1 hπ'
      have hul : u.length = l.length := by simpa using congrArg List.length hu
      have hnl : n.length = p.dom.length := by simpa using congrArg List.length hn
      have hnl' : n'.length = p.cod.length := by simpa using congrArg List.length hn'
      have hvl : v.length = r.length := by simpa using congrArg List.length hv
      refine ⟨fun i => γ 0 + gapSum (u ++ n ++ v) i, (ih hd').2 ⟨_, hπ, by simp⟩, ⟨fun i hi => ?_,
        fun i hi => ?_⟩, fun i hi => ?_⟩
      · beta_reduce
        rw [h, List.append_assoc, List.append_assoc, gapSum_append_left (hi.trans hul.ge),
          gapSum_append_left (hi.trans hul.ge)]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        have e₁ : l.length + j + p.cod.length = (u ++ n').length + j := by simp [hul, hnl']; omega
        have e₂ : l.length + j + p.dom.length = (u ++ n).length + j := by simp [hul, hnl]; omega
        simp only [e₁, e₂]
        rw [h, gapSum_append_right, gapSum_append_right, gapSum_length, gapSum_length,
          List.map_append, List.map_append, List.sum_append, List.sum_append, hnn]
      · rw [h, h (i + 1)]
        exact fun e =>
          gapSum_succ_ne (by simpa [hul, hnl', hvl, add_assoc] using hi) (add_left_cancel e)

/-- A non-elliptic web is determined by the colours of the gaps between its ends. -/
theorem eq_of_isRow_iff {s : List A2.signature.Colour} {d d' : A2.signature.Web [] s}
    (hd : A2.IsNonElliptic (.mk _ d)) (hd' : A2.IsNonElliptic (.mk _ d'))
    (h : ∀ γ : ℕ → ZMod 2 × ZMod 2, (numbers d).IsRow γ ↔ (numbers d').IsRow γ) :
    (Quot.mk _ d : A2.signature.WebClass [] s) = Quot.mk _ d' := by
  have key : ∀ {d d' : A2.signature.Web [] s},
      (∀ γ : ℕ → ZMod 2 × ZMod 2, (numbers d).IsRow γ → (numbers d').IsRow γ) →
      (amp unitWeights (strip d.1) (single [] 1)).support ⊆
        (amp unitWeights (strip d'.1) (single [] 1)).support := fun {d d'} h π hπ => by
    obtain ⟨π', hπ', e⟩ := (isRow_iff_exists d'.2).1 (h (gapSum π) ((isRow_iff_exists d.2).2
      ⟨π, hπ, fun i => by rw [gapSum_zero, zero_add]⟩))
    have hl : letters π = letters π' := by
      have h₁ := (letters_of_mem_support _ hπ).symm.trans (exec_strip d.2)
      have h₂ := (letters_of_mem_support _ hπ').symm.trans (exec_strip d'.2)
      exact Option.some.inj (h₁.trans h₂.symm)
    rwa [eq_of_gapSum hl fun i _ => by simpa using e i]
  obtain ⟨π, g, hg, hi⟩ := (isNonElliptic_iff d).1 hd
  obtain ⟨π', g', hg', hi'⟩ := (isNonElliptic_iff d').1 hd'
  have e : (amp unitWeights g (single [] 1)).support =
      (amp unitWeights g' (single [] 1)).support := by
    rw [← hi.amp_eq unitWeights (σ := []) rfl, ← hi'.amp_eq unitWeights (σ := []) rfl]
    exact (key fun γ => (h γ).1).antisymm (key fun γ => (h γ).2)
  have hl : letters π = letters π' := Option.some.inj (hg.exec_eq.symm.trans
    ((hi.exec_eq.symm.trans (exec_strip d.2)).trans
      ((exec_strip d'.2).symm.trans hi'.exec_eq |>.trans hg'.exec_eq)))
  obtain rfl := (hg.below_path unitWeights (e ▸ hg'.mem_support unitWeights)).antisymm hl
    (by simpa using hg'.below_path unitWeights (e ▸ hg.mem_support unitWeights))
  exact Quot.eqvGen_sound (isotopic_iff_iso.2 (hi.trans ((hg.iso hg').trans hi'.symm)))

/-- Every piece of an A2 web has ends. -/
theorem lower_add_upper_pos {s : List A2.signature.Colour} (d : A2.signature.Web [] s) :
    ∀ j < (numbers d).length, 0 < (numbers d).lower j + (numbers d).upper j := by
  intro j hj
  have hx : d.1[j]? = some d.1[j] := List.getElem?_eq_getElem hj
  simp only [numbers, hx, Option.elim_some]
  rcases d.1[j].2.1 with e | e | e <;> simp [Piece.dom, Piece.cod, A2.signature]

open Set Topology in
/-- **Non-elliptic webs in the plane.** Non-elliptic webs are isotopic when a homeomorphism of the
plane which is the identity on the upper half plane carries the drawing of one onto that of the
other. -/
theorem _root_.Skein.A2.eq_of_image_drawing {s : List A2.signature.Colour}
    {d d' : A2.signature.Web [] s} (hd : A2.IsNonElliptic (.mk _ d))
    (hd' : A2.IsNonElliptic (.mk _ d')) {h : ℂ ≃ₜ ℂ}
    (h₀ : ∀ z : ℂ, 0 ≤ z.im → h z = z) (hG : h '' drawing d.1 = drawing d'.1) :
    (Quot.mk _ d : A2.signature.WebClass [] s) = Quot.mk _ d' := by
  have key {d d' : A2.signature.Web [] s} {h : ℂ ≃ₜ ℂ} (h₀ : ∀ z : ℂ, 0 ≤ z.im → h z = z)
      (hG : h '' drawing d.1 = drawing d'.1) {γ : ℕ → ZMod 2 × ZMod 2} (hγ : (numbers d).IsRow γ) :
      (numbers d').IsRow γ := by
    rw [WebDrawing.Numbers.isRow_iff (lower_add_upper_pos _), ← drawing_eq] at hγ ⊢
    obtain ⟨c, hc, hne, hγ⟩ := hγ
    have hH {z : ℂ} (hz : z.im ≤ 0) : (h z).im ≤ 0 := by
      by_contra! hlt
      rw [h.injective (h₀ _ hlt.le)] at hlt
      exact hz.not_gt hlt
    have hH' {z : ℂ} (hz : (h z).im ≤ 0) : z.im ≤ 0 := by
      by_contra! hlt
      rw [h₀ z hlt.le] at hz
      exact hz.not_gt hlt
    have hG' {z : ℂ} : h z ∈ drawing d'.1 ↔ z ∈ drawing d.1 := by
      rw [← hG, h.injective.mem_set_image]
    refine ⟨c ∘ h.symm, fun F hF hF' p hp q hq => ?_, fun z hz U hU => ?_, fun i => ?_⟩
    · refine hc (h.symm '' F) ?_ (hF'.image _ h.symm.continuous.continuousOn) _ ⟨p, hp, rfl⟩ _
        ⟨q, hq, rfl⟩
      rintro _ ⟨w, hw, rfl⟩
      have := hF hw
      rw [← h.apply_symm_apply w] at this
      exact ⟨hH' this.1, fun h' => this.2 (hG'.2 h')⟩
    · rw [← hG] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨p, hp, q, hq, hpq⟩ := hne w hw _ (h.continuous.continuousAt.preimage_mem_nhds hU)
      exact ⟨h p, ⟨hp.1, hH hp.2.1, fun h' => hp.2.2 (hG'.1 h')⟩,
        h q, ⟨hq.1, hH hq.2.1, fun h' => hq.2.2 (hG'.1 h')⟩, by simpa using hpq⟩
    · rw [hγ, Function.comp_apply]
      congr 1
      rw [h.eq_symm_apply, h₀ _ (by simp)]
  refine eq_of_isRow_iff hd hd' fun γ => ⟨key h₀ hG, key (h := h.symm) (fun z hz => ?_) ?_⟩
  · rw [h.symm_apply_eq, h₀ z hz]
  · rw [← hG, ← image_comp]
    simp

end A2Layers

end Skein
