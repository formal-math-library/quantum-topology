import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledMoves
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Trees

/-!
# Boxes on downward strands of a labelled traced braid

On the labelled traced braid of a coloured diagram a box on downward strands is a braid multiplied
on from the left, and the slices above it only conjugate it and add straight strands. So words
joined by plain moves and by boxes of the Brunnian braid on downward lines have labelled traced
braids joined by labelled equivalence and by multiplication with conjugates of that braid, each
passing a strand of a given colour.

## Main definitions

* `Canon.TracedBraid.BoxStep`: multiplication with such a conjugate.

## Main results

* `Canon.TracedBraid.evalLabelled_braidSlices_down`: the traced braid of a box on downward strands.
* `Canon.TracedBraid.eqvGen_of_boxEquivalent`: the chain of a box equivalence.
* `Canon.TracedBraid.eqvGen_of_conj_mem_loopTerm`: the chain of a braid of trees with a root.
-/

noncomputable section

namespace Canon.TracedBraid

open BraidGroup SlicedTangle
open CodeValue (Word)

variable {κ : Type} {n m N : ℕ}

/-! ### Straight strands on the left -/

/-- A shift by one place is conjugation by a braid that takes each old place one place on. -/
private theorem exists_shift_one_eq_conj (hm : m ≤ N) (h : 1 + m ≤ N + 1) :
    ∃ c : BraidGroup (N + 1),
      (∀ x, shift 1 h x = c * inclusion (hm.trans N.le_succ) x * c⁻¹) ∧
        ∀ i < m, strandPerm (N + 1) c i = i + 1 := by
  refine ⟨(path (N + 1) 0 N)⁻¹, fun x => ?_, fun i hi => ?_⟩
  · have e := shift_eq_conj (h := show 1 + N ≤ N + 1 by omega) (inclusion hm x)
    have e₁ : shift 1 (show 1 + N ≤ N + 1 by omega) (inclusion hm x) = shift 1 h x :=
      DFunLike.congr_fun (f := (shift 1 (show 1 + N ≤ N + 1 by omega)).comp (inclusion hm))
        (BraidGroup.hom_ext fun k => by simp) x
    have e₂ : widen (inclusion hm x) = inclusion (hm.trans N.le_succ) x :=
      DFunLike.congr_fun (f := widen.comp (inclusion hm))
        (BraidGroup.hom_ext fun k => by simp [widen]) x
    rw [← e₁, e, e₂, inv_inv]
  · rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
      strandPerm_path (Nat.zero_le _) (Nat.lt_succ_self N)]
    rw [if_neg (Nat.succ_ne_zero i), if_pos (show 0 < i + 1 ∧ i + 1 ≤ N by omega),
      Nat.add_sub_cancel]

/-- Straight strands added before a braid give a conjugate of straight strands added after it, by
a braid that moves the places of the braid along. -/
theorem exists_shift_eq_conj_strandPerm : ∀ {d N : ℕ} (h : d + m ≤ N), ∃ c : BraidGroup N,
    (∀ x : BraidGroup m, shift d h x = c * inclusion (show m ≤ N by omega) x * c⁻¹) ∧
      ∀ i < m, strandPerm N c i = d + i
  | 0, N, h => ⟨1, fun x => by simp [shift_zero], fun i _ => by simp⟩
  | d + 1, 0, h => absurd h (by omega)
  | d + 1, N + 1, h => by
    obtain ⟨c, hc, hp⟩ := exists_shift_eq_conj_strandPerm (d := d) (N := N) (by omega)
    obtain ⟨a, ha, hq⟩ := exists_shift_one_eq_conj (m := m) (N := N) (by omega) (by omega)
    refine ⟨shift 1 (by omega) c * a, fun x => ?_, fun i hi => ?_⟩
    · have e : shift (d + 1) h x =
          shift 1 (show 1 + N ≤ N + 1 by omega) (shift d (show d + m ≤ N by omega) x) :=
        (DFunLike.congr_fun (f := (shift 1 (show 1 + N ≤ N + 1 by omega)).comp
          (shift d (show d + m ≤ N by omega)))
          (BraidGroup.hom_ext fun k => by simp [Nat.add_comm 1, Nat.add_right_comm]) x).symm
      have e' : shift 1 (show 1 + N ≤ N + 1 by omega) (inclusion (show m ≤ N by omega) x) =
          shift 1 (show 1 + m ≤ N + 1 by omega) x :=
        DFunLike.congr_fun (f := (shift 1 (show 1 + N ≤ N + 1 by omega)).comp
          (inclusion (show m ≤ N by omega))) (BraidGroup.hom_ext fun k => by simp) x
      rw [e, hc]
      simp only [map_mul, map_inv, e', ha x]
      group
    · rw [map_mul, Equiv.Perm.mul_apply, hq i hi, strandPerm_shift_succ, hp i hi]
      omega

/-! ### Multiplication by boxes -/

/-- The first labelled traced braid is a conjugate of the braid of the move `Mₙ` times the second,
one of the strands of that braid carrying a label in `E`. -/
def BoxStep (n : ℕ) (E : Set κ) (x y : Labelled κ) : Prop :=
  ∃ (N : ℕ) (h : n + 2 ≤ N) (c β : BraidGroup N) (f : ℕ → κ),
    (∃ q < n + 2, f (strandPerm N c q) ∈ E) ∧
      x = (⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩, f) ∧
        y = (⟨N, β⟩, f)

variable {E : Set κ} {x y : Labelled κ}

theorem BoxStep.mulBoth (h : BoxStep n E x y) (L R : ∀ N, BraidGroup N) :
    BoxStep n E (mulBoth L R x) (mulBoth L R y) := by
  obtain ⟨N, h, c, β, f, ⟨q, hq, hqE⟩, rfl, rfl⟩ := h
  refine ⟨N, h, L N * c, L N * β * R N, f ∘ ((strandPerm N (L N))⁻¹ : Equiv.Perm ℕ),
    ⟨q, hq, ?_⟩, ?_, rfl⟩
  · simpa [Equiv.Perm.mul_apply] using hqE
  · exact Prod.ext (congrArg (Sigma.mk N) (by group)) rfl

theorem BoxStep.cupLabelled (h : BoxStep n E x y) (i j : ℕ) (a : κ) :
    BoxStep n E (cupLabelled i j a x) (cupLabelled i j a y) := by
  obtain ⟨N, h, c, β, f, ⟨q, hq, hqE⟩, rfl, rfl⟩ := h
  obtain ⟨d, hd, hdp⟩ := exists_shift_one_eq_conj (m := n + 2) (N := N) h (by omega)
  refine ⟨N + 1, h.trans N.le_succ, path _ 0 i * shift 1 (show 1 + N ≤ N + 1 by omega) c * d,
    path _ 0 i * shift 1 (show 1 + N ≤ N + 1 by omega) β * (path _ 0 j)⁻¹,
    (TracedBraid.cupLabelled i j a (⟨N, β⟩, f)).2, ⟨q, hq, ?_⟩, ?_, rfl⟩
  · simp only [TracedBraid.cupLabelled, Function.comp_apply, map_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, hdp q hq, strandPerm_shift_succ]
    exact hqE
  · refine Prod.ext (congrArg (Sigma.mk _) ?_) rfl
    have e : shift 1 (show 1 + N ≤ N + 1 by omega)
        (inclusion h (ofWord (BraidWord.brunnianWord n))) =
          shift 1 (show 1 + (n + 2) ≤ N + 1 by omega) (ofWord (BraidWord.brunnianWord n)) :=
      DFunLike.congr_fun (f := (shift 1 (show 1 + N ≤ N + 1 by omega)).comp (inclusion h))
        (BraidGroup.hom_ext fun k => by simp) _
    simp only [map_mul, map_inv, e, hd]
    group

theorem BoxStep.evalLabelled (h : BoxStep n E x y) :
    ∀ w : Word κ, BoxStep n E (evalLabelled w x) (evalLabelled w y) := by
  intro w
  induction w generalizing x y with
  | nil => exact h
  | cons z w ih =>
    refine ih ?_
    obtain ⟨l, g, r⟩ := z
    cases g with
    | crossing a b o =>
      obtain ⟨c, a⟩ := a
      obtain ⟨d, b⟩ := b
      cases a <;> cases b <;> cases o <;>
        simp only [evalSliceLabelled, crossingLabelled, aboveLabelled, belowLabelled,
          capLabelled] <;>
        first
        | exact h.mulBoth _ _
        | exact h
        | exact (((h.cupLabelled _ _ _).mulBoth _ _).mulBoth _ _)
    | cup a => exact h.cupLabelled _ _ _
    | cap a => exact h.mulBoth (fun N => path N _ _) fun N => (path N _ _)⁻¹
    | coupon box => exact box.elim

/-- A crossing at a place of a line is one slice. -/
private theorem exists_crossingAt_eq {t : List (TangleEnd κ)} {i : ℕ} (h : i + 1 < t.length)
    (o : Bool) : ∃ (l r : List (TangleEnd κ)) (a b : TangleEnd κ),
      t = l ++ a :: b :: r ∧ l.length = i ∧
        crossingAt (Coupon := NoCoupon κ) t i o = [⟨l, .crossing a b o, r⟩] := by
  have e : t = t.take i ++ t[i] :: t[i + 1] :: t.drop (i + 2) := by simp
  have hl : (t.take i).length = i := by simp; omega
  refine ⟨t.take i, t.drop (i + 2), t[i], t[i + 1], e, hl, ?_⟩
  have := crossingAt_append_left (Coupon := NoCoupon κ) (t.take i)
    (t[i] :: t[i + 1] :: t.drop (i + 2)) 0 o
  rw [← e, hl, add_zero] at this
  simpa [crossingAt, Slice.whisker] using this

/-- Downward ends all give their colours. -/
theorem downLabels_of_forall {s : List (TangleEnd κ)} (h : ∀ a ∈ s, a.2 = false) :
    downLabels s = s.map Prod.fst :=
  congrArg _ (List.filter_eq_self.2 fun a ha => by simp [h a ha])

/-- A box on downward strands multiplies the labelled traced braid on the left by the braid of the
box, at the number of downward ends to its left, and carries the labels along. -/
theorem evalLabelled_braidSlices_down {s : List (TangleEnd κ)} (hs : s.length = m)
    (hd : ∀ a ∈ s, a.2 = false) (l r : List (TangleEnd κ)) (u : BraidWord m)
    (h : (downLabels l).length + m ≤ N) (β : BraidGroup N) (f : ℕ → κ) :
    evalLabelled ((braidSlices s u).map (Slice.whisker · l r)) (⟨N, β⟩, f) =
      (⟨N, shift (downLabels l).length h (ofWord u) * β⟩,
        f ∘ ((strandPerm N (shift (downLabels l).length h (ofWord u)))⁻¹ : Equiv.Perm ℕ)) := by
  induction u with
  | nil => simp [braidSlices, evalLabelled, ofWord]
  | cons a u ih =>
    obtain ⟨i, o⟩ := a
    have hi : (i : ℕ) + 1 < (braidEnds s u).length := by
      simp only [length_braidEnds, hs]
      omega
    obtain ⟨L, R, p, q, e, hL, hc⟩ := exists_crossingAt_eq hi o
    have hdown : ∀ c ∈ L ++ p :: q :: R, c.2 = false := fun c hc' =>
      hd c (mem_of_mem_braidEnds (e ▸ hc'))
    have hdL : (downLabels L).length = L.length := by
      rw [downLabels_of_forall fun c hc' => hdown c (List.mem_append_left _ hc'), List.length_map]
    rw [braidSlices, hc, List.map_append, evalLabelled_append, ih]
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    obtain rfl : p₂ = false := hdown (p₁, p₂) (by simp)
    obtain rfl : q₂ = false := hdown (q₁, q₂) (by simp)
    have hg : letter N ((downLabels l).length + i) o =
        shift (downLabels l).length h (cond o (σ i) (σ i)⁻¹) := by
      cases o <;>
        simp [letter, gen, BraidGroup.shift_σ,
          show (downLabels l).length + (i : ℕ) + 1 < N by omega]
    simp only [List.map_cons, List.map_nil, TracedBraid.evalLabelled, evalSliceLabelled,
      Slice.whisker, crossingLabelled, aboveLabelled, TracedBraid.mulBoth, downLabels_append,
      List.length_append, hdL, hL, hg, mul_one, BraidGroup.ofWord_cons, map_mul, mul_inv_rev]
    refine Prod.ext (congrArg (Sigma.mk N) (mul_assoc _ _ _).symm) (funext fun x => ?_)
    simp

/-- A box of the Brunnian braid on downward strands, one of a colour in `E`, is a step. -/
theorem boxStep_evalLabelled {s : List (TangleEnd κ)} (hs : s.length = n + 2)
    (hd : ∀ a ∈ s, a.2 = false) {a : TangleEnd κ} (ha : a ∈ s) (haE : a.1 ∈ E)
    (l r : List (TangleEnd κ)) {β : BraidGroup N} {f : ℕ → κ} {U : List κ}
    (hx : Fits (downLabels (l ++ (s ++ r))) U ((⟨N, β⟩ : Σ k, BraidGroup k), f)) :
    BoxStep n E
      (evalLabelled ((braidSlices s (BraidWord.brunnianWord n)).map (Slice.whisker · l r))
        (⟨N, β⟩, f)) (⟨N, β⟩, f) := by
  have hle : (downLabels (l ++ (s ++ r))).length ≤ N := hx.le
  simp only [downLabels_append, List.length_append, downLabels_of_forall hd, List.length_map,
    hs] at hle
  have h : (downLabels l).length + (n + 2) ≤ N := by omega
  obtain ⟨c, hc, hp⟩ := exists_shift_eq_conj_strandPerm h
  rw [evalLabelled_braidSlices_down hs hd l r _ h]
  have hperm : strandPerm N (shift (downLabels l).length h (ofWord (BraidWord.brunnianWord n))) =
      1 := by
    rw [strandPerm, MonoidHom.comp_apply, MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup h
      (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord n))), map_one]
  rw [hperm, inv_one, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
  refine ⟨N, by omega, c, β, f, ⟨q, hs ▸ hq, ?_⟩, by rw [hc], rfl⟩
  rw [hp q (hs ▸ hq)]
  have htop := List.getElem_of_eq hx.top (i := (downLabels l).length + q)
    (by simp [downLabels_of_forall hd]; omega)
  simp only [List.getElem_map, List.getElem_range, downLabels_append] at htop
  rw [htop, List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_left (by simp [downLabels_of_forall hd]; omega)]
  simpa [downLabels_of_forall hd] using haE

/-! ### Braids on the open strands -/

/-- A braid of the first `p` strands stays open. -/
theorem isOpen_inclusion {p : ℕ} (v : BraidGroup p) :
    IsOpen p fun N => if h : p ≤ N then inclusion h v else 1 := by
  refine ⟨fun k hk => ?_, fun k l hl => ?_⟩
  · rw [dif_pos hk, dif_pos (hk.trans k.le_succ), widen, inclusion_inclusion]
  · by_cases hk : p ≤ k
    · rw [dif_pos hk]
      induction v using induction_gen with
      | one => rw [map_one]; exact Commute.one_right _
      | gen_mul i β hi ih =>
        rw [map_mul, gen_of_lt hi, inclusion_σ, ← gen_of_lt (show i + 1 < k by omega)]
        exact (commute_gen (Or.inr (by omega))).mul_right ih
      | inv_gen_mul i β hi ih =>
        rw [map_mul, map_inv, gen_of_lt hi, inclusion_σ, ← gen_of_lt (show i + 1 < k by omega)]
        exact (commute_gen (Or.inr (by omega))).inv_right.mul_right ih
    · rw [dif_neg hk]
      exact Commute.one_right _

/-! ### Chains -/

/-- Words joined by plain moves and boxes on downward lines have labelled traced braids joined by
labelled equivalence and boxes. -/
theorem eqvGen_of_boxEquivalent {s t : List (TangleEnd κ)} {w w' : Word κ} {U : Set (TangleEnd κ)}
    (hU : ∀ a ∈ U, a.2 = false)
    (e : BoxEquivalent n U {a | a.1 ∈ E} s t w w')
    (hx : Fits (downLabels s) (upLabels s) x) :
    Relation.EqvGen (fun x y => LabelEquiv (downLabels t).length x y ∨ BoxStep n E x y)
      (evalLabelled w x) (evalLabelled w' x) := by
  obtain ⟨h, h', e⟩ := e
  suffices key : ∀ d d' : SlicedTangle κ (NoCoupon κ) s t,
      LocallyEquivalent (BoxMove n U {a | a.1 ∈ E}) d d' →
      Relation.EqvGen (fun x y => LabelEquiv (downLabels t).length x y ∨ BoxStep n E x y)
        (evalLabelled d.slices x) (evalLabelled d'.slices x) from
    key _ _ e
  intro d d' e
  induction e with
  | refl d => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel d d' hdd =>
    obtain ⟨before, after, w, w', l, r, hm, hd, hd'⟩ := hdd
    have h₁ := d.isPath
    have h₂ := d'.isPath
    rw [hd] at h₁ ⊢
    rw [hd'] at h₂ ⊢
    obtain ⟨u, hs, hr⟩ := isPath_append_iff.1 h₁
    obtain ⟨v, hw, ha⟩ := isPath_append_iff.1 hr
    obtain ⟨u', hs', hr'⟩ := isPath_append_iff.1 h₂
    obtain rfl := hs.tgt_unique hs'
    obtain ⟨v', hw', ha'⟩ := isPath_append_iff.1 hr'
    have hb := Fits.eval hs hx
    simp only [evalLabelled_append]
    generalize evalLabelled before x = x₁ at hb ⊢
    rcases hm with hm | ⟨s₀, hs₀, hD, ⟨a, ha₀, haE⟩, rfl, rfl⟩
    · obtain rfl : v = v' := by
        cases after with
        | nil => exact (show v = t from ha).trans (show v' = t from ha').symm
        | cons z zs => exact ha.1.symm.trans ha'.1
      exact .rel _ _ (.inl ((labelEquiv_evalLabelled_move hm l r hw hw' hb).evalLabelled ha
        (Fits.eval hw hb)))
    rcases eq_or_ne (braidSlices (Coupon := NoCoupon κ) s₀ (BraidWord.brunnianWord n)) [] with
      e₀ | e₀
    · rw [e₀]
      exact .refl _
    obtain ⟨z, zs, ez⟩ := List.exists_cons_of_ne_nil e₀
    have pB := isPath_braidSlices (Coupon := NoCoupon κ) s₀ (BraidWord.brunnianWord n)
    rw [braidEnds_of_pure hs₀ (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord n))] at pB
    have pw := pB.whisker l r
    obtain rfl : l ++ (s₀ ++ r) = u := by
      rw [ez] at hw pw
      exact pw.1.symm.trans hw.1
    obtain ⟨⟨N, β⟩, f⟩ := x₁
    exact .rel _ _ (.inr ((boxStep_evalLabelled hs₀ (fun c hc => hU c (hD c hc)) ha₀ haE l r
      hb).evalLabelled after))

/-- A braid that becomes, with a strand of a colour in `E` in the last place, a braid of trees with
the root there, is joined to the trivial braid by labelled equivalence and boxes, all open strands
staying open. -/
theorem eqvGen_of_conj_mem_loopTerm {g u : BraidGroup (m + 1)}
    (hu : u * g * u⁻¹ ∈ loopTerm n m) {f : ℕ → κ}
    (hE : f (strandPerm (m + 1) u⁻¹ m) ∈ E) :
    Relation.EqvGen (fun x y => LabelEquiv (m + 1) x y ∨ BoxStep n E x y)
      (⟨m + 1, g⟩, f) (⟨m + 1, 1⟩, f) := by
  have : Inhabited κ := ⟨f 0⟩
  -- the chain for the conjugate, on the line of its colours
  set f' : ℕ → κ := f ∘ (strandPerm (m + 1) u⁻¹ : Equiv.Perm ℕ) with hf'
  set L := (List.range m).map fun q => ((f' q, false) : TangleEnd κ)
  set P := (List.range (m + 1)).map fun q => ((f' q, true) : TangleEnd κ)
  set a : TangleEnd κ := (f' m, false)
  have hLa : L ++ [a] = (List.range (m + 1)).map fun q => ((f' q, false) : TangleEnd κ) := by
    simp [L, a, List.range_succ]
  set D : Set (TangleEnd κ) := {c | c.2 = false}
  have hA := loopTerm_le_absorbedBraids (D := D) (E := {c | c.1 ∈ E}) le_rfl m hu
  rw [Nat.sub_self] at hA
  obtain ⟨w, hw⟩ := ofWord_surjective (u * g * u⁻¹)
  have e₀ := hA.2 [a] [a] [] (.zero a rfl (show f' m ∈ E from hE)) L (by simp [L])
    (fun c hc => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
      rfl) w hw
  have hlen : (L ++ [a]).length = m + 1 := by simp [hLa]
  have e₁ : BoxEquivalent n D {c | c.1 ∈ E} (L ++ [a]) (L ++ [a])
      (braidSlices (L ++ [a]) w) [] := by
    simpa [AbsorbedWord, bundleSlices, bundleWord] using e₀
  have e₂ := e₁.whisker [] P
  have hdown : downLabels (L ++ [a] ++ P) = (List.range (m + 1)).map f' := by
    rw [hLa, downLabels_append, downLabels_map, downLabels_map]
    simp
  have hx : Fits (downLabels (L ++ [a] ++ P)) (upLabels (L ++ [a] ++ P))
      ((⟨m + 1, 1⟩ : Σ k, BraidGroup k), f') := by
    refine ⟨by rw [hdown]; simp, by rw [hdown]; simp, ?_, fun q hq hq' => ?_⟩
    · rw [hdown, hLa, upLabels_append, upLabels_map, upLabels_map]
      simp
    · rw [hdown, List.length_map, List.length_range] at hq
      exact absurd hq' (by simp; omega)
  simp only [List.nil_append] at e₂
  have key := eqvGen_of_boxEquivalent (E := E) (x := (⟨m + 1, 1⟩, f')) (fun c hc => hc) e₂ hx
  have h₀ : (downLabels ([] : List (TangleEnd κ))).length + (m + 1) ≤ m + 1 := by simp
  have he : shift (downLabels ([] : List (TangleEnd κ))).length h₀ (ofWord w) = ofWord w :=
    DFunLike.congr_fun (g := MonoidHom.id (BraidGroup (m + 1)))
      (BraidGroup.hom_ext fun i => by simp) _
  rw [evalLabelled_braidSlices_down hlen (fun c hc => by
      rw [hLa] at hc
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
      rfl) [] P w h₀ 1 f', he, hdown, List.length_map, List.length_range, List.map_nil,
    show evalLabelled ([] : Word κ) (⟨m + 1, 1⟩, f') = (⟨m + 1, 1⟩, f') from rfl, mul_one] at key
  have hp : strandPerm (m + 1) (ofWord w) = 1 := by
    rw [strandPerm, MonoidHom.comp_apply, hw, hA.1, map_one]
  rw [hp, inv_one, Equiv.Perm.coe_one, Function.comp_id, hw] at key
  -- conjugated back
  let T : BraidGroup (m + 1) → ∀ N, BraidGroup N := fun v N =>
    if h : m + 1 ≤ N then inclusion h v else 1
  have map : ∀ x y : Labelled κ,
      Relation.EqvGen (fun x y => LabelEquiv (m + 1) x y ∨ BoxStep n E x y) x y →
      Relation.EqvGen (fun x y => LabelEquiv (m + 1) x y ∨ BoxStep n E x y)
        (mulBoth (T u⁻¹) (T u) x) (mulBoth (T u⁻¹) (T u) y) := fun x y h => by
    induction h with
    | rel x y h =>
      exact .rel _ _ (h.imp (fun h => h.mulBoth (isOpen_inclusion _) (isOpen_inclusion _))
        fun h => h.mulBoth _ _)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have back : ∀ v : BraidGroup (m + 1), mulBoth (T u⁻¹) (T u) (⟨m + 1, v⟩, f') =
      (⟨m + 1, u⁻¹ * v * u⟩, f) := fun v => by
    simp only [mulBoth, T, dif_pos le_rfl, inclusion_le_refl]
    exact Prod.ext rfl (funext fun q => by simp [hf'])
  have key' := map _ _ key
  rwa [back, back, show u⁻¹ * (u * g * u⁻¹) * u = g by group,
    show u⁻¹ * 1 * u = 1 by group] at key'

end Canon.TracedBraid
