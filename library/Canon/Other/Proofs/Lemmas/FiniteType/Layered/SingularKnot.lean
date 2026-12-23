import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Resolution

/-!
# An invariant of order `n` on layers put into a knot

Layers with `d` double points in the box of a knot make a singular knot with `d` double points,
whose resolutions have signs in the place of zeros. So the alternating sum of an invariant of
order less than `d` over the layers vanishes, and braids that are trivial up to `n + 1` double
points are not seen by an invariant of order `n`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.BraidWord

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

namespace Layer

/-- The zero coefficients replaced in turn by `c 0`, `c 1`, .... -/
def subst : (ℕ → ℝ) → List (Layer m) → List (Layer m)
  | _, [] => []
  | c, l :: w => if coeff l = 0 then withCoeff l (c 0) :: subst (fun j => c (j + 1)) w
      else l :: subst c w

lemma perm_withCoeff (l : Layer m) (c : ℝ) : (withCoeff l c).perm = l.perm := by
  rcases l with _ | ⟨i, d⟩ <;> rfl

lemma bottom_subst (c : ℕ → ℝ) (w : List (Layer m)) : bottom (subst c w) = bottom w := by
  induction w generalizing c with
  | nil => rfl
  | cons l w ih => simp only [subst]; split_ifs <;> simp [bottom, ih, perm_withCoeff]

lemma length_subst (c : ℕ → ℝ) (w : List (Layer m)) : (subst c w).length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons l w ih => simp only [subst]; split_ifs <;> simp [ih]

lemma x_subst (c : ℕ → ℝ) (w : List (Layer m)) (p : Fin m) (u : ℝ) :
    x (subst c w) p u = x w p u := by
  induction w generalizing c p u with
  | nil => rfl
  | cons l w ih => simp only [subst]; split_ifs <;> simp [x, ih, perm_withCoeff]

lemma subst_append (c : ℕ → ℝ) (a b : List (Layer m)) :
    subst c (a ++ b) = subst c a ++ subst (fun j => c (j + zeros a)) b := by
  induction a generalizing c with
  | nil => simp [subst, zeros]
  | cons l a ih =>
    simp only [List.cons_append, subst]
    split_ifs with hl <;> simp [ih, zeros, hl, add_comm, add_left_comm]

lemma subst_zero {w : List (Layer m)} : subst (fun _ => 0) w = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [subst]
    split_ifs with hl
    · rcases l with _ | ⟨i, d⟩
      · simp [coeff] at hl
      · simp only [coeff] at hl
        simp [withCoeff, hl, ih]
    · simp [ih]

lemma coeff_subst {w : List (Layer m)} {c : ℕ → ℝ} {p : ℝ → Prop}
    (hw : ∀ l ∈ w, coeff l ≠ 0 → p (coeff l)) (hc : ∀ j, p (c j)) :
    ∀ l ∈ subst c w, p (coeff l) := by
  induction w generalizing c with
  | nil => simp [subst]
  | cons l w ih =>
    intro l' hl'
    simp only [subst] at hl'
    have hw' : ∀ a ∈ w, coeff a ≠ 0 → p (coeff a) := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    split_ifs at hl' with hl <;> rcases List.mem_cons.1 hl' with rfl | h
    · rw [coeff_withCoeff hl]; exact hc 0
    · exact ih hw' (fun j => hc (j + 1)) _ h
    · exact hw _ List.mem_cons_self hl
    · exact ih hw' hc _ h

lemma contDiff_y_subst (w : List (Layer m)) (p : Fin m) {c : ℝ → ℕ → ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ fun s => c s j) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => y (subst (c q.1) w) p q.2 := by
  induction w generalizing p c with
  | nil => exact contDiff_const
  | cons l w ih =>
    have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => layerBump q.2 / 2 :=
      (contDiff_layerBump.comp contDiff_snd).div_const 2
    by_cases hl : coeff l = 0
    · simp only [subst, if_pos hl, y, perm_withCoeff]
      refine ((ih (l.perm p) fun j => hc (j + 1)).comp
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add (ContDiff.mul ?_ hB)
      rcases l with _ | ⟨i, d⟩
      · simp [coeff] at hl
      · simp only [withCoeff, push]
        split_ifs
        · exact (hc 0).comp contDiff_fst
        · exact ((hc 0).comp contDiff_fst).neg
        · exact contDiff_const
    · simp only [subst, if_neg hl, y]
      exact ((ih (l.perm p) hc).comp
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add (contDiff_const.mul hB)

/-- Signs in order, continued by `1`. -/
def seq {d : ℕ} (σ : Fin d → ℤˣ) (j : ℕ) : ℝ := if h : j < d then ((σ ⟨j, h⟩ : ℤ) : ℝ) else 1

lemma abs_seq {d : ℕ} (σ : Fin d → ℤˣ) (j : ℕ) : |seq σ j| = 1 := by
  simp only [seq]
  split_ifs with h
  · rcases Int.units_eq_one_or (σ ⟨j, h⟩) with e | e <;> simp [e]
  · simp

theorem altSum_eq_sum {A : Type*} [AddCommGroup A] (f : List (Layer m) → A)
    (w : List (Layer m)) :
    altSum f w =
      ∑ σ : Fin (zeros w) → ℤˣ, ((∏ j, σ j : ℤˣ) : ℤ) • f (subst (seq σ) w) := by
  suffices H : ∀ d, zeros w = d →
      altSum f w = ∑ σ : Fin d → ℤˣ, ((∏ j, σ j : ℤˣ) : ℤ) • f (subst (seq σ) w) from H _ rfl
  intro d hd
  induction w generalizing f d with
  | nil =>
    subst hd
    have : IsEmpty (Fin (zeros ([] : List (Layer m)))) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Fintype.sum_unique]
    simp [altSum, subst]
  | cons l w ih =>
    by_cases hl : coeff l = 0
    · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨zeros w, by simp [zeros, hl] at hd ⊢; omega⟩
      have hd' : zeros w = d := by simp [zeros, hl] at hd ⊢; omega
      simp only [altSum, if_pos hl]
      rw [ih _ d hd', ih _ d hd', ← (Fin.consEquiv fun _ => ℤˣ).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]
      rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide, Finset.sum_insert (by decide),
        Finset.sum_singleton, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      have hseq : ∀ (u : ℤˣ) (σ : Fin d → ℤˣ), subst (seq (Fin.cons u σ)) (l :: w) =
          withCoeff l ((u : ℤ) : ℝ) :: subst (seq σ) w := fun u σ => by
        have e₀ : seq (Fin.cons u σ : Fin (d + 1) → ℤˣ) 0 = ((u : ℤ) : ℝ) := by simp [seq]
        have e₁ : (fun j => seq (Fin.cons u σ : Fin (d + 1) → ℤˣ) (j + 1)) = seq σ := by
          funext j
          by_cases hj : j < d
          · simp [seq, hj, ← Fin.succ_mk]
          · simp [seq, hj]
        simp only [subst, if_pos hl, e₀, e₁]
      congr 1 <;> refine Finset.sum_congr rfl fun σ _ => ?_
      · simp [Fin.consEquiv, hseq, Fin.prod_univ_succ]
      · simp [Fin.consEquiv, hseq, Fin.prod_univ_succ]
    · have hd' : zeros w = d := by simpa [zeros, hl] using hd
      simp only [altSum, if_neg hl, subst]
      exact ih _ d hd'

/-- The `j`-th double point lies in some layer. -/
lemma exists_split (w : List (Layer m)) {j : ℕ} (hj : j < zeros w) :
    ∃ pre i post, w = pre ++ some (i, 0) :: post ∧ zeros pre = j := by
  induction w generalizing j with
  | nil => simp [zeros] at hj
  | cons l w ih =>
    by_cases hl : coeff l = 0
    · rcases j with _ | j
      · rcases l with _ | ⟨i, d⟩
        · simp [coeff] at hl
        · simp only [coeff] at hl
          exact ⟨[], i, w, by simp [hl], rfl⟩
      · obtain ⟨pre, i, post, rfl, hp⟩ := ih (j := j) (by simp [zeros, hl] at hj ⊢; omega)
        exact ⟨l :: pre, i, post, rfl, by simp [zeros, hl] at hp ⊢; omega⟩
    · obtain ⟨pre, i, post, rfl, hp⟩ := ih (j := j) (by simpa [zeros, hl] using hj)
      exact ⟨l :: pre, i, post, rfl, by simpa [zeros, hl] using hp⟩

lemma split_unique {pre pre' post post' : List (Layer m)} {i i' : Fin (m - 1)}
    (e : pre ++ some (i, (0 : ℝ)) :: post = pre' ++ some (i', 0) :: post')
    (h : zeros pre = zeros pre') : pre = pre' ∧ i = i' ∧ post = post' := by
  rcases List.append_eq_append_iff.1 e with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩ <;> rcases a with _ | ⟨l, a⟩
  · simp_all
  · simp only [List.cons_append, List.cons.injEq] at hb
    rw [ha, zeros_append, ← hb.1] at h
    simp [zeros, coeff] at h
  · simp_all
  · simp only [List.cons_append, List.cons.injEq] at hb
    rw [ha, zeros_append, ← hb.1] at h
    simp [zeros, coeff] at h

lemma y_subst_middle (c : ℕ → ℝ) (pre post : List (Layer m)) (i : Fin (m - 1)) (p : Fin m) :
    y (subst c (pre ++ some (i, 0) :: post)) p (pre.length + 1 / 2) =
      push (some (i, c (zeros pre))) (bottom pre p) * (1 / 2) := by
  have hB : layerBump (1 / 2) = 1 := by
    norm_num [layerBump, smoothTransition.one_of_one_le]
  simp only [subst_append, y_append, subst, coeff, withCoeff, if_pos, length_subst, bottom_subst,
    zero_add]
  rw [y_below _ _ (by rw [length_subst]; linarith : ((subst c pre).length : ℝ) ≤ _)]
  simp only [y, add_sub_cancel_left]
  rw [y_above _ _ (by norm_num : (1 : ℝ) / 2 - 1 ≤ 0), hB]
  ring

lemma hasDerivAt_x_middle (pre post : List (Layer m)) (i : Fin (m - 1)) (p : Fin m) :
    HasDerivAt (x (pre ++ some (i, (0 : ℝ)) :: post) p)
      (((perm (some (i, (0 : ℝ))) (bottom pre p) : ℝ) - (bottom pre p : ℝ)) * 2)
      (pre.length + 1 / 2) := by
  set q := bottom pre p
  have hS : HasDerivAt (fun u : ℝ => smoothTransition (u - pre.length)) 2
      (pre.length + 1 / 2) := by
    have h2 : HasDerivAt smoothTransition 2 ((pre.length : ℝ) + 1 / 2 - pre.length) := by
      rw [add_sub_cancel_left]
      exact (smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt.congr_deriv
        TwoLobe.deriv_smoothTransition_half
    exact h2.comp_sub_const _ _
  have hd := (((hasDerivAt_const ((pre.length : ℝ) + 1 / 2) (1 : ℝ)).sub hS).const_mul
    ((q : ℝ) - (perm (some (i, (0 : ℝ))) q : ℝ))).const_add
      ((perm (some (i, (0 : ℝ))) q : ℝ) + 1)
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (pre.length : ℝ) < pre.length + 1 / 2 by norm_num)
    (show (pre.length : ℝ) + 1 / 2 < pre.length + 1 by norm_num)] with u hu
  simp only [x_append, x, q, x_below pre p hu.1.le, Pi.sub_apply,
    x_above post _ (by linarith [hu.2] : u - pre.length - 1 ≤ 0)]
  ring

lemma bottom_inv (w : List (Layer m)) : bottom (inv w) = (bottom w)⁻¹ := by
  induction w with
  | nil => simp [inv, bottom]
  | cons l w ih =>
    have hl : l.perm⁻¹ = l.perm := by rcases l with _ | ⟨i, c⟩ <;> simp [perm, Equiv.swap_inv]
    simp [inv_cons, bottom_append, bottom, ih, perm_withCoeff, mul_inv_rev, hl]

lemma bottom_widen_brunnianWord : ∀ (k : ℕ) (h : k + 2 ≤ m),
    bottom (widen h (brunnianWord k)) = 1
  | 0, h => by simp [widen, brunnianWord, ofWord, bottom, perm]
  | k + 1, h => by
    simp [widen_brunnianWord_succ h, bottom_append, bottom_inv, bottom, clasp, perm,
      bottom_widen_brunnianWord k (by omega)]

end Layer

variable {w : BraidWord m} {K : Knot} (h : SeesBraid id w fun _ : Fin 1 => K.curve)

include h

open Layer

/-- The strands of layers with the zero coefficients replaced by multiples of signs. -/
def family {d : ℕ} (v : List (Layer m)) (σ : Fin d → ℤˣ) (s : ℝ) :
    Fin m → ℝ → V := Layer.strands (subst (fun j => s * seq σ j) v)

omit h in
lemma family_zero {d : ℕ} (v : List (Layer m)) (σ : Fin d → ℤˣ) :
    family v σ 0 = Layer.strands v := by simp [family, subst_zero]

lemma exists_time (p : Fin m) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : ∃ t, K.curve t = strand w p z := by
  obtain ⟨hx, -⟩ := h.inter_box.symm.subset ⟨strand w p z, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩
  obtain ⟨_, t, ht⟩ := mem_iUnion.1 hx
  exact ⟨t, ht⟩

lemma deriv_relinked_inside {P : Fin m → ℝ → V} (hP : IsGraphs P) {p : Fin m} {z t : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (ht : K.curve t = strand w p z) :
    deriv (relinked K w P) t = deriv K.curve t 2 • deriv (P p) z := by
  have hzt : HasDerivAt (fun t => K.curve t 2) (deriv K.curve t 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (K.contDiff_curve.differentiable (by simp) t).hasDerivAt
  have e2 : K.curve t 2 = z := by rw [ht, strand_two]
  rw [(eventually_relinked_inside h P hz ht).deriv_eq]
  exact (((hP.contDiff p).differentiable (by simp) z).hasDerivAt.scomp_of_eq t hzt e2.symm).deriv

omit h in
lemma deriv_eq_of_coe_eq {f : ℝ → V} (hf : Periodic f 1) {s t : ℝ}
    (e : (s : UnitAddCircle) = t) : f s = f t ∧ deriv f s = deriv f t := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
  simp at hk
  rw [show t = s + k * 1 by linarith]
  have hd : Periodic (deriv f) 1 := fun r => by rw [← deriv_comp_add_const, funext fun r => hf r]
  exact ⟨((hf.int_mul k) s).symm, ((hd.int_mul k) s).symm⟩

/-- The double points of a list of layers, in order, each with the layers around it. -/
structure Doubles (l : List (Layer m)) where
  /-- The layers above a double point. -/
  pre : Fin (zeros l) → List (Layer m)
  /-- The strands that meet. -/
  letter : Fin (zeros l) → Fin (m - 1)
  /-- The layers below a double point. -/
  post : Fin (zeros l) → List (Layer m)
  split : ∀ j, l = pre j ++ some (letter j, 0) :: post j
  count : ∀ j, zeros (pre j) = j

namespace Doubles

omit h

variable {l : List (Layer m)} (D : Doubles l) (j : Fin (zeros l))

lemma exists_doubles (l : List (Layer m)) : Nonempty (Doubles l) := by
  choose pre i post hs hc using fun j : Fin (zeros l) => exists_split l j.2
  exact ⟨⟨pre, i, post, hs, hc⟩⟩

/-- The left strand at a double point. -/
def left : Fin m := (bottom (D.pre j)).symm (BraidGroup.left (D.letter j))

/-- The right strand at a double point. -/
def right : Fin m := (bottom (D.pre j)).symm (BraidGroup.right (D.letter j))

/-- The height of a double point. -/
def height : ℝ := 1 - ((D.pre j).length + 1 / 2) / l.length

lemma length_lt : ((D.pre j).length : ℝ) + 1 ≤ l.length := by
  have h := congrArg List.length (D.split j)
  simp only [List.length_append, List.length_cons] at h
  exact_mod_cast (by omega : (D.pre j).length + 1 ≤ l.length)

lemma depth_height : (l.length : ℝ) * (1 - D.height j) = (D.pre j).length + 1 / 2 := by
  have := D.length_lt j
  rw [height, sub_sub_cancel, mul_div_cancel₀]
  linarith [(Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]

lemma height_mem : D.height j ∈ Ioo (0 : ℝ) 1 := by
  have h1 := D.length_lt j
  have h0 : (0 : ℝ) < l.length := by linarith [(Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
  exact ⟨sub_pos.2 ((div_lt_one h0).2 (by linarith)),
    sub_lt_self _ (div_pos (by positivity) h0)⟩

lemma right_ne_left : D.right j ≠ D.left j := fun e => by
  have := congrArg Fin.val ((bottom (D.pre j)).symm.injective e)
  simp [BraidGroup.left, BraidGroup.right] at this

lemma eq_of_height {j' : Fin (zeros l)} (e : D.height j = D.height j') : j = j' := by
  have hlen : (D.pre j).length = (D.pre j').length := by
    have e3 := (D.depth_height j).symm.trans
      ((congrArg (fun z => (l.length : ℝ) * (1 - z)) e).trans (D.depth_height j'))
    exact_mod_cast (by linarith : ((D.pre j).length : ℝ) = (D.pre j').length)
  obtain ⟨e4, -⟩ := List.append_inj ((D.split j).symm.trans (D.split j')) hlen
  exact Fin.ext ((D.count j).symm.trans ((congrArg zeros e4).trans (D.count j')))

lemma exists_meet {p q : Fin m} {z : ℝ} (hpq : p ≠ q)
    (e : Layer.strands l p z = Layer.strands l q z) :
    ∃ j, z = D.height j ∧ (p = D.left j ∧ q = D.right j ∨ p = D.right j ∧ q = D.left j) := by
  obtain ⟨a, i', b, hl', hu', hpos⟩ := collision l hpq
    (by simpa [Layer.strands, Layer.graph] using congrArg (fun x : V => x 0) e)
    (by simpa [Layer.strands, Layer.graph] using congrArg (fun x : V => x 1) e)
  have hj : zeros a < zeros l := by
    simp only [hl', zeros_append]
    simp [zeros, coeff]
  set j : Fin (zeros l) := ⟨zeros a, hj⟩
  obtain ⟨e₁, e₂, -⟩ := split_unique ((D.split j).symm.trans hl') (D.count j)
  refine ⟨j, ?_, ?_⟩
  · have := D.length_lt j
    have h0 : (l.length : ℝ) ≠ 0 := by
      linarith [(Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
    rw [height, e₁]
    field_simp
    linarith
  · simp only [left, right, e₁, e₂, Equiv.eq_symm_apply]
    exact hpos

lemma meet :
    Layer.strands l (D.left j) (D.height j) = Layer.strands l (D.right j) (D.height j) := by
  have hba : (BraidGroup.right (D.letter j) : ℝ) = (BraidGroup.left (D.letter j) : ℝ) + 1 := by
    simp [BraidGroup.left, BraidGroup.right]
  have hx : ∀ p, x l p ((D.pre j).length + 1 / 2) = ((bottom (D.pre j) p : ℝ) +
      (perm (some (D.letter j, (0 : ℝ))) (bottom (D.pre j) p) : ℝ)) / 2 + 1 := by
    intro p
    refine (congrArg (fun v => x v p ((D.pre j).length + 1 / 2)) (D.split j)).trans ?_
    simp only [x_append, x, x_below (D.pre j) p (u := (D.pre j).length + 1 / 2) (by linarith),
      add_sub_cancel_left, x_above (D.post j) _ (by norm_num : (1 : ℝ) / 2 - 1 ≤ 0),
      smoothTransition_half]
    ring
  have hy : ∀ p, y l p ((D.pre j).length + 1 / 2) = 0 := fun p => by
    have := y_subst_middle (fun _ => 0) (D.pre j) (D.post j) (D.letter j) p
    rw [← D.split j, subst_zero] at this
    rw [this]
    simp [push]
  simp only [Layer.strands, Layer.graph, D.depth_height, hy, hx]
  simp [left, right, perm, hba]
  ring

lemma deriv_strands (hb : bottom l = 1) (hl : IsValid l) (p : Fin m)
    (hp : p = D.left j ∨ p = D.right j) : deriv (Layer.strands l p) (D.height j) =
      !₂[if p = D.left j then -(2 * (l.length : ℝ)) else 2 * l.length, 0, 1] := by
  have hG : IsGraphs (Layer.strands l) := isGraphs_strands l hb fun a ha => by
    rcases hl a ha with e | e <;> simp [e]
  set Z := D.height j
  have hu' : HasDerivAt (fun z : ℝ => (l.length : ℝ) * (1 - z)) (-(l.length : ℝ)) Z := by
    simpa using ((hasDerivAt_id Z).const_sub 1).const_mul (l.length : ℝ)
  have h0 : HasDerivAt (fun z => Layer.strands l p z 0)
      (((perm (some (D.letter j, (0 : ℝ))) (bottom (D.pre j) p) : ℝ) -
        (bottom (D.pre j) p : ℝ)) * 2 * -(l.length : ℝ)) Z := by
    have := hasDerivAt_x_middle (D.pre j) (D.post j) (D.letter j) p
    rw [← D.split j] at this
    exact HasDerivAt.comp Z (by rwa [D.depth_height j]) hu'
  have h1 : HasDerivAt (fun z => Layer.strands l p z 1) 0 Z := by
    have hy0 : ∀ᶠ u in 𝓝 ((D.pre j).length + 1 / 2 : ℝ), y l p u = 0 := by
      filter_upwards [Ioo_mem_nhds
        (show ((D.pre j).length : ℝ) < (D.pre j).length + 1 / 2 by norm_num)
        (show ((D.pre j).length : ℝ) + 1 / 2 < (D.pre j).length + 1 by norm_num)] with u hu
      refine (congrArg (fun v => y v p u) (D.split j)).trans ?_
      rw [y_append, y_below _ _ hu.1.le, zero_add, y,
        y_above _ _ (by linarith [hu.2] : u - (D.pre j).length - 1 ≤ 0)]
      simp [push]
    have hc : ContinuousAt (fun z : ℝ => (l.length : ℝ) * (1 - z)) Z :=
      (by fun_prop : Continuous fun z : ℝ => (l.length : ℝ) * (1 - z)).continuousAt
    exact (hasDerivAt_const Z (0 : ℝ)).congr_of_eventuallyEq
      ((hc.eventually (p := fun u => y l p u = 0)
        (by simpa only [Z, D.depth_height j] using hy0)).mono
        fun z hz => by simpa [Layer.strands, Layer.graph] using hz)
  have h2 : HasDerivAt (fun z => Layer.strands l p z 2) 1 Z := by
    simp only [hG.height]
    exact hasDerivAt_id' Z
  have hh := ((hG.contDiff p).differentiable (by simp) Z).hasDerivAt
  ext k
  have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt Z hh
  fin_cases k
  · refine (hk.unique h0).trans ?_
    rcases hp with rfl | rfl
    · simp [left, perm, BraidGroup.left, BraidGroup.right]
    · rw [if_neg (D.right_ne_left j)]
      simp [right, perm, BraidGroup.left, BraidGroup.right]
  · simpa using hk.unique h1
  · simpa using hk.unique h2

end Doubles

section Singular

variable {l : List (Layer m)} (D : Doubles l) (hb : bottom l = 1) (hl : IsValid l)

omit h in
include hb hl in
lemma isGraphs_of_isValid : IsGraphs (Layer.strands l) :=
  isGraphs_strands l hb fun a ha => by rcases hl a ha with e | e <;> simp [e]

/-- A time at which the knot passes through a double point on the left strand. -/
def timeLeft (j : Fin (zeros l)) : ℝ :=
  (exists_time h (D.left j) (Ioo_subset_Icc_self (D.height_mem j))).choose

/-- A time at which the knot passes through a double point on the right strand. -/
def timeRight (j : Fin (zeros l)) : ℝ :=
  (exists_time h (D.right j) (Ioo_subset_Icc_self (D.height_mem j))).choose

lemma curve_timeLeft (j : Fin (zeros l)) :
    K.curve (timeLeft h D j) = strand w (D.left j) (D.height j) :=
  (exists_time h (D.left j) (Ioo_subset_Icc_self (D.height_mem j))).choose_spec

lemma curve_timeRight (j : Fin (zeros l)) :
    K.curve (timeRight h D j) = strand w (D.right j) (D.height j) :=
  (exists_time h (D.right j) (Ioo_subset_Icc_self (D.height_mem j))).choose_spec

lemma relinked_times (j : Fin (zeros l)) :
    relinked K w (Layer.strands l) (timeLeft h D j) = Layer.strands l (D.left j) (D.height j) ∧
    relinked K w (Layer.strands l) (timeRight h D j) = Layer.strands l (D.left j) (D.height j) :=
  ⟨relinked_strand h _ _ (Ioo_subset_Icc_self (D.height_mem j)) (curve_timeLeft h D j),
    (relinked_strand h _ _ (Ioo_subset_Icc_self (D.height_mem j)) (curve_timeRight h D j)).trans
      (D.meet j).symm⟩

lemma times_ne (j : Fin (zeros l)) :
    (timeLeft h D j : UnitAddCircle) ≠ timeRight h D j := fun e => by
  have e' := (deriv_eq_of_coe_eq (f := K.curve) K.periodic_curve e).1
  exact D.right_ne_left j
    (strand_injective w ((curve_timeRight h D j).symm.trans (e'.symm.trans
      (curve_timeLeft h D j)))).1

include hb hl in
lemma exists_times {s t : ℝ}
    (e : relinked K w (Layer.strands l) s = relinked K w (Layer.strands l) t)
    (hst : (s : UnitAddCircle) ≠ t) : ∃ j,
      (s : UnitAddCircle) = timeLeft h D j ∧ (t : UnitAddCircle) = timeRight h D j ∨
        (s : UnitAddCircle) = timeRight h D j ∧ (t : UnitAddCircle) = timeLeft h D j := by
  obtain ⟨p, q, z, hpq, -, hs, ht, e'⟩ :=
    (eq_or_meet h (isGraphs_of_isValid hb hl) e).resolve_left hst
  obtain ⟨j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := D.exists_meet hpq e'
  · exact ⟨j, Or.inl ⟨K.coe_eq_of_curve_eq (hs.trans (curve_timeLeft h D j).symm),
      K.coe_eq_of_curve_eq (ht.trans (curve_timeRight h D j).symm)⟩⟩
  · exact ⟨j, Or.inr ⟨K.coe_eq_of_curve_eq (hs.trans (curve_timeRight h D j).symm),
      K.coe_eq_of_curve_eq (ht.trans (curve_timeLeft h D j).symm)⟩⟩

/-- The volume spanned by the two velocities at a double point and the direction to the back. -/
def volume (j : Fin (zeros l)) : ℝ :=
  tripleProduct (deriv (relinked K w (Layer.strands l)) (timeLeft h D j))
    (deriv (relinked K w (Layer.strands l)) (timeRight h D j)) (EuclideanSpace.single 1 1)

include hb hl in
lemma volume_ne_zero (j : Fin (zeros l)) : volume h D j ≠ 0 := by
  have hG := isGraphs_of_isValid hb hl
  have hS := deriv_relinked_inside h hG (D.height_mem j) (curve_timeLeft h D j)
  have hT := deriv_relinked_inside h hG (D.height_mem j) (curve_timeRight h D j)
  rw [D.deriv_strands j hb hl _ (Or.inl rfl), if_pos rfl] at hS
  rw [D.deriv_strands j hb hl _ (Or.inr rfl), if_neg (D.right_ne_left j)] at hT
  have cS : deriv K.curve (timeLeft h D j) 2 ≠ 0 := fun e =>
    deriv_relinked_ne_zero h hG _ (by rw [hS, e, zero_smul])
  have cT : deriv K.curve (timeRight h D j) 2 ≠ 0 := fun e =>
    deriv_relinked_ne_zero h hG _ (by rw [hT, e, zero_smul])
  have hL : (l.length : ℝ) ≠ 0 := by
    linarith [D.length_lt j, (Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
  simp only [volume, hS, hT, tripleProduct, Matrix.det_fin_three]
  simp
  intro e
  have : deriv K.curve (timeLeft h D j) 2 * deriv K.curve (timeRight h D j) 2 * l.length = 0 := by
    linarith
  simp [cS, cT, hL] at this

include hb hl in
lemma velocities_independent (j : Fin (zeros l)) : LinearIndependent ℝ
    ![deriv (relinked K w (Layer.strands l)) (timeLeft h D j),
      deriv (relinked K w (Layer.strands l)) (timeRight h D j)] := by
  have := (linearIndependent_of_tripleProduct_ne_zero (volume_ne_zero h D hb hl j)).comp ![0, 1]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp)
  convert this using 1
  ext k
  fin_cases k <;> rfl

include hb hl in
lemma same_double {r : ℝ} {j j' : Fin (zeros l)}
    (h₁ : (r : UnitAddCircle) = timeLeft h D j ∨ (r : UnitAddCircle) = timeRight h D j)
    (h₂ : (r : UnitAddCircle) = timeLeft h D j' ∨ (r : UnitAddCircle) = timeRight h D j') :
    j = j' := by
  have at_point : ∀ i, ((r : UnitAddCircle) = timeLeft h D i ∨
      (r : UnitAddCircle) = timeRight h D i) →
      relinked K w (Layer.strands l) r = Layer.strands l (D.left i) (D.height i) := fun i hi =>
    hi.elim (fun e => (deriv_eq_of_coe_eq (periodic_relinked _) e).1.trans (relinked_times h D i).1)
      fun e => (deriv_eq_of_coe_eq (periodic_relinked _) e).1.trans (relinked_times h D i).2
  refine D.eq_of_height j ?_
  rw [← (isGraphs_of_isValid hb hl).height (D.left j) (D.height j), ← at_point j h₁,
    at_point j' h₂, (isGraphs_of_isValid hb hl).height]

/-- The singular knot that carries the layers in the box. -/
def singularKnot : SingularKnot where
  toFun := relinked K w (Layer.strands l)
  smooth := contDiff_relinked_single h (isGraphs_of_isValid hb hl)
  periodic := periodic_relinked _
  deriv_ne_zero := deriv_relinked_ne_zero h (isGraphs_of_isValid hb hl)
  eq_or_eq r s t e e' := by
    by_contra hne
    push Not at hne
    obtain ⟨hrs, hrt, hst⟩ := hne
    obtain ⟨j, hj⟩ := exists_times h D hb hl e hrs
    obtain ⟨j', hj'⟩ := exists_times h D hb hl e' hrt
    obtain rfl := same_double h D hb hl (r := r) (j := j) (j' := j')
      (hj.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)
      (hj'.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)
    rcases hj with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hj' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    · exact hst (a₂.trans b₂.symm)
    · exact times_ne h D j (a₁.symm.trans b₁)
    · exact times_ne h D j (b₁.symm.trans a₁)
    · exact hst (a₂.trans b₂.symm)
  transverse s t e hst := by
    have hper : Periodic (relinked K w (Layer.strands l)) 1 := periodic_relinked _
    obtain ⟨j, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := exists_times h D hb hl e hst <;>
      rw [(deriv_eq_of_coe_eq hper e₁).2, (deriv_eq_of_coe_eq hper e₂).2]
    · exact velocities_independent h D hb hl j
    · exact LinearIndependent.pair_symm_iff.1 (velocities_independent h D hb hl j)
  finite_doublePoints := by
    refine (Set.finite_range fun j => relinked K w (Layer.strands l) (timeLeft h D j)).subset ?_
    rintro _ ⟨s, t, hst, rfl, e⟩
    have hper : Periodic (relinked K w (Layer.strands l)) 1 := periodic_relinked _
    obtain ⟨j, ⟨e₁, -⟩ | ⟨e₁, -⟩⟩ := exists_times h D hb hl e.symm hst
    · exact ⟨j, (deriv_eq_of_coe_eq hper e₁).1.symm⟩
    · exact ⟨j, ((relinked_times h D j).1.trans (relinked_times h D j).2.symm).trans
        (deriv_eq_of_coe_eq hper e₁).1.symm⟩

include hb hl in
lemma exists_doublePoint_equiv :
    ∃ e : Fin (zeros l) ≃ (singularKnot h D hb hl).doublePoints,
      ∀ j, (e j : V) = relinked K w (Layer.strands l) (timeLeft h D j) := by
  refine ⟨Equiv.ofBijective (fun j => ⟨_, SingularKnot.mem_doublePoints.2
    ⟨timeLeft h D j, timeRight h D j, times_ne h D j, rfl,
      (relinked_times h D j).2.trans (relinked_times h D j).1.symm⟩⟩) ⟨fun j j' e => ?_, ?_⟩,
    fun j => rfl⟩
  · refine D.eq_of_height j ?_
    have := congrArg (fun x : V => x 2) (congrArg Subtype.val e)
    simpa [singularKnot, (relinked_times h D j).1, (relinked_times h D j').1,
      (isGraphs_of_isValid hb hl).height] using this
  · rintro ⟨p, hp⟩
    obtain ⟨s, t, hst, rfl, e⟩ := SingularKnot.mem_doublePoints.1 hp
    have hper : Periodic (relinked K w (Layer.strands l)) 1 := periodic_relinked _
    obtain ⟨j, ⟨e₁, -⟩ | ⟨e₁, -⟩⟩ := exists_times h D hb hl (s := s) (t := t) e.symm hst
    · exact ⟨j, Subtype.ext (deriv_eq_of_coe_eq hper e₁).1.symm⟩
    · exact ⟨j, Subtype.ext (((relinked_times h D j).1.trans (relinked_times h D j).2.symm).trans
        (deriv_eq_of_coe_eq hper e₁).1.symm)⟩

omit h in
include hb hl in
lemma isStrands_family {d : ℕ} (σ : Fin d → ℤˣ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IsStrands (family l σ s) := by
  have hbot : bottom (subst (fun j => s * Layer.seq σ j) l) = 1 := by rw [bottom_subst, hb]
  have hc : ∀ a ∈ subst (fun j => s * Layer.seq σ j) l, |coeff a| ≤ 1 ∧ coeff a ≠ 0 :=
    coeff_subst (p := fun x => |x| ≤ 1 ∧ x ≠ 0) (fun a ha hne0 => ⟨by
      rcases hl a ha with e | e <;> simp [e], hne0⟩) fun j => ⟨by
        rw [abs_mul, abs_seq, mul_one, abs_of_pos hs.1]; exact hs.2,
        mul_ne_zero hs.1.ne' fun e0 => by simpa [e0] using abs_seq σ j⟩
  exact { isGraphs_strands _ hbot fun a ha => (hc a ha).1 with
    injective := fun p q z _ e' => injective_of_coeff_ne_zero _ (fun a ha => (hc a ha).2)
      (by simpa [family, Layer.strands, Layer.graph] using congrArg (fun x : V => x 0) e')
      (by simpa [family, Layer.strands, Layer.graph] using congrArg (fun x : V => x 1) e') }

omit h in
lemma contDiff_family {d : ℕ} (σ : Fin d → ℤˣ) (p : Fin m) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => family l σ q.1 p q.2 := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [family, Layer.strands, Layer.graph, x_subst, length_subst]
  · exact (contDiff_x l p).comp (by fun_prop)
  · exact (contDiff_y_subst l p (c := fun s j => s * Layer.seq σ j) fun j => by fun_prop).comp
      (contDiff_fst.prodMk (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => _ * (1 - q.2)))
  · exact contDiff_snd

omit h in
lemma family_left_sub_right (σ : Fin (zeros l) → ℤˣ) (j : Fin (zeros l)) (u : ℝ) :
    family l σ u (D.left j) (D.height j) - family l σ u (D.right j) (D.height j) =
      u • (((σ j : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
  have e0 : x l (D.left j) (l.length * (1 - D.height j)) =
      x l (D.right j) (l.length * (1 - D.height j)) := by
    simpa [Layer.strands, Layer.graph] using congrArg (fun x : V => x 0) (D.meet j)
  have hne : BraidGroup.right (D.letter j) ≠ BraidGroup.left (D.letter j) := fun e => by
    simpa [BraidGroup.left, BraidGroup.right] using congrArg Fin.val e
  have ey : ∀ r, y (subst (fun k => u * Layer.seq σ k) l) r (l.length * (1 - D.height j)) =
      push (some (D.letter j, u * ((σ j : ℤ) : ℝ))) (bottom (D.pre j) r) * (1 / 2) := fun r => by
    have := y_subst_middle (fun k => u * Layer.seq σ k) (D.pre j) (D.post j) (D.letter j) r
    rw [← D.split j, D.count j] at this
    rw [D.depth_height, this]
    simp [Layer.seq]
  ext k
  fin_cases k <;> simp [family, Layer.strands, Layer.graph, x_subst, length_subst, e0, ey]
  simp [Doubles.left, Doubles.right, push, hne]
  ring

private lemma branches (σ : Fin (zeros l) → ℤˣ) (j : Fin (zeros l)) (u : ℝ) :
    relinked K w (family l σ u) (timeLeft h D j) - relinked K w (family l σ u) (timeRight h D j) =
      u • (((σ j : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
  rw [relinked_strand h _ _ (Ioo_subset_Icc_self (D.height_mem j)) (curve_timeLeft h D j),
    relinked_strand h _ _ (Ioo_subset_Icc_self (D.height_mem j)) (curve_timeRight h D j)]
  exact family_left_sub_right D σ j u

include hb hl in
/-- With the signs turned by those of the volumes the layers are the resolution. -/
lemma isResolution_family (σ : Fin (zeros l) → ℤˣ)
    (e : Fin (zeros l) ≃ (singularKnot h D hb hl).doublePoints)
    (he : ∀ j, (e j : V) = relinked K w (Layer.strands l) (timeLeft h D j))
    (ε : (singularKnot h D hb hl).doublePoints → ℤˣ)
    (hε : ∀ j, ε (e j) = σ j * if 0 < volume h D j then 1 else -1) :
    (singularKnot h D hb hl).IsResolution ε
      (relinkType h (Layer.strands (subst (Layer.seq σ) l))) := by
  refine ⟨fun s t => relinked K w (family l σ s) t, ⟨?_, ?_, fun s hs => ?_, ?_⟩,
    relinkKnot h (isStrands_family hb hl σ ⟨one_pos, le_rfl⟩), rfl, ?_⟩
  · exact contDiff_relinked h (contDiff_family σ) fun s p z hz' =>
      graph_straight (Nat.cast_nonneg _) (straight_of_bottom _ (by rw [bottom_subst, hb])) p hz'
  · show (fun t => relinked K w (family l σ 0) t) = relinked K w (Layer.strands l)
    rw [family_zero]
  · exact ⟨relinkKnot h (isStrands_family hb hl σ hs), rfl⟩
  · intro p s t hs ht hst
    have hsign : ∀ j, 0 < ((ε (e j) : ℤ) : ℝ) * tripleProduct
        (deriv (relinked K w (Layer.strands l)) (timeLeft h D j))
        (deriv (relinked K w (Layer.strands l)) (timeRight h D j))
        (deriv (fun u => relinked K w (family l σ u) (timeLeft h D j) -
          relinked K w (family l σ u) (timeRight h D j)) 0) := by
      intro j
      rw [funext (branches h D σ j), ((hasDerivAt_id' (0 : ℝ)).smul_const _).deriv, one_smul,
        tripleProduct_smul, hε j]
      change 0 < _ * (_ * volume h D j)
      rcases lt_or_gt_of_ne (volume_ne_zero h D hb hl j) with hneg | hpos
      · rcases Int.units_eq_one_or (σ j) with e' | e' <;> simp [e', not_lt.2 hneg.le, hneg]
      · rcases Int.units_eq_one_or (σ j) with e' | e' <;> simp [e', hpos]
    have hper : Periodic (relinked K w (Layer.strands l)) 1 := periodic_relinked _
    obtain ⟨j, hj⟩ := exists_times h D hb hl (s := s) (t := t) (hs.trans ht.symm) hst
    have hp : e j = p := Subtype.ext <| (he j).trans <| by
      rcases hj with ⟨e₁, -⟩ | ⟨e₁, -⟩
      · exact (deriv_eq_of_coe_eq hper e₁).1.symm.trans hs
      · exact (((relinked_times h D j).1.trans (relinked_times h D j).2.symm).trans
          (deriv_eq_of_coe_eq hper e₁).1.symm).trans hs
    have hmove : ∀ u {a b : ℝ}, (a : UnitAddCircle) = b →
        relinked K w (family l σ u) a = relinked K w (family l σ u) b := fun u _ _ hab =>
      (deriv_eq_of_coe_eq (periodic_relinked _) hab).1
    rw [← hp]
    rcases hj with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp only [show (singularKnot h D hb hl).toFun = relinked K w (Layer.strands l) from rfl,
        (deriv_eq_of_coe_eq hper e₁).2, (deriv_eq_of_coe_eq hper e₂).2, hmove _ e₁, hmove _ e₂]
    · exact hsign j
    · rw [show (fun u => relinked K w (family l σ u) (timeRight h D j) -
          relinked K w (family l σ u) (timeLeft h D j)) =
          fun u => -(relinked K w (family l σ u) (timeLeft h D j) -
            relinked K w (family l σ u) (timeRight h D j)) from
        funext fun u => (neg_sub _ _).symm, deriv.fun_neg, tripleProduct_swap]
      exact hsign j
  · rw [← relinkType_eq]
    simp [family]

end Singular

/-- The alternating sum over the layers is, up to sign, the resolution sum of the singular knot
that carries them. -/
theorem exists_resolutionSum_eq {A : Type*} [AddCommGroup A] (v : KnotType → A)
    {l : List (Layer m)} (D : Doubles l) (hb : bottom l = 1) (hl : IsValid l) :
    ∃ R : ((singularKnot h D hb hl).doublePoints → ℤˣ) → KnotType,
      (∀ ε, (singularKnot h D hb hl).IsResolution ε (R ε)) ∧ ∃ τ : ℤˣ,
        (singularKnot h D hb hl).resolutionSum R v = (τ : ℤ) • ∑ σ : Fin (zeros l) → ℤˣ,
          ((∏ j, σ j : ℤˣ) : ℤ) • v (relinkType h (Layer.strands (subst (Layer.seq σ) l))) := by
  classical
  obtain ⟨e, he⟩ := exists_doublePoint_equiv h D hb hl
  set τ : Fin (zeros l) → ℤˣ := fun j => if 0 < volume h D j then 1 else -1
  let E : (Fin (zeros l) → ℤˣ) ≃ ((singularKnot h D hb hl).doublePoints → ℤˣ) :=
    { toFun := fun σ p => σ (e.symm p) * τ (e.symm p)
      invFun := fun ε j => ε (e j) * τ j
      left_inv := fun σ => by funext j; simp [mul_assoc, Int.units_mul_self]
      right_inv := fun ε => by funext p; simp [mul_assoc, Int.units_mul_self] }
  refine ⟨fun ε => relinkType h (Layer.strands (subst (Layer.seq (E.symm ε)) l)),
    fun ε => isResolution_family h D hb hl (E.symm ε) e he ε fun j => ?_, ∏ j, τ j, ?_⟩
  · show ε (e j) = ε (e j) * τ j * τ j
    rw [mul_assoc, Int.units_mul_self, mul_one]
  simp only [SingularKnot.resolutionSum, Finset.smul_sum]
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h2 : (∏ p, E σ p : ℤˣ) = (∏ j, τ j) * ∏ j, σ j := by
    rw [← e.prod_comp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by simp [E, mul_comm]
  rw [Equiv.symm_apply_apply, h2, smul_smul, Units.val_mul]

/-- Layers with more double points than the order in the box of a knot give sum zero. -/
theorem sum_relinkType_eq_zero {A : Type*} [AddCommGroup A] {n : ℤ} {v : KnotType → A}
    (hv : IsVassiliev n v) (l : List (Layer m)) (hl : IsValid l) (hb : bottom l = 1)
    (hd : n < zeros l) :
    ∑ σ : Fin (zeros l) → ℤˣ,
      ((∏ j, σ j : ℤˣ) : ℤ) • v (relinkType h (Layer.strands (subst (Layer.seq σ) l))) = 0 := by
  obtain ⟨D⟩ := Doubles.exists_doubles l
  obtain ⟨e, -⟩ := exists_doublePoint_equiv h D hb hl
  obtain ⟨R, hR, τ, hsum⟩ := exists_resolutionSum_eq h v D hb hl
  rw [hv _ (by rwa [SingularKnot.numDoublePoints, ← Fintype.card_coe, ← Fintype.card_congr e,
    Fintype.card_fin]) R hR] at hsum
  rcases Int.units_eq_one_or τ with e' | e' <;> simpa [e'] using hsum.symm

/-- With straight strands in the box the knot has the type of a knot that agrees with it,
directions included, outside the box and is straight inside. -/
theorem relinkType_nil {K' : Knot} (hin : range K.curve ∩ box m = geometricBraid w)
    (hin' : range K'.curve ∩ box m = geometricBraid ([] : BraidWord m))
    (hout : range K.curve \ box m = range K'.curve \ box m)
    (hdir : ∀ s t, K.curve s = K'.curve t → K.curve s ∉ box m →
      SameRay ℝ (deriv K.curve s) (deriv K'.curve t)) :
    relinkType h (strand ([] : BraidWord m)) = K'.type := by
  have h₂ : IsStrands (strand ([] : BraidWord m)) := strand_eq_strands ([] : BraidWord m) ▸
    isStrands_strands (Layer.ofWord []) (by simp [Layer.ofWord, bottom]) (isSigned_ofWord [])
  rw [relinkType_eq h h₂]
  obtain ⟨t₀, ht₀⟩ := exists_outside h
  obtain ⟨t₁, ht₁⟩ : K.curve t₀ ∈ range K'.curve := (hout.subset ⟨mem_range_self t₀, ht₀⟩).1
  refine Knot.type_eq_of_range_eq ?_ (s₀ := t₀) (t₀ := t₁) ?_ ?_
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      show relinked K w _ t ∈ _
      rcases strand_or_outside h t with ⟨p, z, hz, ht⟩ | ht
      · rw [relinked_strand h _ p hz ht]
        exact (hin'.symm.subset (mem_iUnion.2 ⟨p, z, hz, rfl⟩)).1
      · rw [relinked_outside _ ht]
        exact (hout.subset ⟨mem_range_self t, ht⟩).1
    · intro hx
      by_cases hb : x ∈ box m
      · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 (hin'.subset ⟨hx, hb⟩)
        obtain ⟨t, ht⟩ : strand w p z ∈ range K.curve :=
          (hin.symm.subset (mem_iUnion.2 ⟨p, z, hz, rfl⟩)).1
        exact ⟨t, relinked_strand h _ p hz ht⟩
      · obtain ⟨⟨t, rfl⟩, -⟩ := hout.symm.subset ⟨hx, hb⟩
        exact ⟨t, relinked_outside _ hb⟩
  · exact (relinked_outside _ ht₀).trans ht₁.symm
  · have hev : relinked K w (strand ([] : BraidWord m)) =ᶠ[𝓝 t₀] K.curve :=
      (K.contDiff_curve.continuous.continuousAt.eventually
        ((isCompact_box m).isClosed.isOpen_compl.mem_nhds ht₀)).mono
          fun t ht => relinked_outside _ ht
    show SameRay ℝ (deriv (relinked K w _) t₀) _
    rw [hev.deriv_eq]
    exact hdir _ _ ht₁.symm ht₀

omit h in
/-- An invariant of order `n` takes one value on two knots that agree, directions included,
outside the box and carry in it a braid trivial up to `n + 1` double points and straight
strands. -/
theorem apply_eq_of_isTrivialUpTo {A : Type*} [AddCommGroup A] {n : ℕ} {v : KnotType → A}
    (hv : IsVassiliev n v) {K' : Knot} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (htriv : ∀ f : List (Layer m) → A, CancelsInverses f → HasOrder n f →
      IsTrivialUpTo n (n + 1) f (Layer.ofWord w))
    (hin : range K.curve ∩ box m = geometricBraid w)
    (hin' : range K'.curve ∩ box m = geometricBraid ([] : BraidWord m))
    (hout : range K.curve \ box m = range K'.curve \ box m)
    (hdir : ∀ s t, K.curve s = K'.curve t → K.curve s ∉ box m →
      SameRay ℝ (deriv K.curve s) (deriv K'.curve t)) :
    v K.type = v K'.type := by
  have h : SeesBraid id w fun _ : Fin 1 => K.curve :=
    { isOpenEmbedding := Topology.IsOpenEmbedding.id
      contDiff_map := contDiff_id
      fderiv_injective := fun x => by rw [fderiv_id]; exact fun a b e => by simpa using e
      isPure := hw
      contDiff := fun _ => K.contDiff_curve
      periodic := fun _ => K.periodic_curve
      deriv_ne_zero := fun _ t => K.deriv_curve_ne_zero t
      injective := fun i j s t e => by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
          (QuotientAddGroup.eq.1 (K.coe_eq_of_curve_eq e))
        exact ⟨Subsingleton.elim _ _, k, by simp at hk; linarith⟩
      inter_box := by rw [iUnion_const, image_id, image_id]; exact hin }
  classical
  set f : List (Layer m) → A := fun u =>
    if bottom u = 1 then v (relinkType h (Layer.strands u)) else 0 with hf
  have hc : CancelsInverses f := by
    intro pre post i c k hpre hpost hc1
    simp only [hf, bottom_append, bottom_cancelling, bottom_replicate, one_mul]
    split_ifs with hb
    · exact congrArg v (apply_cancelling (relinkType h)
        (fun P h₁ h₂ h₃ => relinkType_family h h₁ h₂ h₃) hc1 hpre hpost hb)
    · rfl
  have hn : HasOrder n f := by
    intro u hu hz
    rw [altSum_eq_sum]
    by_cases hb : bottom u = 1
    · simp only [hf, bottom_subst, hb, if_true]
      exact sum_relinkType_eq_zero h hv u hu hb (by exact_mod_cast hz)
    · simp [hf, bottom_subst, hb]
  have key := htriv f hc hn [] [] (by simp [IsValid]) (by simp [IsValid]) (by simp [zeros])
  simp only [List.nil_append, List.append_nil] at key
  rw [altSum_of_isSigned f (isSigned_ofWord w), altSum_of_isSigned f (isSigned_replicate _)] at key
  simp only [hf, bottom_ofWord, hw, inv_one, bottom_replicate, if_true, strand_eq_strands] at key
  have h₁ : IsStrands (strand w) := strand_eq_strands w ▸ isStrands_strands (Layer.ofWord w)
    (by rw [bottom_ofWord, hw, inv_one]) (isSigned_ofWord w)
  have h₀ : Layer.strands (List.replicate (Layer.ofWord w).length (none : Layer m)) =
      strand ([] : BraidWord m) := by
    funext p z
    simp [Layer.strands, Layer.graph, x_replicate, y_replicate, strand_nil]
  have h₂ : IsStrands (strand ([] : BraidWord m)) := strand_eq_strands ([] : BraidWord m) ▸
    isStrands_strands (Layer.ofWord []) (by simp [Layer.ofWord, bottom]) (isSigned_ofWord [])
  rw [h₀, relinkType_eq h h₁, relinkType_eq h h₂] at key
  have e₁ : (relinkKnot h h₁).type = K.type := Knot.type_eq_of_curve_eq <| funext fun t => by
    show relinked K w (strand w) t = K.curve t
    rcases strand_or_outside h t with ⟨p, z, hz, ht⟩ | ht
    · rw [relinked_strand h _ p hz ht, ht]
    · exact relinked_outside _ ht
  have e₂ : (relinkKnot h h₂).type = K'.type :=
    (relinkType_eq h h₂).symm.trans (relinkType_nil h hin hin' hout hdir)
  rwa [e₁, e₂] at key

omit h in
/-- The move `Mₙ` keeps every invariant of order at most `n`. -/
theorem apply_eq_of_brunnianMove {A : Type*} [AddCommGroup A] {n : ℕ} {v : KnotType → A}
    (hv : IsVassiliev n v) {k k' : KnotType} (hM : BrunnianMove n k k') : v k = v k' := by
  obtain ⟨K, K', rfl, rfl, hin, hin', hout, hdir⟩ := hM
  have hw := bottom_ofWord (brunnianWord n)
  rw [show Layer.ofWord (brunnianWord n) = widen le_rfl (brunnianWord n) by simp [widen],
    bottom_widen_brunnianWord, eq_comm, inv_eq_one] at hw
  refine apply_eq_of_isTrivialUpTo hv hw (fun f hc hn => ?_) hin hin' hout hdir
  have := (isTrivialUpTo_brunnian hc hn n le_rfl).1
  simpa [widen] using this

end Canon.BraidWord
