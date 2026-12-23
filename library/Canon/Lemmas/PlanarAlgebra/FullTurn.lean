import Canon.Lemmas.PlanarAlgebra.WordCalculus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Nested cups and caps, and the full turn

Several cups stacked with increasing positions insert a word followed by its mirror image,
summed over the word; several caps stacked likewise contract a word against a mirror image.
Leading all the strings of a local operator once around it, by such nested cups and caps,
gives back the operator: this is the invariance of the tensor evaluation of planar tangles
under a full turn of a box.
-/

namespace PlanarAlgebraB.WordCalc

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I]

/-- The sum of a function of words over all the words of length `m`. -/
noncomputable def sumW (m : ℕ) (f : List I → W K I) : W K I :=
  ∑ y : Fin m → I, f (List.ofFn y)

/-- The only word of length zero is the empty one. -/
theorem sumW_zero (f : List I → W K I) : sumW 0 f = f [] := by
  simp [sumW]

/-- A word of length `m + 1` is a letter followed by a word of length `m`. -/
theorem sumW_succ (m : ℕ) (f : List I → W K I) :
    sumW (m + 1) f = ∑ c : I, sumW m fun y => f (c :: y) := by
  unfold sumW
  rw [← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  change f (List.ofFn (Fin.cons c y)) = f (c :: List.ofFn y)
  rw [List.ofFn_cons]

/-- Only the values on words of length `m` matter. -/
theorem sumW_congr {m : ℕ} {f g : List I → W K I}
    (h : ∀ y : List I, y.length = m → f y = g y) : sumW m f = sumW m g :=
  Finset.sum_congr rfl fun _ _ => h _ List.length_ofFn

/-- Linear maps commute with sums over words. -/
theorem map_sumW (F : W K I →ₗ[K] W K I) (m : ℕ) (f : List I → W K I) :
    F (sumW m f) = sumW m fun y => F (f y) :=
  map_sum F _ _

/-- Sums over words and over letters commute. -/
theorem sumW_sum_comm (m : ℕ) (f : I → List I → W K I) :
    (sumW m fun y => ∑ c : I, f c y) = ∑ c : I, sumW m (f c) :=
  Finset.sum_comm

/-- A word of length `m + n` is a word of length `m` followed by a word of length `n`. -/
theorem sumW_add (m n : ℕ) (f : List I → W K I) :
    sumW (m + n) f = sumW m fun y => sumW n fun z => f (y ++ z) := by
  induction m generalizing f with
  | zero => rw [Nat.zero_add, sumW_zero]; rfl
  | succ m ih =>
    rw [Nat.add_right_comm, sumW_succ, sumW_succ]
    exact Finset.sum_congr rfl fun c _ => ih _

/-- A sum over words that is supported at one word. -/
theorem sumW_ite_eq [DecidableEq I] {m : ℕ} {v : List I} (hv : v.length = m)
    (f : List I → W K I) : (sumW m fun y => if v = y then f y else 0) = f v := by
  obtain ⟨β, rfl⟩ := exists_ofFn_of_length hv
  unfold sumW
  rw [Finset.sum_eq_single β]
  · exact if_pos rfl
  · intro γ _ hγ
    exact if_neg fun h => hγ (List.ofFn_injective h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype I] in
/-- Reading the values of a colouring from the last point to the first gives the mirror image
of its word. -/
theorem ofFn_comp_rev {m : ℕ} (y : Fin m → I) :
    List.ofFn (fun t => y t.rev) = (List.ofFn y).reverse := by
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- A sum over all words of length `m` may be taken over their mirror images. -/
theorem sumW_reverse (m : ℕ) (f : List I → W K I) :
    (sumW m fun y => f y.reverse) = sumW m f := by
  unfold sumW
  rw [← (Fin.revPerm.arrowCongr (Equiv.refl I)).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  change f (List.ofFn fun t => y t.rev).reverse = f (List.ofFn y)
  rw [ofFn_comp_rev, List.reverse_reverse]

/-- `cups j m`: `m` nested cups, the innermost first, at the positions `j`, `j + 1`, … . -/
noncomputable def cups (j : ℕ) : ℕ → (W K I →ₗ[K] W K I)
  | 0 => LinearMap.id
  | m + 1 => locAt (j + m) 0 cupOp ∘ₗ cups j m

/-- `caps j m`: `m` nested caps, the innermost first, at the positions `j + m - 1`, …, `j`. -/
noncomputable def caps [DecidableEq I] (j : ℕ) : ℕ → (W K I →ₗ[K] W K I)
  | 0 => LinearMap.id
  | m + 1 => caps j m ∘ₗ locAt (j + m) 2 capOp

/-- Nested cups insert, after the first `j` letters, a mirror image of a word followed by the
word, summed over the words of length `m`. -/
theorem cups_apply (j m : ℕ) {u : List I} (hu : u.length = j) (T : W K I) :
    cups j m (wd u * T) = sumW m fun y => wd u * wd y.reverse * wd y * T := by
  induction m with
  | zero => simp [cups, sumW_zero, wd_nil]
  | succ m ih =>
    rw [cups, LinearMap.comp_apply, ih, map_sumW, sumW_succ, ← sumW_sum_comm]
    refine sumW_congr fun y hy => ?_
    have e1 : (wd u * wd y.reverse * wd y * T : W K I) =
        wd (u ++ y.reverse) * 1 * (wd y * T) := by
      simp only [wd_append, mul_assoc, mul_one]
    rw [e1, locAt_mul (j + m) 0 cupOp (wd_mem_Deg' (by simp [hu, hy])) one_mem_Deg, cupOp_one,
      pairElt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.reverse_cons, wd_cons c y, wd_cons c [c]]
    simp only [wd_append, mul_assoc]

/-- Nested cups kill the words that do not reach their position. -/
theorem cups_succ_of_lt (j m : ℕ) {e : ℕ} (he : e < j) {x : W K I} (hx : x ∈ Deg K I e) :
    cups j (m + 1) x = 0 := by
  induction m with
  | zero =>
    rw [cups, LinearMap.comp_apply]
    exact locAt_of_lt _ _ _ (by omega) hx
  | succ m ih => rw [cups, LinearMap.comp_apply, ih, map_zero]

/-- Nested cups insert, after the first `j` letters, a word followed by its mirror image,
summed over the words of length `m`. -/
theorem cups_apply' (j m : ℕ) {u : List I} (hu : u.length = j) (T : W K I) :
    cups j m (wd u * T) = sumW m fun y => wd u * wd y * wd y.reverse * T := by
  rw [cups_apply j m hu, ← sumW_reverse]
  simp only [List.reverse_reverse]

variable [DecidableEq I]

omit [Fintype I] in
/-- Nested caps contract, after the first `j` letters, the mirror image of a word against a
word of the same length: the result is zero unless the two words agree. -/
theorem caps_apply (j m : ℕ) {u r z : List I} (hu : u.length = j) (hr : r.length = m)
    (hz : z.length = m) (T : W K I) :
    caps j m (wd u * wd r.reverse * wd z * T) = if r = z then wd u * T else 0 := by
  induction m generalizing r z with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hr
    obtain rfl := List.length_eq_zero_iff.mp hz
    simp [caps, wd_nil]
  | succ m ih =>
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    obtain ⟨d, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
    have hr' : r.length = m := by simpa using hr
    have hz' : z.length = m := by simpa using hz
    have e1 : (wd u * wd (c :: r).reverse * wd (d :: z) * T : W K I) =
        wd (u ++ r.reverse) * wd [c, d] * (wd z * T) := by
      rw [List.reverse_cons, wd_cons d z, wd_cons c [d]]
      simp only [wd_append, mul_assoc]
    rw [caps, LinearMap.comp_apply, e1,
      locAt_mul (j + m) 2 capOp (wd_mem_Deg' (by simp [hu, hr'])) (wd_mem_Deg' rfl),
      capOp_wd_pair]
    by_cases hcd : c = d
    · subst hcd
      have e2 : (wd (u ++ r.reverse) * (if c = c then 1 else 0) * (wd z * T) : W K I) =
          wd u * wd r.reverse * wd z * T := by
        simp only [if_true, wd_append, mul_assoc, mul_one]
      rw [e2, ih hr' hz']
      simp
    · rw [if_neg hcd, mul_zero, zero_mul, map_zero, if_neg]
      intro h
      exact hcd (List.cons.inj h).1

omit [Fintype I] in
/-- Nested caps contract the mirror image of a word against a combination of words of the same
length, and leave the coefficient of the word. -/
theorem caps_apply_mem (j m : ℕ) {u r : List I} (hu : u.length = j) (hr : r.length = m)
    {Y : W K I} (hY : Y ∈ Deg K I m) (T : W K I) :
    caps j m (wd u * wd r.reverse * Y * T) = cf r Y • (wd u * T) := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨z, hz, rfl⟩ := hY
    rw [caps_apply j m hu hr hz, cf_wd]
    by_cases h : r = z
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), zero_smul]
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => simp only [mul_add, add_mul, map_add, hy, hz, cf_add, add_smul]
  | smul c y _ hy =>
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy, cf_smul, mul_smul]

omit [Fintype I] in
/-- Nested caps split into an inner and an outer family. -/
theorem caps_add (j m n : ℕ) :
    (caps j (m + n) : W K I →ₗ[K] W K I) = caps j m ∘ₗ caps (j + m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change caps j (m + n) ∘ₗ locAt (j + (m + n)) 2 capOp = _
    rw [ih, caps, LinearMap.comp_assoc, add_assoc]

/-- The full turn: an operator on `k` letters, with all its strings led once around it by
nested cups and caps, is the operator itself. -/
theorem fullTurn (i k : ℕ) {G : W K I →ₗ[K] W K I} (hG : MapsDeg G k k) :
    caps i (k + k) ∘ₗ locAt (i + (k + k)) k G ∘ₗ cups (i + k) (k + k) = locAt i k G := by
  apply ext_wd
  intro w
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases h : i + k ≤ w.length
  · obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i k w h
    have e0 : (wd (u ++ v ++ t) : W K I) = wd (u ++ v) * wd t := wd_append _ _
    have e0' : (wd (u ++ v ++ t) : W K I) = wd u * wd v * wd t := by
      simp only [wd_append]
    rw [e0', locAt_wd_mul i k G u v t hu hv, ← e0', e0,
      cups_apply (i + k) (k + k) (by simp [hu, hv]), sumW_add, map_sumW, map_sumW]
    have key : ∀ y : List I, y.length = k →
        caps i (k + k) (locAt (i + (k + k)) k G (sumW k fun z =>
          wd (u ++ v) * wd (y ++ z).reverse * wd (y ++ z) * wd t)) =
        if v.reverse = y then wd u * G (wd v) * wd t else 0 := by
      intro y hy
      rw [map_sumW, map_sumW]
      have term : ∀ z : List I, z.length = k →
          caps i (k + k) (locAt (i + (k + k)) k G
            (wd (u ++ v) * wd (y ++ z).reverse * wd (y ++ z) * wd t)) =
          if v.reverse = y then cf z (G (wd v)) • (wd u * wd z * wd t) else 0 := by
        intro z hz
        have e1 : (wd (u ++ v) * wd (y ++ z).reverse * wd (y ++ z) * wd t : W K I) =
            wd (u ++ v ++ z.reverse) * wd y.reverse * (wd y * wd z * wd t) := by
          rw [List.reverse_append]
          simp only [wd_append, mul_assoc]
        have e2 : (wd (u ++ v ++ z.reverse) * G (wd y.reverse) * (wd y * wd z * wd t) : W K I) =
            wd (u ++ v) * wd z.reverse * G (wd y.reverse) * (wd y * wd z * wd t) := by
          simp only [wd_append, mul_assoc]
        have e3 : (wd (u ++ v) * (wd y * wd z * wd t) : W K I) =
            wd u * wd v.reverse.reverse * wd y * (wd z * wd t) := by
          rw [List.reverse_reverse]
          simp only [wd_append, mul_assoc]
        rw [e1, locAt_mul (i + (k + k)) k G (wd_mem_Deg' (by simp [hu, hv, hz]))
          (wd_mem_Deg' (by simp [hy])), e2, caps_add, LinearMap.comp_apply,
          caps_apply_mem (i + k) k (by simp [hu, hv]) hz (hG _ (by simp [hy])), map_smul, e3,
          caps_apply i k hu (by simp [hv]) hy]
        by_cases hvy : v.reverse = y
        · subst hvy
          rw [if_pos rfl, if_pos rfl, List.reverse_reverse]
          simp only [mul_assoc]
        · rw [if_neg hvy, if_neg hvy, smul_zero]
      rw [sumW_congr term]
      by_cases hvy : v.reverse = y
      · rw [if_pos hvy]
        simp only [if_pos hvy]
        conv_rhs => rw [Deg_expand (hG v hv)]
        unfold sumW
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg hvy]
        unfold sumW
        exact Finset.sum_const_zero
    rw [sumW_congr key, sumW_ite_eq (by simp [hv])]
  · rw [locAt_of_lt i k G (by omega) (wd_mem_Deg w)]
    rcases k with _ | k
    · change caps i 0 (locAt (i + 0) 0 G (cups (i + 0) 0 (wd w))) = 0
      simp only [cups, caps, LinearMap.id_apply, Nat.add_zero]
      exact locAt_of_lt i 0 G (by omega) (wd_mem_Deg w)
    · change caps i (k + 1 + (k + 1)) (locAt (i + (k + 1 + (k + 1))) (k + 1) G
        (cups (i + (k + 1)) (k + 1 + k + 1) (wd w))) = 0
      rw [cups_succ_of_lt _ _ (by omega) (wd_mem_Deg w), map_zero, map_zero]

omit [Fintype I] in
/-- Nested caps contract a combination of words against a word of the same length, and leave
the coefficient of the mirror image of the word. -/
theorem caps_apply_mem' (j m : ℕ) {u z : List I} (hu : u.length = j) (hz : z.length = m)
    {Y : W K I} (hY : Y ∈ Deg K I m) (T : W K I) :
    caps j m (wd u * Y * wd z * T) = cf z.reverse Y • (wd u * T) := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨x, hx, rfl⟩ := hY
    have e : (wd x : W K I) = wd x.reverse.reverse := by rw [List.reverse_reverse]
    rw [e, caps_apply j m hu (by simp [hx]) hz, ← e, cf_wd]
    by_cases h : x.reverse = z
    · subst h; simp
    · rw [if_neg h, if_neg, zero_smul]
      intro h'
      exact h (by rw [h', List.reverse_reverse])
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => simp only [mul_add, add_mul, map_add, hy, hz, cf_add, add_smul]
  | smul c y _ hy =>
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy, cf_smul, mul_smul]

/-- The full turn in the other direction: an operator on `k` letters, with all its strings led
once around it the other way, is the operator itself on the words that reach past it. -/
theorem fullTurn' (i k : ℕ) {G : W K I →ₗ[K] W K I} (hG : MapsDeg G k k) {e : ℕ}
    (he : i + k ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    caps (i + k) (k + k) (locAt (i + (k + k)) k G (cups i (k + k) x)) = locAt i k G x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i k w (by omega)
    have e0 : (wd (u ++ v ++ t) : W K I) = wd u * (wd v * wd t) := by
      simp only [wd_append, mul_assoc]
    have e0' : (wd (u ++ v ++ t) : W K I) = wd u * wd v * wd t := by
      simp only [wd_append]
    rw [e0', locAt_wd_mul i k G u v t hu hv, ← e0', e0, cups_apply' i (k + k) hu, sumW_add,
      map_sumW, map_sumW]
    have key : ∀ y : List I, y.length = k →
        caps (i + k) (k + k) (locAt (i + (k + k)) k G (sumW k fun z =>
          wd u * wd (y ++ z) * wd (y ++ z).reverse * (wd v * wd t))) =
        cf y (G (wd v)) • (wd u * wd y * wd t) := by
      intro y hy
      rw [map_sumW, map_sumW]
      have term : ∀ z : List I, z.length = k →
          caps (i + k) (k + k) (locAt (i + (k + k)) k G
            (wd u * wd (y ++ z) * wd (y ++ z).reverse * (wd v * wd t))) =
          if v.reverse = z then cf y (G (wd z.reverse)) • (wd u * wd y * wd t) else 0 := by
        intro z hz
        have e1 : (wd u * wd (y ++ z) * wd (y ++ z).reverse * (wd v * wd t) : W K I) =
            wd (u ++ y ++ z) * wd z.reverse * (wd y.reverse * wd v * wd t) := by
          rw [List.reverse_append]
          simp only [wd_append, mul_assoc]
        have e2 : (wd (u ++ y ++ z) * G (wd z.reverse) * (wd y.reverse * wd v * wd t) : W K I) =
            wd (u ++ y ++ z) * G (wd z.reverse) * wd y.reverse * (wd v * wd t) := by
          simp only [mul_assoc]
        have e3 : (wd (u ++ y ++ z) * (wd v * wd t) : W K I) =
            wd (u ++ y) * wd z.reverse.reverse * wd v * wd t := by
          rw [List.reverse_reverse]
          simp only [wd_append, mul_assoc]
        rw [e1, locAt_mul (i + (k + k)) k G (wd_mem_Deg' (by simp [hu, hy, hz]))
          (wd_mem_Deg' (by simp [hz])), e2, caps_add, LinearMap.comp_apply,
          caps_apply_mem' (i + k + k) k (by simp [hu, hy, hz]; omega) (by simp [hy])
            (hG _ (by simp [hz])), map_smul, e3,
          caps_apply (i + k) k (by simp [hu, hy]) (by simp [hz]) hv, List.reverse_reverse]
        by_cases hvz : v.reverse = z
        · subst hvz
          rw [if_pos rfl, if_pos (List.reverse_reverse v)]
          simp only [wd_append, mul_assoc]
        · rw [if_neg hvz, if_neg, smul_zero]
          intro h'
          exact hvz (by rw [← h', List.reverse_reverse])
      rw [sumW_congr term, sumW_ite_eq (by simp [hv]), List.reverse_reverse]
    rw [sumW_congr key]
    conv_rhs => rw [Deg_expand (hG v hv)]
    unfold sumW
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

end PlanarAlgebraB.WordCalc
