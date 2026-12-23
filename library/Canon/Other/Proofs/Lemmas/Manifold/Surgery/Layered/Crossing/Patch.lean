import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.NormalForm

/-!
# Changing functions along crossings

A function of the time on the core of a band is changed where the core is at most a given height
in a band which it crosses along fibres: there it is given, crossing by crossing, as a function of
the height. If the two functions agree just beyond that height the result is smooth.

## Main definitions

* `SignedBand.Crossings.patch R f g`: the changed function.

## Main results

* `SignedBand.Crossings.contDiff_patch`: it is smooth, also in families.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SignedBand.Crossings

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {a b : SignedBand F} (C : Crossings a b) {X : Type*} {R : ℝ}

/-- Near which crossing, and in which period, the height `p` is taken. -/
def moment (q : Fin C.num × ℤ × ℝ) : ℝ := C.time q.1 q.2.2 + q.2.1

theorem injective_moment : Injective C.moment := by
  rintro ⟨l, n, p⟩ ⟨l', n', p'⟩ h
  obtain ⟨h1, h2, h3⟩ := C.time_injective (l := l) (l' := l') (p := p) (p' := p') (n := n - n')
    (by simp only [moment] at h; push_cast; linarith)
  rw [h1, h2, sub_eq_zero.1 h3]

/-- The function `g` changed to `f l` at height at most `R` near the crossing `l`. -/
def patch (R : ℝ) (f : Fin C.num → ℝ → X) (g : ℝ → X) : ℝ → X :=
  extend C.moment (fun q => if |q.2.2| ≤ R then f q.1 q.2.2 else g (C.moment q)) g

variable {f : Fin C.num → ℝ → X} {g : ℝ → X}

theorem patch_time (l : Fin C.num) (n : ℤ) {p : ℝ} (hp : |p| ≤ R) :
    C.patch R f g (C.time l p + n) = f l p := by
  rw [patch, show C.time l p + n = C.moment (l, n, p) from rfl, C.injective_moment.extend_apply,
    if_pos hp]

theorem patch_eq_right {t : ℝ} (h : ∀ l (n : ℤ) p, t = C.time l p + n → R < |p|) :
    C.patch R f g t = g t := by
  by_cases ht : ∃ q, C.moment q = t
  · obtain ⟨q, rfl⟩ := ht
    rw [patch, C.injective_moment.extend_apply, if_neg (h q.1 q.2.1 q.2.2 rfl).not_ge]
  · exact extend_apply' _ _ _ ht

theorem patch_time_of_agree (l : Fin C.num) (n : ℤ) {p : ℝ}
    (h : R < |p| → f l p = g (C.time l p + n)) : C.patch R f g (C.time l p + n) = f l p := by
  rw [patch, show C.time l p + n = C.moment (l, n, p) from rfl, C.injective_moment.extend_apply]
  split_ifs with hp
  · rfl
  · exact (h (not_le.1 hp)).symm

theorem periodic_patch (hg : Periodic g 1) : Periodic (C.patch R f g) 1 := fun t => by
  by_cases ht : ∃ l p, ∃ n : ℤ, t = C.time l p + n
  · obtain ⟨l, p, n, rfl⟩ := ht
    rw [show C.time l p + n + 1 = C.time l p + ((n + 1 : ℤ) : ℝ) by push_cast; ring]
    by_cases hp : |p| ≤ R
    · rw [C.patch_time l _ hp, C.patch_time l _ hp]
    · have h : ∀ (k : ℤ) l' (n' : ℤ) p', C.time l p + k = C.time l' p' + n' → R < |p'| :=
        fun k l' n' p' e => by
          obtain ⟨-, rfl, -⟩ := C.time_injective (l := l') (l' := l) (p := p') (p' := p)
            (n := n' - k) (by push_cast; linarith)
          exact not_le.1 hp
      rw [C.patch_eq_right (h _), C.patch_eq_right (h _), Int.cast_add, Int.cast_one, ← add_assoc,
        hg]
  · rw [C.patch_eq_right fun l n p e => absurd ⟨l, p, n, e⟩ ht,
      C.patch_eq_right fun l n p e => absurd ⟨l, p, n - 1, by push_cast; linarith⟩ ht, hg]

/-- The height in the band of the core at a time. -/
def height (_ : Crossings a b) (t : ℝ) : ℝ := bandHeight b.band (a.band (t, 0))

theorem height_time (l : Fin C.num) (p : ℝ) (n : ℤ) : C.height (C.time l p + n) = p := by
  rw [height, C.band_time_add, b.isAnnularBand.bandHeight_apply]

/-- The middle part of a band is closed. -/
theorem isClosed_middle [T2Space F] (b : SignedBand F) (R : ℝ) :
    IsClosed (b.band '' (univ ×ˢ Icc (-R) R)) :=
  (b.isAnnularBand.isCompact_image (-R) R).isClosed

/-- At the height at most `R` near a crossing, or off the middle part of the band. -/
theorem near_or_out (R : ℝ) (t : ℝ) :
    (∃ l p, ∃ n : ℤ, t = C.time l p + n ∧ |p| ≤ R) ∨
      a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-R) R) := by
  by_contra h
  obtain ⟨h1, ⟨x, p⟩, hp, hxp⟩ := not_or.1 h |>.imp_right not_not.1
  obtain ⟨l, p', n, rfl⟩ := C.exists_time t ⟨_, hxp⟩
  rw [C.band_time_add] at hxp
  obtain rfl : p = p' := (b.isAnnularBand.injective_mod _ _ hxp).1
  exact h1 ⟨l, p, n, rfl, abs_le.2 hp.2⟩

theorem lt_abs_of_out {t : ℝ} (h : a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-R) R)) (l : Fin C.num)
    (n : ℤ) (p : ℝ) (e : t = C.time l p + n) : R < |p| :=
  not_le.1 fun hp => h ⟨(C.place l, p), ⟨trivial, abs_le.1 hp⟩, by rw [e, C.band_time_add]⟩

theorem eventually_out [T2Space F] {t : ℝ} (h : a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-R) R)) :
    ∀ᶠ s in 𝓝 t, a.band (s, 0) ∉ b.band '' (univ ×ˢ Icc (-R) R) :=
  ((isClosed_middle b R).isOpen_compl.preimage
    (a.isAnnularBand.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).mem_nhds h

/-- Off the middle part of the band the function is unchanged. -/
theorem eventuallyEq_right [T2Space F] {t : ℝ}
    (h : a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-R) R)) : C.patch R f g =ᶠ[𝓝 t] g := by
  filter_upwards [eventually_out h] with s hs
  exact C.patch_eq_right fun l n p => C.lt_abs_of_out hs l n p

theorem eventually_time (l : Fin C.num) (n : ℤ) (p : ℝ) {U : Set ℝ} (hU : U ∈ 𝓝 p) :
    ∀ᶠ s in 𝓝 (C.time l p + n), ∃ p' ∈ U, s = C.time l p' + n := by
  have hd : HasStrictDerivAt (fun p => C.time l p + (n : ℝ)) (deriv (C.time l) p) p :=
    ((C.contDiff_time l).contDiffAt.hasStrictDerivAt (by simp)).add_const _
  rw [← hd.map_nhds_eq (C.deriv_time_ne_zero l p), eventually_map]
  filter_upwards [hU] with p' hp' using ⟨p', hp', rfl⟩

/-- Near a crossing the function is given by the height. -/
theorem eventuallyEq_left (l : Fin C.num) (n : ℤ) {p : ℝ} (hp : |p| ≤ R)
    (hfg : ∀ p, R < |p| → |p| < R + 1 → f l p = g (C.time l p + n)) :
    C.patch R f g =ᶠ[𝓝 (C.time l p + n)] fun s => f l (C.height s) := by
  filter_upwards [C.eventually_time l n p
    ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |p| < R + 1 by linarith))] with s ⟨p', hp', hs⟩
  subst hs
  rw [C.patch_time_of_agree l n fun h => hfg p' h hp', C.height_time]

/-- The height is smooth where the core is in the band. -/
theorem contDiffAt_height (l : Fin C.num) (n : ℤ) (p : ℝ) :
    ContDiffAt ℝ ∞ C.height (C.time l p + n) :=
  b.isAnnularBand.contDiffAt_height_comp a.core
    (show a.band (_, 0) ∈ range b.band from ⟨_, (C.band_time_add l p n).symm⟩)

theorem deriv_height_mul (l : Fin C.num) (n : ℤ) (p : ℝ) :
    deriv C.height (C.time l p + n) * deriv (C.time l) p = 1 := by
  have h1 : HasDerivAt (fun x => C.time l x + (n : ℝ)) (deriv (C.time l) p) p :=
    (((C.contDiff_time l).differentiable (by simp) p).hasDerivAt).add_const _
  have h2 := ((C.contDiffAt_height l n p).differentiableAt (by simp)).hasDerivAt.comp p h1
  exact h2.unique ((hasDerivAt_id p).congr_of_eventuallyEq
    (.of_forall fun x => C.height_time l x n))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A patched function is smooth, also in families. -/
theorem contDiff_patch [T2Space F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin C.num → ℝ → X} {g : E → ℝ → X}
    (hf : ∀ l, ContDiff ℝ ∞ fun q : E × ℝ => f q.1 l q.2) (hg : ContDiff ℝ ∞ (uncurry g))
    (hfg : ∀ e l p (n : ℤ), R < |p| → |p| < R + 1 → f e l p = g e (C.time l p + n)) :
    ContDiff ℝ ∞ (uncurry fun e => C.patch R (f e) (g e)) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨e, t⟩ => ?_
  rcases C.near_or_out R t with ⟨l, p, n, rfl, hp⟩ | h
  · refine ((hf l).contDiffAt.comp (e, C.time l p + n)
      (contDiffAt_fst.prodMk
        ((C.contDiffAt_height l n p).comp
          (e, C.time l p + n) contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (C.eventually_time l n p
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (show |p| < R + 1 by linarith)))]
      with ⟨e', s⟩ ⟨p', hp', hs⟩
    simp only at hs
    subst hs
    simp only [comp_apply, uncurry]
    rw [C.patch_time_of_agree l n fun h => hfg e' l p' n h hp', C.height_time]
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (eventually_out h)] with ⟨e', s⟩ hs
    exact C.patch_eq_right fun l n p => C.lt_abs_of_out hs l n p

end Canon.SignedBand.Crossings
