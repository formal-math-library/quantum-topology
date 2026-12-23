import Canon.Other.Proofs.Lemmas.Braid.Braiding.Active
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Slopes
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# The pushed family of a cutting

At time `s` every piece of a cutting is pushed across the origin by `s` times its profile and
lifted by `s` times its profile times its height, a power of a large number with the sign of its
side.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Braiding

open Link (planeCross)

theorem contDiff_curve_two (L : Link) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ fun t => L.curve i t 2 :=
  (contDiff_euclidean.1 (L.smooth i)) 2

theorem differentiable_shadow (L : Link) (i : Fin L.numComponents) :
    Differentiable ℝ (L.shadow i) :=
  (L.contDiff_shadow_infty i).differentiable (by simp)

theorem dslope_shadow_add_int (L : Link) (i : Fin L.numComponents) (a b : ℝ) (m : ℤ) :
    dslope (L.shadow i) (a + m) (b + m) = dslope (L.shadow i) a b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, dslope_same, L.deriv_shadow_add_int]
  · rw [dslope_of_ne _ hne, dslope_of_ne _ (by simpa using hne), slope_def_module,
      slope_def_module, L.shadow_add_int, L.shadow_add_int, add_sub_add_right_eq_sub]

theorem shadow_sub_int (L : Link) (i : Fin L.numComponents) (t : ℝ) (m : ℤ) :
    L.shadow i (t - m) = L.shadow i t :=
  by simpa [sub_eq_add_neg] using L.shadow_add_int i t (-m)

namespace Cutting

variable {L : Link} {ι : Type} [Fintype ι] (C : Cutting L ι) (e ℓ K s : ℝ)

/-- The sign of the side of a piece. -/
def side (k : ι) : ℝ := if C.over k then 1 else -1

/-- The height of the lift of a piece. -/
def height (k : ι) : ℝ := C.side k * K ^ (C.rank k + 1)

/-- The push of the shadow. -/
def shadowPush (i : Fin L.numComponents) (t : ℝ) : ℝ × ℝ :=
  ∑ k with C.comp k = i, C.profile e ℓ k t • push (C.dir k) (L.shadow i t)

/-- The lift. -/
def lift (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  ∑ k with C.comp k = i, C.profile e ℓ k t * C.height K k

/-- The shadow at time `s`. -/
def movedShadow (i : Fin L.numComponents) (t : ℝ) : ℝ × ℝ :=
  L.shadow i t + s • C.shadowPush e ℓ i t

/-- The height at time `s`. -/
def movedHeight (i : Fin L.numComponents) (t : ℝ) : ℝ := L.curve i t 2 + s * C.lift e ℓ K i t

/-- The curves at time `s`. -/
def moved (i : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(C.movedShadow e ℓ s i t).1, (C.movedShadow e ℓ s i t).2, C.movedHeight e ℓ K s i t]

variable {C e ℓ K s} {i j : Fin L.numComponents}

theorem moved_zero (i : Fin L.numComponents) : C.moved e ℓ K 0 i = L.curve i := by
  funext t
  ext m
  fin_cases m <;> simp [moved, movedShadow, movedHeight, Link.shadow]

theorem moved_periodic (i : Fin L.numComponents) : Periodic (C.moved e ℓ K s i) 1 := fun t => by
  simp [moved, movedShadow, movedHeight, shadowPush, lift, L.periodic i t, L.shadow_periodic i t,
    periodic_periodize (C.lo _ - C.w) (C.bump e ℓ _) t, profile]

theorem eq_of_moved_eq {a b : ℝ} (h : C.moved e ℓ K s i a = C.moved e ℓ K s j b) :
    C.movedShadow e ℓ s i a = C.movedShadow e ℓ s j b ∧
      C.movedHeight e ℓ K s i a = C.movedHeight e ℓ K s j b := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [moved] at h0 h1 h2
  exact ⟨Prod.ext h0 h1, h2⟩

variable (h : C.Admissible e ℓ)
include h

omit [Fintype ι] in
theorem Admissible.differentiable_profile (k : ι) : Differentiable ℝ (C.profile e ℓ k) :=
  (h.contDiff_profile k).differentiable (by simp)

theorem Admissible.contDiff_moved (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (uncurry fun u => C.moved e ℓ K u i) := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => C.movedShadow e ℓ p.1 i p.2 :=
    ((L.contDiff_shadow_infty i).comp contDiff_snd).add (contDiff_fst.smul
      ((ContDiff.sum fun k _ => (h.contDiff_profile k).smul
        ((contDiff_push _).comp (L.contDiff_shadow_infty i))).comp contDiff_snd))
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => C.movedHeight e ℓ K p.1 i p.2 :=
    ((contDiff_curve_two L i).comp contDiff_snd).add (contDiff_fst.mul
      ((ContDiff.sum fun k _ => (h.contDiff_profile k).mul contDiff_const).comp contDiff_snd))
  refine contDiff_euclidean.2 fun m => ?_
  fin_cases m
  · simpa [uncurry, moved] using! hq.fst
  · simpa [uncurry, moved] using! hq.snd
  · simpa [uncurry, moved] using! hz

theorem Admissible.dslope_movedShadow (i : Fin L.numComponents) (a b : ℝ) :
    dslope (C.movedShadow e ℓ s i) a b = dslope (L.shadow i) a b + s • ∑ k with C.comp k = i,
      dslope (fun x => C.profile e ℓ k x • push (C.dir k) (L.shadow i x)) a b := by
  have hd : ∀ k, DifferentiableAt ℝ
      (fun x => C.profile e ℓ k x • push (C.dir k) (L.shadow i x)) a := fun k =>
    (h.differentiable_profile k a).smul
      (HasDerivAt.push (differentiable_shadow L i a).hasDerivAt _).differentiableAt
  have hs := DifferentiableAt.fun_sum (u := Finset.univ.filter (C.comp · = i)) fun k _ => hd k
  rw [show C.movedShadow e ℓ s i = fun x => L.shadow i x + s • ∑ k with C.comp k = i,
      C.profile e ℓ k x • push (C.dir k) (L.shadow i x) from rfl,
    dslope_fun_add (differentiable_shadow L i a) (hs.fun_const_smul s), dslope_fun_const_smul hs,
    dslope_fun_sum _ fun k _ => hd k]

theorem Admissible.dslope_movedHeight (i : Fin L.numComponents) (a b : ℝ) :
    dslope (C.movedHeight e ℓ K s i) a b = dslope (fun x => L.curve i x 2) a b +
      s * ∑ k with C.comp k = i, dslope (C.profile e ℓ k) a b * C.height K k := by
  have hd : ∀ k, DifferentiableAt ℝ (fun x => C.height K k • C.profile e ℓ k x) a := fun k =>
    (h.differentiable_profile k a).fun_const_smul _
  have hs := DifferentiableAt.fun_sum (u := Finset.univ.filter (C.comp · = i)) fun k _ => hd k
  rw [show C.movedHeight e ℓ K s i = fun x => L.curve i x 2 + s • ∑ k with C.comp k = i,
      C.height K k • C.profile e ℓ k x from funext fun x => by
        simp [movedHeight, lift, mul_comm (C.height K _)],
    dslope_fun_add ((contDiff_curve_two L i).differentiable (by simp) a) (hs.fun_const_smul s),
    dslope_fun_const_smul hs, dslope_fun_sum _ fun k _ => hd k]
  rw [smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dslope_fun_const_smul (h.differentiable_profile k a), smul_eq_mul, mul_comm]

omit [Fintype ι] in
theorem Admissible.dslope_profile_eq_zero {k : ι} {a b : ℝ} (ha : C.profile e ℓ k a = 0)
    (hb : C.profile e ℓ k b = 0) : dslope (C.profile e ℓ k) a b = 0 := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]
    exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
      rw [ha]; exact (h.profile_mem k x).1)
  · simp [dslope_of_ne _ hne, slope_def_field, ha, hb]

theorem Admissible.deriv_moved_ne_zero {a : ℝ}
    (hne : ¬(dslope (C.movedShadow e ℓ s i) a a = 0 ∧
      dslope (C.movedHeight e ℓ K s i) a a = 0)) :
    deriv (C.moved e ℓ K s i) a ≠ 0 := fun h0 => by
  have hd : DifferentiableAt ℝ (C.moved e ℓ K s i) a :=
    (((h.contDiff_moved (K := K) i).comp (contDiff_prodMk_right s)).differentiable (by simp)) a
  have hm := hd.hasDerivAt
  rw [h0] at hm
  have key : ∀ m : Fin 3, HasDerivAt (fun t => C.moved e ℓ K s i t m) 0 a := fun m =>
    (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt a hm
  refine hne ⟨?_, ?_⟩ <;> rw [dslope_same]
  · exact ((key 0).prodMk (key 1)).deriv.trans (by simp)
  · exact (key 2).deriv

end Cutting

end Canon.Braiding
