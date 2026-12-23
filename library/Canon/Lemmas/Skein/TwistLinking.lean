/-
The total linking integral of a family of bands after a twist of the framing of one component.
-/
import Canon.Skein.FramingTwistAt
import Canon.Lemmas.Skein.FramingTwistAt
import Canon.Lemmas.Topology.CircleDegree

/-!
# The total linking integral and a twist of the framing of one component

A framed oriented link of `ℝ³` is given by a family of bands; the total linking integral of the
family is the sum over all pairs of bands of the Gauss linking integrals of an edge of the first
band and an edge of the second.  If the band of one component is replaced by a band with the
same centre line, run in the same direction, the terms of two different bands do not change, so
the total linking integral changes by as much as the framing integral.  A positive twist of the
framing of one component adds `4π`.

## Main results

* `Skein.IsBandFamily.exists_core_lift`: if a band takes the place of a band of a family and its
  centre line lies on the centre line of the old band, then its centre line is the old centre
  line run through by a continuous function `θ` with `θ (s + 1) = θ s + d` for an integer `d`.
* `Skein.IsBandFamily.exists_core_reparam`: if moreover the centre line is run in the same
  direction, then `d = 1`.
* `Skein.IsBandFamily.totalLinkingIntegral_update_sub`: then the total linking integral changes
  by as much as the framing integral.
* `Skein.totalLinkingIntegral_update_of_isFramingTwistAt`: a positive twist of the framing of one
  component of a framed oriented link of `ℝ³` adds `4π` to the total linking integral.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n} {a : ℝ × ℝ → M}

/-- **The centre line of a new band on the centre line of the old one.**  Let the band `a` take
the place of the `k`-th band of a family of bands `b`, and let every point of the centre line of
`a` lie on the centre line of `b k`.  Then there is a continuous function `θ` with
`θ (s + 1) = θ s + d` for an integer `d` such that `a (s, 0) = b k (θ s, 0)`. -/
theorem IsBandFamily.exists_core_lift (hb : IsBandFamily I b)
    (hb' : IsBandFamily I (Function.update b k a)) (h : ∀ s, ∃ x, a (s, 0) = b k (x, 0)) :
    ∃ (θ : ℝ → ℝ) (d : ℤ), Continuous θ ∧ (∀ s, θ (s + 1) = θ s + d) ∧
      ∀ s, a (s, 0) = b k (θ s, 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  set γ' : C(Circle, M) := (hb.annulus k).comp AnnulusCore.core with hγ'def
  set γ : C(Circle, M) := (hb'.annulus k).comp AnnulusCore.core with hγdef
  have hγ' : ∀ s, γ' (Circle.exp (2 * Real.pi * s)) = b k (s, 0) :=
    fun s => hb.annulus_exp k s ⟨0, h0⟩
  have hγ : ∀ s, γ (Circle.exp (2 * Real.pi * s)) = a (s, 0) := fun s => by
    have := hb'.annulus_exp k s ⟨0, h0⟩
    rwa [Function.update_self] at this
  have hinj : Function.Injective γ' := (hb.annulus_injective k).comp fun z w hzw => by
    simpa [AnnulusCore.core_apply] using hzw
  have hemb : Topology.IsEmbedding γ' := (γ'.continuous.isClosedEmbedding hinj).isEmbedding
  have hmem : ∀ z, γ z ∈ range γ' := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨x, hx⟩ := h (t / (2 * Real.pi))
    refine ⟨Circle.exp (2 * Real.pi * x), ?_⟩
    rw [hγ', ← hx, ← hγ, mul_div_cancel₀ t hpi]
  let e := hemb.toHomeomorph
  let f : C(Circle, Circle) := ⟨fun z => e.symm ⟨γ z, hmem z⟩,
    e.symm.continuous.comp (γ.continuous.subtype_mk hmem)⟩
  have hf : ∀ z, γ' (f z) = γ z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨γ z, hmem z⟩)
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨d, hd⟩ := Circle.exists_int_of_lift F.continuous hF
  refine ⟨fun s => F (2 * Real.pi * s) / (2 * Real.pi), d, by fun_prop, fun s => ?_, fun s => ?_⟩
  · show F (2 * Real.pi * (s + 1)) / (2 * Real.pi) = F (2 * Real.pi * s) / (2 * Real.pi) + d
    rw [mul_add, mul_one, hd]
    field_simp
  · show a (s, 0) = b k (F (2 * Real.pi * s) / (2 * Real.pi), 0)
    rw [← hγ, ← hf, ← hF, ← hγ', mul_div_cancel₀ _ hpi]

/-- **The centre line of a new band, run in the same direction.**  Let the band `a` take the
place of the `k`-th band of a family of bands `b`, and let the centre line of `a` be the centre
line of `b k` run through by a strictly increasing function.  Then it is the centre line of `b k`
run through by a continuous function `θ` with `θ (s + 1) = θ s + 1`: once around, in the same
direction. -/
theorem IsBandFamily.exists_core_reparam (hb : IsBandFamily I b)
    (hb' : IsBandFamily I (Function.update b k a)) {ρ : ℝ → ℝ} (hρ : StrictMono ρ)
    (h : ∀ s, a (s, 0) = b k (ρ s, 0)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s, θ (s + 1) = θ s + 1) ∧ ∀ s, a (s, 0) = b k (θ s, 0) := by
  obtain ⟨θ, d, hθc, hd, hθ⟩ := hb.exists_core_lift hb' fun s => ⟨ρ s, h s⟩
  -- values of `θ` which differ by an integer are taken at points which differ by an integer
  have key : ∀ s s' : ℝ, (∃ m : ℤ, θ s' = θ s + m) → ∃ m : ℤ, s' = s + m := by
    rintro s s' ⟨m, hm⟩
    have e : Function.update b k a k (s, 0) = Function.update b k a k (s', 0) := by
      rw [Function.update_self, hθ s, hθ s', hm, hb.apply_add_int]
    exact (hb'.2.2.2.1 k k s 0 s' 0 (by simp) (by simp) e).2.2
  have hint : ∀ s, ∃ m : ℤ, ρ s - θ s = m := fun s => by
    obtain ⟨-, -, m, hm⟩ := hb.2.2.2.1 k k (θ s) 0 (ρ s) 0 (by simp) (by simp)
      ((hθ s).symm.trans (h s))
    exact ⟨m, by rw [hm]; ring⟩
  have hdm : ∀ (m : ℤ) (s : ℝ), θ (s + m) = θ s + m * d := by
    intro m
    induction m using Int.induction_on with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      have := hd (s + m)
      push_cast at ih ⊢
      rw [← add_assoc, this, ih]
      ring
    | pred m ih =>
      intro s
      have := hd (s + (-(m : ℝ) - 1))
      rw [show s + (-(m : ℝ) - 1) + 1 = s + ((-m : ℤ) : ℝ) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  -- the degree is not zero: a function of period `1` takes the same value at two points at
  -- distance `1 / 2`
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hφ : Continuous fun s => θ (s + 1 / 2) - θ s := by fun_prop
    have h1 : θ (1 / 2 + 1 / 2) - θ (1 / 2) = -(θ (0 + 1 / 2) - θ 0) := by
      have := hd 0
      norm_num at this ⊢
      linarith
    have hmem : (0 : ℝ) ∈ uIcc (θ (0 + 1 / 2) - θ 0) (θ (1 / 2 + 1 / 2) - θ (1 / 2)) := by
      rw [h1, mem_uIcc]
      rcases le_total 0 (θ (0 + 1 / 2) - θ 0) with hx | hx
      · exact Or.inr ⟨by linarith, hx⟩
      · exact Or.inl ⟨hx, by linarith⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := 1 / 2) hφ.continuousOn hmem
    obtain ⟨m, hm⟩ := key s (s + 1 / 2) ⟨0, by simp only [Int.cast_zero, add_zero]; linarith⟩
    have h2 : (2 : ℝ) * m = 1 := by linarith
    have h3 : 2 * m = 1 := by exact_mod_cast h2
    omega
  have hinj : Function.Injective θ := by
    intro s s' hss
    obtain ⟨m, hm⟩ := key s s' ⟨0, by simp [hss]⟩
    have h1 := hdm m s
    rw [← hm, ← hss] at h1
    have h2 : (m : ℝ) * d = 0 := by linarith
    have h3 : m * d = 0 := by exact_mod_cast h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [hm, h4]
      simp
    · exact absurd h4 hd0
  rcases hθc.strictMono_of_inj hinj with hmono | hanti
  · -- increasing: the degree is positive, and at most one by the intermediate value theorem
    have h1 := hd 0
    rw [zero_add] at h1
    have hpos : θ 0 < θ 1 := hmono zero_lt_one
    have hd1 : (1 : ℝ) ≤ d := by
      have : (0 : ℝ) < d := by linarith
      have : 0 < d := by exact_mod_cast this
      exact_mod_cast this
    have hmem : θ 0 + 1 ∈ Icc (θ 0) (θ 1) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc (zero_le_one' ℝ) hθc.continuousOn hmem
    obtain ⟨m, hm⟩ := key 0 s ⟨1, by rw [hs1]; simp⟩
    rw [zero_add] at hm
    have hm01 : m = 0 ∨ m = 1 := by
      have h2 : (0 : ℝ) ≤ m := by rw [← hm]; exact hs.1
      have h3 : (m : ℝ) ≤ 1 := by rw [← hm]; exact hs.2
      have h4 : 0 ≤ m := by exact_mod_cast h2
      have h5 : m ≤ 1 := by exact_mod_cast h3
      omega
    have hd' : (d : ℝ) = 1 := by
      rcases hm01 with h2 | h2
      · rw [hm, h2] at hs1
        simp at hs1
      · rw [hm, h2] at hs1
        simp only [Int.cast_one] at hs1
        linarith
    exact ⟨θ, hθc, fun s => by rw [hd s, hd'], hθ⟩
  · -- decreasing: the difference of the two parameters would be a strictly increasing function
    -- with integer values
    exact absurd (fun s s' hs => by have := hρ hs; have := hanti hs; linarith)
      (not_strictMono_of_forall_exists_int (g := fun s => ρ s - θ s) hint)

end Lift

section Euclidean

open Knot (coords3)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {k : Fin n}
  {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The total linking integral of a family of bands is its framing integral plus the sum over
all pairs of different bands of the Gauss linking integrals of their cores. -/
theorem IsBandFamily.totalLinkingIntegral_eq (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    totalLinkingIntegral b = framingIntegral b +
      ∑ i, ∑ j ∈ Finset.univ.erase i, gaussLinking 1 (edgeCurve b i 0) (edgeCurve b j 0) := by
  unfold totalLinkingIntegral framingIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  exact Finset.sum_congr rfl fun j hj => hb.gaussLinking_edgeCurve_eq
    (Finset.ne_of_mem_erase hj).symm (by norm_num) (by norm_num)

/-- **Replacing a band by a band with the same centre line.**  Let the band `a` take the place
of the `k`-th band of a family of bands `b` of `ℝ³`, and let the centre line of `a` be the centre
line of `b k` run through by a strictly increasing function.  Then the total linking integral
changes by as much as the framing integral: the Gauss linking integrals of the cores of two
different bands do not change. -/
theorem IsBandFamily.totalLinkingIntegral_update_sub
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Function.update b k a)) {ρ : ℝ → ℝ}
    (hρ : StrictMono ρ) (h : ∀ s, a (s, 0) = b k (ρ s, 0)) :
    totalLinkingIntegral (Function.update b k a) - totalLinkingIntegral b =
      framingIntegral (Function.update b k a) - framingIntegral b := by
  obtain ⟨θ, hθc, hθ1, hθ⟩ := hb.exists_core_reparam hb' hρ h
  have hcore : edgeCurve (Function.update b k a) k 0 = fun s => edgeCurve b k 0 (θ s) := by
    funext s
    simp [edgeCurve, hθ s]
  have hθd : ContDiff ℝ 2 θ :=
    contDiff_of_comp_eq (by norm_num) (hb.contDiff_edgeCurve_apply k 0 ENat.LEInfty.out)
      (fun x => hb.deriv_edgeCurve_ne_zero k (by simp) x)
      (hb'.contDiff_edgeCurve_apply k 0 ENat.LEInfty.out) hθc fun s => congrFun hcore s
  -- every core of the new family is the core of the old family, run through once
  set Θ : Fin n → ℝ → ℝ := Function.update (fun _ s => s) k θ with hΘ
  have hΘd : ∀ i, ContDiff ℝ 2 (Θ i) := fun i => by
    by_cases hi : i = k
    · subst hi
      simpa [hΘ] using hθd
    · simp only [hΘ, Function.update_of_ne hi]
      exact contDiff_id
  have hΘ1 : ∀ i s, Θ i (s + 1) = Θ i s + ((1 : ℤ) : ℝ) := fun i s => by
    by_cases hi : i = k
    · subst hi
      simp [hΘ, hθ1]
    · simp [hΘ, Function.update_of_ne hi]
  have hcores : ∀ i, edgeCurve (Function.update b k a) i 0 = fun s => edgeCurve b i 0 (Θ i s) :=
    fun i => by
      by_cases hi : i = k
      · subst hi
        simpa [hΘ] using hcore
      · funext s
        simp [hΘ, edgeCurve, Function.update_of_ne hi]
  rw [hb'.totalLinkingIntegral_eq, hb.totalLinkingIntegral_eq,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [hcores i, hcores j, gaussLinking_comp_reparam_of_degree
        (hb.contDiff_edgeCurve_apply i 0 ENat.LEInfty.out)
        (hb.contDiff_edgeCurve_apply j 0 ENat.LEInfty.out)
        (fun s => hb.edgeCurve_add_one i 0 s) (fun s => hb.edgeCurve_add_one j 0 s)
        (fun s t => hb.edgeCurve_ne (by simp) (by simp)
          (Or.inl (Finset.ne_of_mem_erase hj).symm) s t)
        (hΘd i) (hΘd j) (Or.inl rfl) (Or.inl rfl) (hΘ1 i) (hΘ1 j)]]
  simp

/-- **A twist of the framing of one component adds `4π` to the total linking integral.**  If
`a` is the annulus of the component `k` of the framed oriented link `b` of `ℝ³` with one more
positive full twist, then the total linking integral of the link with `a` in the place of the
`k`-th annulus is `4π` more than that of `b`. -/
theorem totalLinkingIntegral_update_of_isFramingTwistAt
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k a) :
    totalLinkingIntegral (Function.update b k a) = totalLinkingIntegral b + 4 * Real.pi := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hcore⟩, L, L', hL, hL', ht⟩ := h
  have h1 := hb.totalLinkingIntegral_update_sub hb' hρ hcore
  have h2 := ht.framingIntegral_eq hb hb' hL hL'
  linarith

end Euclidean

end Skein
