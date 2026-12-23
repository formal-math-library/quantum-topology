/-
Parametrised curves in the complex plane with marked points.
-/
import Canon.Lemmas.Skein.DiscBoundary
import Canon.Skein.HomotopicMulticurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Curves in the plane with marked points

Model curves of `Skein.HomotopicMulticurves.MarkedCurve` in the complex plane, for tests about
multicurves: arcs along smooth paths, loops along smooth periodic paths, their velocities, and
homotopies given by smooth families of paths.
-/

open Set
open scoped Manifold ContDiff Real

namespace Skein.PlaneMarkedCurve

open HomotopicMulticurves

attribute [local instance] Complex.finrank_real_complex_fact

/-- The domain of an arc is the interval `[0, 1]`. -/
theorem domain_false : MarkedCurve.domain false = Icc (0 : ℝ) 1 :=
  if_neg (by decide)

/-- The domain of a loop is the line. -/
theorem domain_true : MarkedCurve.domain true = (univ : Set ℝ) :=
  if_pos rfl

/-- A path of the plane followed on `[0, 1]` and constant outside agrees with the path on
`[0, 1]`. -/
theorem comp_projIcc_of_mem (γ : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ (projIcc (0 : ℝ) 1 zero_le_one t) = γ t := by
  rw [projIcc_of_mem zero_le_one ht]

/-- The derivative on `[0, 1]` of a path followed on `[0, 1]` and constant outside is the
velocity of the path. -/
theorem mfderivWithin_comp_projIcc {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => γ (projIcc (0 : ℝ) 1 zero_le_one t)) (Icc 0 1) t
      (1 : ℝ) = deriv γ t := by
  rw [mfderivWithin_eq_fderivWithin]
  have h1 : fderivWithin ℝ (fun t => γ (projIcc (0 : ℝ) 1 zero_le_one t)) (Icc 0 1) t =
      fderivWithin ℝ γ (Icc 0 1) t :=
    fderivWithin_congr (fun u hu => comp_projIcc_of_mem γ hu) (comp_projIcc_of_mem γ ht)
  rw [h1, ((hγ.differentiable (by simp)).differentiableAt).fderivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)]
  rfl

/-- The arc of the plane along a smooth path `γ` whose velocity does not vanish on `[0, 1]`,
whose two ends `γ 0` and `γ 1` are marked points and which meets no marked point in between. -/
noncomputable def arc (M : Set ℂ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) : MarkedCurve 𝓘(ℝ, ℂ) ℂ M :=
  ⟨(false, fun t => γ (projIcc (0 : ℝ) 1 zero_le_one t)), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
    · show γ _ = γ _
      rw [projIcc_val]
    · rw [domain_false, contMDiffOn_iff_contDiffOn]
      exact hγ.contDiffOn.congr fun t ht => comp_projIcc_of_mem γ ht
    · intro t ht h
      rw [domain_false] at ht h
      have h2 := mfderivWithin_comp_projIcc hγ ht
      rw [h] at h2
      exact hd t ht h2.symm
    · show γ _ ∈ M
      rwa [comp_projIcc_of_mem γ (left_mem_Icc.2 zero_le_one)]
    · show γ _ ∈ M
      rwa [comp_projIcc_of_mem γ (right_mem_Icc.2 zero_le_one)]
    · rintro t (h | ht)
      · exact absurd h Bool.false_ne_true
      · show γ _ ∉ M
        rw [comp_projIcc_of_mem γ (Ioo_subset_Icc_self ht)]
        exact hM t ht⟩

section Arc

variable {M : Set ℂ} {γ : ℝ → ℂ} {hγ : ContDiff ℝ ∞ γ} {hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0}
  {h0 : γ 0 ∈ M} {h1 : γ 1 ∈ M} {hM : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M}

/-- The arc depends only on the path. -/
theorem arc_congr {γ' : ℝ → ℂ} (e : γ = γ') {hγ' : ContDiff ℝ ∞ γ'}
    {hd' : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ' t ≠ 0} {h0' : γ' 0 ∈ M} {h1' : γ' 1 ∈ M}
    {hM' : ∀ t ∈ Ioo (0 : ℝ) 1, γ' t ∉ M} :
    arc M γ hγ hd h0 h1 hM = arc M γ' hγ' hd' h0' h1' hM' := by
  subst e
  rfl

/-- An arc is not a loop. -/
theorem arc_loop : (arc M γ hγ hd h0 h1 hM).loop = false :=
  rfl

/-- The arc along `γ` is `γ` followed on `[0, 1]`. -/
theorem arc_toFun (t : ℝ) :
    (arc M γ hγ hd h0 h1 hM).toFun t = γ (projIcc (0 : ℝ) 1 zero_le_one t) :=
  rfl

/-- On `[0, 1]` the arc along `γ` is `γ`. -/
theorem arc_toFun_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arc M γ hγ hd h0 h1 hM).toFun t = γ t :=
  comp_projIcc_of_mem γ ht

/-- The set of points of the arc along `γ` is the image of `[0, 1]`. -/
theorem range_arc_toFun : range (arc M γ hγ hd h0 h1 hM).toFun = γ '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (projIcc (0 : ℝ) 1 zero_le_one t).2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, arc_toFun_of_mem ht⟩

/-- The velocity of the arc along `γ` is the velocity of `γ`. -/
theorem mfderivWithin_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (arc M γ hγ hd h0 h1 hM).toFun
      (MarkedCurve.domain (arc M γ hγ hd h0 h1 hM).loop) t (1 : ℝ) = deriv γ t := by
  rw [arc_loop, domain_false]
  exact mfderivWithin_comp_projIcc hγ ht

end Arc

/-- The loop of the plane along a smooth path `γ` of period one whose velocity does not vanish
and which meets no marked point. -/
noncomputable def loop (M : Set ℂ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hp : Function.Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0) (hM : ∀ t, γ t ∉ M) :
    MarkedCurve 𝓘(ℝ, ℂ) ℂ M :=
  ⟨(true, γ), by
    refine ⟨fun _ => hp, fun h => Bool.noConfusion h, ?_, ?_,
      fun h => Bool.noConfusion h,
      fun t _ => hM t⟩
    · rw [domain_true, contMDiffOn_univ, contMDiff_iff_contDiff]
      exact hγ
    · intro t _ h
      rw [domain_true, mfderivWithin_univ, mfderiv_eq_fderiv] at h
      exact hd t (show fderiv ℝ γ t 1 = 0 by rw [h]; rfl)⟩

section Loop

variable {M : Set ℂ} {γ : ℝ → ℂ} {hγ : ContDiff ℝ ∞ γ} {hp : Function.Periodic γ 1}
  {hd : ∀ t, deriv γ t ≠ 0} {hM : ∀ t, γ t ∉ M}

/-- The loop depends only on the path. -/
theorem loop_congr {γ' : ℝ → ℂ} (e : γ = γ') {hγ' : ContDiff ℝ ∞ γ'}
    {hp' : Function.Periodic γ' 1} {hd' : ∀ t, deriv γ' t ≠ 0} {hM' : ∀ t, γ' t ∉ M} :
    loop M γ hγ hp hd hM = loop M γ' hγ' hp' hd' hM' := by
  subst e
  rfl

/-- A loop is a loop. -/
theorem loop_loop : (loop M γ hγ hp hd hM).loop = true :=
  rfl

/-- The loop along `γ` is `γ`. -/
theorem loop_toFun : (loop M γ hγ hp hd hM).toFun = γ :=
  rfl

/-- The velocity of the loop along `γ` is the velocity of `γ`. -/
theorem mfderivWithin_loop (t : ℝ) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (loop M γ hγ hp hd hM).toFun
      (MarkedCurve.domain (loop M γ hγ hp hd hM).loop) t (1 : ℝ) = deriv γ t := by
  rw [loop_loop, domain_true, mfderivWithin_univ, mfderiv_eq_fderiv]
  rfl

end Loop

section Formula

variable {M : Set ℂ} {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} {γ : ℝ → ℂ}

/-- An arc which follows the path `γ` on `[0, 1]` has the points `γ t` with `t` in `[0, 1]` as
its points. -/
theorem range_toFun_of_arc_eq (hl : c.loop = false) (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = γ t) :
    range c.toFun = γ '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨_, (projIcc (0 : ℝ) 1 zero_le_one t).2, ?_⟩
    rw [← h _ (projIcc (0 : ℝ) 1 zero_le_one t).2]
    exact (c.2.2.1 hl t).symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, h t ht⟩

/-- The velocity of an arc which follows the smooth path `γ` on `[0, 1]` is the velocity of
`γ`. -/
theorem mfderivWithin_of_arc_eq (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = γ t) (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) = deriv γ t := by
  rw [hl, domain_false, mfderivWithin_eq_fderivWithin]
  have h1 : fderivWithin ℝ c.toFun (Icc 0 1) t = fderivWithin ℝ γ (Icc 0 1) t :=
    fderivWithin_congr (fun u hu => h u hu) (h t ht)
  rw [h1, ((hγ.differentiable (by simp)).differentiableAt).fderivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)]
  rfl

/-- The velocity of a loop which follows the path `γ` is the velocity of `γ`. -/
theorem mfderivWithin_of_loop_eq (hl : c.loop = true) (h : ∀ t, c.toFun t = γ t) (t : ℝ) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) = deriv γ t := by
  have e : c.toFun = γ := funext h
  rw [hl, domain_true, mfderivWithin_univ, mfderiv_eq_fderiv, e]
  rfl

end Formula

section Homotopy

variable {M : Set ℂ}

/-- A smooth family of paths which all give arcs with the same two ends is a homotopy of arcs:
the arcs along the first and the last path are homotopic curves. -/
theorem arc_homotopic (Γ : ℝ → ℝ → ℂ) (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, deriv (Γ s) t ≠ 0)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, Γ s 0 = Γ 0 0) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, Γ s 1 = Γ 0 1)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Γ s t ∉ M)
    {a1 : ContDiff ℝ ∞ (Γ 0)} {a2 : ∀ t ∈ Icc (0 : ℝ) 1, deriv (Γ 0) t ≠ 0} {a3 : Γ 0 0 ∈ M}
    {a4 : Γ 0 1 ∈ M} {a5 : ∀ t ∈ Ioo (0 : ℝ) 1, Γ 0 t ∉ M}
    {b1 : ContDiff ℝ ∞ (Γ 1)} {b2 : ∀ t ∈ Icc (0 : ℝ) 1, deriv (Γ 1) t ≠ 0} {b3 : Γ 1 0 ∈ M}
    {b4 : Γ 1 1 ∈ M} {b5 : ∀ t ∈ Ioo (0 : ℝ) 1, Γ 1 t ∉ M} :
    MarkedCurve.Homotopic (arc M (Γ 0) a1 a2 a3 a4 a5) (arc M (Γ 1) b1 b2 b3 b4 b5) := by
  have hs : ∀ s : ℝ, ContDiff ℝ ∞ (Γ s) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  let F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ M := fun s =>
    arc M (Γ s) (hs s) (hd s s.2) (by rw [h0 s s.2]; exact a3) (by rw [h1 s s.2]; exact a4)
      (hM s s.2)
  refine ⟨F, ⟨fun s => rfl, ?_, fun _ s => ⟨?_, ?_⟩⟩, rfl, Or.inl rfl⟩
  · rw [contMDiffOn_iff_contDiffOn]
    refine hΓ.contDiffOn.congr ?_
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rw [← domain_false]; exact ht
    show Γ (projIcc (0 : ℝ) 1 zero_le_one u) (projIcc (0 : ℝ) 1 zero_le_one t) = Γ u t
    rw [projIcc_of_mem zero_le_one hu, projIcc_of_mem zero_le_one ht']
  · show Γ s (projIcc (0 : ℝ) 1 zero_le_one 0) =
      Γ (0 : unitInterval) (projIcc (0 : ℝ) 1 zero_le_one 0)
    rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), h0 s s.2]
    rfl
  · show Γ s (projIcc (0 : ℝ) 1 zero_le_one 1) =
      Γ (0 : unitInterval) (projIcc (0 : ℝ) 1 zero_le_one 1)
    rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one), h1 s s.2]
    rfl

/-- Following `[0, 1]` backwards: the point of `[0, 1]` nearest to `1 - t` is `1` minus the
point nearest to `t`. -/
theorem projIcc_one_sub (t : ℝ) :
    ((projIcc (0 : ℝ) 1 zero_le_one (1 - t) : Icc (0 : ℝ) 1) : ℝ) =
      1 - (projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) := by
  rcases le_total t 0 with h | h
  · rw [projIcc_of_le_left zero_le_one h, projIcc_of_right_le zero_le_one (by linarith)]
    simp
  rcases le_total t 1 with h' | h'
  · rw [projIcc_of_mem zero_le_one ⟨h, h'⟩,
      projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  · rw [projIcc_of_right_le zero_le_one h', projIcc_of_le_left zero_le_one (by linarith)]
    simp

/-- An arc and the same arc run backwards are homotopic curves. -/
theorem arc_homotopic_reverse {γ : ℝ → ℂ} {a1 : ContDiff ℝ ∞ γ}
    {a2 : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0} {a3 : γ 0 ∈ M} {a4 : γ 1 ∈ M}
    {a5 : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M}
    {b1 : ContDiff ℝ ∞ fun t => γ (1 - t)}
    {b2 : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => γ (1 - t)) t ≠ 0} {b3 : γ (1 - 0) ∈ M}
    {b4 : γ (1 - 1) ∈ M} {b5 : ∀ t ∈ Ioo (0 : ℝ) 1, γ (1 - t) ∉ M} :
    MarkedCurve.Homotopic (arc M γ a1 a2 a3 a4 a5) (arc M (fun t => γ (1 - t)) b1 b2 b3 b4 b5) := by
  refine ⟨fun _ => arc M γ a1 a2 a3 a4 a5, ⟨fun s => rfl, ?_, fun _ s => ⟨rfl, rfl⟩⟩, rfl,
    Or.inr ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    refine (a1.comp contDiff_snd).contDiffOn.congr ?_
    rintro ⟨u, t⟩ ⟨-, ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rw [← domain_false]; exact ht
    show γ (projIcc (0 : ℝ) 1 zero_le_one t) = γ t
    rw [projIcc_of_mem zero_le_one ht']
  · funext t
    show γ (projIcc (0 : ℝ) 1 zero_le_one t) = γ (1 - projIcc (0 : ℝ) 1 zero_le_one (1 - t))
    rw [projIcc_one_sub, sub_sub_cancel]

/-- A smooth family of periodic paths which all give loops is a homotopy of loops: the loops
along the first and the last path are homotopic curves. -/
theorem loop_homotopic (Γ : ℝ → ℝ → ℂ) (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (Γ s) 1)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, deriv (Γ s) t ≠ 0)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Γ s t ∉ M)
    {a1 : ContDiff ℝ ∞ (Γ 0)} {a2 : Function.Periodic (Γ 0) 1} {a3 : ∀ t, deriv (Γ 0) t ≠ 0}
    {a4 : ∀ t, Γ 0 t ∉ M}
    {b1 : ContDiff ℝ ∞ (Γ 1)} {b2 : Function.Periodic (Γ 1) 1} {b3 : ∀ t, deriv (Γ 1) t ≠ 0}
    {b4 : ∀ t, Γ 1 t ∉ M} :
    MarkedCurve.Homotopic (loop M (Γ 0) a1 a2 a3 a4) (loop M (Γ 1) b1 b2 b3 b4) := by
  have hs : ∀ s : ℝ, ContDiff ℝ ∞ (Γ s) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  let F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ M := fun s =>
    loop M (Γ s) (hs s) (hp s s.2) (hd s s.2) (hM s s.2)
  refine ⟨F, ⟨fun s => rfl, ?_, fun h => Bool.noConfusion h⟩, rfl, Or.inl rfl⟩
  rw [contMDiffOn_iff_contDiffOn]
  refine hΓ.contDiffOn.congr ?_
  rintro ⟨u, t⟩ ⟨hu, -⟩
  show Γ (projIcc (0 : ℝ) 1 zero_le_one u) t = Γ u t
  rw [projIcc_of_mem zero_le_one hu]

end Homotopy

section Graph

/-- The graph of the function `g` over the interval `[a, a + 1]` of the real axis, as a path:
`t ↦ (a + t) + g(t) i`. -/
noncomputable def graphPath (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((a + t : ℝ) : ℂ) + ((g t : ℝ) : ℂ) * Complex.I

variable {a : ℝ} {g h : ℝ → ℝ}

/-- The real part of a point of the graph. -/
theorem graphPath_re (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : (graphPath a g t).re = a + t := by
  simp [graphPath]

/-- The imaginary part of a point of the graph. -/
theorem graphPath_im (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : (graphPath a g t).im = g t := by
  simp [graphPath]

/-- Two graphs over the same interval meet exactly where the functions agree. -/
theorem graphPath_eq_iff {t u : ℝ} : graphPath a g t = graphPath a h u ↔ t = u ∧ g t = h u := by
  constructor
  · intro e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    rw [graphPath_re, graphPath_re] at h1
    rw [graphPath_im, graphPath_im] at h2
    exact ⟨by linarith, h2⟩
  · rintro ⟨rfl, e⟩
    simp [graphPath, e]

/-- The graph of a smooth function is a smooth path. -/
theorem contDiff_graphPath (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (graphPath a g) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

/-- The velocity of the graph of `g` is `1 + g'(t) i`. -/
theorem deriv_graphPath (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (graphPath a g) t = 1 + ((deriv g t : ℝ) : ℂ) * Complex.I := by
  have h1 : HasDerivAt (fun t : ℝ => ((a + t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
    ((hasDerivAt_id t).const_add a).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ((g t : ℝ) : ℂ) * Complex.I)
      (((deriv g t : ℝ) : ℂ) * Complex.I) t :=
    (((hg.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp).mul_const _
  have h3 := (h1.add h2).deriv
  rw [Complex.ofReal_one] at h3
  exact h3

/-- The velocity of a graph does not vanish. -/
theorem deriv_graphPath_ne_zero (hg : ContDiff ℝ ∞ g) (t : ℝ) : deriv (graphPath a g) t ≠ 0 := by
  rw [deriv_graphPath hg]
  intro e
  have := congrArg Complex.re e
  simp at this

/-- The graph arc: the arc along the graph over `[a, a + 1]` of a smooth function which vanishes
at `0` and at `1`, in a plane in which `a` and `a + 1` are marked and no marked point has its
real part strictly between `a` and `a + 1`. It runs from `a` to `a + 1`. -/
noncomputable def graphArc (M : Set ℂ) (a : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (g0 : g 0 = 0)
    (g1 : g 1 = 0) (ha : (a : ℂ) ∈ M) (ha1 : ((a + 1 : ℝ) : ℂ) ∈ M)
    (hM : ∀ z ∈ M, z.re ∉ Ioo a (a + 1)) : MarkedCurve 𝓘(ℝ, ℂ) ℂ M :=
  arc M (graphPath a g) (contDiff_graphPath hg) (fun t _ => deriv_graphPath_ne_zero hg t)
    (by simpa [graphPath, g0] using ha) (by simpa [graphPath, g1] using ha1)
    (fun t ht hz => hM _ hz (by rw [graphPath_re]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))

variable {M : Set ℂ} {hg : ContDiff ℝ ∞ g} {g0 : g 0 = 0} {g1 : g 1 = 0} {ha : (a : ℂ) ∈ M}
  {ha1 : ((a + 1 : ℝ) : ℂ) ∈ M} {hM : ∀ z ∈ M, z.re ∉ Ioo a (a + 1)}

/-- A graph arc is not a loop. -/
theorem graphArc_loop : (graphArc M a g hg g0 g1 ha ha1 hM).loop = false :=
  rfl

/-- On `[0, 1]` the graph arc follows the graph. -/
theorem graphArc_toFun_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (graphArc M a g hg g0 g1 ha ha1 hM).toFun t = graphPath a g t :=
  arc_toFun_of_mem ht

/-- The velocity of a graph arc at the parameter `t` is `1 + g'(t) i`. -/
theorem mfderivWithin_graphArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (graphArc M a g hg g0 g1 ha ha1 hM).toFun
      (MarkedCurve.domain (graphArc M a g hg g0 g1 ha ha1 hM).loop) t (1 : ℝ) =
      (1 + ((deriv g t : ℝ) : ℂ) * Complex.I : ℂ) := by
  rw [← deriv_graphPath hg]
  exact mfderivWithin_arc ht

/-- Two graph arcs are the same curve only if the functions agree on `[0, 1]`. -/
theorem graphArc_injective {hh : ContDiff ℝ ∞ h} {k0 : h 0 = 0} {k1 : h 1 = 0}
    (e : graphArc M a g hg g0 g1 ha ha1 hM = graphArc M a h hh k0 k1 ha ha1 hM) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : g t = h t := by
  have e1 := congrArg (fun c => MarkedCurve.toFun c t) e
  simp only [graphArc_toFun_of_mem ht] at e1
  exact (graphPath_eq_iff.1 e1).2

/-- Any two graph arcs over the same interval are homotopic curves: the straight homotopy
between the two functions is a homotopy through graph arcs. -/
theorem graphArc_homotopic {hh : ContDiff ℝ ∞ h} {k0 : h 0 = 0} {k1 : h 1 = 0} :
    MarkedCurve.Homotopic (graphArc M a g hg g0 g1 ha ha1 hM)
      (graphArc M a h hh k0 k1 ha ha1 hM) := by
  have hG : ∀ s : ℝ, ContDiff ℝ ∞ fun t => (1 - s) * g t + s * h t := fun s =>
    (contDiff_const.mul hg).add (contDiff_const.mul hh)
  have e0 : graphPath a (fun t => (1 - (0 : ℝ)) * g t + 0 * h t) = graphPath a g := by
    funext t; simp [graphPath]
  have e1 : graphPath a (fun t => (1 - (1 : ℝ)) * g t + 1 * h t) = graphPath a h := by
    funext t; simp [graphPath]
  have hmem : ∀ (k : ℝ → ℝ) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → graphPath a k t ∉ M :=
    fun k t ht hz => hM _ hz (by
      rw [graphPath_re]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have key := arc_homotopic (M := M)
    (fun s t => graphPath a (fun t => (1 - s) * g t + s * h t) t)
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((a + p.2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((1 - p.1) * g p.2 + p.1 * h p.2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp
          (((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
            (contDiff_fst.mul (hh.comp contDiff_snd)))
      exact h1.add (h2.mul contDiff_const))
    (fun s _ t _ => deriv_graphPath_ne_zero (hG s) t)
    (fun s _ => by simp [graphPath, g0, k0])
    (fun s _ => by simp [graphPath, g1, k1])
    (fun s _ t ht => hmem _ t ht)
    (a1 := contDiff_graphPath (hG 0)) (a2 := fun t _ => deriv_graphPath_ne_zero (hG 0) t)
    (a3 := by simpa [graphPath, g0] using ha) (a4 := by simpa [graphPath, g1] using ha1)
    (a5 := fun t ht => hmem _ t ht)
    (b1 := contDiff_graphPath (hG 1)) (b2 := fun t _ => deriv_graphPath_ne_zero (hG 1) t)
    (b3 := by simpa [graphPath, k0] using ha) (b4 := by simpa [graphPath, k1] using ha1)
    (b5 := fun t ht => hmem _ t ht)
  rw [arc_congr e0, arc_congr e1] at key
  exact key

end Graph

section Circle

open DiscBoundary

/-- The circle of centre `z` and radius `|r|` as a path of period one: `t ↦ z + r e^{2πit}`. -/
noncomputable def circlePath (z : ℂ) (r : ℝ) (t : ℝ) : ℂ :=
  z + (r : ℂ) * (Circle.exp (2 * π * t) : ℂ)

variable {z : ℂ} {r : ℝ}

/-- The circle path is smooth. -/
theorem contDiff_circlePath (z : ℂ) (r : ℝ) : ContDiff ℝ ∞ (circlePath z r) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact contDiff_const.add (contDiff_const.mul h1)

/-- The velocity of the circle path. -/
theorem deriv_circlePath (z : ℂ) (r : ℝ) (t : ℝ) :
    deriv (circlePath z r) t =
      (r : ℂ) * ((Circle.exp (2 * π * t) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I)) := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I)
      (((2 * π : ℝ) : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := ((h1.cexp).const_mul (r : ℂ)).const_add z
  exact h2.deriv

/-- The velocity of a circle path of non-zero radius does not vanish. -/
theorem deriv_circlePath_ne_zero (z : ℂ) (hr : r ≠ 0) (t : ℝ) : deriv (circlePath z r) t ≠ 0 := by
  rw [deriv_circlePath]
  have h1 : (Circle.exp (2 * π * t) : ℂ) ≠ 0 := by
    rw [Circle.coe_exp]; exact Complex.exp_ne_zero _
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr)
    (mul_ne_zero h1 (mul_ne_zero h2 Complex.I_ne_zero))

/-- The circle path has period one. -/
theorem periodic_circlePath (z : ℂ) (r : ℝ) : Function.Periodic (circlePath z r) 1 := by
  intro t
  simp only [circlePath]
  rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The circle path stays at distance `|r|` from the centre. -/
theorem norm_circlePath_sub (z : ℂ) (r : ℝ) (t : ℝ) : ‖circlePath z r t - z‖ = |r| := by
  rw [circlePath, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The circle path starts at `z + r`. -/
theorem circlePath_zero (z : ℂ) (r : ℝ) : circlePath z r 0 = z + r := by
  simp [circlePath]

/-- The circle path is back at `z + r` at the parameter `1`. -/
theorem circlePath_one (z : ℂ) (r : ℝ) : circlePath z r 1 = z + r := by
  rw [← zero_add (1 : ℝ), periodic_circlePath z r 0, circlePath_zero]

/-- A circle path of non-zero radius is injective on one period. -/
theorem injOn_circlePath (z : ℂ) (hr : r ≠ 0) : InjOn (circlePath z r) (Ico 0 1) := by
  intro s hs t ht e
  refine injOn_exp_two_pi_mul hs ht (Circle.coe_injective ?_)
  have h1 : (r : ℂ) * (Circle.exp (2 * π * s) : ℂ) = (r : ℂ) * (Circle.exp (2 * π * t) : ℂ) :=
    add_left_cancel e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h1

/-- A circle path of non-zero radius is not back at its starting point before the parameter
`1`. -/
theorem circlePath_ne_start (z : ℂ) (hr : r ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    circlePath z r t ≠ z + r := by
  intro e
  rw [← circlePath_zero] at e
  have := injOn_circlePath z hr (Ioo_subset_Ico_self ht) (left_mem_Ico.2 zero_lt_one) e
  exact ht.1.ne' this

/-- The points of a circle path of non-zero radius with parameters in `[0, 1]` are the points of
the circle of centre `z` and radius `|r|`. -/
theorem image_circlePath (z : ℂ) (hr : r ≠ 0) :
    circlePath z r '' Icc 0 1 = Metric.sphere z |r| := by
  ext w
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact norm_circlePath_sub z r t
  · intro hw
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have h1 : ‖(w - z) / (r : ℂ)‖ = 1 := by
      rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, div_self (abs_ne_zero.2 hr)]
    obtain ⟨t, ht, e⟩ := exists_mem_Icc_exp_eq ⟨(w - z) / (r : ℂ), mem_sphere_zero_iff_norm.2 h1⟩
    refine ⟨t, ht, ?_⟩
    have e' : (Circle.exp (2 * π * t) : ℂ) = (w - z) / (r : ℂ) := congrArg Subtype.val e
    simp only [circlePath, e']
    field_simp
    ring

/-- The set of points of a circle path of non-zero radius is the circle of centre `z` and radius
`|r|`. -/
theorem range_circlePath (z : ℂ) (hr : r ≠ 0) : range (circlePath z r) = Metric.sphere z |r| := by
  refine Subset.antisymm ?_ ((image_circlePath z hr).symm.subset.trans (image_subset_range _ _))
  rintro _ ⟨t, rfl⟩
  rw [mem_sphere_iff_norm]
  exact norm_circlePath_sub z r t

/-- The circle loop: the loop along the circle of centre `z` and radius `|r|`, in a plane with
no marked point on this circle. -/
noncomputable def circleLoop (M : Set ℂ) (z : ℂ) (r : ℝ) (hr : r ≠ 0)
    (hM : ∀ w ∈ M, ‖w - z‖ ≠ |r|) : MarkedCurve 𝓘(ℝ, ℂ) ℂ M :=
  loop M (circlePath z r) (contDiff_circlePath z r) (periodic_circlePath z r)
    (deriv_circlePath_ne_zero z hr) fun t ht => hM _ ht (norm_circlePath_sub z r t)

/-- The circle arc: the arc which runs once around the circle of centre `z` and radius `|r|`
from the marked point `z + r` back to it, in a plane with no other marked point on this
circle. -/
noncomputable def circleArc (M : Set ℂ) (z : ℂ) (r : ℝ) (hr : r ≠ 0) (h0 : z + r ∈ M)
    (hM : ∀ w ∈ M, ‖w - z‖ = |r| → w = z + r) : MarkedCurve 𝓘(ℝ, ℂ) ℂ M :=
  arc M (circlePath z r) (contDiff_circlePath z r) (fun t _ => deriv_circlePath_ne_zero z hr t)
    (by rw [circlePath_zero]; exact h0) (by rw [circlePath_one]; exact h0)
    fun t ht hm => circlePath_ne_start z hr ht (hM _ hm (norm_circlePath_sub z r t))

/-- The round disc of centre `z` and radius `|r|`, as a map of the closed unit disc. -/
noncomputable def discMap (z : ℂ) (r : ℝ) (w : Metric.closedBall (0 : ℂ) 1) : ℂ :=
  z + (r : ℂ) * (w : ℂ)

/-- The round disc of non-zero radius is embedded in the plane. -/
theorem isEmbedding_discMap (z : ℂ) (hr : r ≠ 0) : Topology.IsEmbedding (discMap z r) :=
  (Homeomorph.addLeft z).isEmbedding.comp
    ((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal)

/-- The boundary circle of the round disc is the circle of centre `z` and radius `|r|`. -/
theorem image_discMap_sphere (z : ℂ) (hr : r ≠ 0) :
    discMap z r '' {w | ‖(w : ℂ)‖ = 1} = Metric.sphere z |r| := by
  ext x
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    simp [discMap, hw']
  · intro hx
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have h1 : ‖(x - z) / (r : ℂ)‖ = 1 := by
      rw [norm_div, hx, Complex.norm_real, Real.norm_eq_abs, div_self (abs_ne_zero.2 hr)]
    refine ⟨⟨(x - z) / (r : ℂ), mem_closedBall_zero_iff.2 h1.le⟩, h1, ?_⟩
    simp only [discMap]
    field_simp
    ring

/-- The points of the round disc are at distance at most `|r|` from the centre. -/
theorem norm_discMap_sub_le (z : ℂ) (r : ℝ) (w : Metric.closedBall (0 : ℂ) 1) :
    ‖discMap z r w - z‖ ≤ |r| := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  simp only [discMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg r) hw

/-- A disc embedded in the plane whose boundary circle is the circle of centre `z` and radius
`|r|` contains the centre `z`: otherwise the radial projection from `z` would be a map of the
disc to the circle which is injective on the boundary circle. -/
theorem not_exists_disc_avoiding_centre (z : ℂ) (hr : r ≠ 0) :
    ¬∃ e : Metric.closedBall (0 : ℂ) 1 → ℂ, Topology.IsEmbedding e ∧
      e '' {w | ‖(w : ℂ)‖ = 1} = Metric.sphere z |r| ∧ ∀ w, e w ≠ z := by
  rintro ⟨e, he, himg, hz⟩
  have hne : ∀ w, e w - z ≠ 0 := fun w => sub_ne_zero.2 (hz w)
  have hnorm : ∀ w, ‖(e w - z) / ((‖e w - z‖ : ℝ) : ℂ)‖ = 1 := fun w => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne w))]
  let F : Metric.closedBall (0 : ℂ) 1 → Circle := fun w =>
    ⟨(e w - z) / ((‖e w - z‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (hnorm w)⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine (he.continuous.sub continuous_const).div ?_ fun w => ?_
    · exact Complex.continuous_ofReal.comp (he.continuous.sub continuous_const).norm
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne w))
  refine not_injOn_boundary_of_disc F hF fun v w hv hw hvw => he.injective ?_
  have hv' : ‖e v - z‖ = |r| := by
    rw [← mem_sphere_iff_norm, ← himg]
    exact mem_image_of_mem e (mem_sphere_zero_iff_norm.1 hv)
  have hw' : ‖e w - z‖ = |r| := by
    rw [← mem_sphere_iff_norm, ← himg]
    exact mem_image_of_mem e (mem_sphere_zero_iff_norm.1 hw)
  have h1 : (e v - z) / ((‖e v - z‖ : ℝ) : ℂ) = (e w - z) / ((‖e w - z‖ : ℝ) : ℂ) :=
    congrArg Subtype.val hvw
  rw [hv', hw'] at h1
  have hr' : ((|r| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_ne_zero.2 hr)
  have h2 : e v - z = e w - z := by
    field_simp at h1
    exact h1
  exact sub_left_injective h2

/-- Concentric circle loops are homotopic curves when no circle between them passes through a
marked point: the radius is changed along a straight path. -/
theorem circleLoop_homotopic {M : Set ℂ} {r₀ r₁ : ℝ}
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * r₀ + s * r₁ ≠ 0)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ M, ‖w - z‖ ≠ |(1 - s) * r₀ + s * r₁|)
    {h0 : r₀ ≠ 0} {h0' : ∀ w ∈ M, ‖w - z‖ ≠ |r₀|} {h1 : r₁ ≠ 0}
    {h1' : ∀ w ∈ M, ‖w - z‖ ≠ |r₁|} :
    MarkedCurve.Homotopic (circleLoop M z r₀ h0 h0') (circleLoop M z r₁ h1 h1') := by
  have e0 : circlePath z ((1 - (0 : ℝ)) * r₀ + 0 * r₁) = circlePath z r₀ := by simp
  have e1 : circlePath z ((1 - (1 : ℝ)) * r₀ + 1 * r₁) = circlePath z r₁ := by simp
  have key := loop_homotopic (M := M) (fun s t => circlePath z ((1 - s) * r₀ + s * r₁) t)
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((1 - p.1) * r₀ + p.1 * r₁ : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp
          (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const))
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          Complex.exp (((2 * π * p.2 : ℝ) : ℂ) * Complex.I) :=
        Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
            contDiff_const)
      exact contDiff_const.add (h1.mul h2))
    (fun s _ => periodic_circlePath z _)
    (fun s hs t => deriv_circlePath_ne_zero z (hr s hs) t)
    (fun s hs t ht => hM s hs _ ht (norm_circlePath_sub z _ t))
    (a1 := contDiff_circlePath z _) (a2 := periodic_circlePath z _)
    (a3 := deriv_circlePath_ne_zero z (by simpa using h0))
    (a4 := fun t ht => h0' _ ht (by simpa using norm_circlePath_sub z r₀ t))
    (b1 := contDiff_circlePath z _) (b2 := periodic_circlePath z _)
    (b3 := deriv_circlePath_ne_zero z (by simpa using h1))
    (b4 := fun t ht => h1' _ ht (by simpa using norm_circlePath_sub z r₁ t))
  rw [loop_congr e0, loop_congr e1] at key
  exact key

end Circle

section Rays

/-- Two vectors of the plane with real part one are on the same ray only if they are equal. -/
theorem eq_of_sameRay_of_re_eq_one {v w : ℂ} (hv : v.re = 1) (hw : w.re = 1)
    (h : SameRay ℝ v w) : v = w := by
  rcases h with h | h | ⟨r₁, r₂, h1, h2, h⟩
  · rw [h] at hv; simp at hv
  · rw [h] at hw; simp at hw
  · have hre := congrArg Complex.re h
    simp only [Complex.real_smul, Complex.re_ofReal_mul, hv, hw, mul_one] at hre
    rw [hre] at h
    exact smul_right_injective ℂ h2.ne' h

/-- A vector of the plane with positive real part and a vector with negative real part are not
on the same ray. -/
theorem not_sameRay_of_re_pos_of_re_neg {v w : ℂ} (hv : 0 < v.re) (hw : w.re < 0) :
    ¬SameRay ℝ v w := by
  rintro (h | h | ⟨r₁, r₂, h1, h2, h⟩)
  · rw [h] at hv; simp at hv
  · rw [h] at hw; simp at hw
  · have hre := congrArg Complex.re h
    simp only [Complex.real_smul, Complex.re_ofReal_mul] at hre
    nlinarith [mul_pos h1 hv, mul_pos h2 (neg_pos.2 hw)]

/-- Two vectors of the plane with real part one span the same line only if they are equal. -/
theorem eq_of_span_eq_of_re_eq_one {v w : ℂ} (hv : v.re = 1) (hw : w.re = 1)
    (h : Submodule.span ℝ {v} = Submodule.span ℝ {w}) : v = w := by
  have h1 : v ∈ Submodule.span ℝ {w} := h ▸ Submodule.mem_span_singleton_self v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hre := congrArg Complex.re hc
  simp only [Complex.real_smul, Complex.re_ofReal_mul, hv, hw, mul_one] at hre
  rw [hre, one_smul] at hc
  exact hc.symm

end Rays

section Members

variable {α : Type*} [DecidableEq α] {m : Multiset α}

/-- In a multiset without repetition a member is determined by its value. -/
theorem coe_injective_of_nodup (h : m.Nodup) : Function.Injective fun x : m => (x : α) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ (e : a = b)
  subst e
  have h1 : m.count a ≤ 1 := Multiset.nodup_iff_count_le_one.1 h a
  have h2 : i = j := Fin.ext (by omega)
  rw [h2]

/-- Every element of a multiset is the value of a member. -/
theorem exists_coe_eq {a : α} (h : a ∈ m) : ∃ x : m, (x : α) = a :=
  ⟨⟨a, ⟨0, Multiset.count_pos.2 h⟩⟩, rfl⟩

/-- An element which occurs at least twice in a multiset is the value of two different
members. -/
theorem exists_ne_coe_eq {a : α} (h : 2 ≤ m.count a) :
    ∃ x y : m, x ≠ y ∧ (x : α) = a ∧ (y : α) = a :=
  ⟨⟨a, ⟨0, by omega⟩⟩, ⟨a, ⟨1, by omega⟩⟩, fun e => by
    have := congrArg (fun x : m => (x.2 : ℕ)) e
    simp at this, rfl, rfl⟩

/-- Pairs of a member of a multiset without repetition and a real number are equal exactly when
the values of the members and the numbers are equal. -/
theorem pair_eq_iff_of_nodup (h : m.Nodup) (s s' : m × ℝ) :
    s = s' ↔ (s.1 : α) = s'.1 ∧ s.2 = s'.2 :=
  ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => Prod.ext (coe_injective_of_nodup h e.1) e.2⟩

/-- Strands of a collection without repetition. Let `m` be a multiset without repetition whose
elements `c` have parameters `par c`, points `val c t` and direction vectors `out c t`, and call
strands at `p` the pairs of a member of `m` and one of its parameters with point `p`. If two
different strands can only meet at a point of `M`, with direction vectors on different rays,
then at every point `p`: two different strands at `p` have direction vectors on different rays
if `p ∈ M` and spanning different lines otherwise; and if `p ∉ M` there are at most two
strands, and in fact at most one. -/
theorem strands_of_nodup {S E : Type*} [AddCommGroup E] [Module ℝ E] (hnd : m.Nodup)
    (par : α → Set ℝ) (val : α → ℝ → S) (out : α → ℝ → E) (M : Set S)
    (hpair : ∀ c ∈ m, ∀ d ∈ m, ∀ t ∈ par c, ∀ u ∈ par d, val c t = val d u → (c ≠ d ∨ t ≠ u) →
      val c t ∈ M ∧ ¬SameRay ℝ (out c t) (out d u)) (p : S) :
    (∀ s ∈ {s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p},
      ∀ s' ∈ {s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p}, s ≠ s' →
        (p ∈ M → ¬SameRay ℝ (out s.1.1 s.2) (out s'.1.1 s'.2)) ∧
        (p ∉ M → Submodule.span ℝ {out s.1.1 s.2} ≠ Submodule.span ℝ {out s'.1.1 s'.2})) ∧
      (p ∉ M → ({s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p}).encard ≤ 2) ∧
      (p ∉ M → ({s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p}).Subsingleton) := by
  have key : ∀ s ∈ {s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p},
      ∀ s' ∈ {s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p}, s ≠ s' →
      p ∈ M ∧ ¬SameRay ℝ (out s.1.1 s.2) (out s'.1.1 s'.2) := by
    intro s hs s' hs' hne
    have h1 := hpair s.1.1 Multiset.coe_mem s'.1.1 Multiset.coe_mem s.2 hs.1 s'.2 hs'.1
      (hs.2.trans hs'.2.symm) (by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hne ((pair_eq_iff_of_nodup hnd s s').2 h))
    rw [hs.2] at h1
    exact h1
  have hsub : p ∉ M → ({s : m × ℝ | s.2 ∈ par s.1.1 ∧ val s.1.1 s.2 = p}).Subsingleton :=
    fun hp s hs s' hs' => by
      by_contra hne
      exact hp (key s hs s' hs' hne).1
  exact ⟨fun s hs s' hs' hne =>
      ⟨fun _ => (key s hs s' hs' hne).2, fun hp => absurd (key s hs s' hs' hne).1 hp⟩,
    fun hp => (Set.encard_le_one_iff_subsingleton.2 (hsub hp)).trans one_le_two, hsub⟩

end Members

end Skein.PlaneMarkedCurve
