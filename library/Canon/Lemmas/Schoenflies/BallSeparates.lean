/-
A bicollared sphere that bounds a ball separates the ambient space.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A bicollared sphere that bounds a ball separates

Let `S` be the unit sphere of a real normed space `E` of dimension at least two and finite
dimension (so that closed balls are compact).  A *bicollar* of a subset of a space `M` is an
open embedding `c : S × ℝ → M`; the subset is `c (S × 0)`.

## Main results

* `Schoenflies.isPreconnected_shell`: the open shell `r < ‖x‖ < 1` is preconnected.
* `Schoenflies.not_isPreconnected_compl_of_ball`: if the bicollared sphere `c (S × 0)` is the
  image of the unit sphere under an embedding of the closed unit ball whose open ball has open
  image, then the complement of `c (S × 0)` is not preconnected.  No invariance of domain and
  no fundamental group are used: a thin shell of the ball is connected and would have to meet
  both sides of the collar.
* `Schoenflies.exists_bicollar_not_ball`: in `S × S¹` the sphere `S × {1}` is bicollared and
  bounds no such ball.
-/

open Set Metric Topology Filter

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open shell `r < ‖x‖ < 1` of a real normed space of dimension at least two is
preconnected. -/
theorem isPreconnected_shell (h : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {x : E | r < ‖x‖ ∧ ‖x‖ < 1} := by
  have hp : IsPreconnected (sphere (0 : E) 1 ×ˢ Ioo r 1) :=
    (isPreconnected_sphere h 0 1).prod isPreconnected_Ioo
  have him : {x : E | r < ‖x‖ ∧ ‖x‖ < 1} =
      (fun p : E × ℝ => p.2 • p.1) '' (sphere (0 : E) 1 ×ˢ Ioo r 1) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < ‖x‖ := lt_of_le_of_lt hr h1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, h1, h2⟩, ?_⟩
      · simp [norm_smul, hx.ne']
      · simp [smul_smul, hx.ne']
    · rintro ⟨⟨s, t⟩, ⟨hs, ht1, ht2⟩, rfl⟩
      have hs' : ‖s‖ = 1 := by simpa using hs
      have ht : 0 < t := lt_of_le_of_lt hr ht1
      change r < ‖t • s‖ ∧ ‖t • s‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hs', mul_one]
      exact ⟨ht1, ht2⟩
  rw [him]
  exact hp.image _ (by fun_prop)

variable [ProperSpace E] {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A bicollared sphere which bounds a ball separates: if `c` is an open embedding of
`S × ℝ` (a bicollar of the sphere `c (S × 0)`) and `e` is an embedding of the closed unit ball
which maps the open ball onto an open set and the unit sphere onto `c (S × 0)`, then the
complement of `c (S × 0)` is not preconnected. -/
theorem not_isPreconnected_compl_of_ball (h : 1 < Module.rank ℝ E)
    (c : sphere (0 : E) 1 × ℝ → M) (hc : IsOpenEmbedding c)
    (e : closedBall (0 : E) 1 → M) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {x | ‖(x : E)‖ < 1}))
    (hS : e '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0)) :
    ¬ IsPreconnected (range fun s => c (s, 0))ᶜ := by
  intro hconn
  set S : Set M := range fun s => c (s, 0) with hSdef
  have : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    have := rank_subsingleton' ℝ E
    rw [this] at h
    exact absurd h (by simp)
  -- the centre of the ball
  let o : closedBall (0 : E) 1 := ⟨0, by simp⟩
  -- a point of the sphere
  obtain ⟨s₀, hs₀⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  -- Step 1: `e` is surjective
  have hV : e '' {x | ‖(x : E)‖ < 1} ⊆ Sᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxS
    rw [← hS] at hxS
    obtain ⟨y, hy, hyx⟩ := hxS
    have := he.injective hyx
    subst this
    exact absurd hy (ne_of_lt hx)
  have hclosed : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have hsurj : Function.Surjective e := by
    have hcov : Sᶜ ⊆ e '' {x | ‖(x : E)‖ < 1} ∪ (range e)ᶜ := by
      intro y hy
      by_cases hyr : y ∈ range e
      · obtain ⟨x, rfl⟩ := hyr
        left
        refine ⟨x, ?_, rfl⟩
        have hx1 : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        rcases hx1.lt_or_eq with hlt | heq
        · exact hlt
        · exact absurd (hS ▸ (mem_image_of_mem e heq) : e x ∈ S) hy
      · exact Or.inr hyr
    have hne : (Sᶜ ∩ e '' {x | ‖(x : E)‖ < 1}).Nonempty :=
      ⟨e o, hV ⟨o, by simp [o], rfl⟩, ⟨o, by simp [o], rfl⟩⟩
    have hempty : ¬ (Sᶜ ∩ (range e)ᶜ).Nonempty := by
      intro hne2
      obtain ⟨y, -, ⟨x, -, hxy⟩, hy2⟩ := hconn _ _ hopen hclosed.isOpen_compl hcov hne hne2
      exact hy2 ⟨x, hxy⟩
    intro y
    by_contra hy
    by_cases hyS : y ∈ S
    · rw [← hS] at hyS
      obtain ⟨x, -, rfl⟩ := hyS
      exact hy ⟨x, rfl⟩
    · exact hempty ⟨y, hyS, hy⟩
  let eh : closedBall (0 : E) 1 ≃ₜ M := he.toHomeomorphOfSurjective hsurj
  have heh : ∀ x, eh x = e x := fun x => rfl
  -- Step 2: a shell near the sphere is mapped into the collar
  have hN : IsOpen (range c) := hc.isOpen_range
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ x : closedBall (0 : E) 1, r < ‖(x : E)‖ → e x ∈ range c := by
    have hCc : IsCompact {x : closedBall (0 : E) 1 | e x ∉ range c} :=
      (hN.preimage he.continuous).isClosed_compl.isCompact
    by_cases hCe : {x : closedBall (0 : E) 1 | e x ∉ range c}.Nonempty
    · obtain ⟨x₁, hx₁, hmax⟩ := hCc.exists_isMaxOn hCe
        (continuous_norm.comp continuous_subtype_val).continuousOn
      refine ⟨‖(x₁ : E)‖, norm_nonneg _, ?_, ?_⟩
      · have hx1 : ‖(x₁ : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp x₁.2
        rcases hx1.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have : e x₁ ∈ S := hS ▸ mem_image_of_mem e heq
          obtain ⟨s, hs⟩ := this
          exact hx₁ ⟨(s, 0), hs⟩
      · intro x hx
        by_contra hxc
        exact absurd (hmax hxc) (not_le.mpr hx)
    · refine ⟨0, le_rfl, zero_lt_one, fun x _ => ?_⟩
      by_contra hxc
      exact hCe ⟨x, hxc⟩
  -- Step 3: the shell is preconnected and avoids the sphere
  have hshell : IsPreconnected (e '' {x | r < ‖(x : E)‖ ∧ ‖(x : E)‖ < 1}) := by
    refine IsPreconnected.image ?_ _ he.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_shell h hr0 using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, by simpa using hx.2.le⟩, hx, rfl⟩
  have hUm : IsOpen (c '' (univ ×ˢ Iio (0 : ℝ))) :=
    hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hUp : IsOpen (c '' (univ ×ˢ Ioi (0 : ℝ))) :=
    hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hdisj : Disjoint (c '' (univ ×ˢ Iio (0 : ℝ))) (c '' (univ ×ˢ Ioi (0 : ℝ))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨-, ht'⟩, hst⟩
    have := hc.injective hst
    simp only [Prod.mk.injEq] at this
    rw [mem_Iio] at ht
    rw [mem_Ioi] at ht'
    linarith [this.2]
  have hsub : e '' {x | r < ‖(x : E)‖ ∧ ‖(x : E)‖ < 1} ⊆
      c '' (univ ×ˢ Iio (0 : ℝ)) ∪ c '' (univ ×ˢ Ioi (0 : ℝ)) := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    obtain ⟨⟨s, t⟩, hst⟩ := hr x hx1
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact Or.inl ⟨(s, t), ⟨mem_univ _, ht⟩, hst⟩
    · exfalso
      subst ht
      exact hV ⟨x, hx2, rfl⟩ ⟨s, hst⟩
    · exact Or.inr ⟨(s, t), ⟨mem_univ _, ht⟩, hst⟩
  -- Step 4: points of the collar on both sides lie in the shell
  let ψ : ℝ → ℝ := fun t => ‖((eh.symm (c (⟨s₀, hs₀⟩, t)) : closedBall (0 : E) 1) : E)‖
  have hψc : Continuous ψ :=
    continuous_norm.comp (continuous_subtype_val.comp
      (eh.symm.continuous.comp (hc.continuous.comp (by fun_prop))))
  have hψ0 : ψ 0 = 1 := by
    have : c (⟨s₀, hs₀⟩, 0) ∈ S := ⟨⟨s₀, hs₀⟩, rfl⟩
    rw [← hS] at this
    obtain ⟨x, hx, hxe⟩ := this
    have : eh.symm (c (⟨s₀, hs₀⟩, 0)) = x := by
      rw [← hxe, ← heh, eh.symm_apply_apply]
    change ‖((eh.symm (c (⟨s₀, hs₀⟩, 0)) : closedBall (0 : E) 1) : E)‖ = 1
    rw [this]
    exact hx
  have hψlt : ∀ t, t ≠ 0 → ψ t < 1 := by
    intro t ht
    have hx1 : ψ t ≤ 1 := mem_closedBall_zero_iff.mp (eh.symm (c (⟨s₀, hs₀⟩, t))).2
    rcases hx1.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : e (eh.symm (c (⟨s₀, hs₀⟩, t))) ∈ S := hS ▸ mem_image_of_mem e heq
      rw [← heh, eh.apply_symm_apply] at this
      obtain ⟨s, hs⟩ := this
      have := hc.injective hs
      simp only [Prod.mk.injEq] at this
      exact ht this.2.symm
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), r < ψ t :=
    hψc.continuousAt.eventually (lt_mem_nhds (by rw [hψ0]; exact hr1))
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.mp hev
  have hin : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      c (⟨s₀, hs₀⟩, t) ∈ e '' {x | r < ‖(x : E)‖ ∧ ‖(x : E)‖ < 1} := by
    intro t ht htδ
    refine ⟨eh.symm (c (⟨s₀, hs₀⟩, t)), ⟨hδr (by simpa using htδ), hψlt t ht⟩, ?_⟩
    rw [← heh, eh.apply_symm_apply]
  have hneg : c (⟨s₀, hs₀⟩, -(δ / 2)) ∈ e '' {x | r < ‖(x : E)‖ ∧ ‖(x : E)‖ < 1} :=
    hin _ (by linarith) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hpos : c (⟨s₀, hs₀⟩, δ / 2) ∈ e '' {x | r < ‖(x : E)‖ ∧ ‖(x : E)‖ < 1} :=
    hin _ (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hnegm : c (⟨s₀, hs₀⟩, -(δ / 2)) ∈ c '' (univ ×ˢ Iio (0 : ℝ)) :=
    ⟨_, ⟨mem_univ _, by rw [mem_Iio]; linarith⟩, rfl⟩
  have hposp : c (⟨s₀, hs₀⟩, δ / 2) ∈ c '' (univ ×ˢ Ioi (0 : ℝ)) :=
    ⟨_, ⟨mem_univ _, by rw [mem_Ioi]; linarith⟩, rfl⟩
  rcases hshell.subset_or_subset hUm hUp hdisj hsub with hcase | hcase
  · exact Set.disjoint_left.mp hdisj (hcase hpos) hposp
  · exact Set.disjoint_left.mp hdisj hnegm (hcase hneg)

/-- The map `t ↦ exp (t / √(1 + t²))` is an open embedding of the line into the circle; it
sends `0` to `1`. -/
theorem isOpenEmbedding_circleArc :
    IsOpenEmbedding fun t : ℝ => Circle.exp (OpenPartialHomeomorph.univUnitBall t) := by
  have h1 : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall : ℝ → ℝ) :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hball : ∀ t : ℝ, |(OpenPartialHomeomorph.univUnitBall t : ℝ)| < 1 := by
    intro t
    have := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ t)
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at this
    simpa using this
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp h1.continuous) ?_
    (isLocalHomeomorph_circleExp.isOpenMap.comp h1.isOpenMap)
  intro t t' htt
  apply h1.injective
  have hinj : InjOn Circle.exp (Icc (-1 : ℝ) 1) :=
    Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
  exact hinj ⟨(abs_lt.mp (hball t)).1.le, (abs_lt.mp (hball t)).2.le⟩
    ⟨(abs_lt.mp (hball t')).1.le, (abs_lt.mp (hball t')).2.le⟩ htt

/-- The circle with the point `1` removed is preconnected. -/
theorem isPreconnected_circle_compl_one : IsPreconnected ({1}ᶜ : Set Circle) := by
  have him : ({1}ᶜ : Set Circle) = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    ext z
    constructor
    · intro hz
      have hz1 : z ≠ 1 := hz
      have harg := Complex.arg_mem_Ioc (z : ℂ)
      rcases lt_trichotomy (Complex.arg (z : ℂ)) 0 with hneg | hzero | hpos
      · refine ⟨Complex.arg (z : ℂ) + 2 * Real.pi, ⟨by linarith [harg.1], by linarith⟩, ?_⟩
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
      · exfalso
        apply hz1
        rw [← Circle.exp_arg z, hzero, Circle.exp_zero]
      · refine ⟨Complex.arg (z : ℂ), ⟨hpos, by linarith [harg.2, Real.pi_pos]⟩, ?_⟩
        exact Circle.exp_arg z
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩ hθ
      rw [mem_singleton_iff, Circle.exp_eq_one] at hθ
      obtain ⟨n, hn⟩ := hθ
      have hpi := Real.pi_pos
      have h2 : (0 : ℝ) < n := by
        by_contra hcon
        have hcon' : (n : ℝ) ≤ 0 := not_lt.mp hcon
        nlinarith
      have h3 : (n : ℝ) < 1 := by
        by_contra hcon
        have hcon' : (1 : ℝ) ≤ n := not_lt.mp hcon
        nlinarith
      have h2' : (0 : ℤ) < n := by exact_mod_cast h2
      have h3' : n < (1 : ℤ) := by exact_mod_cast h3
      omega
  rw [him]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- In `S × S¹`, where `S` is the unit sphere of a real normed space of finite dimension at
least two, the sphere `S × {1}` has a bicollar `c` with `c (s, 0) = (s, 1)`, and it is not the
image of the unit sphere under an embedding of the closed unit ball that maps the open ball
onto an open set. -/
theorem exists_bicollar_not_ball (h : 1 < Module.rank ℝ E) :
    ∃ c : sphere (0 : E) 1 × ℝ → sphere (0 : E) 1 × Circle, IsOpenEmbedding c ∧
      (∀ s, c (s, 0) = (s, 1)) ∧
      ¬ ∃ e : closedBall (0 : E) 1 → sphere (0 : E) 1 × Circle, IsEmbedding e ∧
        IsOpen (e '' {x | ‖(x : E)‖ < 1}) ∧
          e '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  have hc : IsOpenEmbedding (Prod.map (id : sphere (0 : E) 1 → sphere (0 : E) 1)
      (fun t : ℝ => Circle.exp (OpenPartialHomeomorph.univUnitBall t))) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_circleArc
  have h0 : ∀ s : sphere (0 : E) 1, Prod.map (id : sphere (0 : E) 1 → sphere (0 : E) 1)
      (fun t : ℝ => Circle.exp (OpenPartialHomeomorph.univUnitBall t)) (s, 0) = (s, 1) := by
    intro s
    simp [Prod.map]
  refine ⟨_, hc, h0, ?_⟩
  rintro ⟨e, he, hopen, hS⟩
  refine not_isPreconnected_compl_of_ball h _ hc e he hopen hS ?_
  have hrange : (range fun s : sphere (0 : E) 1 =>
      Prod.map (id : sphere (0 : E) 1 → sphere (0 : E) 1)
        (fun t : ℝ => Circle.exp (OpenPartialHomeomorph.univUnitBall t)) (s, 0))ᶜ =
      (univ : Set (sphere (0 : E) 1)) ×ˢ ({1}ᶜ : Set Circle) := by
    ext p
    simp only [h0, mem_compl_iff, mem_range, mem_prod, mem_univ, true_and, mem_singleton_iff]
    constructor
    · intro hp hp1
      exact hp ⟨p.1, by rw [← hp1]⟩
    · rintro hp ⟨s, hs⟩
      exact hp (by rw [← hs])
  rw [hrange]
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere h 0 1)
  exact isPreconnected_univ.prod isPreconnected_circle_compl_one

end Schoenflies
