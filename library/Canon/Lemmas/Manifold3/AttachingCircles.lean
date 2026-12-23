/-
Attaching circles of a piece of a splitting, and the attaching circles on the Clifford torus.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Attaching circles

The conditions that a Heegaard diagram puts on its lower circles with respect to the lower
handlebody, and on its upper circles with respect to the upper one, have the same shape. They are
collected in `Manifold3.IsAttachingCircles`, which does not mention Heegaard diagrams.

## Main results

* `Manifold3.IsAttachingCircles.image`: attaching circles are carried along homeomorphisms.
* `Manifold3.IsAttachingCircles.comp_mul`: the circles may be reparametrised by a rotation.
* `Manifold3.isAttachingCircles_clifford`, `Manifold3.isAttachingCircles_clifford_swap`: on the
  Clifford torus of the unit sphere of `ℂ × ℂ`, a circle in the first coordinate is an attaching
  circle of the solid torus `‖p.1‖ ≤ ‖p.2‖`, and a circle in the second coordinate is an
  attaching circle of the solid torus `‖p.2‖ ≤ ‖p.1‖`.
-/

open Set Metric Topology

namespace Manifold3

section Attaching

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {g : ℕ}

/-- The closed curves `γ i` on the surface `H ∩ H'` are attaching circles of the piece `H`: they
are pairwise disjoint simple closed curves on the surface, each of them bounds a disc embedded in
`H` that meets `H'` exactly along its boundary circle, and the surface stays connected when they
are removed. These are the conditions that a Heegaard diagram puts on the lower circles with
respect to the lower handlebody, and on the upper circles with respect to the upper one. -/
def IsAttachingCircles (H H' : Set M) (γ : Fin g → Circle → M) : Prop :=
  (∀ i, IsEmbedding (γ i)) ∧ (∀ i, range (γ i) ⊆ H ∩ H') ∧
  (Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
  (∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u) ∧
  IsConnected ((H ∩ H') \ ⋃ i, range (γ i))

/-- Attaching circles are carried along homeomorphisms of the ambient space. -/
theorem IsAttachingCircles.image {H H' : Set M} {γ : Fin g → Circle → M}
    (h : IsAttachingCircles H H' γ) (e : M ≃ₜ N) :
    IsAttachingCircles (e '' H) (e '' H') (fun i => e ∘ γ i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => e.isEmbedding.comp (h1 i), fun i => ?_, fun i i' hii' => ?_, fun i => ?_, ?_⟩
  · rw [range_comp, ← image_inter e.injective]
    exact image_mono (h2 i)
  · change Disjoint (range (e ∘ γ i)) (range (e ∘ γ i'))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 (h3 hii')
  · obtain ⟨F, hF, hFH, hFH', hFγ⟩ := h4 i
    refine ⟨e ∘ F, e.isEmbedding.comp hF, ?_, fun z => ?_, fun z u hz => ?_⟩
    · rw [range_comp]
      exact image_mono hFH
    · rw [Function.comp_apply, e.injective.mem_set_image]
      exact hFH' z
    · change e (F z) = e (γ i u)
      rw [hFγ z u hz]
  · have hset : (e '' H ∩ e '' H') \ ⋃ i, range (e ∘ γ i) = e '' ((H ∩ H') \ ⋃ i, range (γ i)) := by
      rw [image_sdiff e.injective, image_inter e.injective, image_iUnion]
      simp only [range_comp]
    rw [hset]
    exact h5.image e e.continuous.continuousOn

/-- Attaching circles stay attaching circles when every circle is reparametrised by a rotation
of the parameter circle. -/
theorem IsAttachingCircles.comp_mul {H H' : Set M} {γ : Fin g → Circle → M}
    (h : IsAttachingCircles H H' γ) (c : Circle) :
    IsAttachingCircles H H' (fun i u => γ i (c * u)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr : ∀ i, range (fun u => γ i (c * u)) = range (γ i) := fun i => by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c * u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨c⁻¹ * u, by simp⟩
  refine ⟨fun i => (h1 i).comp (Homeomorph.mulLeft c).isEmbedding, fun i => ?_, fun i i' hii' => ?_,
    fun i => ?_, ?_⟩
  · rw [hr]
    exact h2 i
  · change Disjoint (range fun u => γ i (c * u)) (range fun u => γ i' (c * u))
    rw [hr, hr]
    exact h3 hii'
  · obtain ⟨F, hF, hFH, hFH', hFγ⟩ := h4 i
    have hc : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
    let ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
      (Homeomorph.mulLeft₀ (c : ℂ) hc).subtype fun z => by
        simp [Circle.norm_coe]
    have hρ : ∀ z : closedBall (0 : ℂ) 1, ((ρ z : closedBall (0 : ℂ) 1) : ℂ) = c * z :=
      fun z => rfl
    refine ⟨F ∘ ρ, hF.comp ρ.isEmbedding, (range_comp_subset_range _ _).trans hFH, fun z => ?_,
      fun z u hz => ?_⟩
    · rw [Function.comp_apply, hFH', hρ, norm_mul, Circle.norm_coe, one_mul]
    · exact hFγ (ρ z) (c * u) (by rw [hρ, hz, Circle.coe_mul])
  · simp only [hr]
    exact h5

end Attaching

section Clifford

/-- On the Clifford torus of the unit sphere of `ℂ × ℂ`, the circle `u ↦ (u / √2, a / √2)` is an
attaching circle of the solid torus `‖p.1‖ ≤ ‖p.2‖`: it bounds the disc
`z ↦ (z / √2, a √(1 - ‖z‖² / 2))`, and its complement in the torus is an open annulus. -/
theorem isAttachingCircles_clifford (a : Circle)
    {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2)) :
    IsAttachingCircles
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} γ := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcn : ∀ w : ℂ, ‖w / (√2 : ℝ)‖ = ‖w‖ / √2 := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcirc : ∀ u : Circle, ‖(u : ℂ) / (√2 : ℝ)‖ = 1 / √2 := fun u => by
    rw [hcn, Circle.norm_coe]
  have hfst : ∀ i u, (γ i u : ℂ × ℂ).1 = (u : ℂ) / √2 := fun i u => by rw [hγ]
  have hsnd : ∀ i u, (γ i u : ℂ × ℂ).2 = (a : ℂ) / √2 := fun i u => by rw [hγ]
  refine ⟨fun i => ?_, fun i => ?_, fun i i' hii' => absurd (Subsingleton.elim i i') hii',
    fun i => ?_, ?_⟩
  · -- each circle is embedded
    have hcont : Continuous (γ i) := by
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ γ i) =
          fun u : Circle => ((u : ℂ) / (√2 : ℝ), (a : ℂ) / (√2 : ℝ)) := funext fun u => hγ i u
      rw [this]
      fun_prop
    have hinj : Function.Injective (γ i) := by
      intro u v huv
      have h1 : (γ i u : ℂ × ℂ).1 = (γ i v : ℂ × ℂ).1 := by rw [huv]
      rw [hfst, hfst] at h1
      exact Circle.ext ((div_left_inj' hcne).1 h1)
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · -- it lies on the torus
    rintro _ ⟨u, rfl⟩
    constructor
    · change ‖(γ i u : ℂ × ℂ).1‖ ≤ ‖(γ i u : ℂ × ℂ).2‖
      rw [hfst, hsnd, hcirc, hcirc]
    · change ‖(γ i u : ℂ × ℂ).2‖ ≤ ‖(γ i u : ℂ × ℂ).1‖
      rw [hfst, hsnd, hcirc, hcirc]
  · -- the meridian disc
    have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
    have hr : ∀ z : closedBall (0 : ℂ) 1, (1 : ℝ) / 2 ≤ 1 - ‖(z : ℂ)‖ ^ 2 / 2 := fun z => by
      nlinarith [norm_nonneg (z : ℂ), hz1 z]
    have hn2 : ∀ z : closedBall (0 : ℂ) 1,
        ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ = √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z => by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hmem : ∀ z : closedBall (0 : ℂ) 1,
        (((z : ℂ) / (√2 : ℝ), (a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)) : ℂ × ℂ) ∈
          {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun z => by
      change ‖(z : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ ^ 2 = 1
      rw [hcn, hn2, Real.sq_sqrt (by linarith [hr z]), div_pow, hc2]
      ring
    have hle : ∀ z : closedBall (0 : ℂ) 1,
        ‖(z : ℂ)‖ / √2 ≤ √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, hc2]
      nlinarith [norm_nonneg (z : ℂ), hz1 z]
    refine ⟨fun z => ⟨_, hmem z⟩, ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
    · have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
          (⟨_, hmem z⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      refine (hcont.isClosedEmbedding ?_).isEmbedding
      intro z w hzw
      have h1 : (z : ℂ) / (√2 : ℝ) = (w : ℂ) / (√2 : ℝ) :=
        congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).1) hzw
      exact Subtype.ext ((div_left_inj' hcne).1 h1)
    · rintro _ ⟨z, rfl⟩
      change ‖(z : ℂ) / (√2 : ℝ)‖ ≤ ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖
      rw [hcn, hn2]
      exact hle z
    · change ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ ≤ ‖(z : ℂ) / (√2 : ℝ)‖ ↔ ‖(z : ℂ)‖ = 1
      rw [hcn, hn2]
      constructor
      · intro h
        have h2 : 1 - ‖(z : ℂ)‖ ^ 2 / 2 ≤ (‖(z : ℂ)‖ / √2) ^ 2 :=
          Real.sqrt_le_left (by positivity) |>.1 h
        rw [div_pow, hc2] at h2
        nlinarith [norm_nonneg (z : ℂ), hz1 z]
      · intro h
        rw [h]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, hc2]
        norm_num
    · refine Subtype.ext ?_
      rw [hγ]
      change ((z : ℂ) / (√2 : ℝ), (a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)) = _
      have h1 : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
      have h2 : √(1 - ‖(z : ℂ)‖ ^ 2 / 2) = 1 / √2 := by
        rw [h1, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
        field_simp
        rw [hc2]
        norm_num
      rw [h2, hzu]
      push_cast
      rw [mul_one_div]
  · -- the complement of the circle in the torus is connected
    have hT : ∀ q : Circle × Circle, (((q.1 : ℂ) / (√2 : ℝ), (q.2 : ℂ) / (√2 : ℝ)) : ℂ × ℂ) ∈
        {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun q => by
      change ‖(q.1 : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(q.2 : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
      rw [hcirc, hcirc, div_pow, hc2]
      norm_num
    have hTc : Continuous fun q : Circle × Circle =>
        (⟨_, hT q⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hset : ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \ ⋃ i, range (γ i) =
        (fun q : Circle × Circle =>
          (⟨_, hT q⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})) ''
            ((univ : Set Circle) ×ˢ ({a}ᶜ : Set Circle)) := by
      ext p
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have heq : ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ := le_antisymm h1 h2
        have hsum : ‖(p : ℂ × ℂ).1‖ ^ 2 + ‖(p : ℂ × ℂ).2‖ ^ 2 = 1 := p.2
        have hn1 : ‖(p : ℂ × ℂ).1‖ = 1 / √2 := by
          have h3 : ‖(p : ℂ × ℂ).1‖ ^ 2 = (1 / √2) ^ 2 := by
            rw [div_pow, hc2]
            rw [← heq] at hsum
            linarith
          exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
        have hn2 : ‖(p : ℂ × ℂ).2‖ = 1 / √2 := heq ▸ hn1
        obtain ⟨s, hs⟩ : ∃ s : Circle, (s : ℂ) = ((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1 := by
          refine ⟨⟨((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn1,
            mul_one_div_cancel hc.ne']
        obtain ⟨t, ht⟩ : ∃ t : Circle, (t : ℂ) = ((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2 := by
          refine ⟨⟨((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn2,
            mul_one_div_cancel hc.ne']
        have hp1 : (p : ℂ × ℂ) = ((s : ℂ) / (√2 : ℝ), (t : ℂ) / (√2 : ℝ)) := by
          rw [hs, ht, mul_div_cancel_left₀ _ hcne, mul_div_cancel_left₀ _ hcne]
        refine ⟨(s, t), ⟨mem_univ _, fun hta => hp ?_⟩, Subtype.ext hp1.symm⟩
        refine mem_iUnion.2 ⟨0, s, Subtype.ext ?_⟩
        have hta' : t = a := hta
        rw [hγ, hp1, hta']
      · rintro ⟨⟨s, t⟩, ⟨-, hta⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, fun hmem => ?_⟩
        · change ‖(s : ℂ) / (√2 : ℝ)‖ ≤ ‖(t : ℂ) / (√2 : ℝ)‖
          rw [hcirc, hcirc]
        · change ‖(t : ℂ) / (√2 : ℝ)‖ ≤ ‖(s : ℂ) / (√2 : ℝ)‖
          rw [hcirc, hcirc]
        · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
          have h3 : (γ i u : ℂ × ℂ).2 = (t : ℂ) / (√2 : ℝ) :=
            congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).2) hu
          rw [hsnd] at h3
          exact hta (Circle.ext ((div_left_inj' hcne).1 h3.symm))
    rw [hset]
    exact (isConnected_univ.prod (Circle.isPathConnected_compl_singleton a).isConnected).image _
      hTc.continuousOn

/-- On the Clifford torus of the unit sphere of `ℂ × ℂ`, the circle `u ↦ (b / √2, u / √2)` is an
attaching circle of the solid torus `‖p.2‖ ≤ ‖p.1‖`: it is the image of a circle in the first
coordinate under the exchange of the two coordinates. -/
theorem isAttachingCircles_clifford_swap (b : Circle)
    {β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2)) :
    IsAttachingCircles
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} β := by
  -- the upper circle is the image of a lower circle under the exchange of the two coordinates
  let σ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
    (Homeomorph.prodComm ℂ ℂ).subtype fun p => by
      change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ↔ ‖p.2‖ ^ 2 + ‖p.1‖ ^ 2 = 1
      rw [add_comm]
  have hσ : ∀ p, (σ p : ℂ × ℂ) = ((p : ℂ × ℂ).2, (p : ℂ × ℂ).1) := fun p => rfl
  have hσσ : ∀ p, σ (σ p) = p := fun p => Subtype.ext rfl
  have h := (isAttachingCircles_clifford b (γ := fun j => σ ∘ β j) fun j u => by
    change (σ (β j u) : ℂ × ℂ) = _
    rw [hσ, hβ]).image σ
  have h1 : σ '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} =
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨σ p, hp, hσσ p⟩
  have h2 : σ '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} =
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨σ p, hp, hσσ p⟩
  have h3 : (fun j => σ ∘ σ ∘ β j) = β := funext fun j => funext fun u => hσσ (β j u)
  rw [h1, h2, h3] at h
  exact h

/-- There is a curve with the coordinates `u ↦ (u / √2, a / √2)` in the unit sphere of
`ℂ × ℂ`. -/
theorem exists_clifford_circle (a : Circle) :
    ∃ γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ∀ i u, (γ i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmem : ∀ u : Circle, ((((u : ℂ) / (√2 : ℝ), (a : ℂ) / (√2 : ℝ)) : ℂ × ℂ)) ∈
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun u => by
    change ‖(u : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(a : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, Circle.norm_coe,
      Circle.norm_coe, div_pow, hc2]
    norm_num
  exact ⟨fun _ u => ⟨_, hmem u⟩, fun _ _ => rfl⟩

/-- There is a curve with the coordinates `u ↦ (b / √2, u / √2)` in the unit sphere of
`ℂ × ℂ`. -/
theorem exists_clifford_circle_swap (b : Circle) :
    ∃ γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ∀ i u, (γ i u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmem : ∀ u : Circle, ((((b : ℂ) / (√2 : ℝ), (u : ℂ) / (√2 : ℝ)) : ℂ × ℂ)) ∈
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun u => by
    change ‖(b : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(u : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, Circle.norm_coe,
      Circle.norm_coe, div_pow, hc2]
    norm_num
  exact ⟨fun _ u => ⟨_, hmem u⟩, fun _ _ => rfl⟩

end Clifford

end Manifold3
