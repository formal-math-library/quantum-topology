/-
The Heegaard diagram of genus one of the product of the two-sphere and the circle.
-/
import Canon.Lemmas.Manifold3.HeegaardCode
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The standard Heegaard diagram of the product of the two-sphere and the circle

The product of the unit sphere of `EuclideanSpace ℝ (Fin 3)` and the circle is split by the
equator of the sphere into two solid tori, hemisphere times circle: a Heegaard splitting of genus
one. A hemisphere times a point is a meridian disc of its solid torus, so an equator times a point
is an attaching circle of both solid tori. Two such circles over different points of the circle
factor are disjoint: a Heegaard diagram of genus one without crossings.

## Main results

* `Manifold3.isHeegaardSplitting_sphereCircle`: the splitting into the two solid tori.
* `Manifold3.isHeegaardDiagram_sphereCircle`: the diagram whose lower circle is the equator over
  a point `a` of the circle and whose upper circle is the equator over a point `b`.
* `Manifold3.isHeegaardCode_sphereCircle`: for `a ≠ b` this diagram has the code without
  crossings, for every orientation.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- A point of `EuclideanSpace ℝ (Fin 3)` has norm one exactly when its squared coordinates add
up to one. -/
theorem norm_eq_one_iff_fin_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The squared coordinates of a point of the unit sphere of `EuclideanSpace ℝ (Fin 3)` add up to
one. -/
theorem sphere_fin_three_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 :=
  (norm_eq_one_iff_fin_three _).1 (mem_sphere_zero_iff_norm.1 x.2)

/-- The point of the unit sphere over the point `z` of the closed unit disc, on the side of the
sign `σ`: its third coordinate is `σ √(1 - ‖z‖²)`. -/
theorem capPoint_mem_sphere {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (!₂[z.re, z.im, σ * √(1 - ‖z‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_fin_three]
  have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [mul_pow, hσ, one_mul, Real.sq_sqrt h0, h1]
  ring

/-- The point of the equator of the unit sphere over the point `u` of the unit circle. -/
theorem equatorPoint_mem_sphere (u : Circle) :
    (!₂[(u : ℂ).re, (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := capPoint_mem_sphere (σ := 1) (by norm_num) (z := (u : ℂ)) (by rw [Circle.norm_coe])
  rw [Circle.norm_coe] at h
  simpa using h

/-- For a point of the unit sphere, the complex number formed by its first two coordinates has
squared norm one minus the square of the third coordinate. -/
theorem sq_norm_sphere_fst (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I‖ ^ 2 =
      1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith [sphere_fin_three_sq x]

section Half

variable {H H' : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}

/-- The part of the product of the two-sphere and the circle over a closed hemisphere of the
sphere is a solid torus, homeomorphic to the handlebody of genus one; its points over the equator
are those sent to the boundary surface. The hemisphere is the one where the third coordinate has
the sign `σ`. -/
theorem exists_homeomorph_sphereCircle_half {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hH : ∀ p, p ∈ H ↔ 0 ≤ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p, p ∈ H' ↔ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) :
    ∃ e : H ≃ₜ handlebody 1, ∀ p : H,
      (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∈ H' ↔
        (e p : ℂ × ℝ) ∈ frontier (handlebody 1) := by
  obtain ⟨c, hc⟩ := exists_homeomorph_handlebody_one
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hdisc : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      (((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        ((p.1 : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), sq_norm_sphere_fst]
    nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)]
  let f : H → closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨_, hdisc p⟩, (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).2)
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 :
        ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 0
          + ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 1
            * Complex.I =
        ((q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 0
          + ((q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 1
            * Complex.I :=
      congrArg (fun r : closedBall (0 : ℂ) 1 × Circle => (r.1 : ℂ)) hpq
    have h2 : (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).2 =
        (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).2 :=
      congrArg (fun r : closedBall (0 : ℂ) 1 × Circle => r.2) hpq
    have h0 := congrArg Complex.re h1
    have h1' := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at h0 h1'
    have hp := (hH p).1 p.2
    have hq := (hH q).1 q.2
    have hsq : (σ * ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 :
          EuclideanSpace ℝ (Fin 3)) 2) ^ 2 =
        (σ * ((q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 :
          EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
      rw [mul_pow, mul_pow, hσ]
      linarith [sphere_fin_three_sq (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1,
        sphere_fin_three_sq (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1,
        congrArg (fun t : ℝ => t ^ 2) h0, congrArg (fun t : ℝ => t ^ 2) h1']
    have h2' := mul_left_cancel₀ hσ0 ((sq_eq_sq₀ hp hq).1 hsq)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) h2)
    ext i
    fin_cases i
    · exact h0
    · exact h1'
    · exact h2'
  have hsurj : Function.Surjective f := by
    rintro ⟨z, w⟩
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    refine ⟨⟨(⟨_, capPoint_mem_sphere hσ hz⟩, w), (hH _).2 ?_⟩, ?_⟩
    · change 0 ≤ σ * (σ * √(1 - ‖(z : ℂ)‖ ^ 2))
      rw [← mul_assoc, ← sq, hσ, one_mul]
      exact Real.sqrt_nonneg _
    · refine Prod.ext (Subtype.ext ?_) rfl
      change (((z : ℂ).re : ℝ) : ℂ) + (((z : ℂ).im : ℝ) : ℂ) * Complex.I = z
      exact Complex.re_add_im _
  have hclosed : IsClosed H := by
    have : H = (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' Ici 0 := by
      ext p
      exact hH p
    rw [this]
    exact isClosed_Ici.preimage (by fun_prop)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hclosed.isCompact
  let d : H ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf
  refine ⟨d.trans c.symm, fun p => ?_⟩
  rw [hc, Homeomorph.trans_apply, c.apply_symm_apply, hH']
  change _ ↔
    ‖((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 0
      + ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 : EuclideanSpace ℝ (Fin 3)) 1
        * Complex.I‖ = 1
  have hp := (hH p).1 p.2
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq_norm_sphere_fst]
  constructor
  · intro h
    have h0 : ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 :
        EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have := le_antisymm h hp
      exact (mul_eq_zero.1 this).resolve_left hσ0
    rw [h0]
    norm_num
  · intro h
    have h0 : ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 :
        EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have h3 : ((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle).1 :
        EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [h0, mul_zero]

/-- On the torus over the equator, the equator over a point `a` of the circle is an attaching
circle of the solid torus over a closed hemisphere: it bounds the hemisphere over `a`, and its
complement in the torus is an open annulus. -/
theorem isAttachingCircles_sphereCircle {σ : ℝ} (hσ : σ ^ 2 = 1) (a : Circle)
    (hH : ∀ p, p ∈ H ↔ 0 ≤ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p, p ∈ H' ↔ σ * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0)
    {γ : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hγ₁ : ∀ i u, ((γ i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hγ₂ : ∀ i u, (γ i u).2 = a) :
    IsAttachingCircles H H' γ := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hthird : ∀ i u, ((γ i u).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := fun i u => by
    rw [hγ₁]
    rfl
  refine ⟨fun i => ?_, fun i => ?_, fun i i' hii' => absurd (Subsingleton.elim i i') hii',
    fun i => ?_, ?_⟩
  · -- each circle is embedded
    have hcont : Continuous (γ i) := by
      refine Continuous.prodMk (continuous_induced_rng.2 ?_) ?_
      · have : (Subtype.val ∘ fun u => (γ i u).1) = fun u : Circle =>
            (!₂[(u : ℂ).re, (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) := funext fun u => hγ₁ i u
        rw [this]
        fun_prop
      · have : (fun u => (γ i u).2) = fun _ => a := funext fun u => hγ₂ i u
        rw [this]
        exact continuous_const
    have hinj : Function.Injective (γ i) := by
      intro u v huv
      have h1 : ((γ i u).1 : EuclideanSpace ℝ (Fin 3)) =
          ((γ i v).1 : EuclideanSpace ℝ (Fin 3)) := by
        rw [huv]
      rw [hγ₁, hγ₁] at h1
      have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 0
      have h1' := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 1
      exact Circle.ext (Complex.ext h0 h1')
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · -- it lies over the equator
    rintro _ ⟨u, rfl⟩
    refine ⟨(hH _).2 ?_, (hH' _).2 ?_⟩
    · rw [hthird, mul_zero]
    · rw [hthird, mul_zero]
  · -- the hemisphere over `a`
    have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
    have hF3 : ∀ z : closedBall (0 : ℂ) 1,
        σ * (!₂[(z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) 2 =
          √(1 - ‖(z : ℂ)‖ ^ 2) := fun z => by
      change σ * (σ * √(1 - ‖(z : ℂ)‖ ^ 2)) = _
      rw [← mul_assoc, ← sq, hσ, one_mul]
    refine ⟨fun z => (⟨_, capPoint_mem_sphere hσ (hz1 z)⟩, a), ?_, ?_, fun z => ?_,
      fun z u hzu => ?_⟩
    · have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
          (((⟨_, capPoint_mem_sphere hσ (hz1 z)⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), a) :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const
        fun_prop
      refine (hcont.isClosedEmbedding ?_).isEmbedding
      intro z w hzw
      have h1 : (!₂[(z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) =
          !₂[(w : ℂ).re, (w : ℂ).im, σ * √(1 - ‖(w : ℂ)‖ ^ 2)] :=
        congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
          (p.1 : EuclideanSpace ℝ (Fin 3))) hzw
      have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 0
      have h1' := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h1) 1
      exact Subtype.ext (Complex.ext h0 h1')
    · rintro _ ⟨z, rfl⟩
      refine (hH _).2 ?_
      rw [hF3]
      exact Real.sqrt_nonneg _
    · rw [hH', hF3]
      constructor
      · intro h
        have h2 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 :=
          Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
        nlinarith [norm_nonneg (z : ℂ), hz1 z]
      · intro h
        rw [h]
        norm_num
    · refine Prod.ext (Subtype.ext ?_) (hγ₂ i u).symm
      rw [hγ₁]
      change (!₂[(z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) = _
      have h1 : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
      rw [h1, hzu]
      norm_num
  · -- the complement of the circle in the torus is connected
    have hT : ∀ q : Circle × Circle,
        (!₂[(q.1 : ℂ).re, (q.1 : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => equatorPoint_mem_sphere q.1
    have hTc : Continuous fun q : Circle × Circle =>
        (((⟨_, hT q⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), q.2) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
      fun_prop
    have hset : (H ∩ H') \ ⋃ i, range (γ i) =
        (fun q : Circle × Circle =>
          (((⟨_, hT q⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), q.2) :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) ''
              ((univ : Set Circle) ×ˢ ({a}ᶜ : Set Circle)) := by
      ext p
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have h0 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 :=
          (mul_eq_zero.1 (le_antisymm ((hH' p).1 h2) ((hH p).1 h1))).resolve_left hσ0
        have hn : ‖((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
            ((p.1 : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq_norm_sphere_fst, h0]
          norm_num
        have hp1 : (p.1 : EuclideanSpace ℝ (Fin 3)) =
            !₂[(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1, 0] := by
          ext i
          fin_cases i
          · rfl
          · rfl
          · exact h0
        obtain ⟨s, hs⟩ : ∃ s : Circle, (s : ℂ) = ((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
            ((p.1 : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I :=
          ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
        have hre : (s : ℂ).re = (p.1 : EuclideanSpace ℝ (Fin 3)) 0 := by rw [hs]; simp
        have him : (s : ℂ).im = (p.1 : EuclideanSpace ℝ (Fin 3)) 1 := by rw [hs]; simp
        refine ⟨(s, p.2), ⟨mem_univ _, fun hpa => hp ?_⟩, Prod.ext (Subtype.ext ?_) rfl⟩
        · refine mem_iUnion.2 ⟨0, s, Prod.ext (Subtype.ext ?_) ?_⟩
          · rw [hγ₁, hre, him]
            exact hp1.symm
          · rw [hγ₂]
            exact (show p.2 = a from hpa).symm
        · change (!₂[(s : ℂ).re, (s : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) = _
          rw [hre, him]
          exact hp1.symm
      · rintro ⟨⟨s, t⟩, ⟨-, hta⟩, rfl⟩
        refine ⟨⟨(hH _).2 ?_, (hH' _).2 ?_⟩, fun hmem => ?_⟩
        · change 0 ≤ σ * (0 : ℝ)
          rw [mul_zero]
        · change σ * (0 : ℝ) ≤ 0
          rw [mul_zero]
        · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
          have h3 : (γ i u).2 = t :=
            congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => p.2) hu
          rw [hγ₂] at h3
          exact hta h3.symm
    rw [hset]
    exact (isConnected_univ.prod (Circle.isPathConnected_compl_singleton a).isConnected).image _
      hTc.continuousOn

end Half

/-- The equator of the two-sphere splits the product of the two-sphere and the circle into the
two solid tori over the closed hemispheres: a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting_sphereCircle :
    IsHeegaardSplitting 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} :=
  ⟨eq_univ_of_forall fun p => le_total ((p.1 : EuclideanSpace ℝ (Fin 3)) 2) 0,
    exists_homeomorph_sphereCircle_half (σ := -1) (by norm_num) (fun p => by simp)
      (fun p => by simp),
    exists_homeomorph_sphereCircle_half (σ := 1) (by norm_num) (fun p => by simp)
      (fun p => by simp)⟩

/-- The standard Heegaard diagram of genus one of the product of the two-sphere and the circle:
the lower circle is the equator over a point `a` of the circle and the upper circle the equator
over a point `b`. -/
theorem isHeegaardDiagram_sphereCircle (a b : Circle)
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = b) :
    IsHeegaardDiagram 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β :=
  isHeegaardDiagram_iff.2 ⟨isHeegaardSplitting_sphereCircle,
    isAttachingCircles_sphereCircle (σ := -1) (by norm_num) a (fun p => by simp)
      (fun p => by simp) hα₁ hα₂,
    isAttachingCircles_sphereCircle (σ := 1) (by norm_num) b (fun p => by simp)
      (fun p => by simp) hβ₁ hβ₂⟩

/-- The equator over a point `a` of the circle, as a parametrised circle in the product of the
two-sphere and the circle. -/
theorem exists_sphereCircle_equator (a : Circle) :
    ∃ γ : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      (∀ i u, ((γ i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0]) ∧
        ∀ i u, (γ i u).2 = a :=
  ⟨fun _ u => (⟨_, equatorPoint_mem_sphere u⟩, a), fun _ _ => rfl, fun _ _ => rfl⟩

section Code

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A Heegaard diagram whose lower circles are disjoint from its upper circles has the code
without crossings, for every orientation. -/
theorem IsHeegaardDiagram.isHeegaardCode_of_disjoint [T2Space M] (o : Manifold.Orientation I M)
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} (h : IsHeegaardDiagram g H₁ H₂ α β)
    (hd : ∀ i j u v, α i u ≠ β j v) {X : Type*} [IsEmpty X] (ε : X → ℤˣ) :
    IsHeegaardCode o H₁ H₂ α β (fun _ => []) (fun _ => []) ε :=
  ⟨h, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    fun i₀ j₀ u v huv => absurd huv (hd i₀ j₀ u v), fun _ => ⟨List.Pairwise.nil, isEmptyElim⟩,
    fun _ => ⟨List.Pairwise.nil, isEmptyElim⟩⟩

end Code

/-- The standard Heegaard diagram of genus one of the product of the two-sphere and the circle,
with the two equators over different points of the circle, has the code without crossings, for
every orientation. -/
theorem isHeegaardCode_sphereCircle {a b : Circle} (hab : a ≠ b)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = b) {X : Type*} [IsEmpty X] (ε : X → ℤˣ) :
    IsHeegaardCode o
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β (fun _ => []) (fun _ => []) ε :=
  (isHeegaardDiagram_sphereCircle a b hα₁ hα₂ hβ₁ hβ₂).isHeegaardCode_of_disjoint o
    (fun i j u v huv => hab (by rw [← hα₂ i u, ← hβ₂ j v, huv])) ε

end Manifold3
