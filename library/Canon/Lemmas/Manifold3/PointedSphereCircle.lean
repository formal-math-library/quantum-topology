/-
The standard diagram of the product of the two-sphere and the circle as a pointed Heegaard
diagram: neither nice nor admissible.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.HeegaardFloer.SphereCircles

/-!
# The standard pointed diagram of the product of the two-sphere and the circle

The product of the two-sphere and the circle is split by the equator of the sphere into two
solid tori. The equator over a point `a` of the circle as lower circle and the equator over
another point `b` as upper circle form a Heegaard diagram of genus one whose circles do not
meet. They cut the Heegaard torus into two annuli. With one basepoint, one of the annuli holds
no basepoint: it is not a polygon, and it is a periodic domain, so the diagram is neither nice
nor admissible.

## Main results

* `Manifold3.isPointedHeegaardDiagram_sphereCircle`: the pointed Heegaard diagram.
* `Manifold3.not_isNiceDiagram_sphereCircle`, `Manifold3.not_isAdmissibleDiagram_sphereCircle`:
  with the equators over `1` and `-1` and all basepoints on one side, it is neither nice nor
  admissible.
* `Manifold3.exists_isPointedHeegaardDiagram_sphereCircle`: a pointed Heegaard diagram that is
  neither nice nor admissible with respect to its basepoint.
-/

open Set Topology Metric

namespace Manifold3

variable {γ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {a b : Circle}

/-- The equator over the point `a` of the circle consists of the points of the Heegaard torus
that lie over `a`. -/
theorem mem_circleSet_sphereCircle
    (hγ₁ : ∀ i u, (γ i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hγ₂ : ∀ i u, (γ i u).2 = a)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    p ∈ circleSet γ ↔ p.1.1 2 = 0 ∧ p.2 = a := by
  constructor
  · intro h
    obtain ⟨i, u, rfl⟩ := mem_circleSet.1 h
    exact ⟨by rw [hγ₁]; rfl, hγ₂ i u⟩
  · rintro ⟨h2, ha⟩
    have hx := sphere_fin_three_sq p.1
    rw [h2] at hx
    have hu : ‖(⟨p.1.1 0, p.1.1 1⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine mem_circleSet.2 ⟨0, (⟨⟨_, _⟩, mem_sphere_zero_iff_norm.2 hu⟩ : Circle),
      Prod.ext (Subtype.ext ((hγ₁ _ _).trans ?_)) ((hγ₂ _ _).trans ha.symm)⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm

/-- The equator over `a` as lower circle, the equator over another point `b` as upper circle
and a basepoint of the Heegaard torus over a third point form a pointed Heegaard diagram of
genus one with one basepoint of the product of the two-sphere and the circle. The two circles
do not meet. -/
theorem isPointedHeegaardDiagram_sphereCircle (hab : a ≠ b)
    (hα₁ : ∀ i u, (α i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, (β j u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hβ₂ : ∀ j u, (β j u).2 = b)
    {w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hw : (w 0).1.1 2 = 0 ∧ (w 0).2 ≠ a ∧ (w 0).2 ≠ b) :
    IsPointedHeegaardDiagram 1 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2} α β w := by
  refine isPointedHeegaardDiagram_one_iff.2
    ⟨isHeegaardDiagram_sphereCircle a b hα₁ hα₂ hβ₁ hβ₂, fun p hp => ?_, ⟨hw.1.le, hw.1.ge⟩, ?_⟩
  · exact absurd (((mem_circleSet_sphereCircle hα₁ hα₂ p).1 hp.1).2.symm.trans
      ((mem_circleSet_sphereCircle hβ₁ hβ₂ p).1 hp.2).2) hab
  · rintro (h | h)
    · exact hw.2.1 ((mem_circleSet_sphereCircle hα₁ hα₂ _).1 h).2
    · exact hw.2.2 ((mem_circleSet_sphereCircle hβ₁ hβ₂ _).1 h).2

/-- With the equators over `1` and `-1`, the region of a point of the Heegaard torus over the
lower half of the circle lies over the lower half of the circle. -/
theorem im_snd_neg_of_mem_connectedComponentIn_sphereCircle
    (hα₁ : ∀ i u, (α i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, (β j u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hβ₂ : ∀ j u, (β j u).2 = -1)
    {y z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} (hy : (y.2 : ℂ).im < 0)
    (hz : z ∈ connectedComponentIn
      (({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) \
          (circleSet α ∪ circleSet β)) y) :
    (z.2 : ℂ).im < 0 := by
  have hy' : y ∈ ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) \
        (circleSet α ∪ circleSet β) := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hne : ∀ p ∈ connectedComponentIn
      (({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) \
          (circleSet α ∪ circleSet β)) y, -(p.2 : ℂ).im ≠ 0 := by
    intro p hp h0
    obtain ⟨⟨h1, h2⟩, hAB⟩ := connectedComponentIn_subset _ _ hp
    have h20 : p.1.1 2 = 0 := le_antisymm h1 h2
    have him : (p.2 : ℂ).im = 0 := neg_eq_zero.1 h0
    have hre : (p.2 : ℂ).re = 1 ∨ (p.2 : ℂ).re = -1 := by
      have h := Circle.normSq_coe p.2
      rw [Complex.normSq_apply, him] at h
      have : ((p.2 : ℂ).re - 1) * ((p.2 : ℂ).re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hre with hre | hre
    · exact hAB (Or.inl ((mem_circleSet_sphereCircle hα₁ hα₂ p).2
        ⟨h20, Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))⟩))
    · exact hAB (Or.inr ((mem_circleSet_sphereCircle hβ₁ hβ₂ p).2
        ⟨h20, Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))⟩))
  have hc : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => -(p.2 : ℂ).im :=
    (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)).neg
  have h := HeegaardFloer.pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
    hc.continuousOn hne (mem_connectedComponentIn hy') hz (by linarith)
  linarith

/-- With the equators over `1` and `-1` and all basepoints over the upper half of the circle,
the two circles do not meet and the annulus over the lower half of the circle is a region
without basepoint. -/
theorem exists_disjoint_region_sphereCircle
    (hα₁ : ∀ i u, (α i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, (β j u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hβ₂ : ∀ j u, (β j u).2 = -1)
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hb : ∀ y ∈ b, 0 < (y.2 : ℂ).im) :
    circleSet α ∩ circleSet β = ∅ ∧
      ∃ y ∈ ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) \
            (circleSet α ∪ circleSet β),
        Disjoint (connectedComponentIn
          (({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
            {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) \
              (circleSet α ∪ circleSet β)) y) b := by
  have hAB : circleSet α ∩ circleSet β = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have h1 := ((mem_circleSet_sphereCircle hα₁ hα₂ p).1 hp.1).2.symm.trans
      ((mem_circleSet_sphereCircle hβ₁ hβ₂ p).1 hp.2).2
    have h2 := congrArg (fun u : Circle => (u : ℂ).re) h1
    norm_num at h2
  have him : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).im = -1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
  obtain ⟨y, hy2, hyim⟩ : ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      y.1.1 2 = 0 ∧ (y.2 : ℂ).im = -1 :=
    ⟨(⟨_, equatorPoint_mem_sphere 1⟩, Circle.exp (-(Real.pi / 2))), rfl, him⟩
  refine ⟨hAB, y, ⟨⟨hy2.le, hy2.ge⟩, ?_⟩, disjoint_left.2 fun z hz hzb => ?_⟩
  · rintro (h' | h')
    · have h1 := congrArg (fun u : Circle => (u : ℂ).im)
        ((mem_circleSet_sphereCircle hα₁ hα₂ _).1 h').2
      simp only [hyim] at h1
      norm_num at h1
    · have h1 := congrArg (fun u : Circle => (u : ℂ).im)
        ((mem_circleSet_sphereCircle hβ₁ hβ₂ _).1 h').2
      simp only [hyim] at h1
      norm_num at h1
  · have h1 := im_snd_neg_of_mem_connectedComponentIn_sphereCircle hα₁ hα₂ hβ₁ hβ₂
      (y := y) (by rw [hyim]; norm_num) hz
    exact lt_asymm h1 (hb z hzb)

/-- With the equators over `1` and `-1` and all basepoints over the upper half of the circle,
the diagram is not nice: the annulus over the lower half of the circle holds no basepoint and
has no corner. -/
theorem not_isNiceDiagram_sphereCircle
    (hα₁ : ∀ i u, (α i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, (β j u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hβ₂ : ∀ j u, (β j u).2 = -1)
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hb : ∀ y ∈ b, 0 < (y.2 : ℂ).im) :
    ¬ IsNiceDiagram
      ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) α β b := by
  intro h
  obtain ⟨hAB, y, hy, hd⟩ := exists_disjoint_region_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb
  exact h.not_disjoint_of_inter_eq_empty hAB hy hd

/-- With the equators over `1` and `-1` and all basepoints over the upper half of the circle,
the diagram is not admissible: the annulus over the lower half of the circle, taken once, is a
periodic domain that avoids the basepoints. -/
theorem not_isAdmissibleDiagram_sphereCircle
    (hα₁ : ∀ i u, (α i u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hα₂ : ∀ i u, (α i u).2 = 1)
    (hβ₁ : ∀ j u, (β j u).1.1 = !₂[(u : ℂ).re, (u : ℂ).im, 0]) (hβ₂ : ∀ j u, (β j u).2 = -1)
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hb : ∀ y ∈ b, 0 < (y.2 : ℂ).im) :
    ¬ IsAdmissibleDiagram
      ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) α β b := by
  intro h
  obtain ⟨hAB, y, hy, hd⟩ := exists_disjoint_region_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb
  exact h.not_disjoint_of_inter_eq_empty hAB hy hd

/-- A pointed Heegaard diagram that is neither nice nor admissible with respect to its
basepoint: the equators over `1` and `-1` in the product of the two-sphere and the circle, with
a basepoint over the point `i` of the circle. -/
theorem exists_isPointedHeegaardDiagram_sphereCircle :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      IsPointedHeegaardDiagram 1 1
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2} α β w ∧
      ¬ IsNiceDiagram
        ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) α β (range w) ∧
      ¬ IsAdmissibleDiagram
        ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1.1 2 ≤ 0} ∩
          {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ p.1.1 2}) α β (range w) := by
  obtain ⟨α, hα₁, hα₂⟩ := exists_sphereCircle_equator 1
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_sphereCircle_equator (-1)
  have him : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have hb : ∀ y ∈ range fun _ : Fin 1 =>
      ((⟨_, equatorPoint_mem_sphere 1⟩, Circle.exp (Real.pi / 2)) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle), 0 < (y.2 : ℂ).im := by
    rintro _ ⟨-, rfl⟩
    change 0 < ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im
    rw [him]
    exact one_pos
  refine ⟨α, β, fun _ => (⟨_, equatorPoint_mem_sphere 1⟩, Circle.exp (Real.pi / 2)),
    isPointedHeegaardDiagram_sphereCircle (fun h => ?_) hα₁ hα₂ hβ₁ hβ₂ ⟨rfl, fun h => ?_,
      fun h => ?_⟩,
    not_isNiceDiagram_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb,
    not_isAdmissibleDiagram_sphereCircle hα₁ hα₂ hβ₁ hβ₂ hb⟩
  · have h1 := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num at h1
  · have h1 := congrArg (fun u : Circle => (u : ℂ).im) h
    simp only [him] at h1
    norm_num at h1
  · have h1 := congrArg (fun u : Circle => (u : ℂ).im) h
    simp only [him] at h1
    norm_num at h1

end Manifold3
