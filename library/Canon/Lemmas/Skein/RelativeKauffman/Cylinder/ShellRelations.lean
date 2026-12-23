/-
The relative Kauffman skein module of the cylinder: shells of coned links and the relations.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ShellParam

/-!
# Shells of coned links and the skein relations

The shell of a link of the cylinder along a motion of the framed points is the link made smaller
by a homothety about the centre, continued to the lateral surface by the strips that the moving
framed points sweep out.  This file shows that taking shells respects the relations of the
relative Kauffman skein module: the shells of a coned Kauffman quadruple form a Kauffman
quadruple, the shells of a coned twist form a twist and the shells of a coned union with a
trivial component form such a union.  The coordinate ball of the relation is the given one
followed by the homothety; the strips of a shell lie at distance at least the ratio from the
axis, so they do not meet its image.

## Main results

* `Skein.RelKauffmanCylinder.shellSet_inter_image_homothety`,
  `Skein.RelKauffmanCylinder.shellSet_diff_image_homothety`: a shell inside and outside the
  homothetic image of a set in the interior of the cylinder.
* `Skein.RelKauffmanCylinder.isCrossStrip_homothety`,
  `Skein.RelKauffmanCylinder.isArcCrossStrip_homothety`: pieces cut across the bands of a link
  give pieces cut across the bands of its shell.
* `Skein.RelKauffmanCylinder.isConedLink_shellSet`,
  `Skein.RelKauffmanCylinder.isConedMatched_shellSet`: the shell of a coned link is a coned link,
  with the same matching.
* `Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_shellSet`,
  `Skein.RelKauffmanCylinder.isRelFramingTwist_shellSet`,
  `Skein.RelKauffmanCylinder.isRelTrivialUnion_shellSet`: shells and the three relations.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Shells and homothetic images -/

/-- The strips of a shell do not meet the homothetic image of the interior of the cylinder: they
lie at distance at least `ρ` from the axis. -/
theorem homothety_notMem_image_homothety_interior {k : ℕ} {P : ℝ → Fin k → ℝ → E3}
    (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) (i : Fin k)
    {r : ℝ} (hr : r ∈ Icc ρ 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    homothety r (P (g r) i t) ∉ homothety ρ '' interior cyl := by
  rintro ⟨q, hq, hqe⟩
  have hlt := sq_add_sq_lt_one_of_mem_interior_cyl hq
  have hρ := hg.radius.1
  have hsq : ρ ^ 2 * (q 0 ^ 2 + q 1 ^ 2) = r ^ 2 := by
    rw [← homothety_radius, hqe, homothety_radius, hP.side (g r) (hg.mem r) i t ht, mul_one]
  have hρr : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ.le hr.1 2
  nlinarith [pow_pos hρ 2]

/-- Inside the homothetic image of a set in the interior of the cylinder, the shell of a link is
the homothetic image of the link. -/
theorem shellSet_inter_image_homothety {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P)
    {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {B : Set E3}
    (hB : B ⊆ interior cyl) (L : Set E3) :
    shellSet P ρ g L ∩ homothety ρ '' B = homothety ρ '' (L ∩ B) := by
  rw [shellSet, union_inter_distrib_right, image_inter (homothety_injective hg.radius.1.ne')]
  refine union_eq_left.2 ?_
  rintro x ⟨⟨i, r, hr, t, ht, rfl⟩, hx⟩
  exact absurd (image_mono hB hx) (homothety_notMem_image_homothety_interior hP hg i hr ht)

/-- Outside the homothetic image of a set, the shell of a link depends only on the link outside
the set. -/
theorem shellSet_diff_image_homothety {k : ℕ} (P : ℝ → Fin k → ℝ → E3) {ρ : ℝ} (hρ : ρ ≠ 0)
    (g : ℝ → ℝ) {B L L' : Set E3} (h : L \ B = L' \ B) :
    shellSet P ρ g L \ homothety ρ '' B = shellSet P ρ g L' \ homothety ρ '' B := by
  rw [shellSet, shellSet, union_sdiff_distrib, union_sdiff_distrib,
    ← image_sdiff (homothety_injective hρ), ← image_sdiff (homothety_injective hρ), h]

/-- The shell of a union of a link with a set is the union of the shell of the link with the
homothetic image of the set. -/
theorem shellSet_union {k : ℕ} (P : ℝ → Fin k → ℝ → E3) (ρ : ℝ) (g : ℝ → ℝ) (L X : Set E3) :
    shellSet P ρ g (L ∪ X) = shellSet P ρ g L ∪ homothety ρ '' X := by
  rw [shellSet, shellSet, image_union, union_right_comm]

/-- The homothetic image of a set in the interior of the cylinder that misses a link misses the
shell of the link. -/
theorem disjoint_image_homothety_shellSet {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P)
    {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {B L : Set E3}
    (hB : B ⊆ interior cyl) (h : Disjoint B L) :
    Disjoint (homothety ρ '' B) (shellSet P ρ g L) := by
  rw [disjoint_iff_inter_eq_empty, inter_comm, shellSet_inter_image_homothety hP hg hB,
    inter_comm, disjoint_iff_inter_eq_empty.1 h, image_empty]

/-! ## Cross strips of shells -/

/-- A piece cut across an annulus stays one after a homothety. -/
theorem isCrossStrip_homothety {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3}
    {σ : ℝ × ℝ → E3} (h : IsCrossStrip b φ σ) (ρ : ℝ) :
    IsCrossStrip (fun i p => homothety ρ (b i p)) (homothety ρ ∘ φ) σ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  exact ⟨i, t₀, c, e, hc, he, fun t ht s hs => congrArg (homothety ρ) (h t ht s hs)⟩

/-- A piece cut across a rectangle is, after a homothety, a piece cut across a rectangle whose
middle half is the homothetic image of the rectangle run through at twice the speed. -/
theorem isArcCrossStrip_homothety {m : ℕ} {a a' : Fin m → ℝ × ℝ → E3} {φ : E3 → E3}
    {σ : ℝ × ℝ → E3} (h : IsArcCrossStrip a φ σ) {ρ : ℝ}
    (hmid : ∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
      a' j (s, t) = homothety ρ (a j (2 * s - 1 / 2, t))) :
    IsArcCrossStrip a' (homothety ρ ∘ φ) σ := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, t₀ / 2 + 1 / 4, c / 2, e, div_ne_zero hc two_ne_zero, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h t ht s hs
  have hes : |e * s| ≤ 1 := by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hmid j _ _ (by linarith) (by linarith) hes]
  have harg : 2 * (t₀ / 2 + 1 / 4 + c / 2 * t) - 1 / 2 = t₀ + c * t := by ring
  rw [harg, h2]
  rfl

/-! ## Shells of coned links -/

/-- **The shell of a coned link is a coned link** for the framed points at the end of
the motion; a link of rectangles stays a link of rectangles with the same matching. -/
theorem isConedLink_shellSet {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ}
    {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L : Set E3}
    (hL : IsConedLink (P g₀) ε L) :
    ∃ ε' : ℝ, 0 < ε' ∧ IsConedLink (P g₁) ε' (shellSet P ρ g L) := by
  obtain ⟨n, m, b, a, hpar, hcon, rfl⟩ := hL
  obtain ⟨ε', a', hε', hpar', hcon', hset, -, -, -⟩ := exists_param_shellSet hP hg hε hpar hcon
  exact ⟨ε', hε', n, m, _, a', hpar', hcon', hset⟩

/-- The shell of a coned link of rectangles. -/
theorem isConedMatched_shellSet {n : ℕ} {P : ℝ → Fin (2 * n) → ℝ → E3} (hP : IsMotion P)
    {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L : Set E3}
    {m : Equiv.Perm (Fin (2 * n))} (hL : IsConedMatched (P g₀) ε m L) :
    ∃ ε' : ℝ, 0 < ε' ∧ IsConedMatched (P g₁) ε' m (shellSet P ρ g L) := by
  obtain ⟨a, hpar, hcon, rfl, hm⟩ := hL
  obtain ⟨ε', a', hε', hpar', hcon', hset, -, h0, h1⟩ :=
    exists_param_shellSet hP hg hε hpar hcon
  have hb : (fun (i : Fin 0) (p : ℝ × ℝ) => homothety ρ ((i.elim0 : ℝ × ℝ → E3) p)) =
      fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  have hempty : ∀ b : Fin 0 → ℝ × ℝ → E3, bandSet b = ∅ := fun b =>
    eq_empty_of_forall_notMem fun x hx => hx.choose.elim0
  rw [hb] at hpar' hset
  simp only [hempty, empty_union] at hset
  refine ⟨ε', hε', a', hpar', hcon', hset, fun j => ?_⟩
  · obtain ⟨i, hi0, hi1⟩ := hm j
    exact ⟨i, h0 j i hi0, h1 j (m i) hi1⟩

/-- A coned link is a relative link. -/
theorem IsConedLink.isRelLink {k : ℕ} {ξ : Fin k → ℝ → E3} {ε : ℝ} {L : Set E3}
    (h : IsConedLink ξ ε L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L := by
  obtain ⟨n, m, b, a, hpar, -, hL⟩ := h
  exact ⟨n, m, b, a, hpar, hL⟩

/-- The shell of a coned link is a relative link for the framed points at the end of the
motion. -/
theorem isRelLink_shellSet {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ}
    {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L : Set E3}
    (hL : IsConedLink (P g₀) ε L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P g₁) (shellSet P ρ g L) := by
  obtain ⟨ε', -, h⟩ := isConedLink_shellSet hP hg hε hL
  exact h.isRelLink

/-! ## Shells and the relations -/

/-- **The shells of a coned Kauffman quadruple form a Kauffman quadruple** (chart:
the homothety after the chart). -/
theorem isRelKauffmanQuadruple_shellSet (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ}
    (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {Lp Lm L0 Li : Set E3}
    (h : IsConedQuadruple o (P g₀) ε Lp Lm L0 Li) :
    Directed.IsRelKauffmanQuadruple o cyl (P g₁) (shellSet P ρ g Lp) (shellSet P ρ g Lm)
      (shellSet P ρ g L0) (shellSet P ρ g Li) := by
  obtain ⟨h0, hi, φ, hφ, hsub, ⟨n, m, b, a, hpar, hcon, rfl, hover, hunder⟩,
    ⟨n', m', b', a', hpar', hcon', rfl, hover', hunder'⟩, e1, e2, e3, e4, d1, d2, d3⟩ := h
  have hρ : 0 < ρ := hg.radius.1
  have hρ1 : ρ ≤ 1 := by linarith [hg.radius.2.1, hg.radius.2.2]
  obtain ⟨ε₁, a₁, -, hpar₁, -, hset₁, hmid₁, -, -⟩ := exists_param_shellSet hP hg hε hpar hcon
  obtain ⟨ε₂, a₂, -, hpar₂, -, hset₂, hmid₂, -, -⟩ := exists_param_shellSet hP hg hε hpar' hcon'
  refine ⟨isRelLink_shellSet hP hg hε h0, isRelLink_shellSet hP hg hε hi, homothety ρ ∘ φ,
    isOrientedBall_homothety_comp hφ hρ, image_homothety_comp_subset_interior_cyl hsub hρ hρ1,
    ⟨n, m, _, a₁, hpar₁, hset₁, ?_, ?_⟩, ⟨n', m', _, a₂, hpar₂, hset₂, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hover.imp (fun h => isCrossStrip_homothety h ρ)
      fun h => isArcCrossStrip_homothety h hmid₁
  · exact hunder.imp (fun h => isCrossStrip_homothety h ρ)
      fun h => isArcCrossStrip_homothety h hmid₁
  · exact hover'.imp (fun h => isCrossStrip_homothety h ρ)
      fun h => isArcCrossStrip_homothety h hmid₂
  · exact hunder'.imp (fun h => isCrossStrip_homothety h ρ)
      fun h => isArcCrossStrip_homothety h hmid₂
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e1]
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e2]
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e3]
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e4]
  · simp only [image_comp]
    exact shellSet_diff_image_homothety P hρ.ne' g d1
  · simp only [image_comp]
    exact shellSet_diff_image_homothety P hρ.ne' g d2
  · simp only [image_comp]
    exact shellSet_diff_image_homothety P hρ.ne' g d3

/-- The shells of a coned twist form a twist. -/
theorem isRelFramingTwist_shellSet (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ}
    (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L L' : Set E3}
    (h : IsConedTwist o (P g₀) ε L L') :
    Directed.IsRelFramingTwist o cyl (P g₁) (shellSet P ρ g L) (shellSet P ρ g L') := by
  obtain ⟨h', φ, hφ, hsub, ⟨n, m, b, a, hpar, hcon, rfl, hflat⟩, e1, e2, d⟩ := h
  have hρ : 0 < ρ := hg.radius.1
  have hρ1 : ρ ≤ 1 := by linarith [hg.radius.2.1, hg.radius.2.2]
  obtain ⟨ε₁, a₁, -, hpar₁, -, hset₁, hmid₁, -, -⟩ := exists_param_shellSet hP hg hε hpar hcon
  refine ⟨isRelLink_shellSet hP hg hε h', homothety ρ ∘ φ, isOrientedBall_homothety_comp hφ hρ,
    image_homothety_comp_subset_interior_cyl hsub hρ hρ1, ⟨n, m, _, a₁, hpar₁, hset₁, ?_⟩,
    ?_, ?_, ?_⟩
  · exact hflat.imp (fun h => isCrossStrip_homothety h ρ)
      fun h => isArcCrossStrip_homothety h hmid₁
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e1]
  · simp only [image_comp]
    rw [shellSet_inter_image_homothety hP hg hsub, e2]
  · simp only [image_comp]
    exact shellSet_diff_image_homothety P hρ.ne' g d

/-- The shells of a coned union with a trivial component. -/
theorem isRelTrivialUnion_shellSet (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ}
    (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε) {L L' : Set E3}
    (h : IsConedTrivialUnion o (P g₀) ε L L') :
    Directed.IsRelTrivialUnion o cyl (P g₁) (shellSet P ρ g L) (shellSet P ρ g L') := by
  obtain ⟨hL, hL', φ, hφ, hsub, hdisj, hunion⟩ := h
  have hρ : 0 < ρ := hg.radius.1
  have hρ1 : ρ ≤ 1 := by linarith [hg.radius.2.1, hg.radius.2.2]
  refine ⟨isRelLink_shellSet hP hg hε hL, isRelLink_shellSet hP hg hε hL', homothety ρ ∘ φ,
    isOrientedBall_homothety_comp hφ hρ, image_homothety_comp_subset_interior_cyl hsub hρ hρ1,
    ?_, ?_⟩
  · rw [image_comp]
    exact disjoint_image_homothety_shellSet hP hg hsub hdisj
  · rw [image_comp, hunion]
    exact shellSet_union P ρ g L _

end RelKauffmanCylinder

end Skein
