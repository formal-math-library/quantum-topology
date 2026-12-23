/-
Strip systems: a band link outside a coordinate cube which it meets in the ends of two strips.
-/
import Canon.Lemmas.Skein.EdgeLinking
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Skein.NecklacePresentation
import Canon.Lemmas.Analysis.GaussLinking.LocalFormula

/-!
# Strip systems

A framed link of a manifold which passes through a coordinate cube `φ '' standardBall` in two
bands (as the links of a skein triple do) consists, outside the cube, of bands which miss the
cube and of two strips, rectangles whose two short sides lie on the boundary of the cube.  This
file records this outside part on its own, so that the three links of a skein triple can be
compared: they share the outside part and differ in the picture drawn inside the cube.

## Main definitions and results

* `Skein.IsStripSystem I φ bZ S a c`: the bands `bZ` miss the cube `φ '' standardBall`, and the
  two strips `S 0`, `S 1` are disjoint embedded rectangles, disjoint from these bands, which meet
  the cube exactly in their short sides, the side `u = 0` of `S i` being `t ↦ φ (a i t)` and the
  side `u = 1` being `t ↦ φ (c i t)`.
* `Skein.IsStripSystem.rot`: the second strip may be turned around.
* `Skein.IsStripSystem.eq_union`: a set which is the outside part outside the cube and a picture
  `T` inside is the union of the bands, the strips and the image of the picture.
* `Skein.stripTerm φ bZ S a c`: in Euclidean 3-space, the part of the total linking integral of
  a link containing the strip system which does not depend on the picture inside the cube.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_of_join`: the local formula in Euclidean
  3-space when two rectangles of the cube join the two strips to each other, so that strips and
  rectangles form one necklace: one band more, and the total linking integral is, modulo `16π`,
  the Gauss linking integral of the cone closures of the edges of the rectangles plus the outside
  term.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A strip system around the coordinate cube `φ '' standardBall` of a manifold `M`: a family of
bands `bZ` which miss the cube, and two strips `S 0`, `S 1`, continuous injective maps of the
rectangle `[0, 1] × [-1, 1]`, disjoint from each other and from the bands, which meet the cube
only in their short sides `u = 0` and `u = 1`.  The short side `u = 0` of the strip `S i` is the
image under `φ` of the path `a i` of the standard ball, and its short side `u = 1` is the image
of the path `c i`; the long edges `t = 1` and `t = -1` of the strips are twice continuously
differentiable. -/
structure IsStripSystem {m : ℕ} (I : ModelWithCorners ℝ E H) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M)
    (a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The chart of the cube is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ
  /-- The chart of the cube is injective on the standard ball. -/
  injOn : InjOn φ standardBall
  /-- The bands away from the cube form a band family. -/
  isBandFamily : IsBandFamily I bZ
  /-- The bands miss the cube. -/
  disjoint_ball : Disjoint (bandSet bZ) (φ '' standardBall)
  /-- The strips are continuous on the rectangle. -/
  continuousOn : ∀ i, ContinuousOn (S i) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- The strips are injective on the rectangle. -/
  injOn_strip : ∀ i, InjOn (S i) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- The two strips are disjoint. -/
  disjoint_strip : Disjoint (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
  /-- The strips are disjoint from the bands. -/
  disjoint_bandSet : ∀ i, Disjoint (S i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (bandSet bZ)
  /-- A strip meets the cube only in its two short sides. -/
  eq_of_mem_ball : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    S i (u, t) ∈ φ '' standardBall → u = 0 ∨ u = 1
  /-- The long edge `t = 1` of a strip is twice continuously differentiable. -/
  contMDiff_pos : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S i (v, 1)
  /-- The long edge `t = -1` of a strip is twice continuously differentiable. -/
  contMDiff_neg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S i (v, -1)
  /-- The short side `u = 0` of the strip `S i` is the image of the path `a i`. -/
  start : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, S i (0, t) = φ (a i t)
  /-- The short side `u = 1` of the strip `S i` is the image of the path `c i`. -/
  stop : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, S i (1, t) = φ (c i t)

namespace IsStripSystem

variable {I : ModelWithCorners ℝ E H} {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {bZ : Fin m → ℝ × ℝ → M} {S : Fin 2 → ℝ × ℝ → M} {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The image of the rectangle under the half turn `(u, t) ↦ (1 - u, -t)` is the rectangle. -/
theorem image_rot {X : Type*} (f : ℝ × ℝ → X) :
    (fun p : ℝ × ℝ => f (1 - p.1, -p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(1 - p.1, -p.2), ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩,
      ⟨by linarith [hp2.2], by linarith [hp2.1]⟩⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨(1 - p.1, -p.2), ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩,
      ⟨by linarith [hp2.2], by linarith [hp2.1]⟩⟩, ?_⟩
    simp

/-- **Turning the second strip around.**  In a strip system the second strip may be run through
backwards, with the opposite transverse direction: `(u, t) ↦ S 1 (1 - u, -t)`.  Its two short
sides are exchanged and reversed, and so are its two long edges. -/
theorem rot (h : IsStripSystem I φ bZ S a c) :
    IsStripSystem I φ bZ ![S 0, fun p => S 1 (1 - p.1, -p.2)] ![a 0, fun t => c 1 (-t)]
      ![c 0, fun t => a 1 (-t)] := by
  have hmem : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      ((1 - p.1, -p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hall : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ i, P i := fun h0 h1 i => by
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨h.contMDiff, h.injOn, h.isBandFamily, h.disjoint_ball, hall (h.continuousOn 0) ?_,
    hall (h.injOn_strip 0) ?_, ?_, hall (h.disjoint_bandSet 0) ?_, hall (h.eq_of_mem_ball 0) ?_,
    hall (h.contMDiff_pos 0) ?_, hall (h.contMDiff_neg 0) ?_, hall (h.start 0) ?_,
    hall (h.stop 0) ?_⟩
  · show ContinuousOn (fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) _
    exact (h.continuousOn 1).comp (by fun_prop) hmem
  · show InjOn (fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) _
    intro p hp q hq hpq
    have h1 := h.injOn_strip 1 (hmem p hp) (hmem q hq) hpq
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])
  · show Disjoint (S 0 '' _) ((fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) '' _)
    rw [image_rot]
    exact h.disjoint_strip
  · show Disjoint ((fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) '' _) _
    rw [image_rot]
    exact h.disjoint_bandSet 1
  · intro u hu t ht hx
    have h1 := h.eq_of_mem_ball 1 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (-t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ hx
    rcases h1 with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · show ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S 1 (1 - v, -1)
    exact (h.contMDiff_neg 1).comp (contDiff_const.sub contDiff_id).contMDiff
  · show ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S 1 (1 - v, - -1)
    rw [neg_neg]
    exact (h.contMDiff_pos 1).comp (contDiff_const.sub contDiff_id).contMDiff
  · intro t ht
    show S 1 (1 - 0, -t) = φ (c 1 (-t))
    rw [sub_zero]
    exact h.stop 1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro t ht
    show S 1 (1 - 1, -t) = φ (a 1 (-t))
    rw [sub_self]
    exact h.start 1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The part of the bands and strips of a strip system inside the cube consists of the short
sides of the strips. -/
theorem inter_ball_subset (h : IsStripSystem I φ bZ S a c) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (ha : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, a i t ∈ T) (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, c i t ∈ T) :
    (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) ∩ φ '' standardBall ⊆ φ '' T := by
  have key : ∀ i, ∀ x ∈ S i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), x ∈ φ '' standardBall →
      x ∈ φ '' T := by
    rintro i _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ hx
    rcases h.eq_of_mem_ball i u hu t ht hx with rfl | rfl
    · rw [h.start i t ht]
      exact mem_image_of_mem _ (ha i t ht)
    · rw [h.stop i t ht]
      exact mem_image_of_mem _ (hc i t ht)
  rintro x ⟨hx | hx | hx, hxB⟩
  · exact absurd hxB (Set.disjoint_left.1 h.disjoint_ball hx)
  · exact key 0 x hx hxB
  · exact key 1 x hx hxB

/-- **A link which is a strip system outside the cube and a picture inside.**  If a set agrees,
outside the cube, with the bands and strips of a strip system, and is the image of a picture `T`
inside the cube, where `T` contains the short sides of the strips, then the set is the union of
the bands, the strips and the image of the picture. -/
theorem eq_union (h : IsStripSystem I φ bZ S a c) {X : Set M}
    {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hin : X ∩ φ '' standardBall = φ '' T)
    (hout : X \ φ '' standardBall = (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall)
    (ha : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, a i t ∈ T) (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, c i t ∈ T) :
    X = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' T := by
  have hsub := h.inter_ball_subset ha hc
  apply subset_antisymm
  · intro x hx
    by_cases hxB : x ∈ φ '' standardBall
    · exact Or.inr (hin ▸ (⟨hx, hxB⟩ : x ∈ X ∩ φ '' standardBall))
    · have h1 : x ∈ X \ φ '' standardBall := ⟨hx, hxB⟩
      rw [hout] at h1
      exact Or.inl h1.1
  · rintro x (hx | hx)
    · by_cases hxB : x ∈ φ '' standardBall
      · have h1 : x ∈ X ∩ φ '' standardBall := hin ▸ hsub ⟨hx, hxB⟩
        exact h1.1
      · have h1 : x ∈ X \ φ '' standardBall := hout ▸ ⟨hx, hxB⟩
        exact h1.1
    · have h1 : x ∈ X ∩ φ '' standardBall := hin ▸ hx
      exact h1.1

end IsStripSystem

end General

namespace IsStripSystem

variable {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The chart of the cube of a strip system of Euclidean 3-space is a smooth map of the vector
space. -/
theorem contDiff (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) :
    ContDiff ℝ ∞ φ :=
  h.contMDiff.contDiff

/-- The long edge `t = 1` of a strip of a strip system of Euclidean 3-space is twice continuously
differentiable in coordinates. -/
theorem contDiff_pos (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) (i : Fin 2) :
    ContDiff ℝ 2 fun v : ℝ => coords3 (S i (v, 1)) :=
  coords3.contDiff.comp (h.contMDiff_pos i).contDiff

/-- The long edge `t = -1` of a strip of a strip system of Euclidean 3-space is twice
continuously differentiable in coordinates. -/
theorem contDiff_neg (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) (i : Fin 2) :
    ContDiff ℝ 2 fun v : ℝ => coords3 (S i (v, -1)) :=
  coords3.contDiff.comp (h.contMDiff_neg i).contDiff

end IsStripSystem

/-- The outside term of a strip system: the part of the local formula for the total linking
integral of a link containing the strip system which does not depend on the picture inside the
cube.  It is the term `GaussLinking.outsideTerm` of the edges `t = 1` and `t = -1` of the bands
(as closed curves over a period) and of the strips, with the end points of these edges on the
cube. -/
def stripTerm {m : ℕ} (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  GaussLinking.outsideTerm (cubeMap φ) (fun j => edgeCurve bZ j 1) (fun j => edgeCurve bZ j (-1))
    (fun i v => coords3 (S i (v, 1))) (fun i v => coords3 (S i (v, -1)))
    (fun i => coords3 (a i 1)) (fun i => coords3 (c i 1))
    (fun i => coords3 (a i (-1))) (fun i => coords3 (c i (-1)))

open GaussLinking

/-! ### The two strips joined to each other -/

/-- A property of the elements of `ZMod 4` holds as soon as it holds for `0`, `1`, `2`, `3`. -/
theorem forall_zmod_four {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ q, P q := by
  intro q
  fin_cases q
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A sum over `ZMod 4`, written out. -/
theorem sum_zmod_four {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ q, f q = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- **The local formula for a strip system, the two strips joined to each other.**  Let `J 0`,
`J 1` be two disjoint embedded rectangles of the standard ball whose long edges form an inside
pair, the rectangle `J r` running from the end of the strip `S r` of a strip system to the start
of the other strip.  If a band family `b'` sweeps out the union of the bands and strips of the
system and of the images of the two rectangles, then it has one band more than the system, and
its total linking integral is, up to an integer multiple of `16π`, the Gauss linking integral of
the images of the two cone closures of the long edges of the rectangles plus the outside term of
the strip system. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_of_join {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    (J : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hJc : ∀ r, ContinuousOn (J r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hJi : ∀ r, InjOn (J r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hJm : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J r p ∈ standardBall)
    (hJd : Disjoint (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hJ : IsInsidePair (fun r v => coords3 (J r (v, 1))) (fun r v => coords3 (J r (v, -1))))
    (hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, J r (0, t) = c r t)
    (hJ1 : ∀ t ∈ Icc (-1 : ℝ) 1, J 0 (1, t) = a 1 t)
    (hJ1' : ∀ t ∈ Icc (-1 : ℝ) 1, J 1 (1, t) = a 0 t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :
    n' = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      gaussLinking 1 (fun s => cubeMap φ (chain (closure (fun r v => coords3 (J r (v, 1))) 1) s))
          (fun s => cubeMap φ (chain (closure (fun r v => coords3 (J r (v, -1))) (-1)) s)) +
        stripTerm φ bZ S a c + 16 * Real.pi * z := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  -- the images of the two rectangles of the cube do not meet
  have hφJ : ∀ r r' p p', p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → φ (J r p) = φ (J r' p') → r = r' ∧ p = p' := by
    intro r r' p p' hp hp' heq
    have h2 : J r p = J r' p' := h.injOn (hJm r p hp) (hJm r' p' hp') heq
    have h3 : ∀ q q', q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
        q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → J 0 q ≠ J 1 q' := fun q q' hq hq' h4 =>
      disjoint_left.1 hJd (mem_image_of_mem _ hq) (h4 ▸ mem_image_of_mem _ hq')
    have hr : r = r' := by
      fin_cases r <;> fin_cases r'
      · rfl
      · exact absurd h2 (h3 p p' hp hp')
      · exact absurd h2.symm (h3 p' p hp' hp)
      · rfl
    subst hr
    exact ⟨rfl, hJi r hp hp' h2⟩
  -- a strip meets a rectangle of the cube only along a short side
  have hSJ : ∀ i r u t p, u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
      p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → S i (u, t) = φ (J r p) →
      (u = 1 ∧ r = i ∧ p = (0, t)) ∨ (u = 0 ∧ r = i + 1 ∧ p = (1, t)) := by
    intro i r u t p hu ht hp heq
    have hmem : S i (u, t) ∈ φ '' standardBall := heq ▸ mem_image_of_mem φ (hJm r p hp)
    rcases h.eq_of_mem_ball i u hu t ht hmem with rfl | rfl
    · right
      have h3 : S i (0, t) = φ (J (i + 1) (1, t)) := by
        rw [h.start i t ht]
        fin_cases i
        · exact congrArg φ (hJ1' t ht).symm
        · exact congrArg φ (hJ1 t ht).symm
      obtain ⟨hr, hp'⟩ := hφJ _ _ _ _ ⟨h1I, ht⟩ hp (h3.symm.trans heq)
      exact ⟨rfl, hr.symm, hp'.symm⟩
    · left
      have h3 : S i (1, t) = φ (J i (0, t)) := by rw [h.stop i t ht, hJ0 i t ht]
      obtain ⟨hr, hp'⟩ := hφJ _ _ _ _ ⟨h0I, ht⟩ hp (h3.symm.trans heq)
      exact ⟨rfl, hr.symm, hp'.symm⟩
  -- the two strips do not meet
  have hSS : ∀ p p', p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → S 0 p ≠ S 1 p' := fun p p' hp hp' h4 =>
    disjoint_left.1 h.disjoint_strip (mem_image_of_mem _ hp) (h4 ▸ mem_image_of_mem _ hp')
  -- the necklace of the two strips and the two rectangles
  let ρ : ZMod 4 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    ![S 0, fun p => φ (J 0 p), S 1, fun p => φ (J 1 p)]
  have hρc : ∀ q, ContinuousOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    forall_zmod_four (h.continuousOn 0) (h.contDiff.continuous.comp_continuousOn (hJc 0))
      (h.continuousOn 1) (h.contDiff.continuous.comp_continuousOn (hJc 1))
  have hρi : ∀ q, InjOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    forall_zmod_four (h.injOn_strip 0) (fun p hp p' hp' heq => (hφJ 0 0 p p' hp hp' heq).2)
      (h.injOn_strip 1) (fun p hp p' hp' heq => (hφJ 1 1 p p' hp hp' heq).2)
  have hρj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ q (1, t) = ρ (q + 1) (0, t) :=
    forall_zmod_four
      (fun t ht => show S 0 (1, t) = φ (J 0 (0, t)) by rw [h.stop 0 t ht, hJ0 0 t ht])
      (fun t ht => show φ (J 0 (1, t)) = S 1 (0, t) by rw [h.start 1 t ht, hJ1 t ht])
      (fun t ht => show S 1 (1, t) = φ (J 1 (0, t)) by rw [h.stop 1 t ht, hJ0 1 t ht])
      (fun t ht => show φ (J 1 (1, t)) = S 0 (0, t) by rw [h.start 0 t ht, hJ1' t ht])
  have hρne : ∀ q r, q ≠ r → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, ρ q (u, t) = ρ r (u', t') →
        (r = q + 1 ∧ u = 1) ∨ (q = r + 1 ∧ u = 0) := by
    -- a strip and then a rectangle
    have key1 : ∀ (i r : Fin 2) (u t u' t' : ℝ), u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
        u' ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → S i (u, t) = φ (J r (u', t')) →
        (r = i ∧ u = 1) ∨ (r = i + 1 ∧ u = 0) := by
      intro i r u t u' t' hu ht hu' ht' heq
      rcases hSJ i r u t (u', t') hu ht ⟨hu', ht'⟩ heq with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨h3, h2⟩
    -- a rectangle and then a strip
    have key2 : ∀ (i r : Fin 2) (u t u' t' : ℝ), u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
        u' ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → φ (J r (u, t)) = S i (u', t') →
        (r = i ∧ u = 0) ∨ (r = i + 1 ∧ u = 1) := by
      intro i r u t u' t' hu ht hu' ht' heq
      rcases hSJ i r u' t' (u, t) hu' ht' ⟨hu, ht⟩ heq.symm with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩
      · exact Or.inl ⟨h3, congrArg Prod.fst h4⟩
      · exact Or.inr ⟨h3, congrArg Prod.fst h4⟩
    refine forall_zmod_four (forall_zmod_four ?_ ?_ ?_ ?_) (forall_zmod_four ?_ ?_ ?_ ?_)
      (forall_zmod_four ?_ ?_ ?_ ?_) (forall_zmod_four ?_ ?_ ?_ ?_)
    · exact fun hne => absurd rfl hne
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key1 0 0 u t u' t' hu ht hu' ht' heq).elim (fun h2 => Or.inl ⟨by decide, h2.2⟩)
          fun h2 => absurd h2.1 (by decide)
    · exact fun _ u hu t ht u' hu' t' ht' heq => absurd heq (hSS _ _ ⟨hu, ht⟩ ⟨hu', ht'⟩)
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key1 0 1 u t u' t' hu ht hu' ht' heq).elim (fun h2 => absurd h2.1 (by decide))
          fun h2 => Or.inr ⟨by decide, h2.2⟩
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key2 0 0 u t u' t' hu ht hu' ht' heq).elim (fun h2 => Or.inr ⟨by decide, h2.2⟩)
          fun h2 => absurd h2.1 (by decide)
    · exact fun hne => absurd rfl hne
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key2 1 0 u t u' t' hu ht hu' ht' heq).elim (fun h2 => absurd h2.1 (by decide))
          fun h2 => Or.inl ⟨by decide, h2.2⟩
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        absurd (hφJ 0 1 _ _ ⟨hu, ht⟩ ⟨hu', ht'⟩ heq).1 (by decide)
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        absurd heq.symm (hSS _ _ ⟨hu', ht'⟩ ⟨hu, ht⟩)
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key1 1 0 u t u' t' hu ht hu' ht' heq).elim (fun h2 => absurd h2.1 (by decide))
          fun h2 => Or.inr ⟨by decide, h2.2⟩
    · exact fun hne => absurd rfl hne
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key1 1 1 u t u' t' hu ht hu' ht' heq).elim (fun h2 => Or.inl ⟨by decide, h2.2⟩)
          fun h2 => absurd h2.1 (by decide)
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key2 0 1 u t u' t' hu ht hu' ht' heq).elim (fun h2 => absurd h2.1 (by decide))
          fun h2 => Or.inl ⟨by decide, h2.2⟩
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        absurd (hφJ 1 0 _ _ ⟨hu, ht⟩ ⟨hu', ht'⟩ heq).1 (by decide)
    · exact fun _ u hu t ht u' hu' t' ht' heq =>
        (key2 1 1 u t u' t' hu ht hu' ht' heq).elim (fun h2 => Or.inr ⟨by decide, h2.2⟩)
          fun h2 => absurd h2.1 (by decide)
    · exact fun hne => absurd rfl hne
  -- the annulus of the necklace
  obtain ⟨β, hβi, hβr, hβq, hβw⟩ :=
    Necklace.exists_annulus (k := 4) (by norm_num) ρ hρc hρi hρj hρne
  have hβr' : range β = S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      φ '' (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [hβr]
    ext x
    simp only [mem_iUnion, mem_union, image_union, image_image]
    constructor
    · rintro ⟨q, hq⟩
      revert hq
      exact forall_zmod_four (P := fun q => x ∈ ρ q '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) → _)
        (fun hq => Or.inl (Or.inl hq)) (fun hq => Or.inr (Or.inl hq))
        (fun hq => Or.inl (Or.inr hq)) (fun hq => Or.inr (Or.inr hq)) q
    · rintro ((hx | hx) | (hx | hx))
      · exact ⟨0, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨3, hx⟩
  have hdZ : Disjoint (range β) (bandSet bZ) := by
    rw [hβr']
    have hsub : J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall :=
      union_subset (image_subset_iff.2 (hJm 0)) (image_subset_iff.2 (hJm 1))
    exact ((h.disjoint_bandSet 0).union_left (h.disjoint_bandSet 1)).union_left
      (h.disjoint_ball.mono_right (image_mono hsub)).symm
  have hφ2 : ContDiff ℝ 2 (cubeMap φ) := contDiff_cubeMap (h.contDiff.of_le (by norm_cast))
  have hcJP : ∀ r, ContDiff ℝ 2 fun v : ℝ => coords3 (φ (J r (v, 1))) := fun r => by
    have e : (fun v : ℝ => coords3 (φ (J r (v, 1)))) =
        fun v => cubeMap φ (coords3 (J r (v, 1))) := by
      funext v
      rw [cubeMap_coords3]
    rw [e]
    exact hφ2.comp (hJ.contDiff_pos r)
  have hcJN : ∀ r, ContDiff ℝ 2 fun v : ℝ => coords3 (φ (J r (v, -1))) := fun r => by
    have e : (fun v : ℝ => coords3 (φ (J r (v, -1)))) =
        fun v => cubeMap φ (coords3 (J r (v, -1))) := by
      funext v
      rw [cubeMap_coords3]
    rw [e]
    exact hφ2.comp (hJ.contDiff_neg r)
  have hsP : ∀ q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ q (v, 1)) :=
    forall_zmod_four (h.contDiff_pos 0) (hcJP 0) (h.contDiff_pos 1) (hcJP 1)
  have hsN : ∀ q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ q (v, -1)) :=
    forall_zmod_four (h.contDiff_neg 0) (hcJN 0) (h.contDiff_neg 1) (hcJN 1)
  have hU' : bandSet b' = bandSet bZ ∪ ⋃ _ : Unit, range β := by
    rw [hU, iUnion_const, hβr', union_assoc]
  obtain ⟨hn, z, hz⟩ := exists_int_pairing_eq_of_necklaces (κ := Unit) h.isBandFamily hb'
    (fun _ => ρ) (fun _ => β) (Necklace.param 4) (Necklace.continuous_param 4)
    (Necklace.param_add_one 4) (fun _ => hβi) (fun _ => hβq) (fun _ => hβw) (fun _ => hρj)
    (fun c c' hcc => absurd (Subsingleton.elim c c') hcc) (fun _ => hdZ) (fun _ => hsP)
    (fun _ => hsN) hU'
  -- the local formula for the edges of the bands, the strips and the rectangles
  have hsw : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ r, J r (1, t) = a (Equiv.swap 0 1 r) t := fun t ht =>
    Fin.forall_fin_two.2 ⟨by rw [Equiv.swap_apply_left]; exact hJ1 t ht,
      by rw [Equiv.swap_apply_right]; exact hJ1' t ht⟩
  have hZ : ∀ k (u t : ℝ), |t| ≤ 1 → edgeCurve bZ k t u ∉ cubeMap φ '' cube :=
    fun k u t ht hmem => disjoint_left.1 h.disjoint_ball ⟨k, u, t, ht, rfl⟩
      ((mem_image_cubeMap_cube (x := bZ k (u, t))).1 hmem)
  have hX : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      coords3 (S i (u, t)) ∉ cubeMap φ '' cube := fun i u hu t ht hmem => by
    rcases h.eq_of_mem_ball i u ⟨hu.1.le, hu.2.le⟩ t ht (mem_image_cubeMap_cube.1 hmem) with h2 | h2
    · exact hu.1.ne' h2
    · exact hu.2.ne h2
  have hloc := pairing_eq_closure_add_outsideTerm (Φ := cubeMap φ) hφ2 (injOn_cubeMap h.injOn)
    (zP := fun j => edgeCurve bZ j 1) (zN := fun j => edgeCurve bZ j (-1))
    (xP := fun i v => coords3 (S i (v, 1))) (xN := fun i v => coords3 (S i (v, -1)))
    (pP := fun i => coords3 (a i 1)) (qP := fun i => coords3 (c i 1))
    (pN := fun i => coords3 (a i (-1))) (qN := fun i => coords3 (c i (-1)))
    (jP := fun r v => coords3 (J r (v, 1))) (jN := fun r v => coords3 (J r (v, -1)))
    1 (Equiv.swap 0 1)
    (fun k => h.isBandFamily.contDiff_edgeCurve_apply k 1 ENat.LEInfty.out)
    (fun k => h.isBandFamily.contDiff_edgeCurve_apply k (-1) ENat.LEInfty.out)
    (fun k => h.isBandFamily.edgeCurve_one_eq k 1)
    (fun k => h.isBandFamily.edgeCurve_one_eq k (-1))
    (fun k u _ => hZ k u 1 (by simp)) (fun k u _ => hZ k u (-1) (by simp))
    h.contDiff_pos h.contDiff_neg
    (fun i => by rw [cubeMap_coords3, h.start i 1 h1])
    (fun i => by rw [cubeMap_coords3, h.stop i 1 h1])
    (fun i => by rw [cubeMap_coords3, h.start i (-1) hm1])
    (fun i => by rw [cubeMap_coords3, h.stop i (-1) hm1])
    (fun i u hu => hX i u hu 1 h1) (fun i u hu => hX i u hu (-1) hm1) hJ
    (fun r => congrArg coords3 (hJ0 r 1 h1)) (fun r => congrArg coords3 (hsw 1 h1 r))
    (fun r => congrArg coords3 (hJ0 r (-1) hm1)) (fun r => congrArg coords3 (hsw (-1) hm1 r))
  -- the two pairings have the same arcs
  have hρ0 : ρ 0 = S 0 := rfl
  have hρ1 : ρ 1 = fun p => φ (J 0 p) := rfl
  have hρ2 : ρ 2 = S 1 := rfl
  have hρ3 : ρ 3 = fun p => φ (J 1 p) := rfl
  have hpair : pairing
      (Sum.elim (fun j => edgeCurve bZ j 1)
        fun p : Unit × ZMod 4 => fun v : ℝ => coords3 (ρ p.2 (v, 1)))
      (Sum.elim (fun j => edgeCurve bZ j (-1))
        fun p : Unit × ZMod 4 => fun v : ℝ => coords3 (ρ p.2 (v, -1))) =
      pairing
        (Sum.elim (fun j => edgeCurve bZ j 1) (Sum.elim (fun i v => coords3 (S i (v, 1)))
          fun r v => cubeMap φ (coords3 (J r (v, 1)))))
        (Sum.elim (fun j => edgeCurve bZ j (-1)) (Sum.elim (fun i v => coords3 (S i (v, -1)))
          fun r v => cubeMap φ (coords3 (J r (v, -1))))) := by
    simp only [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_zmod_four, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, cubeMap_coords3, hρ0, hρ1,
      hρ2, hρ3, Finset.sum_add_distrib]
    ring
  refine ⟨by simpa using hn, -z, ?_⟩
  rw [stripTerm, ← hloc, ← hpair, hz]
  push_cast
  ring

end Skein
