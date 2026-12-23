/-
The total linking integral of a link made of a strip system and two rectangles in the cube, each
closing up one strip.
-/
import Canon.Lemmas.Skein.StripSystem
import Canon.Lemmas.Skein.NecklacePresentation

/-!
# The local formula for a strip system: each strip closed up on itself

A strip system around a coordinate cube is completed to a link by a picture inside the cube.  In
this file the picture consists of two rectangles, each joining the end of a strip to the start of
the same strip, so that each strip and its rectangle form a necklace of two rectangles, an
annulus.  The total linking integral of a family of bands sweeping out the link is then, up to an
integer multiple of `16π`, the Gauss linking integral of the cone closures of the long edges of
the two rectangles plus the outside term of the strip system, which does not depend on the
picture.

## Main results

* `GaussLinking.pairing_sumElim_prod_zmod_two`: in a pairing, a family of arcs indexed by pairs
  `(r, q)`, `q` in `ZMod 2`, may be listed as the family of the arcs `q = 0` and the family of
  the arcs `q = 1`.
* `Skein.IsStripSystem.exists_annulus_of_closing`: a strip of a strip system and a rectangle of
  the cube joining its end to its start form an embedded annulus.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_of_split`: the local formula.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace GaussLinking

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The pairing of a family of arcs indexed by pairs `(r, q)`, `q` in `ZMod 2`, with a second
family is the sum of the pairings of the arcs `q = 0` and of the arcs `q = 1` with it. -/
theorem pairing_prod_zmod_two_left (W : Fin 2 × ZMod 2 → ℝ → ℝ × ℝ × ℝ)
    (b : κ → ℝ → ℝ × ℝ × ℝ) :
    pairing W b = pairing (fun r => W (r, 0)) b + pairing (fun r => W (r, 1)) b := by
  unfold pairing
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ =>
    Fin.sum_univ_two fun q : Fin 2 => ∑ j, arcPairing (W (r, q)) (b j)

/-- The pairing of a family of arcs with a second family indexed by pairs `(r, q)`, `q` in
`ZMod 2`, is the sum of its pairings with the arcs `q = 0` and with the arcs `q = 1`. -/
theorem pairing_prod_zmod_two_right (a : ι → ℝ → ℝ × ℝ × ℝ)
    (W : Fin 2 × ZMod 2 → ℝ → ℝ × ℝ × ℝ) :
    pairing a W = pairing a (fun r => W (r, 0)) + pairing a fun r => W (r, 1) := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ =>
    Fin.sum_univ_two fun q : Fin 2 => arcPairing (a i) (W (r, q))

/-- The pairing of two families, each consisting of a family of arcs and of a family indexed by
pairs `(r, q)`, `q` in `ZMod 2`: the arcs `q = 0` and the arcs `q = 1` may be listed as two
families. -/
theorem pairing_sumElim_prod_zmod_two (a : ι → ℝ → ℝ × ℝ × ℝ) (b : κ → ℝ → ℝ × ℝ × ℝ)
    (W W' : Fin 2 × ZMod 2 → ℝ → ℝ × ℝ × ℝ) :
    pairing (Sum.elim a W) (Sum.elim b W') =
      pairing (Sum.elim a (Sum.elim (fun r => W (r, 0)) fun r => W (r, 1)))
        (Sum.elim b (Sum.elim (fun r => W' (r, 0)) fun r => W' (r, 1))) := by
  simp only [pairing_sumElim_left, pairing_sumElim_right, pairing_prod_zmod_two_left,
    pairing_prod_zmod_two_right]

end GaussLinking

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- A property of the elements of `ZMod 2` holds as soon as it holds for `0` and `1`. -/
theorem forall_zmod_two {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ q, P q := by
  intro q
  fin_cases q
  · exact h0
  · exact h1

namespace IsStripSystem

variable {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A point of a strip of a strip system which lies in the cube is a point of the image of any
rectangle of the standard ball whose short sides are the two paths of the ends of the strip. -/
theorem mem_image_of_mem_ball (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    (r : Fin 2)
    {K : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK0 : ∀ t ∈ Icc (-1 : ℝ) 1, K (0, t) = c r t)
    (hK1 : ∀ t ∈ Icc (-1 : ℝ) 1, K (1, t) = a r t) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ S r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (hxB : x ∈ φ '' standardBall) :
    x ∈ φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ := hx
  rcases h.eq_of_mem_ball r u hu t ht hxB with rfl | rfl
  · refine ⟨K (1, t), ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht⟩, rfl⟩, ?_⟩
    rw [hK1 t ht, h.start r t ht]
  · refine ⟨K (0, t), ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht⟩, rfl⟩, ?_⟩
    rw [hK0 t ht, h.stop r t ht]

/-- **A strip closed up by a rectangle in the cube is an annulus.**  Let `K` be an embedded
rectangle of the standard ball running from the end of the strip `S r` of a strip system to the
start of the same strip.  Then the strip and the image of the rectangle form a necklace of two
rectangles: there is an injective continuous map of the annulus onto their union, which runs
through the strip on the first half of the circle and through the image of the rectangle on the
second half, also along the parameter with stops `Necklace.param 2`. -/
theorem exists_annulus_of_closing (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    (r : Fin 2)
    (K : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hKi : InjOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hKm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, K p ∈ standardBall)
    (hK0 : ∀ t ∈ Icc (-1 : ℝ) 1, K (0, t) = c r t)
    (hK1 : ∀ t ∈ Icc (-1 : ℝ) 1, K (1, t) = a r t) :
    ∃ β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)), Function.Injective β ∧
      range β = S r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ (q : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        β (AnnulusCore.point ((q + u) / (2 : ℕ), t)) =
          (![S r, fun p => φ (K p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ZMod 2)
            (u, t)) ∧
      ∀ s : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, β (AnnulusCore.point (Necklace.param 2 s, t)) =
        (![S r, fun p => φ (K p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
          ((⌊((2 : ℕ) : ℝ) * s⌋ : ℤ) : ZMod 2)
          (Real.smoothTransition (2 * (((2 : ℕ) : ℝ) * s - ⌊((2 : ℕ) : ℝ) * s⌋) - 1), t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  -- the image of the rectangle is glued to the strip along both short sides
  have hg0 : ∀ t ∈ Icc (-1 : ℝ) 1, S r (1, t) = φ (K (0, t)) := fun t ht => by
    rw [hK0 t ht, h.stop r t ht]
  have hg1 : ∀ t ∈ Icc (-1 : ℝ) 1, φ (K (1, t)) = S r (0, t) := fun t ht => by
    rw [hK1 t ht, h.start r t ht]
  -- a point of the strip on the image of the rectangle lies on a short side of the strip, and
  -- then the point of the rectangle lies on the short side glued to it
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, S r (u, t) = φ (K (u', t')) →
        (u = 1 ∧ u' = 0) ∨ (u = 0 ∧ u' = 1) := by
    intro u hu t ht u' hu' t' ht' heq
    have hmem : S r (u, t) ∈ φ '' standardBall := ⟨_, hKm _ ⟨hu', ht'⟩, heq.symm⟩
    rcases h.eq_of_mem_ball r u hu t ht hmem with rfl | rfl
    · right
      rw [← hg1 t ht] at heq
      have e1 := hKi ⟨h1, ht⟩ ⟨hu', ht'⟩ (h.injOn (hKm _ ⟨h1, ht⟩) (hKm _ ⟨hu', ht'⟩) heq)
      rw [Prod.mk.injEq] at e1
      exact ⟨rfl, e1.1.symm⟩
    · left
      rw [hg0 t ht] at heq
      have e1 := hKi ⟨h0, ht⟩ ⟨hu', ht'⟩ (h.injOn (hKm _ ⟨h0, ht⟩) (hKm _ ⟨hu', ht'⟩) heq)
      rw [Prod.mk.injEq] at e1
      exact ⟨rfl, e1.1.symm⟩
  obtain ⟨β, hβi, hβr, hβq, hβw⟩ := Necklace.exists_annulus (k := 2) le_rfl
    (![S r, fun p => φ (K p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (forall_zmod_two (h.continuousOn r) (h.contDiff.continuous.comp_continuousOn hKc))
    (forall_zmod_two (h.injOn_strip r) (h.injOn.comp hKi hKm))
    (forall_zmod_two hg0 fun t ht => by
      rw [h2]
      exact hg1 t ht)
    (forall_zmod_two
      (forall_zmod_two (fun hne => absurd rfl hne) fun _ u hu t ht u' hu' t' ht' heq => by
        rcases key u hu t ht u' hu' t' ht' heq with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact Or.inl ⟨(zero_add _).symm, e1⟩
        · exact Or.inr ⟨h2.symm, e1⟩)
      (forall_zmod_two (fun _ u hu t ht u' hu' t' ht' heq => by
        rcases key u' hu' t' ht' u hu t ht heq.symm with ⟨-, e1⟩ | ⟨-, e1⟩
        · exact Or.inr ⟨(zero_add _).symm, e1⟩
        · exact Or.inl ⟨h2.symm, e1⟩) fun hne => absurd rfl hne))
  refine ⟨β, hβi, ?_, hβq, hβw⟩
  rw [hβr]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨q, hq⟩
    revert hq
    exact forall_zmod_two
      (P := fun q => x ∈ (![S r, fun p => φ (K p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) → _)
      (fun hx => Or.inl hx) (fun hx => Or.inr (by rwa [image_image])) q
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · rw [image_image] at hx
      exact ⟨1, hx⟩

end IsStripSystem

/-- **The local formula for a strip system, each strip closed up on itself.**  Let `J 0`, `J 1`
be two disjoint embedded rectangles of the standard ball whose long edges form an inside pair,
the rectangle `J r` running from the end of the strip `S r` of a strip system to the start of the
same strip.  If a band family `b'` sweeps out the union of the bands and strips of the system and
of the images of the two rectangles, then it has two bands more than the system, and its total
linking integral is, up to an integer multiple of `16π`, the Gauss linking integral of the images
of the two cone closures of the long edges of the rectangles plus the outside term of the strip
system. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_of_split {m : ℕ}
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
    (hJ1 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, J r (1, t) = a r t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :
    n' = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      gaussLinking 1 (fun s => cubeMap φ (chain (closure (fun r v => coords3 (J r (v, 1))) 1) s))
          (fun s => cubeMap φ (chain (closure (fun r v => coords3 (J r (v, -1))) (-1)) s)) +
        stripTerm φ bZ S a c + 16 * Real.pi * z := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hall : ∀ {P : Fin 2 → Fin 2 → Prop}, P 0 1 → P 1 0 → ∀ r r', r ≠ r' → P r r' := by
    intro P h01 h10 r r' hne
    fin_cases r <;> fin_cases r'
    · exact absurd rfl hne
    · exact h01
    · exact h10
    · exact absurd rfl hne
  have hΦ : ContDiff ℝ 2 (cubeMap φ) := contDiff_cubeMap (h.contDiff.of_le (by norm_cast))
  -- the two necklaces: a strip and the image of its rectangle
  choose β hβi hβr hβq hβw using fun r =>
    h.exists_annulus_of_closing r (J r) (hJc r) (hJi r) (hJm r) (hJ0 r) (hJ1 r)
  -- the images of the two rectangles lie in the cube and are disjoint
  have hJB : ∀ r, φ '' (J r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ⊆ φ '' standardBall := by
    rintro r _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, hJm r p hp, rfl⟩
  have hφJ : ∀ r r', r ≠ r' → Disjoint (φ '' (J r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
      (φ '' (J r' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
    have key : Disjoint (φ '' (J 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
        (φ '' (J 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨p', hp', rfl⟩, heq⟩
      exact Set.disjoint_left.1 hJd ⟨p, hp, rfl⟩
        ⟨p', hp', h.injOn (hJm 1 p' hp') (hJm 0 p hp) heq⟩
    exact hall key key.symm
  have hSd : ∀ r r', r ≠ r' → Disjoint (S r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (S r' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    hall h.disjoint_strip h.disjoint_strip.symm
  -- the two necklaces are disjoint from each other and from the bands
  have hd : ∀ r r', r ≠ r' → Disjoint (range (β r)) (range (β r')) := by
    intro r r' hne
    rw [hβr, hβr, Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx')
    · exact Set.disjoint_left.1 (hSd r r' hne) hx hx'
    · exact Set.disjoint_left.1 (hφJ r r' hne)
        (h.mem_image_of_mem_ball r (hJ0 r) (hJ1 r) hx (hJB r' hx')) hx'
    · exact Set.disjoint_left.1 (hφJ r r' hne) hx
        (h.mem_image_of_mem_ball r' (hJ0 r') (hJ1 r') hx' (hJB r hx))
    · exact Set.disjoint_left.1 (hφJ r r' hne) hx hx'
  have hdZ : ∀ r, Disjoint (range (β r)) (bandSet bZ) := by
    intro r
    rw [hβr, Set.disjoint_union_left]
    exact ⟨h.disjoint_bandSet r, (h.disjoint_ball.mono_right (hJB r)).symm⟩
  -- the rectangles of the necklaces are glued along their short sides
  have hj : ∀ r (q : ZMod 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      (![S r, fun p => φ (J r p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q (1, t) =
        (![S r, fun p => φ (J r p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
          (q + 1 : ZMod 2) (0, t) := fun r =>
    forall_zmod_two
      (fun t ht => by
        show S r (1, t) = φ (J r (0, t))
        rw [hJ0 r t ht, h.stop r t ht])
      (fun t ht => by
        rw [h2]
        show φ (J r (1, t)) = S r (0, t)
        rw [hJ1 r t ht, h.start r t ht])
  -- their long edges are twice continuously differentiable
  have hsP : ∀ r (q : ZMod 2), ContDiff ℝ 2 fun v : ℝ => coords3
      ((![S r, fun p => φ (J r p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q (v, 1)) :=
    fun r => forall_zmod_two (h.contDiff_pos r) (by
      have e : (fun v : ℝ => coords3 (φ (J r (v, 1)))) =
          fun v => cubeMap φ (coords3 (J r (v, 1))) := funext fun v => (cubeMap_coords3 _ _).symm
      show ContDiff ℝ 2 fun v : ℝ => coords3 (φ (J r (v, 1)))
      rw [e]
      exact hΦ.comp (hJ.contDiff_pos r))
  have hsN : ∀ r (q : ZMod 2), ContDiff ℝ 2 fun v : ℝ => coords3
      ((![S r, fun p => φ (J r p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q (v, -1)) :=
    fun r => forall_zmod_two (h.contDiff_neg r) (by
      have e : (fun v : ℝ => coords3 (φ (J r (v, -1)))) =
          fun v => cubeMap φ (coords3 (J r (v, -1))) := funext fun v => (cubeMap_coords3 _ _).symm
      show ContDiff ℝ 2 fun v : ℝ => coords3 (φ (J r (v, -1)))
      rw [e]
      exact hΦ.comp (hJ.contDiff_neg r))
  -- the link is the union of the bands and of the two necklaces
  have hU' : bandSet b' = bandSet bZ ∪ ⋃ r, range (β r) := by
    rw [hU]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, hβr, image_union]
    tauto
  obtain ⟨hn, z, hz⟩ := exists_int_pairing_eq_of_necklaces (k := 2) h.isBandFamily hb'
    (fun r => (![S r, fun p => φ (J r p)] : ZMod 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) β
    (Necklace.param 2) (Necklace.continuous_param 2) (Necklace.param_add_one 2) hβi hβq hβw hj hd
    hdZ hsP hsN hU'
  rw [pairing_sumElim_prod_zmod_two] at hz
  -- the edges of the bands and of the strips outside the cube
  have hZ : ∀ k (u t : ℝ), t ∈ Icc (-1 : ℝ) 1 → edgeCurve bZ k t u ∉ cubeMap φ '' cube := by
    intro k u t ht hmem
    exact Set.disjoint_left.1 h.disjoint_ball ⟨k, u, t, abs_le.2 ht, rfl⟩
      (mem_image_cubeMap_cube.1 hmem)
  have hX : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      coords3 (S i (u, t)) ∉ cubeMap φ '' cube := by
    intro i u hu t ht hmem
    rcases h.eq_of_mem_ball i u ⟨hu.1.le, hu.2.le⟩ t ht (mem_image_cubeMap_cube.1 hmem)
      with e | e
    · exact hu.1.ne' e
    · exact hu.2.ne e
  -- the local formula
  have L := pairing_eq_closure_add_outsideTerm (Φ := cubeMap φ) hΦ (injOn_cubeMap h.injOn)
    (zP := fun j => edgeCurve bZ j 1) (zN := fun j => edgeCurve bZ j (-1))
    (xP := fun i v => coords3 (S i (v, 1))) (xN := fun i v => coords3 (S i (v, -1)))
    (pP := fun i => coords3 (a i 1)) (qP := fun i => coords3 (c i 1))
    (pN := fun i => coords3 (a i (-1))) (qN := fun i => coords3 (c i (-1)))
    (jP := fun r v => coords3 (J r (v, 1))) (jN := fun r v => coords3 (J r (v, -1))) 1 1
    (fun k => h.isBandFamily.contDiff_edgeCurve_apply k 1 (by norm_cast))
    (fun k => h.isBandFamily.contDiff_edgeCurve_apply k (-1) (by norm_cast))
    (fun k => h.isBandFamily.edgeCurve_one_eq k 1)
    (fun k => h.isBandFamily.edgeCurve_one_eq k (-1))
    (fun k u _ => hZ k u 1 h1) (fun k u _ => hZ k u (-1) hm1)
    h.contDiff_pos h.contDiff_neg
    (fun i => by
      show coords3 (S i (0, 1)) = cubeMap φ (coords3 (a i 1))
      rw [cubeMap_coords3, h.start i 1 h1])
    (fun i => by
      show coords3 (S i (1, 1)) = cubeMap φ (coords3 (c i 1))
      rw [cubeMap_coords3, h.stop i 1 h1])
    (fun i => by
      show coords3 (S i (0, -1)) = cubeMap φ (coords3 (a i (-1)))
      rw [cubeMap_coords3, h.start i (-1) hm1])
    (fun i => by
      show coords3 (S i (1, -1)) = cubeMap φ (coords3 (c i (-1)))
      rw [cubeMap_coords3, h.stop i (-1) hm1])
    (fun i u hu => hX i u hu 1 h1) (fun i u hu => hX i u hu (-1) hm1) hJ
    (fun r => congrArg coords3 (hJ0 r 1 h1)) (fun r => congrArg coords3 (hJ1 r 1 h1))
    (fun r => congrArg coords3 (hJ0 r (-1) hm1)) (fun r => congrArg coords3 (hJ1 r (-1) hm1))
  simp only [cubeMap_coords3] at L
  have key := L.symm.trans hz
  refine ⟨by simpa using hn, -z, ?_⟩
  rw [stripTerm]
  push_cast
  linarith

end Skein
