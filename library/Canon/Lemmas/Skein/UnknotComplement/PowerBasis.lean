/-
The powers of the core of the solid torus are a basis of its skein module.
-/
import Canon.Lemmas.Skein.UnknotComplement.Conclusion
import Canon.Lemmas.Skein.UnknotComplement.ThickTorusEmbedding
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.StackIsotopy

/-!
# The basis of the skein module of the solid torus

The complement of the great circle of the 3-sphere is an open solid torus, and the collar of the
standard tube of the great circle is a collar of its end by the thickened torus, in which the
curve of slope `(1, 0)` is parallel to the core.  The classes obtained from the empty link by
applying `k` times the action of the curve `(1, 0)`, which are the classes of `k` parallel copies
of the core, span the Kauffman bracket skein module of the solid torus
(`Skein.greatCircle_span_pow_empty`).  Here they are shown to be linearly independent, so that
they form a basis, over every commutative ring and for every unit `A`.

The solid torus embeds back into the thickened torus
(`Skein.UnknotComplement.exists_embedding_thickTorus`), by a map which carries the `k` copies of
the core to `k` parallel copies of the curve `(1, 0)`.  The homomorphism of skein modules induced
by this embedding sends the family to the powers of the curve `(1, 0)` in the skein algebra of
the torus, which are linearly independent by the theorem of Frohman and Gelca.

## Main results

* `Skein.UnknotComplement.exists_map_collarAction_pow_empty`: the `k`-th class is the class of the
  `k` parallel copies of the core.
* `Skein.UnknotComplement.linearIndependent_collarAction_pow_empty`: linear independence.
* `Skein.UnknotComplement.exists_basis_collarAction_pow_empty`: the basis.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube TorusProductToSum

variable {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
  (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The `k`-th power of the curve of slope `(1, 0)` is the class of its `k` parallel copies: of
any framed link of the thickened torus whose underlying set is the product of the curve with the
`k` parallel strips of heights. -/
theorem torusThreaded_one_zero_pow (k : ℕ)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = range (Torus.slopeParam 1 0) ×ˢ parallelStrip k) :
    torusThreaded R A (1, 0) ^ k =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L := by
  -- the curve of slope `(1, 0)`, as a periodic curve
  have hγ := Torus.contMDiff_slopeParam 1 0
  have hγp := Torus.periodic_slopeParam 1 0
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Torus.slopeParam 1 0) t ≠ 0 :=
    fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t
  have hinjγ : ∀ t t', Torus.slopeParam 1 0 t = Torus.slopeParam 1 0 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam 1 0 t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  -- the vertical annulus over the curve
  obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint 1
  have hK' : (K : Set ((Circle × Circle) × ℝ)) = range (Torus.slopeParam 1 0) ×ˢ Icc (-1) 1 := by
    rw [hK, parallelStrip_one]
    congr 1
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  have h1 : torusThreaded R A (1, 0) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A K := by
    rw [torusThreaded_of_isCoprime R A isCoprime_one_left]
    exact curveClass_eq_mk_of_coe_eq _ R A (by rw [hK', range_slopeParam_eq_torusCurve])
  rw [h1, ← mk_prod_parallelStrip_eq_pow Surface.torusOrientation R A hγ hγp himm hinjγ hint hK' k
    L hL]

/-- **The powers of the core are its parallel copies.**  The class obtained from the empty link
of the solid torus by applying `k` times the action of the curve of slope `(1, 0)` is the class
of the image under the collar of `k` parallel copies of this curve: of any framed link of the
thickened torus whose underlying set is the product of the curve with the `k` parallel strips of
heights. -/
theorem collarAction_pow_empty (k : ℕ)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = range (Torus.slopeParam 1 0) ×ˢ parallelStrip k) :
    (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅) =
      SkeinModule.mk o R A (L.map (tubeCollar (tube 0))) := by
  rw [← map_pow, h.collarAction_mk_empty R A, torusThreaded_one_zero_pow R A k hL,
    SkeinModule.map_mk h.1.contMDiff h.2.1 h.2.2.1]

/-- There is an embedding of the solid torus into the thickened torus whose homomorphism of
skein modules carries the class obtained from the empty link by applying `k` times the action of
the curve of slope `(1, 0)` to the `k`-th power of this curve in the skein algebra of the torus,
for every `k`. -/
theorem exists_map_collarAction_pow_empty :
    ∃ j : greatCircle.complement → (Circle × Circle) × ℝ, ∀ k : ℕ,
      SkeinModule.map o (thickenedOrientation Surface.torusOrientation) R A j
        ((collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅)) =
      torusThreaded R A (1, 0) ^ k := by
  obtain ⟨j, hj, hjinj, hjo, hval⟩ := exists_embedding_thickTorus o
  refine ⟨j, fun k => ?_⟩
  have hγ := Torus.contMDiff_slopeParam 1 0
  have hγp := Torus.periodic_slopeParam 1 0
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Torus.slopeParam 1 0) t ≠ 0 :=
    fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t
  have hinjγ : ∀ t t', Torus.slopeParam 1 0 t = Torus.slopeParam 1 0 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam 1 0 t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint k
  rw [collarAction_pow_empty h R A k hL, torusThreaded_one_zero_pow R A k hL,
    SkeinModule.map_mk hj hjinj hjo]
  -- the image of the parallel copies is the family of parallel copies pushed up
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_up ?_))
  rw [FramedLink.coe_map hj hjinj hjo, FramedLink.coe_map h.1.contMDiff h.2.1 h.2.2.1, hL,
    image_image]
  refine image_congr ?_
  rintro ⟨x, t⟩ ⟨⟨s, rfl⟩, -⟩
  have hs : Torus.slopeParam 1 0 s = (Circle.exp (2 * Real.pi * s), 1) := by
    unfold Torus.slopeParam
    simp
  rw [hs]
  exact hval _ t

/-- **The powers of the core are linearly independent.**  Along the collar of the standard tube
of the great circle of the 3-sphere, the classes obtained from the empty link by applying `k`
times the action of the curve of slope `(1, 0)`, which is parallel to the core of the
complementary solid torus, are linearly independent in the Kauffman bracket skein module of the
complement, over every commutative ring and for every unit `A`. -/
theorem linearIndependent_collarAction_pow_empty :
    LinearIndependent R fun k : ℕ =>
      (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅) := by
  obtain ⟨j, hj⟩ := exists_map_collarAction_pow_empty h R A
  refine LinearIndependent.of_comp
    (SkeinModule.map o (thickenedOrientation Surface.torusOrientation) R A j) ?_
  have hrep : IsRep ((1, 0) : ℤ × ℤ) ∧ IsCoprime ((1, 0) : ℤ × ℤ).1 ((1, 0) : ℤ × ℤ).2 :=
    ⟨Or.inl one_pos, isCoprime_one_left⟩
  -- the exponent `0` goes to the unit, the exponent `k + 1` to the index `((1, 0), k)`
  set ι : ℕ → Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) := fun k =>
    Nat.casesOn k none fun k => some (⟨(1, 0), hrep⟩, k) with hι
  have hιinj : Injective ι := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b <;> simp [hι] at hab ⊢
    exact hab
  have hfam : (SkeinModule.map o (thickenedOrientation Surface.torusOrientation) R A j ∘
      fun k : ℕ => (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅)) =
      (fun i : Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) =>
        i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun w =>
          curveClass Surface.torusOrientation R A (torusCurve w.1.1.1 w.1.1.2) ^ (w.2 + 1)) ∘
        ι := by
    funext k
    rw [Function.comp_apply, Function.comp_apply, hj k]
    rcases k with _ | k
    · rw [pow_zero]
      rfl
    · rw [torusThreaded_of_isCoprime R A isCoprime_one_left]
      rfl
  rw [hfam]
  exact (linearIndependent_one_pow_curveClass_torusCurve R A).comp ι hιinj

/-- **The skein module of the solid torus is free on the powers of the core.**  Along the
collar of the standard tube of the great circle of the 3-sphere, the classes obtained from the
empty link by applying `k` times the action of the curve of slope `(1, 0)`, for `k ≥ 0`, form a
basis of the Kauffman bracket skein module of the complement of the great circle, over every
commutative ring and for every unit `A`. -/
theorem exists_basis_collarAction_pow_empty :
    ∃ b : Module.Basis ℕ R (SkeinModule o R A), ∀ k : ℕ,
      b k = (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅) :=
  ⟨Module.Basis.mk (linearIndependent_collarAction_pow_empty h R A)
      (greatCircle_span_pow_empty h R A).ge,
    fun k => Module.Basis.mk_apply _ _ k⟩

end Skein.UnknotComplement
