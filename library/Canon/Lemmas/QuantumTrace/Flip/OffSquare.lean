/-
The flip formula and the quantum traces of a diagonal exchange on the tangles that do not meet
the square.
-/
import Canon.Lemmas.QuantumTrace.Flip.Induction
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Surface.IdealRealization.ExchangeLift
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.TangleStates

/-!
# The exchange step of the naturality of the quantum trace: tangles off the square

Let `lam` be a smooth ideal triangulation and `lam'` its straight diagonal exchange in the
square of two faces `f₁ ≠ f₂`, also smooth.  A stated tangle that has no point over the square
is cut by the edges of `lam` and by those of `lam'` into the same pieces: the faces outside the
square are the same for the two triangulations, and the pieces in the two faces of the square
are empty.  So the quantum traces of `lam` and of `lam'` of its class have the same splitting
over the faces, with the factor `1` at the two faces of the square, and the flip formula
(`Skein.ChekhovFock.flipFormula`) sends the trace of `lam'` to the trace of `lam`.

## Main statements

* `Skein.ChekhovFock.flipFormula_eq_toFractionField_of_faceSplit_eq`: the algebra.  Two Laurent
  polynomials, of two labellings that differ only in the square, with the same splitting over
  the faces, which has the factor `1` at the faces of the square, correspond under the flip
  formula.
* `Skein.IsTriangularDecomposition.lifts_eq_of_forall_eq_or_range_subset`: a tangle that avoids
  the part of the surface where two cuts differ has the same lifts along the two cuts.
* `Skein.IsQuantumTrace.flipFormula_apply_mk_of_isJointlyVerticallyTransverse`: the flip formula
  sends the trace of `lam'` of the class of a stated tangle with no point over the square,
  vertically transverse to the interior edges of `lam`, to the trace of `lam` of that class.
* `Skein.IsQuantumTrace.flipFormula_apply_mk_of_disjoint_square`: the same for every stated
  tangle with no point over the square, when only the two sides of the diagonal are glued.
-/

open scoped Manifold ContDiff TensorProduct
open Set MulOpposite

universe u v t

namespace Skein.ChekhovFock

open QuantumTorus Surface

section Unit

variable {F E E' : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)
  {side : F → Fin 3 → E} {side₀ : Unit → Fin 3 → E'}

/-- A tensor over the faces which is a combination of pure tensors with the factor `1` at the
face `g` has no coordinate, in the basis of the tensor products of monomials, at a family of
exponents which is not `0` at `g`. -/
theorem repr_piTensorProduct_eq_zero_of_mem_span {g : F}
    {X : ⨂[R] _ : F, ChekhovFock R w side₀}
    (hX : X ∈ Submodule.span R {x | ∃ v : F → ChekhovFock R w side₀,
      v g = 1 ∧ PiTensorProduct.tprod R v = x})
    {p : F → E' → ℤ} (hp : p g ≠ 0) :
    (Basis.piTensorProduct fun _ : F => QuantumTorus.basis (R := R) w (edgeForm side₀)).repr X p =
      0 := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
    rw [hv, coeff_eq_repr, ← monomial_zero w side₀, monomial_eq_e, coeff_e]
    exact Finsupp.single_eq_of_ne hp
  | zero => rw [map_zero, Finsupp.zero_apply]
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

/-- The coefficient of a Laurent polynomial at an exponent `k` is the coordinate of its
splitting at the family of exponents induced by `k` through the faces. -/
theorem coeff_eq_repr_faceSplit (hs : Function.Injective (side₀ ()))
    (hside : ∀ e : E, ∃ f k, side f k = e) (P : ChekhovFock R w side) (k : E → ℤ) :
    coeff w (edgeForm side) P k =
      (Basis.piTensorProduct fun _ : F => QuantumTorus.basis (R := R) w (edgeForm side₀)).repr
        (faceSplit w side hs P) fun f => facePullback side side₀ f k := by
  have h := repr_mapPiTensor (R := R) (q := w) (facePullback side side₀)
    (sum_edgeForm_facePullback side hs) P
  have h2 : (Basis.piTensorProduct fun _ : F =>
      QuantumTorus.basis (R := R) w (edgeForm side₀)).repr (faceSplit w side hs P) =
      Finsupp.mapDomain (fun (a : E → ℤ) (f : F) => facePullback side side₀ f a)
        (coeff w (edgeForm side) P) := h
  rw [h2]
  exact (Finsupp.mapDomain_apply (facePullback_injective side hs hside) _ k).symm

end Unit

end Skein.ChekhovFock

namespace Skein.ChekhovFock

open QuantumTorus Surface

section Flip

variable {F E E' : Type*} [Fintype F] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R]
  (w : Rˣ) {side side' : F → Fin 3 → E} {side₀ : Unit → Fin 3 → E'} {f₁ f₂ : F} (k₁ k₂ : Fin 3)

/-- **The flip formula away from the square.**  Let `side` and `side'` be two labellings of the
sides of the same triangles which agree outside the faces `f₁` and `f₂` and use the same edges
on these two faces, as a labelling and its diagonal exchange in the square of `f₁` and `f₂` do.
Let `P` and `P'` be Laurent polynomials of `side` and of `side'` with the same splitting over
the faces, and suppose that this splitting is a combination of pure tensors with the factor `1`
at `f₁` and at `f₂`.  Then the flip formula sends `P'` to `P`, read as a fraction: the two
polynomials have the same coefficients, and their monomials do not involve the edges of the
square. -/
theorem flipFormula_eq_toFractionField_of_faceSplit_eq (hs : Function.Injective (side₀ ()))
    (hside : ∀ e : E, ∃ f k, side f k = e) (hside' : ∀ e : E, ∃ f k, side' f k = e)
    (hoff : ∀ f, f ≠ f₁ → f ≠ f₂ → side' f = side f)
    (hsq : Set.range (side' f₁) ∪ Set.range (side' f₂) =
      Set.range (side f₁) ∪ Set.range (side f₂))
    {P : ChekhovFock R w side} {P' : ChekhovFock R w side'}
    (hPP' : faceSplit w side' hs P' = faceSplit w side hs P)
    (hX : faceSplit w side hs P ∈ Submodule.span R {x | ∃ v : F → ChekhovFock R w side₀,
      v f₁ = 1 ∧ v f₂ = 1 ∧ PiTensorProduct.tprod R v = x}) :
    flipFormula w side side' f₁ k₁ f₂ k₂ P' = toFractionField w (edgeForm side) P := by
  have hX₁ : faceSplit w side hs P ∈ Submodule.span R {x | ∃ v : F → ChekhovFock R w side₀,
      v f₁ = 1 ∧ PiTensorProduct.tprod R v = x} :=
    Submodule.span_mono (by rintro x ⟨v, h1, -, hx⟩; exact ⟨v, h1, hx⟩) hX
  have hX₂ : faceSplit w side hs P ∈ Submodule.span R {x | ∃ v : F → ChekhovFock R w side₀,
      v f₂ = 1 ∧ PiTensorProduct.tprod R v = x} :=
    Submodule.span_mono (by rintro x ⟨v, -, h2, hx⟩; exact ⟨v, h2, hx⟩) hX
  -- an exponent vanishes on the edges of the square before the exchange iff it does after it
  have hsix : ∀ k : E → ℤ, ((∀ j, k (side f₁ j) = 0) ∧ ∀ j, k (side f₂ j) = 0) ↔
      ((∀ j, k (side' f₁ j) = 0) ∧ ∀ j, k (side' f₂ j) = 0) := by
    intro k
    have key : ∀ {s t : F → Fin 3 → E},
        Set.range (s f₁) ∪ Set.range (s f₂) ⊆ Set.range (t f₁) ∪ Set.range (t f₂) →
        ((∀ j, k (t f₁ j) = 0) ∧ ∀ j, k (t f₂ j) = 0) →
        (∀ j, k (s f₁ j) = 0) ∧ ∀ j, k (s f₂ j) = 0 := by
      intro s t hst ht
      have h : ∀ e ∈ Set.range (s f₁) ∪ Set.range (s f₂), k e = 0 := by
        intro e he
        rcases hst he with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ht.1 j
        · exact ht.2 j
      exact ⟨fun j => h _ (Or.inl ⟨j, rfl⟩), fun j => h _ (Or.inr ⟨j, rfl⟩)⟩
    exact ⟨key hsq.le, key hsq.ge⟩
  -- a coefficient vanishes unless the exponent vanishes on the edges of the square
  have hzero : ∀ (sd : F → Fin 3 → E) (hsd : ∀ e : E, ∃ f k, sd f k = e)
      (Q : ChekhovFock R w sd), faceSplit w sd hs Q = faceSplit w side hs P → ∀ k : E → ℤ,
      coeff w (edgeForm sd) Q k ≠ 0 → (∀ j, k (sd f₁ j) = 0) ∧ ∀ j, k (sd f₂ j) = 0 := by
    intro sd hsd Q hQ k hk
    rw [coeff_eq_repr_faceSplit w hs hsd, hQ] at hk
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_contra hne
      refine hk (repr_piTensorProduct_eq_zero_of_mem_span w hX₁ fun h0 => hne ?_)
      rw [← facePullback_side sd hs f₁ k j, h0]
      rfl
    · by_contra hne
      refine hk (repr_piTensorProduct_eq_zero_of_mem_span w hX₂ fun h0 => hne ?_)
      rw [← facePullback_side sd hs f₂ k j, h0]
      rfl
  -- the exponents vanishing on the edges of the square induce the same exponents on the faces
  have hpull : ∀ k : E → ℤ, ((∀ j, k (side f₁ j) = 0) ∧ ∀ j, k (side f₂ j) = 0) →
      (fun f => facePullback side' side₀ f k) = fun f => facePullback side side₀ f k := by
    intro k hk
    have hk' := (hsix k).1 hk
    funext f e'
    change k (side' f _) = k (side f _)
    by_cases h1 : f = f₁
    · subst h1
      rw [hk.1, hk'.1]
    by_cases h2 : f = f₂
    · subst h2
      rw [hk.2, hk'.2]
    rw [hoff f h1 h2]
  -- the two polynomials have the same coefficients
  have hcoeff : coeff w (edgeForm side') P' = coeff w (edgeForm side) P := by
    ext k
    by_cases hk : (∀ j, k (side f₁ j) = 0) ∧ ∀ j, k (side f₂ j) = 0
    · rw [coeff_eq_repr_faceSplit w hs hside', coeff_eq_repr_faceSplit w hs hside, hPP',
        hpull k hk]
    · have h1 : coeff w (edgeForm side) P k = 0 := by
        by_contra h0
        exact hk (hzero side hside P rfl k h0)
      have h2 : coeff w (edgeForm side') P' k = 0 := by
        by_contra h0
        exact hk ((hsix k).2 (hzero side' hside' P' hPP' k h0))
      rw [h1, h2]
  have hrepr : ∀ (sd : F → Fin 3 → E) (x : ChekhovFock R w sd),
      x = (coeff w (edgeForm sd) x).sum fun a r => r • monomial w sd a := by
    intro sd x
    rw [← coeff_eq_repr]
    conv_lhs => rw [← (QuantumTorus.basis w (edgeForm sd)).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply]
    simp only [basis_apply, monomial_eq_e]
  conv_lhs => rw [hrepr side' P']
  conv_rhs => rw [hrepr side P]
  rw [map_finsuppSum, map_finsuppSum, hcoeff]
  refine Finsupp.sum_congr fun k hk => ?_
  rw [map_smul, map_smul]
  obtain ⟨h1, h2⟩ := hzero side hside P rfl k (Finsupp.mem_support_iff.1 hk)
  rw [flipFormula_monomial_of_eq_zero w side side' f₁ k₁ f₂ k₂ (h1 _) (h1 _) (h1 _) (h2 _)
    (h2 _)]

end Flip

end Skein.ChekhovFock

namespace Skein

section Lifts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀] {F : Type*}
  {χ χ' : F → S₀ → S} {Q : Set S} {K : StatedSurfaceTangle I S}

/-- **Lifts of a tangle that avoids the part where two cuts differ.**  Let two families of maps
`χ f`, `χ' f : S₀ → S` agree for every index `f`, except for some indices at which both maps
take their values in a subset `Q` of `S`.  A stated tangle of `S` that has no point over `Q` has
the same lifts along the two families. -/
theorem IsTriangularDecomposition.lifts_eq_of_forall_eq_or_range_subset
    (h : ∀ f, χ' f = χ f ∨ (range (χ f) ⊆ Q ∧ range (χ' f) ⊆ Q))
    (hK : ∀ p ∈ K.1.1, p.1 ∉ Q) :
    IsTriangularDecomposition.lifts χ' K = IsTriangularDecomposition.lifts χ K := by
  have key : ∀ {χ χ' : F → S₀ → S},
      (∀ f, χ' f = χ f ∨ (range (χ f) ⊆ Q ∧ range (χ' f) ⊆ Q)) →
      IsTriangularDecomposition.lifts χ' K ⊆ IsTriangularDecomposition.lifts χ K := by
    intro χ χ' h T₀ hT₀
    obtain ⟨h1, h2, h3⟩ := hT₀
    -- a face with a point of a piece over it is not moved
    have hgood : ∀ f (p : S₀ × ℝ), p ∈ (T₀ f).1.1 → χ' f = χ f := by
      intro f p hp
      rw [h1 f] at hp
      exact (h f).resolve_right fun hbad => hK _ hp (hbad.2 (mem_range_self p.1))
    have hgood' : ∀ f (x : S₀), χ f x ∉ Q → χ' f = χ f := fun f x hx =>
      (h f).resolve_right fun hbad => hx (hbad.1 (mem_range_self x))
    have hends : ∀ f l, (T₀ f).1.2 l ⊆ (T₀ f).1.1 := fun f l p hp =>
      ((T₀ f).ends_subset_inter_boundary l hp).1
    refine ⟨fun f => ?_, fun f l p hp => ?_, ?_⟩
    · rcases h f with hf | hf
      · rw [h1 f, hf]
      · rw [h1 f]
        ext p
        constructor
        · intro hp
          exact absurd (hf.2 (mem_range_self p.1)) (hK _ hp)
        · intro hp
          exact absurd (hf.1 (mem_range_self p.1)) (hK _ hp)
    · rcases h f with hf | hf
      · have := h2 f l p (by rwa [hf])
        rwa [hf] at this
      · constructor
        · intro hpl
          have hp' := hends f l hpl
          rw [h1 f] at hp'
          exact absurd (hf.2 (mem_range_self p.1)) (hK _ hp')
        · intro hpl
          exact absurd (hf.1 (mem_range_self p.1))
            (hK _ ((K.ends_subset_inter_boundary l hpl).1))
    · have half : ∀ f g l (p q : S₀ × ℝ), χ f p.1 = χ g q.1 → p.2 = q.2 →
          p ∈ (T₀ f).1.2 l → q ∈ (T₀ g).1.2 l := by
        intro f g l p q hpq hh hp
        have hp' := hends f l hp
        have hf := hgood f p hp'
        rw [h1 f] at hp'
        have hpQ : χ f p.1 ∉ Q := by
          rw [← hf]
          exact hK _ hp'
        have hg := hgood' g q.1 (hpq ▸ hpQ)
        exact (h3 f g l p q (by rw [hf, hg, hpq]) hh).1 hp
      exact fun f g l p q hpq hh =>
        ⟨half f g l p q hpq hh, half g f l q p hpq.symm hh.symm⟩
  exact Subset.antisymm (key h) (key fun f => (h f).imp Eq.symm And.symm)

end Lifts

end Skein

namespace Surface

variable {F E : Type*} [DecidableEq F] (side : F → Fin 3 → E) {f₁ f₂ : F} (k₁ k₂ : Fin 3)

/-- The two faces of the square carry the same edges before and after a diagonal exchange. -/
theorem range_flipSide_union_range_flipSide (hf : f₁ ≠ f₂) :
    range (flipSide side f₁ k₁ f₂ k₂ f₁) ∪ range (flipSide side f₁ k₁ f₂ k₂ f₂) =
      range (side f₁) ∪ range (side f₂) := by
  have e1 := flipSide_fst side f₁ k₁ f₂ k₂ hf
  have e2 := flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf
  have e3 := flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf
  have e4 := flipSide_snd side f₁ k₁ f₂ k₂ hf
  have e5 := flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf
  have e6 := flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf
  apply Subset.antisymm
  · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rcases fin_three_cases k₁ j with rfl | rfl | rfl
      · rw [e1]; exact Or.inl ⟨_, rfl⟩
      · rw [e2]; exact Or.inl ⟨_, rfl⟩
      · rw [e3]; exact Or.inr ⟨_, rfl⟩
    · rcases fin_three_cases k₂ j with rfl | rfl | rfl
      · rw [e4]; exact Or.inr ⟨_, rfl⟩
      · rw [e5]; exact Or.inr ⟨_, rfl⟩
      · rw [e6]; exact Or.inl ⟨_, rfl⟩
  · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rcases fin_three_cases k₁ j with rfl | rfl | rfl
      · rw [← e1]; exact Or.inl ⟨_, rfl⟩
      · rw [← e6]; exact Or.inr ⟨_, rfl⟩
      · rw [← e2]; exact Or.inl ⟨_, rfl⟩
    · rcases fin_three_cases k₂ j with rfl | rfl | rfl
      · rw [← e4]; exact Or.inr ⟨_, rfl⟩
      · rw [← e3]; exact Or.inl ⟨_, rfl⟩
      · rw [← e5]; exact Or.inr ⟨_, rfl⟩

namespace IdealTriangulation

open DiagonalExchange

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E) {k₁ k₂}

/-- After a straight diagonal exchange, the two faces of the square lie in the two faces which
formed the square before the exchange. -/
theorem diagonalExchange_faceSet_subset (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {f : F} (h : f = f₁ ∨ f = f₂) :
    (T.diagonalExchange hf hd).faceSet f ⊆ T.faceSet f₁ ∪ T.faceSet f₂ := by
  rintro _ ⟨x, rfl⟩
  rw [diagonalExchange_faceMap]
  rcases h with rfl | rfl
  · rw [face_fst]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rw [face_snd hf]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

end IdealTriangulation

end Surface

namespace Skein

namespace IsQuantumTrace

open ChekhovFock QuantumTorus Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} [Fintype F]
  [DecidableEq F] {E : Type t} [DecidableEq E] {lam : IdealTriangulation S F E} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3}

/-- **The flip formula and the quantum traces, off the square.**  Let `lam` be a smooth ideal
triangulation whose straight diagonal exchange `lam'` in the square of the faces `f₁ ≠ f₂` is
smooth, and let `K` be a stated tangle with no point over the two faces of the square, which is
vertically transverse to all the interior edges of `lam` at once.  Then the flip formula of the
square sends the quantum trace of `lam'` of the class of `K` to the quantum trace of `lam` of
that class, read as a fraction. -/
theorem flipFormula_apply_mk_of_isJointlyVerticallyTransverse (hTr : IsQuantumTrace w Tr)
    (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : ∀ p ∈ K.1.1, p.1 ∉ lam.faceSet f₁ ∪ lam.faceSet f₂)
    (hKt : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
        (Tr S o F E (lam.diagonalExchange hf hd) h' (op (CoarseStatedSkein.mk o R _ K)) :
          ChekhovFock R w (lam.diagonalExchange hf hd).side) =
      toFractionField w (edgeForm lam.side)
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) := by
  obtain ⟨ρ, ψ, hρ, hψ, hform⟩ := hTr.isFaceTrace h
  obtain ⟨ρ', hρ', hform'⟩ := (hTr.isFaceTrace h').exists_faceSplit_eq hψ
  obtain ⟨-, -, χ, hχ, -, hsum⟩ := hρ
  obtain ⟨-, -, χ', hχ', -, hsum'⟩ := hρ'
  have hex := lam.isDiagonalExchange_diagonalExchange hf hd
  -- the tangle is transverse to the interior edges of the exchanged triangulation
  have hKt' : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ (lam.diagonalExchange hf hd).IsBoundaryEdge e} =>
        (lam.diagonalExchange hf hd).edgeSet e.1 := by
    refine hKt.of_forall_mem_range_or_notMem fun e' => ?_
    by_cases he : e'.1 = lam.side f₁ k₁
    · refine Or.inr fun p hp hpe => hK p hp ((hex.2.2.2.2.2 hf).1 ?_)
      rwa [he] at hpe
    · exact Or.inl ⟨⟨e'.1, fun hb =>
        e'.2 ((lam.isBoundaryEdge_diagonalExchange_iff hf hd _).2 hb)⟩,
        (hex.2.2.2.1 _ he).symm⟩
  have e1 := hsum K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hKt)
  have e2 := hsum' K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ'.range_cut).2 hKt')
  -- the lifts to the faces of the two triangulations are the same
  have hlifts : IsTriangularDecomposition.lifts χ' K = IsTriangularDecomposition.lifts χ K := by
    refine IsTriangularDecomposition.lifts_eq_of_forall_eq_or_range_subset
      (Q := lam.faceSet f₁ ∪ lam.faceSet f₂) (fun f => ?_) hK
    by_cases hff : f = f₁ ∨ f = f₂
    · refine Or.inr ?_
      rw [hχ.range_eq, hχ'.range_eq]
      refine ⟨?_, lam.diagonalExchange_faceSet_subset hf hd hff⟩
      rcases hff with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    · refine Or.inl (funext fun d => ?_)
      obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit ModelTriangle.triangulation.{u}).surjective d
      rw [hχ' f x, hχ f x, diagonalExchange_faceMap_of_ne lam hf hd (fun h1 => hff (Or.inl h1))
        fun h2 => hff (Or.inr h2)]
  rw [hlifts] at e2
  refine flipFormula_eq_toFractionField_of_faceSplit_eq w k₁ k₂
    (side_unit_injective ModelTriangle.triangulation.{u}) lam.side_surjective
    (lam.diagonalExchange hf hd).side_surjective
    (fun f h1 h2 => funext fun k => flipSide_of_ne lam.side f₁ k₁ f₂ k₂ h1 h2 k)
    (range_flipSide_union_range_flipSide lam.side k₁ k₂ hf) ?_ ?_
  · rw [hform' K, hform K, e2, e1]
  · rw [hform K, e1]
    refine finsum_mem_induction (fun y => PiTensorProduct.map (fun _ : F => triangleTrace w ψ) y ∈
      Submodule.span R {x | ∃ v : F → ChekhovFock R w ModelTriangle.triangulation.{u}.side,
        v f₁ = 1 ∧ v f₂ = 1 ∧ PiTensorProduct.tprod R v = x}) ?_ ?_ ?_
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro T₀ hT₀
      rw [PiTensorProduct.map_tprod]
      -- the pieces in the two faces of the square are empty
      have hempty : ∀ f, f = f₁ ∨ f = f₂ →
          triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (T₀ f)) = 1 := by
        intro f hff
        have h0 : (T₀ f).1.1 = ∅ := by
          rw [hT₀.1 f]
          refine eq_empty_iff_forall_notMem.2 fun p hp => hK _ hp ?_
          have hmem : χ f p.1 ∈ lam.faceSet f := hχ.range_eq f ▸ mem_range_self p.1
          rcases hff with rfl | rfl
          · exact Or.inl hmem
          · exact Or.inr hmem
        rw [StatedTangle.eq_empty_of_fst_eq_empty h0, ← StatedSkein.one_def]
        simp [triangleTrace]
      exact Submodule.subset_span ⟨_, hempty f₁ (Or.inl rfl), hempty f₂ (Or.inr rfl), rfl⟩

/-- **The flip formula and the quantum traces, off the square, when only the diagonal is
glued.**  Let `lam` be a smooth ideal triangulation in which two different sides carry the same
edge only if they are the two sides of the diagonal of the square of the faces `f₁ ≠ f₂`, and
whose straight diagonal exchange `lam'` in this square is smooth.  Then for every stated tangle
`K` with no point over the two faces of the square, the flip formula of the square sends the
quantum trace of `lam'` of the class of `K` to the quantum trace of `lam` of that class, read as
a fraction. -/
theorem flipFormula_apply_mk_of_disjoint_square (hTr : IsQuantumTrace w Tr) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : ∀ p ∈ K.1.1, p.1 ∉ lam.faceSet f₁ ∪ lam.faceSet f₂) :
    flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
        (Tr S o F E (lam.diagonalExchange hf hd) h' (op (CoarseStatedSkein.mk o R _ K)) :
          ChekhovFock R w (lam.diagonalExchange hf hd).side) =
      toFractionField w (edgeForm lam.side)
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) := by
  refine flipFormula_apply_mk_of_isJointlyVerticallyTransverse hTr hf hd h h' hK
    (StatedTangle.isJointlyVerticallyTransverse_of_forall_notMem fun e p hp hpe => hK p hp ?_)
  -- an interior edge is the diagonal, which lies in the square
  obtain ⟨f, k, x, hfk, -, hx⟩ := hpe
  have hside : (f, k) = (f₁, k₁) ∨ (f, k) = (f₂, k₂) := by
    by_contra hne
    rw [not_or] at hne
    refine e.2 ⟨(f, k), hfk, fun q hq => ?_⟩
    rcases hbase q (f, k) (hq.trans hfk.symm) with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact h1
    · exact absurd h1 hne.2
    · exact absurd h1 hne.1
  rcases hside with h1 | h1
  · rw [(Prod.mk.inj h1).1] at hx
    exact Or.inl ⟨x, hx⟩
  · rw [(Prod.mk.inj h1).1] at hx
    exact Or.inr ⟨x, hx⟩

end IsQuantumTrace

end Skein
