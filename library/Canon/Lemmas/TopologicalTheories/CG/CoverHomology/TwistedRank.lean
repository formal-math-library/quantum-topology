/-
The rank of twisted homology from a span of translates.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Rank
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CharacterValues
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.RationalSpan

/-!
# Twisted homology from a span of translates

If a nonzero polynomial in the shift moves the second homology of the covering of a degree
cocycle into the span of the translates of `d` classes, any `d + 1` twisted classes are dependent:
twisted homology is spanned by images of cycles upstairs, on which the shift is multiplication
by `T`.

## Main results

* `FarTopology.CG.exists_dependent_twistedHomology_of_translateSpan`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
  CyclicCovering
open scoped LaurentPolynomial Polynomial
open Knot.IsTwistedIntersectionMatrix (monomial)
open Knot.CassonGordon (twistedBoundary multiplier coverMap IsCocycleCover twistedBoundary_coverMap
  mem_span_image_cycles)
open FarTopology.CG.Anchor (TwistedHomology coverMap_deck mk_mem_span)

noncomputable section

namespace FarTopology.CG

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [AddAction ℤ E]
  {a : singularCochain X (ZMod 1 × ℤ) 1} {p : E → ↥(univ : Set X)}
  (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ZMod 1 × ℤ}

/-- **The rank of twisted homology from a span.** -/
theorem exists_dependent_twistedHomology_of_translateSpan
    (hb : IsCocycleCover a (coverProj hp) b)
    (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {d : ℕ} {F : ℤ[X]} (hF : F ≠ 0)
    {c : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)}
    (hspan : ∀ x, Polynomial.aeval (shiftHom (deck hp 1) 2) F x ∈ translateSpan hp c)
    (v : Fin (d + 1) → TwistedHomology a) :
    ∃ r : Fin (d + 1) → ℂ[T;T⁻¹], r ≠ 0 ∧ ∑ i, r i • v i = 0 := by
  classical
  set P := coverMap (coverProj hp) b
  let t : ℂ[T;T⁻¹] := LaurentPolynomial.T 1
  have hcyc : ∀ z : (chainD E 1).ker,
      P 2 (finiteChain E 2 z.1) ∈ LinearMap.ker (twistedBoundary (multiplier a) 2) := fun z => by
    rw [LinearMap.mem_ker, twistedBoundary_coverMap hb, singularChainBoundary_finiteChain,
      AddMonoidHom.mem_ker.1 z.2, map_zero, map_zero]
  let Ψ : (chainD E 1).ker →+ TwistedHomology a :=
    (Submodule.mkQ _).toAddMonoidHom.comp (AddMonoidHom.mk' (fun z =>
      (⟨_, hcyc z⟩ : LinearMap.ker (twistedBoundary (multiplier a) 2))) fun z z' =>
        Subtype.ext (by simp))
  have hΨ : ∀ z, classHom E 1 z = 0 → Ψ z = 0 := fun z hz => by
    obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero hz
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨P 3 (finiteChain E 3 w), ?_⟩
    rw [twistedBoundary_coverMap hb, singularChainBoundary_finiteChain, hw]
    rfl
  let Θ := (classHom E 1).liftOfSurjective (classHom_surjective 1) ⟨Ψ, fun z hz => hΨ z hz⟩
  have hΘ : ∀ z, Θ (classHom E 1 z) = Ψ z := fun z =>
    (classHom E 1).liftOfRightInverse_comp_apply _ _ _ z
  have hshift : ∀ x, Θ (shiftHom (deck hp 1) 2 x) = t • Θ x := fun x => by
    obtain ⟨z, rfl⟩ := classHom_surjective 1 x
    have hz : chainPush (deck hp 1) 2 z.1 ∈ (chainD E 1).ker :=
      chainPush_mem_ker _ (AddMonoidHom.mem_ker.1 z.2)
    rw [show shiftHom (deck hp 1) 2 (classHom E 1 z) = classHom E 1 ⟨_, hz⟩ from
      classHom_chainPush _ 1 z hz, hΘ, hΘ]
    show Ψ ⟨_, hz⟩ = t • Ψ z
    refine (congrArg (Submodule.mkQ _) (Subtype.ext ?_)).trans (map_smul _ t _)
    show P 2 (finiteChain E 2 (chainPush (deck hp 1) 2 z.1)) = t • P 2 (finiteChain E 2 z.1)
    rw [← singularChainPush_finiteChain, coverMap_deck hp hbt]
  have hend : ∀ (G : ℤ[X]) (y : TwistedHomology a),
      Polynomial.aeval (DistribMulAction.toAddMonoidEnd ℂ[T;T⁻¹] (TwistedHomology a) t) G y =
        Polynomial.aeval t G • y := fun G y => by
    induction G using Polynomial.induction_on' generalizing y with
    | add P Q hP hQ =>
      rw [map_add, map_add, add_smul, ← hP, ← hQ]
      rfl
    | monomial n k =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, eq_intCast, eq_intCast,
        ← zsmul_eq_mul, ← zsmul_eq_mul, ← map_pow, smul_assoc]
      rfl
  set r₀ : ℂ[T;T⁻¹] := Polynomial.aeval t F with hr₀
  have hr₀0 : r₀ ≠ 0 := fun h0 => hF (by
    have hinj : Function.Injective (Polynomial.aeval t : ℤ[X] →ₐ[ℤ] ℂ[T;T⁻¹]) := by
      intro P Q hPQ
      refine Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
        (Polynomial.toLaurent_injective ?_)
      have he : ∀ G : ℤ[X], Polynomial.toLaurent (G.map (Int.castRingHom ℂ)) =
          Polynomial.aeval t G := fun G => by
        rw [← Polynomial.coe_mapRingHom, ← RingHom.comp_apply, ← AlgHom.coe_toRingHom]
        refine congrFun (congrArg DFunLike.coe (Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_)) G
        simp [t]
      rw [he, he, hPQ]
    exact hinj (h0.trans (map_zero _).symm))
  let L := Submodule.span ℂ[T;T⁻¹] (range fun l => Θ (c l))
  have hpow : ∀ (j : ℤ) x, Θ (shiftHom (deck hp j) 2 x) =
      (LaurentPolynomial.T j : ℂ[T;T⁻¹]) • Θ x := fun j x => by
    obtain ⟨z, rfl⟩ := classHom_surjective 1 x
    have hz : chainPush (deck hp j) 2 z.1 ∈ (chainD E 1).ker :=
      chainPush_mem_ker _ (AddMonoidHom.mem_ker.1 z.2)
    rw [show shiftHom (deck hp j) 2 (classHom E 1 z) = classHom E 1 ⟨_, hz⟩ from
      classHom_chainPush _ 1 z hz, hΘ, hΘ]
    refine (congrArg (Submodule.mkQ _) (Subtype.ext ?_)).trans (map_smul _ _ _)
    show P 2 (finiteChain E 2 (chainPush (deck hp j) 2 z.1)) = _
    rw [← singularChainPush_finiteChain, coverMap_deck hp hbt]
    rfl
  have himage : ∀ x, r₀ • Θ x ∈ L := fun x => by
    rw [hr₀, ← hend, ← map_aeval_apply (s := shiftHom (deck hp 1) 2)
      (t := DistribMulAction.toAddMonoidEnd ℂ[T;T⁻¹] (TwistedHomology a) t) Θ hshift]
    refine (AddSubgroup.closure_le (L.toAddSubgroup.comap Θ)).2 ?_ (hspan x)
    rintro _ ⟨⟨l, j⟩, rfl⟩
    show Θ (shiftHom (deck hp j) 2 (c l)) ∈ L
    rw [hpow]
    exact L.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  have hall : ∀ x : TwistedHomology a, r₀ • x ∈ L := by
    intro x
    obtain ⟨u, hu, rfl⟩ := Submodule.Subquotient.exists_mk x
    have hcyc' : ∀ y ∈ coverMap (coverProj hp) b 2 '' {z | singularChainBoundary E 2 z = 0},
        y ∈ LinearMap.ker (twistedBoundary (multiplier a) 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker, twistedBoundary_coverMap hb, hz, map_zero]
    have hmem := mk_mem_span (B := LinearMap.range (twistedBoundary (multiplier a) 3)) hcyc'
      (mem_span_image_cycles hb hu) hu
    refine (Submodule.span_le (p := L.comap (r₀ • LinearMap.id))).2 ?_ hmem
    rintro _ ⟨⟨_, z, hz, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (singularChainLinearEquivFinsupp ℤ E 2).surjective z
    have hx : x ∈ (chainD E 1).ker := by
      have h : singularChainBoundary E 2 (finiteChain E 2 x) = 0 := hz
      rw [singularChainBoundary_finiteChain] at h
      exact AddMonoidHom.mem_ker.2 ((singularChainLinearEquivFinsupp ℤ E 1).map_eq_zero_iff.1 h)
    have h := himage (classHom E 1 ⟨x, hx⟩)
    rw [hΘ] at h
    exact h
  -- `d + 1` members of the span of `d` elements
  choose m hm using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ[T;T⁻¹]).1 (hall (v i))
  have hdep : ¬LinearIndependent ℂ[T;T⁻¹] m := fun hl => by
    have hle := hl.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun i => g i * r₀, fun h0 => hi₀ ((mul_eq_zero.1 (congrFun h0 i₀)).resolve_right hr₀0),
    ?_⟩
  refine (Finset.sum_congr rfl fun i _ => ((mul_smul (g i) r₀ (v i)).trans
    ((congrArg (g i • ·) (hm i).symm).trans (Finset.smul_sum.trans
      (Finset.sum_congr rfl fun l _ => smul_smul (g i) (m i l) _))))).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_smul, show ∑ i, g i * m i l = 0 by simpa using congrFun hg l, zero_smul]

end FarTopology.CG

end
