/-
The twisted signature of a bounding pair against that of its degree part.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.EvaluatedMatrix
import Canon.Lemmas.TopologicalTheories.CG.Assembly.PairCharacter
import Canon.Lemmas.TopologicalTheories.CG.Seam.BranchedGluing
import Canon.Lemmas.TopologicalTheories.CG.Seam.CapStep

/-!
# The branched step

Let the boundary copies of a bounding manifold be capped off by copies of a piece with a flat
surface, silent at all characters off the zeros of a polynomial, whose cocycle and degree agree
on loops with those of the manifold.  Then, at roots of unity off the zeros of a nonzero
polynomial, the twisted signature is that of the degree part.

## Main results

* `FarTopology.CG.exists_signature_eq_degreePart`.
-/

open scoped Manifold ContDiff LaurentPolynomial ComplexConjugate
open Set Function Topology AlgebraicTopology SingularSimplex TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon Knot.IsTwistedIntersectionMatrix
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

/-- A polynomial as a Laurent polynomial takes the same values. -/
theorem evalUnit_toLaurent (u : ℂˣ) (P : Polynomial ℂ) :
    evalUnit u (Polynomial.toLaurent P) = P.eval (u : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, map_mul,
      evalUnit_C, evalUnit, LaurentPolynomial.eval₂_T, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zpow_natCast, Units.val_pow_eq_pow_val]

variable {W N P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace P]
  [CompactSpace P] {m B r : ℕ} [NeZero m] [NeZero B]

/-- **The branched step.** -/
theorem exists_signature_eq_degreePart {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z b : singularChain W 4}
    (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4) {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    {a : singularCochain W (ZMod m × ℤ) 1} {k k₀ : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : Knot.IsTwistedIntersectionMatrix oW a z A) {A₀ : Matrix (Fin k₀) (Fin k₀) ℂ[T;T⁻¹]}
    (hA₀ : Knot.IsTwistedIntersectionMatrix oW (degreePart a) z A₀)
    {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    (hP : IsTopologicalManifold 4 P) {i : C(N, P)} (hi : IsEmbedding i)
    (hib : range i = boundary 4 P) {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 i zN + singularChainBoundary P 4 bP)
    {S : Set P} (hS : IsClosed S) (hSi : Disjoint S (range i))
    (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {aA : singularCochain P (ZMod B) 1} (haA : aA ∈ singularCocyclesB ℤ P (ZMod B) 1)
    {aS : singularCochain ↥Sᶜ ℤ 1} (haS : aS ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ aS (ofPath γ) = 1)
    {e : ZMod m →+ ZMod B} (hstd : ∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x)
    (iS : C(N, ↥Sᶜ)) (hiS : ∀ x, (iS x : P) = i x)
    (hloopA : ∀ j (x : N) (γ : Path x x), e (a (singularSimplexMap 1 (g j) (ofPath γ))).1 =
      aA (singularSimplexMap 1 i (ofPath γ)))
    (hloopS : ∀ j (x : N) (γ : Path x x), (a (singularSimplexMap 1 (g j) (ofPath γ))).2 =
      aS (singularSimplexMap 1 iS (ofPath γ)))
    {OP : singularChain ↥(range i ∪ S)ᶜ 4 → ↥(range i ∪ S)ᶜ → Prop}
    (hzPO : ∀ c w, OP c w → HomologousRel {(w : P)}ᶜ
      (singularChainPush 4 (subsetInclusion (range i ∪ S)ᶜ) c) (-zP))
    {F : Polynomial ℂ} (hF : F ≠ 0)
    (hsilent : ∀ (L : ℕ) [NeZero L] (χc : Multiplicative (ZMod B × ZMod L) →* Circle),
      F.eval (χc (Multiplicative.ofAdd (0, 1)) : ℂ) ≠ 0 →
        IsSilentPiece i S aA (fun σ => (aS σ : ZMod L)) OP χc) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) =
          hermitianSignature (A₀.map (evalUnit (Circle.toUnits ζ))) := by
  obtain ⟨s, hs, hev⟩ := exists_forall_evaluated hA
  obtain ⟨s₀, hs₀, hev₀⟩ := exists_forall_evaluated hA₀
  have hT2 : (LaurentPolynomial.T 2 - 1 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
    have := congrArg (evalUnit (Units.mk0 (2 : ℂ) two_ne_zero)) h
    simp [evalUnit, LaurentPolynomial.eval₂_T] at this
    norm_num at this
  refine ⟨s * s₀ * Polynomial.toLaurent F * (LaurentPolynomial.T 2 - 1),
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs₀) (Polynomial.toLaurent_ne_zero.2 hF)) hT2,
    fun L₀ ζ hL₀ hζL hne => ?_⟩
  rw [map_mul, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff,
    evalUnit_toLaurent] at hne
  obtain ⟨⟨⟨hnes, hnes₀⟩, hneF⟩, hne2⟩ := hne
  obtain ⟨φ, hφ, hspan, hval⟩ := hev ζ hnes
  obtain ⟨φ₀, hφ₀, hspan₀, hval₀⟩ := hev₀ ζ hnes₀
  set L := orderOf ζ with hLdef
  have : NeZero L := ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨L₀, hL₀, hζL⟩)).ne'⟩
  obtain ⟨κ, hκ, -⟩ := exists_stdAddChar_eq_of_orderOf (L := L) rfl
  obtain ⟨χ, χ₀, hχ, hχ₀, hmult⟩ := exists_pairCharacter hstd hκ
  rw [(hmult W a).1] at hφ hspan hval
  rw [(hmult W a).2] at hφ₀ hspan₀ hval₀
  let ψ₀ : AddChar (ZMod B × ZMod L) Circle :=
    (ZMod.toCircle (N := L)).compAddMonoidHom
      ((AddMonoidHom.mulRight κ).comp (AddMonoidHom.snd (ZMod B) (ZMod L)))
  let ψ : AddChar (ZMod B × ZMod L) Circle :=
    (ZMod.toCircle (N := B)).compAddMonoidHom (AddMonoidHom.fst (ZMod B) (ZMod L)) * ψ₀
  have hψ₀ : ∀ x, (ψ₀ x : ℂ) = χ₀ x := fun x => by
    rw [← Prod.mk.eta (p := x), hχ₀]
    rfl
  have hψ : ∀ x, (ψ x : ℂ) = χ x := fun x => by
    rw [← Prod.mk.eta (p := x), hχ]
    rfl
  have hzero : ∀ y, χ ((0 : ZMod B), y) = χ₀ ((0 : ZMod B), y) := fun y => by
    rw [hχ, hχ₀, AddChar.map_zero_eq_one, one_mul]
  have h01 : χ₀ ((0 : ZMod B), (1 : ZMod L)) = (ζ : ℂ) := by rw [hχ₀, one_mul, hκ]
  have hsq : χ₀ (((0 : ZMod B), (1 : ZMod L)) + (0, 1)) ≠ 1 := by
    rw [AddChar.map_add_eq_mul, h01]
    intro h
    apply hne2
    rw [map_sub, map_one, evalUnit, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      zpow_two]
    exact sub_eq_zero.2 h
  have hdeg : (fun σ => (aS σ : ZMod L)) ∈ singularCocyclesB ℤ ↥Sᶜ (ZMod L) 1 :=
    hom_comp_mem_singularCocycles (Int.castAddHom (ZMod L)) haS
  obtain ⟨-, -, hz, -, hac, -⟩ := id hA
  have ha₁ : (fun σ => (e (a σ).1, ((a σ).2 : ZMod L))) ∈
      singularCocyclesB ℤ W (ZMod B × ZMod L) 1 :=
    hom_comp_mem_singularCocycles (e.prodMap (Int.castAddHom (ZMod L))) hac
  have hherm : ∀ {l : ℕ} {a' : singularCochain W (ZMod m × ℤ) 1}
      {A' : Matrix (Fin l) (Fin l) ℂ[T;T⁻¹]}, Knot.IsTwistedIntersectionMatrix oW a' z A' →
      (A'.map (evalUnit (Circle.toUnits ζ))).IsHermitian := fun hA' =>
    Knot.IsTwistedIntersectionMatrix.isHermitian_map_eval
      (Knot.IsTwistedIntersectionMatrix.isHermitian hA'.2.2.1.2.1 hA'.2.2.2) ζ
  refine hermitianSignature_eq_of_branchedGluing (χc := ψ.toMonoidHom) (χ₀c := ψ₀.toMonoidHom)
    (g₀ := (0, 1)) (g₁ := (0, 1)) hginj hgr hz hb hzb hsW hP hi hib hzP hbP heP hS hSi hflat haA
    hdeg (fun x hx U hU => ?_) ha₁ iS hiS (fun j x γ => ?_) (fun l => Subtype.ext ?_)
    (fun γ => hψ _) (fun γ => hψ₀ _) ?_ hsq (hherm hA) φ hφ hspan hval (hherm hA₀) φ₀ hφ₀ hspan₀
    hval₀ hzPO (hsilent L _ ?_) (hsilent L _ ?_)
  · obtain ⟨y, γ, hγ, hd⟩ := hmer x hx U hU
    exact ⟨y, γ, hγ, by rw [hd, Int.cast_one]⟩
  · rw [← hloopA j x γ, ← hloopS j x γ]
  · exact (hψ _).trans ((hzero l).trans (hψ₀ _).symm)
  · rwa [AddChar.map_add_eq_mul, hzero, ← AddChar.map_add_eq_mul]
  · rwa [show ((ψ.toMonoidHom (Multiplicative.ofAdd (0, 1)) : Circle) : ℂ) = (ζ : ℂ) from
      (hψ _).trans ((hzero 1).trans h01)]
  · rwa [show ((ψ₀.toMonoidHom (Multiplicative.ofAdd (0, 1)) : Circle) : ℂ) = (ζ : ℂ) from
      (hψ₀ _).trans h01]

end FarTopology.CG

end
