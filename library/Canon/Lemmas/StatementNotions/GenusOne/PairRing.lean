/-
The complete local ring of a commuting pair and its twist.
-/
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.GenusOne.LocalSplitting
import Canon.Lemmas.StatementNotions.GenusOne.LoopPair
import Canon.Lemmas.StatementNotions.GenusOne.PairFactor
import Canon.Lemmas.StatementNotions.GenusOne.Twist

/-!
# The twist of the functions near a commuting pair

The functions on the pairs `(x, y)` of elements of a reductive group, near a commuting pair whose
first element is in the torus, have an automorphism: it conjugates `x` by `u y`, where `u` is the
lower triangular factor of the commutator.  The pairs that it fixes commute.

## Main definitions

* `StatementNotions.GenusOne.PairRing`: the complete local ring of a pair.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_isLowerFactor_twist`: its automorphism.
-/

open AffineGroup IsLocalRing QuantumGroup ChainFactorization ClassicalCharacterVariety
open FurtherTheory.CharacterVariety ShortProofs StatementNotions.CommutingPairs
open StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.GenusOne

/-- A complete local ring is henselian. -/
theorem henselianLocalRing_of_isAdicComplete {S : Type*} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] : HenselianLocalRing S where
  is_henselian f hf a h h' := HenselianRing.is_henselian f hf a h (h'.map _)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The complete local ring of a pair of elements of `G`. -/
abbrev PairRing (χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ) : Type :=
  AdicCompletion (RingHom.ker χ) (FramedRing (ClassicalFunctions G) 1)

variable {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
  {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}

/-- **The twist of the functions near a commuting pair** `(x, y)` with `x` in the torus: the
conjugation by `u y`, where `u` is the lower triangular factor of the commutator. -/
theorem HalfRMatrix.IsRMatrix.exists_isLowerFactor_twist (hP : P.IsRMatrix)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr) (hφ₀ : IsWeightTorus G φ₀)
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ)
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hτ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).map χ = torusPoints φ₀ τ)
    {x y : Points ℂ (ClassicalFunctions G) (PairRing χ)}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _)) :
    ∃ (_ : IsRegularLocalRing (PairRing χ))
      (_ : IsAdicComplete (maximalIdeal (PairRing χ)) (PairRing χ)) (ε : PairRing χ →ₐ[ℂ] ℂ)
      (u : Points ℂ (ClassicalFunctions G) (PairRing χ)) (ψ : PairRing χ ≃ₐ[ℂ] PairRing χ),
      (∀ f, ε (algebraMap _ _ f) = χ f) ∧
      IsLowerFactor (maximalIdeal (PairRing χ)) (x * y * x⁻¹ * y⁻¹) u ∧
      x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹ ∧
      (∀ s, ψ s - s ∈ Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f)) ∧
      (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ (PairRing χ)) ≤
        Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f) := by
  have hb := hD.bicharacter_nsmul_left hq.1
  have := GoodLocus.finiteType_classicalFunctions G
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) 1
  have : IsRegularRing (FramedRing (ClassicalFunctions G) 1) :=
    (Algebra.smooth_iff_isRegularRing ℂ _).1 inferInstance
  obtain ⟨hreg, ε, hε, hεm, hm, hS⟩ := AdicCompletion.exists_isRegularLocalRing_algHom χ
  have := henselianLocalRing_of_isAdicComplete (S := PairRing χ)
  have hS' : RingHom.ker χ ≤ (maximalIdeal (PairRing χ)).comap (algebraMap _ _) :=
    Ideal.map_le_iff_le_comap.1 hm.le
  -- a square root of the point of the torus
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue τ
  let t : Multiplicative Λ →* ℂˣ :=
    { toFun := fun x => Units.mk0 (Complex.exp (-(l x.toAdd / 2))) (Complex.exp_ne_zero _)
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        simp [← Complex.exp_add, add_div, add_comm] }
  have ht (f x) (hf : φ₀ f = AddMonoidAlgebra.single x 1) :
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) =
        ((t (.ofAdd x))⁻¹ ^ 2 : ℂˣ) := by
    refine (AlgHom.congr_fun (congrArg Points.hom hτ) f).trans ?_
    refine ((congrArg τ.hom hf).trans (hl x)).trans ?_
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    change Complex.exp (l x) = (Complex.exp (-(l x / 2)))⁻¹ ^ 2
    rw [← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul, Nat.cast_two,
      mul_div_cancel₀ _ two_ne_zero]
  -- the quantum group over the boundary
  have hc (f a) : Fr.toRingHom f * a = a * Fr.toRingHom f :=
    (Subalgebra.mem_center_iff.1 (range_le_center hb hFr ⟨f, rfl⟩) a).symm
  have := AdicCompletion.flat_of_isNoetherian (RingHom.ker χ)
    (R := FramedRing (ClassicalFunctions G) 1)
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  obtain ⟨n, e, hn, he⟩ := exists_isBaseChange_moduliAlgebra hD hFr hc (fun f hf => hχ hf) hS'
  have : NeZero n := ⟨hn.ne'⟩
  have he' (f) : e.restrictScalars ℂ (Fr f) =
      algebraMap (PairRing χ) (Module.End (PairRing χ) (Fin n → PairRing χ)) (algebraMap _ _ f) :=
    (e.commutes f).trans (IsScalarTower.algebraMap_apply _ (PairRing χ) _ f)
  obtain ⟨-, m, -, d, -, hmV, hmd, hd1⟩ := hP.exists_loop_moment hq.1 hφ₀ hb hFr hχ ht hS' he'
  have hinj (S : Type) [CommRing S] :
      Function.Injective (algebraMap S (Module.End S (Fin n → S))) := fun a b h => by
    simpa using congrFun (LinearMap.congr_fun h 1) 0
  obtain ⟨u, hu, -⟩ := hP.exists_isLowerFactor hb hFr (hχ.trans hS') (hinj _) he' hmV hmd hd1
  have hxy : (commutatorProduct (universalPoint (ClassicalFunctions G) 1)).map
      (IsScalarTower.toAlgHom ℂ _ (PairRing χ)) = x * y * x⁻¹ * y⁻¹ := by
    simp [commutatorProduct, commutatorElement_def, hx, hy]
  rw [hxy] at hu
  obtain ⟨hu1, t', p, hut, hpt, hpu⟩ := id hu
  obtain ⟨ψ, h1, h2, h3⟩ := exists_twist hφ₀ hχ hτ hx hy (hm ▸ hu1) hut hpt hpu
  exact ⟨hreg, hS, ε, u, ψ, hε, hu, h1, h2, h3⟩

end StatementNotions.GenusOne

end
