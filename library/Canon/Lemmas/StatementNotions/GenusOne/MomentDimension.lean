import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.StatementNotions.CommutingPairs.ClassicalDensity
import Canon.Lemmas.StatementNotions.GenusOne.BaseMap
import Canon.Lemmas.StatementNotions.GenusOne.BlockCount
import Canon.Lemmas.StatementNotions.GenusOne.BlockRepresentatives
import Canon.Lemmas.StatementNotions.GenusOne.CoveringGroup
import Canon.Lemmas.StatementNotions.GenusOne.CoveringMaps
import Canon.Lemmas.StatementNotions.GenusOne.CoveringPairTwist
import Canon.Lemmas.StatementNotions.GenusOne.PairRing
import Canon.Lemmas.StatementNotions.GenusOne.RegularMoment
import Canon.Lemmas.StatementNotions.GenusOne.SplitRank
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral

/-!
# The dimension of the Hamiltonian reduction at regular pairs

The moduli algebra of the torus with one boundary component is finite over the functions on the
pairs of points, by the quantum Frobenius map.  Over a commuting pair `(x, y)` with `x` regular, the
fibre of its quotient by the moment ideal has the dimension `n * l ^ r` at most, where `r` is the
dimension of the torus that centralises the pair.

## Main results

* `StatementNotions.GenusOne.finrank_momentQuotient_le`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open ShortProofs ShortProofs.GoodLocus TensorProduct StatementNotions.CommutingPairs SatakeCategory
open StatementNotions.QuantumReduction QuantumGroup.ReductiveDatum.envelopingAlgebra
open FurtherNotions.QuantumGroup.ReductiveDatum IsLocalRing
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}

/-- **The fibre of the quotient by the moment ideal** at a commuting pair whose first member is a
regular element of the torus.  Here `n` is the dimension of a representation `θ` over the pair, and
`v` is the element of the Weyl group by which the second member acts on the torus. -/
theorem finrank_momentQuotient_le [DecidableEq I] (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {ρ : ClassicalCharacterVariety.Representation (ClassicalFunctions G) 1}
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hτ : ρ.1 (.inl 0) = torusPoints φ₀ τ)
    (hreg : ∀ i, torusCharacter τ (.ofAdd ((rootDatum G).root i)) ≠ 1) {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (torusCharacter τ) v)
    (hvρ : ∀ l : Λ →+ ℂ, PointDerivation.adjoint (ρ.1 (.inr 0)).hom (torusLie φ₀ l) =
      torusLie φ₀ (l.comp (v : Λ →+ Λ)))
    [hAlg : Algebra (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1)]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1)]
    (hA : ∀ f, algebraMap _ (moduliAlgebra D 1) f = Fr f) {n : ℕ} (hn : n ≠ 0)
    {θ : moduliAlgebra D 1 →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} (hχ : ∀ f, χ f = ρ.eval (RepRing.mk _ 1 f))
    (hθχ : ∀ f, θ (Fr f) = algebraMap ℂ _ (χ f)) :
    finrank ℂ ((moduliAlgebra D 1 ⧸ momentIdeal D 1) ⧸ (RingHom.ker χ • ⊤ :
      Submodule (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1 ⧸ momentIdeal D 1))) ≤
      n * orderOf q ^ finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) := by
  -- the covering group, and the point of its torus
  obtain ⟨M, _, _, _, G', g, N, hN, hNq, hC, hg, hroot, hcoroot, hG', hM, hs, hDM, hv'⟩ :=
    exists_covering_datum hGq
  obtain ⟨s, hs⟩ := hs (torusCharacter τ)
  obtain ⟨v', hv'W, hv'⟩ := hv' v hv.mem
  have hv₀ := hv
  rw [← hs] at hv
  obtain ⟨t, ht⟩ := exists_forall_pow_eq two_ne_zero s⁻¹
  have ht' (x) : (t x ^ 2)⁻¹ = s x := by rw [ht, MonoidHom.inv_apply, inv_inv]
  obtain ⟨B, _, c, hcs, hinj, hsurj, hvc, -⟩ := hv.exists_representatives hC hg hroot hcoroot hG'
    hGq hNq hM rfl hv' ht' (map_zero v) (fun i => (map_zero _).ge) fun β hβ =>
      (hreg β ((DFunLike.congr_fun hs _).symm.trans hβ)).elim
  classical
  -- the classical groups and the quantum groups
  obtain ⟨φ', hφ', -⟩ := exists_triangularFrame G'
  obtain ⟨π, ι₀, hπe, hπf, hπh, hι₀, hφι, hfin, het⟩ := exists_etale_covering hC hg hroot hcoroot hN
    hM hφ₀ hφ'
  obtain ⟨DM, hDM⟩ := hDM q hGq hNq
  obtain ⟨hq, hqM, ι, P, PM, j₀, jM, hιE, hιF, hιK, hP, hPM, hj₀, hjM, hj₀i, hjMi, hjι, -, htr⟩ :=
    exists_covering_classicalMaps hC hg hroot hcoroot hπe hπf hπh hι₀ hGq hDM
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  have : Fact (G'.IsFrobeniusOrder q) := ⟨hqM⟩
  -- the base ring
  obtain ⟨w, hw⟩ := G'.isFiniteType.exists_isLongestWord
  have hb := hDM.bicharacter_nsmul_left hqM
  obtain ⟨R, _, _, _, _, _, _, _, _, _, _, εR, hεR, hgerm, hεs, hclass, hbase, -⟩ :=
    exists_hasBase hφ' (W := Subgroup.closure (Set.range (rootDatum G').reflection)) rfl hw
      (SmallHopf.isGoodValue (q := q)) (SmallHopf.isGoodValue (q := q)) hb hb hPM hPM hjM hjM hjMi
      hjMi ht' 0 0
  obtain ⟨Z, _, _, _, _, _, _, ξ, h, ⟨_, _, _⟩, hZ, hZ', hcomm, hh, hξ, hκ, hix, hit, hE, hF, -⟩ :=
    hbase
  -- the pair and its local ring
  have hχ' : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ := fun f hf' => by
    have h1 : RepRing.mk (ClassicalFunctions G) 1 f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf'
    exact (hχ f).trans ((congrArg ρ.eval h1).trans (map_zero _))
  have hχρ : χ = framedLift ρ.1 := AlgHom.ext hχ
  have hχτ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).map χ = torusPoints φ₀ τ := by
    rw [← hτ, hχρ]
    exact map_framedLift_universalPoint ..
  let X : Points ℂ (ClassicalFunctions G) (PairRing χ) :=
    (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _)
  let Y : Points ℂ (ClassicalFunctions G) (PairRing χ) :=
    (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _)
  obtain ⟨_, _, ε, u, ψ, hε, hu, hψ, hψJ, -⟩ := hP.isRMatrix.exists_isLowerFactor_twist hD hFr hφ₀
    hχ' hχτ (x := X) (y := Y) rfl rfl
  -- the base ring maps to it
  have hq0 : orderOf q ≠ 0 := (zero_lt_one.trans hq.one_lt).ne'
  have hχv : (universalPoint (ClassicalFunctions G) 1 (.inr 0)).map χ = ρ.1 (.inr 0) := by
    rw [hχρ]
    exact map_framedLift_universalPoint ..
  have := finiteType_classicalFunctions G
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) 1
  have : IsNoetherianRing (FramedRing (ClassicalFunctions G) 1) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  have := AdicCompletion.flat_of_isNoetherian (RingHom.ker χ)
    (R := FramedRing (ClassicalFunctions G) 1)
  obtain ⟨hκi, F, hFx, hFε, hFf, hFψ⟩ := exists_baseMap hC hroot hcoroot hφ' hφι hfin het rfl hχτ hs
    hv₀.apply_point (by rwa [hχv]) hv'W hv' hεs (mul_ne_zero hq0 hq0) hclass hε rfl rfl hu.1 hψ
  let _ : Algebra R (PairRing χ) := F.toRingHom.toAlgebra
  have : IsScalarTower ℂ R (PairRing χ) := .of_algebraMap_eq fun a => (F.commutes a).symm
  have : Module.Flat R (PairRing χ) := hFf
  -- the twist of the blocks
  have hc (f a) : Fr.toRingHom f * a = a * Fr.toRingHom f :=
    ((Subalgebra.mem_center_iff.1 (SmallHopf.range_le_center
      (hD.bicharacter_nsmul_left hq) hFr ⟨f, rfl⟩)) a).symm
  obtain rfl : hAlg = Fr.toRingHom.toAlgebra' hc := Algebra.algebra_ext _ _ hA
  let _ := Fr.toRingHom.toAlgebra' hc
  have htχ (f : ClassicalFunctions G) (x : Λ) (hfx : φ₀ f = AddMonoidAlgebra.single x 1) :
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) =
        ((t (.ofAdd (g x)))⁻¹ ^ 2 : ℂˣ) := by
    have h1 : χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = τ.hom (φ₀ f) :=
      congrArg (fun p => Points.hom p f) hχτ
    rw [h1, hfx, inv_pow, ht, MonoidHom.inv_apply, inv_inv]
    exact congrArg Units.val (DFunLike.congr_fun hs (.ofAdd x)).symm
  have h1 := hP.isRMatrix.exists_twist_blocks (t := t.comp (AddMonoidHom.toMultiplicative g))
    (hP.isRMatrixLeg D) hD hFr hc hφ₀ hχ' htχ hε
    rfl rfl hu hψ hψJ hj₀ hj₀i hC hg hroot hcoroot
    hNq hM hιE hιF hιK hw (SmallHopf.isGoodValue (q := q)) hZ hZ' (fun z a hza => by
      rw [hix z (ι₀ a) (hza.trans (hjι a).symm)]
      exact hFx a) (fun z y hzy => (hFε _).trans (hit z _ hzy)) rfl hq0 hcs hinj hsurj hκi hκ hcomm
    hξ (fun V b hb => by
      obtain ⟨V', hV', hV''⟩ := htr V
      rw [← hV'']
      exact hh V' b (hb.trans hV'.symm)) (v := v) hv.apply_point hv'W hv' hvc hFψ
  obtain ⟨_, _, _, _, _, _, _, γ, n', e, p₀, l, _, _, θ', σ, _, h2, h3, hσ, -⟩ := h1
  obtain ⟨-, -, -, hγκ, hγh, -⟩ := h2
  obtain ⟨-, he, hp₀, hθψ, -, -, hI, -⟩ := h3
  -- the dimension of the fibre
  obtain ⟨N', -, hN', hvN'⟩ := hv₀.exists_pow_eq_one hGq
  have hreg' (i) : s (.ofAdd ((rootDatum G').root i)) ≠ 1 := by
    obtain ⟨e, he⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
    obtain ⟨β, rfl⟩ := e.surjective i
    rw [(he β).1]
    exact fun h => hreg β ((DFunLike.congr_fun hs _).symm.trans h)
  have : Finite G'.cartan.roots := G'.isFiniteType.finite_roots
  have : Finite (Subgroup.closure (Set.range (rootDatum G').reflection)) :=
    finite_closure_reflection
  have hker : (RingHom.ker ε).comap (algebraMap (FramedRing (ClassicalFunctions G) 1) _) =
      RingHom.ker χ := Ideal.ext fun f => by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hε]
  have hmax (a : R) (ha : a ∈ maximalIdeal R) : ε (algebraMap R _ a) = 0 :=
    (hFε a).trans (by_contra fun h => ha (isUnit_of_map_unit εR a (isUnit_iff_ne_zero.2 h)))
  have hεψ (a) : ε (ψ a) = ε a := by
    have h0 (f : PairRing χ →ₐ[ℂ] ℂ) : RingHom.ker f = maximalIdeal _ := eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective f fun c => ⟨algebraMap ℂ _ c, f.commutes c⟩)
    have h1 : a - algebraMap ℂ _ (ε a) ∈ RingHom.ker (ε.comp ψ.toAlgHom) := by
      rw [h0, ← h0 ε, RingHom.mem_ker, map_sub, AlgHom.commutes]
      exact sub_self _
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes] at h1
    exact sub_eq_zero.1 h1
  have h1 := hPM.isRMatrix.finrank_fibre_le_of_regular hq.one_lt hq.odd hqM.coprime
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) (SmallHopf.isGoodValue (q := q))
    hw hZ hZ' (ε := ε) (fun z r hz => hmax _ (hE z r hz)) (fun z r hz => hmax _ (hF z r hz))
    (t := t) (fun z x hz => (hFε _).trans (hit z x hz)) hG' hq0 (s := s)
    (MonoidHom.ext fun x => by simp [ht]) hreg' hcs hinj hsurj (κ := algebraMap _ R)
    (μ := G'.twoRhoCoweight) (h := h) (fun V => hh V _ rfl) hγκ hγh (ψ := ψ) hεψ (θ := θ') hθψ
    (π := σ) (fun i => (hσ i).2) he (momentIdeal D 1) hp₀.2 fun a ha => (hI a).2 ha
  have h2 := finrank_le_of_isBaseChange he ε hn (θ := θ) fun f =>
    (hθχ f).trans (congrArg _ (hε f).symm)
  rw [finrank_fin_fun] at h2
  have h3 := card_fixed_block_le hq0 (pointStabiliser_eq_bot hG' hreg') hcs hinj hNq hM hv' hN' hvN'
    fun i => (hσ i).1
  rw [← hker]
  exact h1.trans (Nat.mul_le_mul h2 h3)

end StatementNotions.GenusOne
