/-
Torsion modulo the moment ideal near a commuting pair in a reductive group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFlagScheme
import Canon.Lemmas.StatementNotions.GenusOne.ClosedPoint
import Canon.Lemmas.StatementNotions.GenusOne.CoveringGroup
import Canon.Lemmas.StatementNotions.GenusOne.CoveringMaps
import Canon.Lemmas.StatementNotions.GenusOne.FixedBundles
import Canon.Lemmas.StatementNotions.GenusOne.FlagTwist
import Canon.Lemmas.StatementNotions.GenusOne.PairHeights
import Canon.Lemmas.StatementNotions.GenusOne.SecondOrder

/-!
# No torsion modulo the moment ideal near a commuting pair

The quantised functions on the representations of the fundamental group of a punctured torus are a
module over the functions on the pairs of elements of a reductive group.  Near a commuting pair, no
element of the quotient by the moment ideal is killed by a function that vanishes on no component of
the regular commuting pairs.

The proof compares the quantum group at the given root of unity with that at a second root of unity,
of large prime order.  Near the pair, the quotient is a twisted cocentre of the blocks of a quantum
group, and these act on vector bundles on one scheme, whose points are flags.

## Main result

* `StatementNotions.GenusOne.exists_mul_mem_momentIdeal`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open ShortProofs ShortProofs.GoodLocus TensorProduct StatementNotions.CommutingPairs SatakeCategory
open FurtherNotions.QuantumGroup.ReductiveDatum IsLocalRing Multiplicative
open HopfAlgebra hiding Points

noncomputable section

/-- A flat map of a domain to a ring that is not zero is injective. -/
theorem RingHom.Flat.injective {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Nontrivial B]
    {f : A →+* B} (hf : f.Flat) : Function.Injective f := by
  algebraize [f]
  have : Module.IsTorsionFree A B :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.2 Module.Flat.torsion_eq_bot
  exact FaithfulSMul.algebraMap_injective A B

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}

set_option maxHeartbeats 400000 in -- many constructions meet here
/-- **No torsion modulo the moment ideal** near a commuting pair `ρ`, whose first member is a point
`τ` of the torus.  The second one acts on the Lie algebra of the torus by an element `v` of the Weyl
group. -/
theorem exists_mul_mem_momentIdeal [DecidableEq I] (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {Δ : ClassicalFunctions G} (hΔ : IsDiscriminant φ₀ Δ)
    {ρ : ClassicalCharacterVariety.Representation (ClassicalFunctions G) 1}
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hτ : ρ.1 (.inl 0) = torusPoints φ₀ τ)
    {v : Λ ≃ₗ[ℤ] Λ} (hv : FixesRegular G (torusCharacter τ) v)
    (hvρ : ∀ l : Λ →+ ℂ, PointDerivation.adjoint (ρ.1 (.inr 0)).hom (torusLie φ₀ l) =
      torusLie φ₀ (l.comp (v : Λ →+ Λ)))
    {μ : Λ} (hμ : v μ = μ ∧ (∀ i, 0 ≤ G.coroot i μ) ∧
      (∀ β, torusCharacter τ (.ofAdd ((rootDatum G).root β)) = 1 →
        (rootDatum G).coroot' β μ ≠ 0) ∧
      ∀ β, (rootDatum G).coroot' β μ = 0 → ∀ m, v m = m → (rootDatum G).coroot' β m = 0)
    {f : FramedRing (ClassicalFunctions G) 1} (hf : IsGeneric Δ f)
    {x : moduliAlgebra D 1} (hx : Fr f * x ∈ momentIdeal D 1) :
    ∃ s, ρ.eval (RepRing.mk _ 1 s) ≠ 0 ∧ Fr s * x ∈ momentIdeal D 1 := by
  classical
  obtain ⟨hvμ, hμ, hμτ, hμv⟩ := hμ
  have hc {q : ℂˣ} (hGq : SatisfiesRootOfUnityAssumption G q) {D : RibbonDatum G ℂ q}
      (hD : IsFactorisableBraiding D)
      {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
      (hFr : IsFrobeniusMap D 1 Fr) (f a) : Fr.toRingHom f * a = a * Fr.toRingHom f := by
    have : Fact (G.IsFrobeniusOrder q) := ⟨hGq.isFrobeniusOrder⟩
    exact ((Subalgebra.mem_center_iff.1 (SmallHopf.range_le_center
      (hD.bicharacter_nsmul_left hGq.isFrobeniusOrder) hFr ⟨f, rfl⟩)) a).symm
  -- the covering group, and the point of its torus
  obtain ⟨M, _, _, _, G', g, N, hN, hNq, hC, hg, hroot, hcoroot, hG', hM, hs, hDM, hv'⟩ :=
    exists_covering_datum hGq
  obtain ⟨W, hW⟩ : ∃ W, W = Subgroup.closure (Set.range (rootDatum G').reflection) := ⟨_, rfl⟩
  rw [← hW] at hv'
  obtain ⟨s, hs⟩ := hs (torusCharacter τ)
  obtain ⟨v', hv'W, hv'⟩ := hv' v hv.mem
  have hvs := hv.apply_point
  have hv₀ := hv
  rw [← hs] at hv
  obtain ⟨t, ht⟩ := exists_forall_pow_eq two_ne_zero s⁻¹
  have ht' (x) : (t x ^ 2)⁻¹ = s x := by rw [ht, MonoidHom.inv_apply, inv_inv]
  have hμτ' (β) (hβ : s (ofAdd (g ((rootDatum G).root β))) = 1) : (rootDatum G).coroot' β μ ≠ 0 :=
    hμτ β (by rwa [← hs])
  have hμ1 (i) (hi : G.coroot i μ = 0) (m) (hm : v m = m) : G.coroot i m = 0 := by
    have h1 (x) : (rootDatum G).coroot' (simpleEquiv G i) x = G.coroot i x := by
      rw [RootPairing.coroot', coroot_simpleEquiv]
      rfl
    rw [← h1] at hi ⊢
    exact hμv _ hi m hm
  -- the two orders, and the lists of their blocks
  obtain ⟨q', D', Fr', -, -, hNq', hGq', hD', hFr', ι', _, c', hcs', hinj', hsurj', hvc',
    ⟨b₀', c₀', hc₀', hdef', hb₀', hvb₀'⟩, j, hj, hvj⟩ := hv.exists_second_order hC hg hroot
      hcoroot hG' hGq hD hN hM hW hv' ht' hvμ hμ hμτ' 0
  obtain ⟨ι, _, c, hcs, hinj, hsurj, hvc, ⟨b₀, c₀, hc₀, hdef, hb₀, hvb₀⟩, -⟩ :=
    hv.exists_representatives hC hg hroot hcoroot hG' hGq hNq hM hW hv' ht' hvμ hμ hμτ'
  -- the classical groups and the quantum groups
  obtain ⟨φ', hφ', -⟩ := exists_triangularFrame G'
  replace hφ' : IsWeightTorus G' φ' := hφ'
  obtain ⟨π, ι₀, hπe, hπf, hπh, hι₀, hφι, hfin, het⟩ := exists_etale_covering hC hg hroot hcoroot
    hN hM hφ₀ hφ'
  obtain ⟨DM, hDM₁⟩ := hDM q hGq hNq
  obtain ⟨DM', hDM₁'⟩ := hDM q' hGq' hNq'
  obtain ⟨hq, hqM, ιq, P, PM, j₀, jM, hιE, hιF, hιK, hP, hPM, hj₀, hjM, hj₀i, hjMi, hjι, hmat,
    htr⟩ := exists_covering_classicalMaps hC hg hroot hcoroot hπe hπf hπh hι₀ hGq hDM₁
  obtain ⟨hq', hqM', ιq', P', PM', j₀', jM', hιE', hιF', hιK', hP', hPM', hj₀', hjM', hj₀i', hjMi',
    hjι', hmat', htr'⟩ := exists_covering_classicalMaps hC hg hroot hcoroot hπe hπf hπh hι₀ hGq'
      hDM₁'
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  have : Fact (G.IsFrobeniusOrder q') := ⟨hq'⟩
  have : Fact (G'.IsFrobeniusOrder q) := ⟨hqM⟩
  have : Fact (G'.IsFrobeniusOrder q') := ⟨hqM'⟩
  have hq0 : orderOf q ≠ 0 := (zero_lt_one.trans hq.1).ne'
  have hq0' : orderOf q' ≠ 0 := (zero_lt_one.trans hq'.1).ne'
  -- the base ring
  obtain ⟨w, hw⟩ := G'.isFiniteType.exists_isLongestWord
  obtain ⟨e₀, he₀⟩ := Uq.latticeSpecialization.exists_hasRankOne.{0} G'.weightDatum
    G'.isFiniteType (SmallHopf.isGoodValue (q := q)) hqM.1 hqM.2.1 hqM.2.2
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) hw c₀ hdef
  obtain ⟨e₀', he₀'⟩ := Uq.latticeSpecialization.exists_hasRankOne.{0} G'.weightDatum
    G'.isFiniteType (SmallHopf.isGoodValue (q := q')) hqM'.1 hqM'.2.1 hqM'.2.2
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q')) hw c₀' hdef'
  obtain ⟨R, _, _, _, _, _, _, _, _, _, _, εR, hεR, hgerm, hεs, hclass, hbase, hbase'⟩ :=
    exists_hasBase hφ' hW hw (SmallHopf.isGoodValue (q := q)) (SmallHopf.isGoodValue (q := q'))
      (hDM₁.bicharacter_nsmul_left hqM) (hDM₁'.bicharacter_nsmul_left hqM') hPM
      hPM' hjM hjM' hjMi hjMi' ht' e₀ e₀'
  -- the pair and its local ring
  let χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ := ρ.eval.comp (RepRing.mk _ 1)
  have hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ := fun f hf' => by
    have h1 : RepRing.mk (ClassicalFunctions G) 1 f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf'
    exact (congrArg ρ.eval h1).trans (map_zero _)
  have hχ1 : χ = framedLift ρ.1 := AlgHom.ext fun _ => rfl
  have hχi (i) : (universalPoint (ClassicalFunctions G) 1 i).map χ = ρ.1 i := by
    rw [hχ1]
    exact map_framedLift_universalPoint ..
  have hχτ := (hχi (.inl 0)).trans hτ
  let X : Points ℂ (ClassicalFunctions G) (PairRing χ) :=
    (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _)
  let Y : Points ℂ (ClassicalFunctions G) (PairRing χ) :=
    (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _)
  obtain ⟨_, _, ε, u, ψ, hε, hu, hψ, hψJ, hrel⟩ := hP.isRMatrix.exists_isLowerFactor_twist hD hFr
    hφ₀ hχ hχτ (x := X) (y := Y) rfl rfl
  have htχ (f : ClassicalFunctions G) (x : Λ) (hfx : φ₀ f = AddMonoidAlgebra.single x 1) :
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) =
        ((t (.ofAdd (g x)))⁻¹ ^ 2 : ℂˣ) := by
    have h1 : χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = τ.hom (φ₀ f) :=
      congrArg (fun p => Points.hom p f) hχτ
    rw [h1, hfx, inv_pow, ht, MonoidHom.inv_apply, inv_inv]
    exact congrArg Units.val (DFunLike.congr_fun hs (.ofAdd x)).symm
  -- the functions near the pair over those near the point
  have := finiteType_classicalFunctions G
  have := finiteType_classicalFunctions G'
  have := isDomain_classicalFunctions G'
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) 1
  have : IsRegularRing (FramedRing (ClassicalFunctions G) 1) :=
    (Algebra.smooth_iff_isRegularRing ℂ _).1 inferInstance
  have := AdicCompletion.flat_of_isNoetherian (RingHom.ker χ)
    (R := FramedRing (ClassicalFunctions G) 1)
  obtain ⟨hκi, F, hFι, hFε, hFflat, hψv⟩ := exists_baseMap hC hroot hcoroot hφ' hφι hfin het hW hχτ
    hs hvs (by rwa [hχi]) hv'W hv' hεs (mul_ne_zero hq0 hq0') hclass hε (x := X) (y := Y) rfl rfl
    hu.1 hψ
  let _ : Algebra R (PairRing χ) := F.toRingHom.toAlgebra
  have : IsScalarTower ℂ R (PairRing χ) := .of_algebraMap_eq fun a => (F.commutes a).symm
  have : Module.Flat R (PairRing χ) := hFflat
  -- the scheme of the flags
  have : Finite G'.cartan.roots := G'.isFiniteType.finite_roots
  have : Algebra.EssFiniteType ℂ R := .comp ℂ (ClassicalFunctions G') R
  have : Finite W := hW ▸ finite_closure_reflection (P := rootDatum G')
  obtain ⟨Φ₀⟩ := hφ₀.nonempty_rootDecomposition
  obtain ⟨Φ⟩ := hφ'.nonempty_rootDecomposition
  obtain ⟨r, hr', hr⟩ := exists_pos_mem_closure_coroot G'
  have := isDomain_classicalFunctions G
  obtain ⟨n₀, k, μ', i₀, hk, rfl, hk', hkφ, hi₀, hli⟩ := exists_covering_comatrix hroot Φ₀
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1.injective hφι hr hμ
  obtain ⟨hμs, hμv⟩ := forall_coroot'_of_covering hC hg hroot hcoroot hN hM hv' (s := s)
    (μ := μ' i₀) hμτ' hμv
  let Λv := LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)
  let e : Λv →+ M := g.comp Λv.subtype.toAddMonoidHom
  have hve (x) : v' (e x) = e x := (hv' _).trans (congrArg g (sub_eq_zero.1 x.2))
  obtain ⟨_, L, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, h, z,
    ⟨hHL, hΛL, hWL, hWR, hLR, hint⟩, ha, hz, h0, hhz, hkh, hkh', hsmall, hchart⟩ :=
    exists_classicalFlagScheme hG' hφ'.surjective Φ hr hk' hkφ hi₀ hli hW s (mul_ne_zero hq0 hq0')
      hμs (εR : R →+* ℂ) hεs (fun f hf a ha => by
        rw [← hclass ⟨φ' f, hφ'.map_classFunctions hW ▸ ⟨f, hf, rfl⟩⟩ f hf rfl]
        exact congrArg _ (Subtype.ext ha).symm) e (hg.comp Subtype.val_injective)
      fun β hβ x => hμv β hβ _ (hve x)
  have hFι' (a) : algebraMap R (PairRing χ) (algebraMap _ R (ι₀ a)) = X.hom a := hFι a
  obtain ⟨κ, hκ⟩ := exists_ringEquiv_forall_smul (L := g.range) (s := s) (ψ := ψ.toRingEquiv)
    (fun w hw x => (exists_forall_apply_eq_of_covering hC hroot hcoroot (c := 1)
      (by rwa [pointWeylGroup_one, ← hW])).2 x) hv'W (by
        rintro _ ⟨x, rfl⟩
        rw [hv']
        exact hv.apply_point x) hψv
  let _ : Algebra (torusGerm ℂ M) (R ⊗[stableGerms W s] torusGerm ℂ M) :=
    Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower (torusGerm ℂ M) (R ⊗[stableGerms W s] torusGerm ℂ M) L :=
    .of_algebraMap_eq fun x => (hHL x).symm
  have : IsScalarTower ℂ (torusGerm ℂ M) (R ⊗[stableGerms W s] torusGerm ℂ M) :=
    .of_algebraMap_eq fun a => IsFractionRing.injective _ L <| by
      rw [← IsScalarTower.algebraMap_apply (torusGerm ℂ M),
        ← IsScalarTower.algebraMap_apply ℂ (torusGerm ℂ M) L,
        IsScalarTower.algebraMap_apply ℂ R (R ⊗[stableGerms W s] torusGerm ℂ M),
        ← IsScalarTower.algebraMap_apply R _ L, ← IsScalarTower.algebraMap_apply ℂ R L]
  have hsH (y : stableGerms W s) :
      algebraMap R (R ⊗[stableGerms W s] torusGerm ℂ M) (algebraMap _ R y) =
        algebraMap (torusGerm ℂ M) _ (y : torusGerm ℂ M) := by
    change algebraMap _ R y ⊗ₜ 1 = 1 ⊗ₜ (y : torusGerm ℂ M)
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have hκψ (a) : κ (a ⊗ₜ 1) = ψ a ⊗ₜ 1 := (hκ a 1 1).trans (by rw [map_one, mul_one, smul_one]; rfl)
  have hκv (y : torusGerm ℂ M) : κ (1 ⊗ₜ algebraMap _ _ y) = 1 ⊗ₜ algebraMap _ _ (v' • y) :=
    (hκ 1 1 y).trans (by rw [map_one, mul_one, map_one]; rfl)
  have hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ M)
      (R ⊗[stableGerms W s] torusGerm ℂ M))) = ⊤ :=
    Set.image_univ ▸ Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ ..)
  have : IsLocalHom (algebraMap R (PairRing χ)) := ⟨fun r hr => isUnit_of_map_unit εR r <| by
    rw [← hFε]
    exact hr.map ε⟩
  have := isLocalRing_tensorProduct_torusGerm (k := ℂ) (W := W) (s := s) (R := R)
    (S := PairRing χ)
  obtain ⟨x', hx', hκx⟩ := exists_flagTwist hκ hk hψ
    (C := (Matrix.of fun i j => ι₀ (k i j)).map (algebraMap _ R)) (fun i j => hFι' (k i j))
    ((hv' _).trans (congrArg g hvμ)) hkh hkh'
  have hchart' (i) := And.intro (hchart i).1 (And.intro (hchart i).2.1 (hchart i).2.2.1)
  -- the bundles of the blocks, for the two orders
  obtain ⟨A, _, _, _, _, _, _, θ, hA, hθ, hend⟩ := exists_hasFlagBundle hGq hC hg hroot hcoroot hG'
    hNq hM hιE hιF hιK hP hPM hj₀ hj₀i hjM hjMi hjι hmat htr hD hFr (hc hGq hD hFr) hφ₀ hχ htχ hε
    (x := X) (y := Y) rfl rfl hu hψ hψJ hw hW hq0' rfl ht' hκi hbase hFε hFι hcs hinj hsurj hc₀ hb₀
    he₀ hv hv'W hv' hvb₀ hvc hψv hsH hκψ hκv hH hφ' hεs hclass Φ hr hr' hk' hkφ hi₀ hμs hWL hWR hLR
    hint ha h0 hhz hsmall hchart' hx' hκx hvμ hμ hμ1
  obtain ⟨B, _, _, _, _, _, _, η, hB, hη, -⟩ := exists_hasFlagBundle hGq' hC hg hroot hcoroot hG'
    hNq' hM hιE' hιF' hιK' hP' hPM' hj₀' hj₀i' hjM' hjMi' hjι' hmat' htr' hD' hFr'
    (hc hGq' hD' hFr') hφ₀ hχ htχ hε (x := X) (y := Y) rfl rfl hu hψ hψJ hw hW hq0 (mul_comm _ _)
    ht' hκi hbase' hFε hFι hcs' hinj' hsurj' hc₀' hb₀' he₀' hv hv'W hv' hvb₀' hvc' hψv hsH hκψ hκv
    hH hφ' hεs hclass Φ hr hr' hk' hkφ hi₀ hμs hWL hWR hLR hint ha h0 hhz hsmall hchart' hx' hκx hvμ
    hμ hμ1
  refine hend f x (fun i hi b hb => ?_) hx
  -- no torsion on a block that the twist fixes
  obtain ⟨hθψ, -, hθA⟩ := hθ i hi
  obtain ⟨hηψ, hηz, hηB⟩ := hη j hvj
  obtain ⟨_, _, ⟨α, -, hα⟩, hA1, -⟩ := hA i
  obtain ⟨_, _, ⟨β, -, hβ⟩, hB1, hB2, m, hB3⟩ := hB j
  obtain ⟨y, y', hy, hky⟩ := exists_map_mul_eq_mul_map (R := R) hk hψ
    (C := (Matrix.of fun i j => ι₀ (k i j)).map (algebraMap _ R)) fun i j => hFι' (k i j)
  obtain ⟨hψJ', n, hn, hfn⟩ := exists_forall_le_height hC hroot hcoroot hG' hN hM hφ₀ hφ' hφι hΔ hw
    hW hv hv' (x := X) (y := Y) rfl rfl hu hψ hψJ hrel hclass hFι' hψv hf
  obtain ⟨E, hE⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
  have := IsRegularLocalRing.isRegularRing (PairRing χ)
  have : NeZero n₀ := ⟨i₀.pos.ne'⟩
  refine mem_twistedCommutators_of_fixed_block hG' hW hv'W ((hv' _).trans (congrArg g hvμ)) hμs hve
    hΛL h0 hsmall (fun i => ⟨(hchart i).1, (hchart i).2.1, (hchart i).2.2.2⟩) hkh hkh'
    (fun q _ => inferInstance) (ψ := ψ.toRingEquiv) hψJ' hκψ hκv hy hky (c := c i) (fun β hβ => ?_)
    (fun β => ?_) hα hA1 hθψ hθA hj hβ hB1 hB3 hB2 hηψ hηz hηB hn hfn hb
  · rw [← hcs i, MonoidHom.pow_apply, hβ, one_pow]
  · obtain ⟨β, rfl⟩ := E.surjective β
    rw [(hE β).1, hv']
    exact hi _

end StatementNotions.GenusOne
