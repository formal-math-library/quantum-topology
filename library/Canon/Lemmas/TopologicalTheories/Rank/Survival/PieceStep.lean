/-
Survival of a curve on the boundary of a piece with both collapses.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.Closed
import Canon.Lemmas.TopologicalTheories.Rank.Survival.InducedDual
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Sides
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Step
import Canon.Lemmas.TopologicalFour.LTwoSignature.Fractions

/-!
# Survival of a curve on the boundary of a piece

The system of a closed four-manifold `Y` is, on a piece with collapses to both sides, the image
of a system in an abelian group `H`; on the boundary of the piece a class `ε` over `ℂ[H]` is dual
to a curve, generates, and has a linking number prime to both factors of `p = q q'`, where `ε p²`
is exact.  Then the class induced to `Y` meets the hypotheses of the step, and the curve survives.

## Main results

* `FarTopology.Rank.notMem_rationalDerivedSeries_of_piece`: the curve survives.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite MonoidAlgebra
open SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {M P Y : Type} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Y]
  {Γ H : Type} [Group Γ]

/-- A cochain vanishes on a set inside the image of an embedding if its pull-back does. -/
theorem mem_vanishingCochains_of_pullCochain {g : C(M, Y)} (hg : Topology.IsEmbedding g)
    {S : Set Y} (hS : S ⊆ Set.range g) {n : ℕ}
    {φ : singularCochain Y (MonoidAlgebra ℂ Γ) n} (h : pullCochain g φ = 0) :
    φ ∈ vanishingCochains S n :=
  mem_vanishingCochains_mono hS ((mem_vanishingCochains_iff_pullCochain hg).2 h)

/-- A change of trivialisation loses nothing. -/
theorem eq_zero_of_gaugeCochain_eq_zero (u : M → Γ) {n : ℕ}
    {φ : singularCochain M (MonoidAlgebra ℂ Γ) n} (h : Rho.gaugeCochain u φ = 0) : φ = 0 :=
  funext fun σ => by
    have h' := congrArg
      (fun r => single (u (toMap σ (stdSimplex.vertex 0))) (1 : ℂ) * r) (congrFun h σ)
    simpa [Rho.gaugeCochain, ← mul_assoc, single_mul_single, ← one_def] using h'

/-- A cocycle that generates the local homology keeps doing so after adding a boundary. -/
theorem isLocallyGenerating_of_eq_add {X : Type} [TopologicalSpace X]
    {z z' : singularChain X 4} (hz : LTwo.IsLocallyGenerating z) (w : singularChain X 5)
    (h : z = z' + singularChainBoundary X 5 w) : LTwo.IsLocallyGenerating z' := by
  refine ⟨?_, fun x c hc => ?_⟩
  · have h0 := congrArg (singularChainBoundary X 4) h
    rw [hz.1, map_add, singularChainBoundary_singularChainBoundary_succ 4, add_zero] at h0
    exact h0.symm
  · obtain ⟨m, hm⟩ := hz.2 x c hc
    have h' : HomologousRel {x}ᶜ z z' := ⟨-w, 0, Submodule.zero_mem _, by
      rw [map_neg, h, sub_zero]
      abel⟩
    exact ⟨m, hm.trans (h'.zsmul m)⟩

variable [CommGroup H] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M]

/-- **The curve on the boundary of a piece survives.** -/
theorem notMem_rationalDerivedSeries_of_piece [NoZeroDivisors (MonoidAlgebra ℂ H)]
    (hY : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    (hM : IsTopologicalManifold 3 M) {e : C(P, Y)} (he : Topology.IsEmbedding e)
    {i : C(M, P)} (hi : Topology.IsEmbedding i) {B : Set Y}
    (hS : Set.range e ∩ B = Set.range (e.comp i)) (cA : Collapse (Set.range e) B)
    (cB : Collapse B (Set.range e)) {zP : singularChain P 4} {zM : singularChain M 3}
    (hzM : singularChainPush 3 i zM = singularChainBoundary P 4 zP) {s : ℤ} (hs : s ≠ 0)
    {zB : singularChain Y 4} (hzB : zB ∈ singularChainsIn Y B 4) {z : singularChain Y 4}
    (hz : LTwo.IsLocallyGenerating z) {w : singularChain Y 5}
    (hzw : z = s • singularChainPush 4 e zP + zB + singularChainBoundary Y 5 w)
    {a : singularCochain Y Γ 1} (ha : IsGroupCocycle a) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {N : ℕ} {C : Fin N → singularCochain Y (MonoidAlgebra ℂ Γ) 2}
    {G : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ)}
    (hC : ∀ k, C k ∈ equivariantCocycles a (Set.range e) ∨ C k ∈ equivariantCocycles a B)
    (hAG : Matrix.of (fun k l => equivariantPairing a z (C k) (C l)) * G = 1)
    (hGA : G * Matrix.of (fun k l => equivariantPairing a z (C k) (C l)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain Y (MonoidAlgebra ℂ Γ) 2,
      (∀ k, equivariantCoboundary a (φ k) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ v, equivariantCoboundary a v = ∑ k, op (r k) • φ k)
    {t : ℕ} {x : M} {φ : FundamentalGroup Y (e (i x)) →* Γ}
    (hker : φ.ker = rationalDerivedSeries (FundamentalGroup Y (e (i x))) t)
    (hφ : ∀ δ : Path (e (i x)) (e (i x)),
      a (ofPath δ) = (φ (FundamentalGroup.fromPath ⟦δ⟧))⁻¹)
    {f : H →* Γ} (hf : Function.Injective f) {aP : singularCochain P H 1} {uP : P → Γ}
    (huP : Twisted.gauge uP (pullCochain e a) = fun σ => f (aP σ))
    (haH : IsGroupCocycle (pullCochain i aP))
    {εH : singularCochain M (MonoidAlgebra ℂ H) 2} {wH : singularCochain M (MonoidAlgebra ℂ H) 1}
    {q q' : MonoidAlgebra ℂ H} (hq : Prime q) (hq' : Prime q') (hqq : ¬ q' ∣ q)
    (hqbar : q ∣ adjointElement q) (hqbar' : q' ∣ adjointElement q')
    (hp : adjointElement (q * q') = q * q') (hεH : equivariantCoboundary (pullCochain i aP) εH = 0)
    (hwH : equivariantCoboundary (pullCochain i aP) wH = op (q * q' * (q * q')) • εH)
    (hqc : ¬ q ∣ cupValue (pullCochain i aP) 1 2 3 zM wH εH)
    (hqc' : ¬ q' ∣ cupValue (pullCochain i aP) 1 2 3 zM wH εH) (γ : Path x x)
    {rH : MonoidAlgebra ℂ H}
    (hdual : (fun ψ => cupValue (pullCochain i aP) 1 2 3 zM ψ εH) -
      (fun ψ => loopValue γ ψ * rH) ∈ boundaryFunctionals (pullCochain i aP) 1)
    (hgen : ∀ v : singularCochain M (MonoidAlgebra ℂ H) 2,
      equivariantCoboundary (pullCochain i aP) v = 0 →
        ∃ (r : MonoidAlgebra ℂ H) (b : singularCochain M (MonoidAlgebra ℂ H) 1),
          v = op r • εH + equivariantCoboundary (pullCochain i aP) b) :
    FundamentalGroup.fromPath ⟦(γ.map i.continuous).map e.continuous⟧ ∉
      rationalDerivedSeries (FundamentalGroup Y (e (i x))) (t + 1) := by
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨K, iK, j, hj, hden⟩ := exists_fractions ℂ hΓ
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hfolner := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  set g : C(M, Y) := e.comp i with hg
  have hgi : Topology.IsEmbedding g := he.comp hi
  set F := mapDomainRingHom ℂ f with hF
  set p := q * q' with hpdef
  set aH := pullCochain i aP with haHdef
  set uM : M → Γ := fun y => uP (i y) with huM
  have hu : Twisted.gauge uM (pullCochain g a) = fun σ => f (aH σ) := funext fun σ =>
    congrFun huP ((TopCat.toSSet.map (TopCat.ofHom i)).app (Opposite.op ⦋1⦌) σ)
  -- the classes on the piece and in `Y`
  obtain ⟨εP, hεP⟩ := exists_pullCochain_eq (A := MonoidAlgebra ℂ H) hi εH
  obtain ⟨εY, hεY⟩ := exists_pullCochain_eq (A := MonoidAlgebra ℂ Γ) he
    (Rho.gaugeCochain (fun y => (uP y)⁻¹) (mapCochain f εP))
  obtain ⟨wY, hwY⟩ := exists_pullCochain_eq (A := MonoidAlgebra ℂ Γ) hgi
    (Rho.gaugeCochain (fun y => (uM y)⁻¹) (mapCochain f wH))
  have hεuP : Rho.gaugeCochain uP (pullCochain e εY) = mapCochain f εP := by
    rw [hεY]
    funext σ
    simp [Rho.gaugeCochain, ← mul_assoc, single_mul_single, ← one_def]
  have hεuM : Rho.gaugeCochain uM (pullCochain g εY) = mapCochain f εH := by
    rw [← hεP]
    exact funext fun σ =>
      congrFun hεuP ((TopCat.toSSet.map (TopCat.ofHom i)).app (Opposite.op ⦋2⦌) σ)
  have hwuM : Rho.gaugeCochain uM (pullCochain g wY) = mapCochain f wH := by
    rw [hwY]
    funext σ
    simp [Rho.gaugeCochain, ← mul_assoc, single_mul_single, ← one_def]
  have hsub : Set.range e ∩ B ⊆ Set.range g := hS.le
  have hδ : ∀ {n : ℕ} (φ : singularCochain Y (MonoidAlgebra ℂ Γ) n),
      Rho.gaugeCochain uM (pullCochain g (equivariantCoboundary a φ)) =
        equivariantCoboundary (fun σ => f (aH σ)) (Rho.gaugeCochain uM (pullCochain g φ)) :=
    fun φ => by
      rw [← equivariantCoboundary_pullCochain, ← Rho.equivariantCoboundary_gaugeCochain, hu]
  have hε : equivariantCoboundary a εY ∈ vanishingCochains (Set.range e ∩ B) 3 := by
    refine mem_vanishingCochains_of_pullCochain hgi hsub (eq_zero_of_gaugeCochain_eq_zero uM ?_)
    rw [hδ, hεuM, equivariantCoboundary_mapCochain, hεH]
    exact funext fun σ => map_zero F
  have hw : equivariantCoboundary a wY - op (F p * F p) • εY ∈
      vanishingCochains (Set.range e ∩ B) 2 := by
    refine mem_vanishingCochains_of_pullCochain hgi hsub (eq_zero_of_gaugeCochain_eq_zero uM ?_)
    have h1 := hδ wY
    rw [hwuM, equivariantCoboundary_mapCochain, hwH] at h1
    funext σ
    have h1' := congrFun h1 σ
    have h2 := congrFun hεuM σ
    simp only [Rho.gaugeCochain, pullCochain, mapCochain, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply,
      MulOpposite.smul_eq_mul_unop, unop_op, map_mul] at h1' h2 ⊢
    rw [mul_sub, h1', ← h2, sub_eq_zero]
    simp only [F, mul_assoc]
  -- the chains
  set zA := s • singularChainPush 4 e zP with hzAdef
  have hzA : zA ∈ singularChainsIn Y (Set.range e) 4 := Submodule.smul_mem _ _
    (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y => Set.mem_range_self y) _)
  have hbA : singularChainBoundary Y 4 zA = s • singularChainPush 3 g zM := by
    rw [hzAdef, map_zsmul, singularChainBoundary_singularChainPush, ← hzM, hg,
      singularChainPush_comp]
  have hz' : LTwo.IsLocallyGenerating (zA + zB) := isLocallyGenerating_of_eq_add hz w hzw
  have hdA : singularChainBoundary Y 4 zA ∈ singularChainsIn Y (Set.range e ∩ B) 3 := by
    rw [hbA, hS]
    exact Submodule.smul_mem _ _
      (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y => Set.mem_range_self y) _)
  have hbB : singularChainBoundary Y 4 zB = -singularChainBoundary Y 4 zA := by
    have h := hz'.1
    rw [map_add, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdB : singularChainBoundary Y 4 zB ∈ singularChainsIn Y (Set.range e ∩ B) 3 := by
    rw [hbB]
    exact (singularChainsIn Y (Set.range e ∩ B) 3).neg_mem hdA
  have hpair : Matrix.of (fun k l => equivariantPairing a (zA + zB) (C k) (C l)) =
      Matrix.of (fun k l => equivariantPairing a z (C k) (C l)) := by
    ext k l
    have h0 : ∀ m, equivariantCoboundary a (C m) ∈ vanishingCochains Set.univ 3 := fun m => by
      rw [(hC m).elim (·.2) (·.2)]
      exact (relativeCochains ℤ Y (MonoidAlgebra ℂ Γ) Set.univ 3).zero_mem
    have h5 : cupValue a 2 2 4 (singularChainBoundary Y 5 w) (C k) (C l) = 0 :=
      cupValue_boundary_eq_zero (P := Set.univ) (p := 2) (q := 2) ha
        ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial) (h0 k) (h0 l)
    simp only [Matrix.of_apply, equivariantPairing_eq_cupValue, hzw, cupValue_chain_add, h5,
      add_zero]
  rw [← hpair] at hAG hGA
  -- the linking number, with the sign
  set c := cupValue aH 1 2 3 zM wH εH with hcdef
  have hcA : cupValue a 1 2 3 (singularChainBoundary Y 4 zA) wY εY = F (s • c) := by
    rw [hbA, map_zsmul F, cupValue_apply, map_zsmul, ← cupValue_apply]
    refine congrArg (s • ·) ((cupValue_map g 1 2 zM wY εY).trans ?_)
    rw [← Rho.cupValue_gaugeCochain uM 1 2 zM rfl, hu, hwuM, hεuM, cupValue_mapCochain]
  have hcB : cupValue a 1 2 3 (singularChainBoundary Y 4 zB) wY εY = F (-(s • c)) := by
    rw [hbB, map_neg F, ← hcA, cupValue_apply, cupValue_apply, map_neg]
  have hsu : ∀ r : MonoidAlgebra ℂ H, r ∣ s • c → r ∣ c := fun r hr => by
    have h : c = single 1 ((s : ℂ)⁻¹) * (s • c) := by
      rw [mul_smul_comm, ← smul_mul_assoc, MonoidAlgebra.smul_single, zsmul_eq_mul,
        mul_inv_cancel₀ (Int.cast_ne_zero.2 hs), ← one_def, one_mul]
    rw [h]
    exact hr.mul_left _
  -- the three inputs of the step
  have hA := fun (u : singularCochain Y (MonoidAlgebra ℂ Γ) 2) (r : MonoidAlgebra ℂ Γ) =>
    exists_eq_mul_of_extension_left ha hfolner hj hden hzA hzB hdA hdB hC hAG hGA hdep hf cA he
      rfl huP hq hq' hqq hqbar hqbar' hp (fun h => hqc (hsu q h)) (fun h => hqc' (hsu q' h))
      (εP := εP) (by rw [hεuP, sub_self]; exact (relativeCochains ℤ P _ _ _).zero_mem) hw hcA u r
  have hB := fun (u : singularCochain Y (MonoidAlgebra ℂ Γ) 2) (y : MonoidAlgebra ℂ Γ) =>
    not_extension_right ha hfolner hj hden hzA hzB hdA hdB hC hAG hGA hdep hf cB
      (mul_ne_zero hq.ne_zero hq'.ne_zero) (by rw [adjointElement_mapDomainRingHom, hp])
      (fun h => hqc (hsu q ((dvd_mul_right q q').trans (dvd_neg.1 h)))) hw hcB u y
  have hgenY : ∀ v : singularCochain Y (MonoidAlgebra ℂ Γ) 2,
      equivariantCoboundary a v ∈ vanishingCochains (Set.range e ∩ B) 3 →
        ∃ (r : MonoidAlgebra ℂ Γ) (b : singularCochain Y (MonoidAlgebra ℂ Γ) 1),
          v - op r • εY - equivariantCoboundary a b ∈
            vanishingCochains (Set.range e ∩ B) 2 := by
    intro v hv
    have hv0 : pullCochain g (equivariantCoboundary a v) = 0 :=
      (mem_vanishingCochains_iff_pullCochain hgi).1 (hg ▸ hS ▸ hv)
    obtain ⟨r, b, hrb⟩ := exists_generation_induced hM haH hf hgen
      (Rho.gaugeCochain uM (pullCochain g v))
      (by rw [← hδ, hv0]; exact funext fun σ => mul_zero _)
    obtain ⟨bY, hbY⟩ := exists_pullCochain_eq (A := MonoidAlgebra ℂ Γ) hgi
      (Rho.gaugeCochain (fun y => (uM y)⁻¹) b)
    have hb : Rho.gaugeCochain uM (pullCochain g bY) = b := by
      rw [hbY]
      funext σ
      simp [Rho.gaugeCochain, ← mul_assoc, single_mul_single, ← one_def]
    refine ⟨r, bY, mem_vanishingCochains_of_pullCochain hgi hsub
      (eq_zero_of_gaugeCochain_eq_zero uM (funext fun σ => ?_))⟩
    have h1 := congrFun (hδ bY) σ
    have h2 := congrFun hεuM σ
    have h3 := congrFun hrb σ
    rw [hb] at h1
    simp only [Rho.gaugeCochain, pullCochain, mapCochain, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, MulOpposite.smul_eq_mul_unop, unop_op] at h1 h2 h3 ⊢
    rw [mul_sub, mul_sub, h1, ← mul_assoc, h2, h3]
    abel
  have hdualY := dual_induced hf g uM hu hεuM γ hdual
  refine notMem_rationalDerivedSeries_of_separated cA ha hker hφ hzA hzB hε
    (g₀ := (single (uM x) 1 * F rH) * single 1 (s : ℂ)) ?_
    (fun θ hθ h => exists_coboundary_eq_of_cup_mem_four hY hz' ha hθ h) hgenY hA hB
  have hsmul : ∀ r : MonoidAlgebra ℂ Γ, r * single 1 (s : ℂ) = s • r := fun r => by
    rw [show single (1 : Γ) (s : ℂ) = s • (1 : MonoidAlgebra ℂ Γ) by
      rw [one_def, MonoidAlgebra.smul_single, zsmul_eq_mul, mul_one], mul_smul_comm, mul_one]
  have h := mul_right_mem_boundaryFunctionals hdualY (single 1 (s : ℂ))
  convert h using 1
  funext ψ
  simp only [Pi.sub_apply, hbA, cupValue_apply, map_zsmul, hsmul, smul_sub,
    mul_smul_comm]
  rfl

end FarTopology.Rank

end
