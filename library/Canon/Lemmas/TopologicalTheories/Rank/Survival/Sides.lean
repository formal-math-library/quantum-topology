/-
What extends over the two sides of the boundary of a piece.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Torsion
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Fractions
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Isotropic

/-!
# Extensions over the two sides

Let the classes supported off one side of `S = A ∩ B` have an invertible intersection matrix and
let any further cocycle of the closed space depend on them.  If the system on `A` is cyclic, only
multiples `ε (p y)` of the linking class extend over `A`; and for any system no `ε (1 + p y)`
extends over `B`, as the linking number is prime to `p`.

## Main results

* `FarTopology.Rank.exists_eq_mul_of_extension_left`: over `A` only multiples of `p`.
* `FarTopology.Rank.not_extension_right`: nothing `≡ 1` modulo `p` over `B`.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite MonoidAlgebra
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {A B : Set X} {zA zB : singularChain X 4}

/-- A cochain that is `ε α` on `S`, where `ε p²` is exact, has a nonzero multiple exact there. -/
theorem exists_smul_exact {K : Type*} [DivisionRing K] {j : MonoidAlgebra ℂ Γ →+* K}
    [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hG : HasFolnerSets Γ) (hj : Function.Injective j)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, j d * x = j r) {S : Set X} {p α : MonoidAlgebra ℂ Γ}
    (hp : p ≠ 0) {ε u : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w - op (p * p) • ε ∈ vanishingCochains S 2)
    (hu : u - op α • ε ∈ vanishingCochains S 2) :
    ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧ ∃ w₀,
      op s • u - equivariantCoboundary a w₀ ∈ vanishingCochains S 2 := by
  have hjp : j p ≠ 0 := (map_ne_zero_iff _ hj).2 hp
  obtain ⟨s, hs, t, ht⟩ :=
    FarTopology.Rho.exists_right_denominator hG hj hden ((j p * j p)⁻¹ * j α)
  have hαs : α * s = p * p * t := hj <| by
    rw [map_mul, map_mul, map_mul, ← ht, mul_assoc _ (j α),
      mul_inv_cancel_left₀ (mul_ne_zero hjp hjp)]
  refine ⟨s, hs, op t • w, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  have h1 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hw σ hσ)
  have h2 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hu σ hσ)
  rw [← twistedCoboundary_apply, map_smul, twistedCoboundary_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, h1,
    h2]
  simp only [mul_assoc, hαs, sub_self]

variable {N : ℕ} {C : Fin N → singularCochain X (MonoidAlgebra ℂ Γ) 2}
  {G : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ)} {H : Type} [CommGroup H] {f : H →* Γ}
  {K : Type} [DivisionRing K] {j : MonoidAlgebra ℂ Γ →+* K}

section

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (ha : IsGroupCocycle a) (hfolner : HasFolnerSets Γ)
  (hj : Function.Injective j) (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, j d * x = j r)
  (hzA : zA ∈ singularChainsIn X A 4) (hzB : zB ∈ singularChainsIn X B 4)
  (hdA : singularChainBoundary X 4 zA ∈ singularChainsIn X (A ∩ B) 3)
  (hdB : singularChainBoundary X 4 zB ∈ singularChainsIn X (A ∩ B) 3)
  (hC : ∀ i, C i ∈ equivariantCocycles a A ∨ C i ∈ equivariantCocycles a B)
  (hAG : Matrix.of (fun i j => equivariantPairing a (zA + zB) (C i) (C j)) * G = 1)
  (hGA : G * Matrix.of (fun i j => equivariantPairing a (zA + zB) (C i) (C j)) = 1)
  (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2,
    (∀ i, equivariantCoboundary a (φ i) = 0) →
      ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
        ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i)
  (hf : Function.Injective f)
include ha hfolner hj hden hzA hzB hdA hdB hC hAG hGA hdep hf

/-- **Over `B` nothing congruent to one modulo `p` extends.** -/
theorem not_extension_right (c : Collapse B A) {p cH : MonoidAlgebra ℂ H} (hp0 : p ≠ 0)
    (hp : adjointElement (mapDomainRingHom ℂ f p) = mapDomainRingHom ℂ f p) (hpc : ¬ p ∣ cH)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w -
      op (mapDomainRingHom ℂ f p * mapDomainRingHom ℂ f p) • ε ∈ vanishingCochains (A ∩ B) 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 zB) w ε = mapDomainRingHom ℂ f cH)
    (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (y : MonoidAlgebra ℂ Γ)
    (hu : equivariantCoboundary a u ∈ vanishingCochains B 3) :
    u - op (1 + mapDomainRingHom ℂ f p * y) • ε ∉ vanishingCochains (A ∩ B) 2 := fun huS => by
  set pΓ := mapDomainRingHom ℂ f p with hpΓ
  have hne : pΓ ≠ 0 := fun h => hp0 (by
    simpa [comapDomain_mapDomain hf, hpΓ] using congrArg (comapDomain f hf) h)
  have hinv : zA + zB = zB + zA := add_comm _ _
  obtain ⟨s₀, hs₀, w₀, hw₀⟩ := exists_smul_exact hfolner hj hden hne hw huS
  rw [Set.inter_comm] at hdA hdB hw hw₀ huS
  obtain ⟨u', hu', hd, s, hs, v, hv⟩ := exists_torsion_of_restriction c ha hzB hzA hdB hdA C
    (fun i => (hC i).symm) G (by rw [← hinv]; exact hAG) (by rw [← hinv]; exact hGA) hdep hu hs₀ hw₀
  have hu'S : u' - op (1 + pΓ * y) • ε ∈ vanishingCochains (B ∩ A) 2 := by
    have := (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) (B ∩ A) 2).add_mem hd huS
    rwa [sub_add_sub_cancel] at this
  have hpc' : pΓ * mapDomainRingHom ℂ f cH = mapDomainRingHom ℂ f cH * pΓ := by
    rw [hpΓ, ← map_mul, mul_comm, map_mul]
  have hI := map_cupValue_self_of_subset ha hzB hdB hj hne hp hpc' hw hc hu' hu'S hs hv
  set I := cupValue a 2 2 4 zB u' u'
  set cΓ := mapDomainRingHom ℂ f cH
  have hjp : j pΓ ≠ 0 := (map_ne_zero_iff _ hj).2 hne
  have hcenter : j pΓ * (j cΓ * (j pΓ * j pΓ)⁻¹ * j pΓ) = j cΓ := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hpc', map_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right₀ hjp, mul_assoc, inv_mul_cancel₀ hjp, mul_one]
  have key : pΓ * I * pΓ = (1 + pΓ * adjointElement y) * cΓ * (1 + y * pΓ) := hj <| by
    have hl : pΓ * adjointElement (1 + pΓ * y) = (1 + pΓ * adjointElement y) * pΓ := by
      rw [adjointElement_add, adjointElement_one, adjointElement_mul, hp]
      noncomm_ring
    have hr : (1 + pΓ * y) * pΓ = pΓ * (1 + y * pΓ) := by noncomm_ring
    calc j (pΓ * I * pΓ)
        = j (pΓ * adjointElement (1 + pΓ * y)) * (j cΓ * (j pΓ * j pΓ)⁻¹) *
            j ((1 + pΓ * y) * pΓ) := by
          simp only [map_mul, hI, mul_assoc]
      _ = j (1 + pΓ * adjointElement y) * (j pΓ * (j cΓ * (j pΓ * j pΓ)⁻¹ * j pΓ)) *
            j (1 + y * pΓ) := by
          rw [hl, hr]
          simp only [map_mul, mul_assoc]
      _ = j ((1 + pΓ * adjointElement y) * cΓ * (1 + y * pΓ)) := by
          rw [hcenter, map_mul, map_mul]
  refine mapDomain_ne_add hf (fun q => Commute.all p q) hpc
    (I * pΓ - adjointElement y * cΓ - adjointElement y * cΓ * y * pΓ) (-(cΓ * y)) ?_
  show pΓ * _ + -(cΓ * y) * pΓ = cΓ
  rw [mul_sub, mul_sub, ← mul_assoc pΓ I pΓ, key]
  noncomm_ring

/-- **Over a side with cyclic system only multiples of `p` extend.** -/
theorem exists_eq_mul_of_extension_left [NoZeroDivisors (MonoidAlgebra ℂ H)] (c : Collapse A B)
    {P : Type} [TopologicalSpace P] {e : C(P, X)} (he : Topology.IsEmbedding e)
    (hrange : Set.range e = A) {aP : singularCochain P H 1} {uP : P → Γ}
    (huP : Twisted.gauge uP (pullCochain e a) = fun σ => f (aP σ)) {q q' cH : MonoidAlgebra ℂ H}
    (hq : Prime q) (hq' : Prime q') (hqq : ¬ q' ∣ q) (hqbar : q ∣ adjointElement q)
    (hqbar' : q' ∣ adjointElement q') (hp : adjointElement (q * q') = q * q') (hqc : ¬ q ∣ cH)
    (hqc' : ¬ q' ∣ cH) {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    {εP : singularCochain P (MonoidAlgebra ℂ H) 2}
    (hεP : Rho.gaugeCochain uP (pullCochain e ε) - mapCochain f εP ∈
      vanishingCochains (e ⁻¹' (A ∩ B)) 2)
    {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w -
      op (mapDomainRingHom ℂ f (q * q') * mapDomainRingHom ℂ f (q * q')) • ε ∈
        vanishingCochains (A ∩ B) 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 zA) w ε = mapDomainRingHom ℂ f cH)
    (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (r : MonoidAlgebra ℂ Γ)
    (hu : equivariantCoboundary a u ∈ vanishingCochains A 3)
    (huS : u - op r • ε ∈ vanishingCochains (A ∩ B) 2) :
    ∃ y, r = mapDomainRingHom ℂ f (q * q') * y := by
  set F := mapDomainRingHom ℂ f
  have hF : ∀ x, comapDomain f hf (F x) = x := fun x => comapDomain_mapDomain hf x
  refine exists_eq_mul_of_forall_dvd hf r fun g => ?_
  set α := comapDomain f hf (r * single g⁻¹ 1)
  -- the coordinate of `u`, read back in the trivialisation of `X`
  set ug := cosetCoordinate hf g (Rho.gaugeCochain uP (pullCochain e u))
  have hug : equivariantCoboundary aP ug = 0 := by
    refine equivariantCoboundary_cosetCoordinate hf g _ ?_
    rw [← huP, Rho.equivariantCoboundary_gaugeCochain, equivariantCoboundary_pullCochain,
      (mem_vanishingCochains_iff_pullCochain he).1 (by rwa [hrange])]
    exact funext fun σ => mul_zero _
  set ρ : singularCochain P (MonoidAlgebra ℂ Γ) 2 :=
    Rho.gaugeCochain (fun x => (uP x)⁻¹) (mapCochain f ug)
  have hρg : Rho.gaugeCochain uP ρ = mapCochain f ug := funext fun σ => by
    simp [ρ, Rho.gaugeCochain, ← mul_assoc, single_mul_single, ← one_def]
  obtain ⟨ũ, hũ⟩ := exists_pullCochain_eq (A := MonoidAlgebra ℂ Γ) he ρ
  have hũA : equivariantCoboundary a ũ ∈ vanishingCochains A 3 := by
    rw [← hrange, mem_vanishingCochains_iff_pullCochain he, ← equivariantCoboundary_pullCochain,
      hũ]
    funext σ
    have h := congrFun (Rho.equivariantCoboundary_gaugeCochain (a := pullCochain e a) uP ρ) σ
    rw [huP, hρg, equivariantCoboundary_mapCochain, hug] at h
    have h' := congrArg
      (fun x => single (uP (SingularSimplex.toMap σ (stdSimplex.vertex 0))) (1 : ℂ) * x) h
    simpa [Rho.gaugeCochain, mapCochain, ← mul_assoc, single_mul_single, ← one_def] using h'.symm
  have hũS : ũ - op (F α) • ε ∈ vanishingCochains (A ∩ B) 2 := by
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    obtain ⟨τ, rfl⟩ := exists_map_simplex he fun s => hrange.ge (hσ s).1
    have h1 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 huS _ hσ)
    have h2 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hεP τ hσ)
    have h3 : ug τ = εP τ * α := by
      have h4 : Rho.gaugeCochain uP (pullCochain e u) τ = F (εP τ) * r := by
        rw [show F (εP τ) = _ from h2.symm]
        simp only [Rho.gaugeCochain, pullCochain]
        rw [h1]
        simp [mul_assoc]
      show comapDomain f hf (Rho.gaugeCochain uP (pullCochain e u) τ * single g⁻¹ 1) = _
      rw [h4, mul_assoc]
      exact comapDomain_mapDomain_mul hf _ _
    have h5 : ρ τ = ε ((TopCat.toSSet.map (TopCat.ofHom e)).app (Opposite.op ⦋2⦌) τ) * F α := by
      show single _ 1 * F (ug τ) = _
      rw [h3, map_mul, show F (εP τ) = _ from h2.symm]
      simp [Rho.gaugeCochain, pullCochain, ← mul_assoc, single_mul_single, ← one_def]
    simpa [sub_eq_zero] using (congrFun hũ τ).trans h5
  have hp0 : F (q * q') ≠ 0 := fun h => mul_ne_zero hq.ne_zero hq'.ne_zero (by
    rw [← hF (q * q'), h, comapDomain_zero])
  obtain ⟨s₀, hs₀, w₀, hw₀⟩ := exists_smul_exact hfolner hj hden hp0 hw hũS
  obtain ⟨u', hu', hd, s, hs, v, hv⟩ :=
    exists_torsion_of_restriction c ha hzA hzB hdA hdB C hC G hAG hGA hdep hũA hs₀ hw₀
  have hu'S : u' - op (F α) • ε ∈ vanishingCochains (A ∩ B) 2 := by
    have := (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) (A ∩ B) 2).add_mem hd hũS
    rwa [sub_add_sub_cancel] at this
  have hI := map_cupValue_self_of_subset ha hzA hdA hj hp0
    (by rw [adjointElement_mapDomainRingHom, hp]) (by rw [← map_mul, mul_comm, map_mul]) hw hc
    hu' hu'S hs hv
  set I := cupValue a 2 2 4 zA u' u'
  have hkey : F (adjointElement α * cH * α) = F (q * q' * (q * q')) * I := hj <| by
    have hcm : Commute (F (q * q' * (q * q'))) (F (adjointElement α * cH)) :=
      (Commute.all _ _).map F
    rw [map_mul j (F (q * q' * (q * q'))), hI, adjointElement_mapDomainRingHom,
      ← map_mul j (F (adjointElement α)), ← map_mul F (adjointElement α), ← map_mul j (F (q * q')),
      ← map_mul F (q * q'), ← mul_assoc, ← mul_assoc, (hcm.map j).eq,
      mul_inv_cancel_right₀ ((map_ne_zero_iff _ hj).2 (by rw [map_mul]; exact mul_ne_zero hp0 hp0)),
      ← map_mul, ← map_mul]
  have h : q * q' * (q * q') ∣ adjointElement α * cH * α := ⟨comapDomain f hf I, by
    have := congrArg (comapDomain f hf) hkey
    rwa [hF, show F (q * q' * (q * q')) = mapDomain f (q * q' * (q * q')) from rfl,
      comapDomain_mapDomain_mul hf] at this⟩
  obtain ⟨x, hx⟩ := dvd_of_prime_of_dvd_adjointElement_mul hq hqbar hqc
    ((dvd_mul_right q q').mul_right _ |>.trans h)
  have hα : q' ∣ α := dvd_of_prime_of_dvd_adjointElement_mul hq' hqbar' hqc'
    ((dvd_mul_left q' q).mul_right _ |>.trans h)
  rw [hx] at hα ⊢
  exact mul_dvd_mul_left q ((hq'.dvd_or_dvd hα).resolve_left hqq)

end

end FarTopology.Rank

end
