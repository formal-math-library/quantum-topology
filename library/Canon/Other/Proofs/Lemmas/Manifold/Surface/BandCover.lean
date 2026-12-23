import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup

/-!
# The lifts of a band to coverings

A band lifts to a simply connected covering, where the homeomorphisms over the base that keep the
lift translate its first variable by integers. In the covering of a subgroup of them the lift
closes up to a band as soon as some translation lies in the subgroup.

## Main results

* `Canon.IsAnnularBand.exists_int_of_lift_eq`: lifts that meet differ by a translation.
* `Canon.IsAnnularBand.zpow_deck_smul`
* `Canon.IsAnnularBand.exists_int_periodic`: the least translation of a subgroup.
* `Canon.IsAnnularBand.isAnnularBand_quotient`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon.IsAnnularBand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M} {E : Type*} [TopologicalSpace E] {p : E → M}

/-- The lift of a band is open. -/
theorem isOpenMap_lift (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p) (B : C(ℝ × ℝ, E))
    (hB : ∀ q, p (B q) = e q) : IsOpenMap B :=
  (IsLocalHomeomorph.of_comp (g := p) (f := B)
    (by rw [show p ∘ B = e from funext hB]; exact he.isLocalDiffeomorph.isLocalHomeomorph)
    hp.isLocalHomeomorph B.continuous).isOpenMap

/-- Two lifts of a band that meet differ by a translation of the first variable. -/
theorem exists_int_of_lift_eq (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p)
    (B B' : C(ℝ × ℝ, E)) (hB : ∀ q, p (B q) = e q) (hB' : ∀ q, p (B' q) = e q) {a b : ℝ × ℝ}
    (h : B a = B' b) :
    ∃ n : ℤ, b = a + ((n : ℝ), 0) ∧ ∀ q, B q = B' (q + ((n : ℝ), 0)) := by
  obtain ⟨h2, n, h1⟩ := he.injective_mod a b (by rw [← hB a, ← hB' b, h])
  have hb : b = a + ((n : ℝ), 0) := Prod.ext h1 (by simp [h2])
  refine ⟨n, hb, congrFun (hp.eq_of_comp_eq B.continuous
    (B'.continuous.comp (continuous_id.add continuous_const)) (funext fun q => ?_) a ?_)⟩
  · show p (B q) = p (B' (q + ((n : ℝ), 0)))
    rw [hB, hB']
    exact ((congrArg e (Prod.ext rfl (add_zero q.2) : q + ((n : ℝ), 0) = (q.1 + n, q.2))).trans
      (he.apply_add_int q.1 q.2 n)).symm
  · show B a = B' (a + ((n : ℝ), 0))
    rw [← hb, h]

/-- A homeomorphism over the base that takes a point of a lift into it translates the lift. -/
theorem exists_int_of_smul_lift (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p)
    (B : C(ℝ × ℝ, E)) (hB : ∀ q, p (B q) = e q) {δ : deckTransformations p} {a b : ℝ × ℝ}
    (h : δ • B a = B b) :
    ∃ n : ℤ, b = a + ((n : ℝ), 0) ∧ ∀ q, δ • B q = B (q + ((n : ℝ), 0)) :=
  he.exists_int_of_lift_eq hp ⟨fun q => δ • B q, δ.1.continuous.comp B.continuous⟩ B
    (fun q => (δ.2 _).trans (hB q)) hB h

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- Some homeomorphism over the base translates a lift by one. -/
theorem exists_deck (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p) (B : C(ℝ × ℝ, E))
    (hB : ∀ q, p (B q) = e q) :
    ∃ δ : deckTransformations p, ∀ q, δ • B q = B (q + (1, 0)) := by
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp
    (e₁ := B (1, 0)) (e₂ := B (0, 0)) (by rw [hB, hB]; simpa using he.periodic 0 0)
  obtain ⟨n, hn, hall⟩ := he.exists_int_of_smul_lift hp B hB hδ
  have h1 : (n : ℝ) = 1 := by simpa using (congrArg Prod.fst hn).symm
  exact ⟨δ, fun q => by rw [hall, h1]⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- The powers of the unit translation translate by their exponents. -/
theorem zpow_deck_smul (B : C(ℝ × ℝ, E)) {δ : deckTransformations p}
    (hδ : ∀ q, δ • B q = B (q + (1, 0))) (n : ℤ) (q : ℝ × ℝ) :
    δ ^ n • B q = B (q + ((n : ℝ), 0)) := by
  induction n using Int.induction_on generalizing q with
  | zero => simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  | succ m ih =>
    rw [zpow_add_one, mul_smul, hδ, ih]
    push_cast
    congr 1
    ext <;> simp [add_comm, add_left_comm]
  | pred m ih =>
    rw [zpow_sub_one, mul_smul, show δ⁻¹ • B q = B (q - (1, 0)) by
      rw [inv_smul_eq_iff, hδ, sub_add_cancel], ih]
    push_cast
    congr 1
    ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm]

/-- The lift of an essential band on an oriented surface is injective: the class of its core has
infinite order. -/
theorem injective_lift {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {p : E → M}
    {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p) (hs : Surjective p)
    (hprim : ∀ (n : ℤ), FundamentalGroup.fromPath (.mk he.coreLoop) ^ n =
      FundamentalGroup.fromPath (.mk he.coreLoop) → n.natAbs = 1)
    (B : C(ℝ × ℝ, E)) (hB : ∀ q, p (B q) = e q) : Injective B := by
  intro a b h
  obtain ⟨δ, hδ⟩ := he.exists_deck hp B hB
  obtain ⟨n, hn, hall⟩ := he.exists_int_of_smul_lift hp B hB (δ := 1) (a := a) (b := b)
    (by rw [one_smul, h])
  obtain rfl : n = 0 := by
    have hq := isQuotientCoveringMap_deckTransformations hp hs
    have hfree : δ ^ n = 1 := hq.isCancelSMul.right_cancel _ _ (B (0, 0)) (by
      rw [zpow_deck_smul B hδ, ← hall, one_smul])
    set Φ := hq.fundamentalGroupToMulOpposite (x := e (0, 0)) ⟨B (0, 0), hB _⟩
    have hΦ : Φ (FundamentalGroup.fromPath (.mk he.coreLoop)) = MulOpposite.op δ := by
      rw [show Φ = hq.fundamentalGroupToMulOpposite (x := e (0, 0)) ⟨B (0, 0), hB _⟩ from rfl,
        hq.fundamentalGroupToMulOpposite_apply_eq_Iff]
      show δ • B (0, 0) = hp.liftPath he.coreLoop.toContinuousMap (B (0, 0)) _ 1
      let Γ : C(I, E) := B.comp ⟨fun t : I => ((t : ℝ), (0 : ℝ)), by fun_prop⟩
      have hΓ : p ∘ Γ = he.coreLoop.toContinuousMap := funext fun t => hB ((t : ℝ), 0)
      have h0 : he.coreLoop.toContinuousMap 0 = p (B (0, 0)) := (hB (0, 0)).symm
      rw [← (hp.eq_liftPath_iff' h0).2 ⟨hΓ, by simp [Γ]⟩, hδ]
      simp [Γ]
    have key : ∀ m : ℤ, m.natAbs = 0 → (1 - n + m).natAbs = 1 := fun m hm => by
      obtain rfl : m = 0 := Int.natAbs_eq_zero.1 hm
      refine hprim _ (hq.fundamentalGroupToMulOpposite_injective ⟨B (0, 0), hB _⟩ ?_)
      show Φ (_ ^ (1 - n + 0)) = Φ _
      rw [map_zpow, hΦ, ← MulOpposite.op_zpow, add_zero, sub_eq_add_neg, zpow_add, zpow_one,
        zpow_neg, hfree, inv_one, mul_one]
    have key' : (1 + n).natAbs = 1 := hprim _ (hq.fundamentalGroupToMulOpposite_injective
      ⟨B (0, 0), hB _⟩ (by
        show Φ (_ ^ (1 + n)) = Φ _
        rw [map_zpow, hΦ, ← MulOpposite.op_zpow, zpow_add, zpow_one, hfree, mul_one]))
    have := key 0 rfl
    omega
  simpa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using hn.symm

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- A subgroup that contains a translation contains a least one. -/
theorem exists_int_periodic {δ : deckTransformations p} (H : Subgroup (deckTransformations p))
    {n : ℤ} (hn : n ≠ 0) (hnH : δ ^ n ∈ H) :
    ∃ k : ℤ, 0 < k ∧ δ ^ k ∈ H ∧ ∀ m : ℤ, δ ^ m ∈ H → k ∣ m := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ δ ^ (k : ℤ) ∈ H := ⟨n.natAbs, Int.natAbs_pos.2 hn, by
    rcases Int.natAbs_eq n with h | h
    · rwa [← h]
    · rw [show (n.natAbs : ℤ) = -n by omega, zpow_neg]; exact inv_mem hnH⟩
  obtain ⟨hk0, hk⟩ := Nat.find_spec hex
  set k := Nat.find hex
  refine ⟨k, by exact_mod_cast hk0, hk, fun m hm => ?_⟩
  have hmod : δ ^ (m % (k : ℤ)) ∈ H := by
    rw [Int.emod_def, sub_eq_add_neg, zpow_add, zpow_neg, zpow_mul]
    exact mul_mem hm (inv_mem (zpow_mem hk _))
  by_contra hdvd
  have h0 := Int.emod_nonneg m (b := (k : ℤ)) (by omega)
  have h1 := Int.emod_lt_of_pos m (b := (k : ℤ)) (by omega)
  have hne : m % (k : ℤ) ≠ 0 := fun h => hdvd (Int.dvd_of_emod_eq_zero h)
  refine Nat.find_min hex (m := (m % (k : ℤ)).toNat) (by omega) ⟨by omega, ?_⟩
  rwa [Int.toNat_of_nonneg h0]

omit [LocallyPathConnectedSpace E] in
/-- In the covering of a subgroup the lift closes up to a band whose period is the least
translation of the subgroup. -/
theorem isAnnularBand_quotient {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] [IsManifold (𝓡 2) ∞ M]
    (he : IsAnnularBand (𝓡 2) e) (hp : IsCoveringMap p) (B : C(ℝ × ℝ, E))
    (hB : ∀ q, p (B q) = e q) {δ : deckTransformations p}
    (hδ : ∀ q, δ • B q = B (q + (1, 0))) {H : Subgroup (deckTransformations p)} {q : E → Y}
    (hqc : Continuous q) (hq : ∀ a b, q a = q b ↔ ∃ g ∈ H, g • a = b) {π : Y → M}
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hπq : ∀ a, π (q a) = p a) {k : ℤ} (hk : 0 < k)
    (hkH : δ ^ k ∈ H) (hkmin : ∀ m : ℤ, δ ^ m ∈ H → k ∣ m) :
    IsAnnularBand (𝓡 2) fun x : ℝ × ℝ => q (B ((k : ℝ) * x.1, x.2)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set G : ℝ × ℝ → ℝ × ℝ := fun x => ((k : ℝ) * x.1, x.2)
  have hG : ContDiff ℝ ∞ G := (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  set f : ℝ × ℝ → Y := fun x => q (B (G x))
  have hcomp : π ∘ f = e ∘ G := funext fun x => (hπq _).trans (hB _)
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f := fun x => by
    have hloc := hπ (f x)
    have hc : Continuous f := hqc.comp (B.continuous.comp hG.continuous)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun y => hloc.localInverse (e (G y))) x := by
      refine (hloc.localInverse.contMDiffOn_toFun.contMDiffAt
        (hloc.localInverse.open_source.mem_nhds ?_)).comp x
          ((he.contMDiff.comp hG.contMDiff) x)
      rw [show e (G x) = π (f x) from (congrFun hcomp x).symm]
      exact hloc.localInverse_mem_source
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually hloc.localInverse_eventuallyEq_left] with y hy
    rw [show e (G y) = π (f y) from (congrFun hcomp y).symm]
    exact hy.symm
  refine ⟨hf, fun x s => ?_, fun a b h => ?_, fun x => ?_⟩
  · refine ((hq _ _).2 ⟨δ ^ k, hkH, ?_⟩).symm
    rw [zpow_deck_smul B hδ]
    refine congrArg B (Prod.ext ?_ (add_zero s))
    show (k : ℝ) * x + k = (k : ℝ) * (x + 1)
    ring
  · obtain ⟨g, hgH, hg⟩ := (hq _ _).1 h
    obtain ⟨n, hn, hall⟩ := he.exists_int_of_smul_lift hp B hB hg
    have hgn : g = δ ^ n := Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq
      g.1.continuous (δ ^ n).1.continuous (funext fun y => (g.2 y).trans ((δ ^ n).2 y).symm)
      (B (0, 0)) ((hall _).trans (zpow_deck_smul B hδ n _).symm))))
    obtain ⟨j, rfl⟩ := hkmin n (hgn ▸ hgH)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    simp only [G, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_mul] at h1 h2
    exact ⟨h2.symm, j, mul_left_cancel₀ hkR (by linarith)⟩
  · have hd : HasFDerivAt G (((k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      (hasFDerivAt_fst.const_mul _).prodMk hasFDerivAt_snd
    have hc1 := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) x (g := e) (f := G)
      (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    have hc2 := mfderiv_comp (I' := 𝓡 2) x (g := π) (f := f)
      (hπ.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [hcomp, hc1, mfderiv_eq_fderiv, hd.fderiv] at hc2
    have hGb : Bijective (((k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      bijective_iff_has_inverse.2 ⟨fun y => ((k : ℝ)⁻¹ * y.1, y.2), fun y => by simp [hkR],
        fun y => by simp [hkR]⟩
    have hπb := ((hπ (f x)).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hall := (he.bijective_mfderiv (G x)).comp hGb
    have hpt := fun v => DFunLike.congr_fun hc2 v
    refine (Bijective.of_comp_iff' hπb _).1 ⟨fun v w h => hall.1 ?_, fun y => ?_⟩
    · exact (hpt v).trans (h.trans (hpt w).symm)
    · obtain ⟨v, hv⟩ := hall.2 y
      exact ⟨v, (hpt v).symm.trans hv⟩

end Canon.IsAnnularBand

end
