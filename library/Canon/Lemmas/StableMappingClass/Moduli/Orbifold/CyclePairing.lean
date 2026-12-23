/-
The pairing of cochains with compactly supported cocycles given by a cycle.
-/
import Canon.Lemmas.Duality.ConnectingSquare
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CycleChains

/-!
# The cup pairing of a cycle on the open subsets of a space

Let `z` be an `n`-cycle of a Hausdorff space `X` and `W` an open subset.  A cocycle `ψ` on `W`
and a cocycle `φ` with compact support in `W`, of complementary degrees, have the number
`⟨ψ ⌣ φ, c⟩`, where `c` is any chain in `W` representing `z` relative to the complement of a
compact set off which `φ` vanishes.  This is the cup pairing of an oriented manifold with the
fundamental class replaced by a given cycle; it is used for the fundamental cycle of an orbifold.

## Main definitions

* `StableMappingClass.Moduli.cyclePairing z W ψ φ`: the pairing.

## Main results

* `StableMappingClass.Moduli.cyclePairing_eq`: it is computed by every representative.
* `StableMappingClass.Moduli.cyclePairing_sub_eq`: the connecting square.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {z : singularChain X n}

/-- A representative of the cycle `z` relative to `S` has its boundary in `S`. -/
theorem boundary_mem {S : Set X} {c : singularChain X n} (hz : singularChainBoundary X n z = 0)
    (h : HomologousRel S z c) :
    singularChainBoundary X n c ∈ singularChainsIn X S (n - 1) :=
  boundary_mem_of_homologousRel (by rw [hz]; exact Submodule.zero_mem _) h

open Classical in
/-- The **pairing of the cycle `z` on `W`**: the value of `ψ ⌣ φ` on a chain carried by `W` which
represents `z` relative to the complement of a compact subset of `W` off which `φ` vanishes, and
`0` if there is none.  It is meant for `W` open and cocycles of complementary degrees; the value
then does not depend on the choices (`cyclePairing_eq`). -/
def cyclePairing (z : singularChain X n) (W : Set X) {j q : ℕ}
    (ψ : singularCochain X ℚ j) (φ : singularCochain X ℚ q) : ℚ :=
  if h : ∃ (K : Set X) (c : singularChain X n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      c ∈ singularChainsIn X W n ∧ HomologousRel Kᶜ z c then
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) h.choose_spec.choose
  else 0

/-- A cochain with compact support in the open set `W` vanishes off a compact subset of `W` near
which the cycle has a representative in `W`. -/
theorem exists_chain_of_mem_compactSupportCochains [T2Space X]
    (hz : singularChainBoundary X n z = 0) {W : Set X} (hW : IsOpen W) {q : ℕ}
    {φ : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCochains W q) :
    ∃ (K : Set X) (c : singularChain X n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      c ∈ singularChainsIn X W n ∧ HomologousRel Kᶜ z c := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  obtain ⟨c, hc, hcK⟩ := exists_mem_homologousRel (z := z) hK.isClosed hW hKW
    (by rw [hz]; exact Submodule.zero_mem _)
  exact ⟨K, c, hK, hKW, hφK, hc, hcK⟩

/-- The value on a representative does not depend on the representative. -/
theorem linearCombination_cup_eq_of_homologousRel [T2Space X] {W K : Set X} (hW : IsOpen W)
    {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain X ℚ q} (hφ : singularCoboundary ℚ X ℚ q φ = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (hφK : IsVanishingOn φ Kᶜ) {c c' : singularChain X n}
    (hc : c ∈ singularChainsIn X W n) (hc' : c' ∈ singularChainsIn X W n)
    (h : HomologousRel Kᶜ c c') :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) c =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) c' := by
  obtain ⟨w, hw, u, hu, hwu⟩ := exists_boundary_eq_of_homologousRel hK.isClosed hW hKW hc hc' h
  have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) u = 0 :=
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j n ψ hφK).linearCombination_eq_zero
      (singularChainsIn_mono Set.inter_subset_right n hu)
  have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ)
      (singularChainBoundary X (n + 1) w) = 0 := by
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n + 1 = j + q + 1 by omega) ψ φ w
    rw [hφ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
    rw [← (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (n + 1) φ
      (mem_cocyclesOn.1 hψ)).linearCombination_eq_zero hw, ← h]
    rfl
  rw [hwu, map_sub, map_sub, h1, sub_zero, sub_eq_zero] at h2
  exact h2.symm

/-- **The pairing is well defined.**  For a cocycle `ψ` on the open set `W` and a cocycle `φ`
of the complementary degree which vanishes off the compact subset `K` of `W`, the pairing is the
value of `ψ ⌣ φ` on every chain in `W` which represents the cycle relative to the complement of
`K`. -/
theorem cyclePairing_eq [T2Space X] (hz : singularChainBoundary X n z = 0) {W K : Set X}
    (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain X ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : singularCoboundary ℚ X ℚ q φ = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (hφK : IsVanishingOn φ Kᶜ) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X W n) (hcK : HomologousRel Kᶜ z c) :
    cyclePairing z W ψ φ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) c := by
  have h : ∃ (K : Set X) (c : singularChain X n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      c ∈ singularChainsIn X W n ∧ HomologousRel Kᶜ z c := ⟨K, c, hK, hKW, hφK, hc, hcK⟩
  rw [cyclePairing, dif_pos h]
  obtain ⟨hK', hKW', hφK', hc', hcK'⟩ := h.choose_spec.choose_spec
  -- compare both with a representative near the union of the two compact sets
  obtain ⟨c'', hc'', hcK''⟩ := exists_mem_homologousRel (z := z) (hK.union hK').isClosed hW
    (Set.union_subset hKW hKW') (by rw [hz]; exact Submodule.zero_mem _)
  rw [linearCombination_cup_eq_of_homologousRel hW hjq hψ hφ hK' hKW' hφK' hc' hc''
      (hcK'.symm.trans (hcK''.mono (Set.compl_subset_compl.2 Set.subset_union_right))),
    linearCombination_cup_eq_of_homologousRel hW hjq hψ hφ hK hKW hφK hc hc''
      (hcK.symm.trans (hcK''.mono (Set.compl_subset_compl.2 Set.subset_union_left)))]

/-- On the whole of a compact space the pairing is the value of the cup product on the cycle. -/
theorem cyclePairing_univ [T2Space X] [CompactSpace X] (hz : singularChainBoundary X n z = 0)
    {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain X ℚ j}
    (hψ : ψ ∈ singularCocyclesB ℚ X ℚ j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ singularCocyclesB ℚ X ℚ q) :
    cyclePairing z Set.univ ψ φ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) z :=
  cyclePairing_eq hz isOpen_univ hjq
    (mem_cocyclesOn.2 fun σ _ => congrFun (LinearMap.mem_ker.1 hψ) σ) (LinearMap.mem_ker.1 hφ)
    isCompact_univ Set.Subset.rfl (fun _ h => absurd (Set.mem_univ _) (h (Classical.arbitrary _)))
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => Set.mem_univ _) (HomologousRel.refl _ z)

section Lemmas

variable [T2Space X] (hz : singularChainBoundary X n z = 0) {W : Set X} (hW : IsOpen W)
  {j q : ℕ} (hjq : j + q = n)

include hz hW

/-- Two cochains with compact support in `W` vanish off a common compact subset of `W`, which has
a fundamental chain carried by `W`. -/
theorem exists_chain_of_mem_compactSupportCochains₂ {q q' : ℕ}
    {φ : singularCochain X ℚ q} {φ' : singularCochain X ℚ q'}
    (hφ : φ ∈ compactSupportCochains W q) (hφ' : φ' ∈ compactSupportCochains W q') :
    ∃ (K : Set X) (c : singularChain X n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      IsVanishingOn φ' Kᶜ ∧ c ∈ singularChainsIn X W n ∧ HomologousRel Kᶜ z c := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  obtain ⟨K', hK', hKW', hφK'⟩ := hφ'
  obtain ⟨c, hc, hcK⟩ := exists_mem_homologousRel (z := z) (hK.union hK').isClosed hW
    (Set.union_subset hKW hKW') (by rw [hz]; exact Submodule.zero_mem _)
  exact ⟨K ∪ K', c, hK.union hK', Set.union_subset hKW hKW',
    hφK.mono (Set.compl_subset_compl.2 Set.subset_union_left),
    hφK'.mono (Set.compl_subset_compl.2 Set.subset_union_right), hc, hcK⟩

include hjq

/-- The cup pairing is additive in the first variable. -/
theorem cyclePairing_add_left {ψ ψ' : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    (hψ' : ψ' ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    cyclePairing z W (ψ + ψ') φ = cyclePairing z W ψ φ + cyclePairing z W ψ' φ := by
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cyclePairing_eq hz hW hjq (Submodule.add_mem _ hψ hψ') hδ hK hKW hφK hc hcK,
    cyclePairing_eq hz hW hjq hψ hδ hK hKW hφK hc hcK,
    cyclePairing_eq hz hW hjq hψ' hδ hK hKW hφK hc hcK, map_add, LinearMap.add_apply,
    linearCombination_add_cochain]

/-- The cup pairing is homogeneous in the first variable. -/
theorem cyclePairing_smul_left (r : ℚ) {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    cyclePairing z W (r • ψ) φ = r * cyclePairing z W ψ φ := by
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cyclePairing_eq hz hW hjq (Submodule.smul_mem _ r hψ) hδ hK hKW hφK hc hcK,
    cyclePairing_eq hz hW hjq hψ hδ hK hKW hφK hc hcK, map_smul, LinearMap.smul_apply,
    linearCombination_smul_cochain, smul_eq_mul]

/-- The cup pairing is compatible with subtraction in the first variable. -/
theorem cyclePairing_sub_left {ψ ψ' : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    (hψ' : ψ' ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    cyclePairing z W (ψ - ψ') φ = cyclePairing z W ψ φ - cyclePairing z W ψ' φ := by
  have h := cyclePairing_add_left hz hW hjq (Submodule.sub_mem _ hψ hψ') hψ' hφ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The cup pairing is additive in the second variable. -/
theorem cyclePairing_add_right {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ φ' : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCocycles W q)
    (hφ' : φ' ∈ compactSupportCocycles W q) :
    cyclePairing z W ψ (φ + φ') = cyclePairing z W ψ φ + cyclePairing z W ψ φ' := by
  obtain ⟨K, c, hK, hKW, hφK, hφK', hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains₂ hz hW hφ.1 hφ'.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  have hδ' := (mem_compactSupportCocycles.1 hφ').2
  rw [cyclePairing_eq hz hW hjq hψ (by rw [map_add, hδ, hδ', add_zero]) hK hKW (hφK.add hφK') hc
      hcK,
    cyclePairing_eq hz hW hjq hψ hδ hK hKW hφK hc hcK,
    cyclePairing_eq hz hW hjq hψ hδ' hK hKW hφK' hc hcK, map_add, linearCombination_add_cochain]

/-- The cup pairing is homogeneous in the second variable. -/
theorem cyclePairing_smul_right (r : ℚ) {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    cyclePairing z W ψ (r • φ) = r * cyclePairing z W ψ φ := by
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cyclePairing_eq hz hW hjq hψ (by rw [map_smul, hδ, smul_zero]) hK hKW (hφK.smul r) hc hcK,
    cyclePairing_eq hz hW hjq hψ hδ hK hKW hφK hc hcK, map_smul, linearCombination_smul_cochain,
    smul_eq_mul]

/-- **The cup pairing is a linear functional.**  For a cocycle `ψ` on `W`, there is a linear
functional on the cochains of the complementary degree whose value on every cocycle with compact
support in `W` is the cup pairing with `ψ`. -/
theorem exists_linearMap_eq_cyclePairing {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j) :
    ∃ F : singularCochain X ℚ q →ₗ[ℚ] ℚ,
      ∀ φ ∈ compactSupportCocycles W q, F φ = cyclePairing z W ψ φ := by
  let f : compactSupportCocycles W q →ₗ[ℚ] ℚ :=
    { toFun := fun φ => cyclePairing z W ψ (φ : singularCochain X ℚ q)
      map_add' := fun φ φ' => cyclePairing_add_right hz hW hjq hψ φ.2 φ'.2
      map_smul' := fun r φ => cyclePairing_smul_right hz hW hjq r hψ φ.2 }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  exact ⟨F, fun φ hφ => congrArg (fun g => g ⟨φ, hφ⟩) hF⟩

/-- The cup pairing with a coboundary on `W` vanishes. -/
theorem cyclePairing_eq_zero_of_mem_coboundariesOn {ψ : singularCochain X ℚ j}
    (hψ : ψ ∈ coboundariesOn W j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) : cyclePairing z W ψ φ = 0 := by
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cyclePairing_eq hz hW hjq (coboundariesOn_le_cocyclesOn W j hψ) hδ hK hKW hφK hc hcK]
  cases j with
  | zero =>
    exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q n φ
      (mem_coboundariesOn_zero.1 hψ)).linearCombination_eq_zero hc
  | succ i =>
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hψ
    have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n
        (ψ - singularCoboundary ℚ X ℚ i β) φ) c = 0 :=
      (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q n φ hβ).linearCombination_eq_zero hc
    have h2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n = i + q + 1 by omega) β φ c
    rw [hδ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero,
      (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) i (n - 1) β
        hφK).linearCombination_eq_zero (boundary_mem hz hcK)] at h2
    rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, ← h2, sub_zero] at h1
    exact h1

/-- The cup pairing with the coboundary of a cochain with compact support in `W` vanishes. -/
theorem cyclePairing_eq_zero_of_mem_compactSupportCoboundaries {ψ : singularCochain X ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCoboundaries W q) : cyclePairing z W ψ φ = 0 := by
  cases q with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero.1 hφ]
    have h := cyclePairing_smul_right hz hW hjq 0 hψ
      (Submodule.zero_mem (compactSupportCocycles W 0))
    rwa [zero_smul, zero_mul] at h
  | succ p =>
    obtain ⟨η, hη, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    obtain ⟨K, c, hK, hKW, hηK, hc, hcK⟩ :=
      exists_chain_of_mem_compactSupportCochains hz hW hη
    rw [cyclePairing_eq hz hW hjq hψ (singularCoboundary_singularCoboundary p η) hK hKW
      (hηK.singularCoboundary ℚ) hc hcK]
    have h2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n = j + p + 1 by omega) ψ η c
    rw [(IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j (n - 1) ψ
        hηK).linearCombination_eq_zero (boundary_mem hz hcK),
      (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) p n η
        (mem_cocyclesOn.1 hψ)).linearCombination_eq_zero hc, zero_add] at h2
    rcases neg_one_pow_eq_or ℤ j with h | h
    · rw [h, one_smul] at h2
      exact h2.symm
    · rw [h, neg_smul, one_smul, eq_comm, neg_eq_zero] at h2
      exact h2

omit hW in
/-- **The cup pairing is compatible with inclusions.**  For open sets `W' ⊆ W`, a cocycle `ψ`
on `W` and a cocycle `φ` with compact support in `W'`, the cup pairings on `W'` and on `W`
agree. -/
theorem cyclePairing_eq_of_subset {W' : Set X} (hW' : IsOpen W') (hW : IsOpen W) (h : W' ⊆ W)
    {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W' q) : cyclePairing z W' ψ φ = cyclePairing z W ψ φ := by
  obtain ⟨K, c, hK, hKW, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW' hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cyclePairing_eq hz hW' hjq (cocyclesOn_anti h j hψ) hδ hK hKW hφK hc hcK,
    cyclePairing_eq hz hW hjq hψ hδ hK (hKW.trans h) hφK (singularChainsIn_mono h n hc) hcK]

end Lemmas

/-- **The connecting square** (Hatcher, Lemma 3.36).  Let `Ψ` be a cocycle on `U ∪ V` which is
`δ α` on `U` and `δ β` on `V`, and let `μ`, `ν` be cochains with compact support in `U` and in
`V` with the same coboundary, which has compact support in `U ∩ V`.  Then the pairing of `Ψ` and
`μ - ν` on `U ∪ V` is `(-1) ^ (i + 1)` times that of `α - β` and `δ μ` on `U ∩ V`. -/
theorem cyclePairing_sub_eq [T2Space X] (hz : singularChainBoundary X n z = 0) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) {i q : ℕ} (hn : i + 1 + q = n)
    {Ψ : singularCochain X ℚ (i + 1)} (hΨ : Ψ ∈ cocyclesOn (U ∪ V) (i + 1))
    {α β : singularCochain X ℚ i}
    (hα : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α) U)
    (hβ : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i β) V) {μ ν : singularCochain X ℚ q}
    (hμ : μ ∈ compactSupportCochains U q) (hν : ν ∈ compactSupportCochains V q)
    (hμν : singularCoboundary ℚ X ℚ q μ = singularCoboundary ℚ X ℚ q ν)
    (hδ : singularCoboundary ℚ X ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1)) :
    cyclePairing z (U ∪ V) Ψ (μ - ν) =
      (-1 : ℤ) ^ (i + 1) • cyclePairing z (U ∩ V) (α - β) (singularCoboundary ℚ X ℚ q μ) := by
  obtain ⟨K₀, hK₀, hK₀U, hμK₀⟩ := hμ
  obtain ⟨L₀, hL₀, hL₀V, hνL₀⟩ := hν
  obtain ⟨C, hC, hCUV, hδC⟩ := hδ
  -- enlarge the supports so that their intersection contains the support of `δ μ`
  have hK : IsCompact (K₀ ∪ C) := hK₀.union hC
  have hL : IsCompact (L₀ ∪ C) := hL₀.union hC
  have hKU : K₀ ∪ C ⊆ U := Set.union_subset hK₀U (hCUV.trans Set.inter_subset_left)
  have hLV : L₀ ∪ C ⊆ V := Set.union_subset hL₀V (hCUV.trans Set.inter_subset_right)
  have hμK : IsVanishingOn μ (K₀ ∪ C)ᶜ :=
    hμK₀.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  have hνL : IsVanishingOn ν (L₀ ∪ C)ᶜ :=
    hνL₀.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  obtain ⟨a, ha, b, hb, c, hc, habc, hbKL⟩ :=
    exists_add_add_homologousRel (z := z) hK.isClosed hL.isClosed hU hV hKU hLV
      (by rw [hz]; exact Submodule.zero_mem _)
  have hd := boundary_mem hz habc
  have habcW : a + b + c ∈ singularChainsIn X (U ∪ V) n :=
    Submodule.add_mem _ (Submodule.add_mem _
      (singularChainsIn_mono (fun x hx => Or.inl hx.1) n ha)
      (singularChainsIn_mono (fun x hx => Or.inl hx.1) n hb))
      (singularChainsIn_mono (fun x hx => Or.inr hx.1) n hc)
  -- the two partial sums have their boundaries off `K₀ ∪ C` and off `L₀ ∪ C`
  have hab : singularChainBoundary X n (a + b) ∈ singularChainsIn X (K₀ ∪ C)ᶜ (n - 1) := by
    rw [← add_sub_cancel_right (a + b) c, map_sub]
    exact Submodule.sub_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.subset_union_left) _ hd)
      (singularChainBoundary_mem_singularChainsIn (singularChainsIn_mono (fun x hx => hx.2) _ hc))
  have hbc : singularChainBoundary X n (b + c) ∈ singularChainsIn X (L₀ ∪ C)ᶜ (n - 1) := by
    rw [← add_sub_cancel_left a (b + c), ← add_assoc, map_sub]
    exact Submodule.sub_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 Set.subset_union_right) _ hd)
      (singularChainBoundary_mem_singularChainsIn (singularChainsIn_mono (fun x hx => hx.2) _ ha))
  rw [cyclePairing_eq hz (hU.union hV) hn hΨ (by rw [map_sub, hμν, sub_self]) (hK.union hL)
      (Set.union_subset_union hKU hLV)
      ((hμK.mono (Set.compl_subset_compl.2 Set.subset_union_left)).sub
        (hνL.mono (Set.compl_subset_compl.2 Set.subset_union_right))) habcW habc,
    cyclePairing_eq hz (hU.inter hV) (show i + (q + 1) = n by omega)
      (sub_mem_cocyclesOn_inter hα hβ) (singularCoboundary_singularCoboundary q μ) (hK.inter hL)
      (Set.inter_subset_inter hKU hLV)
      (hδC.mono (Set.compl_subset_compl.2
        (Set.subset_inter Set.subset_union_right Set.subset_union_right))) hb hbKL]
  exact linearCombination_cup_sub_eq (show n = i + q + 1 by omega) hα hβ hμν hμK hνL ha hb hc
    hab hbc

end StableMappingClass.Moduli
