/-
Transfers of cocycles with compact support along regular coverings of open sets.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.CassonGordon.CyclicCoverBound.TransferSum
import Canon.Lemmas.Knot.HalfSolvable.RationalCochains

/-!
# Transfers and dual cycles

A map `φ : L → X` that is a regular covering of its open image carries the integral cocycles with
compact support to transfers: cocycles of `X` that are on the simplices in the image the sums over
the lifts.  The value of a transfer on the image of a cycle of `L` is the sum of the values on its
translates, and transfers compose in a tower.  On oriented manifolds the transfer of a cocycle dual
to a cycle is dual to the image of this cycle.

## Main definitions

* `FarTopology.CG.IsTransfer φ K α Ψ`: the cocycle `Ψ` is the transfer of `α`.
* `FarTopology.CG.IsDualPair K α c`: the cocycle `α` is dual to the cycle `c`.

## Main results

* `FarTopology.CG.exists_isTransfer`: existence.
* `FarTopology.CG.IsTransfer.linearCombination_comp`: transfers in a tower.
* `FarTopology.CG.IsDualPair.transfer`: duality.
-/

open AlgebraicTopology CassonGordon CategoryTheory Opposite Set Simplicial Topology
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {L X E : Type} [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}

/-- The cocycle `Ψ` is the **transfer** along `φ` of the cochain `α` that vanishes off `K`: it
vanishes off the image of `K`, and on the simplices in the image of `φ` it is the sum over the
lifts. -/
structure IsTransfer (φ : C(L, X)) (K : Set L) (α : singularCochain L ℤ n)
    (Ψ : singularCochain X ℤ n) : Prop where
  /-- The transfer is a cocycle. -/
  singularCoboundary_eq_zero : singularCoboundary ℤ X ℤ n Ψ = 0
  /-- The transfer vanishes off the image of the support. -/
  isVanishingOn : IsVanishingOn Ψ (φ '' K)ᶜ
  /-- The values on the simplices in the image. -/
  eq_finsum : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ range φ) → Ψ σ =
    ∑ᶠ σ' ∈ {σ' | singularSimplexMap n φ σ' = σ ∧ ∃ t, SingularSimplex.toMap σ' t ∈ K}, α σ'

variable [T2Space X] {G H : Type*} [Group G] [MulAction G L] [Group H] [MulAction H X]
  {φ : C(L, X)} (hφ : IsQuotientCoveringMap (rangeFactorization φ) G) {K : Set L}
  {α : singularCochain L ℤ n} {Ψ : singularCochain X ℤ n}

include hφ in
/-- **Transfers exist.** -/
theorem exists_isTransfer (hopen : IsOpen (range φ)) (hK : IsCompact K) (hαK : IsVanishingOn α Kᶜ)
    (hα : singularCoboundary ℤ L ℤ n α = 0) : ∃ Ψ, IsTransfer φ K α Ψ := by
  obtain ⟨Ψ, h, hK, hσ⟩ :=
    exists_transferCochain (IsQuotientCoveringMap.toAdditive _ G hφ) hopen hK hαK hα
  exact ⟨Ψ, h, hK, hσ⟩

omit [T2Space X] in
/-- The translate of a transfer. -/
theorem IsTransfer.homeomorph_comp (h : IsTransfer φ K α Ψ) (δ : X ≃ₜ X) :
    IsTransfer ((δ : C(X, X)).comp φ) K α (singularCochainMap ℤ ℤ n (δ.symm : C(X, X)) Ψ) where
  singularCoboundary_eq_zero := by
    rw [← singularCochainMap_singularCoboundary, h.singularCoboundary_eq_zero, map_zero]
  isVanishingOn := fun σ hσ => h.isVanishingOn _ fun t ⟨x, hx, hxt⟩ => hσ t ⟨x, hx, by
    rw [toMap_singularSimplexMap] at hxt
    exact (congrArg δ hxt).trans (δ.apply_symm_apply _)⟩
  eq_finsum := fun σ hσ => by
    refine (h.eq_finsum _ fun t => ?_).trans (finsum_mem_congr (Set.ext fun σ' =>
      and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩) fun _ _ => rfl)
    · obtain ⟨x, hx⟩ := hσ t
      exact ⟨x, (δ.symm_apply_apply (φ x)).symm.trans (congrArg δ.symm hx)⟩
    · refine SingularSimplex.ext_toMap fun t => ?_
      have := congrArg (fun τ => δ (SingularSimplex.toMap τ t)) h
      exact this.trans (δ.apply_symm_apply _)
    · rw [← h]
      exact SingularSimplex.ext_toMap fun t => (δ.symm_apply_apply _).symm

/-- The action of an element of the group of a covering, as a continuous map. -/
abbrev smulMap {π : C(X, E)} (hπ : IsQuotientCoveringMap (rangeFactorization π) H) (h : H) :
    C(X, X) :=
  ⟨fun x => h • x, hπ.continuous_const_smul h⟩

include hφ in
/-- **Transfers in a tower.**  The value of the transfer to the base on the image of a cycle is the
sum of the values of the transfer to the middle on its translates. -/
theorem IsTransfer.linearCombination_comp [T2Space E] {π : C(X, E)}
    (hπ : IsQuotientCoveringMap (rangeFactorization π) H) {G' : Type*} [Group G'] [MulAction G' L]
    (hπφ : IsQuotientCoveringMap (rangeFactorization (π.comp φ)) G')
    (hopen : IsOpen (range (π.comp φ))) (hK : IsCompact K) {α : singularCochain L ℤ (n + 1)}
    {Ψ : singularCochain X ℤ (n + 1)} (hΨ : IsTransfer φ K α Ψ) {Φ : singularCochain E ℤ (n + 1)}
    (hΦ : IsTransfer (π.comp φ) K α Φ) {w : singularChain X (n + 1)}
    (hw : singularChainBoundary X (n + 1) w = 0) :
    (Function.support fun h : H =>
        linearCombination ℤ Ψ (singularChainPush (n + 1) (smulMap hπ h) w)).Finite ∧
      linearCombination ℤ Φ (singularChainPush (n + 1) π w) =
        ∑ᶠ h : H, linearCombination ℤ Ψ (singularChainPush (n + 1) (smulMap hπ h) w) :=
  linearCombination_transfer_comp (IsQuotientCoveringMap.toAdditive _ G hφ)
    (IsQuotientCoveringMap.toAdditive _ H hπ) (IsQuotientCoveringMap.toAdditive _ G' hπφ) rfl hopen
    hK hΨ.singularCoboundary_eq_zero hΨ.isVanishingOn hΨ.eq_finsum hΦ.singularCoboundary_eq_zero
    hΦ.isVanishingOn hΦ.eq_finsum hw

omit [T2Space X] in
/-- A homeomorphism is a covering with trivial group. -/
theorem isQuotientCoveringMap_homeomorph (δ : L ≃ₜ X) :
    IsQuotientCoveringMap (rangeFactorization δ) (⊥ : Subgroup (Equiv.Perm L)) where
  toIsQuotientMap := IsOpenMap.isQuotientMap (fun U hU => ⟨δ '' U, δ.isOpenMap U hU, by
    ext ⟨x, hx⟩
    simp [rangeFactorization, Subtype.ext_iff]⟩) (by fun_prop) rangeFactorization_surjective
  continuous_const_smul := fun g => by
    obtain rfl := Subsingleton.elim g 1
    exact continuous_id.congr fun x => (one_smul _ x).symm
  apply_eq_iff_mem_orbit := fun {a b} => by
    refine ⟨fun h => ⟨1, (one_smul _ b).trans (δ.injective (Subtype.ext_iff.1 h)).symm⟩, ?_⟩
    rintro ⟨g, rfl⟩
    obtain rfl := Subsingleton.elim g 1
    exact congrArg _ (one_smul _ b)
  disjoint := fun e => ⟨univ, Filter.univ_mem, fun _ _ => Subsingleton.elim _ _⟩

omit [T2Space X] in
/-- A cocycle is its own transfer along the identity. -/
theorem isTransfer_id (hαK : IsVanishingOn α Kᶜ) (hα : singularCoboundary ℤ L ℤ n α = 0) :
    IsTransfer (ContinuousMap.id L) K α α where
  singularCoboundary_eq_zero := hα
  isVanishingOn := by simpa using hαK
  eq_finsum := fun σ _ => by
    have hid : ∀ τ, singularSimplexMap n (ContinuousMap.id L) τ = τ := fun τ =>
      SingularSimplex.ext_toMap fun _ => rfl
    by_cases h : ∃ t, SingularSimplex.toMap σ t ∈ K
    · rw [show {σ' | singularSimplexMap n (ContinuousMap.id L) σ' = σ ∧
          ∃ t, SingularSimplex.toMap σ' t ∈ K} = {σ} from Set.ext fun σ' => by
        rw [mem_ofPred_eq, hid, mem_singleton_iff]
        exact ⟨And.left, fun e => ⟨e, e ▸ h⟩⟩, finsum_mem_singleton]
    · rw [hαK σ fun t ht => h ⟨t, ht⟩, finsum_mem_eq_zero_of_forall_eq_zero]
      rintro σ' ⟨hσ', t, ht⟩
      rw [hid] at hσ'
      exact absurd ⟨t, hσ' ▸ ht⟩ h

include hφ in
/-- **The value of a transfer on the image of a cycle** is the sum of the values on its
translates. -/
theorem IsTransfer.linearCombination_push [T2Space L] (hopen : IsOpen (range φ)) (hK : IsCompact K)
    {α : singularCochain L ℤ (n + 1)} (hαK : IsVanishingOn α Kᶜ)
    (hα : singularCoboundary ℤ L ℤ (n + 1) α = 0) {Ψ : singularCochain X ℤ (n + 1)}
    (hΨ : IsTransfer φ K α Ψ) {w : singularChain L (n + 1)}
    (hw : singularChainBoundary L (n + 1) w = 0) :
    (Function.support fun g : G =>
        linearCombination ℤ α (singularChainPush (n + 1) (smulMap hφ g) w)).Finite ∧
      linearCombination ℤ Ψ (singularChainPush (n + 1) φ w) =
        ∑ᶠ g : G, linearCombination ℤ α (singularChainPush (n + 1) (smulMap hφ g) w) := by
  exact IsTransfer.linearCombination_comp (φ := ContinuousMap.id L)
    (isQuotientCoveringMap_homeomorph (Homeomorph.refl L)) hφ (G' := G) hφ hopen hK
    (isTransfer_id hαK hα) hΨ hw

/-- The integral cocycle `α` with support in the compact set `K` is **dual** to the cycle `c`: for
every orientation the cup pairing with `α` is, up to a sign, the value on `c`. -/
structure IsDualPair (K : Set L) (α : singularCochain L ℤ 2) (c : singularChain L 2) : Prop where
  /-- The support is compact. -/
  isCompact : IsCompact K
  /-- The cocycle vanishes off it. -/
  isVanishingOn : IsVanishingOn α Kᶜ
  /-- It is a cocycle. -/
  singularCoboundary_eq_zero : singularCoboundary ℤ L ℤ 2 α = 0
  /-- The chain is a cycle. -/
  singularChainBoundary_eq_zero : singularChainBoundary L 2 c = 0
  /-- Duality. -/
  exists_cupPairing_eq : ∀ O : singularChain L 4 → L → Prop, IsOrientation O → ∃ u : ℤˣ,
    ∀ ω, singularCoboundary ℚ L ℚ 2 ω = 0 →
      Oriented.cupPairing O univ ω (ratCochain α) = ((u : ℤ) : ℚ) * linearCombination ℤ ω c

include hφ in
/-- **The transfer of a dual cocycle is dual to the image.** -/
theorem IsDualPair.transfer [T2Space L] (hopen : IsOpen (range φ)) {α : singularCochain L ℤ 2}
    {c : singularChain L 2} (h : IsDualPair K α c) {Ψ : singularCochain X ℤ 2}
    (hΨ : IsTransfer φ K α Ψ) : IsDualPair (φ '' K) Ψ (singularChainPush 2 φ c) where
  isCompact := h.isCompact.image φ.continuous
  isVanishingOn := hΨ.isVanishingOn
  singularCoboundary_eq_zero := hΨ.singularCoboundary_eq_zero
  singularChainBoundary_eq_zero := by
    rw [singularChainBoundary_singularChainPush, h.singularChainBoundary_eq_zero, map_zero]
  exists_cupPairing_eq := fun O hO => by
    have hp := IsQuotientCoveringMap.toAdditive _ G hφ
    obtain ⟨u, hu⟩ := h.exists_cupPairing_eq _
      (hO.pullback (isLocalHomeomorph_coverProj hp hopen))
    have hzero : ∀ {Z : Type} [TopologicalSpace Z] {β : singularCochain Z ℤ 2},
        singularCoboundary ℤ Z ℤ 2 β = 0 → singularCoboundary ℚ Z ℚ 2 (ratCochain β) = 0 :=
      fun hβ => by
        rw [← ratCochain_singularCoboundary, hβ]
        exact funext fun _ => Int.cast_zero
    refine ⟨u, fun ω hω => ?_⟩
    rw [cupPairing_transfer hp hO hopen h.isCompact h.isVanishingOn.ratCochain
      (hzero h.singularCoboundary_eq_zero) (hzero hΨ.singularCoboundary_eq_zero)
      hΨ.isVanishingOn.ratCochain (fun σ hσ => ?_) rfl hω, hu,
      ← linearCombination_singularCochainMap_eq (R := ℚ)]
    · rfl
    · rw [← singularCochainMap_singularCoboundary, hω, map_zero]
    · exact (congrArg (Int.castAddHom ℚ) (hΨ.eq_finsum σ hσ)).trans
        ((Int.castAddHom ℚ).map_finsum_mem _ (finite_liftsMeeting hp h.isCompact σ))

/-- A homeomorphism carries dual pairs to dual pairs. -/
theorem IsDualPair.homeomorph {α : singularCochain X ℤ 2} {K : Set X} {c : singularChain X 2}
    (h : IsDualPair K α c) (δ : X ≃ₜ X) :
    IsDualPair (δ '' K) (singularCochainMap ℤ ℤ 2 (δ.symm : C(X, X)) α)
      (singularChainPush 2 (δ : C(X, X)) c) :=
  IsDualPair.transfer (φ := (δ : C(X, X))) (isQuotientCoveringMap_homeomorph δ)
    (δ.isOpenMap.isOpen_range) h
    ((isTransfer_id h.isVanishingOn h.singularCoboundary_eq_zero).homeomorph_comp δ)

end FarTopology.CG
