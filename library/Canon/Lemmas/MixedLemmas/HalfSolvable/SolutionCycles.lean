/-
Dual cocycles on the infinite cyclic covering of an oriented 4-manifold with boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverTransport
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual

/-!
# Equivariant intersection numbers read by dual cocycles

Let `D → W` be an infinite cyclic covering of an oriented 4-manifold with boundary, with classes
`l i` of `D` whose equivariant intersection numbers are zero and classes `d j` of `W` with
`p (l i) · d j = δ i j`.  On the interiors there are cycles for these classes and dual cocycles with
compact support which have these values.

## Main results

* `MixedLemmas.HalfSolvable.cupPairing_signedOrientation`: the cup pairing and the orientation.
* `MixedLemmas.HalfSolvable.exists_cycles_dual_cocycles`: the cycles and the dual cocycles.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Set TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- The cup pairing for an orientation times a sign. -/
theorem cupPairing_signedOrientation {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {O : singularChain M n → M → Prop} (hO : IsOrientation O) (hn : n ≠ 0) (u : ℤˣ) {j q : ℕ}
    (hjq : j + q = n) {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn (univ : Set M) j)
    {φ : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles (univ : Set M) q) :
    Oriented.cupPairing (signedOrientation u O) univ ψ φ =
      ((u : ℤ) : ℚ) * Oriented.cupPairing O univ ψ φ := by
  obtain ⟨⟨K, hK, hKU, hφK⟩, hφd⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hK
  have hmem : ∀ c : singularChain M n, c ∈ singularChainsIn M univ n := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  have hz' : IsOrientedFundamentalChain (signedOrientation u O) K ((u : ℤ) • z) :=
    ⟨by rw [map_zsmul]; exact zsmul_mem hz.1 _, fun x hx => by
      show O (u • ((u : ℤ) • z)) x
      rw [← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
      exact hz.2 x hx⟩
  rw [Oriented.cupPairing_eq (hO.signed hn u) isOpen_univ hjq hψ hφd hK hKU hφK (hmem _) hz',
    Oriented.cupPairing_eq hO isOpen_univ hjq hψ hφd hK hKU hφK (hmem _) hz, map_zsmul,
    zsmul_eq_mul]

/-- Cocycles with compact support and the same cup pairings have the same values on cycles. -/
theorem linearCombination_eq_of_cupPairing_eq {M : Type} [TopologicalSpace M] [T2Space M]
    {O : singularChain M 4 → M → Prop} (hO : IsOrientation O) {φ φ' : singularCochain M ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set M) 2)
    (hφ' : φ' ∈ compactSupportCocycles (univ : Set M) 2)
    (h : ∀ w ∈ cocyclesOn (univ : Set M) 2,
      Oriented.cupPairing O univ w φ = Oriented.cupPairing O univ w φ')
    {b : singularChain M 2} (hb : singularChainBoundary M 2 b = 0) :
    Finsupp.linearCombination ℤ φ b = Finsupp.linearCombination ℤ φ' b := by
  have h1 : φ - φ' ∈ compactSupportCoboundaries (univ : Set M) 2 := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num) isOpen_univ
      (show 2 + 2 = 4 from rfl) (Submodule.sub_mem _ hφ hφ') fun w hw => ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℚ φ', Oriented.cupPairing_add_right hO isOpen_univ rfl hw hφ
      (Submodule.smul_mem _ _ hφ'), Oriented.cupPairing_smul_right hO isOpen_univ rfl _ hw hφ',
      h w hw]
    ring
  obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 h1
  rw [← sub_eq_zero, ← linearCombination_sub_cochain, ← hη, linearCombination_singularCoboundary_eq,
    hb, map_zero]

variable {W D : Type} [TopologicalSpace W] [TopologicalSpace D]
  (hW : IsTopologicalManifold (2 + 2) W) (hD : IsTopologicalManifold (2 + 2) D) {p : C(D, W)}
  {t : D ≃ₜ D} {o : Orientation (2 + 2) W} {o' : Orientation (2 + 2) D} {m : ℕ}
  {l : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of D)}
  {d : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)}
  (hll : ∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0)
  (hld : ∀ i j, IsIntersectionNumber o
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom p)).hom (l i)) (d j) (if i = j then 1 else 0))
  [AddAction ℤ ↥(manifoldInterior (2 + 2) D)]
  {q : ↥(manifoldInterior (2 + 2) D) → ↥(manifoldInterior (2 + 2) W)}
  (hq : IsAddQuotientCoveringMap q ℤ) (hqp : ∀ e, (q e : W) = p e)
  (hqt : ∀ (k : ℤ) (e : ↥(manifoldInterior (2 + 2) D)), ((k +ᵥ e : ↥(manifoldInterior (2 + 2) D)) :
    D) = (t ^ k) e)
  [ConnectedSpace ↥(manifoldInterior (2 + 2) D)]
  {θ : C(↥(manifoldInterior (2 + 2) D), ℝ)} (hθ : IsTurnHeight θ)
  {O : singularChain ↥(manifoldInterior (2 + 2) W) 4 → ↥(manifoldInterior (2 + 2) W) → Prop}
  (hO : IsOrientation O)
  (hOo : ∀ z x, O z x ↔ singularChainBoundary _ (2 + 2) z ∈
      singularChainsIn ↥(manifoldInterior (2 + 2) W) {x}ᶜ (2 + 2 - 1) ∧
    relChainClass {x}ᶜ (2 + 2) z = (o.toFun x).val)

include hW hD hll hld hqp hqt hθ hO hOo in
/-- **Cycles and dual cocycles.**  Equivariant intersection numbers zero and duals in the base, read
on the interiors by cocycles with compact support. -/
theorem exists_cycles_dual_cocycles :
    ∃ (φ : Fin m → singularCochain ↥(manifoldInterior (2 + 2) D) ℚ 2)
      (c : Fin m → singularChain ↥(manifoldInterior (2 + 2) D) 2)
      (K : Set ↥(manifoldInterior (2 + 2) D))
      (b : Fin m → singularChain ↥(manifoldInterior (2 + 2) W) 2),
      (∀ i, singularCoboundary ℚ _ ℚ 2 (φ i) = 0) ∧ (∀ i, singularChainBoundary _ 2 (c i) = 0) ∧
      IsCompact K ∧ (∀ i, IsVanishingOn (φ i) Kᶜ) ∧
      (∀ i ω, singularCoboundary ℚ _ ℚ 2 ω = 0 →
        Oriented.cupPairing (pullbackOrientation (proj hq) O) univ ω (φ i) =
          Finsupp.linearCombination ℤ ω (c i)) ∧
      (∀ i j k, Finsupp.linearCombination ℤ (φ i) (singularChainPush 2 (deck hq k) (c j)) = 0) ∧
      (∀ j, singularChainBoundary _ 2 (b j) = 0) ∧
      ∀ i j, Finsupp.linearCombination ℤ (transfer hq (φ i)) (b j) = if i = j then 1 else 0 := by
  have := hW.2.1
  have := hD.2.1
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have hpush : ∀ {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
      {z : singularChain M 2}, singularChainBoundary M 2 z = 0 →
      singularChainBoundary N 2 (singularChainPush 2 f z) = 0 := fun f z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  choose c hc hcl using fun i => exists_interior_chainClass_eq hD (l i)
  choose b hb hbd using fun j => exists_interior_chainClass_eq hW (d j)
  obtain ⟨O', hO', hOo'⟩ := exists_isOrientation_manifoldInterior hD two_pos o'
  -- the orientations of the covering differ by a sign
  obtain ⟨u, hu⟩ := exists_eq_signedOrientation (hO.pullback (p := proj hq)
    hq.isCoveringMap.isLocalHomeomorph) hO' (by norm_num) isPreconnected_univ fun x =>
      ⟨.id _, mem_univ _, LowDimensionalTopology.mapsOrientation_id _, LowDimensionalTopology.mapsOrientation_id _⟩
  choose α hα hαd hαv using fun i =>
    ((hll i i).2.2 0).exists_dual_cochain hD two_pos hO' hOo' (hc i) (hcl i)
  choose K hK _ hαK using fun i => (mem_compactSupportCocycles.1 (hα i)).1
  have hu2 : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let φ : Fin m → singularCochain ↥(manifoldInterior (2 + 2) D) ℚ 2 := fun i => ((u : ℤ) : ℚ) • α i
  have hφ : ∀ i, singularCoboundary ℚ _ ℚ 2 (φ i) = 0 := fun i => by
    rw [map_smul, (mem_compactSupportCocycles.1 (hα i)).2, smul_zero]
  have hφK : ∀ i, IsVanishingOn (φ i) (⋃ i, K i)ᶜ := fun i =>
    ((hαK i).smul _).mono (compl_subset_compl.2 (subset_iUnion K i))
  have hdual : ∀ i ω, singularCoboundary ℚ _ ℚ 2 ω = 0 →
      Oriented.cupPairing (pullbackOrientation (proj hq) O) univ ω (φ i) =
        Finsupp.linearCombination ℤ ω (c i) := fun i ω hω => by
    have hω' : ω ∈ cocyclesOn (univ : Set ↥(manifoldInterior (2 + 2) D)) 2 := by
      rw [cocyclesOn_univ]
      exact hω
    rw [hu, cupPairing_signedOrientation hO' (by norm_num) u rfl hω'
      (Submodule.smul_mem _ _ (hα i)), Oriented.cupPairing_smul_right hO' isOpen_univ rfl _ hω'
      (hα i), ← mul_assoc, hu2, one_mul, hαd i ω hω]
  refine ⟨φ, c, ⋃ i, K i, b, hφ, hc, isCompact_iUnion hK, hφK, hdual, fun i j k => ?_, hb,
    fun i j => ?_⟩
  · -- the equivariant intersection numbers
    rw [linearCombination_smul_cochain, hαv i _ (hpush _ (hc j)) 0 ?_, Int.cast_zero, smul_zero]
    have h1 := (hll i j).2.2 k
    rw [← hcl j, map_chainClass _ (hpush _ (hc j)), ← singularChainPush_comp] at h1
    rw [← singularChainPush_comp]
    have h3 : (⟨Subtype.val, continuous_subtype_val⟩ : C(_, D)).comp (deck hq k) =
        ((t ^ k : D ≃ₜ D) : C(D, D)).comp ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext (hqt k)
    rw [h3]
    exact h1
  · -- the duals in the base
    have h3 : (⟨Subtype.val, continuous_subtype_val⟩ : C(_, W)).comp (proj hq) =
        p.comp ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hqp
    obtain ⟨a, ha, had, hav⟩ := (hld i i).exists_dual_cochain hW two_pos hO hOo
      (hpush (proj hq) (hc i)) (by
        rw [← singularChainPush_comp, h3, singularChainPush_comp, ← map_chainClass _
          (hpush _ (hc i)), hcl])
    rw [linearCombination_eq_of_cupPairing_eq hO
      (hθ.transfer_mem_compactSupportCocycles hq hφ (isCompact_iUnion hK) hφK i) ha
      (fun w hw => ?_) (hb j), hav (b j) (hb j) (if i = j then 1 else 0) (by
        rw [hbd]
        exact hld i j)]
    · push_cast
      rfl
    · rw [cocyclesOn_univ] at hw
      rw [← hθ.linearCombination_eq_cupPairing_transfer hq hO hφ (isCompact_iUnion hK) hφK hdual i
        hw, had w hw]

end MixedLemmas.HalfSolvable
