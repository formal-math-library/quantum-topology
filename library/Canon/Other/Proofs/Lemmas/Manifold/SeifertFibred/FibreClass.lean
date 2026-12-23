import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Lift
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# The class of a fibre of a Seifert fibration

In a connected manifold without boundary the class of a longitude of a fibred solid torus is
commensurable with each of its conjugates: on the universal covering the deck transformations
with a positive power along a fibre are the same at all points.

## Main results

* `Canon.IsSeifertFibration.exists_pow_conj_eq_zpow`
-/

noncomputable section

open Set Topology

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The points of a manifold without boundary have small simply connected open neighbourhoods. -/
theorem exists_simplyConnected_nhds_of_manifoldInterior (hM : manifoldInterior 3 M = univ)
    (x : M) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  obtain ⟨e, hx⟩ : x ∈ manifoldInterior 3 M := hM ▸ mem_univ _
  have hxO : x ∈ interior O := mem_interior_iff_mem_nhds.2 hO
  obtain ⟨V, hV, hxV, hVs⟩ := exists_simplyConnected_nhds_of_chart e isOpen_interior ⟨x, hxO⟩ hx
  refine ⟨Subtype.val '' V, isOpen_interior.isOpenMap_subtype_val _ hV, ⟨_, hxV, rfl⟩,
    fun y ⟨z, _, hz⟩ => hz ▸ interior_subset z.2, ?_⟩
  have φ := (IsEmbedding.subtypeVal.homeomorphImage V).symm
  exact φ.toHomotopyEquiv.simplyConnectedSpace

/-- The class of a longitude of a fibred solid torus is commensurable with all its conjugates. -/
theorem IsSeifertFibration.exists_pow_conj_eq_zpow [ConnectedSpace M]
    (hMt : IsTopologicalManifoldWithBoundary 3 M) (hM : manifoldInterior 3 M = univ)
    {F : Set (Set M)} (hF : IsSeifertFibration F) {p : ℤ} {k : ℕ} {φ : SolidTorus → M}
    (hk : 0 < k) (hφ : IsEmbedding φ) (hfib : ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F)
    {w : ClosedDisc} (b : C(Circle, M)) (hb : ∀ z, b z = φ (z, w))
    (g : FundamentalGroup M (b 1)) :
    ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, (g * curveClass b * g⁻¹) ^ n = curveClass b ^ j := by
  have := hMt.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨E, _, q, hq, hqs, _, _⟩ := exists_simplyConnected_covering (X := M) fun x => by
    obtain ⟨N, hN, hxN, -, hs⟩ :=
      exists_simplyConnected_nhds_of_manifoldInterior hM x Filter.univ_mem
    refine ⟨N, hN.mem_nhds hxN, fun a l hl => ?_⟩
    have ha : a ∈ N := hl ⟨0, l.source⟩
    let l' : Path (⟨a, ha⟩ : N) ⟨a, ha⟩ :=
      { toFun := fun t => ⟨l t, hl ⟨t, rfl⟩⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  have hQ := isQuotientCoveringMap_deckTransformations hq hqs
  set G := deckTransformations q
  have huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C' := fun C hC C' hC' z hz hz' =>
    (hF.1.2 z).unique ⟨hC, hz⟩ ⟨hC', hz'⟩
  have hconst : ∀ x y, (SeifertCovering.fibreRoots q F x : Set G) =
      SeifertCovering.fibreRoots q F y := fun x y => by
    refine SeifertCovering.fibreRoots_eq hQ huniq (A := univ) (fun z _ => ?_)
      (by rw [preimage_univ]; exact isPreconnected_univ) trivial trivial
    obtain ⟨C, ⟨hC, hz⟩, -⟩ := hF.1.2 z
    obtain ⟨p', k', ψ, hk', -, hψ, hn, hfib'⟩ := hF.2.2 C hC
    exact ⟨p', k', ψ, hk', hψ, subset_of_mem_nhdsSet hn hz,
      mem_nhdsWithin_of_mem_nhds (mem_nhdsSet_iff_forall.1 hn z hz), hfib'⟩
  obtain ⟨e₀, he₀⟩ := hqs (b 1)
  obtain ⟨L, γ₀, s₀, hs₀, hL0, hLv, hint, hroots⟩ :=
    SeifertCovering.exists_lift_turn hQ huniq hk hφ
      (show φ (1, w) = q e₀ from (hb 1).symm.trans he₀.symm) hfib
  set eb : q ⁻¹' {b 1} := ⟨e₀, he₀⟩
  set T := hQ.fundamentalGroupToMulOpposite eb
  -- the lift of a turn ends at the translate by `γ₀`
  have hT : (T (curveClass b)).unop = γ₀ := by
    have hpath : T (curveClass b) = MulOpposite.op γ₀ := by
      refine (hQ.fundamentalGroupToMulOpposite_apply_eq_Iff).2 ?_
      let Γ : Path e₀ (γ₀ • e₀) :=
        { toFun := fun t => L (s₀ + 2 * Real.pi * (t : ℝ), w)
          continuous_toFun := L.continuous.comp (by fun_prop)
          source' := by simp [hL0]
          target' := by
            have := hint 1 s₀ w
            simp only [zpow_one, Int.cast_one, one_mul] at this
            simpa [hL0] using this }
      have hexp : Circle.exp s₀ = 1 := congrArg Prod.fst hs₀
      exact (congrArg Subtype.val (hQ.isCoveringMap.monodromy_eq_of_map_eq
        (γ := Path.Homotopic.Quotient.mk (circlePath.map b.continuous)) (ex := eb)
        (ey := ⟨γ₀ • e₀, (hQ.map_smul γ₀).trans he₀⟩) (Γ := Path.Homotopic.Quotient.mk Γ)
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
          show q (L (s₀ + 2 * Real.pi * (t : ℝ), w)) = b (circlePath t)
          rw [hLv, hb]
          simp [SeifertCovering.torusCover, Circle.exp_add, hexp, circlePath]))))).symm
    rw [hpath]; rfl
  have hmem : γ₀ ∈ (SeifertCovering.fibreRoots q F e₀ : Set G) := by
    rw [← hL0, hroots]
    exact ⟨1, one_pos, 1, by simp⟩
  set c : G := (T g).unop
  have h := SeifertCovering.fibreRoots_smul hQ c⁻¹ _ hmem
  rw [hconst (c⁻¹ • e₀) e₀, ← hL0, hroots] at h
  obtain ⟨n, hn, j, hj⟩ := h
  refine ⟨n, hn, j, hQ.fundamentalGroupToMulOpposite_injective eb
    (MulOpposite.unop_injective ?_)⟩
  show (T ((g * curveClass b * g⁻¹) ^ n)).unop = (T (curveClass b ^ j)).unop
  simp only [map_pow, map_zpow, map_mul, map_inv, MulOpposite.unop_pow, MulOpposite.unop_zpow,
    MulOpposite.unop_mul, MulOpposite.unop_inv, hT]
  rw [← mul_assoc]
  simpa [c] using hj

end Canon

end
