/-
The marks of the edges in the tree of a minimal torus decomposition.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Marks
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.SmallVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSplitting

/-!
# Edges and small vertices of a closed splitting

In the tree of a torus decomposition of a closed manifold the elements fixing an edge are marked
by the toral model.  In a rigid splitting of the whole group the stabiliser of a small vertex
that is not commutative is a Klein vertex over the stabiliser of an edge at it.

## Main results

* `LowDimensionalTopology.Chambers.exists_edge_mark`
* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_klein_mark`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred

namespace LowDimensionalTopology

namespace Splitting.IsRigidSplitting

variable {O : Type} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {small : Set V}
  {fibre : V → O}

/-- **A small vertex that is not commutative is a Klein vertex over each of its edges.** -/
theorem exists_klein_mark (h : IsRigidSplitting (⊤ : Subgroup O) T small fibre) {s a : V}
    (hs : s ∈ small) (hsa : T.Adj s a) {ι : TorusEnd →* O} (hι : Injective ι)
    (hmem : ∀ g, g ∈ ι.range ↔ g • s = s ∧ g • a = a)
    (hnc : ∃ g k : O, g • s = s ∧ k • s = s ∧ ¬ Commute g k) :
    ∃ (m : TorusEnd →* stabilizer O s) (x t : stabilizer O s), IsKleinVertex m.range x t ∧
      m firstVec = x ∧ m secondVec = t * t ∧ ∀ g, g ∈ m.range ↔ (g : O) • a = a := by
  set E := (stabilizer O a).subgroupOf (stabilizer O s)
  have hin : ∀ v, ι v ∈ stabilizer O s := fun v => ((hmem _).1 ⟨v, rfl⟩).1
  set ι' := ι.codRestrict _ hin
  have hι' : Injective ι' := fun u v e => hι (congrArg Subtype.val e)
  have hrange : ι'.range = E := Subgroup.ext fun g =>
    ⟨fun ⟨v, hv⟩ => by rw [← hv]; exact ((hmem _).1 ⟨v, rfl⟩).2,
      fun hg => ((hmem g.1).2 ⟨g.2, hg⟩).imp fun v hv => Subtype.ext hv⟩
  have key : ∀ (f : TorusEnd →* stabilizer O s) (v : TorusEnd),
      f v = f firstVec ^ v.toAdd 0 * f secondVec ^ v.toAdd 1 := fun f v => by
    rw [← map_zpow f, ← map_zpow f, ← map_mul f, ← Fibred.torusEnd_eq]
  have hbasis : IsLatticeBasis E (ι' firstVec) (ι' secondVec) := hrange ▸
    { commute := (Commute.all firstVec secondVec).map ι'
      mem_iff := fun z => ⟨fun ⟨v, hv⟩ => ⟨v.toAdd 0, v.toAdd 1, hv ▸ key ι' v⟩,
        fun ⟨i, j, e⟩ => ⟨firstVec ^ i * secondVec ^ j, by
          rw [e, map_mul, map_zpow, map_zpow]⟩⟩
      eq_zero := fun i j e => by
        have e' : firstVec ^ i * secondVec ^ j = 1 :=
          hι' (by rw [map_mul, map_zpow, map_zpow, map_one]; exact e)
        have h1 := congrArg Multiplicative.toAdd e'
        exact ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩ }
  -- the other edge is a translate
  obtain ⟨u, w, -, -, huw, hiff, g₀, hg₀, hgu⟩ := h.small_nbrs s hs
  obtain ⟨g, hg, hga, htwo⟩ : ∃ g, g • s = s ∧ g • a ≠ a ∧
      ∀ z, T.Adj s z → z = a ∨ z = g • a := by
    rcases (hiff a).1 hsa with rfl | rfl
    · exact ⟨g₀, hg₀, fun e => huw (e.symm.trans hgu), fun z hz => hgu ▸ (hiff z).1 hz⟩
    · have e : g₀⁻¹ • a = u := inv_smul_eq_iff.2 hgu.symm
      exact ⟨g₀⁻¹, inv_smul_eq_iff.2 hg₀.symm, fun e' => huw (e.symm.trans e'),
        fun z hz => e ▸ ((hiff z).1 hz).symm⟩
  have hadj : ∀ {k : O}, k • s = s → T.Adj s (k • a) := fun {k} hk => by
    have := h.preservesAdj k hsa
    rwa [hk] at this
  have hidx : E.index = 2 := by
    refine Subgroup.index_eq_two_iff_exists_notMem_and'.2
      ⟨⟨g, hg⟩⁻¹, fun e => hga (inv_mem_iff.1 e : (⟨g, hg⟩ : stabilizer O s) ∈ E), fun k => ?_⟩
    rcases htwo _ (hadj k.2) with e | e
    · exact .inr e
    · refine .inl ?_
      show (g⁻¹ * (k : O)) • a = a
      rw [mul_smul, e, inv_smul_smul]
  obtain ⟨g₁, k₁, h1, h2, hgk⟩ := hnc
  obtain ⟨x, t, hK⟩ := hbasis.exists_isKleinVertex hidx
    (fun z hz => Subtype.ext (h.torsionFree z.1 (Subgroup.mem_top _) 2 two_pos (by
      rw [pow_two]; exact congrArg Subtype.val hz)))
    ⟨⟨g₁, h1⟩, ⟨k₁, h2⟩, fun hc => hgk (hc.map (stabilizer O s).subtype)⟩
  obtain ⟨m, ⟨hm0, hm1⟩, -⟩ := existsUnique_torusMark hK.basis.commute
  have hm : m.range = E := Subgroup.ext fun z => by
    rw [hK.basis.mem_iff z]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.toAdd 0, v.toAdd 1, hm0 ▸ hm1 ▸ hv ▸ key m v⟩,
      fun ⟨i, j, e⟩ => ⟨firstVec ^ i * secondVec ^ j, by
        rw [map_mul, map_zpow, map_zpow, e, ← hm0, ← hm1]; rfl⟩⟩
  exact ⟨m, x, t, hm ▸ hK, hm0, hm1, fun z => hm ▸ Iff.rfl⟩

end Splitting.IsRigidSplitting

namespace Chambers

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}

/-- **The elements fixing an edge are marked by the toral model.** -/
theorem exists_edge_mark (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {v a : Piece x₀ C.surfaceᶜ} (hva : (C.graph x₀).Adj v a) :
    ∃ ι : TorusEnd →* FundamentalGroup M x₀, Injective ι ∧
      ∀ g, g ∈ ι.range ↔ g • v = v ∧ g • a = a := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  obtain ⟨f, -, hfinj, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  obtain ⟨w, rfl⟩ := hsurj a hva
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv (piece_facts hM hirr hbdM h hne hC hx).1 w
  let e' : TorusEnd ≃* stabilizer (FundamentalGroup _ (pieceBase hx)) w :=
    (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv).trans e.symm
  let ι : TorusEnd →* FundamentalGroup M x₀ :=
    (pieceHom hx γ).comp ((stabilizer _ w).subtype.comp e'.toMonoidHom)
  refine ⟨ι, (pieceHom_injective hM hirr hbdM h hne hC hx γ).comp
    (Subtype.val_injective.comp e'.injective), fun g => ⟨?_, fun ⟨hg, hga⟩ => ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact ⟨pieceHom_smul hx γ _, (hequiv _ w).symm.trans (congrArg f (e' v).2)⟩
  · obtain ⟨g, rfl⟩ := exists_pieceHom_eq hx hg
    refine ⟨e'.symm ⟨g, hfinj ((hequiv g w).trans hga)⟩, ?_⟩
    simp [ι]

end Chambers

end LowDimensionalTopology
