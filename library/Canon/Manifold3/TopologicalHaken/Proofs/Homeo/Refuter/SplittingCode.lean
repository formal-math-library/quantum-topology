/-
The code of a rigid splitting with models of the kinds at its vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardModels

/-!
# Codes of rigid splittings

Let each small vertex of a rigid splitting with finitely many orbits of edges have a small model,
of Klein type exactly without odd elements, and each other vertex a standard model of one of the
three rigid kinds.  Then the models are standard, the acting group has a code modelled on them
and the code passes the test of the four kinds at its vertices.

## Main results

* `LowDimensionalTopology.Refuter.exists_modelledCode_of_splitting`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting MulAction

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- **A rigid splitting with models of the kinds has a code that passes the test of the kinds.** -/
theorem exists_modelledCode_of_splitting {O : Type} [Group O] {X : Type} [MulAction O X]
    {T : SimpleGraph X} {χ : O →* Multiplicative (ZMod 2)} {small : Set X} {fibre : X → O}
    (h : IsRigidSplitting χ.ker T small fibre)
    (hfin : ∃ s : Finset (X × X), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s)
    (hsmall : ∀ s ∈ small, ∃ M : VertexModel T χ s, M.vertex.ends = [0] ∧ M.glued = [0] ∧
      (∀ p : Prop, p → IsStandardVertex { M.vertex with ends := M.glued } p) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer O s, χ g = 1) ∧
      ((∀ g : stabilizer O s, χ g = 1) → ∀ e ∈ M.vertex.ends, ∀ g,
        g ∉ (M.vertex.mark e).range → ∀ i j,
          g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      (((∀ g : stabilizer O s, χ g = 1) ∧ (M.vertex.mark 0).isLeft = true) ∨
        ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
          ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 → k * z * k⁻¹ = c * z * c⁻¹))
    (hrigid : ∀ v ∉ small, ∃ M : VertexModel T χ v,
      (∀ p : Prop, ¬ p → IsStandardVertex { M.vertex with ends := M.glued } p) ∧
      (IsLatticeKindModel M ∨ IsVerticalKindModel M ∨ IsHorizontalKindModel M)) :
    ∃ (M : ∀ x, VertexModel T χ x) (c : PieceCode)
      (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
      (Ψ : listedGroup c.1.toGraphCode.presentation ≃* O)
      (pos : Fin c.1.toGraphCode.numVertices → X),
      IsModelledCode M small {x | ∀ g : stabilizer O x, χ g = 1} c χc m Ψ pos ∧
      ∃ κs, allKinds.vertexTest c κs = true := by
  classical
  choose M hM using fun x => show ∃ M : VertexModel T χ x,
      IsStandardVertex { M.vertex with ends := M.glued } (x ∈ small) ∧
      IsKindModel M small {x | ∀ g : stabilizer O x, χ g = 1} ∧
      (x ∈ small → (M.vertex.ends = [0] ∧ M.glued = [0]) ∧
        ((∀ g : stabilizer O x, χ g = 1) → ∀ e ∈ M.vertex.ends, ∀ g,
          g ∉ (M.vertex.mark e).range → ∀ i j,
            g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
        (((∀ g : stabilizer O x, χ g = 1) ∧ (M.vertex.mark 0).isLeft = true) ∨
          ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
            ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 →
              k * z * k⁻¹ = c * z * c⁻¹)) by
    by_cases hx : x ∈ small
    · obtain ⟨M, he, hg, hstd, hkind, hklein, hconj⟩ := hsmall x hx
      exact ⟨M, hstd _ hx, .inl ⟨hx, hkind⟩, fun _ => ⟨⟨he, hg⟩, hklein, hconj⟩⟩
    · obtain ⟨M, hstd, hkind⟩ := hrigid x hx
      exact ⟨M, hstd _ hx, .inr ⟨hx, hkind⟩, fun h' => absurd h' hx⟩
  have hmodels : HasStandardModels M small {x | ∀ g : stabilizer O x, χ g = 1} :=
    hasStandardModels_of_isRigidSplitting h (fun x => (hM x).1)
      (fun x hx => ⟨0, ((hM x).2.2 hx).1.1, by simp [((hM x).2.2 hx).1.2]⟩)
      (fun x hx => ((hM x).2.2 hx).2.1)
      fun x hx e he => by
        obtain rfl : e = 0 := by simpa [((hM x).2.2 hx).1.2] using he
        exact ((hM x).2.2 hx).2.2
  obtain ⟨c, χc, m, Ψ, pos, hc⟩ :=
    exists_modelledCode h.isTree h.preservesAdj h.noInversion hfin hmodels
  exact ⟨M, c, χc, m, Ψ, pos, hc, hc.exists_vertexTest fun x => (hM x).2.1⟩

end LowDimensionalTopology.Refuter

end
