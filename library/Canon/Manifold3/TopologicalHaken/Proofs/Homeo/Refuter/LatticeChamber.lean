/-
Lattice vertices of mirrored splittings.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Stabilisers
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeModelStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeReflections

/-!
# Lattice vertices of mirrored splittings

Let a rigid vertex without fibre of a rigid splitting act as a lattice with the edges at the
vertex as its cusps, and let the edge groups have even marked ends.  Then the vertex has a lattice
model with all ends glued and one reflection for each class of odd involutions.

## Main results

* `LowDimensionalTopology.Refuter.isFinitelyPresented_annulusEnd`.
* `LowDimensionalTopology.Refuter.exists_latticeKindModel`.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel DihedralGroup
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- The annular model is finitely presented. -/
theorem isFinitelyPresented_annulusEnd : Group.IsFinitelyPresented AnnulusEnd := by
  let e : Multiplicative ℤ ≃* Fibred.dihedralParity.ker :=
    { toFun := fun a => ⟨r (show ZMod 0 from a.toAdd), rfl⟩
      invFun := fun z => match z.1 with
        | r i => Multiplicative.ofAdd (show ℤ from i)
        | sr _ => 1
      left_inv := fun _ => rfl
      right_inv := fun z => by
        obtain ⟨i | i, hz⟩ := z
        · rfl
        · exact absurd (MonoidHom.mem_ker.1 hz)
            (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
      map_mul' := fun a b => Subtype.ext (r_mul_r _ _).symm }
  have := Group.IsFinitelyPresented.equiv e
  have : Group.IsFinitelyPresented (DihedralGroup 0) :=
    Group.IsFinitelyPresented.of_ker_of_surjective Fibred.dihedralParity fun a => by
      rcases (show ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 by decide) a
        with rfl | rfl
      exacts [⟨1, map_one _⟩, ⟨sr 0, rfl⟩]
  let p : Multiplicative ℤ × DihedralGroup 0 →* DihedralGroup 0 := MonoidHom.snd _ _
  let e' : Multiplicative ℤ ≃* p.ker :=
    { toFun := fun a => ⟨(a, 1), rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.1 z.2).symm)
      map_mul' := fun a b => Subtype.ext (Prod.ext rfl (one_mul 1).symm) }
  have := Group.IsFinitelyPresented.equiv e'
  exact Group.IsFinitelyPresented.of_ker_of_surjective p Prod.snd_surjective

variable {O : Type} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}
  {χ : O →* Multiplicative (ZMod 2)} {small : Set V} {fibre : V → O}

/-- An even marked group of an edge gives an even mark of it in the stabiliser of either vertex. -/
theorem exists_mark_stabilizer {v a : V} {μ : MarkedEnd O} (hμ : μ.Injective)
    (hr : μ.range = stabilizer O v ⊓ stabilizer O a) (hev : IsEvenEnd χ μ) :
    ∃ m : MarkedEnd (stabilizer O v), m.Injective ∧
      (∀ g : stabilizer O v, g ∈ m.range ↔ (g : O) • a = a) ∧
      IsEvenEnd (χ.comp (stabilizer O v).subtype) m := by
  have hmem : ∀ g, g ∈ μ.range ↔ g • v = v ∧ g • a = a := fun g => by
    rw [hr, Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff]
  rcases μ with f | f
  · exact ⟨.inl (f.codRestrict _ fun z => ((hmem _).1 ⟨z, rfl⟩).1),
      fun x y e => hμ (congrArg Subtype.val e),
      fun g => ⟨fun ⟨z, hz⟩ => hz ▸ ((hmem _).1 ⟨z, rfl⟩).2,
        fun hg => ((hmem g).2 ⟨g.2, hg⟩).imp fun z hz => Subtype.ext hz⟩, hev⟩
  · exact ⟨.inr (f.codRestrict _ fun z => ((hmem _).1 ⟨z, rfl⟩).1),
      fun x y e => hμ (congrArg Subtype.val e),
      fun g => ⟨fun ⟨z, hz⟩ => hz ▸ ((hmem _).1 ⟨z, rfl⟩).2,
        fun hg => ((hmem g).2 ⟨g.2, hg⟩).imp fun z hz => Subtype.ext hz⟩, hev⟩

/-- **A rigid vertex without fibre that is a lattice has a model of a lattice kind.** -/
theorem exists_latticeKindModel (h : IsRigidSplitting χ.ker T small fibre) {v : V}
    (hv : v ∉ small) (hfib : fibre v = 1)
    (hfinE : ∃ s : Finset (V × V), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s)
    (hO : Group.IsFinitelyPresented O)
    (hmark : ∀ x y, T.Adj x y → ∃ μ : MarkedEnd O, μ.Injective ∧
      μ.range = stabilizer O x ⊓ stabilizer O y ∧ IsEvenEnd χ μ)
    (hlat : (χ.ker.subgroupOf (stabilizer O v)).FiniteIndex ∧
      ∃ (ρ : stabilizer O v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
        (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Function.Injective ρ ∧
      IsTorsionFreeLattice ((χ.ker.subgroupOf (stabilizer O v)).map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab ((χ.ker.subgroupOf (stabilizer O v)).map ρ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      (∀ w, T.Adj v w → ∃ k : χ.ker.subgroupOf (stabilizer O v), k ≠ 1 ∧
        fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ w, T.Adj v w → ∀ g : stabilizer O v,
        boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w))) ∧
      (∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ H : Subgroup (χ.ker.subgroupOf (stabilizer O v)),
        Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ w, T.Adj v w ∧ ∀ g ∈ H, ((g : stabilizer O v) : O) • w = w) :
    ∃ M : VertexModel T χ v, M.glued = M.vertex.ends ∧ IsLatticeKindModel M ∧
      ∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm := by
  obtain ⟨hfi, ρ, c, hρ, hΓ, htrans, hc, hequiv, hinj, hcusp⟩ := hlat
  have hedge : ∀ x y, T.Adj x y →
      Group.IsFinitelyPresented ↥(stabilizer O x ⊓ stabilizer O y) := fun x y hxy => by
    obtain ⟨μ, hμ, hr, -⟩ := hmark x y hxy
    rw [← hr]
    rcases μ with f | f
    · have := ClosedSplit.isFinitelyPresented_torusEnd
      exact Group.IsFinitelyPresented.equiv (MonoidHom.ofInjective hμ)
    · have := isFinitelyPresented_annulusEnd
      exact Group.IsFinitelyPresented.equiv (MonoidHom.ofInjective hμ)
  obtain ⟨Q, ⟨φ⟩⟩ := ClosedSplit.exists_listed_stabilizer h.isTree
    (fun g _ _ hxy => h.preservesAdj g hxy) h.noInversion hfinE hO hedge v
  obtain ⟨n, edge, hadj, horb, hcov⟩ := ClosedSplit.exists_edge_reps hfinE v
  choose μ hμ hr hev using fun i => hmark v (edge i) (hadj i)
  choose m hm hrange hmev using fun i => exists_mark_stabilizer (hμ i) (hr i) (hev i)
  obtain ⟨refl, -, hodd, hall⟩ := exists_reflectionList (χ := χ) hρ hΓ htrans φ
  obtain ⟨M, -, hends, hglued, hfibre, hmir, hval, -, hlatM, hstd⟩ :=
    exists_vertexModel_lattice h hv hfib ρ hρ hΓ htrans c hc hequiv hinj hcusp φ m edge hm hadj
      hrange (fun i j g e => horb i j g e) hcov hmev refl
  have hge : M.glued = M.vertex.ends := hglued.trans hends.symm
  refine ⟨M, hge, ⟨hfibre, hlatM, fun e he => (hstd False not_false).evenEnd e (hge.symm ▸ he),
    (hstd False not_false).torsionFree, fun g hg hgo => ?_, fun j hj => ?_⟩, hstd⟩
  · obtain ⟨r, hr', hconj⟩ := hall (M.equiv g) (by rw [← map_mul, hg, map_one])
      (by rwa [← M.parity_eq])
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
    refine ⟨j, hmir ▸ List.mem_range.2 hj, ?_⟩
    rw [← List.getD_eq_getElem _ (1 : stabilizer O v) hj, ← hval j hj] at hconj
    simpa using M.equiv.symm.toMonoidHom.map_isConj hconj
  · rw [hmir, List.mem_range] at hj
    obtain ⟨h1, h2⟩ := hodd _ (List.getElem_mem hj)
    rw [← List.getD_eq_getElem _ (1 : stabilizer O v) hj, ← hval j hj] at h1 h2
    exact ⟨M.equiv.injective (by rw [map_mul, h1, map_one]), by rwa [M.parity_eq]⟩

end LowDimensionalTopology.Refuter

end
