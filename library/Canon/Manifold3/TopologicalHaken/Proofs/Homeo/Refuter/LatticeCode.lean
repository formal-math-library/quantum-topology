/-
Codes of groups that are lattices without cusps.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.ClosedVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Cover
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeKindExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeReflections

/-!
# Codes of lattices without cusps

A listed group with a parity whose kernel acts faithfully as a lattice without free abelian
subgroups of rank two fixes the vertex of the tree with one vertex.  Its model has no ends and
lists one reflection of each class, so the group has a code of a piece with a single vertex, which
passes the test of lattice vertices.

## Main results

* `LowDimensionalTopology.Refuter.exists_latticeCode`, `LowDimensionalTopology.Refuter.exists_closed_latticeCode`.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **A lattice without cusps has a code that passes the test of lattice vertices.** -/
theorem exists_latticeCode {O : Type} [Group O] {Q : Presentation} (φ : listedGroup Q ≃* O)
    (χ : O →* Multiplicative (ZMod 2)) [χ.ker.FiniteIndex]
    (htf : ∀ g ∈ χ.ker, IsOfFinOrder g → g = 1)
    {ρ : O →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice (χ.ker.map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab (χ.ker.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    (hZ : ∀ H ≤ χ.ker, IsEmpty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ (C : PieceCode) (χc : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (Ψ : listedGroup C.1.toGraphCode.presentation ≃* O),
      C.isStandard = true ∧ IsCodeParity C χc ∧ (∀ g, χ (Ψ g) = χc g) ∧
      ∀ v : Fin C.1.toGraphCode.numVertices, ∃ κ, latticeKindTest C v κ = true := by
  classical
  -- the action on a single vertex
  let : MulAction O PUnit := { smul := fun _ _ => ⟨⟩, one_smul := fun _ => rfl,
                                mul_smul := fun _ _ _ => rfl }
  let T : SimpleGraph PUnit := ⊥
  have hstab : ∀ x : PUnit, stabilizer O x = ⊤ := fun x => Subgroup.ext fun g => by simp
  let s : ∀ x : PUnit, O ≃* stabilizer O x := fun x =>
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr (hstab x).symm)
  have hs : ∀ x g, ((s x g : stabilizer O x) : O) = g := fun _ _ => rfl
  let φs : ∀ x : PUnit, listedGroup Q ≃* stabilizer O x := fun x => φ.trans (s x)
  have hrefl : ∀ x : PUnit, ∃ refl : List (stabilizer O x),
      (∀ r ∈ refl, r * r = 1 ∧ χ r ≠ 1) ∧
      ∀ g : stabilizer O x, g * g = 1 → χ g ≠ 1 → ∃ r ∈ refl, IsConj g r := fun x => by
    let K : Subgroup (stabilizer O x) := χ.ker.comap (s x).symm.toMonoidHom
    have : K.Normal := inferInstanceAs (χ.ker.comap _).Normal
    have : K.FiniteIndex := ⟨by
      rw [Subgroup.index_comap_of_surjective _ (s x).symm.surjective]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
    have hmap : K.map (ρ.comp (s x).symm.toMonoidHom) = χ.ker.map ρ := by
      rw [← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective (s x).symm.surjective]
    obtain ⟨refl, -, hodd, hall⟩ := exists_reflectionList (χ := χ) (K := K)
      (ρ := ρ.comp (s x).symm.toMonoidHom) (hρ.comp (s x).symm.injective) (hmap ▸ hΓ)
      (hmap ▸ htrans) (φs x)
    exact ⟨refl, hodd, hall⟩
  choose refl hrodd hall using hrefl
  choose M _ hglued hends hfib hmir _ hval using fun x : PUnit =>
    exists_vertexModel_of_edgeMarks (T := T) (χ := χ) (φs x) (n := 0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun z hz => absurd hz (by simp [T])) (refl x)
  -- each model is a standard lattice model
  have hlat : ∀ x, IsLatticeModel (M x).vertex ∧ (M x).vertex.ends = [] ∧
      IsStandardVertex { (M x).vertex with ends := (M x).glued } (x ∈ (∅ : Set PUnit)) :=
    fun x => by
    have hpar : ∀ g, (M x).vertex.parity g = 1 ↔ ((M x).equiv g : O) ∈ χ.ker := fun g => by
      rw [(M x).parity_eq, MonoidHom.mem_ker]
    have hnil : (M x).vertex.ends = [] := by rw [hends]; rfl
    obtain ⟨k, E, hE, hm, hstd⟩ := Doubling.exists_standard_closedVertex htf hρ hΓ htrans hZ
      ((M x).equiv.trans (s x).symm) (Y := (M x).vertex) (sm := x ∈ (∅ : Set PUnit)) id hpar
      (hfib x) hnil
    have hker : (M x).vertex.parity.ker.map (ρ.comp ((M x).equiv.trans (s x).symm).toMonoidHom) =
        χ.ker.map ρ := by
      rw [show (M x).vertex.parity.ker = χ.ker.comap ((M x).equiv.trans (s x).symm).toMonoidHom
        from Subgroup.ext fun g => hpar g, ← Subgroup.map_map,
        Subgroup.map_comap_eq_self_of_surjective ((M x).equiv.trans (s x).symm).surjective]
    have : (M x).vertex.parity.ker.FiniteIndex := ⟨by
      rw [show (M x).vertex.parity.ker = χ.ker.comap ((M x).equiv.trans (s x).symm).toMonoidHom
        from Subgroup.ext fun g => hpar g,
        Subgroup.index_comap_of_surjective _ ((M x).equiv.trans (s x).symm).surjective]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
    refine ⟨⟨this, k, E, _, hE, hker ▸ htrans, hm⟩, hnil, ?_⟩
    rw [show (M x).glued = (M x).vertex.ends by rw [hglued, hends]]
    exact hstd
  have hM : HasStandardModels M (∅ : Set PUnit) ∅ :=
    { standard := fun x => (hlat x).2.2
      smul_mem := fun _ _ h => h
      small_end := fun _ h => absurd h id
      klein_conj := fun _ h => absurd h id
      fibre_ne := fun x y g _ _ h => absurd h (by simp [T])
      fibre_ne_small := fun _ _ _ _ h => absurd h id }
  have hT : T.IsTree := ⟨SimpleGraph.Connected.mk (fun x y => Subsingleton.elim x y ▸ .refl _),
    SimpleGraph.isAcyclic_bot⟩
  obtain ⟨C, χc, m, Ψ, pos, hC⟩ := exists_modelledCode hT (fun g _ _ h => absurd h (by simp [T]))
    (fun g _ _ h => absurd h (by simp [T])) ⟨∅, fun x y h => absurd h (by simp [T])⟩ hM
  refine ⟨C, χc, Ψ, hC.isStandard, hC.isCodeParity, hC.parity_eq, fun v => ?_⟩
  refine hC.exists_latticeKindTest id (hfib _) (hlat _).1
    (fun e he => absurd he (by simp [(hlat (pos v)).2.1])) (fun g hg hfin => ?_)
    (fun g hg hodd => ?_) fun j hj => ?_
  · exact (hlat (pos v)).2.2.torsionFree g hg hfin
  · obtain ⟨r, hr, hconj⟩ := hall (pos v) ((M _).equiv g)
      (by rw [← map_mul, hg, map_one]) (by rwa [← (M _).parity_eq])
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    refine ⟨j, (hmir (pos v)) ▸ List.mem_range.2 hj, ?_⟩
    rw [← List.getD_eq_getElem _ (1 : stabilizer O (pos v)) hj, ← hval (pos v) j hj] at hconj
    simpa using (M _).equiv.symm.toMonoidHom.map_isConj hconj
  · rw [hmir, List.mem_range] at hj
    obtain ⟨hsq, hodd⟩ := hrodd (pos v) _ (List.getElem_mem hj)
    rw [← List.getD_eq_getElem _ (1 : stabilizer O (pos v)) hj, ← hval (pos v) j hj] at hsq hodd
    exact ⟨(M (pos v)).equiv.injective (by rw [map_mul, hsq, map_one]),
      by rwa [(M (pos v)).parity_eq]⟩

/-- **A closed piece with a cocompact lattice for its group has a lattice code** of trivial
parity. -/
theorem exists_closed_latticeCode {x : PieceInput} (hx : IsPiece x)
    (hs : ListedGroup.sideList x.1 = []) {z : x.space}
    {ρ : FundamentalGroup x.space z →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ) (hΓ : IsTorsionFreeLattice ρ.range)
    (htrans : ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
      ∃ v, ∀ p, a (g p) = similarity 1 one_pos (.refl ℝ _) v (a p))
    (hZ : ∀ H : Subgroup (FundamentalGroup x.space z),
      IsEmpty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ C : PieceCode, C.isStandard = true ∧ IsCodeParity C 1 ∧
      Nonempty (listedGroup C.1.toGraphCode.presentation ≃* FundamentalGroup x.space z) ∧
      ∀ v : Fin C.1.toGraphCode.numVertices, ∃ κ, latticeKindTest C v κ = true := by
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨φ⟩ := nonempty_pieceGroup_mulEquiv hx hs hP z
  have hker : (1 : FundamentalGroup x.space z →* Multiplicative (ZMod 2)).ker.map ρ = ρ.range := by
    rw [MonoidHom.ker_one, MonoidHom.range_eq_map]
  have : (1 : FundamentalGroup x.space z →* Multiplicative (ZMod 2)).ker.FiniteIndex := by
    rw [MonoidHom.ker_one]
    infer_instance
  obtain ⟨C, χc, Ψ, hC, hχ, hpar, hkind⟩ := exists_latticeCode φ
    (1 : FundamentalGroup x.space z →* Multiplicative (ZMod 2))
    (fun g _ hfin => by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      by_contra hg
      exact pow_ne_one hΓ.free ⟨g, rfl⟩ (fun h => hg (hρ (h.trans (map_one ρ).symm))) hn.ne'
        (by rw [← map_pow, hpow, map_one]))
    hρ (hker ▸ hΓ) (hker ▸ htrans) fun H _ => hZ H
  obtain rfl : χc = 1 := MonoidHom.ext fun g => (hpar g).symm
  exact ⟨C, hC, hχ, ⟨Ψ⟩, hkind⟩

end LowDimensionalTopology.Refuter
