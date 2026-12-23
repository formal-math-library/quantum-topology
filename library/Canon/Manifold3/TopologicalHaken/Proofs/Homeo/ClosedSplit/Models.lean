/-
Models at all vertices of a closed splitting.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallTransport
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.EdgeMarks
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Stabilisers
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeModelStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallVertexModel

/-!
# Standard models at the vertices of a closed splitting

In a rigid splitting of a whole finitely presented group whose edges are marked by the toral
model, the small vertices that are not commutative are Klein vertices and the rigid vertices
without fibre that are lattices have models with all ends glued.  With models at the vertices
with a fibre these are standard models.

## Main results

* `LowDimensionalTopology.ClosedSplit.exists_klein_model`, `LowDimensionalTopology.ClosedSplit.exists_lattice_model`
* `LowDimensionalTopology.ClosedSplit.exists_models`
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.Refuter LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.ClosedSplit

variable {O : Type} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {small : Set V}
  {fibre : V → O} (h : IsRigidSplitting (⊤ : Subgroup O) T small fibre)
  (hmark : ∀ v a, T.Adj v a → ∃ ι : TorusEnd →* O, Function.Injective ι ∧
    ∀ g, g ∈ ι.range ↔ g • v = v ∧ g • a = a)
include h hmark

/-- **A small vertex that is not commutative has the model of a Klein vertex.** -/
theorem exists_klein_model {s : V} (hs : s ∈ small)
    (hnc : ∃ g k : O, g • s = s ∧ k • s = s ∧ ¬ Commute g k) :
    ∃ M : VertexModel T (1 : O →* Multiplicative (ZMod 2)) s,
      M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 ∉ small ∧ M.vertex.fibre = 1 ∧
      M.vertex.mirrors = [] ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      (∀ e ∈ M.vertex.ends, ∀ g, g ∉ (M.vertex.mark e).range → ∀ i j, g *
        coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      ∃ ι x t, M.vertex.mark 0 = .inl ι ∧ IsKleinVertex ι.range x t ∧ ι firstVec = x ∧
        ι secondVec = t * t := by
  obtain ⟨u, w, hu, -, -, hiff, g₀, hg₀, hgu⟩ := h.small_nbrs s hs
  have hsu : T.Adj s u := (hiff u).2 (.inl rfl)
  obtain ⟨ι, hι, hmem⟩ := hmark s u hsu
  obtain ⟨m, x, t, hK, hx, ht, hrange⟩ := h.exists_klein_mark hs hsu hι hmem hnc
  have hinj : Function.Injective m := hK.injective hx ht
  have hedge : IsEdgeMark T (.inl m) u :=
    { injective := hinj
      adj := hsu
      range_iff := hrange
      cover := fun y hy => by
        rcases (hiff y).1 hy with rfl | rfl
        · exact ⟨1, one_smul _ _⟩
        · exact ⟨⟨g₀, hg₀⟩, hgu⟩ }
  obtain ⟨M, -, hends, hglued, he, hfib, hmir, hmk, hstd, hconj⟩ :=
    exists_vertexModel_klein hedge hK hx ht (χ := 1) fun _ _ => rfl
  refine ⟨M, hends, hglued, he.symm ▸ hu, hfib, hmir, hstd, hconj, ?_⟩
  rcases hm0 : M.vertex.mark 0 with ι₀ | ι₀
  · rw [hm0, MarkedEnd.map, Sum.inl.injEq] at hmk
    have hι₀ : ι₀ = M.equiv.symm.toMonoidHom.comp m :=
      MonoidHom.ext fun z => by rw [← hmk]; exact (M.equiv.symm_apply_apply _).symm
    refine ⟨ι₀, M.equiv.symm x, M.equiv.symm t, rfl, ?_, ?_, ?_⟩
    · rw [hι₀, MonoidHom.range_comp]
      exact hK.map M.equiv.symm
    · rw [hι₀, MonoidHom.comp_apply, hx]; rfl
    · rw [hι₀, MonoidHom.comp_apply, ht, ← map_mul]; rfl
  · rw [hm0, MarkedEnd.map] at hmk
    exact absurd hmk (by simp)

variable (hfin : ∃ s : Finset (V × V), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s)
  (hO : Group.IsFinitelyPresented O)
include hfin hO

/-- **A rigid vertex without fibre that is a lattice has a lattice model.** -/
theorem exists_lattice_model {v : V} (hv : v ∉ small) (hfib : fibre v = 1)
    (hlat : ∃ (ρ : stabilizer O v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
        (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Function.Injective ρ ∧
      IsTorsionFreeLattice (((⊤ : Subgroup O).subgroupOf (stabilizer O v)).map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab (((⊤ : Subgroup O).subgroupOf (stabilizer O v)).map ρ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      (∀ w, T.Adj v w → ∃ k : (⊤ : Subgroup O).subgroupOf (stabilizer O v), k ≠ 1 ∧
        fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ w, T.Adj v w → ∀ g : stabilizer O v,
        boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w))) ∧
      (∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ H : Subgroup ((⊤ : Subgroup O).subgroupOf (stabilizer O v)),
        Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ w, T.Adj v w ∧ ∀ g ∈ H, ((g : stabilizer O v) : O) • w = w) :
    ∃ M : VertexModel T (1 : O →* Multiplicative (ZMod 2)) v,
      M.glued = M.vertex.ends ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [] ∧
      (∀ e ∈ M.vertex.ends, (M.vertex.mark e).isLeft = true) ∧ IsLatticeModel M.vertex ∧
      ∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm := by
  obtain ⟨ρ, c, hρ, hΓ, htrans, hc, hequiv, hinj, hcusp⟩ := hlat
  have hedge : ∀ x y, T.Adj x y →
      Group.IsFinitelyPresented ↥(stabilizer O x ⊓ stabilizer O y) := fun x y hxy => by
    obtain ⟨ι, hι, hmem⟩ := hmark x y hxy
    have := isFinitelyPresented_torusEnd
    exact Group.IsFinitelyPresented.equiv ((MonoidHom.ofInjective hι).trans
      (MulEquiv.subgroupCongr (Subgroup.ext fun g => (hmem g).trans Iff.rfl)))
  obtain ⟨Q, ⟨φ⟩⟩ := exists_listed_stabilizer h.isTree
    (fun g _ _ hxy => h.preservesAdj g hxy) h.noInversion hfin hO hedge v
  obtain ⟨n, edge, hadj, horb, hcov⟩ := exists_edge_reps hfin v
  choose ι hι hmem using fun i => hmark v (edge i) (hadj i)
  let m : Fin n → MarkedEnd (stabilizer O v) := fun i =>
    .inl ((ι i).codRestrict _ fun z => ((hmem i _).1 ⟨z, rfl⟩).1)
  have hker : (1 : O →* Multiplicative (ZMod 2)).ker = ⊤ := MonoidHom.ker_one
  have : ((1 : O →* Multiplicative (ZMod 2)).ker.subgroupOf (stabilizer O v)).FiniteIndex := by
    rw [hker]
    exact ⟨by rw [Subgroup.top_subgroupOf, Subgroup.index_top]; exact one_ne_zero⟩
  obtain ⟨M, -, hends, hglued, hfibre, hmir, -, hmk, hlatM, hstd⟩ :=
    exists_vertexModel_lattice (χ := 1) (hker ▸ h) hv hfib ρ hρ (by rw [hker]; exact hΓ)
      (by rw [hker]; exact htrans) c
      (fun w hw => by
        obtain ⟨k, hk, hkc⟩ := hc w hw
        exact ⟨⟨k, rfl⟩, fun e => hk (Subtype.ext (congrArg Subtype.val e :)), hkc⟩)
      hequiv hinj (by rw [hker]; exact hcusp) φ m edge
      (fun i u w e => hι i (congrArg Subtype.val e))
      hadj
      (fun i g => ⟨fun ⟨z, hz⟩ => hz ▸ ((hmem i _).1 ⟨z, rfl⟩).2,
        fun hg => ((hmem i g).2 ⟨g.2, hg⟩).imp fun z hz => Subtype.ext hz⟩)
      horb hcov (fun i y => rfl) []
  refine ⟨M, hglued.trans hends.symm, hfibre, hmir, fun e he => ?_, hlatM, hstd⟩
  rw [hends, List.mem_range] at he
  obtain ⟨-, h1⟩ := hmk ⟨e, he⟩
  simp only at h1
  rcases hm : M.vertex.mark e with y | y
  · rfl
  · rw [hm] at h1
    simp [MarkedEnd.map, m] at h1

omit hfin hO in
/-- **Standard models at all vertices**, each with the data of its kind. -/
theorem exists_models (hsmul : ∀ (g : O), ∀ s ∈ small, g • s ∈ small)
    (hequiv : ∀ (g : O) v, v ∉ small →
      fibre (g • v) = g * fibre v * g⁻¹ ∨ fibre (g • v) = (g * fibre v * g⁻¹)⁻¹)
    (hnc : ∀ s ∈ small, ∃ g k : O, g • s = s ∧ k • s = s ∧ ¬ Commute g k)
    (hlat : ∀ v ∉ small, fibre v = 1 →
      ∃ M : VertexModel T (1 : O →* Multiplicative (ZMod 2)) v,
        M.glued = M.vertex.ends ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [] ∧
        (∀ e ∈ M.vertex.ends, (M.vertex.mark e).isLeft = true) ∧ IsLatticeModel M.vertex ∧
        ∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm)
    {Fib : ∀ v, VertexModel T (1 : O →* Multiplicative (ZMod 2)) v → Prop}
    (hfibred : ∀ v ∉ small, fibre v ≠ 1 →
      ∃ M : VertexModel T (1 : O →* Multiplicative (ZMod 2)) v,
        (∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm) ∧
        (∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ M.fibreVal ^ i = fibre v ^ j) ∧ Fib v M) :
    ∃ M : ∀ v, VertexModel T (1 : O →* Multiplicative (ZMod 2)) v,
      HasStandardModels M small small ∧
      (∀ v ∈ small, (M v).vertex.ends = [0] ∧ (M v).glued = [0] ∧ (M v).vertex.fibre = 1 ∧
        (M v).vertex.mirrors = [] ∧ ∃ ι x t, (M v).vertex.mark 0 = .inl ι ∧
          IsKleinVertex ι.range x t ∧ ι firstVec = x ∧ ι secondVec = t * t) ∧
      (∀ v ∉ small, fibre v = 1 → (M v).glued = (M v).vertex.ends ∧ (M v).vertex.fibre = 1 ∧
        (M v).vertex.mirrors = [] ∧ IsLatticeModel (M v).vertex) ∧
      ∀ v ∉ small, fibre v ≠ 1 → Fib v (M v) := by
  classical
  let good : ∀ v, VertexModel T (1 : O →* Multiplicative (ZMod 2)) v → Prop := fun v M =>
    if v ∈ small then
      M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 ∉ small ∧ M.vertex.fibre = 1 ∧
      M.vertex.mirrors = [] ∧
      (∀ sm : Prop, sm → IsStandardVertex { M.vertex with ends := M.glued } sm) ∧
      (∀ e ∈ M.vertex.ends, ∀ g, g ∉ (M.vertex.mark e).range → ∀ i j, g *
        coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      ∃ ι x t, M.vertex.mark 0 = .inl ι ∧ IsKleinVertex ι.range x t ∧ ι firstVec = x ∧
        ι secondVec = t * t
    else (∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm) ∧
      if fibre v = 1 then M.glued = M.vertex.ends ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [] ∧
        IsLatticeModel M.vertex
      else (∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ M.fibreVal ^ i = fibre v ^ j) ∧ Fib v M
  have hex : ∀ v, ∃ M, good v M := fun v => by
    by_cases hv : v ∈ small
    · obtain ⟨M, hM⟩ := exists_klein_model h hmark hv (hnc v hv)
      exact ⟨M, by simp only [good, if_pos hv]; exact hM⟩
    by_cases hf : fibre v = 1
    · obtain ⟨M, h1, h2, h3, -, h5, h6⟩ := hlat v hv hf
      exact ⟨M, by simp only [good, if_neg hv, if_pos hf]; exact ⟨h6, h1, h2, h3, h5⟩⟩
    · obtain ⟨M, h1, h2, h3⟩ := hfibred v hv hf
      exact ⟨M, by simp only [good, if_neg hv, if_neg hf]; exact ⟨h1, h2, h3⟩⟩
  choose M hM using hex
  have hsmall : ∀ v ∈ small, _ := fun v hv => by
    have := hM v
    simp only [good, if_pos hv] at this
    exact this
  have hbig : ∀ v ∉ small, _ := fun v hv => by
    have := hM v
    simp only [good, if_neg hv] at this
    exact this
  have hfibre1 : ∀ v ∉ small, fibre v = 1 → (M v).vertex.fibre = 1 := fun v hv hf => by
    have h1 := (hbig v hv).2
    rw [if_pos hf] at h1
    exact h1.2.1
  have hcomm : ∀ v ∉ small, ∃ i j : ℤ, i ≠ 0 ∧ (M v).fibreVal ^ i = fibre v ^ j := fun v hv => by
    by_cases hf : fibre v = 1
    · exact ⟨1, 1, one_ne_zero, by simp [VertexModel.fibreVal, hfibre1 v hv hf, hf]⟩
    · have h1 := (hbig v hv).2
      rw [if_neg hf] at h1
      obtain ⟨⟨i, j, hi, -, hij⟩, -⟩ := h1
      exact ⟨i, j, hi, hij⟩
  -- fibres of neighbours that are commensurable to theirs
  have hncp : ∀ x y (g : O), x ∉ small → y ∉ small → Neighbours T small x (g • y) →
      NoCommonPower (M x).fibreVal (g * (M y).fibreVal * g⁻¹) := by
    intro x y g hx hy hxy a b hab
    obtain ⟨i, j, hi, hij⟩ := hcomm x hx
    obtain ⟨i', j', hi', hij'⟩ := hcomm y hy
    obtain ⟨e, he⟩ : ∃ e : ℤ, fibre (g • y) ^ e = g * fibre y * g⁻¹ := by
      rcases hequiv g y hy with e | e
      · exact ⟨1, by rw [zpow_one, e]⟩
      · exact ⟨-1, by rw [e, zpow_neg_one, inv_inv]⟩
    have h1 : fibre x ^ (j * a * i') = fibre (g • y) ^ (e * j' * b * i) := by
      calc fibre x ^ (j * a * i') = ((M x).fibreVal ^ a) ^ (i * i') := by
            rw [mul_assoc, zpow_mul (fibre x), ← hij, ← zpow_mul, ← zpow_mul]
            congr 1; ring
        _ = (g * ((M y).fibreVal ^ i') ^ (b * i) * g⁻¹) := by
            rw [hab, conj_zpow, conj_zpow, ← zpow_mul, ← zpow_mul]
            congr 3; ring
        _ = fibre (g • y) ^ (e * j' * b * i) := by
            rw [hij', ← conj_zpow, ← conj_zpow, ← he, ← zpow_mul, ← zpow_mul]
            congr 1; ring
    have h2 := h.fibre_ne hxy _ _ h1
    have h3 : (M x).fibreVal ^ (a * (i * i')) = 1 := by
      rw [← h2, show j * a * i' = j * (a * i') by ring, zpow_mul (fibre x), ← hij, ← zpow_mul]
      congr 1; ring
    rcases eq_or_ne a 0 with rfl | ha
    · exact zpow_zero _
    by_contra hne
    refine hne ?_
    rw [zpow_mul] at h3
    have htf : ∀ (z : O) (k : ℤ), k ≠ 0 → z ^ k = 1 → z = 1 := fun z k hk hz => by
      refine h.torsionFree z (Subgroup.mem_top _) k.natAbs (Int.natAbs_pos.2 hk) ?_
      rcases Int.natAbs_eq k with e | e <;> rw [e] at hz
      · exact_mod_cast hz
      · rw [zpow_neg, inv_eq_one] at hz
        exact_mod_cast hz
    exact htf _ _ (mul_ne_zero hi hi') h3
  refine ⟨M, ?_, fun v hv => ?_, fun v hv hf => ?_, fun v hv hf => ?_⟩
  · exact
    { standard := fun x => by
        by_cases hx : x ∈ small
        · exact (hsmall x hx).2.2.2.2.2.1 _ hx
        · exact (hbig x hx).1 _ hx
      smul_mem := hsmul
      small_end := fun x hx => by
        obtain ⟨he, hg, hr, -⟩ := hsmall x hx
        exact ⟨0, he, by simp [hg], hr⟩
      klein_conj := fun x hx _ => (hsmall x hx).2.2.2.2.2.2.1
      fibre_ne := fun x y g hx hy hxy => by
        refine hncp x y g hx hy ⟨hx, fun hm => hy ?_, .inl hxy⟩
        simpa using hsmul g⁻¹ _ hm
      fibre_ne_small := fun x s g hx hs hxs _ => by
        obtain ⟨-, hg, -, -, -, -, -, ι, a, t, hι, -⟩ := hsmall s hs
        refine ⟨hs, fun e he => ?_, fun k hk hkx => ?_⟩
        · rw [hg, List.mem_singleton] at he
          rw [he, hι]
          rfl
        · refine hncp x x k hx hx ⟨hx, fun hm => hx ?_, .inr ⟨Ne.symm hkx, g • s, hsmul g s hs,
            hxs.symm, ?_⟩⟩
          · simpa using hsmul k⁻¹ _ hm
          · have := h.preservesAdj k hxs.symm
            rwa [hk] at this }
  · obtain ⟨h1, h2, -, h4, h5, -, -, h8⟩ := hsmall v hv
    exact ⟨h1, h2, h4, h5, h8⟩
  · have h1 := (hbig v hv).2
    rw [if_pos hf] at h1
    exact h1
  · have h1 := (hbig v hv).2
    rw [if_neg hf] at h1
    exact h1.2

end LowDimensionalTopology.ClosedSplit

end
