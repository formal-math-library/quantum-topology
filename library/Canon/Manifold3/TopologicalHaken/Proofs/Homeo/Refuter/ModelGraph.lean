/-
The marked code of the graph of groups of an action with models at its vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Existence
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Layout
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Numbering
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ExactGluing

/-!
# The marked code of models at the vertices

An action on a tree has positions and darts.  With models at the vertices the elements of the
darts can be chosen to glue the marked ends exactly, and after moving the positions along the
spanning tree the marked code of the models presents the acting group.

## Main definitions

* `LowDimensionalTopology.Refuter.IsEdgeChoice`.

## Main results

* `LowDimensionalTopology.Refuter.exists_edgeChoice`, `LowDimensionalTopology.Refuter.exists_markedCode`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphGroup MulAction
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [_root_.Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {V D : Type}

/-- The ends of the darts and elements that glue them exactly. -/
structure IsEdgeChoice (M : ∀ x, VertexModel T χ x) (pos : V → X) (src : D → V) (rev : D → D)
    (endAt : D → ℕ) (g : D → O) : Prop where
  /-- The end of a dart is glued at its start. -/
  mem : ∀ d, endAt d ∈ (M (pos (src d))).glued
  /-- Different darts at a vertex have different ends. -/
  inj : ∀ d d', src d = src d' → endAt d = endAt d' → d = d'
  /-- Every glued end has a dart. -/
  surj : ∀ v, ∀ e ∈ (M (pos v)).glued, ∃ d, src d = v ∧ endAt d = e
  /-- Opposite darts have inverse elements. -/
  rev_eq : ∀ d, g (rev d) = (g d)⁻¹
  /-- The elements glue exactly. -/
  gluing : ∀ d, ∃ C, IsExactGluing (M (pos (src d))) (M (pos (src (rev d)))) (endAt d)
    (endAt (rev d)) (g d) C

/-- **Darts at positions have ends and exact elements.** -/
theorem exists_edgeChoice (M : ∀ x, VertexModel T χ x) {m : ℕ} (pos : V → X) (src : Fin m → V)
    (rev : Fin m → Fin m) (elem : Fin m → O) (hrev : ∀ d, rev (rev d) = d)
    (hne : ∀ d, rev d ≠ d) (helem : ∀ d, elem (rev d) = (elem d)⁻¹)
    (hadj : ∀ d, T.Adj (pos (src d)) (elem d • pos (src (rev d))))
    (hcover : ∀ v x, T.Adj (pos v) x → ∃ d, src d = v ∧
      ∃ g : O, g • pos v = pos v ∧ g • elem d • pos (src (rev d)) = x)
    (hinj : ∀ d d' (g : O), src d = src d' → g • pos (src d) = pos (src d) →
      g • elem d • pos (src (rev d)) = elem d' • pos (src (rev d')) → d = d') :
    ∃ endAt g, IsEdgeChoice M pos src rev endAt g := by
  classical
  choose endAt hend a ha using fun d => (M (pos (src d))).orbit_cover _ (hadj d)
  have hat : ∀ d v (hv : src d = v), endAt d ∈ (M (pos v)).glued ∧
      ∃ h : O, h • pos v = pos v ∧ h • (M (pos v)).edge (endAt d) =
        elem d • pos (src (rev d)) := by
    rintro d _ rfl
    exact ⟨hend d, _, ((M _).equiv (a d)).2, ha d⟩
  have hbase : ∀ d, ∃ g C, IsExactGluing (M (pos (src d))) (M (pos (src (rev d)))) (endAt d)
      (endAt (rev d)) g C := fun d => by
    let h : O := (M (pos (src d))).equiv (a d)
    let k : O := (M (pos (src (rev d)))).equiv (a (rev d))
    have hh : h • pos (src d) = pos (src d) := ((M _).equiv (a d)).2
    have hk : k • pos (src (rev d)) = pos (src (rev d)) := ((M _).equiv (a (rev d))).2
    refine exists_isExactGluing (hend d) (hend (rev d)) (g₀ := h⁻¹ * elem d * k) ?_ ?_
    · rw [mul_smul, mul_smul, hk, inv_smul_eq_iff]
      exact (ha d).symm
    · rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, hh, inv_smul_eq_iff]
      have := ha (rev d)
      rw [helem, hrev] at this
      exact this.symm
  choose g₀ C₀ hg₀ using hbase
  let g : Fin m → O := fun d => if d < rev d then g₀ d else (g₀ (rev d))⁻¹
  refine ⟨endAt, g, hend, fun d d' hd he => ?_, fun v e he => ?_, fun d => ?_, fun d => ?_⟩
  · obtain ⟨-, h', hh', he'⟩ := hat d' _ hd.symm
    obtain ⟨-, h, hh, he''⟩ := hat d _ rfl
    refine hinj d d' (h' * h⁻¹) hd ?_ ?_
    · rw [mul_smul, inv_smul_eq_iff.2 hh.symm, hh']
    · rw [← he'', mul_smul, inv_smul_smul, he, he']
  · obtain ⟨d, hd, g, hg, hgd⟩ := hcover v _ ((M (pos v)).adj e he)
    obtain ⟨hmem, h, hh, hedge⟩ := hat d v hd
    obtain ⟨z, hz⟩ := (M (pos v)).equiv.surjective ⟨g * h, by
      rw [mem_stabilizer_iff, mul_smul, hh, hg]⟩
    refine ⟨d, hd, (M (pos v)).orbit_inj _ hmem _ he z ?_⟩
    rw [hz, Subgroup.coe_mk, mul_smul, hedge, hgd]
  · rcases lt_or_gt_of_ne (hne d).symm with h | h
    · simp [g, hrev, h, not_lt.2 h.le]
    · simp [g, hrev, h, not_lt.2 h.le]
  · rcases lt_or_gt_of_ne (hne d).symm with h | h
    · exact ⟨_, by simpa [g, h] using hg₀ d⟩
    · have := (hg₀ (rev d)).symm
      rw [hrev] at this
      exact ⟨_, by simpa [g, not_lt.2 h.le] using this⟩

/-- Elements that take the darts of a spanning tree to the identity. -/
theorem exists_reroot {root : V} {rank : V → ℕ} {src : D → V} (parent : ∀ v, v ≠ root → D)
    (hrank : ∀ v h, rank (src (parent v h)) < rank v) (g : D → O) :
    ∃ k : V → O, ∀ v h, k (src (parent v h)) * g (parent v h) = k v := by
  classical
  let k : V → O := (measure rank).wf.fix fun v ih =>
    if h : v = root then 1 else ih _ (hrank v h) * g (parent v h)
  refine ⟨k, fun v h => ?_⟩
  conv_rhs => rw [show k = (measure rank).wf.fix _ from rfl, WellFounded.fix_eq, dif_neg h]

variable {M : ∀ x, VertexModel T χ x}

/-- The number of a glued end of a dart among the ends of its vertex. -/
def endPlace (M : ∀ x, VertexModel T χ x) (pos : V → X) (src : D → V) (endAt : D → ℕ) (d : D) :
    ℕ :=
  (M (pos (src d))).vertex.ends.idxOf (endAt d)

/-- **The marked code of exactly glued models presents the acting group.** -/
theorem exists_markedCode [Finite V] [Finite D] {pos : V → X} {src : D → V} {rev : D → D}
    {endAt : D → ℕ} {g : D → O} (hchoice : IsEdgeChoice M pos src rev endAt g)
    {root : V} {rank : V → ℕ} (parent : ∀ v, v ≠ root → D)
    (hpar : ∀ v h, src (rev (parent v h)) = v) (hrank : ∀ v h, rank (src (parent v h)) < rank v)
    (hrev : ∀ d, rev (rev d) = d) (hne : ∀ d, rev d ≠ d) (hT : T.IsTree)
    (hadj : ∀ (a : O) {x y : X}, T.Adj x y → T.Adj (a • x) (a • y))
    (hpos : ∀ v w (a : O), a • pos v = pos w → v = w) (hcov : ∀ x, ∃ v, ∃ a : O, a • pos v = x) :
    ∃ (c : MarkedCode) (eV : Fin c.toGraphCode.numVertices ≃ V)
      (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1)))
      (ψ : ∀ v : Fin c.toGraphCode.numVertices,
        listedGroup (c.toGraphCode.vertex v) ≃* listedGroup (M (pos (eV v))).presentation)
      (k : V → O) (Ψ : listedGroup c.toGraphCode.presentation ≃* O),
      c.isWellFormed = true ∧ c.HasMarks m ∧
      (∀ v : Fin c.toGraphCode.numVertices,
        c.toGraphCode.vertex v = (M (pos (eV v))).presentation) ∧
      (∀ (v : Fin c.toGraphCode.numVertices) w, ψ v (listedVal _ w) = listedVal _ w) ∧
      (∀ (v : Fin c.toGraphCode.numVertices) a, Ψ (c.toGraphCode.incl v a) =
        k (eV v) * ((M (pos (eV v))).equiv (ψ v a) : O) * (k (eV v))⁻¹) ∧
      (∀ w, c.numEnds (eV.symm w) = (M (pos w)).vertex.ends.length) ∧
      (∀ (v : Fin c.toGraphCode.numVertices), ∀ i < c.numEnds v,
        (M (pos (eV v))).vertex.mark ((M (pos (eV v))).vertex.ends.getD i 0) =
          (m (v, i)).map (ψ v).toMonoidHom) ∧
      (∀ w, ∀ i < (M (pos w)).vertex.ends.length,
        (c.endWords (eV.symm w, i)).1 =
          ((M (pos w)).vertex.mark ((M (pos w)).vertex.ends.getD i 0)).isRight) ∧
      (∀ w, ∀ i < (M (pos w)).vertex.ends.length,
        c.endNumber (eV.symm w, i) ∈ c.gluedEnds ↔
          (M (pos w)).vertex.ends.getD i 0 ∈ (M (pos w)).glued) ∧
      (∀ δ ∈ c.2.flatMap fun d => [d, ((d.1.2, d.1.1), constantsInv d.2)], ∃ d a,
        δ.1 = (((eV.symm (src d) : ℕ), endPlace M pos src endAt d),
          ((eV.symm (src (rev d)) : ℕ), endPlace M pos src endAt (rev d))) ∧
        IsExactGluing (M (pos (src d))) (M (pos (src (rev d)))) (endAt d) (endAt (rev d)) a
          δ.2) ∧
      ∀ d, ∃ δ ∈ c.2.flatMap fun d => [d, ((d.1.2, d.1.1), constantsInv d.2)],
        δ.1 = (((eV.symm (src d) : ℕ), endPlace M pos src endAt d),
          ((eV.symm (src (rev d)) : ℕ), endPlace M pos src endAt (rev d))) := by
  classical
  obtain ⟨k, hk⟩ := exists_reroot parent hrank g
  choose C hC₀ using hchoice.gluing
  have hC : ∀ d v w, src d = v → src (rev d) = w →
      IsExactGluing (M (pos v)) (M (pos w)) (endAt d) (endAt (rev d)) (g d) (C d) := by
    rintro d _ _ rfl rfl
    exact hC₀ d
  have hmem : ∀ d v, src d = v → endAt d ∈ (M (pos v)).glued := by
    rintro d _ rfl
    exact hchoice.mem d
  have hplace : ∀ d v, src d = v → endPlace M pos src endAt d < (M (pos v)).vertex.ends.length ∧
      (M (pos v)).vertex.ends.getD (endPlace M pos src endAt d) 0 = endAt d := by
    rintro d _ rfl
    have h := List.idxOf_lt_length_iff.2 ((M _).glued_subset _ (hchoice.mem d))
    exact ⟨h, by rw [endPlace, List.getD_eq_getElem _ _ h, List.getElem_idxOf]⟩
  -- the layout
  let L : Layout O T V D :=
    { pos := fun v => k v • pos v
      root := root
      rank := rank
      src := src
      rev := rev
      elem := fun d => k (src d) * g d * (k (src (rev d)))⁻¹
      parent := parent
      rev_rev := hrev
      rev_ne := hne
      elem_rev := fun d => by
        simp only [hrev, hchoice.rev_eq, mul_inv_rev, inv_inv, mul_assoc]
      src_rev_parent := hpar
      rank_parent := hrank
      elem_parent := fun v h => by rw [hpar, hk, mul_inv_cancel]
      adj := fun d => by
        rw [mul_smul, mul_smul, inv_smul_smul, (hC₀ d).smul_eq]
        exact hadj _ ((M _).adj _ (hchoice.mem d))
      pos_inj := fun v w a ha => hpos v w ((k w)⁻¹ * a * k v) (by
        rw [mul_smul, mul_smul, ha, inv_smul_smul])
      pos_cover := fun x => by
        obtain ⟨v, a, ha⟩ := hcov x
        exact ⟨v, a * (k v)⁻¹, by rw [mul_smul, inv_smul_smul, ha]⟩
      dart_cover := fun v x hx => by
        have hx' : T.Adj (pos v) ((k v)⁻¹ • x) := by
          simpa using hadj (k v)⁻¹ hx
        obtain ⟨e, he, a, ha⟩ := (M (pos v)).orbit_cover _ hx'
        obtain ⟨d, hd, rfl⟩ := hchoice.surj v e he
        refine ⟨d, hd, k v * (M (pos v)).equiv a * (k v)⁻¹, ?_, ?_⟩
        · rw [mul_smul, mul_smul, inv_smul_smul, ((M (pos v)).equiv a).2]
        · subst hd
          rw [mul_smul (k (src d) * g d), inv_smul_smul, mul_smul (k (src d)), (hC₀ d).smul_eq,
            mul_smul, mul_smul, inv_smul_smul, ha, smul_inv_smul]
      dart_inj := fun d d' a hd ha had => by
        obtain ⟨z, hz⟩ := (M (pos (src d))).equiv.surjective ⟨(k (src d))⁻¹ * a * k (src d), by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, ha, inv_smul_smul]⟩
        refine hchoice.inj d d' hd ((M (pos (src d))).orbit_inj _ (hmem d _ rfl) _
          (hmem d' _ hd.symm) z ?_)
        rw [hz, Subgroup.coe_mk, ← (hC d _ _ rfl rfl).smul_eq, ← (hC d' _ _ hd.symm rfl).smul_eq]
        simp only [mul_smul, inv_smul_smul] at had ⊢
        rw [inv_smul_eq_iff, had, hd] }
  -- the numbering and the code
  obtain ⟨N, E, eV₀, eD₀, hN0, hNE, heD₀, hord, hparent⟩ := L.graph.exists_numbering
  choose words hwords using fun x e => MarkedCode.exists_isMarkOf ((M x).vertex.mark e)
  let pt : D → ℕ × ℕ := fun d => ((eV₀.symm (src d) : ℕ), endPlace M pos src endAt d)
  let c : MarkedCode :=
    (List.ofFn fun i => ((M (pos (eV₀ i))).presentation,
        (M (pos (eV₀ i))).vertex.ends.map (words (pos (eV₀ i)))),
      List.ofFn fun j => ((pt (eD₀ (j, true)), pt (eD₀ (j, false))), C (eD₀ (j, true))))
  have hnV : c.toGraphCode.numVertices = N := by
    simp [c, GraphCode.numVertices, MarkedCode.toGraphCode]
  have hnE : c.toGraphCode.numEdges = E := by
    simp [c, GraphCode.numEdges, MarkedCode.toGraphCode]
  let eV : Fin c.toGraphCode.numVertices ≃ V := (finCongr hnV).trans eV₀
  let eD : Fin c.toGraphCode.numEdges × Bool ≃ D :=
    ((finCongr hnE).prodCongr (Equiv.refl _)).trans eD₀
  have hsym : ∀ w, (eV.symm w : ℕ) = eV₀.symm w := fun w => by simp [eV]
  have hvertex : ∀ v : Fin c.toGraphCode.numVertices,
      c.toGraphCode.vertex v = (M (pos (eV v))).presentation := fun v => by
    have hv : (v : ℕ) < N := hnV ▸ v.2
    rw [MarkedCode.vertex_toGraphCode]
    simp [c, eV, hv]
    rfl
  have hlist : ∀ w, c.1.getD (eV₀.symm w : ℕ) ((0, []), []) = ((M (pos w)).presentation,
      (M (pos w)).vertex.ends.map (words (pos w))) := fun w => by
    have h : (eV₀.symm w : ℕ) < N := (eV₀.symm w).2
    simp only [c, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h, Option.getD_some,
      Fin.eta]
    rw [eV₀.apply_symm_apply]
  have hnum : ∀ w, c.numEnds (eV₀.symm w) = (M (pos w)).vertex.ends.length := fun w => by
    rw [MarkedCode.numEnds, hlist, List.length_map]
  have hword : ∀ w, ∀ i < (M (pos w)).vertex.ends.length,
      c.endWords (eV₀.symm w, i) = words (pos w) ((M (pos w)).vertex.ends.getD i 0) :=
    fun w i hi => by
    rw [MarkedCode.endWords, hlist]
    simp [hi]
  have hψ : ∀ v : Fin c.toGraphCode.numVertices, ∃ ψ : listedGroup (c.toGraphCode.vertex v) ≃*
      listedGroup (M (pos (eV v))).presentation, ∀ w, ψ (listedVal _ w) = listedVal _ w :=
    fun v => by rw [hvertex v]; exact ⟨MulEquiv.refl _, fun _ => rfl⟩
  choose ψ hψ using hψ
  have hψ' : ∀ v w, (ψ v).symm (listedVal _ w) = listedVal _ w := fun v w => by
    rw [← hψ v w, MulEquiv.symm_apply_apply]
  let m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1)) := fun e =>
    if h : e.1 < c.toGraphCode.numVertices then
      ((M (pos (eV ⟨e.1, h⟩))).vertex.mark
        ((M (pos (eV ⟨e.1, h⟩))).vertex.ends.getD e.2 0)).map (ψ ⟨e.1, h⟩).symm.toMonoidHom
    else .inl 1
  have hm : ∀ (v : Fin c.toGraphCode.numVertices) i, m (v, i) =
      ((M (pos (eV v))).vertex.mark ((M (pos (eV v))).vertex.ends.getD i 0)).map
        (ψ v).symm.toMonoidHom := fun v i => by
    simp only [m, dif_pos v.2, Fin.eta]
  have hat : ∀ v : Fin c.toGraphCode.numVertices, (eV₀.symm (eV v) : ℕ) = v := fun v => by
    simp [eV]
  have hmarks : c.HasMarks m := fun e he => by
    have hlt : e.1 < c.toGraphCode.numVertices := by
      by_contra h
      rw [hnV, not_lt] at h
      simp [MarkedCode.numEnds, c, not_lt.2 h] at he
    obtain ⟨v, i⟩ := e
    lift v to Fin c.toGraphCode.numVertices using hlt
    have hi : i < (M (pos (eV v))).vertex.ends.length := by
      rw [← hnum, hat]
      exact he
    have hw := hword (eV v) i hi
    rw [hat] at hw
    rw [hm v i, hw]
    refine ⟨(hwords _ _).map (hψ' v), injective_markedEnd_map (ψ v).symm.injective
      ((M _).injective _ ?_)⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hpt : ∀ d, pt d = ((eV₀.symm (src d) : ℕ), endPlace M pos src endAt d) := fun _ => rfl
  have hptinj : ∀ d d', pt d = pt d' → d = d' := fun d d' h => by
    simp only [hpt, Prod.mk.injEq] at h
    have hs : src d = src d' := eV₀.symm.injective (Fin.ext h.1)
    refine hchoice.inj d d' hs ?_
    rw [← (hplace d _ rfl).2, ← (hplace d' _ hs.symm).2, h.2]
  have hptlt : ∀ d, (pt d).2 < c.numEnds (pt d).1 := fun d => by
    rw [hpt, hnum]
    exact (hplace d _ rfl).1
  have hnum_inj : Function.Injective fun d => c.endNumber (pt d) := fun d d' h =>
    hptinj d d' (MarkedCode.endNumber_injective (hptlt d) (hptlt d') h)
  have hkind : ∀ d, (c.endWords (pt d)).1 = ((M (pos (src d))).vertex.mark (endAt d)).isRight :=
    fun d => by
    rw [hpt, hword _ _ (hplace d _ rfl).1, (hplace d _ rfl).2]
    exact (hwords _ _).fst_eq
  have heD : ∀ j b, rev (eD₀ (j, b)) = eD₀ (j, !b) := heD₀
  have hglue : ∀ j, c.glueTest
      ((pt (eD₀ (j, true)), pt (eD₀ (j, false))), C (eD₀ (j, true))) = true := fun j => by
    refine MarkedCode.glueTest_iff.2 ⟨hptlt _, hptlt _, ?_, (hC₀ _).isUnit_det, fun h => ?_⟩
    · rw [hkind, hkind,
        (hC _ _ (src (eD₀ (j, false))) rfl (by rw [heD]; rfl)).isGluedMap.isRight_eq, heD]
      rfl
    · exact (hC₀ _).diagonal (by rwa [hkind] at h)
  have hglued : c.gluedEnds = ((List.ofFn id).flatMap fun j : Fin E => [(j, true), (j, false)]).map
      (fun p => c.endNumber (pt (eD₀ p))) := by
    simp only [MarkedCode.gluedEnds, MarkedCode.glues, List.map_flatMap, List.map_cons,
      List.map_nil]
    conv_lhs => rw [show c.2 = (List.ofFn id).map (fun j : Fin E =>
      ((pt (eD₀ (j, true)), pt (eD₀ (j, false))), C (eD₀ (j, true)))) by
        rw [List.map_ofFn]; rfl]
    rw [List.flatMap_map]
  have hwfG : c.toGraphCode.isWellFormed = true := by
    refine GraphCode.isWellFormed_iff.2 ⟨hnV ▸ hN0, by rw [hnV, hnE]; exact hNE, fun j hj => ?_⟩
    rw [hnE] at hj
    have hj' : j < c.2.length := by simpa [c] using hj
    rw [MarkedCode.edge_toGraphCode hj', hnV]
    simp only [c, List.getElem_ofFn, pt]
    refine ⟨(eV₀.symm _).2, (eV₀.symm _).2, fun hj1 => ?_⟩
    obtain ⟨h1, h2⟩ := hord ⟨j, hj⟩ hj1
    refine ⟨h1, ?_⟩
    have : L.graph.tgt (eD₀ (⟨j, hj⟩, true)) = src (eD₀ (⟨j, hj⟩, false)) := by
      show src (rev _) = _
      rw [heD]
      rfl
    rw [this] at h2
    exact h2
  have hwf : c.isWellFormed = true := by
    refine MarkedCode.isWellFormed_iff.2 ⟨hwfG, fun d hd => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hd
      exact hglue j
    · rw [hglued]
      refine List.Nodup.map (fun p q h => eD₀.injective (hnum_inj h)) ?_
      refine List.nodup_flatMap.2 ⟨fun j _ => by simp, ?_⟩
      refine List.pairwise_ofFn.2 fun i j hij => ?_
      simp [List.Disjoint, Fin.ne_of_lt hij, (Fin.ne_of_lt hij).symm]
  -- the marking
  let F : ∀ v : Fin c.toGraphCode.numVertices,
      listedGroup (c.toGraphCode.vertex v) ≃* L.graph.grp (eV v) := fun v =>
    ((ψ v).trans (M (pos (eV v))).equiv).trans (stabilizerEquivStabilizer rfl)
  have hF : ∀ v a, (F v a : O) =
      k (eV v) * ((M (pos (eV v))).equiv (ψ v a) : O) * (k (eV v))⁻¹ := fun v a =>
    stabilizerEquivStabilizer_apply rfl _
  have hedge : ∀ (j : Fin c.toGraphCode.numEdges) (u v : Fin c.toGraphCode.numVertices),
      eV u = src (eD (j, true)) → eV v = src (rev (eD (j, true))) →
      L.graph.edge (eD (j, true)) = Subgroup.closure
          {a | ∃ q ∈ (c.toGraphCode.edge j).2, a = (F u (listedVal _ q.1) : O)} ∧
        ∀ q ∈ (c.toGraphCode.edge j).2,
          L.graph.tr (eD (j, true)) (F u (listedVal _ q.1) : O) = (F v (listedVal _ q.2) : O) := by
    intro j u v hu hv
    have hj : (j : ℕ) < c.2.length := j.2.trans_eq (List.length_map ..)
    let d := eD₀ (finCongr hnE j, true)
    have hd : eD (j, true) = d := rfl
    rw [hd] at hu hv ⊢
    have hdrev : rev d = eD₀ (finCongr hnE j, false) := heD _ true
    have hcj : c.2[(j : ℕ)] =
        ((((u : ℕ), endPlace M pos src endAt d), ((v : ℕ), endPlace M pos src endAt (rev d))),
          C d) := by
      simp only [c, List.getElem_ofFn, hpt]
      rw [← hat u, ← hat v, hu, hv, hdrev]
      rfl
    have ht : c.glueTest c.2[(j : ℕ)] = true :=
      (MarkedCode.isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hj)
    rw [MarkedCode.edge_toGraphCode hj, hcj]
    rw [hcj] at ht
    have hG := hC d _ _ hu.symm hv.symm
    have he := hmem d _ hu.symm
    have hmu : m ((u : ℕ), endPlace M pos src endAt d) =
        ((M (pos (eV u))).vertex.mark (endAt d)).map (ψ u).symm.toMonoidHom := by
      rw [hm, (hplace d _ hu.symm).2]
    have hmv : m ((v : ℕ), endPlace M pos src endAt (rev d)) =
        ((M (pos (eV v))).vertex.mark (endAt (rev d))).map (ψ v).symm.toMonoidHom := by
      rw [hm, (hplace (rev d) _ hv.symm).2]
    refine ⟨?_, fun q hq => ?_⟩
    · let ι : listedGroup (c.toGraphCode.vertex u) →* O :=
        (L.graph.grp (eV u)).subtype.comp (F u).toMonoidHom
      have hset : {a | ∃ q ∈ c.pairs ((((u : ℕ), endPlace M pos src endAt d),
            ((v : ℕ), endPlace M pos src endAt (rev d))), C d), a = (F u (listedVal _ q.1) : O)} =
          ι '' {a | ∃ q ∈ c.pairs ((((u : ℕ), endPlace M pos src endAt d),
            ((v : ℕ), endPlace M pos src endAt (rev d))), C d), a = listedVal _ q.1} := by
        ext a
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          exact ⟨q, hq, rfl⟩
      rw [hset, ← MonoidHom.map_closure, hmarks.closure_pairs ht, hmu, MarkedEnd.range_map,
        Subgroup.map_map]
      ext z
      simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.coe_subtype, ι, hF, MulEquiv.apply_symm_apply]
      show z ∈ stabilizer O (k (src d) • pos (src d)) ⊓
        stabilizer O ((k (src d) * g d * (k (src (rev d)))⁻¹) • k (src (rev d)) • pos (src (rev d)))
          ↔ _
      rw [← hu, ← hv, mul_smul (k (eV u) * g d), inv_smul_smul, mul_smul (k (eV u)), hG.smul_eq]
      simp only [Subgroup.mem_inf, mem_stabilizer_iff]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨a, ha⟩ := (M (pos (eV u))).equiv.surjective
          ⟨(k (eV u))⁻¹ * z * k (eV u), by
            rw [mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]⟩
        refine ⟨a, ((M _).range_iff _ he a).2 ?_, by rw [ha]; group⟩
        rw [ha, Subgroup.coe_mk, mul_smul, mul_smul, h2, inv_smul_smul]
      · rintro ⟨a, ha, rfl⟩
        simp only [mul_smul, inv_smul_smul, mem_stabilizer_iff.1 ((M (pos (eV u))).equiv a).2,
          ((M _).range_iff _ he a).1 ha, and_self]
    · have hrel : MarkedCode.IsGluedMap (C d) (m ((u : ℕ), endPlace M pos src endAt d))
          (m ((v : ℕ), endPlace M pos src endAt (rev d))) fun a b =>
            L.graph.tr d (F u a : O) = (F v b : O) := by
        rw [hmu, hmv]
        refine hG.isGluedMap.map _ _ fun a b hab => ?_
        show (k (src d) * g d * (k (src (rev d)))⁻¹)⁻¹ * _ *
          (k (src d) * g d * (k (src (rev d)))⁻¹) = _
        rw [hF, hF, ← hu, ← hv]
        simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        rw [show ((M (pos (eV u))).equiv a : O) = g d * (M (pos (eV v))).equiv b * (g d)⁻¹ by
          rw [← hab, mul_inv_cancel_right]]
        group
      exact hmarks.rel_of_mem_pairs ht hrel hq
  let fst : Fin c.toGraphCode.numEdges → Fin c.toGraphCode.numVertices := fun j =>
    eV.symm (src (eD (j, true)))
  let snd : Fin c.toGraphCode.numEdges → Fin c.toGraphCode.numVertices := fun j =>
    eV.symm (src (eD (j, false)))
  have hfst : ∀ j, eV (fst j) = src (eD (j, true)) := fun j => eV.apply_symm_apply _
  have hsnd : ∀ j, eV (snd j) = src (rev (eD (j, true))) := fun j => by
    rw [eV.apply_symm_apply]
    exact (congrArg src (heD (finCongr hnE j) true)).symm
  have hends : ∀ j : Fin c.toGraphCode.numEdges, (c.toGraphCode.edge j).1.1 = fst j ∧
      (c.toGraphCode.edge j).1.2 = snd j := fun j => by
    have hj : (j : ℕ) < c.2.length := j.2.trans_eq (List.length_map ..)
    rw [MarkedCode.edge_toGraphCode hj]
    simp only [c, List.getElem_ofFn, fst, snd, hsym, hpt]
    exact ⟨rfl, rfl⟩
  let Mk : c.toGraphCode.Marking L.graph :=
    { vertexEquiv := eV
      grpEquiv := F
      dartEquiv := eD
      rev_dartEquiv := fun j b => heD _ _
      fstEnd := fst
      sndEnd := snd
      fstEnd_eq := fun j => (hends j).1
      sndEnd_eq := fun j => (hends j).2
      src_dartEquiv := fun j => (hfst j).symm
      tgt_dartEquiv := fun j => (hsnd j).symm
      edge_eq := fun j => (hedge j _ _ (hfst j) (hsnd j)).1
      tr_eq := fun j => (hedge j _ _ (hfst j) (hsnd j)).2
      exists_parent_iff := fun d => (hparent d).trans
        ⟨fun ⟨j, hj, hd⟩ => ⟨(finCongr hnE).symm j, by rw [hnV]; exact hj, by
            simpa [eD] using hd⟩,
          fun ⟨j, hj, hd⟩ => ⟨finCongr hnE j, by rw [hnV] at hj; exact hj, hd⟩⟩ }
  obtain ⟨Φ₁, hΦ₁, -⟩ := Mk.exists_mulEquiv hwfG
  obtain ⟨Φ₂, hΦ₂, -⟩ := L.realisation.exists_mulEquiv hT hadj
  have hδ : ∀ d, (pt d, pt (rev d)) = (((eV.symm (src d) : ℕ), endPlace M pos src endAt d),
      ((eV.symm (src (rev d)) : ℕ), endPlace M pos src endAt (rev d))) := fun d => by
    simp only [hpt, hsym]
  refine ⟨c, eV, m, ψ, k, Φ₁.trans Φ₂, hwf, hmarks, hvertex, hψ, fun v a => ?_,
    fun w => by rw [hsym, hnum], fun v i hi => ?_, fun w i hi => ?_, fun w i hi => ?_,
    fun δ hδ' => ?_, fun d => ?_⟩
  · rw [MulEquiv.trans_apply, hΦ₁, hΦ₂]
    exact hF v a
  · rw [hm v i]
    generalize (M (pos (eV v))).vertex.mark _ = p
    rcases p with p | p <;>
      exact congrArg _ (MonoidHom.ext fun y => ((ψ v).apply_symm_apply (p y)).symm)
  · rw [hsym, hword w i hi]
    exact (hwords _ _).fst_eq
  · rw [hsym, hglued, List.mem_map]
    constructor
    · rintro ⟨p, -, hp⟩
      have h := MarkedCode.endNumber_injective (hptlt _)
        (show ((eV₀.symm w : ℕ), i).2 < c.numEnds (eV₀.symm w) by rw [hnum]; exact hi) hp
      simp only [hpt, Prod.mk.injEq] at h
      have hs : src (eD₀ p) = w := eV₀.symm.injective (Fin.ext h.1)
      rw [← h.2, (hplace _ _ hs).2]
      exact hmem _ _ hs
    · intro he
      obtain ⟨d, hd, hde⟩ := hchoice.surj w _ he
      refine ⟨eD₀.symm d, List.mem_flatMap.2 ⟨(eD₀.symm d).1, by simp, ?_⟩, ?_⟩
      · rcases eD₀.symm d with ⟨j, _ | _⟩ <;> simp
      · rw [eD₀.apply_symm_apply, hpt, hd]
        congr 2
        obtain ⟨h1, h2⟩ := hplace d w hd
        rw [List.getD_eq_getElem _ _ hi] at hde
        rw [List.getD_eq_getElem _ _ h1, hde] at h2
        exact ((M (pos w)).nodup.getElem_inj_iff).1 h2
  · obtain ⟨δ₀, hmem₀, hor⟩ := List.mem_flatMap.1 hδ'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hmem₀
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
    have hj : eD₀ (j, false) = rev (eD₀ (j, true)) := (heD j true).symm
    rcases hor with rfl | rfl
    · exact ⟨eD₀ (j, true), g (eD₀ (j, true)), by rw [← hδ, hj], hC₀ _⟩
    · refine ⟨eD₀ (j, false), (g (eD₀ (j, true)))⁻¹, ?_, ?_⟩
      · rw [← hδ, hj, hrev]
      · rw [hj, hrev]
        exact (hC₀ _).symm
  · obtain ⟨⟨j, b⟩, rfl⟩ := eD₀.surjective d
    cases b
    · refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
      rw [← hδ, heD]
      rfl
    · refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, List.mem_cons_self ..⟩, ?_⟩
      rw [← hδ, heD]
      rfl

end LowDimensionalTopology.Refuter
