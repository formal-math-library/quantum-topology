/-
The numbers of a code of a piece and its marked graph.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Choices
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeGraph

/-!
# Numbers of codes of pieces

The numbers of a code of a piece are the ends of its vertices, the mirrored cusps as absorbing
vertices and the glued pairs in both directions.  A graph of groups that the code marks, with the
vertices numbered as in the code, is a marked graph of groups with these numbers.

## Main definitions

* `LowDimensionalTopology.PieceCode.isCusp`, `LowDimensionalTopology.PieceCode.endsCode`.
* `LowDimensionalTopology.PieceCode.markedGraph`.

## Main results

* `LowDimensionalTopology.PieceCode.hasNumbers`, `LowDimensionalTopology.PieceCode.primrec_endsCode`.
-/

open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **Two ends of a rigid standard vertex do not have conjugate groups.** -/
theorem IsStandardVertex.eq_of_conj {G : Type} [Group G] {X : MarkedVertex G} {small : Prop}
    (h : IsStandardVertex X small) (hs : ¬ small) {e e' : ℕ} (he : e ∈ X.ends) (he' : e' ∈ X.ends)
    (y : G) (hy : ∀ z, z ∈ (X.mark e).range ↔ y⁻¹ * z * y ∈ (X.mark e').range) : e = e' := by
  by_contra hne
  obtain ⟨a, ha, b, hb, hpa, hpb, hind⟩ := exists_independent h he
  obtain ⟨n, hn, j, hj⟩ :=
    h.star hs e he e' he' y (fun h' => absurd h' hne) a ha ((hy a).1 ha) hpa
  obtain ⟨n', hn', j', hj'⟩ :=
    h.star hs e he e' he' y (fun h' => absurd h' hne) b hb ((hy b).1 hb) hpb
  rcases eq_or_ne j 0 with rfl | hj0
  · have h0 := hind n 0 (by rw [zpow_natCast, hj, zpow_zero, zpow_zero])
    exact hn.ne' (by exact_mod_cast h0.1)
  · have h0 := hind (n * j') (n' * j) (by
      rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hj, hj', ← zpow_mul, ← zpow_mul,
        mul_comm j j'])
    exact (mul_ne_zero (by exact_mod_cast hn'.ne') hj0) h0.2

end LowDimensionalTopology.Refuter

namespace LowDimensionalTopology.PieceCode

variable (c : PieceCode)

/-- The vertex is a mirrored cusp: small, not of Klein type, with a toral end. -/
def isCusp (v : ℕ) : Bool :=
  decide ((c.kind v).2.2 = some false) && !(c.1.endWords (v, 0)).1

/-- **The numbers of a code of a piece.** -/
def endsCode : EndsCode :=
  ((List.range c.1.1.length).map fun v =>
      (List.range (c.1.numEnds v)).map fun i => c.1.endNumber (v, i),
    (List.range c.1.1.length).filter fun v => c.isCusp v, c.1.glues)

variable {c}

/-- A cusp is small. -/
theorem isSmall_of_isCusp {v : ℕ} (h : c.isCusp v = true) : c.isSmall v = true := by
  simp only [isCusp, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [isSmall, h.1]

/-- The absorbing vertices of the numbers are the cusps. -/
theorem mem_absorbing_iff {v : ℕ} :
    v ∈ (endsCode c).2.1 ↔ v < c.1.1.length ∧ c.isCusp v = true := by
  simp [endsCode]

variable {K : Type} [Group K] {D : Type}
  {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  (M : c.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
  (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)

/-- The groups of the numbered vertices. -/
def vertexGroupEquiv (v : Fin c.1.toGraphCode.numVertices) :
    listedGroup (c.1.toGraphCode.vertex v) ≃* Γ.grp v :=
  (M.grpEquiv v).trans (MulEquiv.subgroupCongr (congrArg Γ.grp (hV v)))

/-- It is the marking in the ambient group. -/
theorem subtype_comp_vertexGroupEquiv (v : Fin c.1.toGraphCode.numVertices) :
    (Γ.grp v).subtype.comp (vertexGroupEquiv M hV v).toMonoidHom =
      (Γ.grp (M.vertexEquiv v)).subtype.comp (M.grpEquiv v).toMonoidHom :=
  MonoidHom.ext fun _ => rfl

include hV hwf hm in
/-- What a dart is at the numbered vertices. -/
theorem exists_glued (d : D) :
    ∃ (a b : Fin c.1.toGraphCode.numVertices) (i j : ℕ),
      Γ.src d = a ∧ Γ.tgt d = b ∧ i < c.1.numEnds a ∧ j < c.1.numEnds b ∧
      graphEnd M d = c.1.endNumber (a, i) ∧ graphEnd M (Γ.rev d) = c.1.endNumber (b, j) ∧
      (c.dartGlue (M.dartEquiv.symm d)).1 = (((a : ℕ), i), ((b : ℕ), j)) ∧
      Γ.edge d = ((m (a, i)).map
        ((Γ.grp a).subtype.comp (vertexGroupEquiv M hV a).toMonoidHom)).range ∧
      MarkedEnd.IsGlued (Γ.tr d)
        ((m (a, i)).map ((Γ.grp a).subtype.comp (vertexGroupEquiv M hV a).toMonoidHom))
        ((m (b, j)).map ((Γ.grp b).subtype.comp (vertexGroupEquiv M hV b).toMonoidHom))
        (const (c.dartGlue (M.dartEquiv.symm d)).2) := by
  obtain ⟨⟨k, s⟩, rfl⟩ := M.dartEquiv.surjective d
  have hk : (k : ℕ) < c.1.2.length := by
    simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using k.2
  obtain ⟨hi, hj, hkind, hdet, hoff⟩ :=
    MarkedCode.glueTest_iff.1 ((MarkedCode.isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hk))
  have he := MarkedCode.edge_toGraphCode (c := c.1) hk
  have hfst := M.fstEnd_eq k
  have hsnd := M.sndEnd_eq k
  rw [he] at hfst hsnd
  obtain ⟨-, -, hdet', hoff'⟩ := MarkedCode.const_mul_constantsInv hdet
  rcases hd : c.1.2[(k : ℕ)] with ⟨⟨⟨a, i⟩, ⟨b, j⟩⟩, g⟩
  rw [hd] at hi hj hkind hdet hoff hfst hsnd hdet' hoff'
  simp only at hi hj hkind hdet hoff hfst hsnd hdet' hoff'
  subst hfst hsnd
  have hright : ∀ {e : ℕ × ℕ}, e.2 < c.1.numEnds e.1 → (m e).isRight →
      (c.1.endWords e).1 = true := fun {e} he hr => by
    have h := (hm e he).1
    generalize m e = x at h hr
    rcases x with x | x
    · cases hr
    · exact h.1
  have key : ∀ {a b : Fin c.1.toGraphCode.numVertices} {i j : ℕ} {g : Constants} (d : D),
      IsUnit (const g).det → ((m (a, i)).isRight → g.1.2 = 0 ∧ g.2.1 = 0) →
      MarkedCode.IsGluedMap g (m (a, i)) (m (b, j))
        (fun x y => Γ.tr d (M.grpEquiv a x : K) = (M.grpEquiv b y : K)) →
      MarkedEnd.IsGlued (Γ.tr d)
        ((m (a, i)).map ((Γ.grp a).subtype.comp (vertexGroupEquiv M hV a).toMonoidHom))
        ((m (b, j)).map ((Γ.grp b).subtype.comp (vertexGroupEquiv M hV b).toMonoidHom))
        (const g) := by
    intro a b i j g d hg hg' hR
    rcases hp : m (a, i) with p | p <;> rcases hq : m (b, j) with q | q <;> rw [hp, hq] at hR
    · exact ⟨hg, hR⟩
    · exact hR.elim
    · exact hR.elim
    · obtain ⟨s, t, -, hst⟩ := MarkedCode.exists_signMatrix hg (hg' (by rw [hp]; rfl))
      exact ⟨⟨s, t, hst⟩, hR⟩
  simp only [graphEnd, M.rev_dartEquiv, Equiv.symm_apply_apply]
  cases s
  · obtain ⟨hedge, hR⟩ := hm.glued_rev hwf M k hd
    refine ⟨M.sndEnd k, M.fstEnd k, j, i, ?_, ?_, hj, hi, by simp [dartGlue, hk, hd],
      by simp [dartGlue, hk, hd], by simp [dartGlue, hk, hd], ?_, ?_⟩
    · conv_rhs => rw [← hV (M.sndEnd k), ← M.tgt_dartEquiv]
      rw [GraphGroup.tgt, M.rev_dartEquiv]; rfl
    · conv_rhs => rw [← hV (M.fstEnd k), ← M.src_dartEquiv]
      rw [GraphGroup.tgt, M.rev_dartEquiv]; rfl
    · rw [MarkedEnd.range_map, subtype_comp_vertexGroupEquiv]
      exact hedge
    · rw [show (c.dartGlue (k, false)).2 = constantsInv g by simp [dartGlue, hk, hd]]
      refine key _ hdet' (fun hr => hoff' (hoff ?_)) hR
      rw [hkind]
      exact hright hj hr
  · obtain ⟨hedge, hR⟩ := hm.glued hwf M k hd
    refine ⟨M.fstEnd k, M.sndEnd k, i, j, (M.src_dartEquiv k).trans (hV _),
      (M.tgt_dartEquiv k).trans (hV _), hi, hj, by simp [dartGlue, hk, hd],
      by simp [dartGlue, hk, hd], by simp [dartGlue, hk, hd], ?_, ?_⟩
    · rw [MarkedEnd.range_map, subtype_comp_vertexGroupEquiv]
      exact hedge
    · rw [show (c.dartGlue (k, true)).2 = g by simp [dartGlue, hk, hd]]
      exact key _ hdet (fun hr => hoff (hright hi hr)) hR

/-- **The marked graph of a graph that the code marks.** -/
def markedGraph (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)) :
    MarkedGraph Γ fun v => listedGroup (c.1.toGraphCode.vertex v) where
  vertex v := c.markedVertex χ m v
  equiv := vertexGroupEquiv M hV
  num := graphEnd M
  num_injective _ _ h := graphEnd_injective M hwf h
  num_mem d := by
    obtain ⟨a, b, i, j, ha, -, hi, -, he, -⟩ := exists_glued M hV hwf hm d
    rw [ha, he]
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  mat d := const (c.dartGlue (M.dartEquiv.symm d)).2
  range_mark d := by
    obtain ⟨a, b, i, j, ha, -, -, -, he, -, -, hedge, -⟩ := exists_glued M hV hwf hm d
    rw [hedge, he]
    subst ha
    rw [mark_endNumber]
  injective_mark d := by
    obtain ⟨a, b, i, j, ha, -, hi, -, he, -⟩ := exists_glued M hV hwf hm d
    subst ha
    rw [he, mark_endNumber]
    exact (hm _ hi).2
  glued d := by
    obtain ⟨a, b, i, j, ha, hb, -, -, he, he', -, -, hg⟩ := exists_glued M hV hwf hm d
    subst ha hb
    rw [he, he', mark_endNumber, mark_endNumber]
    exact hg

/-- **The numbers of a code are those of the marked graph.** -/
theorem hasNumbers (hc : c.isStandard = true)
    (hv : ∀ v, IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true)) :
    (markedGraph M hV hwf hm χ).HasNumbers (endsCode c) := by
  obtain ⟨-, -, hsmall, -⟩ := isStandard_iff.1 hc
  have hN : c.1.toGraphCode.numVertices = c.1.1.length := by
    simp [GraphCode.numVertices, MarkedCode.toGraphCode]
  have hends : ∀ v : Fin c.1.toGraphCode.numVertices, endsAt (endsCode c) v =
      (c.markedVertex χ m v).ends := fun v => by
    have hlt : (v : ℕ) < c.1.1.length := hN ▸ v.2
    simp [endsAt, endsCode, markedVertex, hlt]
  -- the dart of the end of a small vertex
  have hone : ∀ v : Fin c.1.toGraphCode.numVertices, c.isSmall v = true →
      c.1.numEnds v = 1 ∧ ∀ d, Γ.src d = v → graphEnd M d = c.1.endNumber (v, 0) := fun v hs => by
    have h := hsmall v (hN ▸ v.2)
    simp only [smallTest, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h
    refine ⟨h.1, fun d hd => ?_⟩
    obtain ⟨a, b, i, j, ha, -, hi, -, he, -⟩ := exists_glued M hV hwf hm d
    obtain rfl : a = v := ha.symm.trans hd
    obtain rfl : i = 0 := by omega
    exact he
  refine ⟨by simp [endsCode, hN], hends, fun v w e he he' => ?_,
    fun v hv' => hN.symm ▸ (mem_absorbing_iff.1 hv').1, ?_, fun v hv' => ?_,
    fun v _ d d' hd hd' y hy => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, hij⟩ := List.mem_map.1 he'
    exact Fin.ext (congrArg Prod.fst
      (c.1.endNumber_injective (List.mem_range.1 hi) (List.mem_range.1 hj) hij.symm))
  · refine ⟨(List.finRange c.1.toGraphCode.numEdges).flatMap fun k =>
      [M.dartEquiv (k, true), M.dartEquiv (k, false)], ?_, fun d => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => by simp, (List.nodup_finRange _).imp fun {k k'} hne d hd hd' => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hd'
      rcases hd with rfl | rfl <;> rcases hd' with h | h <;>
        exact hne (congrArg Prod.fst (M.dartEquiv.injective h))
    · obtain ⟨⟨k, s⟩, rfl⟩ := M.dartEquiv.surjective d
      exact List.mem_flatMap.2 ⟨k, List.mem_finRange k, by cases s <;> simp⟩
    · have hlen : c.1.toGraphCode.numEdges = c.1.2.length := by
        simp [GraphCode.numEdges, MarkedCode.toGraphCode]
      have hlist : c.1.2 = (List.finRange c.1.toGraphCode.numEdges).map fun (k : Fin _) =>
          c.1.2.getD (k : ℕ) (((0, 0), (0, 0)), (0, 0), (0, 0)) :=
        List.ext_getElem (by simp [hlen]) fun i hi _ => by
          rw [List.getElem_map, List.getElem_finRange, List.getD_eq_getElem _ _ (by simpa using hi)]
          rfl
      show c.1.glues = _
      rw [MarkedCode.glues, hlist, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      simp [MarkedGraph.glueOf, markedGraph, graphEnd, M.rev_dartEquiv, dartGlue, entries, const]
  · obtain ⟨-, hcusp⟩ := mem_absorbing_iff.1 hv'
    have hs := isSmall_of_isCusp hcusp
    have h := hsmall v (hN ▸ v.2)
    simp only [smallTest, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
    obtain ⟨-, k, hk, hv1, hv2⟩ := h
    rw [List.getD_eq_getElem _ _ hk] at hv1 hv2
    obtain ⟨p, hp⟩ := (mem_darts_iff _).1 (List.getElem_mem hk)
    obtain ⟨a, b, i, j, ha, hb, -, -, -, -, hg, -⟩ := exists_glued M hV hwf hm (M.dartEquiv p)
    rw [Equiv.symm_apply_apply, hp] at hg
    rw [hg] at hv1 hv2
    obtain rfl : a = v := Fin.ext hv1
    refine ⟨M.dartEquiv p, ha, fun d hd => graphEnd_injective M hwf ?_, fun h' => ?_⟩
    · rw [(hone a hs).2 d hd, (hone a hs).2 _ ha]
    · rw [hb] at h'
      rw [isSmall_of_isCusp (mem_absorbing_iff.1 h').2] at hv2
      cases hv2
  · refine graphEnd_injective M hwf ?_
    by_cases hs : c.isSmall v = true
    · rw [(hone v hs).2 d hd, (hone v hs).2 d' hd']
    · have hglued : ∀ d, Γ.src d = v → graphEnd M d ∈ (c.gluedVertex χ m v).ends := fun d hd => by
        subst hd
        obtain ⟨p, rfl⟩ := M.dartEquiv.surjective d
        refine List.mem_filter.2 ⟨(markedGraph M hV hwf hm χ).num_mem _, decide_eq_true ?_⟩
        simpa [graphEnd] using endNumber_mem_gluedEnds (c := c) p
      exact (hv v).eq_of_conj hs (hglued d hd) (hglued d' hd') y hy

section Computability

open Primrec

/-- The test of a cusp is primitive recursive. -/
theorem primrec_isCusp : Primrec₂ isCusp :=
  (Primrec.and.comp
    (Primrec.eq.comp (snd.comp (snd.comp (primrec_kind.comp fst Primrec.snd)))
      (Primrec.const (some false))).decide
    (Primrec.not.comp (fst.comp (MarkedCode.primrec_endWords.comp (fst.comp fst)
      (Primrec.pair Primrec.snd (Primrec.const 0)))))).to₂

/-- **The numbers of a code are primitive recursive.** -/
theorem primrec_endsCode : Primrec endsCode :=
  (list_map (list_range.comp (list_length.comp (fst.comp fst)))
    (list_map (list_range.comp (MarkedCode.primrec_numEnds.comp (fst.comp fst) Primrec.snd))
      (MarkedCode.primrec_endNumber.comp (fst.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) Primrec.snd)).to₂).to₂).pair
    ((NormalSurfaces.primrec_list_filter (list_range.comp (list_length.comp (fst.comp fst)))
      primrec_isCusp).pair (MarkedCode.primrec_glues.comp fst))

end Computability

end LowDimensionalTopology.PieceCode
