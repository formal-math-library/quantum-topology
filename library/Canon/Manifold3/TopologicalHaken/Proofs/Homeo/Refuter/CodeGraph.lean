/-
The graph of groups of a tested code of a piece is standard.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.GluedEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# The standard graph of a code of a piece

When a code of a piece passes its test, its words are injective marks and the marked vertices,
seen with their glued ends only, are standard with the data of their kinds, every graph of groups
that the code marks is standard with these vertices carried over, and so its tree is a rigid
splitting.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedVertex.map`: a marked vertex carried by an isomorphism.
* `LowDimensionalTopology.PieceCode.graphVertex`, `LowDimensionalTopology.PieceCode.graphSmall`,
  `LowDimensionalTopology.PieceCode.graphEnd`.

## Main results

* `LowDimensionalTopology.PieceCode.isStandardGraph`, `LowDimensionalTopology.PieceCode.exists_isStandardGraph`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

noncomputable section

namespace LowDimensionalTopology.GraphSystems.MarkedVertex

universe u

variable {G G' : Type u} [Group G] [Group G']

/-- A marked vertex carried by an isomorphism. -/
def map (X : MarkedVertex G) (ψ : G ≃* G') : MarkedVertex G' where
  parity := X.parity.comp ψ.symm.toMonoidHom
  mark e := (X.mark e).map ψ.toMonoidHom
  ends := X.ends
  mirror j := ψ (X.mirror j)
  mirrors := X.mirrors
  fibre := ψ X.fibre

/-- The parity of the image. -/
theorem parity_map (X : MarkedVertex G) (ψ : G ≃* G') (g : G) :
    (X.map ψ).parity (ψ g) = X.parity g := by
  simp [map]

/-- The group of an end of the image. -/
theorem mem_range_mark_map (X : MarkedVertex G) (ψ : G ≃* G') (e : ℕ) (g : G) :
    ψ g ∈ ((X.map ψ).mark e).range ↔ g ∈ (X.mark e).range := by
  simp [map, MarkedEnd.range_map]

end LowDimensionalTopology.GraphSystems.MarkedVertex

namespace LowDimensionalTopology

/-- The image of a standard vertex is standard. -/
theorem Refuter.IsStandardVertex.map {G G' : Type} [Group G] [Group G'] {X : MarkedVertex G}
    {s s' : Prop} (h : IsStandardVertex X s) (hs : s' ↔ s) (ψ : G ≃* G') :
    IsStandardVertex (X.map ψ) s' where
  fibre_conj g := by
    obtain ⟨g, rfl⟩ := ψ.surjective g
    simp only [MarkedVertex.map, ← map_mul, ← map_inv, ψ.injective.eq_iff]
    exact h.fibre_conj g
  torsionFree a ha hfin := by
    obtain ⟨a, rfl⟩ := ψ.surjective a
    rw [X.parity_map] at ha
    rw [h.torsionFree a ha (by simpa using ψ.symm.toMonoidHom.isOfFinOrder hfin), map_one]
  injective e he := by
    have hinj := h.injective e he
    rcases hm : X.mark e with m | m <;>
      simp only [MarkedVertex.map, hm, MarkedEnd.map] <;> rw [hm] at hinj <;>
      exact ψ.injective.comp hinj
  evenEnd e he := by
    have hev := h.evenEnd e he
    rcases hm : X.mark e with m | m <;> rw [hm] at hev <;>
      simp only [MarkedVertex.map, hm, MarkedEnd.map, IsEvenEnd, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] <;>
      exact hev
  star hns e he e' he' g hg a ha hga hpar := by
    obtain ⟨g, rfl⟩ := ψ.surjective g
    obtain ⟨a, rfl⟩ := ψ.surjective a
    simp only [← map_inv, ← map_mul, X.mem_range_mark_map, X.parity_map] at hg ha hga hpar
    obtain ⟨n, hn, j, hj⟩ := h.star (hs.not.1 hns) e he e' he' g hg a ha hga hpar
    exact ⟨n, hn, j, by simp only [MarkedVertex.map, ← map_pow, ← map_zpow, hj]⟩
  rigid hns := (h.rigid (hs.not.1 hns)).congr ((ψ.subgroupMap X.parity.ker).trans
    (MulEquiv.subgroupCongr (by
      ext a
      obtain ⟨a, rfl⟩ := ψ.surjective a
      simp [MarkedVertex.map])))
  small_end hsm := by
    obtain ⟨e, he, g, hg, hcov⟩ := h.small_end (hs.1 hsm)
    refine ⟨e, he, ψ g, by rwa [X.mem_range_mark_map], fun k => ?_⟩
    obtain ⟨k, rfl⟩ := ψ.surjective k
    simpa only [← map_inv, ← map_mul, X.mem_range_mark_map] using hcov k
  small_squares hsm a b ha hb := by
    obtain ⟨a, rfl⟩ := ψ.surjective a
    obtain ⟨b, rfl⟩ := ψ.surjective b
    rw [X.parity_map] at ha hb
    simpa only [map_mul] using (h.small_squares (hs.1 hsm) a b ha hb).map ψ

namespace PieceCode

variable {c : PieceCode} {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}

/-- The marked vertices of a graph that the code marks. -/
def graphVertex (M : c.1.toGraphCode.Marking Γ)
    (Y : ∀ v : Fin c.1.toGraphCode.numVertices,
      MarkedVertex (listedGroup (c.1.toGraphCode.vertex v))) (w : V) :
    MarkedVertex ↥(Γ.grp w) :=
  Equiv.piCongrLeft (fun w => MarkedVertex ↥(Γ.grp w)) M.vertexEquiv
    (fun v => (Y v).map (M.grpEquiv v)) w

/-- The small vertices of a graph that the code marks. -/
def graphSmall (M : c.1.toGraphCode.Marking Γ) : Set V :=
  M.vertexEquiv '' {v | c.isSmall v = true}

/-- The glued pair of a dart, in its direction. -/
def dartGlue (p : Fin c.1.toGraphCode.numEdges × Bool) : MarkedGlue :=
  let d := c.1.2.getD p.1 (((0, 0), (0, 0)), (0, 0), (0, 0))
  bif p.2 then d else ((d.1.2, d.1.1), constantsInv d.2)

/-- The number of the end of a dart. -/
def graphEnd (M : c.1.toGraphCode.Marking Γ) (d : D) : ℕ :=
  c.1.endNumber (c.dartGlue (M.dartEquiv.symm d)).1.1

variable (M : c.1.toGraphCode.Marking Γ)

/-- The marked vertex at a numbered vertex. -/
theorem graphVertex_apply
    (Y : ∀ v : Fin c.1.toGraphCode.numVertices,
      MarkedVertex (listedGroup (c.1.toGraphCode.vertex v)))
    (v : Fin c.1.toGraphCode.numVertices) :
    graphVertex M Y (M.vertexEquiv v) = (Y v).map (M.grpEquiv v) :=
  Equiv.piCongrLeft_apply_apply (fun w => MarkedVertex ↥(Γ.grp w)) _ _ v

/-- The small vertices in numbers. -/
theorem mem_graphSmall (v : Fin c.1.toGraphCode.numVertices) :
    M.vertexEquiv v ∈ graphSmall M ↔ c.isSmall v = true :=
  M.vertexEquiv.injective.mem_set_image

/-- The glued pairs of the darts are those of the code. -/
theorem mem_darts_iff (δ : MarkedGlue) : δ ∈ c.darts ↔ ∃ p, c.dartGlue p = δ := by
  simp only [darts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hk' : k < c.1.toGraphCode.numEdges := by
      simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using hk
    rcases h with rfl | rfl
    · exact ⟨(⟨k, hk'⟩, true), by simp [dartGlue, hk]⟩
    · exact ⟨(⟨k, hk'⟩, false), by simp [dartGlue, hk]⟩
  · rintro ⟨⟨k, b⟩, rfl⟩
    have hk : (k : ℕ) < c.1.2.length := by
      simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using k.2
    refine ⟨_, List.getElem_mem hk, ?_⟩
    cases b <;> simp [dartGlue, hk]

/-- The end of a dart is glued. -/
theorem endNumber_mem_gluedEnds (p : Fin c.1.toGraphCode.numEdges × Bool) :
    c.1.endNumber (c.dartGlue p).1.1 ∈ c.1.gluedEnds := by
  obtain ⟨k, b⟩ := p
  have hk : (k : ℕ) < c.1.2.length := by
    simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using k.2
  simp only [MarkedCode.gluedEnds, MarkedCode.glues, List.map_flatMap, List.mem_flatMap]
  exact ⟨_, List.getElem_mem hk, by cases b <;> simp [dartGlue, hk]⟩

/-- What a dart of the graph is in the code. -/
theorem exists_dart (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)
    (p : Fin c.1.toGraphCode.numEdges × Bool) :
    ∃ (a b : Fin c.1.toGraphCode.numVertices) (i j : ℕ) (g : Constants),
      c.dartGlue p = ((((a : ℕ), i), ((b : ℕ), j)), g) ∧ i < c.1.numEnds a ∧ j < c.1.numEnds b ∧
      Γ.src (M.dartEquiv p) = M.vertexEquiv a ∧ Γ.tgt (M.dartEquiv p) = M.vertexEquiv b ∧
      Γ.edge (M.dartEquiv p) = (m (a, i)).range.map
        ((Γ.grp (M.vertexEquiv a)).subtype.comp (M.grpEquiv a).toMonoidHom) ∧
      ∀ q, Γ.tr (M.dartEquiv p) (M.grpEquiv a (coordVal (m (a, i)) q) : K) =
        (M.grpEquiv b (coordVal (m (b, j)) (applyConst g q)) : K) := by
  obtain ⟨k, s⟩ := p
  have hk : (k : ℕ) < c.1.2.length := by
    simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using k.2
  have ht := (MarkedCode.isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hk)
  obtain ⟨hi, hj, hkind, hdet, hoff⟩ := MarkedCode.glueTest_iff.1 ht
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
  cases s
  · obtain ⟨hedge, hR⟩ := hm.glued_rev hwf M k hd
    refine ⟨M.sndEnd k, M.fstEnd k, j, i, constantsInv g, by simp [dartGlue, hk, hd], hj, hi,
      ?_, ?_, hedge, apply_coordVal hR hdet' fun hr => hoff' (hoff ?_)⟩
    · rw [← M.tgt_dartEquiv, GraphGroup.tgt, M.rev_dartEquiv]; rfl
    · rw [← M.src_dartEquiv, GraphGroup.tgt, M.rev_dartEquiv]; rfl
    · rw [hkind]
      exact hright hj hr
  · obtain ⟨hedge, hR⟩ := hm.glued hwf M k hd
    exact ⟨M.fstEnd k, M.sndEnd k, i, j, g, by simp [dartGlue, hk, hd], hi, hj,
      M.src_dartEquiv k,
      M.tgt_dartEquiv k, hedge, apply_coordVal hR hdet fun hr => hoff (hright hi hr)⟩

/-- The fibre of the marked vertex at a vertex with a number. -/
theorem fibre_graphVertex {w : V} {a : Fin c.1.toGraphCode.numVertices}
    (h : w = M.vertexEquiv a) : ((graphVertex M (c.gluedVertex χ m) w).fibre : K) =
      (M.grpEquiv a (listedVal _ ((c.kind a).2.1.getD ([], [])).1) : K) := by
  subst h
  rw [graphVertex_apply]
  rfl

/-- The group of an end of the marked vertex at a vertex with a number. -/
theorem range_graphVertex {w : V} {a : Fin c.1.toGraphCode.numVertices}
    (h : w = M.vertexEquiv a) (i : ℕ) :
    ((graphVertex M (c.gluedVertex χ m) w).mark (c.1.endNumber (a, i))).range.map
        (Γ.grp w).subtype =
      (m (a, i)).range.map
        ((Γ.grp (M.vertexEquiv a)).subtype.comp (M.grpEquiv a).toMonoidHom) := by
  subst h
  rw [graphVertex_apply]
  change Subgroup.map _
    (MarkedEnd.map _ ((c.markedVertex χ m a).mark (c.1.endNumber ((a : ℕ), i)))).range = _
  rw [mark_endNumber, MarkedEnd.range_map, Subgroup.map_map]

/-- The fibre to a power in coordinates. -/
theorem fibre_zpow_eq {a : Fin c.1.toGraphCode.numVertices} {w : V} (h : w = M.vertexEquiv a)
    (hk : c.HasKindData m a) {i : ℕ} (hi : i < c.1.numEnds a) {f : GenWord × List (ℤ × ℤ)}
    (hf : (c.kind a).2.1 = some f) (n : ℤ) :
    ((graphVertex M (c.gluedVertex χ m) w).fibre : K) ^ n = (M.grpEquiv a (coordVal (m (a, i))
      (n * (c.fibreCoord (a, i)).1, n * (c.fibreCoord (a, i)).2)) : K) := by
  rw [fibre_graphVertex M h, ← coordVal_zpow, hk.1 f hf i hi, hf, map_zpow, Subgroup.coe_zpow]
  rfl

/-- The matrix applied to a multiple. -/
theorem applyConst_mul (g : Constants) (n : ℤ) (p : ℤ × ℤ) :
    applyConst g (n * p.1, n * p.2) = (n * (applyConst g p).1, n * (applyConst g p).2) := by
  simp only [applyConst, Prod.mk.injEq]
  constructor <;> ring

/-- Different darts have different ends. -/
theorem graphEnd_injective (hwf : c.1.isWellFormed = true) {d d' : D}
    (h : graphEnd M d = graphEnd M d') : d = d' := by
  obtain ⟨⟨k, s⟩, rfl⟩ := M.dartEquiv.surjective d
  obtain ⟨⟨k', s'⟩, rfl⟩ := M.dartEquiv.surjective d'
  simp only [graphEnd, Equiv.symm_apply_apply] at h
  obtain ⟨hpair, hdis⟩ : (∀ d ∈ c.1.2, [c.1.endNumber d.1.1, c.1.endNumber d.1.2].Nodup) ∧
      c.1.2.Pairwise fun d d' => List.Disjoint [c.1.endNumber d.1.1, c.1.endNumber d.1.2]
        [c.1.endNumber d'.1.1, c.1.endNumber d'.1.2] := by
    have hnd := (MarkedCode.isWellFormed_iff.1 hwf).2.2
    rw [MarkedCode.gluedEnds, MarkedCode.glues, List.map_flatMap, List.nodup_flatMap] at hnd
    exact hnd
  have hlt : ∀ k : Fin c.1.toGraphCode.numEdges, (k : ℕ) < c.1.2.length := fun k => by
    simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using k.2
  have hmem : ∀ (k : Fin c.1.toGraphCode.numEdges) s, c.1.endNumber (c.dartGlue (k, s)).1.1 ∈
      [c.1.endNumber (c.1.2[(k : ℕ)]'(hlt k)).1.1, c.1.endNumber (c.1.2[(k : ℕ)]'(hlt k)).1.2] :=
    fun k s => by cases s <;> simp [dartGlue, hlt k]
  obtain rfl : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · exact List.pairwise_iff_getElem.1 hdis _ _ (hlt k) (hlt k') hl (hmem k s) (h ▸ hmem k' s')
    · exact List.pairwise_iff_getElem.1 hdis _ _ (hlt k') (hlt k) hl (hmem k' s') (h ▸ hmem k s)
  have hne := hpair _ (List.getElem_mem (hlt k))
  cases s <;> cases s' <;>
    simp [dartGlue, hlt k] at h hne ⊢
  · exact hne h.symm
  · exact hne h

/-- The fibres across a dart between rigid vertices differ. -/
theorem fibre_ne (hc : c.isStandard = true) (hm : c.1.HasMarks m) (hk : ∀ v, c.HasKindData m v)
    (d : D) (hs : Γ.src d ∉ graphSmall M) (ht : Γ.tgt d ∉ graphSmall M) (p q : ℤ)
    (hp : ((graphVertex M (c.gluedVertex χ m) (Γ.src d)).fibre : K) ^ p ∈ Γ.edge d)
    (he : Γ.tr d (((graphVertex M (c.gluedVertex χ m) (Γ.src d)).fibre : K) ^ p) =
      ((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ q) :
    ((graphVertex M (c.gluedVertex χ m) (Γ.src d)).fibre : K) ^ p = 1 := by
  obtain ⟨hwf, -, -, hdarts⟩ := isStandard_iff.1 hc
  have hdart : ∀ p, c.dartTest (c.dartGlue p) = true := fun p =>
    hdarts _ ((mem_darts_iff _).2 ⟨p, rfl⟩)
  obtain ⟨π, rfl⟩ := M.dartEquiv.surjective d
  obtain ⟨a, b, i, j, g, hδ, hi, hj, hsrc, htgt, -, htr⟩ := exists_dart M hwf hm π
  rw [hsrc, mem_graphSmall] at hs
  rw [htgt, mem_graphSmall] at ht
  have htest := hdart π
  rw [hδ] at htest
  rcases hfa : (c.kind a).2.1 with _ | fa
  · rw [fibre_graphVertex M hsrc, hfa]
    simp
  rcases hfb : (c.kind b).2.1 with _ | fb
  · rw [fibre_graphVertex M htgt, hfb] at he
    simp only [Option.getD_none, listedVal_nil, map_one, OneMemClass.coe_one, one_zpow] at he
    rw [← Γ.tr_rev _ _ hp, he, Γ.tr_one]
  rw [fibre_zpow_eq M hsrc (hk a) hi hfa] at hp he ⊢
  rw [htr, applyConst_mul] at he
  rw [fibre_zpow_eq M htgt (hk b) hj hfb] at he
  rw [SetLike.coe_eq_coe, (M.grpEquiv b).injective.eq_iff] at he
  have hc := coordVal_injective (hm (b, j) hj).2 he
  rw [Prod.mk.injEq] at hc
  simp only [dartTest, hfa, hfb, Bool.eq_false_iff.2 hs, Bool.eq_false_iff.2 ht,
    Option.isNone_some, cond_false, decide_eq_true_eq] at htest
  have hdet : p * ((applyConst g (c.fibreCoord (a, i))).1 * (c.fibreCoord (b, j)).2 -
      (applyConst g (c.fibreCoord (a, i))).2 * (c.fibreCoord (b, j)).1) = 0 := by
    linear_combination (c.fibreCoord (b, j)).2 * hc.1 - (c.fibreCoord (b, j)).1 * hc.2
  rcases mul_eq_zero.1 hdet with rfl | h
  · rw [← coordVal_zpow, zpow_zero, map_one, OneMemClass.coe_one]
  · exact absurd h htest

/-- The two fibres beside a small vertex differ. -/
theorem fibre_ne_small (hc : c.isStandard = true) (hm : c.1.HasMarks m)
    (hk : ∀ v, c.HasKindData m v) (d : D) (hs : Γ.src d ∈ graphSmall M)
    (ht : Γ.tgt d ∉ graphSmall M) (g : K) (hg : g ∈ Γ.grp (Γ.src d)) (hge : g ∉ Γ.edge d)
    (p q : ℤ)
    (hp : ((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ p ∈ Γ.edge (Γ.rev d))
    (hq : ((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ q ∈ Γ.edge (Γ.rev d))
    (he : Γ.tr (Γ.rev d) (((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ p) =
      g * Γ.tr (Γ.rev d) (((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ q) * g⁻¹) :
    ((graphVertex M (c.gluedVertex χ m) (Γ.tgt d)).fibre : K) ^ p = 1 := by
  obtain ⟨hwf, -, hsmall, hdarts⟩ := isStandard_iff.1 hc
  have hdart : ∀ p, c.dartTest (c.dartGlue p) = true := fun p =>
    hdarts _ ((mem_darts_iff _).2 ⟨p, rfl⟩)
  obtain ⟨⟨k, s⟩, rfl⟩ := M.dartEquiv.surjective d
  simp only [M.rev_dartEquiv] at hp hq he
  obtain ⟨b, a, j, i, g', hδ, hj, hi, hsrc, htgt, hedge, htr⟩ := exists_dart M hwf hm (k, !s)
  have hsrc' : Γ.tgt (M.dartEquiv (k, s)) = M.vertexEquiv b := by
    rw [GraphGroup.tgt, M.rev_dartEquiv, hsrc]
  have htgt' : Γ.src (M.dartEquiv (k, s)) = M.vertexEquiv a := by
    rw [← htgt, GraphGroup.tgt, M.rev_dartEquiv, Bool.not_not]
  rw [htgt', mem_graphSmall] at hs
  rw [hsrc', mem_graphSmall] at ht
  have htest := hdart (k, !s)
  rw [hδ] at htest
  rcases hfb : (c.kind b).2.1 with _ | fb
  · rw [fibre_graphVertex M hsrc', hfb]
    simp
  simp only [dartTest, hfb, Bool.eq_false_iff.2 ht, hs, Option.isNone_some, cond_false,
    cond_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at htest
  obtain ⟨htwist, -, hx, hy⟩ := htest
  have hone : c.1.numEnds a = 1 := by
    have h := hsmall a (by simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using a.2)
    simp only [smallTest, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1
  obtain rfl : i = 0 := by omega
  simp only [fibre_zpow_eq M hsrc' (hk b) hj hfb] at hp hq he ⊢
  rw [htr, htr, applyConst_mul, applyConst_mul] at he
  rw [htgt'] at hg
  obtain ⟨z, hz⟩ := (M.grpEquiv a).surjective ⟨g, hg⟩
  have hzg : (M.grpEquiv a z : K) = g := by rw [hz]
  have hout : z ∉ (m ((a : ℕ), 0)).range := fun hin => hge <| by
    obtain ⟨a', b', i', j', g'', hδ', hi', -, hsrc'', -, hedge', -⟩ :=
      exists_dart M hwf hm (k, s)
    obtain rfl : a' = a := M.vertexEquiv.injective (hsrc''.symm.trans htgt')
    obtain rfl : i' = 0 := by omega
    rw [hedge', ← hzg]
    exact ⟨z, hin, rfl⟩
  rw [← hzg, ← Subgroup.coe_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← map_inv, ← map_mul,
    ← map_mul, (hk a).2 htwist z hout] at he
  rw [SetLike.coe_eq_coe, (M.grpEquiv a).injective.eq_iff] at he
  have hc := coordVal_injective (hm (a, 0) hi).2 he
  rw [Prod.mk.injEq] at hc
  obtain rfl : p = 0 := by
    have h1 : p + q = 0 := (mul_eq_zero.1 (by linear_combination hc.1)).resolve_right hx
    have h2 : p - q = 0 := (mul_eq_zero.1 (by linear_combination hc.2)).resolve_right hy
    omega
  rw [← coordVal_zpow, zpow_zero, map_one, OneMemClass.coe_one]

/-- **A tested code of a piece gives standard graphs of groups.** -/
theorem isStandardGraph (hc : c.isStandard = true) (hm : c.1.HasMarks m)
    (hv : ∀ v, IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true))
    (hk : ∀ v, c.HasKindData m v) (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x)) :
    IsStandardGraph Γ (χ.comp Φ.symm.toMonoidHom) (graphVertex M (c.gluedVertex χ m)) (graphSmall M)
      (graphEnd M) := by
  obtain ⟨hwf, -, hsmall, -⟩ := isStandard_iff.1 hc
  refine ⟨fun w => ?_, fun w a => ?_, fun d => ?_, fun d d' _ h => graphEnd_injective M hwf h,
    fun d => ?_, fun w hw => ?_, fun d hs ht p q hp he => ?_,
    fun d hs ht g hg hge p q hp hq he => ?_⟩
  · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
    rw [graphVertex_apply]
    exact (hv v).map (mem_graphSmall M v) _
  · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
    obtain ⟨x, rfl⟩ := (M.grpEquiv v).surjective a
    rw [graphVertex_apply, MarkedVertex.parity_map, ← hΦ]
    simp [gluedVertex, markedVertex]
  · obtain ⟨p, rfl⟩ := M.dartEquiv.surjective d
    obtain ⟨a, b, i, j, g, hp, hi, -, hsrc, -⟩ := exists_dart M hwf hm p
    rw [hsrc, graphVertex_apply, graphEnd, Equiv.symm_apply_apply, hp]
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      decide_eq_true (by simpa [hp] using endNumber_mem_gluedEnds p)⟩
  · obtain ⟨p, rfl⟩ := M.dartEquiv.surjective d
    obtain ⟨a, b, i, j, g, hp, -, -, hsrc, -, hedge, -⟩ := exists_dart M hwf hm p
    rw [graphEnd, Equiv.symm_apply_apply, hp, hedge, range_graphVertex M hsrc]
  · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
    have h := hsmall v (by simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using v.2)
    rw [smallTest, (mem_graphSmall M v).1 hw] at h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
    obtain ⟨-, k, hkd, hv1, hv2⟩ := h
    rw [List.getD_eq_getElem _ _ hkd] at hv1 hv2
    obtain ⟨p, hp⟩ := (mem_darts_iff _).1 (List.getElem_mem hkd)
    obtain ⟨a, b, i, j, g, hp', -, -, hsrc, htgt, -⟩ := exists_dart M hwf hm p
    rw [← hp, hp'] at hv1 hv2
    simp only at hv1 hv2
    refine ⟨M.dartEquiv p, by rw [hsrc, Fin.ext hv1], ?_⟩
    rw [htgt, mem_graphSmall, hv2]
    simp
  · exact fibre_ne M hc hm hk d hs ht p q hp he
  · exact fibre_ne_small M hc hm hk d hs ht g hg hge p q hp hq he

/-- **A tested code of a piece presents the group of a standard graph.** -/
theorem exists_isStandardGraph (hc : c.isStandard = true) (hm : c.1.HasMarks m)
    (hv : ∀ v, IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true))
    (hk : ∀ v, c.HasKindData m v) :
    ∃ (Γ : GraphGroup (∀ v : Fin c.1.toGraphCode.numVertices,
        listedGroup (c.1.toGraphCode.vertex v)) (Fin c.1.toGraphCode.numVertices)
        (Fin c.1.toGraphCode.numEdges × Bool))
      (M : c.1.toGraphCode.Marking Γ)
      (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group),
      (∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x)) ∧
      (∀ k : Fin c.1.toGraphCode.numEdges,
        Φ (c.1.toGraphCode.edgeVal k) = Γ.dart (M.dartEquiv (k, true))) ∧
      (∀ v, M.vertexEquiv v = v) ∧
      IsStandardGraph Γ (χ.comp Φ.symm.toMonoidHom) (graphVertex M (c.gluedVertex χ m))
        (graphSmall M) (graphEnd M) := by
  obtain ⟨hwf, -⟩ := isStandard_iff.1 hc
  have hg := (MarkedCode.isWellFormed_iff.1 hwf).1
  obtain ⟨Γ, M, hV⟩ := GraphCode.exists_marking hg (hm.isGlued hwf)
  obtain ⟨Φ, hΦ, hΦe⟩ := M.exists_mulEquiv hg
  exact ⟨Γ, M, Φ, hΦ, hΦe, hV, isStandardGraph M hc hm hv hk Φ hΦ⟩

end PieceCode

end LowDimensionalTopology
