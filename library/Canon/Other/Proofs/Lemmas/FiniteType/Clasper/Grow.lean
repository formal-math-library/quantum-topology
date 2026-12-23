import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star

/-!
# Growing a clasper at a disk-leaf

A disk-leaf becomes a node with two short edges to two new disk-leaves. In the chart of the old
disk-leaf the new pieces are those of the star clasper along the second and third axes, squeezed
into the box enlarged a little, so they stay in any neighbourhood of the old box.

## Main definitions

* `Canon.GraphClasper.grow`

## Main results

* `Canon.GraphClasper.exists_growRoom`
* `Canon.GraphClasper.IsTree.grow`, `Canon.GraphClasper.treeDegree_grow`
* `Canon.GraphClasper.halfEdgeImage_grow`, `Canon.GraphClasper.region_grow_subset`
-/

noncomputable section

open Set Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open Clasper ClasperModels
open UnknotTube (V)

namespace Clasper

/-- The part `x ≤ 2` of the box, enlarged by `δ` except at `x = 2`. -/
def growBox (δ : ℝ) : Set V := {p | p 0 ∈ Icc (-3 - δ) 2 ∧ |p 1| ≤ 2 + δ ∧ |p 2| ≤ 2 + δ}

/-- That part at small enlargement lies in a given neighbourhood of the part of the box. -/
theorem exists_growBox_subset {W : Set V} (hW : IsOpen W) (h : growBox 0 ⊆ W) :
    ∃ δ > 0, growBox δ ⊆ W := by
  have hc : IsCompact (growBox 0) := by
    refine isCompact_slab.of_isClosed_subset ?_ fun p ⟨⟨a, a'⟩, h1, h2⟩ => ?_
    · have hc : ∀ (i : Fin 3) (c : ℝ), IsClosed {p : V | |p i| ≤ c} := fun i c =>
        isClosed_le (UnknotTube.contDiff_coord i).continuous.abs continuous_const
      exact (isClosed_Icc.preimage (UnknotTube.contDiff_coord 0).continuous).inter
        ((hc 1 _).inter (hc 2 _))
    · rw [add_zero] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 h1, abs_le.1 h2⟩
  obtain ⟨ε, hε, hsub⟩ := hc.exists_thickening_subset_open hW h
  refine ⟨ε / 4, by linarith, fun p ⟨⟨a, a'⟩, h1, h2⟩ => hsub (Metric.mem_thickening_iff.2 ?_)⟩
  let q : V := !₂[max (-3) (p 0), max (-2) (min 2 (p 1)), max (-2) (min 2 (p 2))]
  refine ⟨q, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp [q]
  · simpa [q] using ⟨by norm_num, a'⟩
  · simp only [q, add_zero]
    exact abs_le.2 ⟨by simp, by simp⟩
  · simp only [q, add_zero]
    exact abs_le.2 ⟨by simp, by simp⟩
  · have key : ∀ u : ℝ, |u| ≤ 2 + ε / 4 → |u - max (-2) (min 2 u)| ≤ ε / 4 := fun u hu => by
      obtain ⟨a, a'⟩ := abs_le.1 hu
      rw [abs_le]
      rcases le_total u (-2) with hu | hu
      · rw [min_eq_right (by linarith), max_eq_left hu]; constructor <;> linarith
      rcases le_total u 2 with hu' | hu'
      · rw [min_eq_right hu', max_eq_right hu]; constructor <;> linarith
      · rw [min_eq_left hu', max_eq_right (by norm_num)]; constructor <;> linarith
    have key0 : |p 0 - max (-3) (p 0)| ≤ ε / 4 := by
      rw [abs_le]
      rcases le_total (p 0) (-3) with hu | hu
      · rw [max_eq_left hu]; constructor <;> linarith
      · rw [max_eq_right hu]; constructor <;> linarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
    simp [q]
    nlinarith [sq_abs (p 0 - max (-3) (p 0)), sq_abs (p 1 - max (-2) (min 2 (p 1))),
      sq_abs (p 2 - max (-2) (min 2 (p 2))), key _ h1, key _ h2, key0,
      abs_nonneg (p 0 - max (-3) (p 0)), abs_nonneg (p 1 - max (-2) (min 2 (p 1))),
      abs_nonneg (p 2 - max (-2) (min 2 (p 2)))]

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o) (v : Fin G.numConstituents) {δ : ℝ}

/-- The part `x ≤ 2` of the box of the disk-leaf `v`, enlarged by `δ`, meets no other constituent
and no edge. -/
structure GrowRoom (δ : ℝ) : Prop where
  kind_eq : G.kind v = .diskLeaf
  pos : 0 < δ
  disjoint_constituent : ∀ w ≠ v, Disjoint (G.constituentChart v '' growBox δ)
    (G.constituentChart w '' (G.kind w).region)
  disjoint_edge : ∀ e, Disjoint (G.constituentChart v '' growBox δ) (G.edgeChart e '' edgeRegion)

/-- The chart of the grown part: that of the disk-leaf after the squeeze into its enlarged box. -/
def growChart (δ : ℝ) : V → M := G.constituentChart v ∘ boxSqueeze δ

variable {G v}

theorem GrowRoom.chart_positive (h : G.GrowRoom v δ) :
    IsPositiveEmbeddingOn o univ (G.constituentChart v) := by
  simpa [h.kind_eq, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn v

theorem GrowRoom.growChart_positive (h : G.GrowRoom v δ) :
    IsPositiveEmbeddingOn o univ (G.growChart v δ) :=
  ((boxSqueeze_props h.pos).1 isOpen_univ).comp_on isOpen_univ isOpen_univ (fun _ _ => mem_univ _)
    h.chart_positive

theorem GrowRoom.growChart_injective (h : G.GrowRoom v δ) : Injective (G.growChart v δ) :=
  injOn_univ.1 h.growChart_positive.injOn

theorem GrowRoom.growChart_eq (h : G.GrowRoom v δ) {p : V} (hp : p ∈ slab) :
    G.growChart v δ p = G.constituentChart v p := by
  rw [growChart, comp_apply, ((boxSqueeze_props h.pos).2.1 p).1 hp]

theorem GrowRoom.image_growChart (h : G.GrowRoom v δ) {S : Set V} (hS : S ⊆ slab) :
    G.growChart v δ '' S = G.constituentChart v '' S :=
  image_congr fun _ hp => h.growChart_eq (hS hp)

/-- The part of space with `x ≤ 2` lands in the enlarged part of the box. -/
theorem GrowRoom.growChart_mem (h : G.GrowRoom v δ) {p : V} (hp : p 0 ≤ 2) :
    G.growChart v δ p ∈ G.constituentChart v '' growBox δ := by
  obtain ⟨h0, h1, h2⟩ := ((boxSqueeze_props h.pos).2.1 p).2
  have hb : (0 : ℝ) ≤ 9 / 2 := by norm_num
  have hB : (9 / 2 : ℝ) < 9 / 2 + δ := by linarith [h.pos]
  have hmono : StrictMono (ClaspModel.clamp (9 / 2) (9 / 2 + δ)) :=
    strictMono_of_deriv_pos fun t => by
      obtain ⟨d, hd, hd'⟩ := ClaspModel.exists_hasDerivAt_clamp hb hB t
      rwa [hd'.deriv]
  have hle : boxSqueeze δ p 0 ≤ 2 := by
    have := hmono.monotone (show p 0 - 3 / 2 ≤ 1 / 2 by linarith)
    rw [(ClaspModel.clamp_props hb hB _).1 (by norm_num [abs_le] : |(1 / 2 : ℝ)| ≤ 9 / 2)] at this
    simp only [boxSqueeze, PiLp.toLp_apply, Matrix.cons_val_zero]
    linarith
  exact ⟨boxSqueeze δ p, ⟨⟨h0.1, hle⟩, abs_le.2 ⟨by linarith [h1.1], h1.2⟩,
    abs_le.2 ⟨by linarith [h2.1], h2.2⟩⟩, rfl⟩

/-- Every neighbourhood of the box of a disk-leaf has room to grow. -/
theorem exists_growRoom (hv : G.kind v = .diskLeaf) {U : Set M} (hU : IsOpen U)
    (hvU : G.constituentChart v '' slab ⊆ U) [T2Space M] :
    ∃ δ, G.GrowRoom v δ ∧ G.constituentChart v '' growBox δ ⊆ U := by
  have hg : IsPositiveEmbeddingOn o univ (G.constituentChart v) := by
    simpa [hv, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn v
  let C : Set M := (⋃ w : {w // w ≠ v}, G.constituentChart w '' (G.kind w).region) ∪
    ⋃ e, G.edgeChart e '' edgeRegion
  have hcpt : ∀ k : Constituent, IsCompact k.region := fun k => by
    by_cases hk : k = .leaf
    · subst hk
      exact isCompact_slab.inter_right (isClosed_le continuous_const (by fun_prop))
    · exact (k.region_props hk).1
  have hC : IsClosed C := by
    refine (isClosed_iUnion_of_finite fun w => ?_).union (isClosed_iUnion_of_finite fun e => ?_)
    · exact ((hcpt (G.kind w)).image_of_continuousOn
        ((G.constituentChart_isPositiveEmbeddingOn w).2.1.continuousOn.mono
          (G.kind w).region_subset_domain)).isClosed
    · exact (edgeRegion_props.1.image (continuousOn_univ.1
        (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn)).isClosed
  have hbox : growBox 0 ⊆ slab := fun p ⟨⟨a, a'⟩, h1, h2⟩ => by
    rw [add_zero] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 h1, abs_le.1 h2⟩
  have hreg : (G.kind v).region = slab := by rw [hv]; rfl
  obtain ⟨δ, hδ, hsub⟩ := exists_growBox_subset ((hU.sdiff hC).preimage
    (continuousOn_univ.1 hg.2.1.continuousOn)) fun p hp => by
      refine ⟨hvU (mem_image_of_mem _ (hbox hp)), ?_⟩
      have hmem : G.constituentChart v p ∈ G.constituentChart v '' (G.kind v).region :=
        mem_image_of_mem _ (hreg.symm ▸ hbox hp)
      rintro (hw | he)
      · obtain ⟨⟨w, hw'⟩, hw⟩ := mem_iUnion.1 hw
        exact disjoint_left.1 (G.constituents_disjoint hw') hw hmem
      · obtain ⟨e, he⟩ := mem_iUnion.1 he
        obtain ⟨j, -, _, ⟨r, hr, rfl⟩, heq⟩ := by
          simpa only [mem_iUnion] using G.inter_subset v e ⟨hmem, he⟩
        rw [turn_eq_self (by rw [hv]; decide)] at heq
        have := injOn_univ.1 hg.injOn heq
        linarith [hr.1.1, hp.1.2, congrArg (fun x : V => x 0) this]
  refine ⟨δ, ⟨hv, hδ, fun w hw => ?_, fun e => ?_⟩, fun x ⟨p, hp, hx⟩ => hx ▸ (hsub hp).1⟩ <;>
    refine disjoint_left.2 ?_ <;> rintro _ ⟨p, hp, rfl⟩ hx <;> refine (hsub hp).2 ?_
  · exact .inl (mem_iUnion.2 ⟨⟨w, hw⟩, hx⟩)
  · exact .inr (mem_iUnion.2 ⟨e, hx⟩)

variable (G v)

/-- The kinds of the constituents of the grown clasper. -/
def growKind : Fin (G.numConstituents + 2) → Constituent :=
  Fin.append (update G.kind v .node) fun _ => .diskLeaf

/-- The ends of the grown clasper, by the number of the end at its constituent: the first end of
the new node is that of the old disk-leaf, the other two go to the new edges. -/
def growEnd (w : Fin (G.numConstituents + 2)) (a : ℕ) : Fin (G.numEdges + 2) × Bool :=
  Fin.addCases (motive := fun _ => Fin (G.numEdges + 2) × Bool)
    (fun u => if h : a < (G.kind u).numEnds then
        ((G.endEquiv ⟨u, a, h⟩).1.castAdd 2, (G.endEquiv ⟨u, a, h⟩).2)
      else (Fin.natAdd _ (if a = 1 then 0 else 1), false))
    (fun j => (Fin.natAdd _ j, true)) w

/-- The charts of the constituents of the grown clasper. -/
def growConstituentChart (δ : ℝ) : Fin (G.numConstituents + 2) → V → M :=
  Fin.addCases (fun w => if w = v then G.growChart v δ else G.constituentChart w)
    fun j => G.growChart v δ ∘ starChart j.succ.succ

/-- The charts of the edges of the grown clasper. -/
def growEdgeChart (δ : ℝ) : Fin (G.numEdges + 2) → V → M :=
  Fin.addCases G.edgeChart fun j => G.growChart v δ ∘ starEdge j.succ

variable {G v}

@[simp] theorem growKind_castAdd (w : Fin G.numConstituents) :
    G.growKind v (w.castAdd 2) = if w = v then .node else G.kind w := by
  simp [growKind, update_apply]

@[simp] theorem growKind_natAdd (j : Fin 2) :
    G.growKind v (Fin.natAdd _ j) = .diskLeaf := by simp [growKind]

/-- The pieces of the star along the last two axes have small first coordinate. -/
theorem abs_coord_zero_le {j : Fin 2} :
    (∀ p ∈ starChart j.succ.succ '' slab, |p 0| ≤ 2) ∧
      ∀ p ∈ starEdge j.succ '' edgeRegion, |p 0| ≤ 2 := by
  have hj : (0 : Fin 3) ≠ j.succ := (Fin.succ_ne_zero j).symm
  exact ⟨fun p hp => (coord_of_mem_outer (k := .diskLeaf) (by decide) hp).2 0 hj,
    fun p hp => (coord_of_mem_edge hp).2.2 0 hj⟩

/-- The region of a node is the box together with two arms of small first coordinate. -/
theorem node_region_cases {p : V} (hp : p ∈ Constituent.node.region) :
    p ∈ slab ∨ p 0 ≤ 2 := by
  obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
  have hb : ∀ i : Fin 3, i ≠ 0 → |q i| ≤ 2 := fun i hi => by
    fin_cases i
    exacts [absurd rfl hi, abs_le.2 hq.2.1, abs_le.2 hq.2.2]
  fin_cases j
  · exact .inl (by simpa [nodeTurn_zero] using hq)
  · exact .inr (by simpa [nodeTurn_one] using (abs_le.1 (hb 2 (by decide))).2)
  · exact .inr (by simpa [nodeTurn_two] using (abs_le.1 (hb 1 (by decide))).2)

namespace GrowRoom

variable (h : G.GrowRoom v δ)
include h

omit h in
theorem numEnds_castAdd (w : Fin G.numConstituents) :
    (G.growKind v (w.castAdd 2)).numEnds = if w = v then 3 else (G.kind w).numEnds := by
  rw [growKind_castAdd]; split_ifs <;> rfl

theorem growEnd_bijective :
    Bijective fun x : Σ w, Fin (G.growKind v w).numEnds => G.growEnd x.1 x.2 := by
  have hv1 : (G.kind v).numEnds = 1 := by rw [h.kind_eq]; rfl
  have hext : ∀ x y : Σ w, Fin (G.growKind v w).numEnds, x.1 = y.1 →
      (x.2 : ℕ) = y.2 → x = y := by
    rintro ⟨w, a⟩ ⟨_, b⟩ rfl hab
    exact congrArg _ (Fin.ext hab)
  refine ⟨?_, fun ⟨i, b⟩ => ?_⟩
  · rintro ⟨w, a⟩ ⟨w', a'⟩ he
    obtain ⟨a, ha⟩ := a
    obtain ⟨a', ha'⟩ := a'
    induction w using Fin.addCases with
    | left u =>
      induction w' using Fin.addCases with
      | left u' =>
        rw [GrowRoom.numEnds_castAdd] at ha ha'
        simp only [growEnd, Fin.addCases_left] at he
        by_cases hu : a < (G.kind u).numEnds <;> by_cases hu' : a' < (G.kind u').numEnds
        · rw [dif_pos hu, dif_pos hu', Prod.ext_iff] at he
          have := G.endEquiv.injective (Prod.ext (Fin.castAdd_injective _ _ he.1) he.2)
          obtain rfl : u = u' := congrArg Sigma.fst this
          exact hext _ _ rfl (congrArg (fun x : Σ w, Fin (G.kind w).numEnds => (x.2 : ℕ)) this)
        · rw [dif_pos hu, dif_neg hu', Prod.ext_iff] at he
          exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))
        · rw [dif_neg hu, dif_pos hu', Prod.ext_iff] at he
          exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))
        · obtain rfl : u = v := by by_contra hne; rw [if_neg hne] at ha; exact hu ha
          obtain rfl : u' = u := by by_contra hne; rw [if_neg hne] at ha'; exact hu' ha'
          rw [if_pos rfl] at ha ha'
          rw [dif_neg hu, dif_neg hu', Prod.ext_iff] at he
          refine hext _ _ rfl (show a = a' from ?_)
          have := congrArg Fin.val he.1
          split_ifs at this <;> simp at this <;> omega
      | right j' =>
        simp only [growEnd, Fin.addCases_left, Fin.addCases_right] at he
        split_ifs at he with hu
        · exact absurd (congrArg Prod.fst he) (Fin.ne_of_val_ne (by simp; omega))
        all_goals simpa using congrArg Prod.snd he
    | right j =>
      induction w' using Fin.addCases with
      | left u' =>
        simp only [growEnd, Fin.addCases_left, Fin.addCases_right] at he
        split_ifs at he with hu
        · exact absurd (congrArg Prod.fst he) (Fin.ne_of_val_ne (by simp; omega))
        all_goals simpa using congrArg Prod.snd he
      | right j' =>
        simp only [growEnd, Fin.addCases_right, Prod.mk.injEq, and_true] at he
        obtain rfl := Fin.natAdd_injective _ _ he
        rw [growKind_natAdd] at ha ha'
        exact hext _ _ rfl (show a = a' by simp [Constituent.numEnds] at ha ha'; omega)
  · induction i using Fin.addCases with
    | left e =>
      obtain ⟨⟨u, a⟩, hu⟩ := G.endEquiv.surjective (e, b)
      refine ⟨⟨u.castAdd 2, a, ?_⟩, ?_⟩
      · rw [GrowRoom.numEnds_castAdd]
        have := a.isLt
        split_ifs with hu'
        · subst hu'; omega
        · exact this
      · simp [growEnd, a.isLt, hu]
    | right j =>
      cases b
      · refine ⟨⟨v.castAdd 2, (j : ℕ) + 1, ?_⟩, ?_⟩
        · rw [GrowRoom.numEnds_castAdd, if_pos rfl]; omega
        · fin_cases j <;> simp [growEnd, hv1]
      · exact ⟨⟨Fin.natAdd _ j, 0, by simp [Constituent.numEnds]⟩, by simp [growEnd]⟩

/-- A region of the grown clasper: an old one outside the enlarged slices, or one inside them. -/
theorem image_constituent_cases (w : Fin G.numConstituents) {x : M}
    (hx : x ∈ G.growConstituentChart v δ (w.castAdd 2) '' (G.growKind v (w.castAdd 2)).region) :
    x ∈ G.constituentChart w '' (G.kind w).region ∨
      w = v ∧ x ∈ G.constituentChart v '' growBox δ := by
  by_cases hw : w = v
  · subst hw
    simp only [growConstituentChart, Fin.addCases_left, growKind_castAdd, if_pos] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rcases node_region_cases hp with hp' | hp'
    · exact .inl ⟨p, by rw [h.kind_eq]; exact hp', (h.growChart_eq hp').symm⟩
    · exact .inr ⟨rfl, h.growChart_mem hp'⟩
  · simp only [growConstituentChart, Fin.addCases_left, growKind_castAdd, if_neg hw] at hx
    exact .inl hx

omit h in
theorem image_newLeaf (j : Fin 2) :
    G.growConstituentChart v δ (Fin.natAdd _ j) '' (G.growKind v (Fin.natAdd _ j)).region =
      G.growChart v δ '' (starChart j.succ.succ '' slab) := by
  simp [growConstituentChart, image_comp, Constituent.region]

theorem image_newLeaf_subset (j : Fin 2) :
    G.growConstituentChart v δ (Fin.natAdd _ j) '' (G.growKind v (Fin.natAdd _ j)).region ⊆
      G.constituentChart v '' growBox δ := by
  rw [GrowRoom.image_newLeaf]
  rintro _ ⟨p, hp, rfl⟩
  exact h.growChart_mem (abs_le.1 (abs_coord_zero_le.1 p hp)).2

omit h in
theorem image_newEdge (j : Fin 2) :
    G.growEdgeChart v δ (Fin.natAdd _ j) '' edgeRegion =
      G.growChart v δ '' (starEdge j.succ '' edgeRegion) := by
  simp [growEdgeChart, image_comp]

theorem image_newEdge_subset (j : Fin 2) :
    G.growEdgeChart v δ (Fin.natAdd _ j) '' edgeRegion ⊆ G.constituentChart v '' growBox δ := by
  rw [image_newEdge]
  rintro _ ⟨p, hp, rfl⟩
  exact h.growChart_mem (abs_le.1 (abs_coord_zero_le.2 p hp)).2

omit h in
theorem image_node :
    G.growConstituentChart v δ (v.castAdd 2) '' (G.growKind v (v.castAdd 2)).region =
      G.growChart v δ '' Constituent.node.region := by
  simp [growConstituentChart]

end GrowRoom

/-- The clasper with the disk-leaf `v` replaced by a node and two new disk-leaves, the new pieces
being those of the star along the second and third axes in the squeezed chart of `v`. -/
def grow (h : G.GrowRoom v δ) : GraphClasper o where
  numConstituents := G.numConstituents + 2
  numEdges := G.numEdges + 2
  kind := G.growKind v
  endEquiv := Equiv.ofBijective _ h.growEnd_bijective
  constituentChart := G.growConstituentChart v δ
  edgeChart := G.growEdgeChart v δ
  constituentChart_isPositiveEmbeddingOn w := by
    induction w using Fin.addCases with
    | left u =>
      simp only [growConstituentChart, Fin.addCases_left, growKind_castAdd]
      split_ifs with hu
      · exact h.growChart_positive
      · exact G.constituentChart_isPositiveEmbeddingOn u
    | right j =>
      simp only [growConstituentChart, Fin.addCases_right, growKind_natAdd]
      exact ((starClasper (fun _ => .diskLeaf) fun _ => by decide
        ).constituentChart_isPositiveEmbeddingOn j.succ.succ).comp_on isOpen_univ isOpen_univ
          (fun _ _ => mem_univ _) h.growChart_positive
  edgeChart_isPositiveEmbeddingOn i := by
    induction i using Fin.addCases with
    | left e =>
      simpa [growEdgeChart] using G.edgeChart_isPositiveEmbeddingOn e
    | right j =>
      simp only [growEdgeChart, Fin.addCases_right]
      exact ((starClasper (fun _ => .diskLeaf) fun _ => by decide
        ).edgeChart_isPositiveEmbeddingOn j.succ).comp_on isOpen_univ isOpen_univ
          (fun _ _ => mem_univ _) h.growChart_positive
  constituents_disjoint w w' hww := by
    have star := (starClasper (fun _ => .diskLeaf) fun _ => by decide).constituents_disjoint
    beta_reduce
    induction w using Fin.addCases with
    | left u =>
      induction w' using Fin.addCases with
      | left u' =>
        refine disjoint_left.2 fun x hx hx' => ?_
        have hne : u ≠ u' := fun e => hww (by rw [e])
        rcases h.image_constituent_cases u hx with hy | ⟨rfl, hy⟩
        · rcases h.image_constituent_cases u' hx' with hy' | ⟨rfl, hy'⟩
          · exact disjoint_left.1 (G.constituents_disjoint hne) hy hy'
          · exact disjoint_left.1 (h.disjoint_constituent u hne) hy' hy
        · rcases h.image_constituent_cases u' hx' with hy' | ⟨rfl, hy'⟩
          · exact disjoint_left.1 (h.disjoint_constituent u' hne.symm) hy hy'
          · exact hne rfl
      | right j =>
        by_cases hu : u = v
        · subst hu
          rw [GrowRoom.image_node, GrowRoom.image_newLeaf]
          refine Disjoint.image ?_ h.growChart_injective.injOn (subset_univ _) (subset_univ _)
          simpa [starClasper, starKind, starChart_zero, Constituent.region] using
            star (Fin.succ_ne_zero j.succ).symm
        · refine (h.disjoint_constituent u hu).symm.mono ?_ (h.image_newLeaf_subset j)
          simp [growConstituentChart, hu]
    | right j =>
      induction w' using Fin.addCases with
      | left u =>
        by_cases hu : u = v
        · subst hu
          rw [GrowRoom.image_node, GrowRoom.image_newLeaf]
          refine Disjoint.image ?_ h.growChart_injective.injOn (subset_univ _) (subset_univ _)
          simpa [starClasper, starKind, starChart_zero, Constituent.region] using
            star (Fin.succ_ne_zero j.succ)
        · refine (h.disjoint_constituent u hu).mono (h.image_newLeaf_subset j) ?_
          simp [growConstituentChart, hu]
      | right j' =>
        rw [GrowRoom.image_newLeaf, GrowRoom.image_newLeaf]
        refine Disjoint.image ?_ h.growChart_injective.injOn (subset_univ _) (subset_univ _)
        simpa [starClasper, starKind, Constituent.region] using
          star (i := j.succ.succ) (j := j'.succ.succ) fun e =>
            hww (congrArg _ (Fin.succ_injective _ (Fin.succ_injective _ e)))
  edges_disjoint i i' hii := by
    induction i using Fin.addCases with
    | left e =>
      induction i' using Fin.addCases with
      | left e' =>
        simpa [growEdgeChart] using G.edges_disjoint fun he : e = e' => hii (by rw [he])
      | right j =>
        refine (h.disjoint_edge e).symm.mono ?_ (h.image_newEdge_subset j)
        simp [growEdgeChart]
    | right j =>
      induction i' using Fin.addCases with
      | left e =>
        refine (h.disjoint_edge e).mono (h.image_newEdge_subset j) ?_
        simp [growEdgeChart]
      | right j' =>
        rw [GrowRoom.image_newEdge, GrowRoom.image_newEdge]
        exact Disjoint.image ((starClasper (fun _ => .diskLeaf) fun _ => by decide).edges_disjoint
          fun e => hii (congrArg _ (Fin.succ_injective _ e))) h.growChart_injective.injOn
          (subset_univ _)
          (subset_univ _)
  joined := by
    rintro ⟨w, a⟩
    have star := (starClasper (fun _ => .diskLeaf) fun _ => by decide).joined
    have hjoint : joint ⊆ slab := fun p hp =>
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2.1, hp.2.2⟩
    induction w using Fin.addCases with
    | left u =>
      obtain ⟨a, ha⟩ := a
      simp only [Equiv.ofBijective_apply, growConstituentChart, growEdgeChart, growEnd,
        Fin.addCases_left, Constituent.turn_eq]
      by_cases hu : a < (G.kind u).numEnds
      · obtain ⟨s, hs⟩ := G.joined ⟨u, a, hu⟩
        refine ⟨s, fun p hp => ?_⟩
        simp only [dif_pos hu, Fin.addCases_left]
        by_cases huv : u = v
        · subst huv
          have ha0 : a = 0 := by rw [h.kind_eq] at hu; simpa [Constituent.numEnds] using hu
          subst ha0
          rw [if_pos rfl, ← hs p hp]
          show G.growChart u δ (nodeTurn 0 p) = G.constituentChart u (nodeTurn 0 p)
          rw [nodeTurn_zero, h.growChart_eq (hjoint hp)]
        · rw [if_neg huv, ← hs p hp]
          rfl
      · rw [GrowRoom.numEnds_castAdd] at ha
        obtain rfl : u = v := by by_contra hne; rw [if_neg hne] at ha; exact hu ha
        simp only [dif_neg hu, if_true, Fin.addCases_right]
        rw [h.kind_eq] at hu
        simp [Constituent.numEnds] at hu ha
        refine ⟨true, fun p hp => ?_⟩
        simp only [comp_apply]
        congr 1
        have : 1 ≤ a := by omega
        interval_cases a <;>
          (ext i; fin_cases i <;>
            simp [starEdge_apply, edgeTurn, joinMap, nodeTurn_one, nodeTurn_two])
    | right j =>
      simp only [Equiv.ofBijective_apply, growConstituentChart, growEdgeChart, growEnd,
        Fin.addCases_right]
      refine ⟨true, fun p hp => ?_⟩
      rw [turn_eq_self (by simp) _ p]
      simp only [comp_apply]
      congr 1
      rw [starChart_succ, starEdge_apply]
      fin_cases j <;>
        (ext i; fin_cases i <;> (simp [edgeTurn, joinMap, nodeTurn_one, nodeTurn_two]; try ring))
  inter_subset w i := by
    have star := (starClasper (fun _ => .diskLeaf) fun _ => by decide).inter_subset
    induction i using Fin.addCases with
    | left e =>
      rintro x ⟨hx, he⟩
      simp only [growEdgeChart, Fin.addCases_left] at he
      induction w using Fin.addCases with
      | left u =>
        rcases h.image_constituent_cases u hx with hx' | ⟨rfl, hx'⟩
        · obtain ⟨j, hje, hj⟩ := mem_iUnion₂.1 (G.inter_subset u e ⟨hx', he⟩)
          have hlt : (j : ℕ) < (G.growKind v (u.castAdd 2)).numEnds := by
            rw [GrowRoom.numEnds_castAdd]
            have := j.isLt
            split_ifs with hu
            · subst hu
              have h1 : (G.kind u).numEnds = 1 := by rw [h.kind_eq]; rfl
              omega
            · exact this
          refine mem_iUnion₂.2 ⟨⟨j, hlt⟩, by simp [growEnd, hje], ?_⟩
          obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hj
          refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
          simp only [growConstituentChart, Fin.addCases_left, Constituent.turn_eq]
          by_cases hu : u = v
          · subst hu
            have hj0 : (j : ℕ) = 0 := by
              have := j.isLt
              have h1 : (G.kind u).numEnds = 1 := by rw [h.kind_eq]; rfl
              omega
            have e0 : ∀ i : Fin 3, (i : ℕ) = 0 → nodeTurn i p = p := fun i hi => by
              obtain rfl : i = 0 := Fin.ext hi
              exact nodeTurn_zero p
            rw [if_pos rfl, e0 _ (by simpa using hj0), e0 _ (by simpa using hj0),
              h.growChart_eq ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩]
          · rw [if_neg hu]
            rfl
        · exact absurd he (disjoint_left.1 (h.disjoint_edge e) hx')
      | right j =>
        exact absurd he (disjoint_left.1 (h.disjoint_edge e) (h.image_newLeaf_subset j hx))
    | right j =>
      rintro x ⟨hx, he⟩
      have he' := h.image_newEdge_subset j he
      rw [GrowRoom.image_newEdge] at he
      induction w using Fin.addCases with
      | left u =>
        obtain rfl : u = v := by
          by_contra hu
          simp only [growConstituentChart, Fin.addCases_left, growKind_castAdd, if_neg hu] at hx
          exact disjoint_left.1 (h.disjoint_constituent u hu) he' hx
        rw [GrowRoom.image_node] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [h.growChart_injective.mem_set_image] at he
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (star (0 : Fin 4) j.succ
          ⟨⟨p, hp, starChart_zero p⟩, he⟩)
        obtain ⟨q, ⟨r, hr, rfl⟩, hq⟩ := hpi
        refine mem_iUnion₂.2 ⟨⟨(j : ℕ) + 1, by rw [GrowRoom.numEnds_castAdd, if_pos rfl]; omega⟩,
          ?_, ?_⟩
        · have h1 : (G.kind u).numEnds = 1 := by rw [h.kind_eq]; rfl
          fin_cases j <;> simp [growEnd, h1]
        · simp only [growConstituentChart, Fin.addCases_left, if_true]
          refine ⟨_, ⟨r, hr, ?_⟩, rfl⟩
          have hij : (i : Fin 3) = j.succ := hi
          subst hij
          rw [← hq]
          exact (starChart_zero _).symm
      | right j' =>
        rw [GrowRoom.image_newLeaf] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [h.growChart_injective.mem_set_image] at he
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (star j'.succ.succ j.succ ⟨hp, he⟩)
        obtain ⟨q, ⟨r, hr, rfl⟩, hq⟩ := hpi
        obtain rfl : j' = j := Fin.succ_injective _ (show j'.succ = j.succ from hi)
        refine mem_iUnion₂.2 ⟨⟨0, by simp [Constituent.numEnds]⟩, by simp [growEnd], ?_⟩
        simp only [growConstituentChart, Fin.addCases_right]
        refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
        rw [comp_apply, ← hq, turn_eq_self (by simp),
          turn_eq_self (by simp [starClasper, starKind])]
        rfl

/-- The old ends keep their half edges and the same turn. -/
theorem grow_endEquiv (h : G.GrowRoom v δ) (x : Σ w, Fin (G.kind w).numEnds) :
    ∃ a : Fin ((grow h).kind (x.1.castAdd 2)).numEnds, (a : ℕ) = x.2 ∧
      (grow h).endEquiv ⟨x.1.castAdd 2, a⟩ = ((G.endEquiv x).1.castAdd 2, (G.endEquiv x).2) := by
  obtain ⟨w, a⟩ := x
  have ha : (a : ℕ) < ((grow h).kind (w.castAdd 2)).numEnds := by
    show _ < (G.growKind v (w.castAdd 2)).numEnds
    rw [GrowRoom.numEnds_castAdd]
    have := a.isLt
    split_ifs with hw
    · subst hw
      have h1 : (G.kind w).numEnds = 1 := by rw [h.kind_eq]; rfl
      omega
    · exact this
  refine ⟨⟨a, ha⟩, rfl, ?_⟩
  show G.growEnd (w.castAdd 2) (a : ℕ) = _
  simp [growEnd]

/-- The half edge at a given end of a constituent is made of the models there. -/
theorem halfEdgeImage_of_endEquiv {H : GraphClasper o} {k : Fin H.numEdges × Bool}
    {x : Σ w, Fin (H.kind w).numEnds} (hx : H.endEquiv x = k) (S : Set V) :
    H.halfEdgeImage k S = H.constituentChart x.1 '' ((H.kind x.1).turn x.2 '' S) ∪
      H.edgeChart k.1 '' (edgeTurn k.2 '' S) := by
  subst hx
  unfold halfEdgeImage
  have e := H.endEquiv.symm_apply_apply x
  generalize H.endEquiv.symm (H.endEquiv x) = y at e
  subst e
  rfl

/-- A piece of the model in the box keeps its place in the half of an old edge. -/
theorem halfEdgeImage_grow (h : G.GrowRoom v δ) {S : Set V} (hS : S ⊆ slab)
    (i : Fin G.numEdges × Bool) :
    (grow h).halfEdgeImage (i.1.castAdd 2, i.2) S = G.halfEdgeImage i S := by
  obtain ⟨a, ha, hend⟩ := grow_endEquiv h (G.endEquiv.symm i)
  rw [Equiv.apply_symm_apply] at hend
  refine (halfEdgeImage_of_endEquiv hend S).trans ?_
  refine congrArg₂ _ ?_ ?_
  rotate_left
  · show G.growEdgeChart v δ _ '' _ = _
    simp [growEdgeChart]
  clear hend
  generalize G.endEquiv.symm i = x at a ha
  obtain ⟨w, b⟩ := x
  have hab : (Fin.castLE ((grow h).kind (w.castAdd 2)).numEnds_le a : Fin 3) =
      Fin.castLE (G.kind w).numEnds_le b := Fin.ext ha
  rw [Constituent.turn_eq, Constituent.turn_eq, hab]
  show G.growConstituentChart v δ (w.castAdd 2) '' _ = _
  simp only [growConstituentChart, Fin.addCases_left]
  split_ifs with hw
  · subst hw
    have hb : (Fin.castLE (G.kind w).numEnds_le b : Fin 3) = 0 := Fin.ext (show (b : ℕ) = 0 by
      have := b.isLt
      have h1 : (G.kind w).numEnds = 1 := by rw [h.kind_eq]; rfl
      omega)
    refine h.image_growChart (image_subset_iff.2 fun p hp => ?_)
    rw [mem_preimage, hb, nodeTurn_zero]
    exact hS hp
  · rfl

/-- The region grows inside the enlarged slices of the box. -/
theorem region_grow_subset (h : G.GrowRoom v δ) :
    (grow h).region ⊆ G.region ∪ G.constituentChart v '' growBox δ := by
  rintro x (hx | hx) <;> obtain ⟨w, hw⟩ := mem_iUnion.1 hx
  · induction w using Fin.addCases with
    | left u =>
      rcases h.image_constituent_cases u hw with hw | ⟨-, hw⟩
      · exact .inl (.inl (mem_iUnion.2 ⟨u, hw⟩))
      · exact .inr hw
    | right j => exact .inr (h.image_newLeaf_subset j hw)
  · induction w using Fin.addCases with
    | left e => exact .inl (.inr (mem_iUnion.2 ⟨e, by simpa [grow, growEdgeChart] using hw⟩))
    | right j => exact .inr (h.image_newEdge_subset j hw)

/-- Growing a tree gives a tree. -/
theorem IsTree.grow (hG : G.IsTree) (h : G.GrowRoom v δ) : (GraphClasper.grow h).IsTree := by
  have hold : ∀ u w, G.InSameComponent u w →
      (GraphClasper.grow h).InSameComponent (u.castAdd 2) (w.castAdd 2) := fun u w huw => by
    induction huw with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨p, q, hpq⟩ := hbc
      obtain ⟨p', -, hp⟩ := grow_endEquiv h ⟨b, p⟩
      obtain ⟨q', -, hq⟩ := grow_endEquiv h ⟨c, q⟩
      exact ih.tail ⟨p', q', by rw [hp, hq]; exact congrArg (Fin.castAdd 2) hpq⟩
  have h1 : (G.kind v).numEnds = 1 := by rw [h.kind_eq]; rfl
  have hnew : ∀ j, (GraphClasper.grow h).InSameComponent (v.castAdd 2) (Fin.natAdd _ j) ∧
      (GraphClasper.grow h).InSameComponent (Fin.natAdd _ j) (v.castAdd 2) := fun j => by
    let p : Fin (G.growKind v (v.castAdd 2)).numEnds :=
      ⟨(j : ℕ) + 1, by rw [GrowRoom.numEnds_castAdd, if_pos rfl]; omega⟩
    let q : Fin (G.growKind v (Fin.natAdd _ j)).numEnds := ⟨0, by simp [Constituent.numEnds]⟩
    have e : (G.growEnd (v.castAdd 2) (p : ℕ)).1 = (G.growEnd (Fin.natAdd _ j) (q : ℕ)).1 := by
      fin_cases j <;> simp [growEnd, h1, p]
    exact ⟨.single ⟨p, q, e⟩, .single ⟨q, p, e.symm⟩⟩
  have hto : ∀ w, (GraphClasper.grow h).InSameComponent w (v.castAdd 2) ∧
      (GraphClasper.grow h).InSameComponent (v.castAdd 2) w := fun w => by
    induction w using Fin.addCases with
    | left u => exact ⟨hold _ _ (hG.1.2 u v), hold _ _ (hG.1.2 v u)⟩
    | right j => exact (hnew j).symm
  refine ⟨⟨show 0 < G.numConstituents + 2 by omega, fun a b => (hto a).1.trans (hto b).2⟩, ?_⟩
  show G.numEdges + 2 + 1 = G.numConstituents + 2
  have := hG.2
  omega

/-- Growing a strict tree gives a strict one. -/
theorem IsStrict.grow (hG : G.IsTree) (hs : G.IsStrict) (h : G.GrowRoom v δ) :
    (GraphClasper.grow h).IsStrict := by
  refine ⟨fun w => ⟨Fin.natAdd _ (0 : Fin 2), (hG.grow h).1.2 _ _,
    show G.growKind v _ = _ from growKind_natAdd 0⟩, fun w => ?_⟩
  induction w using Fin.addCases with
  | left u =>
    show G.growKind v (u.castAdd 2) ≠ _
    rw [growKind_castAdd]
    split_ifs
    exacts [by decide, hs.2 u]
  | right j =>
    show G.growKind v (Fin.natAdd _ j) ≠ _
    simp

/-- Growing adds one node. -/
theorem numNodes_grow (h : G.GrowRoom v δ) : (grow h).numNodes = G.numNodes + 1 := by
  show Nat.card {w // G.growKind v w = .node} = Nat.card {w // G.kind w = .node} + 1
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  simp only [growKind_castAdd, growKind_natAdd, if_true, h.kind_eq, if_neg (show
    Constituent.diskLeaf ≠ Constituent.node by decide), Finset.sum_const_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.ne_of_mem_erase hw)]

/-- Growing raises the degree by one. -/
theorem treeDegree_grow (hG : G.IsTree) (h : G.GrowRoom v δ) :
    (grow h).treeDegree = G.treeDegree + 1 := by
  rw [treeDegree_eq _ (hG.grow h).1, treeDegree_eq _ hG.1, numNodes_grow]

end GraphClasper

end Canon
