import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Monoid

/-!
# Level sets of the potential of the band edge

Open sets with labellings by the vertices of a tree and a partition of unity subordinate to them
give, at every path class from the base point, a weighted family of vertices. Where some edge has a
potential in `(0, 1)` that edge is unique and its potential is a function on the space; every level
of this function is labelled by edges and its complement by vertices.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

open Path TreePotential

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  [MulAction (FundamentalGroup M x₀) V]

/-- Two path classes to one point differ by a loop at the base point. -/
theorem exists_loop_trans_eq {x : M} (p p' : Homotopic.Quotient x₀ x) :
    ∃ g : FundamentalGroup M x₀, g.toPath.trans p = p' :=
  ⟨FundamentalGroup.fromPath (p'.trans p.symm), by
    show (p'.trans p.symm).trans p = p'
    rw [Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.trans_refl]⟩

/-- An equivariant orientation of the edges of a tree on which a group acts without inversions. -/
theorem exists_orientation {G : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hinv : TreeSplitting.NoInversion G T) :
    ∃ pos : V → V → Prop, (∀ (g : G) u v, pos (g • u) (g • v) ↔ pos u v) ∧
      ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u) := by
  let q : V → V → Quotient (MulAction.orbitRel G (V × V)) := fun u v => Quotient.mk'' (u, v)
  refine ⟨fun u v => WellOrderingRel (q u v) (q v u), fun g u v => ?_, fun u v h => ?_⟩
  · have hq : ∀ a b : V, q (g • a) (g • b) = q a b := fun a b =>
      Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    show WellOrderingRel (q (g • u) (g • v)) (q (g • v) (g • u)) ↔ _
    rw [hq, hq]
  · have hne : q u v ≠ q v u := fun he => by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' he)
      exact hinv g h.symm (congrArg Prod.fst hg) (congrArg Prod.snd hg)
    constructor
    · exact fun h1 h2 => asymm h1 h2
    · intro h1
      exact ((trichotomous_of WellOrderingRel (q u v) (q v u)).resolve_right
        (by rintro (h2 | h2) <;> [exact hne h2; exact h1 h2]))

/-- Open sets labelled by the vertices of a tree, with a subordinate partition of unity and an
equivariant orientation of the edges. -/
structure BandData (T : SimpleGraph V) (x₀ : M) [MulAction (FundamentalGroup M x₀) V]
    (ι : Type*) [Fintype ι] where
  /-- The open sets. -/
  dom : ι → Set M
  isOpen_dom : ∀ i, IsOpen (dom i)
  /-- Their labellings. -/
  label : ∀ i, Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (dom i)
  /-- The weights. -/
  weight : ι → M → ℝ
  continuous_weight : ∀ i, Continuous (weight i)
  weight_nonneg : ∀ i x, 0 ≤ weight i x
  sum_weight : ∀ x, ∑ i, weight i x = 1
  tsupport_subset : ∀ i, tsupport (weight i) ⊆ dom i
  /-- A vertex that stands for labels outside their domain. -/
  root : V
  isTree : T.IsTree
  preservesAdj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T
  /-- The chosen orientation. -/
  pos : V → V → Prop
  pos_smul : ∀ (g : FundamentalGroup M x₀) u v, pos (g • u) (g • v) ↔ pos u v
  pos_iff : ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u)

namespace BandData

variable {T : SimpleGraph V} {ι : Type*} [Fintype ι] (D : BandData T x₀ ι)

open Classical in
/-- The vertices attached to a path class. -/
def labels (x : M) (p : Homotopic.Quotient x₀ x) (i : ι) : V :=
  if h : x ∈ D.dom i then (D.label i).toFun x h p else D.root

/-- The potential of an oriented edge at a path class, the weights taken at `y`. -/
def pot (x : M) (p : Homotopic.Quotient x₀ x) (y : M) (e : V × V) : ℝ :=
  potential T (fun i => D.weight i y) (D.labels x p) e.1 e.2

/-- The positively oriented edge with potential in `(0, 1)` at a path class. -/
def IsBand (x : M) (p : Homotopic.Quotient x₀ x) (e : V × V) : Prop :=
  T.Adj e.1 e.2 ∧ D.pos e.1 e.2 ∧ D.pot x p x e ∈ Ioo 0 1

/-- The points with a band edge. -/
def band : Set M :=
  {x | ∃ (p : Homotopic.Quotient x₀ x) (e : V × V), D.IsBand x p e}

open Classical in
/-- The potential of the band edge. -/
def height (x : M) : ℝ :=
  if h : x ∈ D.band then D.pot x h.choose x h.choose_spec.choose else 0

/-- A potential is continuous in the point. -/
theorem continuous_pot (x : M) (p : Homotopic.Quotient x₀ x) (e : V × V) :
    Continuous fun y => D.pot x p y e :=
  continuous_finsetSum _ fun i _ => (D.continuous_weight i).mul continuous_const

/-- A point where a weight is non-zero lies in the domain of that weight. -/
theorem mem_dom_of_weight_ne {i : ι} {x : M} (h : D.weight i x ≠ 0) : x ∈ D.dom i :=
  D.tsupport_subset i (subset_tsupport _ h)

/-- Turning the edge round replaces a potential by one minus it. -/
theorem pot_symm (x : M) (p : Homotopic.Quotient x₀ x) (y : M) {u v : V} (h : T.Adj u v) :
    D.pot x p y (v, u) = 1 - D.pot x p y (u, v) :=
  potential_symm D.isTree (D.sum_weight y) h

/-- A loop in front moves all edges. -/
theorem pot_loop {x y : M} (hxy : ∀ i, D.weight i y ≠ 0 → x ∈ D.dom i)
    (g : FundamentalGroup M x₀) (p : Homotopic.Quotient x₀ x) (e : V × V) :
    D.pot x (g.toPath.trans p) y (g⁻¹ • e) = D.pot x p y e := by
  rw [pot, pot, potential_congr (z' := fun i => g⁻¹ • D.labels x p i) fun i hi => ?_]
  · exact potential_smul D.isTree D.preservesAdj g⁻¹ _ _ _ _
  · simp only [labels, dif_pos (hxy i hi)]
    exact (D.label i).map_loop x (hxy i hi) g p

/-- Moving path and edge by the same loop keeps the potential. -/
theorem pot_loop_self (x : M) (g : FundamentalGroup M x₀) (p : Homotopic.Quotient x₀ x)
    (e : V × V) : D.pot x (g.toPath.trans p) x (g⁻¹ • e) = D.pot x p x e :=
  D.pot_loop (fun _ => D.mem_dom_of_weight_ne) g p e

/-- The orientation of the edges is invariant. -/
theorem pos_smul_pair (g : FundamentalGroup M x₀) (e : V × V) :
    D.pos (g • e).1 (g • e).2 ↔ D.pos e.1 e.2 := D.pos_smul g e.1 e.2

/-- Moving the path by a loop moves the band edge of a point along. -/
theorem IsBand.loop {x : M} {p : Homotopic.Quotient x₀ x} {e : V × V} (h : D.IsBand x p e)
    (g : FundamentalGroup M x₀) : D.IsBand x (g.toPath.trans p) (g⁻¹ • e) :=
  ⟨D.preservesAdj g⁻¹ h.1, (D.pos_smul_pair _ e).2 h.2.1, (D.pot_loop_self x g p e).symm ▸ h.2.2⟩

/-- A point has at most one band edge for a given path. -/
theorem IsBand.unique {x : M} {p : Homotopic.Quotient x₀ x} {e e' : V × V}
    (h : D.IsBand x p e) (h' : D.IsBand x p e') : e' = e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨u', v'⟩ := e'
  rcases Sym2.eq_iff.1 (edge_eq_of_potential_mem D.isTree (fun i => D.weight_nonneg i x)
    (D.sum_weight x) h.1 h'.1 h.2.2 h'.2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h'.2.1 ((D.pos_iff u' v' h'.1).1 · h.2.1)

/-- Every path class to a point of the band has a band edge, at which the height is read. -/
theorem exists_isBand {x : M} (hx : x ∈ D.band) (p : Homotopic.Quotient x₀ x) :
    ∃ e, D.IsBand x p e ∧ D.pot x p x e = D.height x := by
  obtain ⟨g, rfl⟩ := exists_loop_trans_eq hx.choose p
  refine ⟨_, hx.choose_spec.choose_spec.loop D g, ?_⟩
  rw [pot_loop_self, height, dif_pos hx]

/-- The height is the potential of the band edge. -/
theorem height_eq {x : M} {p : Homotopic.Quotient x₀ x} {e : V × V} (h : D.IsBand x p e) :
    D.height x = D.pot x p x e := by
  obtain ⟨e', he', heq⟩ := D.exists_isBand ⟨p, e, h⟩ p
  rw [← heq, IsBand.unique D h he']

/-- Heights in the band lie strictly between zero and one. -/
theorem height_mem_Ioo {x : M} (hx : x ∈ D.band) : D.height x ∈ Ioo 0 1 := by
  obtain ⟨p, e, h⟩ := hx
  exact D.height_eq h ▸ h.2.2

/-! ### Neighbourhoods -/

/-- A neighbourhood of `z` in which the relevant labels do not change. -/
structure IsSmallNhd (z : M) (O : Set M) : Prop where
  isOpen : IsOpen O
  mem : z ∈ O
  isPathConnected : IsPathConnected O
  subset_dom : ∀ i, ∀ y ∈ O, D.weight i y ≠ 0 → O ⊆ D.dom i

/-- Every point has a small neighbourhood. -/
theorem exists_isSmallNhd [LocallyPathConnectedSpace M] (z : M) : ∃ O, D.IsSmallNhd z O := by
  classical
  set N : Set M := ⋂ i, if z ∈ tsupport (D.weight i) then D.dom i else (tsupport (D.weight i))ᶜ
  have hN : IsOpen N := isOpen_iInter_of_finite fun i => by
    split_ifs
    exacts [D.isOpen_dom i, (isClosed_tsupport _).isOpen_compl]
  have hz : z ∈ N := mem_iInter.2 fun i => by
    split_ifs with h
    exacts [D.tsupport_subset i h, h]
  refine ⟨pathComponentIn N z, hN.pathComponentIn z, mem_pathComponentIn_self hz,
    isPathConnected_pathComponentIn hz, fun i y hy hw x hx => ?_⟩
  have hx' := mem_iInter.1 (pathComponentIn_subset hx) i
  have hy' := mem_iInter.1 (pathComponentIn_subset hy) i
  split_ifs at hx' hy' with h
  · exact hx'
  · exact absurd (subset_tsupport _ hw) hy'

variable {z : M} {O : Set M}

/-- A weight that is non-zero in a small neighbourhood has its centre in its domain. -/
theorem IsSmallNhd.weight_mem (hO : D.IsSmallNhd z O) {i : ι} {y : M} (hy : y ∈ O)
    (hw : D.weight i y ≠ 0) : z ∈ D.dom i :=
  hO.subset_dom i y hy hw hO.mem

/-- Inside a small neighbourhood the potential at the end of a path is read at its start. -/
theorem pot_trans (hO : D.IsSmallNhd z O) {a b : M} (p : Homotopic.Quotient x₀ a) (η : Path a b)
    (hη : ∀ t, η t ∈ O) {y : M} (hy : y ∈ O) (e : V × V) :
    D.pot b (p.trans (.mk η)) y e = D.pot a p y e := by
  refine potential_congr (fun i hi => ?_) _ _
  have hsub := hO.subset_dom i y hy hi
  have ha : a ∈ D.dom i := hsub (η.source ▸ hη 0)
  have hb : b ∈ D.dom i := hsub (η.target ▸ hη 1)
  simp only [labels, dif_pos ha, dif_pos hb]
  exact (D.label i).map_path a b ha hb p η fun t => hsub (hη t)

/-- Every path class to a point of a small neighbourhood comes from one to its centre. -/
theorem exists_eq_loop_trans (hO : D.IsSmallNhd z O) {a : M} (ha : a ∈ O)
    (p : Homotopic.Quotient x₀ z) (pa : Homotopic.Quotient x₀ a) :
    ∃ (g : FundamentalGroup M x₀) (δ : Path z a), (∀ t, δ t ∈ O) ∧
      (g.toPath.trans p).trans (.mk δ) = pa := by
  obtain ⟨δ, hδ⟩ := hO.isPathConnected.joinedIn z hO.mem a ha
  obtain ⟨g, hg⟩ := exists_loop_trans_eq p (pa.trans (.mk δ.symm))
  refine ⟨g, δ, hδ, ?_⟩
  rw [hg, Homotopic.Quotient.trans_assoc, Homotopic.Quotient.mk_symm,
    Homotopic.Quotient.symm_trans, Homotopic.Quotient.trans_refl]

/-- The edges that separate two labels at a path class. -/
def separating (x : M) (p : Homotopic.Quotient x₀ x) : Set (V × V) :=
  {e | T.Adj e.1 e.2 ∧
    ∃ i j, OnSide T e.1 e.2 (D.labels x p i) ∧ OnSide T e.2 e.1 (D.labels x p j)}

/-- The potential of an edge that separates no labels stays on one side of the unit interval. -/
theorem pot_of_notMem_separating {x : M} {p : Homotopic.Quotient x₀ x} {e : V × V}
    (h : T.Adj e.1 e.2) (he : e ∉ D.separating x p) :
    (∀ y, D.pot x p y e ≤ 0) ∨ ∀ y, 1 ≤ D.pot x p y e := by
  by_cases hall : ∀ i, OnSide T e.1 e.2 (D.labels x p i)
  · exact Or.inl fun y => potential_nonpos_of_onSide (fun i => D.weight_nonneg i y)
      fun i _ => hall i
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    refine Or.inr fun y => one_le_potential_of_onSide (fun i => D.weight_nonneg i y)
      (D.sum_weight y) fun i _ => (onSide_or D.isTree h _).resolve_left fun hi => ?_
    exact he ⟨h, i, j, hi, (onSide_or D.isTree h _).resolve_left hj⟩

/-- The band is open. -/
theorem isOpen_band [LocallyPathConnectedSpace M] : IsOpen D.band := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨p, e, h⟩ => ?_
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd x
  refine Filter.mem_of_superset ((hO.isOpen.inter (isOpen_Ioo.preimage
    (D.continuous_pot x p e))).mem_nhds ⟨hO.mem, h.2.2⟩) fun y ⟨hy, hye⟩ => ?_
  obtain ⟨η, hη⟩ := hO.isPathConnected.joinedIn x hO.mem y hy
  exact ⟨p.trans (.mk η), e, h.1, h.2.1, (D.pot_trans hO p η hη hy e).symm ▸ hye⟩

/-- Near a point of the band the height is the potential of one edge. -/
theorem eventuallyEq_height [LocallyPathConnectedSpace M] {x : M} {p : Homotopic.Quotient x₀ x}
    {e : V × V} (h : D.IsBand x p e) : D.height =ᶠ[𝓝 x] fun y => D.pot x p y e := by
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd x
  refine Filter.mem_of_superset ((hO.isOpen.inter (isOpen_Ioo.preimage
    (D.continuous_pot x p e))).mem_nhds ⟨hO.mem, h.2.2⟩) fun y ⟨hy, hye⟩ => ?_
  obtain ⟨η, hη⟩ := hO.isPathConnected.joinedIn x hO.mem y hy
  have hb : D.IsBand y (p.trans (.mk η)) e :=
    ⟨h.1, h.2.1, (D.pot_trans hO p η hη hy e).symm ▸ hye⟩
  exact (D.height_eq hb).trans (D.pot_trans hO p η hη hy e)

/-- The points of the band with height in a closed subset of `(0, 1)` form a closed set. -/
theorem isClosed_band_preimage [LocallyPathConnectedSpace M] {K : Set ℝ} (hK : IsClosed K)
    (hK01 : K ⊆ Ioo 0 1) : IsClosed {x ∈ D.band | D.height x ∈ K} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd x
  by_cases hp : Nonempty (Homotopic.Quotient x₀ x)
  swap
  · refine Filter.mem_of_superset (hO.isOpen.mem_nhds hO.mem) fun y hy ⟨⟨q, _⟩, _⟩ => hp ?_
    obtain ⟨η, -⟩ := hO.isPathConnected.joinedIn y hy x hO.mem
    exact ⟨q.trans (.mk η)⟩
  obtain ⟨p⟩ := hp
  set C := {e ∈ D.separating x p | D.pos e.1 e.2}
  have hC : C.Finite := (finite_separating D.isTree (D.labels x p)).subset fun e he => he.1
  have hCx : ∀ e ∈ C, D.pot x p x e ∉ K := fun e he hek => by
    have hb : D.IsBand x p e := ⟨he.1.1, he.2, hK01 hek⟩
    exact hx ⟨⟨p, e, hb⟩, (D.height_eq hb).symm ▸ hek⟩
  have hN : IsOpen (⋂ e ∈ C, (fun y => D.pot x p y e) ⁻¹' Kᶜ) :=
    hC.isOpen_biInter fun e _ => hK.isOpen_compl.preimage (D.continuous_pot x p e)
  refine Filter.mem_of_superset ((hO.isOpen.inter hN).mem_nhds ⟨hO.mem, mem_iInter₂.2 hCx⟩) ?_
  rintro y ⟨hy, hyN⟩ ⟨hyb, hyK⟩
  obtain ⟨η, hη⟩ := hO.isPathConnected.joinedIn x hO.mem y hy
  obtain ⟨e, hb, heq⟩ := D.exists_isBand hyb (p.trans (.mk η))
  rw [D.pot_trans hO p η hη hy e] at heq
  have hv : D.pot x p y e ∈ Ioo 0 1 := heq ▸ D.height_mem_Ioo hyb
  have hsep : e ∈ D.separating x p := by
    by_contra hn
    rcases D.pot_of_notMem_separating hb.1 hn with hle | hle <;>
      linarith [hle y, hv.1, hv.2]
  exact mem_iInter₂.1 hyN e ⟨hsep, hb.2.1⟩ (show D.pot x p y e ∈ K by rw [heq]; exact hyK)

/-- A set on which all labels are one vertex misses the band. -/
theorem notMem_band_of_labels_eq {x : M}
    (h : ∀ p : Homotopic.Quotient x₀ x, ∃ c, ∀ i, D.weight i x ≠ 0 → D.labels x p i = c) :
    x ∉ D.band := by
  rintro ⟨p, e, he, -, hv⟩
  obtain ⟨c, hc⟩ := h p
  rcases onSide_or D.isTree he c with hs | hs
  · have : D.pot x p x e ≤ 0 := potential_nonpos_of_onSide (fun i => D.weight_nonneg i x)
      fun i hi => (hc i hi).symm ▸ hs
    linarith [hv.1]
  · have : 1 ≤ D.pot x p x e := one_le_potential_of_onSide (fun i => D.weight_nonneg i x)
      (D.sum_weight x) fun i hi => (hc i hi).symm ▸ hs
    linarith [hv.2]

/-! ### The labellings -/

/-- The band is labelled by its band edge. -/
theorem exists_edgeLabelling [LocallyPathConnectedSpace M] :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) D.band,
      ∀ x (hx : x ∈ D.band) p, D.IsBand x p (L.toFun x hx p) := by
  choose edge hedge _ using fun x (hx : x ∈ D.band) p => D.exists_isBand hx p
  refine ⟨Labelling.ofLocal edge (fun x hx g p =>
    IsBand.unique D ((hedge x hx p).loop D g) (hedge x hx (g.toPath.trans p))) fun z hz => ?_,
    fun x hx p => hedge x hx p⟩
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd z
  obtain ⟨p, e, he⟩ := hz
  refine ⟨O ∩ (fun y => D.pot z p y e) ⁻¹' Ioo 0 1, (hO.isOpen.inter (isOpen_Ioo.preimage
    (D.continuous_pot z p e))).mem_nhds ⟨hO.mem, he.2.2⟩, fun a b ha hb pa η hη => ?_⟩
  have haO : a ∈ O ∩ (fun y => D.pot z p y e) ⁻¹' Ioo 0 1 := η.source ▸ (hη 0).1
  have hbO : b ∈ O ∩ (fun y => D.pot z p y e) ⁻¹' Ioo 0 1 := η.target ▸ (hη 1).1
  obtain ⟨g, δ, hδ, rfl⟩ := D.exists_eq_loop_trans hO haO.1 p pa
  have key : ∀ y (hy : y ∈ D.band), y ∈ O ∩ (fun y => D.pot z p y e) ⁻¹' Ioo 0 1 →
      ∀ ζ : Path z y, (∀ t, ζ t ∈ O) →
        edge y hy ((g.toPath.trans p).trans (.mk ζ)) = g⁻¹ • e := fun y hy hyO ζ hζ => by
    refine IsBand.unique D ⟨D.preservesAdj g⁻¹ he.1, (D.pos_smul_pair _ e).2 he.2.1, ?_⟩
      (hedge y hy _)
    rw [D.pot_trans hO _ ζ hζ hyO.1, D.pot_loop (fun i => hO.weight_mem D hyO.1) g p e]
    exact hyO.2
  rw [key a ha haO δ hδ, Homotopic.Quotient.trans_assoc, ← Homotopic.Quotient.mk_trans]
  refine key b hb hbO _ fun t => ?_
  rcases Path.trans_range δ η ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hδ s
  · exact hs ▸ (hη s).1.1

open Classical in
/-- The thresholds of a level. -/
def thr (c : ℝ) (u v : V) : ℝ := if D.pos u v then c else 1 - c

/-- The threshold of an edge is positive, and the two thresholds of an edge add up to one. -/
theorem thr_spec {c : ℝ} (hc : c ∈ Ioo 0 1) (u v : V) (h : T.Adj u v) :
    0 < D.thr c u v ∧ D.thr c v u = 1 - D.thr c u v := by
  have := D.pos_iff u v h
  unfold thr
  by_cases hp : D.pos u v
  · rw [if_pos hp, if_neg (this.1 hp)]
    exact ⟨hc.1, rfl⟩
  · have hp' : D.pos v u := by_contra fun h' => hp (this.2 h')
    rw [if_neg hp, if_pos hp']
    exact ⟨by linarith [hc.2], by ring⟩

/-- The thresholds are invariant. -/
theorem thr_smul (c : ℝ) (g : FundamentalGroup M x₀) (u v : V) :
    D.thr c (g • u) (g • v) = D.thr c u v := by
  unfold thr
  by_cases hp : D.pos u v <;> simp [hp, D.pos_smul]

/-- Away from a level no edge has its threshold as potential. -/
theorem pot_ne_thr {c : ℝ} (hc : c ∈ Ioo 0 1) {x : M} (hx : x ∉ {x ∈ D.band | D.height x = c})
    (p : Homotopic.Quotient x₀ x) (u v : V) (h : T.Adj u v) :
    D.pot x p x (u, v) ≠ D.thr c u v := by
  intro he
  unfold thr at he
  by_cases hp : D.pos u v
  · rw [if_pos hp] at he
    have hb : D.IsBand x p (u, v) := ⟨h, hp, he.symm ▸ hc⟩
    exact hx ⟨⟨p, _, hb⟩, (D.height_eq hb).trans he⟩
  · rw [if_neg hp] at he
    have hp' : D.pos v u := by_contra fun h' => hp ((D.pos_iff u v h).2 h')
    have he' : D.pot x p x (v, u) = c := by rw [D.pot_symm x p x h, he]; ring
    have hb : D.IsBand x p (v, u) := ⟨h.symm, hp', he'.symm ▸ hc⟩
    exact hx ⟨⟨p, _, hb⟩, (D.height_eq hb).trans he'⟩

/-- Moving the path by a loop moves the sink along. -/
theorem isSink_loop {c : ℝ} {x y : M} (hxy : ∀ i, D.weight i y ≠ 0 → x ∈ D.dom i)
    (g : FundamentalGroup M x₀) {p : Homotopic.Quotient x₀ x} {v : V}
    (h : IsSink T (fun i => D.weight i y) (D.labels x p) (D.thr c) v) :
    IsSink T (fun i => D.weight i y) (D.labels x (g.toPath.trans p)) (D.thr c) (g⁻¹ • v) := by
  intro u hu
  have hu' : T.Adj v (g • u) := by simpa using D.preservesAdj g hu
  have h1 := h (g • u) hu'
  have h2 := D.pot_loop hxy g p (g • u, v)
  rw [Prod.smul_mk, inv_smul_smul] at h2
  simp only [pot] at h2
  rw [h2]
  calc D.thr c u (g⁻¹ • v) = D.thr c (g • u) v := by
        rw [← D.thr_smul c g u, smul_inv_smul]
    _ < _ := h1

/-- The complement of a level is labelled by the vertices favoured by all edges. -/
theorem exists_vertexLabelling [LocallyPathConnectedSpace M] {c : ℝ} (hc : c ∈ Ioo 0 1) :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
        {x ∈ D.band | D.height x = c}ᶜ,
      ∀ x hx p, IsSink T (fun i => D.weight i x) (D.labels x p) (D.thr c) (L.toFun x hx p) := by
  choose sink hsink using fun x (hx : x ∈ {x ∈ D.band | D.height x = c}ᶜ)
      (p : Homotopic.Quotient x₀ x) =>
    exists_isSink (z := D.labels x p) D.isTree (fun i => D.weight_nonneg i x) (D.sum_weight x)
      (D.thr_spec hc) (D.pot_ne_thr hc hx p)
  refine ⟨Labelling.ofLocal sink (fun x hx g p => ?_) fun z hz => ?_, hsink⟩
  · exact isSink_unique D.isTree (fun i => D.weight_nonneg i x) (D.sum_weight x) (D.thr_spec hc)
      (hsink x hx _) (D.isSink_loop (fun _ => D.mem_dom_of_weight_ne) g (hsink x hx p))
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd z
  by_cases hp : Nonempty (Homotopic.Quotient x₀ z)
  swap
  · refine ⟨O, hO.isOpen.mem_nhds hO.mem, fun a b _ _ pa η hη => absurd ?_ hp⟩
    obtain ⟨δ, -⟩ := hO.isPathConnected.joinedIn a (η.source ▸ (hη 0).1) z hO.mem
    exact ⟨pa.trans (.mk δ)⟩
  obtain ⟨p⟩ := hp
  set C := {e ∈ D.separating z p | D.pos e.1 e.2}
  have hC : C.Finite := (finite_separating D.isTree (D.labels z p)).subset fun e he => he.1
  -- no edge changes its favoured side
  let N : V × V → Set M := fun e => if c < D.pot z p z e
    then {y | c < D.pot z p y e} else {y | D.pot z p y e < c}
  have hN : IsOpen (⋂ e ∈ C, N e) := hC.isOpen_biInter fun e _ => by
    simp only [N]
    split_ifs
    exacts [isOpen_lt continuous_const (D.continuous_pot z p e),
      isOpen_lt (D.continuous_pot z p e) continuous_const]
  have hzN : z ∈ ⋂ e ∈ C, N e := mem_iInter₂.2 fun e he => by
    simp only [N]
    split_ifs with hlt
    · exact hlt
    · refine lt_of_le_of_ne (not_lt.1 hlt) fun heq => D.pot_ne_thr hc hz p e.1 e.2 he.1.1 ?_
      rw [thr, if_pos he.2]
      exact heq
  refine ⟨O ∩ ⋂ e ∈ C, N e, (hO.isOpen.inter hN).mem_nhds ⟨hO.mem, hzN⟩,
    fun a b ha hb pa η hη => ?_⟩
  have hpos : ∀ y ∈ O ∩ ⋂ e ∈ C, N e, ∀ e : V × V, T.Adj e.1 e.2 → D.pos e.1 e.2 →
      D.pot z p y e ≠ c ∧ (c < D.pot z p y e ↔ c < D.pot z p z e) := by
    intro y hy e hadj he
    by_cases hs : e ∈ D.separating z p
    · have := mem_iInter₂.1 hy.2 e ⟨hs, he⟩
      simp only [N] at this
      split_ifs at this with hlt
      · exact ⟨ne_of_gt this, iff_of_true this hlt⟩
      · exact ⟨ne_of_lt this, iff_of_false (not_lt.2 (le_of_lt this)) hlt⟩
    · rcases D.pot_of_notMem_separating hadj hs with hle | hle
      · exact ⟨ne_of_lt (lt_of_le_of_lt (hle y) hc.1),
          iff_of_false (by linarith [hle y, hc.1]) (by linarith [hle z, hc.1])⟩
      · exact ⟨ne_of_gt (lt_of_lt_of_le hc.2 (hle y)),
          iff_of_true (by linarith [hle y, hc.2]) (by linarith [hle z, hc.2])⟩
  have hsame : ∀ y ∈ O ∩ ⋂ e ∈ C, N e,
      IsSink T (fun i => D.weight i y) (D.labels z p) (D.thr c) (sink z hz p) := by
    intro y hy u hu
    have h1 : D.thr c u (sink z hz p) < D.pot z p z (u, sink z hz p) := hsink z hz p u hu
    show D.thr c u (sink z hz p) < D.pot z p y (u, sink z hz p)
    by_cases hp' : D.pos u (sink z hz p)
    · rw [thr, if_pos hp'] at h1 ⊢
      exact (hpos y hy (u, sink z hz p) hu.symm hp').2.2 h1
    · have hp'' : D.pos (sink z hz p) u := by_contra fun h' => h' ((D.pos_iff _ _ hu).2 hp')
      obtain ⟨hne, hiff⟩ := hpos y hy (sink z hz p, u) hu hp''
      rw [thr, if_neg hp', D.pot_symm z p _ hu] at h1 ⊢
      have h2 : ¬ c < D.pot z p y (sink z hz p, u) := fun h => by
        have := hiff.1 h
        linarith
      have h3 := lt_of_le_of_ne (not_lt.1 h2) hne
      linarith
  obtain ⟨g, δ, hδ, rfl⟩ := D.exists_eq_loop_trans hO (η.source ▸ (hη 0).1.1) p pa
  have key : ∀ y (hy : y ∈ {x ∈ D.band | D.height x = c}ᶜ), y ∈ O ∩ (⋂ e ∈ C, N e) →
      ∀ ζ : Path z y, (∀ t, ζ t ∈ O) →
        sink y hy ((g.toPath.trans p).trans (.mk ζ)) = g⁻¹ • sink z hz p := fun y hy hyO ζ hζ => by
    refine isSink_unique D.isTree (fun i => D.weight_nonneg i y) (D.sum_weight y) (D.thr_spec hc)
      (hsink y hy _) fun u hu => ?_
    have h1 := D.isSink_loop (fun i => hO.weight_mem D hyO.1) g (hsame y hyO) u hu
    exact lt_of_lt_of_eq h1 (D.pot_trans hO (g.toPath.trans p) ζ hζ hyO.1 (u, _)).symm
  rw [key a ha (η.source ▸ (hη 0).1) δ hδ, Homotopic.Quotient.trans_assoc,
    ← Homotopic.Quotient.mk_trans]
  refine key b hb (η.target ▸ (hη 1).1) _ fun t => ?_
  rcases Path.trans_range δ η ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hδ s
  · exact hs ▸ (hη s).1.1

end BandData

end Canon
