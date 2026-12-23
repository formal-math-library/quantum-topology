/-
The limit of a sequence of discs as rooted data.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleComponent
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Datum
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Data

/-!
# The root and its trees

A limit at the root with a tree of bubbles at each of its points of concentration is joined into
one tree of components.  The root is a disc; a tree at a point of the edge begins with a disc and
one at an interior point with a sphere.  The parameters of a vertex in a tree are those of the
tree, moved to its point and read in the parameter of the root.

## Main definitions

* `Symplectic.GromovCompactness.PointTrees`: one tree at each point.
* `PointTrees.data`: the joined components; `PointTrees.param`: their parameters.

## Main results

* `PointTrees.isDiscAutomorphism_param`, `PointTrees.collapsesTo_param`,
  `PointTrees.eventually_smul_mem_closedDisc`: the parameters.
* `PointTrees.isStable_data`, `PointTrees.isCollapsed_data`: stability.
* `PointTrees.sum_below_energy`, `PointTrees.sum_energy`: the energies of branches.
-/

open Filter Topology Set Metric Matrix JHolomorphic MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The half plane is seen on the edge only. -/
@[simp] theorem nodeSide_eq_halfPlane_iff {z : ℝ × ℝ} : nodeSide z = halfPlane ↔ z.1 = 0 := by
  rw [nodeSide]
  split_ifs with h <;> simp [h, halfPlane_ne_univ.symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X}

/-- A vertex on a half plane is centred on the edge, and so is the root above it. -/
theorem BubbleTree.centre_fst_eq_zero {S : Set (ℝ × ℝ)} {m : ℝ}
    (T : BubbleTree L e Ω J₀ ħ S v w m) (i : T.vertex) (hi : T.side i = halfPlane) :
    S = halfPlane ∧ ∀ k, (T.centre i k).1 = 0 := by
  refine T.induction (P := fun i => T.side i = halfPlane →
    S = halfPlane ∧ ∀ k, (T.centre i k).1 = 0) (fun hr => ⟨T.side_root.symm.trans hr, fun k => ?_⟩)
    (fun i j h ih hs => ?_) i hi
  · have hc := (T.rel_pos_and_mem T.root k).2
    rw [hr, scalingCentres_halfPlane] at hc
    rw [T.centre_root]
    exact hc
  · obtain ⟨hj, ha⟩ := T.side_parent_eq_halfPlane h hs
    obtain ⟨hS, hcj⟩ := ih hj
    refine ⟨hS, fun k => ?_⟩
    have hc := (T.rel_pos_and_mem i k).2
    rw [hs, scalingCentres_halfPlane] at hc
    simp [T.centre_eq i j h k, affineMap, hcj k, ha, show (T.relCentre i k).1 = 0 from hc]

/-- A tree at each of the points `B`, of the maps `v` seen there, with the amounts `mass`. -/
abbrev PointTrees (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ħ : ℝ)
    (v : ℕ → ℝ × ℝ → X) (w : ℝ × ℝ → X) (B : Finset (ℝ × ℝ)) (mass : ℝ × ℝ → ℝ) :=
  ∀ z : B, BubbleTree L e Ω J₀ ħ (nodeSide z.1) (fun k => v k ∘ affineMap z.1 1)
    (w ∘ affineMap z.1 1) (mass z.1)

namespace PointTrees

variable {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ} (T : PointTrees L e Ω J₀ ħ v w B mass)

/-- The vertices: the root, and the vertices of the trees. -/
abbrev Vertex : Type := Option (Σ z : B, (T z).vertex)

/-- The parent. -/
def parentFn (x : T.Vertex) : T.Vertex :=
  x.bind fun a => ((T a.1).parent a.2).map (Sigma.mk a.1)

/-- The height above the root. -/
def height (x : T.Vertex) : ℕ := x.elim 0 fun a => (T a.1).depth a.2 + 1

/-- The side of a vertex. -/
def side (x : T.Vertex) : Set (ℝ × ℝ) := x.elim halfPlane fun a => (T a.1).side a.2

/-- The energy of a vertex. -/
def energy (x : T.Vertex) : ℝ :=
  x.elim (energyOn Ω e halfPlane w univ).toReal fun a =>
    (energyOn Ω e ((T a.1).side a.2) ((T a.1).limit a.2) univ).toReal

/-- The component of a vertex, with the value `q` of the root at infinity. -/
def component (q : X) (x : T.Vertex) : OnePoint ℂ → X :=
  x.elim (fun y => sphereOfPlane w q (cayleyGL • y)) fun a => (T a.1).component a.2

/-- The point of a vertex towards its parent. -/
def upNode (x : T.Vertex) : OnePoint ℂ := x.elim OnePoint.infty fun a => (T a.1).upNode a.2

/-- The point of the parent at which a vertex sits. -/
def downNode (x : T.Vertex) : OnePoint ℂ :=
  x.elim OnePoint.infty fun a => ((T a.1).parent a.2).elim (cayleyGL • planePoint a.1.1)
    fun _ => (T a.1).downNode a.2

/-- The parameter of a vertex, read in the parameter `g` of the root. -/
def param (g : ℕ → GL (Fin 2) ℂ) (x : T.Vertex) (k : ℕ) : GL (Fin 2) ℂ :=
  x.elim (g k) fun a => g k * cayleyGL * planeFrame a.1.1 1 * (T a.1).param a.2 k

/-- The parent of a vertex in a tree. -/
theorem parentFn_some {z : B} {i : (T z).vertex} (hi : i ≠ (T z).root) :
    T.parentFn (some ⟨z, i⟩) = some ⟨z, (T z).parentFn i⟩ := by
  simp [parentFn, (T z).parent_eq_some hi]

/-- The parent of the root of a tree. -/
theorem parentFn_root (z : B) : T.parentFn (some ⟨z, (T z).root⟩) = none := by
  simp [parentFn, ((T z).parent_eq_none _).2 rfl]

/-- A vertex whose parent is the root is the root of a tree. -/
theorem parentFn_eq_none_iff {z : B} {i : (T z).vertex} :
    T.parentFn (some ⟨z, i⟩) = none ↔ i = (T z).root := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => h ▸ T.parentFn_root z⟩
  simp [T.parentFn_some hi] at h

/-- The joined tree is rooted. -/
theorem isRootedBy : IsRootedBy T.parentFn none T.height := by
  rintro (_ | ⟨z, i⟩) hx
  · exact absurd rfl hx
  · rcases eq_or_ne i (T z).root with rfl | hi
    · simp [T.parentFn_root, height]
    · simpa [T.parentFn_some hi, height] using (T z).isRootedBy i hi

/-- The lower point of the root of a tree. -/
theorem downNode_root (z : B) :
    T.downNode (some ⟨z, (T z).root⟩) = cayleyGL • planePoint z.1 := by
  simp [downNode, ((T z).parent_eq_none _).2 rfl]

/-- The lower point of another vertex of a tree. -/
theorem downNode_some {z : B} {i : (T z).vertex} (hi : i ≠ (T z).root) :
    T.downNode (some ⟨z, i⟩) = (T z).downNode i := by
  simp [downNode, (T z).parent_eq_some hi]

/-- **The joined components.**  It is reducible, so that its vertices are those of the join. -/
@[reducible] def data (q : X) (hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane) : RootedData X where
  vertex := T.Vertex
  fintype := by have := fun z => (T z).fintype; exact inferInstance
  root := none
  parent := T.parentFn
  rank := T.height
  isRootedBy := T.isRootedBy
  isDisc x := T.side x = halfPlane
  isDisc_root := rfl
  isDisc_parent := by
    rintro (_ | ⟨z, i⟩) hx hd
    · exact absurd rfl hx
    · rcases eq_or_ne i (T z).root with rfl | hi
      · simp [T.parentFn_root, side]
      · rw [T.parentFn_some hi]
        exact ((T z).side_parent_eq_halfPlane ((T z).parent_eq_some hi) hd).1
  comp := T.component q
  up := T.upNode
  down := T.downNode
  up_disc := by
    rintro (_ | ⟨z, i⟩) hx hd
    · exact absurd rfl hx
    · exact ⟨-1, by simp, (T z).upNode_halfPlane hd⟩
  down_disc := by
    rintro (_ | ⟨z, i⟩) hx hd
    · exact absurd rfl hx
    · rcases eq_or_ne i (T z).root with rfl | hi
      · have hz := nodeSide_eq_halfPlane_iff.1 ((T z).side_root.symm.trans hd)
        obtain ⟨u, hu, hcircle, -⟩ := exists_norm_cayley_planePoint hz.ge
        exact ⟨u, hcircle hz, (T.downNode_root z).trans hu⟩
      · rw [T.downNode_some hi]
        exact (T z).downNode_halfPlane hi hd
  down_sphere := by
    rintro (_ | ⟨z, i⟩) hx hd hp
    · exact absurd rfl hx
    · have hi' : (T z).side i = univ := ((T z).isCurveSide i).resolve_right hd
      rcases eq_or_ne i (T z).root with rfl | hi
      · have hz : z.1.1 ≠ 0 := fun h =>
          hd ((T z).side_root.trans (nodeSide_eq_halfPlane_iff.2 h))
        have hnn : 0 ≤ z.1.1 := (hB z.2).1
        obtain ⟨u, hu, -, hin⟩ := exists_norm_cayley_planePoint hnn
        exact ⟨u, hin (lt_of_le_of_ne hnn (Ne.symm hz)), (T.downNode_root z).trans hu⟩
      · rw [T.parentFn_some hi] at hp
        rw [T.downNode_some hi]
        exact (T z).downNode_univ hi hi' hp
  down_inj := by
    rintro (_ | ⟨z, i⟩) (_ | ⟨z', i'⟩) hx hx' hp hd
    · rfl
    · exact absurd rfl hx
    · exact absurd rfl hx'
    rcases eq_or_ne i (T z).root with rfl | hi
    · rw [T.parentFn_root, eq_comm, T.parentFn_eq_none_iff] at hp
      subst hp
      rw [T.downNode_root, T.downNode_root, smul_left_cancel_iff, planePoint, planePoint,
        OnePoint.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq] at hd
      obtain rfl := Subtype.ext hd
      rfl
    · rcases eq_or_ne i' (T z').root with rfl | hi'
      · rw [T.parentFn_root, T.parentFn_eq_none_iff] at hp
        exact absurd hp hi
      · rw [T.parentFn_some hi, T.parentFn_some hi', Option.some_inj] at hp
        obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hp
        rw [T.downNode_some hi, T.downNode_some hi'] at hd
        rw [(T z).downNode_inj hi hi' (eq_of_heq hp) hd]
  down_ne_up := by
    rintro (_ | ⟨z, i⟩) hx hp
    · exact absurd rfl hx
    · rcases eq_or_ne i (T z).root with rfl | hi
      · exact absurd (T.parentFn_root z) hp
      · rw [T.parentFn_some hi, T.downNode_some hi]
        exact (T z).downNode_ne_upNode i
  comp_up := by
    rintro (_ | ⟨z, i⟩) hx
    · exact absurd rfl hx
    · show (T z).component i ((T z).upNode i) = _
      rcases eq_or_ne i (T z).root with rfl | hi
      · rw [T.parentFn_root, T.downNode_root, (T z).component_upNode, (T z).value_root]
        show w (affineMap z.1 1 0) = sphereOfPlane w q (cayleyGL • cayleyGL • planePoint z.1)
        rw [cayleyGL_smul_smul]
        simp [sphereOfPlane, planePoint, affineMap]
      · rw [T.parentFn_some hi, T.downNode_some hi]
        exact ((T z).component_downNode hi).symm

section Param

variable {g : ℕ → GL (Fin 2) ℂ} {q : X} {hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane}

/-- **A disc is parametrised by automorphisms of the disc.** -/
theorem isDiscAutomorphism_param (hg : ∀ k, IsDiscAutomorphism (g k)) (x : T.Vertex)
    (hx : T.side x = halfPlane) (k : ℕ) : IsDiscAutomorphism (T.param g x k) := by
  rcases x with _ | ⟨z, i⟩
  · exact hg k
  · have hs : (T z).side i = halfPlane := hx
    obtain ⟨hS, hc⟩ := (T z).centre_fst_eq_zero i hs
    have hr := (T z).scale_pos i k
    have heq : T.param g (some ⟨z, i⟩) k =
        g k * (cayleyGL * planeFrame (affineMap z.1 1 ((T z).centre i k))
          (1 * (T z).scale i k) * cayleyGL) := by
      rw [← planeFrame_mul one_ne_zero hr.ne']
      simp only [param, Option.elim_some, BubbleTree.param, hs, sideChart_halfPlane, mul_assoc]
    rw [heq]
    refine isDiscAutomorphism_mul (hg k) (preservesHalfSphere_planeFrame ?_ (by simpa using hr)
      ).isDiscAutomorphism
    simp [affineMap, nodeSide_eq_halfPlane_iff.1 hS, hc k]

/-- **Collapse along every edge.** -/
theorem collapsesTo_param (x : T.Vertex) (hx : x ≠ none) :
    CollapsesTo (fun k => (T.param g (T.parentFn x) k)⁻¹ * T.param g x k) atTop (T.upNode x)
      (T.downNode x) := by
  rcases x with _ | ⟨z, i⟩
  · exact absurd rfl hx
  rcases eq_or_ne i (T z).root with rfl | hi
  · rw [T.parentFn_root, T.downNode_root]
    set i := (T z).root
    have hr : ∀ k, ((T z).scale i k : ℂ) ≠ 0 := fun k =>
      Complex.ofReal_ne_zero.2 ((T z).scale_pos i k).ne'
    have hc : Tendsto (fun k => Complex.equivRealProdCLM.symm
        (affineMap z.1 1 ((T z).centre i k))) atTop (𝓝 (Complex.equivRealProdCLM.symm z.1)) := by
      refine (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp ?_
      simpa [affineMap] using ((T z).tendsto_centre_scale i).1.const_add z.1
    have hbase := (collapsesTo_sphereChild hr hc ((T z).tendsto_centre_scale i).2).conj cayleyGL
      (sideChart ((T z).side i))
    rw [sideChart_inv_smul] at hbase
    refine hbase.congr (Eventually.of_forall fun k => ?_)
    have hne := ((T z).scale_pos i k).ne'
    simp only [param, Option.elim_some, Option.elim_none, BubbleTree.param]
    rw [mul_assoc (g k * cayleyGL), ← mul_assoc (planeFrame z.1 1),
      planeFrame_mul one_ne_zero hne, one_mul, planeFrame_eq hne]
    group
  · rw [T.parentFn_some hi, T.downNode_some hi]
    refine ((T z).collapsesTo_param hi).congr (Eventually.of_forall fun k => ?_)
    simp only [param, Option.elim_some]
    group

/-- **Off the node towards the parent a sphere is eventually parametrised inside the disc.** -/
theorem eventually_smul_mem_closedDisc (hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane)
    (hg : ∀ k, IsDiscAutomorphism (g k)) (x : T.Vertex)
    (hx : T.side x ≠ halfPlane) {y : OnePoint ℂ} (hy : y ≠ T.upNode x) :
    ∀ᶠ r : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 y, T.param g x r.1 • r.2 ∈ closedDisc := by
  rcases x with _ | ⟨z, i⟩
  · exact absurd rfl hx
  have hs : (T z).side i = univ := ((T z).isCurveSide i).resolve_right hx
  have hy' : y ≠ OnePoint.infty := by
    simpa [upNode, BubbleTree.upNode, hs] using hy
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy'
  set R := ‖Complex.equivRealProdCLM c‖ + 1
  -- the points near `c` go to points seen on the plane, then to the side seen at `z`
  have hev1 := (T z).eventually_mem_side i R
  obtain ⟨htc, hts⟩ := (T z).tendsto_centre_scale i
  have hev2 : ∀ᶠ k in atTop, nodeSide z.1 = univ →
      ‖(T z).centre i k‖ + (T z).scale i k * R < z.1.1 := by
    by_cases hz : z.1.1 = 0
    · exact Eventually.of_forall fun k h =>
        absurd ((nodeSide_eq_halfPlane_iff.2 hz).symm.trans h) halfPlane_ne_univ
    · have hpos : 0 < z.1.1 := lt_of_le_of_ne (hB z.2).1 (Ne.symm hz)
      have hlim : Tendsto (fun k => ‖(T z).centre i k‖ + (T z).scale i k * R) atTop (𝓝 0) := by
        simpa using htc.norm.add (hts.mul_const R)
      exact (hlim.eventually_lt_const hpos).mono fun k hk _ => hk
  have hU : OnePoint.some '' (Complex.equivRealProdCLM ⁻¹' ball 0 R) ∈ 𝓝 (c : OnePoint ℂ) :=
    (OnePoint.isOpen_image_coe.2 (isOpen_ball.preimage
      Complex.equivRealProdCLM.continuous)).mem_nhds
      ⟨c, by simp [R], rfl⟩
  filter_upwards [(hev1.and hev2).prod_mk hU] with ⟨k, y'⟩ ⟨⟨hk1, hk2⟩, ⟨a, ha, hay⟩⟩
  subst hay
  set ζ := Complex.equivRealProdCLM a
  set p := affineMap ((T z).centre i k) ((T z).scale i k) ζ
  have hpa : planePoint ζ = (a : OnePoint ℂ) :=
    congrArg _ (Complex.equivRealProdCLM.symm_apply_apply a)
  show T.param g (some ⟨z, i⟩) k • (a : OnePoint ℂ) ∈ closedDisc
  rw [← hpa]
  simp only [param, Option.elim_some, BubbleTree.param, hs, sideChart_univ, mul_one, mul_smul,
    planeFrame_smul_planePoint ((T z).scale_pos i k).ne', planeFrame_smul_planePoint one_ne_zero]
  rw [isDiscAutomorphism_iff.1 (hg k), cayleyGL_smul_mem_closedDisc, planePoint,
    coe_mem_halfSphere]
  have hp : p ∈ nodeSide z.1 := (hk1 ζ ha).2 (hs ▸ mem_univ ζ)
  have hre : (Complex.equivRealProdCLM.symm (affineMap z.1 1 p)).re = z.1.1 + p.1 := by
    simp [Complex.equivRealProdCLM_symm_apply, affineMap]
  rw [hre]
  by_cases hz : z.1.1 = 0
  · rw [nodeSide_eq_halfPlane_iff.2 hz] at hp
    rw [hz, zero_add]
    exact hp.1
  · have hz' : nodeSide z.1 = univ := by simp [nodeSide, hz]
    have hbound : ‖p‖ ≤ ‖(T z).centre i k‖ + (T z).scale i k * R := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg ((T z).scale_pos i k).le]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ha).le ((T z).scale_pos i k).le
    have hp1 : |p.1| ≤ ‖p‖ := le_trans (le_of_eq (Real.norm_eq_abs _).symm) (norm_fst_le p)
    linarith [hk2 hz', neg_abs_le p.1]

end Param

section Energy

variable {q : X} {hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane}

/-- The children of the root are the roots of the trees. -/
theorem children_root :
    (T.data q hB).children none = range fun z : B => some ⟨z, (T z).root⟩ := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    rcases x with _ | ⟨z, i⟩
    · exact absurd rfl hx
    · exact ⟨z, by rw [T.parentFn_eq_none_iff.1 hp]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Option.some_ne_none _, T.parentFn_root z⟩

/-- The children of a vertex of a tree are its children there. -/
theorem children_some (z : B) (i : (T z).vertex) :
    (T.data q hB).children (some ⟨z, i⟩) =
      (fun c => some ⟨z, c⟩) '' {c | c ≠ (T z).root ∧ (T z).parentFn c = i} := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    rcases x with _ | ⟨z', c⟩
    · exact absurd rfl hx
    · replace hp : T.parentFn (some ⟨z', c⟩) = some ⟨z, i⟩ := hp
      rcases eq_or_ne c (T z').root with rfl | hc
      · rw [T.parentFn_root] at hp
        exact absurd hp.symm (Option.some_ne_none _)
      · rw [T.parentFn_some hc, Option.some_inj] at hp
        obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hp
        exact ⟨c, ⟨hc, eq_of_heq hp⟩, rfl⟩
  · rintro ⟨c, ⟨hc, rfl⟩, rfl⟩
    exact ⟨Option.some_ne_none _, T.parentFn_some hc⟩

/-- Distinct roots of trees are distinct vertices. -/
theorem injective_root : Function.Injective fun z : B => (some ⟨z, (T z).root⟩ : T.Vertex) :=
  fun _ _ h => (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).1

open Classical in
/-- **The root weighs its children**: discs once and spheres twice. -/
theorem nodeWeight_eq_children :
    {x ∈ (T.data q hB).children none | (T.data q hB).isDisc x}.ncard +
      2 * {x ∈ (T.data q hB).children none | ¬(T.data q hB).isDisc x}.ncard = nodeWeight B := by
  have hcard : ∀ P : ℝ × ℝ → Prop, ∀ Q : (T.data q hB).vertex → Prop,
      (∀ z : B, Q (some ⟨z, (T z).root⟩) ↔ P z.1) →
        {x ∈ (T.data q hB).children none | Q x}.ncard = (B.filter P).card := fun P Q hPQ => by
    have : {x ∈ (T.data q hB).children none | Q x} =
        (fun z : B => (some ⟨z, (T z).root⟩ : T.Vertex)) '' {z | P z.1} := by
      rw [T.children_root]
      ext x
      constructor
      · rintro ⟨⟨z, rfl⟩, hQ⟩
        exact ⟨z, (hPQ z).1 hQ, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, (hPQ z).2 hz⟩
    rw [this, ncard_image_of_injective _ T.injective_root,
      show {z : B | P z.1} = Subtype.val ⁻¹' (B.filter P : Set (ℝ × ℝ)) by ext z; simp,
      ncard_preimage_of_injective_subset_range Subtype.val_injective ?_, ncard_coe_finset]
    intro a ha
    exact ⟨⟨a, (Finset.mem_filter.1 ha).1⟩, rfl⟩
  have hd : ∀ z : B, (T.data q hB).isDisc (some ⟨z, (T z).root⟩) ↔ z.1.1 = 0 := fun z => by
    show (T z).side (T z).root = halfPlane ↔ _
    rw [(T z).side_root, nodeSide_eq_halfPlane_iff]
  rw [hcard (fun a => a.1 = 0) _ hd, hcard (fun a => ¬a.1 = 0) _ fun z => not_congr (hd z),
    nodeWeight, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]
  congr!

/-- A constant component has no energy. -/
theorem energyOn_eq_zero_of_isConstantAt {x : T.Vertex} {p : X}
    (h : (T.data q hB).IsConstantAt x p) :
    x.elim (energyOn Ω e halfPlane w univ)
      (fun a => energyOn Ω e ((T a.1).side a.2) ((T a.1).limit a.2) univ) = 0 := by
  rcases x with _ | ⟨z, i⟩
  · refine energyOn_eq_zero_of_eqOn_const (p := p)
      (IsCurveSide.isSideSet (Or.inr rfl)).isClosed isOpen_univ fun ζ hζ' => ?_
    have hζ := hζ'.1
    obtain ⟨u, hu, hedge, hin⟩ := exists_norm_cayley_planePoint hζ.1
    have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
      ((show (0 : ℝ) ≤ ζ.1 from hζ.1).eq_or_lt.elim (fun h0 => (hedge h0.symm).le)
        fun h0 => (hin h0).le)
    have := h.1 rfl u hu1
    rw [show (T.data q hB).comp none = fun y => sphereOfPlane w q (cayleyGL • y) from rfl, ← hu]
      at this
    simpa [cayleyGL_smul_smul, sphereOfPlane, planePoint] using this
  · exact (T z).energyOn_eq_zero_of_component_const (fun hs => h.1 hs)
      fun hs => h.2 fun hd => halfPlane_ne_univ (hd.symm.trans hs)

/-- A component with energy or enough children, as stability asks. -/
theorem stable_some (z : B) (i : (T z).vertex) :
    (¬∃ p, (T.data q hB).IsConstantAt (some ⟨z, i⟩) p) ∨
      2 ≤ ((T.data q hB).children (some ⟨z, i⟩)).ncard ∨
      ((T.data q hB).isDisc (some ⟨z, i⟩) ∧
        ∃ x ∈ (T.data q hB).children (some ⟨z, i⟩), ¬(T.data q hB).isDisc x) := by
  refine ((T z).stable_component i).imp (fun hne => ?_) (Or.imp (fun h2 => ?_) ?_)
  · rintro ⟨p, hp⟩
    exact hne (T.energyOn_eq_zero_of_isConstantAt hp)
  · rw [T.children_some, ncard_image_of_injective _ fun a b h => by simpa using h]
    exact h2
  · rintro ⟨c, hc, hi, hcs⟩
    refine ⟨hi, some ⟨z, c⟩, ?_, fun hd => halfPlane_ne_univ (hd.symm.trans hcs)⟩
    rw [T.children_some]
    exact ⟨c, hc, rfl⟩

/-- **Stability**: a root with energy or weighing three, and stable bubbles. -/
theorem isStable_data (h : energyOn Ω e halfPlane w univ ≠ 0 ∨ 3 ≤ nodeWeight B) :
    (T.data q hB).toNodalDisc.IsStable := by
  refine (T.data q hB).isStable_toNodalDisc ?_ ?_ ?_
  · refine h.imp (fun hne => fun ⟨p, hp⟩ => hne (T.energyOn_eq_zero_of_isConstantAt hp)) fun h3 => ?_
    exact h3.trans T.nodeWeight_eq_children.ge
  · rintro (_ | ⟨z, i⟩) hx hd
    · exact absurd rfl hx
    · exact (T.stable_some z i).imp_right (Or.imp_right And.right)
  · rintro (_ | ⟨z, i⟩) hd
    · exact absurd rfl hd
    · exact (T.stable_some z i).imp_right (Or.resolve_right · fun h => hd h.1)

/-- **The collapsed case**: a constant root and no point on the edge. -/
theorem isCollapsed_data {p : X} (hw : ∀ ζ ∈ halfPlane, w ζ = p) (hq : q = p)
    (hint : ∀ z ∈ B, z.1 ≠ 0) : (T.data q hB).toNodalDisc.IsCollapsed p := by
  refine (T.data q hB).isCollapsed_toNodalDisc p ?_ (fun u hu => ?_) ?_
  · rintro (_ | ⟨z, i⟩) hd
    · rfl
    · exact absurd (nodeSide_eq_halfPlane_iff.1 ((T z).centre_fst_eq_zero i hd).1)
        (hint z.1 z.2)
  · show sphereOfPlane w q (cayleyGL • (u : OnePoint ℂ)) = p
    have hmem : cayleyGL • (u : OnePoint ℂ) ∈ halfSphere := by
      rw [← cayleyGL_smul_mem_closedDisc, cayleyGL_smul_smul, coe_mem_closedDisc]
      exact mem_closedBall_zero_iff.1 hu
    generalize cayleyGL • (u : OnePoint ℂ) = y at hmem
    induction y using OnePoint.rec with
    | infty => exact hq
    | coe a => exact hw _ (mem_halfPlane_iff_re.2 (by simpa [coe_mem_halfSphere] using hmem))
  · rintro (_ | ⟨z, i⟩) hd
    · exact absurd rfl hd
    · exact (T.stable_some z i).imp_right (Or.resolve_right · fun h => hd h.1)

open Classical in
/-- **The energy of a branch at a vertex of a tree is its mass.** -/
theorem sum_below_energy (z : B) (i : (T z).vertex) :
    (T z).mass i = letI := (T.data q hB).fintype
      ∑ x with IsBelow T.parentFn none (some ⟨z, i⟩) x, T.energy x := by
  let := (T.data q hB).fintype
  set m : T.Vertex → ℝ := fun x => x.elim
    ((energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z) fun a => (T a.1).mass a.2
  refine T.isRootedBy.eq_sum_below T.energy m (fun x => ?_) (some ⟨z, i⟩)
  rw [Finset.sum_congr (s₂ := ((T.data q hB).children x).toFinset) (by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_toFinset]
    rfl) fun _ _ => rfl]
  rcases x with _ | ⟨z, i⟩
  · have : ((T.data q hB).children none).toFinset = Finset.univ.map ⟨_, T.injective_root⟩ := by
      ext c
      simp [T.children_root]
    rw [this, Finset.sum_map]
    show (energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z = _
    rw [← Finset.sum_coe_sort B]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => ((T z).mass_root).symm)
  · let := (T z).fintype
    have : ((T.data q hB).children (some ⟨z, i⟩)).toFinset =
        (Finset.univ.filter fun c => c ≠ (T z).root ∧ (T z).parentFn c = i).map
          ⟨fun c => some ⟨z, c⟩, fun a b h => by simpa using h⟩ := by
      ext c
      simp [T.children_some]
      rfl
    rw [this, Finset.sum_map]
    show (T z).mass i = (energyOn Ω e ((T z).side i) ((T z).limit i) univ).toReal + _
    rw [(T z).mass_eq_sum_below i, (T z).isRootedBy.sum_below]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => ((T z).mass_eq_sum_below c).symm)

open Classical in
/-- **The energies of all components** sum to the energy of the root and the masses. -/
theorem sum_energy :
    (letI := (T.data q hB).fintype; ∑ x, T.energy x) =
      (energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z := by
  let := (T.data q hB).fintype
  have hall : ∑ x, T.energy x = ∑ x with IsBelow T.parentFn none none x, T.energy x := by
    rw [Finset.filter_true_of_mem fun x _ => T.isRootedBy.isBelow_root x]
  rw [hall, T.isRootedBy.sum_below,
    Finset.sum_congr (s₂ := Finset.univ.map ⟨_, T.injective_root⟩) (by
      ext c
      simpa [RootedData.children] using
        Set.ext_iff.1 (T.children_root (q := q) (hB := hB)) c) fun _ _ => rfl, Finset.sum_map, ← Finset.sum_coe_sort B]
  exact congrArg _ (Finset.sum_congr rfl fun z _ =>
    (T.sum_below_energy (q := q) (hB := hB) z (T z).root).symm.trans (T z).mass_root)

end Energy

end PointTrees

end Symplectic.GromovCompactness
