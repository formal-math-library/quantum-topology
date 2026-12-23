import Canon.Lemmas.Topology.CWComplex.Decomposition
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.TietzeExtension

/-!
# CW spaces are built by attaching cells

A CW complex is often defined by induction: the empty space is the start, the `n`-th stage is made
from the one before by attaching `n`-disks along their boundaries, and the complex is the union of
the stages with the colimit topology.  This is Mathlib's `TopCat.CWComplex`.  A `Topology.CWSpace`
is a Hausdorff space with cells and characteristic maps that are closure finite and determine the
topology.  The two are the same, with the same cells.

## Main results

* `Topology.exists_attachCells_skeletonLT`: each skeleton of a CW space is made from the one below
  by attaching disks.
* `TopCat.CWComplex.t2Space`: a space that is built by attaching cells is a Hausdorff space.
* `TopCat.CWComplex.finite_cells_of_isCompact`: a compact set of such a space meets only finitely
  many open cells.
* `Topology.exists_cwSpace_iff_exists_cwComplex`: the open cells of a CW space are the cells of an
  inductive construction, and conversely.
* `Topology.nonempty_cwSpace_iff_nonempty_cwComplex`: a space is a CW space exactly when it is built
  by attaching cells.
-/

open Set Metric CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe u

/-- The map from a stage of a relative cell complex to the whole has the left lifting property with
respect to all maps that have the right lifting property with respect to the cells. -/
private theorem llp_incl_app {C J : Type*} [Category* C] [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {W : MorphismProperty C} {X Y : C} {f : X ⟶ Y}
    (h : (coproducts.{u} W).pushouts.TransfiniteCompositionOfShape J f) (j : J) :
    W.rlp.llp (h.incl.app j) :=
  transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp _ _ _ (h.ici j).mem

namespace TopCat

instance t2Space_disk (n : ℕ) : T2Space (𝔻 n : TopCat.{u}) :=
  inferInstanceAs (T2Space (ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

instance nonempty_disk (n : ℕ) : Nonempty (𝔻 n : TopCat.{u}) :=
  ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- The inclusion of the boundary of a disk is a closed embedding. -/
theorem isClosedEmbedding_diskBoundaryInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (diskBoundaryInclusion.{u} n) :=
  .of_continuous_injective_isClosedMap (diskBoundaryInclusion n).hom.continuous
    ((TopCat.mono_iff_injective _).1 inferInstance)
    (diskBoundaryInclusion n).hom.continuous.isClosedMap

/-- A set is closed after attaching cells if its traces on the space below and on the cells are. -/
theorem isClosed_iff_of_attachCells {n : ℕ} {Y Z : TopCat.{u}} {f : Y ⟶ Z}
    (A : AttachCells.{u} (RelativeCWComplex.basicCell n) f) (s : Set Z) :
    IsClosed s ↔ IsClosed (f ⁻¹' s) ∧ ∀ i, IsClosed (A.cell i ⁻¹' s) := by
  refine ⟨fun h => ⟨h.preimage f.hom.continuous, fun i => h.preimage (A.cell i).hom.continuous⟩,
    fun ⟨hf, hA⟩ => (isClosed_iff_of_isColimit _ A.isPushout.isColimit s).2 ?_⟩
  rintro (_ | _ | _)
  · exact hf.preimage A.g₁.hom.continuous
  · exact hf
  · exact (isClosed_iff_of_isColimit _ A.isColimit₂ _).2 fun ⟨i⟩ => hA i

namespace CWComplex

open RelativeCellComplex

variable {X : TopCat.{u}} (c : CWComplex X)

theorem incl_map {m n : ℕ} (h : m ≤ n) (x : c.F.obj m) :
    c.incl.app n (c.F.map (homOfLE h) x) = c.incl.app m x :=
  ConcreteCategory.congr_hom (c.incl.naturality (homOfLE h)) x

/-- A continuous function on a stage of a CW complex extends to the whole complex. -/
theorem exists_extension (n : ℕ) (h : C(c.F.obj n, ℝ)) :
    ∃ H : C(X, ℝ), ∀ y, H (c.incl.app n y) = h y := by
  let W : MorphismProperty TopCat.{u} := ofHoms fun n => diskBoundaryInclusion.{u} n
  let d : C(ULift.{u} ℝ, ℝ) := ⟨ULift.down, continuous_uliftDown⟩
  let v : C(ℝ, ULift.{u} ℝ) := ⟨ULift.up, continuous_uliftUp⟩
  have hc := llp_incl_app (c.transfiniteCompositionOfShape' (I := W) fun s => ⟨s.j⟩) n
  have hp : W.rlp (isTerminalPUnit.from (TopCat.of (ULift.{u} ℝ))) := by
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨k, hk⟩ := (d.comp f.hom).exists_extension (isClosedEmbedding_diskBoundaryInclusion m)
    refine ⟨⟨ofHom (v.comp k), ?_, isTerminalPUnit.hom_ext _ _⟩⟩
    ext y
    exact DFunLike.congr_fun hk y
  obtain ⟨⟨l⟩⟩ := (hc _ hp).sq_hasLift (f := ofHom (v.comp h)) (g := isTerminalPUnit.from _)
    ⟨isTerminalPUnit.hom_ext _ _⟩
  exact ⟨d.comp l.l.hom, fun y => congrArg ULift.down (ConcreteCategory.congr_hom l.fac_left y)⟩

variable {c}

/-- A cell is attached along a map of its boundary to the stage below. -/
theorem exists_attachingMap (γ : c.Cells) : ∃ a : ∂𝔻 γ.j ⟶ c.F.obj γ.j,
    ∀ y, c.incl.app γ.j (a y) = γ.ι (diskBoundaryInclusion γ.j y) := by
  let A := c.attachCells γ.j γ.hj
  refine ⟨A.cofan₁.inj γ.k ≫ A.g₁, fun y => ?_⟩
  refine (c.incl_map (Order.le_succ γ.j) _).symm.trans (congrArg (c.incl.app (γ.j + 1)) ?_)
  exact (ConcreteCategory.congr_hom A.isPushout.w (A.cofan₁.inj γ.k y)).trans
    (congrArg A.g₂ (ConcreteCategory.congr_hom (A.hm γ.k) y))

/-- The points of a cell lie in the stages above its dimension. -/
theorem exists_incl_eq (γ : c.Cells) {n : ℕ} (h : γ.j < n) (y : 𝔻 γ.j) :
    ∃ x, c.incl.app n x = γ.ι y :=
  ⟨_, c.incl_map (Order.succ_le_of_lt h) ((c.attachCells γ.j γ.hj).cell γ.k y)⟩

/-- An interior point of a cell is separated by a continuous function from the stage below, from
the other cells of the same dimension and from a closed part of the cell. -/
theorem exists_continuousMap_eq_one (γ : c.Cells) {x : 𝔻 γ.j} {s : Set (𝔻 γ.j)}
    (hx : x ∉ range (diskBoundaryInclusion γ.j)) (hs : IsClosed s) (hxs : x ∉ s) :
    ∃ H : C(X, ℝ), H (γ.ι x) = 1 ∧ (∀ y, H (c.incl.app γ.j y) = 0) ∧ (∀ y ∈ s, H (γ.ι y) = 0) ∧
      ∀ k ≠ γ.k, ∀ y, H ((Cells.mk (c := c) γ.j γ.hj k).ι y) = 0 := by
  classical
  let A := c.attachCells γ.j γ.hj
  let d : C(ULift.{u} ℝ, ℝ) := ⟨ULift.down, continuous_uliftDown⟩
  let v : C(ℝ, ULift.{u} ℝ) := ⟨ULift.up, continuous_uliftUp⟩
  obtain ⟨b, hb0, hb1, -⟩ := exists_continuous_zero_one_of_isClosed
    ((isClosedEmbedding_diskBoundaryInclusion γ.j).isClosed_range.union hs)
    (isClosed_singleton (x := x)) (disjoint_singleton_right.2 fun h => h.elim hx hxs)
  let b' (k : A.ι) : 𝔻 γ.j ⟶ TopCat.of (ULift.{u} ℝ) :=
    if k = γ.k then ofHom (v.comp b) else ofHom (v.comp 0)
  have hb : b' γ.k = ofHom (v.comp b) := if_pos rfl
  have hb' : ∀ k ≠ γ.k, b' k = ofHom (v.comp 0) := fun k hk => if_neg hk
  let l : A.cofan₂.pt ⟶ TopCat.of (ULift.{u} ℝ) := Cofan.IsColimit.desc A.isColimit₂ b'
  have hl : ∀ k, A.cofan₂.inj k ≫ l = b' k := fun k => Cofan.IsColimit.fac A.isColimit₂ _ k
  have w : A.g₁ ≫ ofHom (v.comp 0) = A.m ≫ l := by
    refine Cofan.IsColimit.hom_ext A.isColimit₁ _ _ fun k => ?_
    rw [A.hm_assoc k, hl]
    by_cases hk : k = γ.k
    · rw [hk, hb]
      ext y
      exact (hb0 (.inl ⟨y, rfl⟩)).symm
    · rw [hb' k hk]
      rfl
  obtain ⟨H, hH⟩ := c.exists_extension (γ.j + 1) (d.comp (A.isPushout.desc _ l w).hom)
  have hcell : ∀ k y, H ((Cells.mk (c := c) γ.j γ.hj k).ι y) = d (b' k y) := fun k y => by
    rw [← hl k]
    refine (hH (A.cell k y)).trans (congrArg d ?_)
    exact ConcreteCategory.congr_hom (A.isPushout.inr_desc _ l w) (A.cofan₂.inj k y)
  refine ⟨H, ?_, fun y => ?_, fun y hy => ?_, fun k hk y => ?_⟩
  · exact (hcell γ.k x).trans (hb ▸ hb1 rfl)
  · refine (congrArg H (c.incl_map (Order.le_succ γ.j) y)).symm.trans ((hH _).trans ?_)
    exact congrArg d (ConcreteCategory.congr_hom (A.isPushout.inl_desc _ l w) y)
  · exact (hcell γ.k y).trans (hb ▸ hb0 (.inr hy))
  · exact (hcell k y).trans (hb' k hk ▸ rfl)

variable (c) in
/-- A point of a stage is an interior point of a cell of smaller dimension. -/
theorem exists_cell_of_stage (n : ℕ) (x : c.F.obj n) : ∃ (γ : c.Cells) (y : 𝔻 γ.j),
    γ.j < n ∧ y ∉ range (diskBoundaryInclusion γ.j) ∧ γ.ι y = c.incl.app n x := by
  induction n with
  | zero => exact (initialIsoPEmpty.hom (c.isoBot.hom x)).elim
  | succ n ih =>
    let A := c.attachCells n (not_isMax n)
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
      Types.eq_or_eq_of_isPushout (A.isPushout.map (CategoryTheory.forget TopCat)) x
    · obtain ⟨γ, y, hn, hy, hyx⟩ := ih x
      exact ⟨γ, y, hn.trans n.lt_succ_self, hy, hyx.trans (c.incl_map (Order.le_succ n) x).symm⟩
    · obtain ⟨⟨i⟩, (y : 𝔻 n), rfl⟩ := Concrete.isColimit_exists_rep _ A.isColimit₂ x
      by_cases hy : y ∈ range (diskBoundaryInclusion n)
      · obtain ⟨y, rfl⟩ := hy
        obtain ⟨a, ha⟩ := exists_attachingMap (Cells.mk (c := c) n (not_isMax n) i)
        obtain ⟨γ, z, hn, hz, hzy⟩ := ih (a y)
        exact ⟨γ, z, hn.trans n.lt_succ_self, hz, hzy.trans (ha y)⟩
      · exact ⟨Cells.mk n (not_isMax n) i, y, n.lt_succ_self, hy, rfl⟩

variable (c) in
/-- Every point of a CW complex is an interior point of a cell. -/
theorem exists_cell (x : X) : ∃ (γ : c.Cells) (y : 𝔻 γ.j),
    y ∉ range (diskBoundaryInclusion γ.j) ∧ γ.ι y = x := by
  obtain ⟨n, x, rfl⟩ := Concrete.isColimit_exists_rep _ c.isColimit x
  obtain ⟨γ, y, -, hy⟩ := c.exists_cell_of_stage n x
  exact ⟨γ, y, hy⟩

/-- Distinct interior points of cells are separated by a continuous function. -/
theorem exists_continuousMap_ne {γ δ : c.Cells} {x : 𝔻 γ.j} {y : 𝔻 δ.j}
    (hx : x ∉ range (diskBoundaryInclusion γ.j)) (hy : y ∉ range (diskBoundaryInclusion δ.j))
    (h : (⟨γ, x⟩ : Σ γ : c.Cells, 𝔻 γ.j) ≠ ⟨δ, y⟩) : ∃ H : C(X, ℝ), H (γ.ι x) ≠ H (δ.ι y) := by
  obtain hj | hj | hj := lt_trichotomy γ.j δ.j
  · obtain ⟨x, hx⟩ := exists_incl_eq γ hj x
    obtain ⟨H, h1, h0, -⟩ := exists_continuousMap_eq_one δ hy isClosed_empty id
    exact ⟨H, by rw [h1, ← hx, h0]; exact zero_ne_one⟩
  · obtain ⟨n, hn, i⟩ := γ
    obtain ⟨m, hm, k⟩ := δ
    obtain rfl : n = m := hj
    by_cases hik : i = k
    · subst hik
      obtain ⟨H, h1, -, h0, -⟩ := exists_continuousMap_eq_one _ hx (isClosed_singleton (x := y))
        fun h' => h (by rw [mem_singleton_iff.1 h'])
      exact ⟨H, by rw [h1, h0 y rfl]; exact one_ne_zero⟩
    · obtain ⟨H, h1, -, -, h0⟩ := exists_continuousMap_eq_one _ hy isClosed_empty id
      exact ⟨H, by rw [h1, h0 i hik]; exact zero_ne_one⟩
  · obtain ⟨y, hy⟩ := exists_incl_eq δ hj y
    obtain ⟨H, h1, h0, -⟩ := exists_continuousMap_eq_one γ hx isClosed_empty id
    exact ⟨H, by rw [h1, ← hy, h0]; exact one_ne_zero⟩

/-- A point lies in the interior of one cell only, and at one place in it. -/
theorem eq_of_ι_eq {γ δ : c.Cells} {x : 𝔻 γ.j} {y : 𝔻 δ.j}
    (hx : x ∉ range (diskBoundaryInclusion γ.j)) (hy : y ∉ range (diskBoundaryInclusion δ.j))
    (h : γ.ι x = δ.ι y) : (⟨γ, x⟩ : Σ γ : c.Cells, 𝔻 γ.j) = ⟨δ, y⟩ := by
  by_contra hne
  obtain ⟨H, hH⟩ := exists_continuousMap_ne hx hy hne
  exact hH (congrArg H h)

include c in
variable (c) in
/-- A space that is built by attaching cells is a Hausdorff space. -/
theorem t2Space : T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨γ, x, hx, rfl⟩ := c.exists_cell x
  obtain ⟨δ, y, hy, rfl⟩ := c.exists_cell y
  obtain ⟨H, hH⟩ := exists_continuousMap_ne hx hy fun h => hxy (by cases h; rfl)
  exact separated_by_continuous H.continuous hH

/-- The trace of a set on a stage is closed if its traces on the cells of that stage are. -/
theorem isClosed_preimage_incl (A : Set X) (n : ℕ)
    (h : ∀ γ : c.Cells, γ.j < n → IsClosed (γ.ι ⁻¹' A)) : IsClosed (c.incl.app n ⁻¹' A) := by
  induction n with
  | zero =>
    have : IsEmpty (c.F.obj 0) := ⟨fun x => (initialIsoPEmpty.hom (c.isoBot.hom x)).elim⟩
    exact (eq_empty_of_isEmpty (c.incl.app 0 ⁻¹' A)) ▸ isClosed_empty
  | succ n ih =>
    refine (isClosed_iff_of_attachCells (c.attachCells n (not_isMax n)) _).2
      ⟨?_, fun i => h (Cells.mk n (not_isMax n) i) n.lt_succ_self⟩
    convert! ih fun γ hγ => h γ (hγ.trans n.lt_succ_self) using 1
    ext x
    exact iff_of_eq (congrArg (· ∈ A) (c.incl_map (Order.le_succ n) x))

/-- A set is closed if its traces on the cells are. -/
theorem isClosed_of_cells {A : Set X} (h : ∀ γ : c.Cells, IsClosed (γ.ι ⁻¹' A)) : IsClosed A :=
  (isClosed_iff_of_isColimit _ c.isColimit A).2 fun n => isClosed_preimage_incl A n fun γ _ => h γ

/-- A set with at most one point in each open cell is closed. -/
theorem isClosed_of_subsingleton_cells {A : Set X} (h : ∀ γ : c.Cells,
    {y | y ∉ range (diskBoundaryInclusion γ.j) ∧ γ.ι y ∈ A}.Subsingleton) : IsClosed A := by
  suffices ∀ n, ∀ γ : c.Cells, γ.j < n → IsClosed (γ.ι ⁻¹' A) from
    isClosed_of_cells fun γ => this _ γ γ.j.lt_succ_self
  intro n
  induction n with
  | zero => exact fun γ hγ => (Nat.not_lt_zero _ hγ).elim
  | succ n ih =>
    intro γ hγ
    obtain ⟨a, ha⟩ := exists_attachingMap γ
    have h1 := (isClosedEmbedding_diskBoundaryInclusion γ.j).isClosedMap _
      ((isClosed_preimage_incl A γ.j fun δ hδ =>
        ih δ (hδ.trans_le (Nat.lt_succ_iff.1 hγ))).preimage a.hom.continuous)
    convert h1.union (h γ).isClosed using 1
    ext y
    constructor
    · intro hyA
      by_cases hy : y ∈ range (diskBoundaryInclusion γ.j)
      · obtain ⟨w, rfl⟩ := hy
        exact .inl ⟨w, (congrArg (· ∈ A) (ha w)).mpr hyA, rfl⟩
      · exact .inr ⟨hy, hyA⟩
    · rintro (⟨w, hw, rfl⟩ | hy)
      · exact (congrArg (· ∈ A) (ha w)).mp hw
      · exact hy.2

/-- A compact set meets only finitely many open cells. -/
theorem finite_cells_of_isCompact {K : Set X} (hK : IsCompact K) :
    {γ : c.Cells | ∃ y ∉ range (diskBoundaryInclusion γ.j), γ.ι y ∈ K}.Finite := by
  set T := {γ : c.Cells | ∃ y ∉ range (diskBoundaryInclusion γ.j), γ.ι y ∈ K}
  choose! y hy hyK using fun (γ : c.Cells) (h : γ ∈ T) => h
  have hcl : ∀ P ⊆ (fun γ : c.Cells => γ.ι (y γ)) '' T, IsClosed P := by
    refine fun P hP => isClosed_of_subsingleton_cells (c := c) fun γ => ?_
    have : ∀ z ∈ {z | z ∉ range (diskBoundaryInclusion γ.j) ∧ γ.ι z ∈ P}, z = y γ := by
      rintro z ⟨hz, hzP⟩
      obtain ⟨δ, hδ, hδz⟩ := hP hzP
      have := eq_of_ι_eq (hy δ hδ) hz hδz
      cases this
      rfl
    exact fun z hz w hw => (this z hz).trans (this w hw).symm
  refine Finite.of_finite_image ?_ (f := fun γ : c.Cells => γ.ι (y γ)) fun γ hγ δ hδ h =>
    congrArg Sigma.fst (eq_of_ι_eq (hy γ hγ) (hy δ hδ) h)
  refine (hK.of_isClosed_subset (hcl _ Subset.rfl) ?_).finite ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hyK γ hγ
  · exact isDiscrete_iff_forall_mem_exists_isClosed.2 fun P hP =>
      ⟨P, hcl P hP, inter_eq_self_of_subset_left hP⟩

end CWComplex

end TopCat

namespace Topology

open TopCat RelativeCellComplex

/-- The round disk is homeomorphic to the unit ball of the supremum norm, and its boundary goes to
the unit sphere. -/
theorem exists_homeomorph_disk (n : ℕ) :
    ∃ e : 𝔻 n ≃ₜ closedBall (0 : Fin n → ℝ) 1,
      ∀ y, (e y : Fin n → ℝ) ∈ sphere 0 1 ↔ y ∈ range (diskBoundaryInclusion.{u} n) := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_homeomorph_image_ball n
  have hmem : ∀ y, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      ψ y ∈ closedBall (0 : Fin n → ℝ) 1 := fun y => by
    rw [← hψ', ψ.injective.mem_set_image]
  have hmem' : ∀ y, y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      ψ y ∈ ball (0 : Fin n → ℝ) 1 := fun y => by
    rw [← hψ, ψ.injective.mem_set_image]
  refine ⟨Homeomorph.ulift.trans (ψ.subtype hmem), fun y => ?_⟩
  have h1 : y ∈ range (diskBoundaryInclusion.{u} n) ↔
      (y.down : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 :=
    ⟨fun ⟨z, hz⟩ => hz ▸ z.down.2, fun h => ⟨⟨⟨_, h⟩⟩, rfl⟩⟩
  rw [h1, ← closedBall_sdiff_ball, ← closedBall_sdiff_ball, mem_sdiff, mem_sdiff, hmem, hmem']
  rfl

/-- A square of spaces is a pushout if the two maps into its last corner form together a quotient
map that identifies only what the square identifies. -/
theorem isPushout_of_isQuotientMap {A B Y Z : TopCat.{u}} {a : A ⟶ Y} {m : A ⟶ B} {f : Y ⟶ Z}
    {g : B ⟶ Z} (w : a ≫ f = m ≫ g) (hq : IsQuotientMap (Sum.elim f g))
    (hf : Function.Injective f) (hfg : ∀ y b, f y = g b → ∃ x, a x = y ∧ m x = b)
    (hg : ∀ b c, g b = g c → b = c ∨ b ∈ range m ∧ c ∈ range m) :
    IsPushout a m f g := by
  let q : C(Y ⊕ B, Z) := ⟨Sum.elim f g, by fun_prop⟩
  have hfac : ∀ s : PushoutCocone a m, Function.FactorsThrough (Sum.elim s.inl s.inr) q := by
    intro s
    have h' : ∀ x, s.inl (a x) = s.inr (m x) := ConcreteCategory.congr_hom s.condition
    have w' : ∀ x, f (a x) = g (m x) := ConcreteCategory.congr_hom w
    rintro (y | b) (z | c) hyz
    · exact congrArg s.inl (hf hyz)
    · obtain ⟨x, rfl, rfl⟩ := hfg y c hyz
      exact h' x
    · obtain ⟨x, rfl, rfl⟩ := hfg z b hyz.symm
      exact (h' x).symm
    · obtain rfl | ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hg b c hyz
      · rfl
      · have : a x = a y := hf ((w' x).trans ((show g (m x) = g (m y) from hyz).trans (w' y).symm))
        exact (h' x).symm.trans ((congrArg s.inl this).trans (h' y))
  let e (s : PushoutCocone a m) : C(Y ⊕ B, s.pt) := ⟨Sum.elim s.inl s.inr, by fun_prop⟩
  let d (s : PushoutCocone a m) : C(Z, s.pt) := IsQuotientMap.lift (f := q) hq (e s) (hfac s)
  have hd : ∀ s x, d s (q x) = e s x := fun s x =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q) hq (e s) (hfac s)) x
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => ofHom (d s)) (fun s => ?_) (fun s => ?_)
    fun s k hk hl => ?_⟩⟩
  · ext y
    exact hd s (.inl y)
  · ext b
    exact hd s (.inr b)
  · ext z
    obtain ⟨y | b, rfl⟩ := hq.surjective z
    · exact (ConcreteCategory.congr_hom hk y).trans (hd s (.inl y)).symm
    · exact (ConcreteCategory.congr_hom hl b).trans (hd s (.inr b)).symm

section Skeleta

open CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- Each skeleton of a CW complex is obtained from the one below by attaching disks, one for each
cell, and the cell is the image of the interior of its disk. -/
theorem exists_attachCells_skeletonLT (n : ℕ)
    (h : (skeletonLT (univ : Set X) n : Set X) ⊆ skeletonLT (univ : Set X) (n + 1 : ℕ)) :
    ∃ (A : AttachCells.{u} (RelativeCWComplex.basicCell n)
        (ofHom ⟨inclusion h, continuous_inclusion h⟩ :
          TopCat.of (skeletonLT (univ : Set X) n : Set X) ⟶
            TopCat.of (skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)))
      (f : cell (univ : Set X) n ≃ A.ι), ∀ i,
        (fun y => (A.cell (f i) y : X)) '' (range (diskBoundaryInclusion n))ᶜ = openCell n i := by
  obtain ⟨e, he⟩ := exists_homeomorph_disk n
  have hball : ∀ y, (e y : Fin n → ℝ) ∈ ball 0 1 ↔ y ∉ range (diskBoundaryInclusion.{u} n) :=
    fun y => by
      rw [← he, ← closedBall_sdiff_sphere]
      exact ⟨fun h => h.2, fun h => ⟨(e y).2, h⟩⟩
  let φ (i : cell (univ : Set X) n) (y : 𝔻 n) : X := map n i (e y)
  have hφ : ∀ i, Continuous (φ i) := fun i => (continuousOn n i).comp_continuous
    (continuous_subtype_val.comp e.continuous) fun y => (e y).2
  have hcell : ∀ i, closedCell n i = range (φ i) := fun i => by
    rw [closedCell, ← Subtype.range_coe (s := closedBall (0 : Fin n → ℝ) 1), ← range_comp,
      ← e.surjective.range_comp]
    rfl
  have hopen : ∀ i, φ i '' (range (diskBoundaryInclusion.{u} n))ᶜ = openCell n i := fun i => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_image_of_mem _ ((hball y).2 hy)
    · rintro ⟨v, hv, rfl⟩
      have hv' : (e (e.symm ⟨v, ball_subset_closedBall hv⟩) : Fin n → ℝ) = v := by simp
      exact ⟨_, (hball _).1 (hv'.symm ▸ hv), congrArg (map n i) hv'⟩
  have hφ' : ∀ i y, y ∈ range (diskBoundaryInclusion.{u} n) →
      φ i y ∈ (skeletonLT (univ : Set X) n : Set X) := fun i y hy =>
    cellFrontier_subset_skeletonLT n i (mem_image_of_mem _ ((he y).2 hy))
  have hinj : ∀ i y j z, y ∉ range (diskBoundaryInclusion.{u} n) → φ i y = φ j z →
      (⟨i, y⟩ : Σ _ : cell (univ : Set X) n, 𝔻 n) = ⟨j, z⟩ := by
    intro i y j z hy hyz
    have hyo : φ i y ∈ openCell n i := mem_image_of_mem _ ((hball y).2 hy)
    have hz : z ∉ range (diskBoundaryInclusion.{u} n) := fun hz =>
      (disjoint_skeletonLT_openCell le_rfl).le_bot ⟨hφ' j z hz, hyz ▸ hyo⟩
    have hij : (⟨n, i⟩ : Σ n, cell (univ : Set X) n) = ⟨n, j⟩ := eq_of_not_disjoint_openCell
      (not_disjoint_iff.2 ⟨_, hyo, hyz ▸ mem_image_of_mem _ ((hball z).2 hz)⟩)
    obtain rfl : i = j := by simpa using hij
    have := (map n i).injOn (by rw [source_eq]; exact (hball y).2 hy)
      (by rw [source_eq]; exact (hball z).2 hz) hyz
    rw [e.injective (Subtype.ext this)]
  let a : (sigmaCofan fun _ : cell (univ : Set X) n => (∂𝔻 n : TopCat.{u})).pt ⟶
      TopCat.of (skeletonLT (univ : Set X) n : Set X) :=
    ofHom ⟨fun x => ⟨φ x.1 (diskBoundaryInclusion n x.2), hφ' x.1 _ ⟨x.2, rfl⟩⟩,
      continuous_sigma fun i => Continuous.subtype_mk
        ((hφ i).comp (diskBoundaryInclusion n).hom.continuous) _⟩
  let b : (sigmaCofan fun _ : cell (univ : Set X) n => (𝔻 n : TopCat.{u})).pt ⟶
      TopCat.of (skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) :=
    ofHom ⟨fun x => ⟨φ x.1 x.2, closedCell_subset_skeletonLT n x.1
      (mem_image_of_mem _ (e x.2).2)⟩,
      continuous_sigma fun i => Continuous.subtype_mk (hφ i) _⟩
  have hq : IsQuotientMap (Sum.elim (inclusion h) b) := by
    refine isQuotientMap_iff_isClosed.2 ⟨?_, fun s => ⟨fun hs => hs.preimage
      ((continuous_inclusion h).sumElim b.hom.continuous), fun hs => ?_⟩⟩
    · rintro ⟨x, hx⟩
      have hx' := hx
      rw [Nat.cast_add_one, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx'
      obtain hx' | hx' := hx'
      · exact ⟨.inl ⟨x, hx'⟩, rfl⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        obtain ⟨y, rfl⟩ := hcell i ▸ hi
        exact ⟨.inr ⟨i, y⟩, rfl⟩
    · rw [← preimage_image_eq s Subtype.val_injective]
      refine IsClosed.preimage continuous_subtype_val ?_
      have hs1 : IsClosed (Subtype.val '' s ∩ skeletonLT (univ : Set X) n) := by
        have := (skeletonLT (univ : Set X) n).closed.isClosedMap_subtype_val _
          (hs.preimage continuous_inl)
        convert this using 1
        ext x
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
          exact ⟨⟨z, hz'⟩, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨_, hz, rfl⟩, z.2⟩
      have hs2 : ∀ i : cell (univ : Set X) n, IsClosed (Subtype.val '' s ∩ closedCell n i) := by
        intro i
        have hi : IsClosed {y : 𝔻 n | b ⟨i, y⟩ ∈ s} :=
          (hs.preimage continuous_inr).preimage continuous_sigmaMk
        convert (hi.isCompact.image (hφ i)).isClosed using 1
        ext x
        rw [hcell]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, y, hyz⟩
          obtain rfl : b ⟨i, y⟩ = z := Subtype.ext hyz
          exact ⟨y, hz, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨_, hy, rfl⟩, y, rfl⟩
      refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
        (C := (univ : Set X)) (subset_univ _) fun m _ j => ?_
      obtain hmn | rfl | hmn := lt_trichotomy m n
      · right
        have : closedCell m j ⊆ (skeletonLT (univ : Set X) n : Set X) :=
          (closedCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hmn))
        rw [← inter_eq_self_of_subset_right this, ← inter_assoc]
        exact hs1.inter isClosed_closedCell
      · exact .inr (hs2 j)
      · left
        refine (disjoint_skeletonLT_openCell (n := (n + 1 : ℕ))
          (by exact_mod_cast hmn)).mono_left ?_
        rintro _ ⟨x, -, rfl⟩
        exact x.2
  refine ⟨{
    ι := cell (univ : Set X) n
    π := fun _ => ()
    cofan₁ := sigmaCofan fun _ => ∂𝔻 n
    cofan₂ := sigmaCofan fun _ => 𝔻 n
    isColimit₁ := sigmaCofanIsColimit _
    isColimit₂ := sigmaCofanIsColimit _
    m := ofHom ⟨Sigma.map id fun _ => diskBoundaryInclusion n,
      Continuous.sigma_map fun _ => by fun_prop⟩
    hm := fun i => rfl
    g₁ := a
    g₂ := b
    isPushout := isPushout_of_isQuotientMap rfl hq (inclusion_injective h) ?_ ?_ },
    Equiv.refl _, fun i => ?_⟩
  · rintro ⟨x, hx⟩ ⟨i, y⟩ hxy
    have hxy' : x = φ i y := congrArg Subtype.val hxy
    subst hxy'
    by_cases hy : y ∈ range (diskBoundaryInclusion.{u} n)
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨⟨i, z⟩, rfl, rfl⟩
    · exact ((disjoint_skeletonLT_openCell le_rfl).le_bot
        ⟨hx, mem_image_of_mem _ ((hball y).2 hy)⟩).elim
  · rintro ⟨i, y⟩ ⟨j, z⟩ hyz
    have hyz' : φ i y = φ j z := congrArg Subtype.val hyz
    by_cases hy : y ∈ range (diskBoundaryInclusion.{u} n)
    · by_cases hz : z ∈ range (diskBoundaryInclusion.{u} n)
      · obtain ⟨y, rfl⟩ := hy
        obtain ⟨z, rfl⟩ := hz
        exact .inr ⟨⟨⟨i, y⟩, rfl⟩, ⟨⟨j, z⟩, rfl⟩⟩
      · exact .inl (hinj j z i y hz hyz'.symm).symm
    · exact .inl (hinj i y j z hy hyz')
  · exact hopen i

/-- A CW complex in Mathlib's sense on a whole Hausdorff space is built by attaching cells, the same
cells: its stages are the skeleta. -/
theorem exists_cwComplex_of_skeleta : ∃ (c : TopCat.CWComplex (TopCat.of X))
    (f : (Σ n, cell (univ : Set X) n) ≃ c.Cells), ∀ i, (f i).j = i.1 ∧
      (f i).ι '' (range (diskBoundaryInclusion (f i).j))ᶜ = openCell i.1 i.2 := by
  have hmono : ∀ {m n : ℕ}, m ≤ n →
      (skeletonLT (univ : Set X) m : Set X) ⊆ skeletonLT (univ : Set X) n := fun h =>
    skeletonLT_mono (Nat.cast_le.2 h)
  let F : ℕ ⥤ TopCat.{u} :=
    { obj := fun n => TopCat.of (skeletonLT (univ : Set X) n : Set X)
      map := fun h => ofHom ⟨inclusion (hmono (leOfHom h)), continuous_inclusion _⟩ }
  have hF : IsEmpty (F.obj ⊥) := isEmpty_coe_sort.2 skeletonLT_zero_eq_empty
  let c : Cocone F := Cocone.mk (TopCat.of X)
    { app := fun n => ofHom ⟨Subtype.val, continuous_subtype_val⟩ }
  have hx : ∀ x : X, ∃ n : ℕ, x ∈ (skeletonLT (univ : Set X) n : Set X) := fun x =>
    mem_iUnion.1 ((iUnion_skeletonLT_eq_complex (C := (univ : Set X))).symm ▸ mem_univ x)
  have hc : IsColimit ((CategoryTheory.forget TopCat).mapCocone c) := by
    refine Types.FilteredColimit.isColimitOf' _ _ (fun (x : X) => ?_) fun n x y h => ?_
    · obtain ⟨n, hn⟩ := hx x
      exact ⟨n, ⟨x, hn⟩, rfl⟩
    · exact ⟨n, 𝟙 n, congrArg _ (Subtype.ext h)⟩
  have hX : (TopCat.of X).str = ⨆ n, (F.obj n).str.coinduced (c.ι.app n) := by
    refine TopologicalSpace.ext_isClosed fun (A : Set X) => ?_
    simp only [isClosed_iSup_iff, isClosed_coinduced]
    refine ⟨fun hA n => hA.preimage continuous_subtype_val, fun hA => ?_⟩
    refine (CWComplex.closed (univ : Set X) A (subset_univ A)).2 fun n j => ?_
    have := ((skeletonLT (univ : Set X) (n + 1 : ℕ)).closed.isClosedMap_subtype_val _
      (hA (n + 1))).inter (isClosed_closedCell (n := n) (i := j))
    convert this using 1
    ext x
    exact ⟨fun ⟨hx, hj⟩ => ⟨⟨⟨x, closedCell_subset_skeletonLT n j hj⟩, hx, rfl⟩, hj⟩,
      fun ⟨⟨_, hz, hzx⟩, hj⟩ => ⟨hzx ▸ hz, hj⟩⟩
  choose A f hf using fun n => exists_attachCells_skeletonLT (X := X) n (hmono n.le_succ)
  let c' : TopCat.CWComplex (TopCat.of X) :=
    { F := F
      isoBot := isoOfHomeo (Homeomorph.empty (X := F.obj ⊥) (Y := PEmpty)) ≪≫ initialIsoPEmpty.symm
      incl := c.ι
      isColimit := ((nonempty_isColimit_iff_eq_coinduced c hc).2 hX).some
      fac := initialIsInitial.hom_ext _ _
      attachCells := fun n _ => A n }
  exact ⟨c',
    { toFun := fun i => ⟨i.1, not_isMax i.1, f i.1 i.2⟩
      invFun := fun γ => ⟨γ.j, (f γ.j).symm γ.k⟩
      left_inv := fun i => by simp
      right_inv := fun γ => by simp }, fun i => ⟨rfl, hf i.1 i.2⟩⟩

end Skeleta

variable {X : Type u} [TopologicalSpace X]

/-- A space that is built by attaching cells is a CW space with the same cells. -/
theorem exists_cwSpace_of_cwComplex (c : TopCat.CWComplex (TopCat.of X)) :
    ∃ (h : CWSpace X) (f : c.Cells ≃ Σ n, h.cell n), ∀ γ, (f γ).1 = γ.j ∧
      RelCWComplex.openCell (C := univ) (f γ).1 (f γ).2 =
        γ.ι '' (range (diskBoundaryInclusion γ.j))ᶜ := by
  have : T2Space X := c.t2Space
  choose e he using exists_homeomorph_disk.{u}
  have hball : ∀ n (v : closedBall (0 : Fin n → ℝ) 1), (v : Fin n → ℝ) ∈ ball 0 1 ↔
      (e n).symm v ∉ range (diskBoundaryInclusion.{u} n) := fun n v => by
    rw [← he, (e n).apply_symm_apply, ← closedBall_sdiff_sphere]
    exact ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
  let cell (n : ℕ) (i : (c.attachCells n (not_isMax n)).ι) : c.Cells := ⟨n, not_isMax n, i⟩
  let φ (n : ℕ) (i : (c.attachCells n (not_isMax n)).ι) : (Fin n → ℝ) → X :=
    Function.extend Subtype.val (fun v => (cell n i).ι ((e n).symm v)) fun _ =>
      (cell n i).ι (Classical.arbitrary (𝔻 n))
  have hφ : ∀ n i (v : closedBall (0 : Fin n → ℝ) 1), φ n i v = (cell n i).ι ((e n).symm v) :=
    fun n i v => Subtype.val_injective.extend_apply _ _ v
  have hcont : ∀ n i, ContinuousOn (φ n i) (closedBall 0 1) := fun n i =>
    continuousOn_iff_continuous_domRestrict.2 <|
      ((cell n i).ι.hom.continuous.comp (e n).symm.continuous).congr fun v => (hφ n i v).symm
  have hclosed : ∀ n i, φ n i '' closedBall 0 1 = range (cell n i).ι := fun n i => by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, (hφ n i ⟨v, hv⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e n y, (e n y).2, (hφ n i _).trans (congrArg _ ((e n).symm_apply_apply y))⟩
  have hopen : ∀ n i, φ n i '' ball 0 1 = (cell n i).ι '' (range (diskBoundaryInclusion n))ᶜ := by
    intro n i
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := ball_subset_closedBall hv
      exact ⟨_, (hball n ⟨v, hv'⟩).1 hv, (hφ n i ⟨v, hv'⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' := (e n).symm_apply_apply y
      exact ⟨e n y, (hball n (e n y)).2 (hy'.symm ▸ hy), (hφ n i _).trans (congrArg _ hy')⟩
  have hdisj : ∀ {n m i j v w}, v ∈ ball 0 1 → w ∈ ball 0 1 → φ n i v = φ m j w →
      (⟨n, i, v⟩ : Σ n, (_ : (c.attachCells n (not_isMax n)).ι) × (Fin n → ℝ)) = ⟨m, j, w⟩ := by
    intro n m i j v w hv hw h
    have hv' := ball_subset_closedBall hv
    have hw' := ball_subset_closedBall hw
    have := CWComplex.eq_of_ι_eq ((hball n ⟨v, hv'⟩).1 hv) ((hball m ⟨w, hw'⟩).1 hw)
      ((hφ n i ⟨v, hv'⟩).symm.trans (h.trans (hφ m j ⟨w, hw'⟩)))
    simpa [cell] using congrArg (fun p : Σ γ : c.Cells, 𝔻 γ.j =>
      (⟨p.1.j, p.1.k, e p.1.j p.2⟩ :
        Σ n, (_ : (c.attachCells n (not_isMax n)).ι) × (Fin n → ℝ))) this
  have hinj : ∀ n i, InjOn (φ n i) (ball 0 1) := fun n i v hv w hw h => by
    simpa using hdisj hv hw h
  have hsphere : ∀ n i v, v ∈ sphere 0 1 → ∃ (γ : c.Cells) (y : 𝔻 γ.j),
      γ.j < n ∧ y ∉ range (diskBoundaryInclusion γ.j) ∧ γ.ι y = φ n i v := fun n i v hv => by
    obtain ⟨a, ha⟩ := CWComplex.exists_attachingMap (cell n i)
    have hv' := sphere_subset_closedBall hv
    obtain ⟨y, hy⟩ := (he n ((e n).symm ⟨v, hv'⟩)).1 (by rwa [(e n).apply_symm_apply])
    obtain ⟨γ, z, hγ, hz, hzy⟩ := c.exists_cell_of_stage n (a y)
    exact ⟨γ, z, hγ, hz, hzy.trans ((ha y).trans ((congrArg _ hy).trans (hφ n i ⟨v, hv'⟩).symm))⟩
  refine ⟨{
    toCWComplex := {
      cell := fun n => (c.attachCells n (not_isMax n)).ι
      map := fun n i => (hinj n i).toPartialEquiv
      source_eq := fun n i => rfl
      continuousOn := hcont
      continuousOn_symm := fun n i => continuousOn_iff_isClosed.2 fun t ht =>
        ⟨φ n i '' (t ∩ closedBall 0 1), ?_, ?_⟩
      pairwiseDisjoint' := ?_
      mapsTo' := fun n i => ?_
      closed' := fun A _ hA => CWComplex.isClosed_of_cells (c := c) fun γ => ?_
      union' := ?_ } },
    { toFun := fun γ => ⟨γ.j, γ.k⟩, invFun := fun i => cell i.1 i.2 }, fun γ => ⟨rfl, ?_⟩⟩
  · exact (((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
      ((hcont n i).mono inter_subset_right)).isClosed
  · ext x
    refine and_congr_left fun hx => ?_
    obtain ⟨v, hv, rfl⟩ : x ∈ φ n i '' ball 0 1 := hx
    have hv' : (hinj n i).toPartialEquiv.symm (φ n i v) = v := (hinj n i).toPartialEquiv.left_inv hv
    rw [mem_preimage, hv']
    refine ⟨fun h => ⟨v, ⟨h, ball_subset_closedBall hv⟩, rfl⟩, ?_⟩
    rintro ⟨w, ⟨hwt, hw⟩, hwv⟩
    rw [← sphere_union_ball] at hw
    obtain hw | hw := hw
    · obtain ⟨γ, y, hγ, hy, hyw⟩ := hsphere n i w hw
      have hv' := ball_subset_closedBall hv
      have := CWComplex.eq_of_ι_eq hy ((hball n ⟨v, hv'⟩).1 hv)
        (hyw.trans (hwv.trans (hφ n i ⟨v, hv'⟩)))
      exact (hγ.ne (congrArg (fun p : Σ γ : c.Cells, 𝔻 γ.j => p.1.j) this)).elim
    · exact hinj n i hw hv hwv ▸ hwt
  · rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    cases hdisj hv hw hwv.symm
    exact hne rfl
  · have hT := CWComplex.finite_cells_of_isCompact (c := c)
      ((isCompact_sphere 0 1).image_of_continuousOn ((hcont n i).mono sphere_subset_closedBall))
    have hT' : ∀ m, {k | cell m k ∈ {γ : c.Cells | ∃ y ∉ range (diskBoundaryInclusion γ.j),
        γ.ι y ∈ φ n i '' sphere 0 1}}.Finite := fun m => hT.preimage fun k _ l _ h => by
      simpa [cell] using h
    refine ⟨fun m => (hT' m).toFinset, fun v hv => ?_⟩
    obtain ⟨γ, y, hγ, hy, hyv⟩ := hsphere n i v hv
    simp only [mem_iUnion, exists_prop, Finite.mem_toFinset]
    exact ⟨γ.j, hγ, γ.k, ⟨y, hy, v, hv, hyv.symm⟩, (hclosed γ.j γ.k).symm ▸ ⟨y, hyv⟩⟩
  · have h : IsClosed (A ∩ range γ.ι) := hclosed γ.j γ.k ▸ hA γ.j γ.k
    convert h.preimage γ.ι.hom.continuous using 1
    ext y
    exact ⟨fun hy => ⟨hy, y, rfl⟩, fun hy => hy.1⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨γ, y, -, rfl⟩ := c.exists_cell x
    exact mem_iUnion₂.2 ⟨γ.j, γ.k, (hclosed γ.j γ.k).symm ▸ mem_range_self y⟩
  · exact hopen γ.j γ.k

/-- **CW spaces are built by attaching cells.**  A family of subsets of a space, with dimensions, is
the family of the open cells of a CW space structure exactly when it is the family of the cells of
an inductive construction of the space: the `n`-th stage is made from the one before by attaching
`n`-disks along maps of their boundaries, the first stage is empty and the space is the colimit of
the stages (Mathlib's `TopCat.CWComplex`); a cell is the image of a disk without its boundary. -/
theorem exists_cwSpace_iff_exists_cwComplex {ι : Type*} (e : ι → Set X) (dim : ι → ℕ) :
    (∃ (c : CWSpace X) (f : ι ≃ Σ n, c.cell n), ∀ i, dim i = (f i).1 ∧
      e i = @RelCWComplex.openCell X _ univ ∅ _ (f i).1 (f i).2) ↔
    ∃ (c : TopCat.CWComplex (TopCat.of X)) (f : ι ≃ c.Cells), ∀ i, dim i = (f i).j ∧
      e i = (f i).ι '' (range (diskBoundaryInclusion (f i).j))ᶜ := by
  constructor
  · rintro ⟨_, f, hf⟩
    obtain ⟨c, g, hg⟩ := exists_cwComplex_of_skeleta (X := X)
    exact ⟨c, f.trans g, fun i => ⟨(hf i).1.trans (hg _).1.symm, (hf i).2.trans (hg _).2.symm⟩⟩
  · rintro ⟨c, f, hf⟩
    obtain ⟨h, g, hg⟩ := exists_cwSpace_of_cwComplex c
    exact ⟨h, f.trans g, fun i => ⟨(hf i).1.trans (hg _).1.symm, (hf i).2.trans (hg _).2.symm⟩⟩

/-- A space is a CW space exactly when it is built by attaching cells: it is the colimit of a
sequence of spaces that starts with the empty space and whose `n`-th step attaches `n`-disks along
maps of their boundaries (Mathlib's `TopCat.CWComplex`). -/
theorem nonempty_cwSpace_iff_nonempty_cwComplex (X : Type u) [TopologicalSpace X] :
    Nonempty (CWSpace X) ↔ Nonempty (TopCat.CWComplex (TopCat.of X)) :=
  ⟨fun ⟨_⟩ => (exists_cwComplex_of_skeleta (X := X)).nonempty,
    fun ⟨c⟩ => (exists_cwSpace_of_cwComplex c).nonempty⟩

end Topology
