/-
The covering space of a labelling of a cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.Labelling
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card

/-!
# The covering space of a labelling

For a labelling of a cube complex on `X` in a group `G` the set `X × G`, with the cubes `(e, h)`
put in by `z ↦ (e z, h * offset e z)`, is a cube complex whose projection to `X` is a covering
map, and left multiplication in `G` is a symmetry. The images of closed sets of cubes are closed.
-/

noncomputable section

universe u w

open Set

namespace CubeComplex.Labelling

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type w} [Group G]
  (Λ : K.Labelling G)

/-- The total space of the covering of a labelling. -/
@[ext]
structure Cover (Λ : K.Labelling G) : Type (max u w) where
  /-- The point below. -/
  base : X
  /-- The element of the group. -/
  label : G

/-- The map of the cube `(e, h)` into the covering space. -/
def cubePoint {n : ℕ} (e : K.cell n) (h : G) (z : Cube n) : Λ.Cover :=
  ⟨K.map e z, h * Λ.offset e z⟩

/-- The topology of the covering space is the one that the cubes determine. -/
instance : TopologicalSpace Λ.Cover :=
  ⨆ p : Σ n, K.cell n × G, TopologicalSpace.coinduced (Λ.cubePoint p.2.1 p.2.2) inferInstance

/-- A set is open when its preimages in all cubes are open. -/
theorem isOpen_cover_iff {s : Set Λ.Cover} :
    IsOpen s ↔ ∀ (n : ℕ) (e : K.cell n) (h : G), IsOpen (Λ.cubePoint e h ⁻¹' s) := by
  rw [isOpen_iSup_iff]
  exact ⟨fun H n e h => isOpen_coinduced.1 (H ⟨n, e, h⟩),
    fun H p => isOpen_coinduced.2 (H _ _ _)⟩

/-- A set is closed when its preimages in all cubes are closed. -/
theorem isClosed_cover_iff {s : Set Λ.Cover} :
    IsClosed s ↔ ∀ (n : ℕ) (e : K.cell n) (h : G), IsClosed (Λ.cubePoint e h ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_cover_iff, preimage_compl]

/-- The cubes are continuous. -/
theorem continuous_cubePoint {n : ℕ} (e : K.cell n) (h : G) :
    Continuous (Λ.cubePoint e h) :=
  continuous_def.2 fun _ hs => Λ.isOpen_cover_iff.1 hs n e h

/-- A face of a cube of the covering space. -/
theorem cubePoint_face {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (hf : K.IsFace e φ e') (h : G) (u : Cube m) :
    Λ.cubePoint e h (φ.apply u) =
      Λ.cubePoint e' (h * Λ.cornerLabel e (φ.applyCorner fun _ => false)) u := by
  simp only [cubePoint, hf u, Λ.offset_face hf, mul_assoc]

/-- An interior point of a cube of the covering space. -/
theorem cubePoint_of_isInterior {n : ℕ} (e : K.cell n) (h : G) {z : Cube n} (hz : IsInterior z) :
    Λ.cubePoint e h z = ⟨K.map e z, h⟩ := by
  rw [cubePoint, Λ.offset_of_isInterior e hz, mul_one]

/-- The covering space is a cube complex. -/
def complex : CubeComplex Λ.Cover where
  cell n := K.cell n × G
  map p := ⟨Λ.cubePoint p.1 p.2, Λ.continuous_cubePoint p.1 p.2⟩
  exists_face {n} p i b := by
    obtain ⟨e', σ, hσ⟩ := K.exists_face p.1 i b
    let τ : Subcube n n := ⟨σ.perm.toEmbedding, σ.flip, fun _ => false⟩
    have hτ : ∀ u, σ.apply (τ.apply u) = u := fun u => funext fun j => by
      have h1 : τ.apply u (σ.perm j) = turn (σ.flip j) (u j) := τ.apply_free u j
      change turn (σ.flip j) (τ.apply u (σ.perm j)) = u j
      rw [h1, turn_turn]
    have hf : K.IsFace p.1 ((facet i b).comp τ) e' := fun u => by
      rw [Subcube.comp_apply, facet_apply, hσ, hτ]
    refine ⟨(e', p.2 * Λ.cornerLabel p.1 (((facet i b).comp τ).applyCorner fun _ => false)),
      σ, fun x => ?_⟩
    have hx : τ.apply (σ.apply x) = x := funext fun j => by
      obtain ⟨k, rfl⟩ := σ.perm.surjective j
      exact (τ.apply_free _ k).trans (turn_turn _ _)
    change Λ.cubePoint p.1 p.2 _ = Λ.cubePoint e' _ (σ.apply x)
    rw [← Λ.cubePoint_face hf p.2 (σ.apply x), Subcube.comp_apply, hx, facet_apply]
  existsUnique_interior x := by
    obtain ⟨⟨m, e, z⟩, ⟨hz, hzx⟩, -⟩ := K.existsUnique_interior x.base
    refine ⟨⟨m, (e, x.label), z⟩, ⟨hz, ?_⟩, ?_⟩
    · change Λ.cubePoint e x.label z = x
      rw [Λ.cubePoint_of_isInterior e x.label hz]
      exact Cover.ext hzx rfl
    · rintro ⟨m', ⟨e', h'⟩, z'⟩ ⟨hz', hzx'⟩
      change Λ.cubePoint e' h' z' = x at hzx'
      rw [Λ.cubePoint_of_isInterior e' h' hz'] at hzx'
      subst hzx'
      have := K.eq_of_interior_eq hz hz' hzx
      simp only [Sigma.mk.injEq] at this
      obtain ⟨rfl, this⟩ := this
      simp only [heq_eq_eq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
  isClosed_of_preimage s hs := Λ.isClosed_cover_iff.2 fun n e h => hs n (e, h)
  finiteDimensional := by
    obtain ⟨N, hN⟩ := K.finiteDimensional
    exact ⟨N, fun n hn => ⟨fun p => (hN n hn).false p.1⟩⟩

/-- The cubes of the covering space send closed sets to closed sets. -/
theorem isClosedMap_cubePoint {n : ℕ} (e : K.cell n) (h : G) :
    IsClosedMap (Λ.cubePoint e h) := by
  intro A hA
  refine Λ.isClosed_cover_iff.2 fun k e₁ h₁ => ?_
  let Common : (Σ m : Fin (n + 1), Subcube m n × Subcube m k) → Prop := fun p =>
    ∃ e', K.IsFace e p.2.1 e' ∧ K.IsFace e₁ p.2.2 e' ∧
      h * Λ.cornerLabel e (p.2.1.applyCorner fun _ => false) =
        h₁ * Λ.cornerLabel e₁ (p.2.2.applyCorner fun _ => false)
  have hset : Λ.cubePoint e₁ h₁ ⁻¹' (Λ.cubePoint e h '' A) =
      ⋃ p : {p // Common p}, p.1.2.2.apply '' (p.1.2.1.apply ⁻¹' A) := by
    refine Subset.antisymm ?_ (iUnion_subset fun p => ?_)
    · rintro z ⟨a, ha, haz⟩
      obtain ⟨m, φ, e', w, hw, hφw, hφ⟩ := K.exists_rep e a
      obtain ⟨m', φ', e'', w', hw', hφw', hφ'⟩ := K.exists_rep e₁ z
      rw [← hφw, ← hφw', Λ.cubePoint_face hφ, Λ.cubePoint_face hφ',
        Λ.cubePoint_of_isInterior _ _ hw, Λ.cubePoint_of_isInterior _ _ hw'] at haz
      simp only [Cover.mk.injEq] at haz
      have hm := K.eq_of_interior_eq hw hw' haz.1
      simp only [Sigma.mk.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      simp only [heq_eq_eq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hmn : m ≤ n := by
        simpa using Fintype.card_le_of_injective _ φ.free.injective
      exact mem_iUnion.2 ⟨⟨⟨⟨m, Nat.lt_succ_of_le hmn⟩, φ, φ'⟩, e', hφ, hφ', haz.2⟩,
        w, by rwa [mem_preimage, hφw], hφw'⟩
    · obtain ⟨⟨m, φ, φ'⟩, e', hφ, hφ', hl⟩ := p
      rintro _ ⟨w, hwA, rfl⟩
      exact ⟨φ.apply w, hwA, by rw [Λ.cubePoint_face hφ, Λ.cubePoint_face hφ', hl]⟩
  rw [hset]
  exact isClosed_iUnion_of_finite fun p =>
    ((hA.preimage p.1.2.1.continuous_apply).isCompact.image p.1.2.2.continuous_apply).isClosed

/-- The projection is continuous. -/
theorem continuous_base : Continuous (Cover.base : Λ.Cover → X) :=
  continuous_def.2 fun _ hs => Λ.isOpen_cover_iff.2 fun _ e _ => hs.preimage (K.map e).continuous

/-- Left multiplication of the covering space. -/
def translate (k : G) (x : Λ.Cover) : Λ.Cover :=
  ⟨x.base, k * x.label⟩

/-- Left multiplications are continuous. -/
theorem continuous_translate (k : G) : Continuous (Λ.translate k) := by
  refine continuous_def.2 fun s hs => Λ.isOpen_cover_iff.2 fun n e h => ?_
  have : Λ.cubePoint e h ⁻¹' (Λ.translate k ⁻¹' s) = Λ.cubePoint e (k * h) ⁻¹' s := by
    ext z
    simp [translate, cubePoint, mul_assoc]
  rw [this]
  exact Λ.isOpen_cover_iff.1 hs n e (k * h)

end CubeComplex.Labelling

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- A finite set of numbers has a gap. -/
theorem exists_gap {S : Set ℝ} (hS : S.Finite) :
    ∃ ε > 0, ∀ a ∈ S, ∀ b ∈ S, |a - b| < 2 * ε → a = b := by
  let D : Finset ℝ := insert 1 (((hS.toFinset ×ˢ hS.toFinset).filter fun p => p.1 ≠ p.2).image
    fun p => |p.1 - p.2|)
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  refine ⟨D.min' hD / 2, half_pos ?_, fun a ha b hb hab => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    simp only [D, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨p, ⟨-, hp⟩, rfl⟩
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 hp)
  · by_contra hne
    have := D.min'_le |a - b| (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, b),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hS.mem_toFinset.2 ha, hS.mem_toFinset.2 hb⟩,
        hne⟩, rfl⟩))
    linarith

/-- Around every point there is a size below which the coordinates of its preimages in the cubes
are separated from each other and from the end values. -/
theorem exists_mesh (x : X) : ∃ ε > 0, (∀ (n : ℕ) (e : K.cell n) (q : Cube n), K.map e q = x →
      ∀ j b, |(q j : ℝ) - endPoint b| < ε → q j = endPoint b) ∧
    ∀ (n : ℕ) (e : K.cell n) (q q' : Cube n), K.map e q = x → K.map e q' = x →
      (∀ j, |(q j : ℝ) - q' j| < 2 * ε) → q = q' := by
  obtain ⟨m, f, w, hw, hwx⟩ := K.exists_interior x
  let S : Set ℝ := range (fun p : Bool × Fin m => (turn p.1 (w p.2) : ℝ)) ∪
    range fun b => (endPoint b : ℝ)
  obtain ⟨ε, hε, hgap⟩ := exists_gap (show S.Finite from (finite_range _).union (finite_range _))
  have hmem : ∀ (n : ℕ) (e : K.cell n) (q : Cube n), K.map e q = x → ∀ j, (q j : ℝ) ∈ S := by
    intro n e q hq j
    obtain ⟨k, φ, e', w', hw', hφw, hφ⟩ := K.exists_rep e q
    have hm := K.eq_of_interior_eq hw' hw (by rw [← hφ, hφw, hq, hwx])
    simp only [Sigma.mk.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    simp only [heq_eq_eq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [← hφw]
    by_cases hj : j ∈ range φ.free
    · obtain ⟨i, rfl⟩ := hj
      exact Or.inl ⟨(φ.flip i, i), by simp⟩
    · exact Or.inr ⟨φ.value j, by rw [φ.apply_fixed _ hj]⟩
  refine ⟨ε, hε, fun n e q hq j b h => Subtype.ext (hgap _ (hmem n e q hq j) _
    (Or.inr ⟨b, rfl⟩) (by linarith)), fun n e q q' hq hq' h => funext fun j =>
    Subtype.ext (hgap _ (hmem n e q hq j) _ (hmem n e q' hq' j) (h j))⟩

/-- The size of a small neighbourhood of a point. -/
def mesh (x : X) : ℝ :=
  (K.exists_mesh x).choose

/-- The point `z` of the cube `e` is near the preimage `q` of `x`. -/
def Near (x : X) {n : ℕ} (e : K.cell n) (z q : Cube n) : Prop :=
  K.map e q = x ∧ ∀ j, |(z j : ℝ) - q j| < K.mesh x

/-- The small neighbourhood of a point. -/
def starNhd (x : X) : Set X :=
  {y | ∃ (m : ℕ) (e : K.cell m) (w q : Cube m), IsInterior w ∧ K.map e w = y ∧ K.Near x e w q}

variable {K}

/-- A point is near one preimage at most. -/
theorem Near.unique {x : X} {n : ℕ} {e : K.cell n} {z q q' : Cube n} (h : K.Near x e z q)
    (h' : K.Near x e z q') : q = q' :=
  (K.exists_mesh x).choose_spec.2.2 n e q q' h.1 h'.1 fun j => by
    change _ < 2 * K.mesh x
    have := abs_sub_le (q j : ℝ) (z j) (q' j)
    rw [abs_sub_comm (q j : ℝ) (z j)] at this
    linarith [h.2 j, h'.2 j]

/-- Nearness in a face and in the cube agree. -/
theorem Near.pull {x : X} {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} {w : Cube m}
    {q : Cube n} (hφ : K.IsFace e φ e') (h : K.Near x e (φ.apply w) q) :
    φ.apply (φ.pull q) = q ∧ K.Near x e' w (φ.pull q) := by
  have hq : φ.apply (φ.pull q) = q := φ.apply_pull fun j hj => by
    refine (K.exists_mesh x).choose_spec.2.1 n e q h.1 j (φ.value j) ?_
    have := h.2 j
    rwa [φ.apply_fixed _ hj, abs_sub_comm] at this
  refine ⟨hq, by rw [← hφ, hq, h.1], fun i => ?_⟩
  have := h.2 (φ.free i)
  rw [φ.apply_free] at this
  rwa [Subcube.pull, ← turn_turn (φ.flip i) (w i), abs_turn_sub]

/-- Nearness in a face gives nearness in the cube. -/
theorem Near.push {x : X} {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    {w q : Cube m} (hφ : K.IsFace e φ e') (h : K.Near x e' w q) :
    K.Near x e (φ.apply w) (φ.apply q) := by
  refine ⟨by rw [hφ, h.1], fun j => ?_⟩
  by_cases hj : j ∈ range φ.free
  · obtain ⟨i, rfl⟩ := hj
    rw [φ.apply_free, φ.apply_free, abs_turn_sub]
    exact h.2 i
  · rw [φ.apply_fixed _ hj, φ.apply_fixed _ hj, sub_self, abs_zero]
    exact (K.exists_mesh x).choose_spec.1

variable (K)

/-- A point of a cube lies over the small neighbourhood exactly when it is near a preimage. -/
theorem map_mem_starNhd_iff {x : X} {n : ℕ} (e : K.cell n) (z : Cube n) :
    K.map e z ∈ K.starNhd x ↔ ∃ q, K.Near x e z q := by
  obtain ⟨k, φ, e', w', hw', hφw, hφ⟩ := K.exists_rep e z
  constructor
  · rintro ⟨m, e₁, w, q, hw, hwz, hq⟩
    have hm := K.eq_of_interior_eq hw' hw (by rw [← hφ, hφw, hwz])
    simp only [Sigma.mk.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    simp only [heq_eq_eq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨φ.apply q, hφw ▸ hq.push hφ⟩
  · rintro ⟨q, hq⟩
    rw [← hφw] at hq
    exact ⟨k, e', w', φ.pull q, hw', by rw [← hφw, hφ], (hq.pull hφ).2⟩

/-- The small neighbourhood is open. -/
theorem isOpen_starNhd (x : X) : IsOpen (K.starNhd x) := by
  rw [← isClosed_compl_iff]
  refine K.isClosed_of_preimage _ fun n e => ?_
  rw [preimage_compl, isClosed_compl_iff]
  have : K.map e ⁻¹' K.starNhd x =
      ⋃ q ∈ K.map e ⁻¹' {x}, {z | ∀ j, |(z j : ℝ) - q j| < K.mesh x} := by
    ext z
    simp [K.map_mem_starNhd_iff, Near]
  rw [this]
  refine isOpen_biUnion fun q _ => ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- A point lies in its small neighbourhood. -/
theorem mem_starNhd (x : X) : x ∈ K.starNhd x := by
  obtain ⟨m, f, w, hw, hwx⟩ := K.exists_interior x
  exact ⟨m, f, w, w, hw, hwx, hwx, fun j => by
    simpa [mesh] using (K.exists_mesh x).choose_spec.1⟩

namespace Labelling

variable {K} {G : Type w} [Group G] (Λ : K.Labelling G)

/-- The label of the sheet through `(x, 1)` over a point of the small neighbourhood of `x`. -/
def sheetLabel (x : X) (y : X) : G := by
  classical
  exact if h : ∃ p : Σ m, K.cell m × Cube m × Cube m,
      IsInterior p.2.2.1 ∧ K.map p.2.1 p.2.2.1 = y ∧ K.Near x p.2.1 p.2.2.1 p.2.2.2 then
    (Λ.offset h.choose.2.1 h.choose.2.2.2)⁻¹ else 1

/-- The offset at a point near a preimage. -/
theorem offset_eq_mul_sheetLabel {x : X} {n : ℕ} {e : K.cell n} {z q : Cube n}
    (h : K.Near x e z q) : Λ.offset e z = Λ.offset e q * Λ.sheetLabel x (K.map e z) := by
  obtain ⟨k, φ, e', w', hw', hφw, hφ⟩ := K.exists_rep e z
  rw [← hφw] at h
  obtain ⟨hpq, hp⟩ := h.pull hφ
  have hy : ∃ p : Σ m, K.cell m × Cube m × Cube m, IsInterior p.2.2.1 ∧
      K.map p.2.1 p.2.2.1 = K.map e z ∧ K.Near x p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨⟨k, e', w', φ.pull q⟩, hw', by rw [← hφw, hφ], hp⟩
  rw [sheetLabel, dif_pos hy]
  obtain ⟨hw, hwz, hq⟩ := hy.choose_spec
  generalize hy.choose = p at hw hwz hq ⊢
  obtain ⟨m, e₁, w, q₁⟩ := p
  dsimp only at hw hwz hq ⊢
  have hm := K.eq_of_interior_eq hw' hw (by rw [← hφ, hφw, hwz])
  simp only [Sigma.mk.injEq] at hm
  obtain ⟨rfl, hm⟩ := hm
  simp only [heq_eq_eq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain rfl := hq.unique hp
  nth_rw 1 [← hpq]
  rw [Λ.offset_face hφ, mul_inv_cancel_right, Λ.offset_eq hw' hφw hφ]

/-- The sheet with the index `g` over the small neighbourhood of `x`. -/
def sheet (x : X) (g : G) : Set Λ.Cover :=
  {p | p.base ∈ K.starNhd x ∧ p.label = g * Λ.sheetLabel x p.base}

/-- The projection of the covering space is a covering map. -/
theorem isCoveringMap_base : IsCoveringMap (Cover.base : Λ.Cover → X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  refine IsFiberBundle.isCoveringMap (F := G) fun x => ?_
  have : Nonempty (X → Λ.Cover) := ⟨fun y => ⟨y, 1⟩⟩
  refine ⟨IsOpen.trivializationDiscrete (f := (Cover.base : Λ.Cover → X)) (Λ.sheet x)
    (K.starNhd x) (K.isOpen_starNhd x) (fun g W hW => ?_) ?_ ?_ ?_ ?_, K.mem_starNhd x⟩
  · have key : ∀ {n : ℕ} {e : K.cell n} {h : G} {z q : Cube n}, K.Near x e z q →
        (Λ.cubePoint e h z ∈ Λ.sheet x g ↔ h * Λ.offset e q = g) := by
      intro n e h z q hq
      simp only [sheet, cubePoint, mem_ofPred_eq, Λ.offset_eq_mul_sheetLabel hq]
      rw [and_iff_right ((K.map_mem_starNhd_iff e z).2 ⟨q, hq⟩), ← mul_assoc, mul_left_inj]
    have hball : ∀ {n : ℕ} (q : Cube n), IsOpen {z : Cube n | ∀ j, |(z j : ℝ) - q j| < K.mesh x} :=
      fun q => by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
    constructor
    · intro hWo
      refine Λ.isOpen_cover_iff.2 fun n e h => ?_
      have : Λ.cubePoint e h ⁻¹' (Cover.base ⁻¹' W ∩ Λ.sheet x g) = K.map e ⁻¹' W ∩
          ⋃ q ∈ {q | K.map e q = x ∧ h * Λ.offset e q = g},
            {z | ∀ j, |(z j : ℝ) - q j| < K.mesh x} := by
        ext z
        constructor
        · rintro ⟨hz, hs⟩
          obtain ⟨q, hq⟩ := (K.map_mem_starNhd_iff e z).1 hs.1
          exact ⟨hz, mem_biUnion (⟨hq.1, (key hq).1 hs⟩ : q ∈ {q | K.map e q = x ∧ _}) hq.2⟩
        · rintro ⟨hz, hs⟩
          simp only [mem_iUnion, mem_ofPred_eq] at hs
          obtain ⟨q, ⟨hqx, hqg⟩, hzq⟩ := hs
          exact ⟨hz, (key ⟨hqx, hzq⟩).2 hqg⟩
      rw [this]
      exact (hWo.preimage (K.map e).continuous).inter (isOpen_biUnion fun q _ => hball q)
    · intro hWo
      rw [← isClosed_compl_iff]
      refine K.isClosed_of_preimage _ fun n e => ?_
      rw [preimage_compl, isClosed_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      obtain ⟨q, hq⟩ := (K.map_mem_starNhd_iff e z).1 (hW hz)
      refine ⟨_, fun y hy => hy.1, Λ.isOpen_cover_iff.1 hWo n e (g * (Λ.offset e q)⁻¹),
        hz, (key hq).2 (by simp)⟩
  · intro g p hp p' hp' h
    exact Cover.ext h (by rw [hp.2, hp'.2, h])
  · intro g y hy
    exact ⟨⟨y, g * Λ.sheetLabel x y⟩, ⟨hy, rfl⟩, rfl⟩
  · intro g g' hgg
    refine disjoint_left.2 fun p hp hp' => hgg ?_
    exact mul_right_cancel (hp.2.symm.trans hp'.2)
  · intro p hp
    exact mem_iUnion.2 ⟨p.label * (Λ.sheetLabel x p.base)⁻¹, hp, by simp⟩

end Labelling

end CubeComplex
