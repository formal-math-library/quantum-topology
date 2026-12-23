/-
Triangulations extended over balls by cones.
-/
import Canon.Triangulation.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid.FunOnFinite

/-!
# Filling balls with cones

A triangulation of a compact space is determined by the coordinates of its points.  If finitely many
open balls are removed from the space, and their boundary spheres are subcomplexes of a
triangulation of the rest, then the cones on the spheres, with the centres of the balls as new
vertices, extend the triangulation to the whole space.

## Main definition

* `TriangulationB.IsConing g T₀ T e c`: the triangulation `T` extends `T₀` by cones over the spheres
  of the balls `g i`.

## Main results

* `TriangulationB.exists_of_coordinates`: triangulations from coordinates.
* `TriangulationB.exists_isConing`
-/

open Set Function Topology AbstractSimplicialComplex Metric Filter

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- **Triangulations from coordinates.**  An injective map of a compact space to the standard
simplex gives the coordinates of a triangulation if its image contains each closed face that it
meets inside, and all vertices. -/
theorem exists_of_coordinates [CompactSpace X] {n : ℕ} {φ : X → Fin n → ℝ} (hφ : Continuous φ)
    (hinj : Injective φ)
    (hmem : ∀ x, φ x ∈ stdSimplex ℝ (Fin n))
    (hface : ∀ x, ∀ y ∈ stdSimplex ℝ (Fin n), (∀ i, φ x i = 0 → y i = 0) → y ∈ range φ)
    (hvertex : ∀ i, ∃ x, φ x i ≠ 0) :
    ∃ (K : AbstractSimplicialComplex (Fin n)) (e : K.stdRealization ≃ₜ X),
      ∀ x, (e.symm x).1 = φ x := by
  classical
  let K : AbstractSimplicialComplex (Fin n) :=
    { faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, φ x i ≠ 0}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht hne =>
        ⟨hne, hs.2.imp fun x hx i hi => hx i (ht hi)⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, (hvertex i).imp fun x hx j hj =>
        Finset.mem_singleton.1 hj ▸ hx⟩ }
  have hrange : range φ = K.stdRealization := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_iUnion₂.2 ⟨Finset.univ.filter fun i => φ x i ≠ 0, ⟨?_, x, fun i hi => ?_⟩,
        hmem x, fun i hi => ?_⟩
      · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hmem x).2.trans_ne one_ne_zero)
        exact ⟨i, by simpa using hi⟩
      · simpa using hi
      · simpa using hi
    · rintro hy
      obtain ⟨s, ⟨-, x, hx⟩, hy⟩ := mem_iUnion₂.1 hy
      exact hface x y hy.1 fun i hi => hy.2 i fun his => hx i his hi
  have hemb : IsEmbedding φ := (hφ.isClosedEmbedding hinj).isEmbedding
  exact ⟨K, (Homeomorph.setCongr hrange.symm).trans hemb.toHomeomorph.symm, fun x => rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {g : Fin m → V → X}
  {Y : Set X}

/-- The triangulation `T` of `X` extends the triangulation `T₀` of the complement `Y` of the unit
balls in the charts `g i` by cones: the vertices are those of `T₀` and the centres of the balls, and
the coordinates are affine along the radii. -/
structure IsConing (g : Fin m → V → X) (T₀ : TriangulationB Y) (T : TriangulationB X)
    (e : Fin T₀.numVertices ↪ Fin T.numVertices) (c : Fin m ↪ Fin T.numVertices) : Prop where
  /-- The centres are new vertices. -/
  ne (a : Fin T₀.numVertices) (i : Fin m) : e a ≠ c i
  /-- Off the balls the coordinates are those of `T₀`. -/
  symm_coe (y : Y) : (T.toHomeomorph.symm y).1 = extend e (T₀.toHomeomorph.symm y).1 0
  /-- They are affine along the radii of the balls. -/
  symm_ball (i : Fin m) {x : V} (hx : ‖x‖ ≤ 1) : (T.toHomeomorph.symm (g i x)).1 =
    ‖x‖ • (T.toHomeomorph.symm (g i (‖x‖⁻¹ • x))).1 + (1 - ‖x‖) • Pi.single (c i) 1

theorem norm_inv_norm_smul {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

omit [TopologicalSpace X] [NormedSpace ℝ V] in
/-- The boundary spheres lie in the complement of the balls. -/
theorem mem_of_norm_eq_one (hg : ∀ i, Injective (g i))
    (hd : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1))
    (hY : Yᶜ = ⋃ i, g i '' ball 0 1) (i : Fin m) (x : V) (hx : ‖x‖ = 1) : g i x ∈ Y := by
  by_contra hxY
  obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 (hY.subset hxY)
  rcases eq_or_ne j i with rfl | hji
  · rw [hg j hzx, mem_ball_zero_iff, hx] at hz
    exact lt_irrefl _ hz
  · exact disjoint_left.1 (hd hji) (hzx ▸ mem_image_of_mem _ (ball_subset_closedBall hz))
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx.le))

/-- **Filling balls with cones.**  A triangulation of a compact space without some open balls, in
which their boundary spheres are subcomplexes, extends over the balls by cones. -/
theorem exists_isConing [CompactSpace X] [T2Space X] [ProperSpace V]
    (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1))
    (hY : Yᶜ = ⋃ i, g i '' ball 0 1) (T₀ : TriangulationB Y)
    (hT₀ : ∀ i x y, (∀ v, (T₀.toHomeomorph.symm x).1 v = 0 → (T₀.toHomeomorph.symm y).1 v = 0) →
      x.1 ∈ g i '' sphere 0 1 → y.1 ∈ g i '' sphere 0 1) :
    ∃ (T : TriangulationB X) (e : Fin T₀.numVertices ↪ Fin T.numVertices)
      (c : Fin m ↪ Fin T.numVertices), IsConing g T₀ T e c := by
  classical
  let coord (y : Y) : Fin T₀.numVertices → ℝ := (T₀.toHomeomorph.symm y).1
  have hcoord : Continuous coord := continuous_subtype_val.comp T₀.toHomeomorph.symm.continuous
  have hcmem (y : Y) : coord y ∈ stdSimplex ℝ (Fin T₀.numVertices) := by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm y).2
    exact hs.1
  have hcinj : Injective coord := Subtype.val_injective.comp T₀.toHomeomorph.symm.injective
  have hcface (y : Y) {z : Fin T₀.numVertices → ℝ} (hz : z ∈ stdSimplex ℝ (Fin T₀.numVertices))
      (h : ∀ v, coord y v = 0 → z v = 0) : ∃ y', coord y' = z := by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm y).2
    refine ⟨T₀.toHomeomorph ⟨z, mem_iUnion₂.2 ⟨s, hs, hz, fun i hi => h i (hys.2 i hi)⟩⟩, ?_⟩
    exact congrArg Subtype.val (T₀.toHomeomorph.symm_apply_apply _)
  have hS := mem_of_norm_eq_one (fun i => (hg i).injective) hd hY
  have hu (i) {x : V} (hx : x ≠ 0) : g i (‖x‖⁻¹ • x) ∈ Y := hS i _ (norm_inv_norm_smul hx)
  let q (x : X) : Fin T₀.numVertices → ℝ := if h : x ∈ Y then coord ⟨x, h⟩ else 0
  have hq {x : X} (h : x ∈ Y) : q x = coord ⟨x, h⟩ := dif_pos h
  have hqY : ContinuousOn q Y := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcoord.congr fun y => (hq y.2).symm
  let κ (i : Fin m) (x : V) : Fin T₀.numVertices → ℝ := ‖x‖ • q (g i (‖x‖⁻¹ • x))
  have hκ (i) : Continuous (κ i) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : κ i 0 = 0 := by simp [κ]
      rw [ContinuousAt, h0]
      refine tendsto_norm_zero.zero_smul_isBoundedUnder_le ?_
      refine isBoundedUnder_of ⟨1, fun x => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_⟩
      change ‖q (g i (‖x‖⁻¹ • x)) v‖ ≤ 1
      by_cases h : g i (‖x‖⁻¹ • x) ∈ Y
      · rw [hq h, Real.norm_of_nonneg ((hcmem _).1 v)]
        exact (mem_Icc_of_mem_stdSimplex (hcmem _) v).2
      · rw [show q (g i (‖x‖⁻¹ • x)) = 0 from dif_neg h]
        simp
    · have h1 : ContinuousOn (fun x : V => g i (‖x‖⁻¹ • x)) {0}ᶜ :=
        (hg i).continuous.comp_continuousOn ((continuous_norm.continuousOn.inv₀ fun x hx =>
          norm_ne_zero_iff.2 hx).smul continuousOn_id)
      have h2 := hqY.comp h1 fun x hx => hu i hx
      exact continuous_norm.continuousAt.smul (h2.continuousAt (isOpen_compl_singleton.mem_nhds hx))
  -- the coordinates on the pieces
  let ψ : Y ⊕ (Fin m × closedBall (0 : V) 1) → Fin (T₀.numVertices + m) → ℝ :=
    Sum.elim (fun y => Fin.append (coord y) 0)
      fun p => Fin.append (κ p.1 p.2) (Pi.single p.1 (1 - ‖(p.2 : V)‖))
  let π : Y ⊕ (Fin m × closedBall (0 : V) 1) → X := Sum.elim Subtype.val fun p => g p.1 p.2
  have hψ : Continuous ψ := by
    refine continuous_sum_dom.2 ⟨?_, continuous_prod_of_discrete_left.2 fun i => ?_⟩ <;>
      refine continuous_pi fun v => ?_ <;> refine Fin.addCases (fun a => ?_) (fun j => ?_) v
    · simpa [ψ] using (continuous_apply a).comp' hcoord
    · simpa [ψ] using continuous_const
    · simpa [ψ] using (continuous_apply a).comp' ((hκ i).comp' continuous_subtype_val)
    · have : Continuous fun x : closedBall (0 : V) 1 =>
          (Pi.single i (1 - ‖(x : V)‖) : Fin m → ℝ) j :=
        (continuous_apply j).comp ((continuous_single i).comp (by fun_prop))
      simpa [ψ] using this
  have hπ : Continuous π := continuous_sum_dom.2 ⟨continuous_subtype_val,
    continuous_prod_of_discrete_left.2 fun i => (hg i).continuous.comp continuous_subtype_val⟩
  have hπs : Surjective π := fun x => by
    by_cases hx : x ∈ Y
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hY.subset hx)
      exact ⟨Sum.inr (i, ⟨z, ball_subset_closedBall hz⟩), rfl⟩
  have hκ0 (i) {x : V} (hx : x ≠ 0) : κ i x = ‖x‖ • coord ⟨_, hu i hx⟩ :=
    congrArg (‖x‖ • ·) (hq _)
  have hκ1 (i) {x : V} (hx : ‖x‖ = 1) : κ i x = coord ⟨g i x, hS i x hx⟩ := by
    simp only [κ, hx, inv_one, one_smul]
    exact hq _
  have hκt (i) {x : V} (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
      κ i (t • x) = t • coord ⟨g i x, hS i x hx⟩ := by
    have h1 : ‖t • x‖ = t := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ht]
    rcases ht.eq_or_lt with rfl | ht
    · simp [κ]
    · simp only [κ, h1, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      exact congrArg (t • ·) (hq _)
  have hκs (i) (x : V) : (∀ a, 0 ≤ κ i x a) ∧ ∑ a, κ i x a = ‖x‖ := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [κ]
    · simp only [hκ0 i hx, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hcmem _).2, mul_one,
        and_true]
      exact fun a => mul_nonneg (norm_nonneg x) ((hcmem _).1 a)
  have hinl (y : Y) (p : Fin m × closedBall (0 : V) 1) : π (Sum.inl y) = π (Sum.inr p) ↔
      ψ (Sum.inl y) = ψ (Sum.inr p) := by
    constructor <;> intro h
    · have hpY : g p.1 p.2 ∈ Y := mem_of_eq_of_mem (Eq.symm h) y.2
      have h1 : ‖(p.2 : V)‖ = 1 := (mem_closedBall_zero_iff.1 p.2.2).antisymm <| not_lt.1 fun hlt =>
        hY.superset (mem_iUnion.2 ⟨p.1, p.2, mem_ball_zero_iff.2 hlt, rfl⟩) hpY
      change Fin.append (coord y) 0 = Fin.append (κ p.1 p.2) (Pi.single p.1 (1 - ‖(p.2 : V)‖))
      rw [hκ1 _ h1, h1, sub_self, Pi.single_zero]
      exact congrArg (fun y => Fin.append (coord y) 0) (Subtype.ext h)
    · have h1 := congrFun h (Fin.natAdd _ p.1)
      have h2 : ‖(p.2 : V)‖ = 1 := by
        simp only [ψ, Sum.elim_inl, Sum.elim_inr, Fin.append_right, Pi.zero_apply,
          Pi.single_eq_same] at h1
        linarith
      refine congrArg Subtype.val (a₂ := ⟨_, hS p.1 _ h2⟩) (hcinj (funext fun a => ?_))
      have h3 := congrFun h (Fin.castAdd _ a)
      simpa only [ψ, Sum.elim_inl, Sum.elim_inr, Fin.append_left, hκ1 _ h2] using h3
  have hinr (p p' : Fin m × closedBall (0 : V) 1) : π (Sum.inr p) = π (Sum.inr p') ↔
      ψ (Sum.inr p) = ψ (Sum.inr p') := by
    obtain ⟨i, x, hx⟩ := p
    obtain ⟨j, y, hy⟩ := p'
    constructor <;> intro h
    · change g i x = g j y at h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) (mem_image_of_mem _ hx) (h ▸ mem_image_of_mem _ hy)
      obtain rfl := (hg i).injective h
      rfl
    · change g i x = g j y
      have h1 (k) : (Pi.single i (1 - ‖x‖) : Fin m → ℝ) k =
          (Pi.single j (1 - ‖y‖) : Fin m → ℝ) k := by
        simpa only [ψ, Sum.elim_inr, Fin.append_right] using congrFun h (Fin.natAdd _ k)
      have h2 : κ i x = κ j y := funext fun a => by
        simpa only [ψ, Sum.elim_inr, Fin.append_left] using congrFun h (Fin.castAdd _ a)
      have h3 : ‖x‖ = ‖y‖ := by rw [← (hκs i x).2, ← (hκs j y).2, h2]
      rcases eq_or_ne x 0 with rfl | hx0
      · obtain rfl : y = 0 := norm_eq_zero.1 (h3.symm.trans norm_zero)
        refine congrArg (g · 0) (by_contra fun hij => ?_)
        have := h1 i
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
        simp at this
      · have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (h3 ▸ norm_ne_zero_iff.2 hx0)
        have h4 : coord ⟨_, hu i hx0⟩ = coord ⟨_, hu j hy0⟩ := by
          refine smul_right_injective _ (norm_ne_zero_iff.2 hx0) ?_
          change ‖x‖ • coord _ = ‖x‖ • coord _
          rw [← hκ0 i hx0, h2, hκ0 j hy0, h3]
        have h5 : g i (‖x‖⁻¹ • x) = g j (‖y‖⁻¹ • y) := congrArg Subtype.val (hcinj h4)
        by_cases hij : i = j
        · subst hij
          rw [h3] at h5
          exact congrArg (g i) (smul_right_injective V (inv_ne_zero (norm_ne_zero_iff.2 hy0))
            ((hg i).injective h5))
        · have h6 := h1 i
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_eq_zero] at h6
          rwa [← h3, ← h6, inv_one, one_smul, one_smul] at h5
  have hfib (z z') : π z = π z' ↔ ψ z = ψ z' := by
    rcases z with y | p <;> rcases z' with y' | p'
    · refine ⟨fun h => congrArg (fun y => Fin.append (coord y) 0) (Subtype.ext h), fun h => ?_⟩
      refine congrArg Subtype.val (hcinj (funext fun a => ?_))
      simpa only [ψ, Sum.elim_inl, Fin.append_left] using congrFun h (Fin.castAdd _ a)
    · exact hinl y p'
    · exact eq_comm.trans ((hinl y' p).trans eq_comm)
    · exact hinr p p'
  have : CompactSpace Y := isCompact_iff_compactSpace.1 (isOpen_compl_iff.1 (hY ▸
    isOpen_iUnion fun i => (hg i).isOpenMap _ isOpen_ball)).isCompact
  let φ : X → Fin (T₀.numVertices + m) → ℝ := ψ ∘ surjInv hπs
  have hφπ (z) : φ (π z) = ψ z := (hfib _ _).1 (surjInv_eq hπs _)
  have hφ : Continuous φ := (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff.2
    (hψ.congr fun z => (hφπ z).symm)
  have hφi : Injective φ := fun x x' h => by
    rw [← surjInv_eq hπs x, ← surjInv_eq hπs x']
    exact (hfib _ _).2 h
  have hmem (x) : φ x ∈ stdSimplex ℝ (Fin (T₀.numVertices + m)) := by
    obtain ⟨y | ⟨i, x, hx⟩, rfl⟩ := hπs x <;> rw [hφπ] <;> constructor
    · refine fun v => Fin.addCases (fun a => ?_) (fun j => ?_) v
      · simpa only [ψ, Sum.elim_inl, Fin.append_left] using (hcmem y).1 a
      · simp [ψ]
    · simpa [ψ, Fin.sum_univ_add] using (hcmem y).2
    · refine fun v => Fin.addCases (fun a => ?_) (fun j => ?_) v
      · simpa only [ψ, Sum.elim_inr, Fin.append_left] using (hκs i x).1 a
      · rcases eq_or_ne j i with rfl | hji
        · simpa [ψ] using hx
        · simp [ψ, hji]
    · simp [ψ, Fin.sum_univ_add, (hκs i x).2]
  have hface (x) : ∀ y ∈ stdSimplex ℝ (Fin (T₀.numVertices + m)), (∀ i, φ x i = 0 → y i = 0) →
      y ∈ range φ := by
    intro y hy h
    obtain ⟨z, rfl⟩ := hπs x
    rw [hφπ] at h
    have hsum := hy.2
    rw [Fin.sum_univ_add] at hsum
    rcases z with z | ⟨i, x, hx⟩
    · have h0 (j) : y (Fin.natAdd _ j) = 0 := h _ (by simp [ψ])
      obtain ⟨z', hz'⟩ := hcface z (z := fun a => y (Fin.castAdd m a))
        ⟨fun a => hy.1 _, by simpa [h0] using hsum⟩ fun a ha => h _ (by simpa [ψ] using ha)
      refine ⟨π (Sum.inl z'), (hφπ _).trans (funext fun v => ?_)⟩
      refine Fin.addCases (fun a => ?_) (fun j => ?_) v
      · simpa [ψ] using congrFun hz' a
      · simp [ψ, h0]
    · have h0 (j) (hj : j ≠ i) : y (Fin.natAdd _ j) = 0 := h _ (by simp [ψ, hj])
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => h0 j hj] at hsum
      set r := ∑ a, y (Fin.castAdd m a)
      have hr : 0 ≤ r := Finset.sum_nonneg fun a _ => hy.1 _
      have hr1 : r ≤ 1 := by linarith [hy.1 (Fin.natAdd _ i)]
      have hκy {a} (ha : κ i x a = 0) : y (Fin.castAdd m a) = 0 := h _ (by simpa [ψ] using ha)
      obtain ⟨w, hw, hwy⟩ : ∃ w : V, ‖w‖ ≤ 1 ∧ ‖w‖ = r ∧ ∀ a, κ i w a = y (Fin.castAdd m a) := by
        rcases hr.eq_or_lt with hr | hr
        · refine ⟨0, by simp, by simpa using hr, fun a => ?_⟩
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun a _ => hy.1 _).1 hr.symm a (Finset.mem_univ a)]
          simp [κ]
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hr.ne' (Finset.sum_eq_zero fun a _ => hκy (by simp [κ]))
        have hsub {a} (ha : coord ⟨_, hu i hx0⟩ a = 0) : r⁻¹ * y (Fin.castAdd m a) = 0 := by
          rw [hκy (by rw [hκ0 i hx0, Pi.smul_apply, ha, smul_zero]), mul_zero]
        obtain ⟨y', hy'⟩ := hcface ⟨_, hu i hx0⟩ (z := fun a => r⁻¹ * y (Fin.castAdd m a))
          ⟨fun a => mul_nonneg (inv_nonneg.2 hr.le) (hy.1 _), by
            rw [← Finset.mul_sum, inv_mul_cancel₀ hr.ne']⟩ fun a => hsub
        obtain ⟨w, hw, hwy⟩ := hT₀ i ⟨_, hu i hx0⟩ y' (fun a ha => (congrFun hy' a).trans
          (hsub ha)) (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hx0)))
        have hw1 := mem_sphere_zero_iff_norm.1 hw
        have hrw : ‖r • w‖ = r := by rw [norm_smul, hw1, mul_one, Real.norm_of_nonneg hr.le]
        refine ⟨r • w, hrw.trans_le hr1, hrw, fun a => ?_⟩
        rw [hκt i hw1 hr.le, show (⟨g i w, hS i w hw1⟩ : Y) = y' from Subtype.ext hwy, hy',
          Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
      refine ⟨π (Sum.inr (i, ⟨w, mem_closedBall_zero_iff.2 hw⟩)),
        (hφπ _).trans (funext fun v => ?_)⟩
      refine Fin.addCases (fun a => ?_) (fun j => ?_) v
      · simpa [ψ] using hwy.2 a
      · rcases eq_or_ne j i with rfl | hji
        · simp only [ψ, Sum.elim_inr, Fin.append_right, Pi.single_eq_same, hwy.1]
          linarith
        · simp [ψ, hji, h0 j hji]
  have hvertex (i) : ∃ x, φ x i ≠ 0 := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · have ha : (Pi.single a 1 : Fin T₀.numVertices → ℝ) ∈ T₀.complex.stdRealization :=
        mem_iUnion₂.2 ⟨{a}, T₀.singleton_mem a, single_mem_stdSimplex ℝ a, fun b hb =>
          Pi.single_eq_of_ne (fun h => hb (Finset.mem_singleton.2 h)) _⟩
      refine ⟨π (Sum.inl (T₀.toHomeomorph ⟨_, ha⟩)), ?_⟩
      rw [hφπ]
      simp only [ψ, Sum.elim_inl, Fin.append_left, coord, Homeomorph.symm_apply_apply,
        Pi.single_eq_same]
      exact one_ne_zero
    · refine ⟨π (Sum.inr (j, ⟨0, mem_closedBall_self zero_le_one⟩)), ?_⟩
      rw [hφπ]
      simp [ψ]
  obtain ⟨K, e, he⟩ := exists_of_coordinates hφ hφi hmem hface hvertex
  have hne (a) (j : Fin m) : Fin.castAdd m a ≠ Fin.natAdd T₀.numVertices j := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  refine ⟨ofHomeomorph K e, Fin.castAddEmb m, Fin.natAddEmb T₀.numVertices, hne, fun y => ?_,
    fun i x hx => ?_⟩
  · refine (he _).trans ((hφπ (Sum.inl y)).trans (funext fun v => ?_))
    refine Fin.addCases (fun a => ?_) (fun j => ?_) v
    · exact (Fin.append_left _ _ a).trans ((Fin.castAddEmb m).injective.extend_apply _ _ a).symm
    · rw [extend_apply' (f := Fin.castAddEmb m) _ _ _ fun ⟨a, ha⟩ => hne a j ha]
      simp [ψ]
  · refine (he _).trans ((hφπ (Sum.inr (i, ⟨x, mem_closedBall_zero_iff.2 hx⟩))).trans ?_)
    have h1 : ‖x‖ • ((ofHomeomorph K e).toHomeomorph.symm (g i (‖x‖⁻¹ • x))).1 =
        Fin.append (κ i x) 0 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · refine funext fun v => Fin.addCases (fun a => ?_) (fun j => ?_) v <;> simp [κ]
      · rw [hκ0 i hx0]
        refine (congrArg (‖x‖ • ·) ((he _).trans (hφπ (Sum.inl ⟨_, hu i hx0⟩)))).trans ?_
        refine funext fun v => Fin.addCases (fun a => ?_) (fun j => ?_) v <;> simp [ψ]
    rw [h1]
    refine funext fun v => Fin.addCases (fun a => ?_) (fun j => ?_) v
    · simp [ψ, Pi.single_eq_of_ne (hne a i)]
    · rcases eq_or_ne j i with rfl | hji
      · simp [ψ]
      · have := (Fin.natAdd_injective m T₀.numVertices).ne hji
        simp [ψ, *]

end TriangulationB
