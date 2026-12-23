import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.Topology.MeagreReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countable sets of points as fields

The countable sets of points in the interior of the manifolds of dimension `1` form a system of
fields.  Such a field splits along a level of a function if no point lies on this level, so the
exceptions can be any countable set of levels.

## Main definitions

* `PLBlob.pointSets`: the countable sets of points.

## Main results

* `PLBlob.exists_restricts_iff_notMem`: the levels of the interval along which a field splits.
-/

open Set Function MeasureTheory Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A countable set of points in a manifold of positive dimension has a dense complement. -/
theorem dense_compl_of_countable {X : Manifold (k + 1)} {P : Set X} (hP : P.Countable) :
    Dense Pᶜ := by
  refine fun x => mem_closure_iff_nhds.2 fun N hN => ?_
  by_contra h
  obtain ⟨B, hB, -, ⟨φ⟩⟩ := (X.isLocallyCube x x.2).exists_subset x.2
    (mem_nhds_subtype_iff_nhdsWithin.1 hN)
  have hBP (b : B) : (⟨b, (hB b.2).1⟩ : X) ∈ P := by
    obtain ⟨y, hy, hyb⟩ := (hB b.2).2
    rw [← show y = ⟨b, (hB b.2).1⟩ from Subtype.ext hyb]
    exact by_contra fun hyP => h ⟨y, hy, hyP⟩
  have := hP.to_subtype
  have hBc : Countable B := Injective.countable (f := fun b => (⟨_, hBP b⟩ : P)) fun b c hbc =>
    Subtype.ext congr($(hbc).1.1)
  have h0 := (countable_coe_iff.1 (φ.symm.toHomeomorph.injective.countable)).measure_zero volume
  rw [cube, Real.volume_Icc_pi] at h0
  simp at h0

theorem finite_of_dim_zero (X : Manifold 0) : Finite X := by
  have : DiscreteTopology X := discreteTopology_iff_singleton_mem_nhds.2 fun x => by
    obtain ⟨B, -, hB, ⟨φ⟩⟩ := X.isLocallyCube x x.2
    have hxB : x.1 ∈ B := mem_of_mem_nhdsWithin x.2 hB
    refine mem_nhds_subtype_iff_nhdsWithin.2 (Filter.mem_of_superset hB fun b hb => ⟨x, rfl, ?_⟩)
    exact congrArg Subtype.val
      (φ.toHomeomorph.injective (Subsingleton.elim _ _) : (⟨x, hxB⟩ : B) = ⟨b, hb⟩)
  exact finite_of_compact_of_discrete

/-- A countable set of points in the interior of a manifold of dimension `1`; on a manifold of
dimension `0` it is empty. -/
abbrev PointSet (X : Manifold k) : Type :=
  {P : Set X // P.Countable ∧ Disjoint P X.rim ∧ k ≤ 1 ∧ (k < 1 → P = ∅)}

/-- The set without points. -/
def noPointSet (X : Manifold k) (hk : k ≤ 1) : PointSet X :=
  ⟨∅, by simp, by simp, hk, fun _ => rfl⟩

theorem PointSet.preimage_incl {X : Manifold (k + 1)} (x : PointSet X) : X.incl ⁻¹' x.1 = ∅ :=
  eq_empty_of_forall_notMem fun p hp => Set.disjoint_left.1 x.2.2.1 hp (mem_range_self p)

/-- The points of `x` are pulled back along `f`. -/
def PointSet.pull {X Y : Manifold k} (x : PointSet X) (f : Y → X) (hf : InjOn f (f ⁻¹' x.1))
    (h : ∀ p ∈ Y.rim, f p ∉ x.1) : PointSet Y :=
  ⟨f ⁻¹' x.1, x.2.1.preimage_of_injOn hf, Set.disjoint_left.2 fun p hp hr => h p hr hp, x.2.2.2.1,
    fun hk => by rw [x.2.2.2.2 hk, preimage_empty]⟩

/-- A set of points splits along the levels of a function on which no point lies. -/
theorem PointSet.exists_eq_preimage {X L : Manifold k} (x : PointSet X) {h : X → ℝ}
    (hh : Continuous h) {t : ℝ} (ht : t ∉ h '' x.1) {i : L → X} (hi : Continuous i)
    (hinj : Injective i) (hr : range i = {p | h p ≤ t}) : ∃ y : PointSet L, y.1 = i ⁻¹' x.1 := by
  refine ⟨x.pull i hinj.injOn fun l hlr hl => ?_, rfl⟩
  have hlt : h (i l) < t := lt_of_le_of_ne (hr ▸ mem_range_self l : i l ∈ {p | h p ≤ t})
    fun h' => ht ⟨i l, hl, h'⟩
  refine Set.disjoint_left.1 x.2.2.1 hl ((Manifold.mem_rim_iff hi hinj ?_).2 hlr)
  rw [hr]
  filter_upwards [(isOpen_lt hh continuous_const).mem_nhds hlt] with p hp using le_of_lt hp

/-- A set of points is moved off the seam of a gluing by a small isotopy. -/
theorem PointSet.exists_isIsotopicToId {X W : Manifold (k + 1)} (g : Gluing X W) (w : PointSet W)
    {ε : ℝ} (hε : 0 < ε) : ∃ e : W.Homeo W, IsIsotopicToId e ∧ (∀ p, dist (e p) p < ε) ∧
      ∃ x : PointSet X, x.1 = (e ∘ g.proj) ⁻¹' w.1 := by
  obtain rfl : k = 0 := by
    have := w.2.2.2.1
    omega
  have := finite_of_dim_zero X.boundary
  obtain ⟨e, he, hed, heA⟩ := exists_isIsotopicToId_avoid (dense_compl_of_countable w.2.1)
    (((finite_range X.incl).image g.proj).sdiff (t := range W.incl)) disjoint_sdiff_left hε
  have hX (p : X) (hp : p ∈ range X.incl) : e (g.proj p) ∉ w.1 := by
    by_cases h : g.proj p ∈ range W.incl
    · rw [he.apply_of_mem_rim h]
      exact fun h' => Set.disjoint_left.1 w.2.2.1 h' h
    · exact heA _ ⟨⟨p, hp, rfl⟩, h⟩
  exact ⟨e, he, hed, w.pull _ (fun p hp q _ hpq => g.eq_of_proj_eq (fun hr => hX p hr hp)
    (EquivLike.injective e hpq)) hX, rfl⟩

/-- **Sets of points**: a field on a manifold of dimension `1` is a countable set of points in the
interior.  It splits along a cut if no point lies on the cut. -/
def pointSets : SystemOfFields 1 where
  Field := PointSet
  Restricts f x z := z.1 = f ⁻¹' x.1
  isEmpty_field X h := ⟨fun x => h.not_ge x.2.2.2.1⟩
  nonempty_field X h _ := ⟨noPointSet X h⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (h.trans h'.symm)
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : z.1 = f ⁻¹' x.1) (h' : w.1 = g ⁻¹' z.1) :=
    show w.1 = (f ∘ g) ⁻¹' x.1 by rw [h', h, preimage_comp]
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : z.1 = f ⁻¹' x.1) (h' : w.1 = (f ∘ g) ⁻¹' x.1) :=
    show w.1 = g ⁻¹' z.1 by rw [h', h, preimage_comp]
  restricts_of_range_eq {_ _ _ _ f g x x' z w} _ h hx hx' hz := by
    refine Set.ext fun p => (Set.ext_iff.1 hz p).trans ?_
    obtain ⟨q, hq⟩ := h.subset (mem_range_self p)
    rw [mem_preimage, mem_preimage, ← hq]
    exact (Set.ext_iff.1 hx q).symm.trans (Set.ext_iff.1 hx' q)
  exists_restricts_homeo e x := ⟨x.pull e (EquivLike.injective e).injOn
    fun p hr h => Set.disjoint_left.1 x.2.2.1 h ((Manifold.mem_rim_homeo e).2 hr), rfl⟩
  exists_restricts_boundary x := ⟨noPointSet _ ((Nat.le_succ _).trans x.2.2.2.1),
    x.preimage_incl.symm⟩
  exists_restricts_summand h z := ⟨z.pull _ h.injective_left.injOn
    fun p hr h' => Set.disjoint_left.1 z.2.2.1 h' (h.mem_rim_left.2 hr), rfl⟩
  exists_sum {k X Y Z i j} h x y := by
    have hij (p q) : i p ≠ j q := fun hpq =>
      Set.disjoint_left.1 h.isCompl_range.disjoint ⟨p, rfl⟩ ⟨q, hpq.symm⟩
    refine ⟨⟨i '' x.1 ∪ j '' y.1, (x.2.1.image i).union (y.2.1.image j), ?_, x.2.2.2.1, fun hk => by
      rw [x.2.2.2.2 hk, y.2.2.2.2 hk]; simp⟩, ?_, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hr
      · exact Set.disjoint_left.1 x.2.2.1 hq (h.mem_rim_left.1 hr)
      · exact Set.disjoint_left.1 y.2.2.1 hq ((PLTopology.IsSum.symm h).mem_rim_left.1 hr)
    · ext p
      simp [h.injective_left.mem_set_image, fun q => (hij p q).symm]
    · ext q
      simp [h.injective_right.mem_set_image, fun p => hij p q]
  restricts_sum {_ _ _ _ _ _ i j f w x y z} h (hx : x.1 = i ⁻¹' z.1) (hy : y.1 = j ⁻¹' z.1)
      (hfx : x.1 = (f ∘ i) ⁻¹' w.1) (hfy : y.1 = (f ∘ j) ⁻¹' w.1) := by
    ext p
    rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Set.ext_iff.1 (hx.symm.trans hfx) q
    · exact Set.ext_iff.1 (hy.symm.trans hfy) q
  existsUnique_glue {k X W} g x _ _ _ := by
    have hx (p : X) (hp : p ∈ x.1) : p ∉ range X.incl := Set.disjoint_left.1 x.2.2.1 hp
    refine existsUnique_of_exists_of_unique ⟨⟨g.proj '' x.1, x.2.1.image _, ?_, x.2.2.2.1,
      fun hk => by rw [x.2.2.2.2 hk, image_empty]⟩, ?_⟩ fun w w' hw hw' =>
        Subtype.ext (g.proj_surjective.preimage_injective (hw.symm.trans hw'))
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ hr
      exact hx p hp (g.mem_range_incl_of_proj hr)
    · refine (subset_preimage_image _ _).antisymm ?_
      rintro p ⟨q, hq, hqp⟩
      exact g.eq_of_proj_eq (hx q hq) hqp ▸ hq
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.preimage_injective (hw.symm.trans hv)
  restricts_boundary_glue g w w' _ _ _ _ _ _ _ _ hc :=
    hc.trans (w.preimage_incl.trans w'.preimage_incl.symm)
  exists_restricts_seam g w x h := ⟨noPointSet g.seam ((Nat.le_succ _).trans x.2.2.2.1), by
    rw [preimage_comp, x.preimage_incl]; rfl⟩
  exists_productField {k _ E π _} hk _ _ _ _ y :=
    ⟨noPointSet E hk, show ∅ = π ⁻¹' y.1 by rw [y.2.2.2.2 hk, preimage_empty]⟩
  exists_splitting_near g w ε hε := by
    obtain ⟨e, -, hed, x, hx⟩ := w.exists_isIsotopicToId g hε
    exact ⟨e, x, hed, hx⟩
  exists_isMeagre_restricts_sublevel h hh x := ⟨h '' x.1, (x.2.1.image h).isMeagre,
    fun t ht L i hi hinj hr => x.exists_eq_preimage hh.1 ht hi.continuous hinj hr⟩
  exists_eqvGen_glue {k X W} g w _ _ _ _ _ _ := by
    obtain ⟨e, hei, -, x, hx⟩ := w.exists_isIsotopicToId g one_pos
    refine ⟨w.pull e (EquivLike.injective e).injOn fun p hr h =>
      Set.disjoint_left.1 w.2.2.1 h ((Manifold.mem_rim_homeo e).2 hr), x, hx,
        .symm _ _ (.rel _ _ (.inl ⟨e, hei, rfl⟩))⟩

theorem mem_rim_cubeManifold_one {p : cubeManifold 1} :
    p ∈ (cubeManifold 1).rim ↔ p.1 0 = 0 ∨ p.1 0 = 1 := by
  refine Manifold.mem_range_incl_iff.trans ((mem_boundarySet_iff _).symm.trans
    ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) p.2).trans ?_))
  simp

/-- **The levels of the interval along which a field splits.**  For every countable set `C` of
numbers between `0` and `1` there is a field on the interval that splits along a level if and only
if the level is not in `C`. -/
theorem exists_restricts_iff_notMem {C : Set ℝ} (hC : C.Countable)
    (hC₀ : C ⊆ Ioo 0 1) : ∃ x : pointSets.Field (cubeManifold 1), ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ (L : Manifold 1) (i : L → cubeManifold 1), IsPL i → Injective i →
        range i = {p | p.1 0 ≤ t} → ∃ y, pointSets.Restricts i x y) ↔ t ∉ C := by
  have hc : Continuous fun p : cubeManifold 1 => p.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hinj : Injective fun p : cubeManifold 1 => p.1 0 := fun p q hpq =>
    Subtype.ext (funext fun i => by rwa [Subsingleton.elim i 0])
  refine ⟨⟨(fun p : cubeManifold 1 => p.1 0) ⁻¹' C, hC.preimage hinj,
    Set.disjoint_left.2 fun p hp hr => ?_, le_rfl, fun h => (lt_irrefl _ h).elim⟩,
      fun t ht => ⟨fun h htC => ?_, fun htC L i hi hi' hr => ?_⟩⟩
  · rcases mem_rim_cubeManifold_one.1 hr with h | h
    exacts [(hC₀ hp).1.ne' h, (hC₀ hp).2.ne h]
  · let i (p : cubeManifold 1) : cubeManifold 1 := ⟨t • p.1, fun j => mul_nonneg ht.1.le (p.2.1 j),
      fun j => mul_le_one₀ ht.2.le (p.2.1 j) (p.2.2 j)⟩
    have hi : IsPL i := isPL_of_affine (by fun_prop) (t • LinearMap.id).toAffineMap fun p => rfl
    obtain ⟨y, hy⟩ := h _ i hi (fun p q hpq => Subtype.ext (smul_right_injective _ ht.1.ne'
      (congrArg Subtype.val hpq))) (by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          exact mul_le_of_le_one_right ht.1.le (q.2.2 0)
        · intro hp
          refine ⟨⟨t⁻¹ • p.1, fun j => mul_nonneg (inv_nonneg.2 ht.1.le) (p.2.1 j), fun j => ?_⟩,
            Subtype.ext (smul_inv_smul₀ ht.1.ne' _)⟩
          rw [Subsingleton.elim j 0]
          exact (inv_mul_le_one₀ ht.1).2 hp)
    have h1 : (⟨1, zero_le_one, le_rfl⟩ : cubeManifold 1) ∈ y.1 := by
      rw [hy]
      change t * 1 ∈ C
      rwa [mul_one]
    exact Set.disjoint_left.1 y.2.2.1 h1 (mem_rim_cubeManifold_one.2 (.inr rfl))
  · refine PointSet.exists_eq_preimage _ hc (fun ⟨p, hp, hpt⟩ => htC ?_) hi.continuous hi' hr
    exact hpt ▸ hp

end PLBlob
