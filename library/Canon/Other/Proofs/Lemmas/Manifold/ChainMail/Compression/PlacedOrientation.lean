import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereData
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum

/-!
# The orientations of a placement and of the middle layer upside down

Below height `2/3` a placement carries the orientation of the triangulated manifold to that of the
sphere, as it does on the cells of the tetrahedra. Turned upside down about the height `1/2`, the
middle layer is carried with the opposite one: about a point of a ring of an edge this exchanges
the two sides of the real axis of the tube.

## Main definitions

* `Canon.ChainMail.IsOrientedCellChart`: a cell chart oriented as the placement is.

## Main results

* `Canon.ChainMail.at_iff_of_isPreconnected`
* `Canon.ChainMail.IsOrientedCellChart.sphereMap_preserving`
* `Canon.ChainMail.IsOrientedCellChart.middleMap_reversing`
* `Canon.ChainMail.CellDiscs.isOrientedCellChart`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Along a preconnected subset of an open set where a map is continuous and injective, preserving
orientation at a point does not change. -/
theorem at_iff_of_isPreconnected {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) 1 M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) 1 N]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {f : M → N} {U K : Set M}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) (hK : IsPreconnected K) (hKU : K ⊆ U)
    {x y : M} (hx : x ∈ K) (hy : y ∈ K) :
    IsTopologicallyOrientationPreservingAt o o' f x ↔
      IsTopologicallyOrientationPreservingAt o o' f y := by
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK
  have hlc : IsLocallyConstant fun z : K => IsTopologicallyOrientationPreservingAt o o' f z.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      (continuous_subtype_val.tendsto z).eventually
        ((IsTopologicallyOrientationPreservingAt.eventually_iff (o := o) (o' := o') hU hf hi
          (hKU z.2)).mono fun w hw => propext hw)
  exact Iff.of_eq (hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)

/-- The list of a point of the ring of the edge of the two largest coordinates. -/
theorem ringPoint_mem_chamber : (![3 / 8, 3 / 8, 1 / 8, 1 / 8] : Fin 4 → ℝ) ∈ chamber := by
  simp [chamber]; norm_num

/-- The list of the point of height `9/20` with least coordinate zero and no lead. -/
theorem bandPoint_mem_chamber : (![49 / 120, 49 / 120, 11 / 60, 0] : Fin 4 → ℝ) ∈ chamber := by
  simp [chamber]; norm_num

/-- The height is linear in the lists. -/
theorem isLinearMap_chamberHeight :
    IsLinearMap ℝ fun c : Fin 4 → ℝ => c 0 + c 1 - 2 * c 2 :=
  ⟨fun u v => by simp; ring, fun r u => by simp; ring⟩

/-- The lead is linear in the lists. -/
theorem isLinearMap_chamberLead : IsLinearMap ℝ fun c : Fin 4 → ℝ => c 0 - c 1 :=
  ⟨fun u v => by simp; ring, fun r u => by simp; ring⟩

/-- A point off the cells of the vertices lies in a convex set of lists off them which holds all
lists of height under `1/2` and no lead. -/
theorem exists_convex_off_vertexCells {a : Fin 4 → ℝ}
    (ha : ¬(1 / 2 ≤ a 0 + a 1 - 2 * a 2 ∧ a 1 + 1 / 4 ≤ a 0)) :
    ∃ Q : Set (Fin 4 → ℝ), Convex ℝ Q ∧ a ∈ Q ∧
      (∀ c ∈ Q, ¬(1 / 2 ≤ c 0 + c 1 - 2 * c 2 ∧ c 1 + 1 / 4 ≤ c 0)) ∧
      ∀ c : Fin 4 → ℝ, c 0 + c 1 - 2 * c 2 < 1 / 2 → c 0 = c 1 → c ∈ Q := by
  rcases lt_or_ge (a 0 + a 1 - 2 * a 2) (1 / 2) with h | h
  · exact ⟨_, convex_halfSpace_lt isLinearMap_chamberHeight _, h,
      fun c hc hcc => hcc.1.not_gt hc, fun c hc _ => hc⟩
  · refine ⟨_, convex_halfSpace_lt isLinearMap_chamberLead (1 / 4),
      show a 0 - a 1 < 1 / 4 by have := not_and.1 ha h; linarith, fun c hc hcc => ?_,
      fun c _ hc => show c 0 - c 1 < 1 / 4 by rw [hc, sub_self]; norm_num⟩
    have : c 0 - c 1 < 1 / 4 := hc
    linarith [hcc.2]

section General

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The cell of a tetrahedron is a disc, so preconnected. -/
theorem isPreconnected_tetCell (t : T.Simplex 3) : IsPreconnected (tetCell T t) := by
  obtain ⟨d, hd, hcell, -⟩ := exists_tetDisc t
  rw [← hcell]
  exact ((convex_closedBall (0 : E) 1).isPreconnected).image d hd.continuous.continuousOn

/-- A convex part of a chamber is preconnected in the space. -/
theorem isPreconnected_image_chamberMap (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4))
    {Q : Set (Fin 4 → ℝ)} (hQ : Convex ℝ Q) :
    IsPreconnected (chamberMap t σ '' (Subtype.val ⁻¹' Q)) := by
  refine (IsPreconnected.image ?_ _ (map_continuous _).continuousOn)
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact (convex_chamber.inter hQ).isPreconnected

/-- The point of a chamber on the ring of an edge. -/
theorem exists_mem_edgeRing (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4)) :
    ∃ e, chamberMap t σ ⟨_, ringPoint_mem_chamber⟩ ∈ edgeRing T e := by
  have hne : t (σ 0) ≠ t (σ 1) := fun e => by simpa using σ.injective (t.injective e)
  have hf : ({t (σ 0), t (σ 1)} : Finset V) ∈ T.faces :=
    (T.isRelLowerSet_faces t.2.2).2 (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.insert_nonempty _ _)
  obtain ⟨e, he⟩ := T.toOrderedSimplicialComplex.exists_simplex (n := 1) hf (Finset.card_pair hne)
  have hm : ∀ i, e i = t (σ 0) ∨ e i = t (σ 1) := fun i => by
    have : e i ∈ e.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa [he] using this
  have hv : ∀ i, (chamberMap t σ ⟨_, ringPoint_mem_chamber⟩).1 (e i) = 3 / 8 := fun i => by
    rcases hm i with h | h <;> simp [h]
  have hout : ∀ u, u ≠ e 0 → u ≠ e 1 → u ≠ t (σ 0) ∧ u ≠ t (σ 1) := fun u h0 h1 => by
    have hne' : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
    rcases hm 0 with a | a <;> rcases hm 1 with b | b <;> rw [a, b] at hne' <;>
      rw [a] at h0 <;> rw [b] at h1
    all_goals first | exact absurd rfl hne' | exact ⟨h0, h1⟩ | exact ⟨h1, h0⟩
  refine ⟨e, (hv 0).trans (hv 1).symm, fun u h0 h1 => ?_, t (σ 2), ?_, ?_, ?_⟩
  · obtain ⟨h0', h1'⟩ := hout u h0 h1
    rw [hv]
    rcases chamberMap_apply_cases (t := t) (σ := σ) (a := ⟨_, ringPoint_mem_chamber⟩) u
      with ⟨i, rfl⟩ | h
    · rw [chamberMap_apply]
      fin_cases i
      · exact absurd rfl h0'
      · exact absurd rfl h1'
      all_goals simp; norm_num
    · rw [h]; norm_num
  · intro h
    rcases hm 0 with a | a <;> simpa using σ.injective (t.injective (h.trans a))
  · intro h
    rcases hm 1 with a | a <;> simpa using σ.injective (t.injective (h.trans a))
  · rw [hv, chamberMap_apply]
    show (1 / 8 : ℝ) + 1 / 4 = 3 / 8
    norm_num

/-- The middle layer is turned upside down about the height `1/2`. -/
theorem height_levelShift_middle {x : Space T} (h₀ : 2 / 5 ≤ height x) (h₁ : height x ≤ 3 / 5) :
    height (levelShift (fun h => 1 - h) x) = 1 - height x :=
  height_levelShift (φ := fun h => 1 - h) (by linarith) (by linarith) (by linarith) (by linarith)

variable {L : SpatialFramedLink} (P : Placement T L) [Nontrivial V]

/-- The middle layer upside down is continuous between the heights `2/5` and `3/5`. -/
theorem continuousOn_middleMap_band :
    ContinuousOn (middleMap P) {x | 2 / 5 < height x ∧ height x < 3 / 5} := by
  refine (continuousOn_sphereMap.comp (continuousOn_levelShift (a := 2 / 5) (b := 3 / 5)
    (by norm_num) (by norm_num) (φ := fun h => 1 - h) (continuousOn_const.sub continuousOn_id)
    fun h hh =>
      ⟨by linarith [hh.2], by linarith [hh.1]⟩) fun x hx => ?_).mono
      fun x hx => ⟨hx.1.le, hx.2.le⟩
  refine (mem_lowSet_iff_cutHeight (by norm_num) _).2 (le_of_eq_of_le
    (height_levelShift_middle hx.1 hx.2) ?_)
  linarith [hx.1]

/-- The middle layer upside down is injective between the heights `2/5` and `3/5`. -/
theorem injOn_middleMap_band :
    InjOn (middleMap P) {x | 2 / 5 < height x ∧ height x < 3 / 5} := by
  intro x hx y hy e
  have hlow : ∀ z : Space T, 2 / 5 < height z ∧ height z < 3 / 5 →
      levelShift (fun h => 1 - h) z ∈ lowSet T (2 / 3) := fun z hz =>
    mem_lowSet_of_height_lt le_rfl
      ((height_levelShift_middle hz.1.le hz.2.le).trans_lt (by linarith [hz.1]))
  have hback : ∀ z : Space T, 2 / 5 < height z ∧ height z < 3 / 5 →
      levelShift (fun h => 1 - h) (levelShift (fun h => 1 - h) z) = z := fun z hz =>
    levelShift_levelShift (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.2])
      (by linarith [hz.1]) (sub_sub_cancel 1 (height z))
  rw [← hback x hx, ← hback y hy, injOn_sphereMap (hlow x hx) (hlow y hy) e]

end General

variable {n : ℕ} [Nontrivial (Fin n)] {T : OrientedSingularManifold (Fin n)}
  {L : SpatialFramedLink} {P : Placement T L} {M : ClosedOrientedManifold 3}
  {h : Space T → M.carrier} {g : M.carrier → Space T}

/-- A chart off the cells with a left inverse through which a placement carries, at a point of
each cell of a tetrahedron, the orientation of the manifold to that of the sphere. -/
structure IsOrientedCellChart (P : Placement T L) (M : ClosedOrientedManifold 3)
    (h : Space T → M.carrier) (g : M.carrier → Space T) : Prop where
  cellChart : IsCellChart h
  leftInvOn : LeftInvOn g h (offCells T)
  preserving : ∀ t, ∃ x ∈ tetCell T t, IsTopologicallyOrientationPreservingAt M.orientation
    (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h x)

/-- About a point of the ring of an edge the tube is a chart of the sphere in whose first
coordinate the height lies above, at or below `1/2` as it is positive, zero or negative. -/
theorem exists_tubeChart (P : Placement T L) (e : T.Simplex 1) {x₀ : Space T}
    (hx₀ : x₀ ∈ edgeRing T e) :
    ∃ (K : OpenPartialHomeomorph E SphereThree) (o : ManifoldOrientation (𝓡 3) SphereThree),
      (o = ManifoldOrientation.sphere 3 ∨ o = -ManifoldOrientation.sphere 3) ∧
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) o K 0 ∧
      0 ∈ K.source ∧ K 0 = sphereMap P x₀ ∧
      ∀ v ∈ K.source, ∀ x ∈ lowSet T (2 / 3), sphereMap P x = K v →
        (height x ≤ 1 / 2 ↔ v 0 ≤ 0) ∧ (1 / 2 ≤ height x ↔ 0 ≤ v 0) := by
  have hlow : x₀ ∈ lowSet T (2 / 3) :=
    lowSet_mono (by norm_num) (edgeRing_subset_levelSet e hx₀).1
  set i := P.comp (Sum.inl e) with hi
  obtain ⟨s, hs⟩ : ∃ s, P.tube i (s, 0) = P.map ⟨_, hlow⟩ := by
    obtain ⟨s, hs⟩ := (P.range_curve (Sum.inl e)).symm.subset
      (mem_image_of_mem P.map (show (⟨_, hlow⟩ : lowSet T (2 / 3)) ∈
        {x | x.1 ∈ ring T (Sum.inl e)} from hx₀))
    exact ⟨s, (P.hasTubeFramings.1.core i s).trans hs⟩
  let A : E ≃L[ℝ] ℝ × ℂ :=
    ({ toFun := fun v => (v 1, ⟨v 2, v 0⟩)
       invFun := fun p => !₂[p.2.im, p.1, p.2.re]
       map_add' := fun u v => Prod.ext rfl (Complex.ext rfl rfl)
       map_smul' := fun r v => by
        refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
       left_inv := fun v => by ext j; fin_cases j <;> rfl
       right_inv := fun p => by simp } : E ≃ₗ[ℝ] ℝ × ℂ).toContinuousLinearEquiv
  let κ : E → E := fun v => P.tube i ((s, 0) + A v)
  have hκd : ∀ v, HasFDerivAt κ ((fderiv ℝ (P.tube i) ((s, 0) + A v)).comp (A : E →L[ℝ] ℝ × ℂ)) v :=
    fun v => ((P.hasTubeFramings.1.smooth i).differentiable (by simp) _).hasFDerivAt.comp v
      (A.hasFDerivAt.const_add _)
  have hκc : Continuous κ := (P.hasTubeFramings.1.smooth i).continuous.comp
    (continuous_const.add A.continuous)
  set W : Set E := {v | |v 1| < 1 / 2}
  have hWo : IsOpen W :=
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 3)).continuous) continuous_const
  have h0W : (0 : E) ∈ W := by show |(0 : E) 1| < 1 / 2; simp
  have hκi : InjOn κ W := fun u hu v hv e => by
    obtain ⟨-, hz, k, hk⟩ := P.hasTubeFramings.1.eq_imp i i _ _ e
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at hz hk
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) = v 1 - u 1 := by
        have : s + v 1 = s + u 1 + k := hk
        linarith
      have hu' := abs_lt.1 (show |u 1| < 1 / 2 from hu)
      have hv' := abs_lt.1 (show |v 1| < 1 / 2 from hv)
      have h2 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
      omega
    refine A.injective (Prod.ext ?_ hz)
    have : s + (A v).1 = s + (A u).1 + (k : ℝ) := hk
    rw [hk0, Int.cast_zero] at this
    linarith
  obtain ⟨o', hκo⟩ : ∃ o' : ManifoldOrientation (𝓡 3) SphereThree,
      (o' = ManifoldOrientation.sphere 3 ∨ o' = -ManifoldOrientation.sphere 3) ∧
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) o' (toSphereThree ∘ κ) 0 := by
    have hb : Bijective (differential (𝓡 3) (𝓡 3) κ 0) := by
      rw [show differential (𝓡 3) (𝓡 3) κ 0 = fderiv ℝ κ 0 from mfderiv_eq_fderiv, (hκd 0).fderiv]
      exact (P.hasTubeFramings.1.deriv_bijective i _).comp A.bijective
    have hts : ∀ x, IsTopologicallyOrientationPreservingAt (standardOrientation 3)
        (ManifoldOrientation.sphere 3) toSphereThree x := fun x =>
      (isTopologicallyOrientationPreserving_of_mdifferentiable
        (contMDiff_toSphereThree.mdifferentiable (by simp))
        preservesOrientationAt_toSphereThree).at x
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3)
      (o' := standardOrientation 3) hb with hp | hp
    · refine ⟨_, Or.inl rfl, (isTopologicallyOrientationPreservingAt_comp_iff hWo h0W
        hκc.continuousOn hκi isOpen_univ (mem_univ _) continuous_toSphereThree.continuousOn
        toSphereThree_injective.injOn ?_).2 (hts _)⟩
      exact isTopologicallyOrientationPreservingAt_of_preservesOrientation hWo h0W
        hκc.continuousOn hκi (hκd 0).differentiableAt.mdifferentiableAt hp
    · refine ⟨_, Or.inr rfl, (isTopologicallyOrientationPreservingAt_comp_iff hWo h0W
        hκc.continuousOn hκi isOpen_univ (mem_univ _) continuous_toSphereThree.continuousOn
        toSphereThree_injective.injOn ?_).2 (hts _).neg⟩
      exact isTopologicallyOrientationPreservingAt_of_preservesOrientation hWo h0W
        hκc.continuousOn hκi (hκd 0).differentiableAt.mdifferentiableAt hp
  obtain ⟨K, hKs, hKf⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun y : E => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y : SphereThree => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    hWo (continuous_toSphereThree.comp hκc).continuousOn (toSphereThree_injective.comp_injOn hκi)
  refine ⟨K, o', hκo.1, hKf ▸ hκo.2, hKs ▸ h0W, ?_, fun v hv x hx hxv => ?_⟩
  · rw [hKf, sphereMap_of_mem hlow, ← hs]
    simp [κ]
  · rw [sphereMap_of_mem hx, hKf] at hxv
    have hp : P.map ⟨x, hx⟩ = P.tube i ((s, 0) + A v) := toSphereThree_injective hxv
    have him : ((s, (0 : ℂ)) + A v).2.im = v 0 := by rw [Prod.snd_add, zero_add]; rfl
    have h1 := (mem_lowSet_iff_cutHeight (T := T) (by norm_num : (1 / 2 : ℝ) < 1) _).symm.trans
      (P.mem_lowSet_iff (Sum.inl e) _ _ hp)
    have h2 := (mem_highSet_iff_cutHeight (T := T) (by norm_num : (1 / 2 : ℝ) ≤ 1) _).symm.trans
      (P.mem_highSet_iff (Sum.inl e) _ _ hp)
    rw [him] at h1 h2
    exact ⟨h1, h2⟩

/-- Below height `1/2` or without a lead of `1/4` there are no cells of vertices. -/
theorem chamberMap_mem_offCells {t : T.Simplex 3} {σ : Equiv.Perm (Fin 4)} {c : chamber}
    (hc : ¬(1 / 2 ≤ c.1 0 + c.1 1 - 2 * c.1 2 ∧ c.1 1 + 1 / 4 ≤ c.1 0)) :
    chamberMap t σ c ∈ offCells T :=
  fun v hv => hc (exists_mem_vertexCell_chamberMap_iff.1 ⟨v, hv⟩)

/-- A point of a chamber off the cells is off their lists. -/
theorem not_cell_of_mem_offCells {t : T.Simplex 3} {σ : Equiv.Perm (Fin 4)} {a : chamber}
    (ha : chamberMap t σ a ∈ offCells T) :
    ¬(1 / 2 ≤ a.1 0 + a.1 1 - 2 * a.1 2 ∧ a.1 1 + 1 / 4 ≤ a.1 0) := fun hcell =>
  let ⟨v, hv⟩ := exists_mem_vertexCell_chamberMap_iff.2 hcell
  ha v hv

namespace IsOrientedCellChart

variable (hh : IsOrientedCellChart P M h g)
include hh

/-- Below height `2/3` and off the cells of the vertices a placement carries the orientation of
the manifold to that of the sphere. -/
theorem sphereMap_preserving {x : Space T} (hoff : x ∈ offCells T) (hx : height x < 2 / 3) :
    IsTopologicallyOrientationPreservingAt M.orientation (ManifoldOrientation.sphere 3)
      (sphereMap P ∘ g) (h x) := by
  obtain ⟨t, σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (hx.trans (by norm_num))
  let b : chamber := ⟨_, centre_mem_chamber⟩
  obtain ⟨t', ht'⟩ : ∃ t', chamberMap t σ b ∈ tetCell T t' :=
    exists_mem_tetCell_chamberMap_iff.2 (by simp [b]; norm_num)
  obtain ⟨z, hz, hzp⟩ := hh.preserving t'
  obtain ⟨Q, hQ, haQ, hQoff, hQmem⟩ := exists_convex_off_vertexCells
    (not_cell_of_mem_offCells hoff)
  have hlin := isLinearMap_chamberHeight
  set Q' := Q ∩ {c : Fin 4 → ℝ | c 0 + c 1 - 2 * c 2 < 2 / 3}
  set O : Set (Space T) := offCells T ∩ {x | height x < 2 / 3}
  have hO : IsOpen O := isOpen_offCells.inter (isOpen_lt continuous_height continuous_const)
  obtain ⟨hfc, hfi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := O) inter_subset_left
    ((continuousOn_sphereMap (P := P)).mono fun x hx => mem_lowSet_of_height_lt le_rfl hx.2)
    ((injOn_sphereMap (P := P)).mono fun x hx => mem_lowSet_of_height_lt le_rfl hx.2)
  have hcell : tetCell T t' ⊆ O := fun y hy => by
    have : height y ≤ 2 / 5 := (mem_lowSet_iff_cutHeight (by norm_num) y).1 hy.1
    exact ⟨mem_offCells_of_height_lt (by linarith), show height y < 2 / 3 by linarith⟩
  have hKO : chamberMap t σ '' (Subtype.val ⁻¹' Q') ⊆ O := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨chamberMap_mem_offCells (hQoff _ hc.1),
      show height (chamberMap t σ c) < 2 / 3 by rw [height_chamberMap]; exact hc.2⟩
  have hbQ : b.1 ∈ Q' :=
    ⟨hQmem _ (by simp [b]; norm_num) (by simp [b]),
      show b.1 0 + b.1 1 - 2 * b.1 2 < 2 / 3 by simp [b]; norm_num⟩
  have haQ' : a.1 ∈ Q' := ⟨haQ, show a.1 0 + a.1 1 - 2 * a.1 2 < 2 / 3 by
    rwa [← height_chamberMap (t := t) (σ := σ)]⟩
  have hU := hh.cellChart.isOpen_image hO inter_subset_left
  refine (at_iff_of_isPreconnected hU hfc hfi
    ((isPreconnected_image_chamberMap t σ (hQ.inter (convex_halfSpace_lt hlin _))).image h
      (hh.cellChart.continuousOn.mono (hKO.trans inter_subset_left))) (image_mono hKO)
    (mem_image_of_mem h (mem_image_of_mem _ (x := a) haQ'))
    (mem_image_of_mem h (mem_image_of_mem _ (x := b) hbQ))).2 ?_
  exact (at_iff_of_isPreconnected hU hfc hfi
    ((isPreconnected_tetCell t').image h
      (hh.cellChart.continuousOn.mono (hcell.trans inter_subset_left))) (image_mono hcell)
    (mem_image_of_mem h ht') (mem_image_of_mem h hz)).2 hzp

/-- Between the heights `2/5` and `3/5` the middle layer upside down reverses the orientation. -/
theorem middleMap_reversing {x : Space T} (hoff : x ∈ offCells T) (h₀ : 2 / 5 < height x)
    (h₁ : height x < 3 / 5) :
    IsTopologicallyOrientationPreservingAt M.orientation (-ManifoldOrientation.sphere 3)
      (middleMap P ∘ g) (h x) := by
  obtain ⟨t, σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (h₁.trans (by norm_num))
  let b : chamber := ⟨_, ringPoint_mem_chamber⟩
  let c₀ : chamber := ⟨_, bandPoint_mem_chamber⟩
  set O : Set (Space T) := offCells T ∩ {x | 2 / 5 < height x ∧ height x < 3 / 5}
  have hO : IsOpen O := isOpen_offCells.inter
    ((isOpen_lt continuous_const continuous_height).inter
      (isOpen_lt continuous_height continuous_const))
  set U := h '' O with hUdef
  have hU : IsOpen U := hh.cellChart.isOpen_image hO inter_subset_left
  obtain ⟨hfc, hfi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := O) inter_subset_left
    ((continuousOn_middleMap_band P).mono inter_subset_right)
    ((injOn_middleMap_band P).mono inter_subset_right)
  have hlin := isLinearMap_chamberHeight
  have hlead := isLinearMap_chamberLead
  obtain ⟨Q, hQ, haQ, hQoff, hQmem⟩ := exists_convex_off_vertexCells
    (not_cell_of_mem_offCells hoff)
  set B := {c : Fin 4 → ℝ | 2 / 5 < c 0 + c 1 - 2 * c 2} ∩
    {c : Fin 4 → ℝ | c 0 + c 1 - 2 * c 2 < 3 / 5}
  have hB : Convex ℝ B := (convex_halfSpace_gt hlin _).inter (convex_halfSpace_lt hlin _)
  have hKO : ∀ {R : Set (Fin 4 → ℝ)},
      (∀ c ∈ R, ¬(1 / 2 ≤ c 0 + c 1 - 2 * c 2 ∧ c 1 + 1 / 4 ≤ c 0)) →
      chamberMap t σ '' (Subtype.val ⁻¹' (R ∩ B)) ⊆ O := by
    rintro R hR _ ⟨c, hc, rfl⟩
    refine ⟨chamberMap_mem_offCells (hR _ hc.1), ?_⟩
    show 2 / 5 < height _ ∧ height _ < 3 / 5
    rw [height_chamberMap]
    exact hc.2
  have haB : a.1 ∈ B := by
    rw [height_chamberMap] at h₀ h₁
    exact ⟨h₀, h₁⟩
  have hc₀B : c₀.1 ∈ B := by simp [B, c₀]; norm_num
  have hlead₀ : ∀ c ∈ {c : Fin 4 → ℝ | c 0 - c 1 < 1 / 4},
      ¬(1 / 2 ≤ c 0 + c 1 - 2 * c 2 ∧ c 1 + 1 / 4 ≤ c 0) := fun c hc hcc => by
    have : c 0 - c 1 < 1 / 4 := hc
    linarith [hcc.2]
  refine (at_iff_of_isPreconnected hU hfc hfi
    ((isPreconnected_image_chamberMap t σ (hQ.inter hB)).image h
      (hh.cellChart.continuousOn.mono ((hKO hQoff).trans inter_subset_left)))
    (image_mono (hKO hQoff)) (mem_image_of_mem h (mem_image_of_mem _ (x := a) ⟨haQ, haB⟩))
    (mem_image_of_mem h (mem_image_of_mem _ (x := c₀)
      ⟨hQmem _ (by simp [c₀]; norm_num) (by simp [c₀]), hc₀B⟩))).2 ?_
  refine (at_iff_of_isPreconnected hU hfc hfi
    ((isPreconnected_image_chamberMap t σ ((convex_halfSpace_lt hlead (1 / 4)).inter hB)).image h
      (hh.cellChart.continuousOn.mono ((hKO hlead₀).trans inter_subset_left)))
    (image_mono (hKO hlead₀)) (mem_image_of_mem h (mem_image_of_mem _ (x := c₀)
      ⟨show c₀.1 0 - c₀.1 1 < 1 / 4 by simp [c₀], hc₀B⟩))
    (mem_image_of_mem h (mem_image_of_mem _ (x := b)
      ⟨show b.1 0 - b.1 1 < 1 / 4 by simp [b], by simp [B, b]; norm_num⟩))).2 ?_
  -- the chart of the manifold round a point of the ring of an edge
  obtain ⟨e, he⟩ := exists_mem_edgeRing t σ
  obtain ⟨K, o', ho', hKo, h0K, hK0, hKh⟩ := exists_tubeChart P e he
  have hbO : chamberMap t σ b ∈ O := hKO hlead₀ ⟨b,
    ⟨show b.1 0 - b.1 1 < 1 / 4 by simp [b], by simp [B, b]; norm_num⟩, rfl⟩
  have : Nonempty M.carrier := ⟨h (chamberMap t σ b)⟩
  set O' : Set (Space T) := offCells T ∩ {x | height x < 2 / 3}
  have hO' : IsOpen O' := isOpen_offCells.inter (isOpen_lt continuous_height continuous_const)
  obtain ⟨hSc, hSi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := O') inter_subset_left
    ((continuousOn_sphereMap (P := P)).mono fun x hx => mem_lowSet_of_height_lt le_rfl hx.2)
    ((injOn_sphereMap (P := P)).mono fun x hx => mem_lowSet_of_height_lt le_rfl hx.2)
  obtain ⟨S, hSs, hSf⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (X := M.carrier) (Y := SphereThree)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (hh.cellChart.isOpen_image hO' inter_subset_left) hSc hSi
  set R := PuncturedSum.reflect 2
  have hR : ∀ v, R v 0 = -v 0 ∧ R v 1 = v 1 ∧ R v 2 = v 2 := fun v => by
    simp [R, PuncturedSum.reflect, Submodule.reflection_orthogonal,
      Submodule.reflection_singleton_apply, two_smul, EuclideanSpace.inner_single_left]
  set W : Set E := R ⁻¹' (K.source ∩ K ⁻¹' S.target)
  have hW : IsOpen W :=
    (K.continuousOn.isOpen_inter_preimage K.open_source S.open_target).preimage R.continuous
  set K' : E → M.carrier := fun v => S.symm (K (R v))
  have hK'c : ContinuousOn K' W :=
    S.continuousOn_symm.comp (K.continuousOn.comp R.continuous.continuousOn fun v hv => hv.1)
      fun v hv => hv.2
  have hK'i : InjOn K' W := fun u hu v hv e =>
    R.injective (K.injOn hu.1 hv.1 (S.symm.injOn hu.2 hv.2 e))
  have hbO' : chamberMap t σ b ∈ O' :=
    ⟨hbO.1, show height _ < 2 / 3 from hbO.2.2.trans (by norm_num)⟩
  have hb : h (chamberMap t σ b) ∈ S.source := hSs.symm ▸ mem_image_of_mem h hbO'
  have hKb : K 0 = S (h (chamberMap t σ b)) := by
    rw [hK0, hSf]
    exact congrArg (sphereMap P) (hh.leftInvOn hbO.1).symm
  have h0W : (0 : E) ∈ W := by
    show R (0 : E) ∈ K.source ∩ K ⁻¹' S.target
    rw [map_zero]
    exact ⟨h0K, show K 0 ∈ S.target from hKb ▸ S.map_source hb⟩
  have hK'0 : K' 0 = h (chamberMap t σ b) := by
    show S.symm (K (R 0)) = _
    rw [map_zero, hKb, S.left_inv hb]
  have hpt : ∀ v ∈ W, g (K' v) ∈ O' ∧ sphereMap P (g (K' v)) = K (R v) ∧
      (height (g (K' v)) ≤ 1 / 2 ↔ 0 ≤ v 0) ∧
      (1 / 2 ≤ height (g (K' v)) ↔ v 0 ≤ 0) := fun v hv => by
    have hm : K' v ∈ S.source := S.map_target hv.2
    rw [hSs] at hm
    obtain ⟨x, hx, ex⟩ := hm
    have hgx : g (K' v) = x := by rw [← ex, hh.leftInvOn hx.1]
    have he' : sphereMap P (g (K' v)) = K (R v) := by
      have := S.right_inv hv.2
      rwa [hSf] at this
    obtain ⟨h1, h2⟩ := hKh _ hv.1 _
      (hgx.symm ▸ mem_lowSet_of_height_lt le_rfl hx.2) he'
    rw [(hR v).1, neg_nonpos] at h1
    rw [(hR v).1, neg_nonneg] at h2
    exact ⟨hgx.symm ▸ hx, he', h1, h2⟩
  have hgU : ∀ y ∈ U, g y ∈ O := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hh.leftInvOn hx.1]
  have hside : ∀ v ∈ W, K' v ∈ U → ∀ w ∈ K.source, K w = middleMap P (g (K' v)) →
      (v 0 < 0 → w 0 < 0) ∧ (0 < v 0 → 0 < w 0) := fun v hv hvU w hw hKw => by
    obtain ⟨-, -, hl, hh'⟩ := hpt v hv
    have hband := (hgU _ hvU).2
    have hz := height_levelShift_middle hband.1.le hband.2.le
    obtain ⟨h1, h2⟩ := hKh w hw _
      (mem_lowSet_of_height_lt le_rfl (hz.trans_lt (by linarith [hband.1]))) hKw.symm
    rw [hz] at h1 h2
    constructor
    · intro hv0
      have : ¬ height (g (K' v)) ≤ 1 / 2 := fun hc => absurd (hl.1 hc) (not_le.2 hv0)
      exact not_le.1 fun hc => this (by linarith [h2.2 hc])
    · intro hv0
      have : ¬ 1 / 2 ≤ height (g (K' v)) := fun hc => absurd (hh'.1 hc) (not_le.2 hv0)
      exact not_le.1 fun hc => this (by linarith [h1.2 hc])
  have hbU : K' 0 ∈ U := hK'0 ▸ mem_image_of_mem h hbO
  have hfix : ∀ v ∈ W ∩ K' ⁻¹' U, v ∈ K.source → v 0 = 0 →
      middleMap P (g (K' v)) = K v := fun v hv _ hv0 => by
    obtain ⟨-, he', hlo, hhi⟩ := hpt v hv.1
    rw [middleMap_eq_sphereMap (le_antisymm (hlo.2 hv0.ge) (hhi.2 hv0.le)), he']
    congr 1
    obtain ⟨e0, e1, e2⟩ := hR v
    ext j
    fin_cases j <;> simp [e0, e1, e2, hv0]
  have hfinal : ∀ om : ManifoldOrientation (𝓡 3) M.carrier,
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) om K' 0 →
      IsTopologicallyOrientationPreservingAt om o' (middleMap P ∘ g) (K' 0) := fun om hom =>
    IsTopologicallyOrientationPreservingAt.of_sameSides (i := (0 : Fin 3))
      (hK'c.isOpen_inter_preimage hW hU) ⟨h0W, hbU⟩
      (hK'c.mono inter_subset_left) (hK'i.mono inter_subset_left) h0K hU hbU hfc
      hfi hfix (fun v hv hv0 w hw e => (hside v hv.1 hv.2 w hw e).1 hv0)
      (fun v hv hv0 w hw e => (hside v hv.1 hv.2 w hw e).2 hv0) hom hKo
  -- the orientation of the chart
  have hid : IsTopologicallyOrientationPreservingAt M.orientation M.orientation
      (id : M.carrier → M.carrier) (h (chamberMap t σ b)) :=
    isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      continuousOn_id injective_id.injOn mdifferentiableAt_id (by
        rw [show differential (𝓡 3) (𝓡 3) (id : M.carrier → M.carrier) (h (chamberMap t σ b)) =
          ContinuousLinearMap.id ℝ E from mfderiv_id]
        exact preservesOrientation_id _)
  have hSy : IsTopologicallyOrientationPreservingAt M.orientation (ManifoldOrientation.sphere 3)
      S (h (chamberMap t σ b)) := hSf ▸ hh.sphereMap_preserving hbO'.1 hbO'.2
  have hSsymm : IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      M.orientation S.symm (K (R 0)) := by
    rw [map_zero, hKb]
    exact (isTopologicallyOrientationPreservingAt_comp_iff S.open_source hb S.continuousOn
      S.injOn S.open_target (S.map_source hb) S.continuousOn_symm S.symm.injOn hSy).1
      (hid.congr (eventuallyEq_of_mem (S.open_source.mem_nhds hb) fun x hx => (S.left_inv hx).symm))
  have hRo : IsTopologicallyOrientationPreservingAt (standardOrientation 3) (-o') (K ∘ R) 0 := by
    have hR' := (isTopologicallyOrientationPreserving_of_mdifferentiable
      ((R.toContinuousLinearEquiv.toDiffeomorph).mdifferentiable (by simp))
      (isOrientationPreserving_reflect 2)).at (0 : E)
    refine (isTopologicallyOrientationPreservingAt_comp_iff hW h0W
      R.continuous.continuousOn R.injective.injOn K.open_source h0W.1 K.continuousOn K.injOn
      hR').2 ?_
    rw [map_zero]
    exact hKo.neg
  have hK'o : ∀ om, IsTopologicallyOrientationPreservingAt (-o') om S.symm (K (R 0)) →
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) om K' 0 := fun om hom =>
    (isTopologicallyOrientationPreservingAt_comp_iff hW h0W
      (K.continuousOn.comp R.continuous.continuousOn fun v hv => hv.1)
      (fun u hu v hv e => R.injective (K.injOn hu.1 hv.1 e)) S.open_target h0W.2
      S.continuousOn_symm S.symm.injOn hRo).2 hom
  rw [← hK'0]
  rcases ho' with ho' | ho' <;> subst ho'
  · have := (hfinal _ (hK'o (-M.orientation) hSsymm.neg)).neg
    rw [neg_neg] at this
    exact this
  · exact hfinal _ (hK'o M.orientation ((neg_neg (ManifoldOrientation.sphere 3)).symm ▸ hSsymm))

end IsOrientedCellChart

omit [Nontrivial (Fin n)] in
/-- Discs of the cells that the manifold and the placement see with the same sense orient the
chart of a triangulated manifold. -/
theorem CellDiscs.isOrientedCellChart {e : Space T ≃ₜ M.carrier} (C : CellDiscs P M e) :
    IsOrientedCellChart P M e e.symm where
  cellChart := isCellChart_homeomorph e
  leftInvOn x _ := e.symm_apply_apply x
  preserving t := by
    have h0 : C.tet t 0 ∈ tetCell T t :=
      (C.image_tet t).subset (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one))
    refine ⟨_, h0, ?_⟩
    set W : Set M.carrier := e '' interior (lowSet T (2 / 3))
    have hW : IsOpen W := e.isOpen_image.2 isOpen_interior
    have hin : ∀ z, C.tet t z ∈ interior (lowSet T (2 / 3)) := fun z =>
      interior_maximal (range_subset_iff.2 (C.tet_mem t)) (C.isOpenEmbedding_tet t).isOpen_range
        ⟨z, rfl⟩
    have hback : ∀ {y}, y ∈ W → e.symm y ∈ lowSet T (2 / 3) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [e.symm_apply_apply]
      exact interior_subset hx
    have key := (isTopologicallyOrientationPreservingAt_comp_iff
      (o'' := -ManifoldOrientation.sphere 3) (g := sphereMap P ∘ e.symm) isOpen_univ
      (mem_univ (0 : E)) (e.continuous.comp (C.isOpenEmbedding_tet t).continuous).continuousOn
      (e.injective.comp (C.isOpenEmbedding_tet t).injective).injOn hW
      (mem_image_of_mem e (hin 0))
      (continuousOn_sphereMap.comp e.symm.continuous.continuousOn fun _ hy => hback hy)
      (injOn_sphereMap.comp e.symm.injective.injOn fun _ hy => hback hy)
      ((C.tet_reversing t).at 0)).1
      (((C.sphereDisc_reversing t).at 0).congr (Eventually.of_forall fun w => by
        show toSphereThree (P.cellMap _ _ w) = sphereMap P (e.symm (e _))
        rw [e.symm_apply_apply, sphereMap_of_mem (C.tet_mem t w)]
        rfl))
    simpa using key.neg

end Canon.ChainMail

end
