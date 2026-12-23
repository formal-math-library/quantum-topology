import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.LocalAtTarget

/-!
# The 3-torus without a ball

Removing an open ball from the 3-torus leaves a compact connected orientable 3-manifold with one
boundary sphere. It is not irreducible, and it still contains an incompressible torus.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- An open part of a manifold with boundary that contains its whole interior, and lies in an
orientable manifold, makes it orientable. -/
theorem isOrientableManifold_of_partialHomeomorph {n : ℕ} [NeZero n] {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (hM : IsTopologicalManifoldWithBoundary n M)
    (hN : IsOrientableManifold n N) (ι : OpenPartialHomeomorph M N)
    (h : manifoldInterior n M ⊆ ι.source) : IsOrientableManifold n M := by
  obtain ⟨-, A, hcov, hA⟩ := hN
  refine ⟨hM, (ι.trans ·) '' A, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ :=
      hcov _ ((OpenPartialHomeomorph.mem_manifoldInterior_iff ι (h hx)).1 hx)
    exact ⟨_, mem_image_of_mem _ he, h hx, hxe⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    refine HasLocalClass.congr (hA e he e' he' (ι x) ⟨hx.2, hx'.2⟩) ?_
    have : ∀ᶠ z in 𝓝 (e (ι x)), e.symm z ∈ ι.target :=
      (e.symm.continuousAt (e.map_source hx.2)).preimage_mem_nhds
        (ι.open_target.mem_nhds (by rw [e.left_inv hx.2]; exact ι.map_source hx.1))
    filter_upwards [this] with z hz
    simp [ι.right_inv hz]

namespace PuncturedTorus

/-- The removed open ball. -/
def hole : Set ((Circle × Circle) × Circle) :=
  threeTorusProj '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The 3-torus without an open ball. -/
abbrev Space : Type := ↥holeᶜ

theorem abs_apply_le (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |a i| ≤ ‖a‖ := by
  simpa using PiLp.norm_apply_le a i

theorem exp_inj_of_abs_lt {s t : ℝ} (h : Circle.exp s = Circle.exp t)
    (hst : |s - t| < 2 * Real.pi) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [hm] at hst ⊢
  have : |(m : ℝ)| < 1 := by
    rw [abs_lt] at hst ⊢
    constructor <;> nlinarith [Real.pi_pos, hst.1, hst.2]
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simp [hm0]

theorem eq_of_proj_eq {a b : EuclideanSpace ℝ (Fin 3)} (h : threeTorusProj a = threeTorusProj b)
    (hab : ∀ i, |a i - b i| < 2 * Real.pi) : a = b := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := And.imp_left Prod.ext_iff.1 (Prod.ext_iff.1 h)
  ext i
  fin_cases i
  · exact exp_inj_of_abs_lt h₀ (hab 0)
  · exact exp_inj_of_abs_lt h₁ (hab 1)
  · exact exp_inj_of_abs_lt h₂ (hab 2)

theorem injOn_ball : InjOn threeTorusProj (ball (0 : EuclideanSpace ℝ (Fin 3)) 3) := by
  intro a ha b hb h
  refine eq_of_proj_eq h fun i => ?_
  have h₁ := abs_apply_le a i
  have h₂ := abs_apply_le b i
  rw [mem_ball_zero_iff] at ha hb
  linarith [abs_sub (a i) (b i), Real.pi_gt_three]

theorem proj_notMem_hole {a : EuclideanSpace ℝ (Fin 3)} (ha : 1 ≤ ‖a‖) (ha' : ‖a‖ < 3) :
    threeTorusProj a ∉ hole := by
  rintro ⟨z, hz, h⟩
  rw [mem_ball_zero_iff] at hz
  have := injOn_ball (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 ha') h
  rw [this] at hz
  linarith

theorem isOpen_hole : IsOpen hole :=
  isLocalHomeomorph_threeTorusProj.isOpenMap _ isOpen_ball

instance : CompactSpace Space := isCompact_iff_compactSpace.1 isOpen_hole.isClosed_compl.isCompact

/-- The open part of the space: the points outside the closed ball. -/
def outside : TopologicalSpace.Opens ((Circle × Circle) × Circle) :=
  ⟨(threeTorusProj '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
    ((isCompact_closedBall _ _).image continuous_threeTorusProj).isClosed.isOpen_compl⟩

theorem nonempty_outside : Nonempty outside :=
  ⟨⟨threeTorusProj (EuclideanSpace.single 0 2), by
    rintro ⟨z, hz, h⟩
    rw [mem_closedBall_zero_iff] at hz
    have := injOn_ball (mem_ball_zero_iff.2 (by linarith))
      (mem_ball_zero_iff.2 (by simp; norm_num)) h
    rw [this] at hz
    norm_num at hz⟩⟩

theorem subset_compl_hole {y : (Circle × Circle) × Circle} (hy : y ∈ outside) : y ∈ holeᶜ :=
  fun h => hy (image_mono ball_subset_closedBall h)

theorem exists_partialHomeomorph :
    ∃ ι : OpenPartialHomeomorph Space ((Circle × Circle) × Circle),
      ι.source = {x | x.1 ∈ outside} ∧ ∀ x ∈ ι.source, ι x = x.1 := by
  have := nonempty_outside
  let j : outside → Space := fun z => ⟨z.1, subset_compl_hole z.2⟩
  have hj : IsOpenEmbedding j :=
    ⟨IsEmbedding.subtypeVal.codRestrict _ fun z => subset_compl_hole z.2, by
      convert outside.isOpen.preimage (continuous_subtype_val (p := (· ∈ holeᶜ))) using 1
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩⟩
  refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans (outside.openPartialHomeomorphSubtypeCoe this),
    ?_, fun x hx => ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, preimage_univ, mem_univ,
      and_true, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨x, hy⟩, rfl⟩⟩
  · obtain ⟨z, rfl⟩ : x ∈ range j := by simpa using hx
    simp [j, hj.toOpenPartialHomeomorph_left_inv]

/-- The inversion in the unit sphere. -/
def invert (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (‖z‖ ^ 2)⁻¹ • z

theorem norm_invert (z : EuclideanSpace ℝ (Fin 3)) : ‖invert z‖ = ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [invert]
  · rw [invert, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

theorem invert_invert (z : EuclideanSpace ℝ (Fin 3)) : invert (invert z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [invert]
  · rw [invert, norm_invert, invert, smul_smul]
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    field_simp
    simp

theorem continuousOn_invert : ContinuousOn invert {0}ᶜ :=
  (((continuous_norm.pow 2).continuousOn).inv₀ fun _ hz =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hz)).smul continuousOn_id

/-- Near the sphere, the space looks like the closed ball. -/
theorem exists_sphere_chart {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) :
    ∃ e : OpenPartialHomeomorph Space (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ x : Space, x.1 = threeTorusProj a → x ∈ e.source ∧ ‖(e x).1‖ = 1 := by
  let W : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := {v | 1 / 3 < ‖v.1‖}
  have hW : IsOpen W := isOpen_lt continuous_const continuous_subtype_val.norm
  let r : ball (0 : EuclideanSpace ℝ (Fin 3)) 3 → (Circle × Circle) × Circle :=
    fun z => threeTorusProj z
  have hr : IsOpenEmbedding r :=
    (isLocalHomeomorph_threeTorusProj.comp
      isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun z w h => Subtype.ext (injOn_ball z.2 w.2 h)
  have hbase : ∀ v : W, v.1.1 ≠ 0 ∧ 1 ≤ ‖invert v.1.1‖ ∧ ‖invert v.1.1‖ < 3 := fun v => by
    have h₁ : 1 / 3 < ‖v.1.1‖ := v.2
    have h₂ : ‖v.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.1.2
    rw [norm_invert]
    refine ⟨norm_ne_zero_iff.1 (by linarith), (one_le_inv₀ (by linarith)).2 h₂, ?_⟩
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hmem : ∀ z : r ⁻¹' holeᶜ, 1 ≤ ‖z.1.1‖ := fun z => not_lt.1 fun h =>
    z.2 ⟨z.1.1, mem_ball_zero_iff.2 h, rfl⟩
  let h : W ≃ₜ r ⁻¹' holeᶜ :=
    { toFun := fun v => ⟨⟨invert v.1.1, mem_ball_zero_iff.2 (hbase v).2.2⟩,
        proj_notMem_hole (hbase v).2.1 (hbase v).2.2⟩
      invFun := fun z => ⟨⟨invert z.1.1, mem_closedBall_zero_iff.2 (by
          rw [norm_invert]; exact inv_le_one_of_one_le₀ (hmem z))⟩, by
        show 1 / 3 < ‖invert z.1.1‖
        rw [norm_invert, one_div]
        exact inv_strictAnti₀ (zero_lt_one.trans_le (hmem z)) (mem_ball_zero_iff.1 z.1.2)⟩
      left_inv := fun v => Subtype.ext (Subtype.ext (invert_invert _))
      right_inv := fun z => Subtype.ext (Subtype.ext (invert_invert _))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuousOn_invert.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun v => (hbase v).1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuousOn_invert.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun z =>
            norm_ne_zero_iff.1 (by linarith [hmem z] : ‖z.1.1‖ ≠ 0) }
  have : Nonempty W := ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [W]; norm_num⟩⟩
  have hk : IsOpenEmbedding ((holeᶜ).restrictPreimage r ∘ h) :=
    (hr.restrictPreimage _).comp h.isOpenEmbedding
  let Wo : TopologicalSpace.Opens (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨W, hW⟩
  refine ⟨(hk.toOpenPartialHomeomorph _).symm.trans (Wo.openPartialHomeomorphSubtypeCoe this),
    fun x hx => ?_⟩
  have hai : ‖invert a‖ = 1 := by rw [norm_invert, ha, inv_one]
  let v : W := ⟨⟨invert a, mem_closedBall_zero_iff.2 hai.le⟩, by
    show 1 / 3 < ‖invert a‖
    rw [hai]; norm_num⟩
  have hxv : ((holeᶜ).restrictPreimage r ∘ h) v = x :=
    Subtype.ext ((congrArg threeTorusProj (invert_invert a)).trans hx.symm)
  have hinv : (hk.toOpenPartialHomeomorph _).symm x = v :=
    hxv ▸ hk.toOpenPartialHomeomorph_left_inv _
  refine ⟨⟨hxv ▸ by simp, by simp⟩, ?_⟩
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hinv]
  exact hai

theorem mem_outside_or {x : Space} :
    x.1 ∈ outside ∨ ∃ a, ‖a‖ = 1 ∧ x.1 = threeTorusProj a := by
  by_cases h : x.1 ∈ outside
  · exact Or.inl h
  · obtain ⟨a, ha, hx⟩ := not_not.1 h
    refine Or.inr ⟨a, le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun h' => ?_), hx.symm⟩
    exact x.2 ⟨a, mem_ball_zero_iff.2 h', hx⟩

/-- The 3-torus has no boundary. -/
theorem manifoldInterior_threeTorus :
    manifoldInterior 3 ((Circle × Circle) × Circle) = univ :=
  let _ := isLocalHomeomorph_threeTorusProj.chartedSpace
    (H := EuclideanSpace ℝ (Fin 3)) surjective_threeTorusProj
  manifoldInterior_eq_univ_of_chartedSpace

theorem mem_manifoldInterior_of_outside {x : Space} (hx : x.1 ∈ outside) :
    x ∈ manifoldInterior 3 Space := by
  obtain ⟨ι, hι, hv⟩ := exists_partialHomeomorph
  have hxs : x ∈ ι.source := by rw [hι]; exact hx
  rw [OpenPartialHomeomorph.mem_manifoldInterior_iff ι hxs, manifoldInterior_threeTorus]
  trivial

theorem mem_manifoldBoundary_iff {x : Space} :
    x ∈ manifoldBoundary 3 Space ↔ x.1 ∉ outside := by
  refine ⟨fun h hx => h (mem_manifoldInterior_of_outside hx), fun hx => ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_outside_or.resolve_left hx
  obtain ⟨e, he⟩ := exists_sphere_chart ha
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e (he x hxa).1,
    mem_manifoldBoundary_closedBall_iff]
  exact (he x hxa).2

theorem isTopologicalManifoldWithBoundary : IsTopologicalManifoldWithBoundary 3 Space := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases mem_outside_or (x := x) with h | ⟨a, ha, hxa⟩
  · exact exists_halfSpace_chart_of_mem_manifoldInterior (mem_manifoldInterior_of_outside h)
  · obtain ⟨e, he⟩ := exists_sphere_chart ha
    obtain ⟨c, hc⟩ := isTopologicalManifoldWithBoundary_closedBall.exists_chart (e x)
    exact ⟨e.trans c, (he x hxa).1, hc⟩

theorem isOrientable : IsOrientableManifold 3 Space := by
  obtain ⟨ι, hι, -⟩ := exists_partialHomeomorph
  refine isOrientableManifold_of_partialHomeomorph isTopologicalManifoldWithBoundary
    (isOrientableManifold_of_translation_cover isLocalHomeomorph_threeTorusProj
      surjective_threeTorusProj fun _ _ h => threeTorusProj_add_sub h) ι fun x hx => ?_
  rw [hι]
  exact not_not.1 fun h => mem_manifoldBoundary_iff.2 h hx

theorem connectedSpace : ConnectedSpace Space := by
  let A : Set (EuclideanSpace ℝ (Fin 3)) := {a | (∀ i, |a i| ≤ Real.pi) ∧ 1 ≤ ‖a‖}
  have hsphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ A := fun u hu => by
    rw [mem_sphere_zero_iff_norm] at hu
    exact ⟨fun i => (abs_apply_le u i).trans (by linarith [Real.pi_gt_three]), hu.ge⟩
  have hA : IsPreconnected A := by
    refine isPreconnected_of_forall (EuclideanSpace.single 0 1) fun a ha => ?_
    refine ⟨sphere 0 1 ∪ (fun s : ℝ => s • a) '' Icc ‖a‖⁻¹ 1, union_subset hsphere ?_,
      Or.inl (by simp), Or.inr ⟨1, ⟨inv_le_one_of_one_le₀ ha.2, le_rfl⟩, one_smul _ a⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hpos : 0 < ‖a‖ := zero_lt_one.trans_le ha.2
      have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
      refine ⟨fun i => ?_, ?_⟩
      · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (ha.1 i)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, ← inv_mul_cancel₀ hpos.ne']
        exact mul_le_mul_of_nonneg_right hs.1 hpos.le
    · refine IsPreconnected.union (‖a‖⁻¹ • a) ?_ ⟨‖a‖⁻¹, ⟨le_rfl, inv_le_one_of_one_le₀ ha.2⟩, rfl⟩
        (isConnected_sphere one_lt_rank_euclideanSpace_three 0 zero_le_one).isPreconnected
        (isPreconnected_Icc.image _ (by fun_prop))
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (zero_lt_one.trans_le ha.2).ne']
  have himage : threeTorusProj '' A = holeᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, ha, rfl⟩ ⟨z, hz, h⟩
      rw [mem_ball_zero_iff] at hz
      have := eq_of_proj_eq h fun i => by
        linarith [abs_sub (z i) (a i), ha.1 i, abs_apply_le z i, Real.pi_gt_three]
      rw [this] at hz
      linarith [ha.2]
    · obtain ⟨b, rfl⟩ := surjective_threeTorusProj y
      let a : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 fun i => Complex.arg (Circle.exp (b i) : ℂ)
      have ha : threeTorusProj a = threeTorusProj b := by
        simp only [threeTorusProj, a, Circle.exp_arg]
      exact ⟨a, ⟨fun i => Complex.abs_arg_le_pi _, not_lt.1 fun h =>
        hy ⟨a, mem_ball_zero_iff.2 h, ha⟩⟩, ha⟩
  exact isConnected_iff_connectedSpace.1 ⟨⟨_, himage ▸ mem_image_of_mem _ (hsphere
    (show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ _ by simp))⟩,
    himage ▸ hA.image _ continuous_threeTorusProj.continuousOn⟩

/-- The sphere of radius two about the removed ball. -/
def bigSphere : Set Space :=
  {x | x.1 ∈ threeTorusProj '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 2}

/-- A collar of the sphere of radius two, as an open embedding of a shell. -/
theorem exists_sphere_isTwoSided :
    Nonempty (bigSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsTwoSided bigSphere := by
  have hn : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), |t| < 1 →
      ‖(2 + t) • u.1‖ = 2 + t := fun u t ht => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [(abs_lt.1 ht).1])]
  let k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → Space := fun q =>
    ⟨threeTorusProj ((2 + q.2.1) • q.1.1), proj_notMem_hole
      (by rw [hn _ _ (abs_lt.2 q.2.2)]; linarith [q.2.2.1])
      (by rw [hn _ _ (abs_lt.2 q.2.2)]; linarith [q.2.2.2])⟩
  let shell : Set (EuclideanSpace ℝ (Fin 3)) := {z | 1 < ‖z‖ ∧ ‖z‖ < 3}
  have hshell : IsOpen shell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 ≃ₜ shell :=
    { toFun := fun q => ⟨(2 + q.2.1) • q.1.1, by
        constructor <;> rw [hn _ _ (abs_lt.2 q.2.2)] <;> linarith [q.2.2.1, q.2.2.2]⟩
      invFun := fun z => (⟨‖z.1‖⁻¹ • z.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (zero_lt_one.trans z.2.1).ne']⟩,
        ⟨‖z.1‖ - 2, by constructor <;> linarith [z.2.1, z.2.2]⟩)
      left_inv := fun q => by
        have hne : 2 + q.2.1 ≠ 0 := by linarith [q.2.2.1]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [hn _ _ (abs_lt.2 q.2.2), smul_smul, inv_mul_cancel₀ hne]
        · simp [hn _ _ (abs_lt.2 q.2.2)]
      right_inv := fun z => Subtype.ext <| by
        simp [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans z.2.1).ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact (continuous_subtype_val.norm.inv₀ fun z => (zero_lt_one.trans z.2.1).ne').smul
            continuous_subtype_val
        · exact continuous_subtype_val.norm.sub continuous_const }
  have hk : IsOpenEmbedding k := by
    have hT : IsOpenEmbedding (Subtype.val ∘ k) := by
      refine ((isLocalHomeomorph_threeTorusProj.comp
        hshell.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
        fun z w hzw => Subtype.ext (injOn_ball (mem_ball_zero_iff.2 z.2.2)
          (mem_ball_zero_iff.2 w.2.2) hzw)).comp h.isOpenEmbedding
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk hT.continuous _) continuous_subtype_val
      hT.isEmbedding, ?_⟩
    convert hT.isOpen_range.preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → bigSphere := fun u =>
    ⟨k (u, ⟨0, by simp⟩), _, by simp [norm_smul, mem_sphere_zero_iff_norm.1 u.2], rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun u v huv => (Prod.ext_iff.1 (hk.injective (congrArg Subtype.val huv))).1,
      fun x => ?_⟩
    obtain ⟨z, hz, hx⟩ := x.2
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨⟨(2 : ℝ)⁻¹ • z, by simp [norm_smul, hz]⟩, Subtype.ext (Subtype.ext ?_)⟩
    simpa [g, k, smul_smul] using hx
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    ((hk.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  refine ⟨⟨G.symm⟩, fun q => k (G.symm q.1, q.2),
    hk.comp (G.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding, fun x => ?_⟩
  exact congrArg Subtype.val (G.apply_symm_apply x)

/-- The sphere about the hole bounds no ball. -/
theorem not_boundsBall_bigSphere : ¬ BoundsBall bigSphere := by
  rintro ⟨f, hf, hfS⟩
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : ContractibleSpace B :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace B :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := exists_lift_threeTorusProj
    ⟨fun v => (f v).1, continuous_subtype_val.comp hf.continuous⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_euclideanSpace_three 0 zero_le_one).isPreconnected
  let i : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, B) :=
    ⟨fun u => ⟨u.1, sphere_subset_closedBall u.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hS : ∀ u, f (i u) ∈ bigSphere := fun u => hfS ▸ ⟨i u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩
  -- the branch of the covering over the sphere of radius two
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 2 → threeTorusProj '' sphere 0 2 :=
    fun z => ⟨threeTorusProj z, z, z.2, rfl⟩
  have hq : Function.Bijective q :=
    ⟨fun z w h => Subtype.ext (injOn_ball (sphere_subset_ball (by norm_num) z.2)
      (sphere_subset_ball (by norm_num) w.2) (congrArg Subtype.val h)),
     fun y => by obtain ⟨z, hz, hy⟩ := y.2; exact ⟨⟨z, hz⟩, Subtype.ext hy⟩⟩
  let Q := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq)
    ((continuous_threeTorusProj.comp continuous_subtype_val).subtype_mk _)
  let G : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun u => (Q.symm ⟨(f (i u)).1, hS u⟩).1, continuous_subtype_val.comp
      (Q.symm.continuous.comp ((continuous_subtype_val.comp
        (hf.continuous.comp i.continuous)).subtype_mk _))⟩
  have hG : ∀ u, threeTorusProj (G u) = threeTorusProj (F (i u)) := fun u =>
    (congrArg Subtype.val (Q.apply_symm_apply ⟨(f (i u)).1, hS u⟩)).trans
      (congrFun hF (i u)).symm
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let F' : C(B, EuclideanSpace ℝ (Fin 3)) := ⟨fun v => F v + (G u₀ - F (i u₀)), by fun_prop⟩
  have hF' : ∀ v, threeTorusProj (F' v) = (f v).1 := fun v =>
    (threeTorusProj_add_sub (hG u₀).symm (F v)).trans (congrFun hF v)
  have hagree : ∀ u, F' (i u) = G u := by
    let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      fun u => F' (i u) - G u
    have hd : Continuous d := (F'.continuous.comp i.continuous).sub G.continuous
    have hper : ∀ u, threeTorusProj (d u) = threeTorusProj 0 := fun u => by
      have h' := threeTorusProj_add_sub ((hF' (i u)).trans ((congrFun hF (i u)).symm.trans
        (hG u).symm)).symm 0
      rwa [zero_add] at h'
    have hopen : IsOpen {u | d u = 0} := by
      convert (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 3)).preimage hd using 1
      ext u
      refine ⟨fun h => by simp [show d u = 0 from h], fun h => ?_⟩
      exact injOn_ball h (mem_ball_self (by norm_num)) (hper u)
    have huniv : {u | d u = 0} = univ :=
      IsClopen.eq_univ ⟨isClosed_eq hd continuous_const, hopen⟩ ⟨u₀, by simp [d, F']⟩
    exact fun u => sub_eq_zero.1 (huniv.symm ▸ mem_univ u : u ∈ {u | d u = 0})
  have hne : ∀ v, F' v ≠ 0 := fun v h => (f v).2 ⟨0, mem_ball_self one_pos, by rw [← hF' v, h]⟩
  let R : C(B, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun v => ⟨‖F' v‖⁻¹ • F' v, by simp [norm_smul, hne v]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (F'.continuous.norm.inv₀ fun v => norm_ne_zero_iff.2 (hne v)).smul F'.continuous⟩
  have hnull : (R.comp i).Nullhomotopic :=
    ((id_nullhomotopic B).comp_left i).comp_right R
  have hRi : ∀ u, (R (i u)).1 = (2 : ℝ)⁻¹ • G u := fun u => by
    have hGn : ‖G u‖ = 2 := mem_sphere_zero_iff_norm.1 (Q.symm ⟨(f (i u)).1, hS u⟩).2
    simp [R, hagree, hGn]
  have hbij : Function.Bijective (R.comp i) := by
    refine ⟨fun u v h => ?_, fun w => ?_⟩
    · have h' : G u = G v := by
        have := congrArg Subtype.val h
        simp only [ContinuousMap.comp_apply, hRi] at this
        exact smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) this
      have h'' : (f (i u)).1 = (f (i v)).1 := ((congrFun hF (i u)).symm.trans
        ((hG u).symm.trans ((congrArg threeTorusProj h').trans (hG v)))).trans (congrFun hF (i v))
      exact Subtype.ext (congrArg Subtype.val (hf.injective (Subtype.ext h'')) : _)
    · have hw : (2 : ℝ) • w.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 2 := by simp [norm_smul]
      obtain ⟨b, hb, hbw⟩ := (Set.ext_iff.1 hfS
        ⟨threeTorusProj ((2 : ℝ) • w.1), proj_notMem_hole (by simp [norm_smul])
          (by simp [norm_smul]; norm_num)⟩).2 ⟨_, hw, rfl⟩
      refine ⟨⟨b.1, mem_sphere_zero_iff_norm.2 hb⟩, Subtype.ext ?_⟩
      rw [ContinuousMap.comp_apply, hRi]
      have hGn : ‖G ⟨b.1, mem_sphere_zero_iff_norm.2 hb⟩‖ = 2 :=
        mem_sphere_zero_iff_norm.1 (Q.symm ⟨(f (i _)).1, hS _⟩).2
      have := injOn_ball (mem_ball_zero_iff.2 (by rw [hGn]; norm_num))
        (sphere_subset_ball (by norm_num) hw)
        ((hG ⟨b.1, mem_sphere_zero_iff_norm.2 hb⟩).trans ((congrFun hF _).trans
          (congrArg Subtype.val hbw)))
      rw [this, smul_smul]
      norm_num
  let k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (R.comp i).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  refine not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin 3)) ?_
  convert hnull.comp_right (k.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact ContinuousMap.ext fun u => (k.symm_apply_apply u).symm

/-- The torus at height `-1`, opposite the hole. -/
def farTorus : Set Space := {x | x.1.2 = Circle.exp Real.pi}

theorem notMem_closedBall_image {y : (Circle × Circle) × Circle} {t : ℝ} (ht : |t| < 1)
    (hy : y.2 = Circle.exp (Real.pi + t)) : y ∈ outside := by
  rintro ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff] at hz
  have hz2 := abs_le.1 ((abs_apply_le z 2).trans hz)
  have := exp_inj_of_abs_lt (hy : Circle.exp (z 2) = _) (by
    rw [abs_lt] at ht ⊢
    constructor <;> linarith [Real.pi_gt_three])
  linarith [Real.pi_gt_three, (abs_lt.1 ht).1]

theorem farTorus_subset_interior : farTorus ⊆ manifoldInterior 3 Space := fun x hx =>
  mem_manifoldInterior_of_outside
    (notMem_closedBall_image (t := 0) (by simp) (by rw [add_zero]; exact hx))

/-- The far torus is a torus. -/
def farTorusHomeomorph : farTorus ≃ₜ Circle × Circle where
  toFun x := x.1.1.1
  invFun q := ⟨⟨(q, Circle.exp Real.pi), subset_compl_hole
    (notMem_closedBall_image (t := 0) (by simp) (by simp))⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm))
  right_inv _ := rfl

theorem isPi1Injective_farTorus : IsPi1Injective farTorus :=
  IsPi1Injective.of_retraction
    ⟨fun x => farTorusHomeomorph.symm x.1.1, farTorusHomeomorph.symm.continuous.comp
      (continuous_fst.comp continuous_subtype_val)⟩
    fun x => farTorusHomeomorph.symm_apply_apply x

theorem isTwoSided_farTorus : IsTwoSided farTorus := by
  let c : (Circle × Circle) × Ioo (-1 : ℝ) 1 → Space := fun r =>
    ⟨(r.1, Circle.exp (Real.pi + r.2.1)), subset_compl_hole
      (notMem_closedBall_image (abs_lt.2 r.2.2) rfl)⟩
  have hT : IsOpenEmbedding (Subtype.val ∘ c) := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalHomeomorph_prodMap (Homeomorph.refl _).isLocalHomeomorph
        ((Circle.isCoveringMap_exp.isLocalHomeomorph.comp
          (Homeomorph.addLeft Real.pi).isLocalHomeomorph).comp
          isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph)) fun r r' h => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have := exp_inj_of_abs_lt h₂ (by
      rw [abs_lt]
      constructor <;> linarith [r.2.2.1, r.2.2.2, r'.2.2.1, r'.2.2.2, Real.pi_gt_three])
    exact Prod.ext h₁ (Subtype.ext (add_left_cancel this))
  have hc : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk hT.continuous _) continuous_subtype_val
      hT.isEmbedding, ?_⟩
    convert hT.isOpen_range.preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  refine ⟨fun q => c (farTorusHomeomorph q.1, q.2),
    hc.comp (farTorusHomeomorph.prodCongr (Homeomorph.refl _)).isOpenEmbedding,
    fun x => Subtype.ext (Prod.ext rfl ?_)⟩
  simpa [c] using x.2.symm

end PuncturedTorus

end Canon

end
