import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of the torus and the line

In `(S¹ × S¹) × ℝ` the graph of a function of the first angle is a two-sided π₁-injective torus.
An open set invariant under the second angle is Seifert fibred by the circles of that angle.
-/

noncomputable section

open Set Topology Metric

namespace Canon

/-- The product `S¹ × S¹ × ℝ` as the complement of the core of `S¹ × ℂ`, the second angle
running along the core. -/
def thickTorusMap (p : Torus × ℝ) : Circle × ℂ :=
  (p.1.2, (Real.exp p.2 : ℂ) * p.1.1)

lemma norm_thickTorusMap_snd (p : Torus × ℝ) : ‖(thickTorusMap p).2‖ = Real.exp p.2 := by
  simp [thickTorusMap, Circle.norm_coe]

lemma isOpenEmbedding_thickTorusMap : IsOpenEmbedding thickTorusMap := by
  let g : {v : Circle × ℂ | v.2 ≠ 0} → Torus × ℝ := fun v =>
    ((⟨v.1.2 / (‖v.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      have h : v.1.2 ≠ 0 := v.2
      simp [h])⟩, v.1.1), Real.log ‖v.1.2‖)
  have hne : ∀ p, (thickTorusMap p).2 ≠ 0 := fun p h => by
    have := norm_thickTorusMap_snd p
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hd : ∀ v : {v : Circle × ℂ | v.2 ≠ 0}, (‖v.1.2‖ : ℂ) ≠ 0 := fun v => by
    simpa using (show v.1.2 ≠ 0 from v.2)
  have hv : Continuous fun v : {v : Circle × ℂ | v.2 ≠ 0} => v.1.2 :=
    continuous_snd.comp continuous_subtype_val
  let e : Torus × ℝ ≃ₜ {v : Circle × ℂ | v.2 ≠ 0} :=
    { toFun := fun p => ⟨thickTorusMap p, hne p⟩
      invFun := g
      left_inv := fun p => by
        refine Prod.ext (Prod.ext (Circle.ext ?_) rfl) ?_
        · show (thickTorusMap p).2 / (‖(thickTorusMap p).2‖ : ℂ) = _
          rw [norm_thickTorusMap_snd]
          simp [thickTorusMap]
        · show Real.log ‖(thickTorusMap p).2‖ = p.2
          rw [norm_thickTorusMap_snd, Real.log_exp]
      right_inv := fun v => by
        have h : v.1.2 ≠ 0 := v.2
        refine Subtype.ext (Prod.ext rfl ?_)
        show (Real.exp (Real.log ‖v.1.2‖) : ℂ) * (v.1.2 / (‖v.1.2‖ : ℂ)) = v.1.2
        rw [Real.exp_log (norm_pos_iff.2 h)]
        field_simp [hd v]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold thickTorusMap
        fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.prodMk
          ((hv.div (Complex.continuous_ofReal.comp hv.norm) hd).subtype_mk _)
          (continuous_fst.comp continuous_subtype_val)) ?_
        exact hv.norm.log fun v => norm_ne_zero_iff.2 v.2 }
  exact (isOpen_ne.preimage continuous_snd).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

lemma exists_isOpenEmbedding_thickTorus :
    ∃ f : Torus × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding f :=
  exists_isOpenEmbedding_circle_prod_complex.elim fun _ hf =>
    ⟨_, hf.comp isOpenEmbedding_thickTorusMap⟩

lemma manifoldInterior_thickTorus : manifoldInterior 3 (Torus × ℝ) = univ := by
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_thickTorus
  exact eq_univ_of_forall fun x => ⟨hf.toOpenPartialHomeomorph f, by simp⟩

/-- A product `S¹ × V` is fibred by its circles when every point of `V` has a neighbourhood in
it that is an embedded disc. -/
theorem isSeifertFibration_preimage_snd {V : Set ℂ}
    (hdisc : ∀ c ∈ V, ∃ ψ : ClosedDisc → ℂ, IsEmbedding ψ ∧ range ψ ⊆ V ∧ range ψ ∈ 𝓝[V] c) :
    IsSeifertFibration (range fun c : V =>
      {y : (Prod.snd ⁻¹' V : Set (Circle × ℂ)) | y.1.2 = c}) := by
  refine isSeifertFibration_of_charts ⟨?_, fun x => ⟨_, ⟨⟨⟨x.1.2, x.2⟩, rfl⟩, rfl⟩, ?_⟩⟩ ?_
  · rintro ⟨c, hc⟩
    exact (hc ▸ (rfl : ((1 : Circle), (c : ℂ)).2 = c) :
      (⟨((1 : Circle), (c : ℂ)), c.2⟩ : (Prod.snd ⁻¹' V : Set (Circle × ℂ))) ∈
        (∅ : Set (Prod.snd ⁻¹' V : Set (Circle × ℂ))))
  · rintro C ⟨⟨c, rfl⟩, (hx : x.1.2 = c)⟩
    simp [hx]
  rintro C ⟨c, rfl⟩
  obtain ⟨ψ, hψ, hsub, hnhds⟩ := hdisc c c.2
  obtain ⟨U, hU, hcU, hUV⟩ := mem_nhdsWithin.1 hnhds
  have hmem : ∀ s : SolidTorus, ψ s.2 ∈ V := fun s => hsub (mem_range_self _)
  refine ⟨0, 1, fun s => ⟨(s.1, ψ s.2), hmem s⟩, one_pos, isCoprime_one_right, ?_, ?_,
    fun s => ⟨⟨_, hmem s⟩, ?_⟩⟩
  · refine IsEmbedding.of_comp (Continuous.subtype_mk ?_ _) continuous_subtype_val
      (IsEmbedding.id.prodMap hψ)
    exact continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  · have hopen : IsOpen ((fun y : (Prod.snd ⁻¹' V : Set (Circle × ℂ)) => y.1.2) ⁻¹' U) :=
      hU.preimage (continuous_snd.comp continuous_subtype_val)
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.2 fun y (hy : y.1.2 = c) => by
      simpa [hy] using hcU) fun y (hy : y.1.2 ∈ U) => ?_
    obtain ⟨w, hw⟩ := hUV ⟨hy, y.2⟩
    exact ⟨(y.1.1, w), Subtype.ext (Prod.ext rfl hw)⟩
  · rw [fibredSolidTorusFiber_zero_one]
    ext y
    constructor
    · intro (hy : y.1.2 = ψ s.2)
      exact ⟨(y.1.1, s.2), rfl, Subtype.ext (Prod.ext rfl hy.symm)⟩
    · rintro ⟨t, (ht : t.2 = s.2), rfl⟩
      simp [ht]

/-- Every open set of `S¹ × ℂ` of the form `S¹ × V` is Seifert fibred by its circles. -/
theorem isSeifertFibred_preimage_snd {V : Set ℂ} (hV : IsOpen V) :
    IsSeifertFibred (Prod.snd ⁻¹' V : Set (Circle × ℂ)) := by
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_circle_prod_complex
  refine ⟨isOrientableManifold_of_isOpenEmbedding
      (hf.comp (hV.preimage continuous_snd).isOpenEmbedding_subtypeVal), _,
    isSeifertFibration_preimage_snd fun c hc => ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hc)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨fun w => c + (r : ℂ) * w,
    ((Homeomorph.mulLeft₀ (r : ℂ) hr').trans (Homeomorph.addLeft c)).isEmbedding.comp
      IsEmbedding.subtypeVal, ?_, mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (closedBall_mem_nhds c hr) fun z hz => ?_)⟩
  · rintro _ ⟨w, rfl⟩
    refine hsub ?_
    have := mem_closedBall_zero_iff.1 w.2
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  · rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨⟨(z - c) / r, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]
      exact hz
    · show c + (r : ℂ) * ((z - c) / r) = z
      field_simp
      ring

/-- An open subset of `S¹ × S¹ × ℝ` invariant under the second angle is Seifert fibred. -/
theorem isSeifertFibred_of_invariant {U : Set (Torus × ℝ)} (hU : IsOpen U)
    (hinv : ∀ z w w' t, ((z, w), t) ∈ U → ((z, w'), t) ∈ U) : IsSeifertFibred U := by
  have hV : IsOpen (Prod.snd '' (thickTorusMap '' U)) :=
    isOpenMap_snd _ (isOpenEmbedding_thickTorusMap.isOpenMap U hU)
  have himg : thickTorusMap '' U = Prod.snd ⁻¹' (Prod.snd '' (thickTorusMap '' U)) := by
    refine Subset.antisymm (subset_preimage_image _ _) ?_
    rintro ⟨w', v⟩ ⟨_, ⟨p, hp, rfl⟩, hpv⟩
    exact ⟨((p.1.1, w'), p.2), hinv _ _ _ _ hp, Prod.ext rfl hpv⟩
  exact (isSeifertFibred_preimage_snd hV).of_homeomorph
    ((isOpenEmbedding_thickTorusMap.isEmbedding.homeomorphImage U).trans
      (Homeomorph.setCongr himg)).symm

/-- Off a closed set invariant under the second angle every component is Seifert fibred. -/
theorem isSeifertFibred_connectedComponentIn_compl {C : Set (Torus × ℝ)} (hC : IsClosed C)
    (hinv : ∀ z w w' t, ((z, w), t) ∈ C → ((z, w'), t) ∈ C) (x : Torus × ℝ) :
    IsSeifertFibred (connectedComponentIn Cᶜ x) := by
  have : LocallyConnectedSpace (Torus × ℝ) :=
    exists_isOpenEmbedding_thickTorus.elim fun _ hf => hf.locallyConnectedSpace
  refine isSeifertFibred_of_invariant hC.isOpen_compl.connectedComponentIn fun z w w' t h => ?_
  have hsub : (fun v => ((z, v), t)) '' univ ⊆ Cᶜ := by
    rintro _ ⟨v, -, rfl⟩ hv
    exact connectedComponentIn_subset _ _ h (hinv _ _ _ _ hv)
  rw [connectedComponentIn_eq h]
  exact (isPreconnected_univ.image _ (by fun_prop)).subset_connectedComponentIn
    ⟨w, trivial, rfl⟩ hsub ⟨w', trivial, rfl⟩

/-- The graph torus of a function of the first angle. -/
def graphTorus (g : C(Circle, ℝ)) : Set (Torus × ℝ) := {p | p.2 = g p.1.1}

lemma isClosed_graphTorus (g : C(Circle, ℝ)) : IsClosed (graphTorus g) :=
  isClosed_eq continuous_snd (g.continuous.comp (continuous_fst.comp continuous_fst))

/-- The horizontal torus at height `c`. -/
def horizontalTorus (c : ℝ) : Set (Torus × ℝ) := graphTorus (ContinuousMap.const Circle c)

/-- The real part on the circle. -/
def circleRe : C(Circle, ℝ) := ⟨fun z => (z : ℂ).re, by fun_prop⟩

/-- The graph torus projects homeomorphically onto the torus. -/
def graphTorusHomeomorph (g : C(Circle, ℝ)) : graphTorus g ≃ₜ Torus where
  toFun p := p.1.1
  invFun x := ⟨(x, g x.1), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun :=
    (continuous_id.prodMk (g.continuous.comp continuous_fst)).subtype_mk _

/-- Graph tori are two-sided. -/
theorem isTwoSided_graphTorus (g : C(Circle, ℝ)) : IsTwoSided (graphTorus g) := by
  let shear : Torus × ℝ ≃ₜ Torus × ℝ :=
    { toFun := fun p => (p.1, p.2 + g p.1.1)
      invFun := fun p => (p.1, p.2 - g p.1.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨shear ∘ Prod.map (graphTorusHomeomorph g) Subtype.val, shear.isOpenEmbedding.comp
    ((graphTorusHomeomorph g).isOpenEmbedding.prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal)), fun x => ?_⟩
  exact Prod.ext rfl ((zero_add _).trans x.2.symm)

/-- Graph tori are π₁-injective. -/
theorem isPi1Injective_graphTorus (g : C(Circle, ℝ)) : IsPi1Injective (graphTorus g) := by
  refine IsPi1Injective.of_retraction ⟨fun p => (graphTorusHomeomorph g).symm p.1, by fun_prop⟩
    fun x => ?_
  exact (graphTorusHomeomorph g).symm_apply_apply x

lemma manifoldBoundary_thickTorus : manifoldBoundary 3 (Torus × ℝ) = ∅ := by
  simp [manifoldBoundary, manifoldInterior_thickTorus]

end Canon
