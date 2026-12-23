/-
The skein algebra of smooth curve diagrams maps to the skein algebra of sets of points.
-/
import Canon.Lemmas.SharedLemmasB.CrossinglessIsotopy
import Canon.Lemmas.SharedLemmasB.CurveDiagramPoints
import Canon.Lemmas.SharedLemmasB.ReductionPictures
import Canon.Lemmas.SharedLemmasB.RoundSmoothing
import Canon.Lemmas.MarkedSurface.DiskTangle.Alexander
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# The skein algebra of a marked surface at `q = 1`, twice

Thurston's skein algebra of a marked surface is in the library twice: `Kauffman.DiagramSkeinAlgebra`
is spanned by families of smooth parametrised curves, `MarkedSurface.SkeinAlgebra` by sets of points
with local models.

## Main statements

* `SharedLemmasB.SkeinAlgebraPoints.mk_support_eq_add`: relation (C) for the sets of points.
* `SharedLemmasB.SkeinAlgebraPoints.existsUnique_linearMap`: one linear map from the first algebra to
  the second one sends every diagram to the set of its points.
-/

open Set Metric Topology MarkedSurface CurveDiagram
open scoped Manifold ContDiff

namespace SharedLemmasB.SkeinAlgebraPoints

section Disc

variable {S : Type*} [TopologicalSpace S] {e : closedBall (0 : ℂ) 1 → S}

/-- The open part of an embedded disc as the domain of a chart. -/
theorem exists_chart (he : IsEmbedding e) (ho : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1})) :
    ∃ E : OpenPartialHomeomorph S ℂ, E.source = e '' {z | ‖(z : ℂ)‖ < 1} ∧ E.target = ball 0 2 ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → E (e z) = 2 * z := by
  let ι : ball (0 : ℂ) 1 → S := fun z => e ⟨z, ball_subset_closedBall z.2⟩
  have hr : range ι = e '' {z | ‖(z : ℂ)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨he.comp ?_, hr ▸ ho⟩
    exact .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
  have hball : IsOpenEmbedding (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    isOpen_ball.isOpenEmbedding_subtypeVal
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  refine ⟨((hι.toOpenPartialHomeomorph ι).symm.trans
    (hball.toOpenPartialHomeomorph _)).transHomeomorph (Homeomorph.mulLeft₀ 2 two_ne_zero),
    ?_, ?_, fun z hz => ?_⟩
  · simp [hr]
  · ext w
    have h : 2⁻¹ * ‖w‖ < 1 ↔ ‖w‖ < 2 := by constructor <;> intro h <;> linarith
    simpa using h
  · have h1 := (hι.toOpenPartialHomeomorph ι).left_inv (mem_univ ⟨z, mem_ball_zero_iff.2 hz⟩)
    change 2 * (((hι.toOpenPartialHomeomorph ι).symm (e z) : ball (0 : ℂ) 1) : ℂ) = 2 * z
    exact congrArg (fun w : ball (0 : ℂ) 1 => 2 * (w : ℂ)) h1

/-- An embedded disc without its boundary circle. -/
theorem range_diff_image (he : IsEmbedding e) :
    range e \ e '' {z | ‖(z : ℂ)‖ = 1} = e '' {z | ‖(z : ℂ)‖ < 1} := by
  rw [← image_univ, ← image_sdiff he.injective]
  congr 1
  ext z
  have hz := mem_closedBall_zero_iff.1 z.2
  exact ⟨fun h => lt_of_le_of_ne hz h.2, fun h => ⟨mem_univ z, ne_of_lt h⟩⟩

/-- The points of a set in the open disc, when its picture is known. -/
theorem mem_iff_of_inter_eq (he : IsEmbedding e) {K : Set S} {A : Set ℂ}
    (hK : K ∩ e '' {z | ‖(z : ℂ)‖ < 1} = e '' {z | ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ A})
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) : e z ∈ K ↔ (z : ℂ) ∈ A := by
  constructor
  · intro h
    obtain ⟨w, hw, hwz⟩ := hK.subset ⟨h, mem_image_of_mem e hz⟩
    exact he.injective hwz ▸ hw.2
  · exact fun h => (hK.symm.subset (mem_image_of_mem e ⟨hz, h⟩)).1

/-- A homeomorphism that fixes the points off a set carries every set to one with the same points
there. -/
theorem image_diff_eq {O K : Set S} {u : S ≃ₜ S} (hu : ∀ x ∉ O, u x = x) : u '' K \ O = K \ O := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have hyO : y ∉ O := fun hyO => hx (apply_mem_of_forall_notMem u hu hyO)
    exact ⟨(hu y hyO).symm ▸ hy, hx⟩
  · exact fun hx => ⟨⟨x, hx.1, hu x hx.2⟩, hx.2⟩

/-- A homeomorphism of the disc that carries a picture to a smoothing of the cross extends to the
space. -/
theorem exists_homeomorph_of_smoothing [T2Space S] (he : IsEmbedding e)
    (ho : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1})) {K : Set S} {A : Set ℂ} {ε : ℝ}
    (hK : K ∩ e '' {z | ‖(z : ℂ)‖ < 1} = e '' {z | ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ A})
    (hk : ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (2 * (k z : ℂ) ∈ smoothing ε ↔ (z : ℂ) ∈ A)) :
    ∃ u : S ≃ₜ S, (∀ x ∉ e '' {z | ‖(z : ℂ)‖ < 1}, u x = x) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (e z ∈ u '' K ↔ 2 * (z : ℂ) ∈ smoothing ε) := by
  obtain ⟨k, hk1, hk⟩ := hk
  have hO := range_diff_image he
  obtain ⟨u, hu, hu1⟩ := exists_homeomorph_of_isEmbedding_closedBall e he (hO ▸ ho) k hk1
  rw [hO] at hu1
  refine ⟨u, hu1, fun z hz => ?_⟩
  have h1 : ‖(k.symm z : ℂ)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (k.symm z).2) fun h => hz.ne ?_
    have h2 := hk1 _ h
    rw [k.apply_symm_apply] at h2
    rwa [h2]
  have h2 : e z = u (e (k.symm z)) := by rw [hu, k.apply_symm_apply]
  have h3 := hk _ h1
  rw [k.apply_symm_apply] at h3
  rw [h2, u.injective.mem_set_image, h3, mem_iff_of_inter_eq he hK h1]

end Disc

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {D D₁ D₂ D' : CurveDiagram (𝓡∂ 2) S P} {e : closedBall (0 : ℂ) 1 → S}

/-- **Relation (C)** for the sets of points. -/
theorem mk_support_eq_add [SecondCountableTopology S]
    (h₁ : D.Replaces e ∅ crossPicture (smoothingPicture (1 + Complex.I)) D₁)
    (h₂ : D.Replaces e ∅ crossPicture (smoothingPicture (1 - Complex.I)) D₂) :
    SkeinAlgebra.mk ↑P D.support =
      SkeinAlgebra.mk ↑P D₁.support + SkeinAlgebra.mk ↑P D₂.support := by
  have hD := CurveDiagramPoints.isCurveDiagram_points D
  have hD₁ := CurveDiagramPoints.isCurveDiagram_points D₁
  have hD₂ := CurveDiagramPoints.isCurveDiagram_points D₂
  have hout₁ := ReductionPictures.diff_eq_diff (by simp) hD hD₁ h₁
  have hout₂ := ReductionPictures.diff_eq_diff (by simp) hD hD₂ h₂
  obtain ⟨⟨he, heP, heD⟩, ⟨-, -, heD₁⟩, -⟩ := h₁
  obtain ⟨-, ⟨-, -, heD₂⟩, -⟩ := h₂
  have ho := ReductionPictures.isOpen_image_ball he
  obtain ⟨E, hEs, hEt, hE⟩ := exists_chart he ho
  obtain ⟨u₁, hu₁, hK₁⟩ := exists_homeomorph_of_smoothing he ho heD₁
    RoundSmoothing.exists_homeomorph_smoothing
  obtain ⟨u₂, hu₂, hK₂⟩ := exists_homeomorph_of_smoothing he ho heD₂
    RoundSmoothing.exists_homeomorph_smoothing_neg
  have hO := range_diff_image he
  have hdisk : IsDisk (range e) (e '' {z | ‖(z : ℂ)‖ = 1}) := ⟨e, he, rfl, rfl⟩
  have hmark : ∀ x ∈ range e, x ∉ (P : Set S) := fun x hx hxP => by
    obtain ⟨z, hz, -⟩ := heP.subset ⟨hxP, hx⟩
    exact hz
  have hiso : ∀ u : S ≃ₜ S, (∀ x ∉ e '' {z | ‖(z : ℂ)‖ < 1}, u x = x) → ∀ K : Set S,
      AmbientIsotopic ↑P K (u '' K) := fun u hu K =>
    hdisk.ambientIsotopic_image (hO ▸ ho) (fun x hx => absurd hx.2 (hmark x hx.1)) u
      (fun x hx => hu x (hO ▸ hx)) K
  have hpic : ∀ {K : Set S} {A : Set ℂ}, (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      (e z ∈ K ↔ 2 * (z : ℂ) ∈ A)) → E '' (K ∩ E.source) = A ∩ E.target := fun {K A} h => by
    rw [image_inter_source_eq_iff, hEs]
    rintro _ ⟨z, hz, rfl⟩
    rw [hE z hz]
    exact h z hz
  have hres : IsResolution ↑P D.support (e ⟨0, by simp⟩) (u₁ '' D₁.support) (u₂ '' D₂.support) := by
    refine ⟨E, hEs ▸ ⟨_, by simp, rfl⟩, (hE _ (by simp)).trans (by simp), fun z hz => ?_,
      fun x hx => ?_, hpic fun z hz => ?_, hpic hK₁, hpic hK₂, ?_, ?_⟩
    · rw [hEt, mem_ball_zero_iff]
      exact ((Complex.norm_le_abs_re_add_abs_im z).trans hz).trans_lt one_lt_two
    · exact absurd hx.2 (hmark x (image_subset_range _ _ (hEs ▸ hx.1)))
    · rw [mem_iff_of_inter_eq he heD hz, crossPicture, MarkedSurface.cross]
      simp
    · rw [hEs, image_diff_eq hu₁, hout₁]
    · rw [hEs, image_diff_eq hu₂, hout₂]
  have hL := hres.isCurveDiagram_left hD
  have hR := hres.isCurveDiagram_right hD
  rw [SkeinAlgebra.mk_eq_add_of_isResolution hD hL hR hres,
    SkeinAlgebra.mk_eq_of_ambientIsotopic hD₁ hL (hiso u₁ hu₁ _),
    SkeinAlgebra.mk_eq_of_ambientIsotopic hD₂ hR (hiso u₂ hu₂ _)]

/-- A diagram that replaces a loop by nothing has the points off the open disc. -/
theorem support_eq_diff {Q A : Set ℂ} (hQ : ∀ z ∈ Q, ‖z‖ < 1) (h : D.Replaces e Q A ∅ D') :
    D'.support = D.support \ e '' {z | ‖(z : ℂ)‖ < 1} := by
  rw [← ReductionPictures.diff_eq_diff hQ (CurveDiagramPoints.isCurveDiagram_points D)
    (CurveDiagramPoints.isCurveDiagram_points D') h, eq_comm, sdiff_eq_left,
    disjoint_iff_inter_eq_empty, h.2.1.2.2]
  simp

/-- **Relation (U)** for the sets of points. -/
theorem mk_support_eq_neg_two_mul (h : D.Replaces e ∅ circlePicture ∅ D') :
    SkeinAlgebra.mk ↑P D.support = -2 * SkeinAlgebra.mk ↑P D'.support := by
  refine SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval
    (CurveDiagramPoints.isCurveDiagram_points D) (CurveDiagramPoints.isCurveDiagram_points D') ?_
  rw [support_eq_diff (by simp) h]
  simpa using ReductionPictures.isLoopRemoval (empty_subset _) h.1

/-- **Relation (P)** for the sets of points. -/
theorem mk_support_eq_two_mul (h : D.Replaces e {0} circlePicture ∅ D') :
    SkeinAlgebra.mk ↑P D.support = 2 * SkeinAlgebra.mk ↑P D'.support := by
  refine SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (p := e ⟨0, by simp⟩)
    (CurveDiagramPoints.isCurveDiagram_points D) (CurveDiagramPoints.isCurveDiagram_points D') ?_
  rw [support_eq_diff (by simp) h]
  convert ReductionPictures.isLoopRemoval Subset.rfl h.1
  rw [← image_singleton]
  congr 1
  ext z
  exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩

/-- The class of the set of points of a diagram does not change under ambient isotopy. -/
theorem mk_support_eq (h : D.AmbientIsotopic D') :
    SkeinAlgebra.mk ↑P D.support = SkeinAlgebra.mk ↑P D'.support := by
  obtain ⟨φ, hφ, h0, hP, h1⟩ := h
  exact SkeinAlgebra.mk_eq_of_ambientIsotopic (CurveDiagramPoints.isCurveDiagram_points D)
    (CurveDiagramPoints.isCurveDiagram_points D') ⟨φ, hφ, h0, hP, h1.support_eq.symm⟩

variable (S P) in
/-- **The skein algebra of smooth diagrams maps to the skein algebra of sets of points**: one linear
map sends the class of every diagram to the class of the set of its points. -/
theorem existsUnique_linearMap [SecondCountableTopology S] :
    ∃! F : Kauffman.DiagramSkeinAlgebra (𝓡∂ 2) S P →ₗ[ℤ] SkeinAlgebra (P : Set S),
      ∀ D, F (Kauffman.diagramSkeinClass D) = SkeinAlgebra.mk ↑P D.support := by
  let f : AmbientClass (𝓡∂ 2) S P → SkeinAlgebra (P : Set S) :=
    Quot.lift (fun D => SkeinAlgebra.mk ↑P D.support) fun _ _ h => mk_support_eq h
  have hf : ∀ D : CurveDiagram (𝓡∂ 2) S P, f D.ambientClass = SkeinAlgebra.mk ↑P D.support :=
    fun D => rfl
  have hle : Kauffman.curveSkeinRelations (𝓡∂ 2) S P ≤
      LinearMap.ker (Finsupp.linearCombination ℤ f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, z, ⟨e, h⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, Finsupp.linearCombination_single,
      one_smul, hf]
    rcases h with ⟨D₁, D₂, h₁, h₂, rfl⟩ | ⟨D', h, rfl⟩ | ⟨D', h, rfl⟩ | ⟨D', h, rfl⟩
    · rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, hf, hf, mk_support_eq_add h₁ h₂]
    · rw [Finsupp.linearCombination_single, hf, mk_support_eq_neg_two_mul h, zsmul_eq_mul]
      norm_num
    · rw [Finsupp.linearCombination_single, hf, mk_support_eq_two_mul h, zsmul_eq_mul]
      norm_num
    · rw [map_zero]
      exact SkeinAlgebra.mk_eq_zero_of_hasMonogon (CurveDiagramPoints.isCurveDiagram_points D)
        (ReductionPictures.hasMonogon
          (CurveDiagramPoints.isCurveDiagram_points D).isCompact.isClosed h.1)
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination ℤ f) hle, fun D => ?_, fun F hF => ?_⟩
  · change Finsupp.linearCombination ℤ f (Finsupp.single D.ambientClass 1) = _
    rw [Finsupp.linearCombination_single, one_smul, hf]
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    obtain ⟨D, rfl⟩ := Quot.exists_rep x
    refine (hF D).trans ?_
    change _ = Finsupp.linearCombination ℤ f (Finsupp.single D.ambientClass 1)
    rw [Finsupp.linearCombination_single, one_smul, hf]

end SharedLemmasB.SkeinAlgebraPoints
