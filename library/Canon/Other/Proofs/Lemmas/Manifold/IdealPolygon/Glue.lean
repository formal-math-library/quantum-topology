import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscHalves

/-!
# Gluing two polygons along a side

Two disjoint polygons that run along one arc with the same parameter form one polygon, of which
they are the upper and the lower half.
-/

noncomputable section

open scoped Real
open Set Metric Function

namespace Canon

namespace PolygonChart

variable {S : MarkedSurface}

/-- A polygon precomposed with a norm preserving homeomorphism of the plane. -/
def reparam (χ : PolygonChart S) (R : ℂ ≃ₜ ℂ) (hR : ∀ x, ‖R x‖ = ‖x‖) : PolygonChart S where
  toFun := χ.toFun ∘ R
  continuousOn := χ.continuousOn.comp R.continuous.continuousOn fun x hx => by simpa [hR] using hx
  injOn := χ.injOn.comp R.injective.injOn fun x hx => by simpa [hR] using hx
  isOpen_image := by rw [image_comp, (image_ball_of_norm_eq hR).1]; exact χ.isOpen_image
  sphere_notMem z hz := by
    rw [image_comp, (image_ball_of_norm_eq hR).1]
    exact χ.sphere_notMem (R z) (by simpa [hR] using hz)
  marked_notMem := by rw [image_comp, (image_ball_of_norm_eq hR).1]; exact χ.marked_notMem
  finite_corners := (χ.finite_corners.preimage R.injective.injOn).subset fun z hz =>
    ⟨by simpa [hR] using hz.1, hz.2⟩

/-- Precomposing does not change the open polygon. -/
lemma region_reparam (χ : PolygonChart S) (R : ℂ ≃ₜ ℂ) (hR : ∀ x, ‖R x‖ = ‖x‖) :
    (χ.reparam R hR).region = χ.region :=
  (image_comp χ.toFun R _).trans (congrArg (χ.toFun '' ·) (image_ball_of_norm_eq hR).1)

/-- Two polygons with disjoint open parts which traverse the arc `a` along the first half of the
circle with the same parameter are glued to one polygon. Its open part is theirs with the open arc,
its diameter is the arc, and the rest of the boundary of the first polygon lies above, that of the
second below. -/
theorem exists_glue (χ₁ χ₂ : PolygonChart S) (a : ℝ → S.carrier)
    (ha : InjOn a (Ioo 0 1)) (ham : ∀ s ∈ Ioo (0 : ℝ) 1, a s ∉ S.marked)
    (ha₁ : ∀ s ∈ Icc (0 : ℝ) 1, χ₁.toFun (Circle.exp (π * s)) = a s)
    (ha₂ : ∀ s ∈ Icc (0 : ℝ) 1, χ₂.toFun (Circle.exp (π * s)) = a s)
    (hd : Disjoint χ₁.region χ₂.region)
    (hout₁ : ∀ s ∈ Icc (0 : ℝ) 1,
      χ₁.toFun (Circle.exp (π * (1 + s))) ∉ χ₁.region ∪ χ₂.region ∪ a '' Ioo 0 1)
    (hout₂ : ∀ s ∈ Icc (0 : ℝ) 1,
      χ₂.toFun (Circle.exp (π * (1 + s))) ∉ χ₁.region ∪ χ₂.region ∪ a '' Ioo 0 1)
    (hopen : IsOpen (χ₁.region ∪ χ₂.region ∪ a '' Ioo 0 1)) :
    ∃ χ : PolygonChart S, χ.region = χ₁.region ∪ χ₂.region ∪ a '' Ioo 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, χ.toFun (1 - 2 * s) = a s ∧
        χ.toFun (Circle.exp (π * (1 - s))) = χ₁.toFun (Circle.exp (π * (1 + s))) ∧
        χ.toFun (Circle.exp (π * (1 + s))) = χ₂.toFun (Circle.exp (π * (1 + s)))) ∧
      ∃ e₁ e₂ : ℂ → ℂ,
        (ContinuousOn e₁ (closedBall 0 1) ∧ InjOn e₁ (closedBall 0 1) ∧
          MapsTo e₁ (ball 0 1) (ball 0 1) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, χ.toFun (e₁ z) = χ₁.toFun z) ∧
        (ContinuousOn e₂ (closedBall 0 1) ∧ InjOn e₂ (closedBall 0 1) ∧
          MapsTo e₂ (ball 0 1) (ball 0 1) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, χ.toFun (e₂ z) = χ₂.toFun z) ∧
        e₁ '' closedBall 0 1 ∪ e₂ '' closedBall 0 1 = closedBall 0 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          (e₁ (Circle.exp (π * s)) = 1 - 2 * s ∧ e₂ (Circle.exp (π * s)) = 1 - 2 * s) ∧
          e₁ (Circle.exp (π * (1 + s))) = Circle.exp (π * (1 - s)) ∧
          e₂ (Circle.exp (π * (1 + s))) = Circle.exp (π * (1 + s)) := by
  classical
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, hb₁⟩, ⟨hc₂, hi₂, hb₂⟩, hK, hI, hP⟩ := exists_halves
  set D := closedBall (0 : ℂ) 1 with hD
  have hcb : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ D := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  let F : ℂ → S.carrier := fun x => if x ∈ P₁ '' D then χ₁.toFun (invFunOn P₁ D x)
    else χ₂.toFun (invFunOn P₂ D x)
  have h₁ : ∀ z ∈ D, F (P₁ z) = χ₁.toFun z := fun z hz => by
    simp only [F, if_pos (mem_image_of_mem P₁ hz), hi₁.leftInvOn_invFunOn hz]
  have h₂ : ∀ z ∈ D, F (P₂ z) = χ₂.toFun z := fun z hz => by
    by_cases h : P₂ z ∈ P₁ '' D
    · obtain ⟨s, hs, e⟩ := hI ⟨h, mem_image_of_mem _ hz⟩
      have hz₂ : z = Circle.exp (π * s) := hi₂ hz (hcb _) (e.symm.trans (hP s hs).1.2.symm)
      have e₁ : P₂ z = P₁ (Circle.exp (π * s)) := e.symm.trans (hP s hs).1.1.symm
      rw [e₁, h₁ _ (hcb _), hz₂, ha₁ s hs, ha₂ s hs]
    · simp only [F, if_neg h, hi₂.leftInvOn_invFunOn hz]
  have hsub : ∀ x ∈ D, ∃ z ∈ D, x = P₁ z ∨ x = P₂ z := fun x hx => by
    rcases (hK.symm ▸ hx : x ∈ P₁ '' D ∪ P₂ '' D) with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    exacts [⟨z, hz, .inl rfl⟩, ⟨z, hz, .inr rfl⟩]
  have hcases : ∀ z ∈ D, z ∈ ball (0 : ℂ) 1 ∨ (∃ s ∈ Icc (0 : ℝ) 1, z = Circle.exp (π * s)) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, z = Circle.exp (π * (1 + s)) := fun z hz => by
    rw [hD, ← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact .inl hz
    · obtain ⟨x, hx, he⟩ := exists_exp_pi_mul_eq ⟨z, hz⟩
      have he' : z = Circle.exp (π * x) := (congrArg Subtype.val he).symm
      rcases le_or_gt x 1 with h | h
      · exact .inr (.inl ⟨x, ⟨hx.1, h⟩, he'⟩)
      · exact .inr (.inr ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, by rw [he']; ring_nf⟩)
  have hdiam : ∀ s ∈ Icc (0 : ℝ) 1, F (1 - 2 * s) = a s := fun s hs => by
    rw [← (hP s hs).1.1, h₁ _ (hcb _), ha₁ s hs]
  have hdball : ∀ s ∈ Ioo (0 : ℝ) 1, (1 : ℂ) - 2 * s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff, show (1 : ℂ) - 2 * s = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  -- the points of the open disc
  have hball : ∀ x ∈ ball (0 : ℂ) 1, (∃ z ∈ ball (0 : ℂ) 1, x = P₁ z) ∨
      (∃ z ∈ ball (0 : ℂ) 1, x = P₂ z) ∨ ∃ s ∈ Ioo (0 : ℝ) 1, x = 1 - 2 * s := by
    intro x hx
    have hex : ∀ t : ℝ, (Circle.exp t : ℂ) ∉ ball (0 : ℂ) 1 := fun t => by
      rw [mem_ball_zero_iff, Circle.norm_coe]; exact lt_irrefl _
    have hmid : ∀ s ∈ Icc (0 : ℝ) 1, x = 1 - 2 * s → s ∈ Ioo (0 : ℝ) 1 := fun s hs e => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · simp [e] at hx
      · norm_num [e] at hx
      · exact h
    obtain ⟨z, hz, e | e⟩ := hsub x (ball_subset_closedBall hx) <;>
      rcases hcases z hz with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact .inl ⟨z, h, e⟩
    · have e' : x = 1 - 2 * s := e.trans (hP s hs).1.1
      exact .inr (.inr ⟨s, hmid s hs e', e'⟩)
    · exact absurd (e.trans (hP s hs).2.1 ▸ hx) (hex _)
    · exact .inr (.inl ⟨z, h, e⟩)
    · have e' : x = 1 - 2 * s := e.trans (hP s hs).1.2
      exact .inr (.inr ⟨s, hmid s hs e', e'⟩)
    · exact absurd (e.trans (hP s hs).2.2 ▸ hx) (hex _)
  have hreg : F '' ball 0 1 = χ₁.region ∪ χ₂.region ∪ a '' Ioo 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hball x hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨s, hs, rfl⟩
      · exact .inl (.inl (by rw [h₁ z (ball_subset_closedBall hz)]; exact mem_image_of_mem _ hz))
      · exact .inl (.inr (by rw [h₂ z (ball_subset_closedBall hz)]; exact mem_image_of_mem _ hz))
      · exact .inr ⟨s, hs, (hdiam s (Ioo_subset_Icc_self hs)).symm⟩
    · rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨s, hs, rfl⟩)
      · exact ⟨P₁ z, hb₁ hz, h₁ z (ball_subset_closedBall hz)⟩
      · exact ⟨P₂ z, hb₂ hz, h₂ z (ball_subset_closedBall hz)⟩
      · exact ⟨_, hdball s hs, hdiam s (Ioo_subset_Icc_self hs)⟩
  have hnot : ∀ s ∈ Ioo (0 : ℝ) 1, a s ∉ χ₁.region ∧ a s ∉ χ₂.region := fun s hs =>
    ⟨ha₁ s (Ioo_subset_Icc_self hs) ▸ χ₁.sphere_notMem _ (mem_sphere_zero_iff_norm.2
        (Circle.norm_coe _)),
      ha₂ s (Ioo_subset_Icc_self hs) ▸ χ₂.sphere_notMem _ (mem_sphere_zero_iff_norm.2
        (Circle.norm_coe _))⟩
  have hinj : InjOn F (ball 0 1) := by
    intro x hx y hy e
    rcases hball x hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      rcases hball y hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      (try rw [h₁ z (ball_subset_closedBall hz)] at e) <;>
      (try rw [h₂ z (ball_subset_closedBall hz)] at e) <;>
      (try rw [hdiam s (Ioo_subset_Icc_self hs)] at e) <;>
      (try rw [h₁ w (ball_subset_closedBall hw)] at e) <;>
      (try rw [h₂ w (ball_subset_closedBall hw)] at e) <;>
      (try rw [hdiam t (Ioo_subset_Icc_self ht)] at e)
    · rw [χ₁.injOn hz hw e]
    · exact absurd ⟨w, hw, e.symm⟩ (disjoint_left.1 hd ⟨z, hz, rfl⟩)
    · exact absurd ⟨z, hz, e⟩ (hnot t ht).1
    · exact absurd ⟨z, hz, e⟩ (disjoint_left.1 hd ⟨w, hw, rfl⟩)
    · rw [χ₂.injOn hz hw e]
    · exact absurd ⟨z, hz, e⟩ (hnot t ht).2
    · exact absurd ⟨w, hw, e.symm⟩ (hnot s hs).1
    · exact absurd ⟨w, hw, e.symm⟩ (hnot s hs).2
    · rw [ha hs ht e]
  have hsph : ∀ x ∈ sphere (0 : ℂ) 1, (∃ s ∈ Icc (0 : ℝ) 1, x = Circle.exp (π * (1 - s)) ∧
        F x = χ₁.toFun (Circle.exp (π * (1 + s)))) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, x = Circle.exp (π * (1 + s)) ∧
        F x = χ₂.toFun (Circle.exp (π * (1 + s))) := by
    intro x hx
    obtain ⟨r, hr, he⟩ := exists_exp_pi_mul_eq ⟨x, hx⟩
    have he' : x = Circle.exp (π * r) := (congrArg Subtype.val he).symm
    rcases le_or_gt r 1 with h | h
    · have hs : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.1]⟩
      have e : x = Circle.exp (π * (1 - (1 - r))) := by rw [he']; ring_nf
      exact .inl ⟨1 - r, hs, e, by rw [e, ← (hP _ hs).2.1, h₁ _ (hcb _)]⟩
    · have hs : r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
      have e : x = Circle.exp (π * (1 + (r - 1))) := by rw [he']; ring_nf
      exact .inr ⟨r - 1, hs, e, (congrArg F (e.trans (hP _ hs).2.2.symm)).trans (h₂ _ (hcb _))⟩
  have hcont : ContinuousOn F D := by
    have hcl : ∀ P : ℂ → ℂ, ContinuousOn P D → IsClosed (P '' D) := fun P hP =>
      ((isCompact_closedBall _ _).image_of_continuousOn hP).isClosed
    have hinv : ∀ P : ℂ → ℂ, ∀ χ : PolygonChart S, ContinuousOn P D → InjOn P D →
        ContinuousOn (χ.toFun ∘ invFunOn P D) (P '' D) := fun P χ hP hi =>
      χ.continuousOn.comp (continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hP hi)
        fun x hx => invFunOn_mem hx
    rw [← hK]
    refine ((hinv P₁ χ₁ hc₁ hi₁).congr ?_).union_of_isClosed ((hinv P₂ χ₂ hc₂ hi₂).congr ?_)
      (hcl _ hc₁) (hcl _ hc₂)
    · rintro _ ⟨z, hz, rfl⟩
      rw [h₁ z hz, comp_apply, hi₁.leftInvOn_invFunOn hz]
    · rintro _ ⟨z, hz, rfl⟩
      rw [h₂ z hz, comp_apply, hi₂.leftInvOn_invFunOn hz]
  let χ : PolygonChart S :=
    { toFun := F
      continuousOn := hcont
      injOn := hinj
      isOpen_image := hreg ▸ hopen
      sphere_notMem := fun x hx => by
        rw [hreg]
        rcases hsph x hx with ⟨s, hs, -, e⟩ | ⟨s, hs, -, e⟩
        exacts [e ▸ hout₁ s hs, e ▸ hout₂ s hs]
      marked_notMem := fun p hp h => by
        rw [hreg] at h
        rcases h with (h | h) | ⟨s, hs, rfl⟩
        exacts [χ₁.marked_notMem p hp h, χ₂.marked_notMem p hp h, ham s hs hp]
      finite_corners := by
        refine ((χ₁.finite_corners.image P₁).union (χ₂.finite_corners.image P₂)).subset ?_
        intro x hx
        have hw : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
          mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
        rcases hsph x hx.1 with ⟨s, hs, e, hF⟩ | ⟨s, hs, e, hF⟩
        · exact .inl ⟨_, ⟨hw _, hF ▸ hx.2⟩, (hP s hs).2.1.trans e.symm⟩
        · exact .inr ⟨_, ⟨hw _, hF ▸ hx.2⟩, (hP s hs).2.2.trans e.symm⟩ }
  refine ⟨χ, hreg, fun s hs => ⟨hdiam s hs, ?_, ?_⟩, P₁, P₂, ⟨hc₁, hi₁, hb₁, h₁⟩,
    ⟨hc₂, hi₂, hb₂, h₂⟩, hK, hP⟩
  · show F _ = _
    rw [← (hP s hs).2.1, h₁ _ (hcb _)]
  · exact (congrArg F (hP s hs).2.2.symm).trans (h₂ _ (hcb _))

end PolygonChart

end Canon

end
