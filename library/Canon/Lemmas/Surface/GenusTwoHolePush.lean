/-
The boundary circle of a hole of the standard surface of genus two can be pushed off itself.
-/
import Canon.Lemmas.Surface.GenusTwoHoleTwist
import Canon.Lemmas.Surface.GenusTwoHumphries
import Canon.Lemmas.Surface.Intersection

/-!
# Pushing a circle along an embedded annulus

An isotopy of the closed annulus `Circle × [0, 1]` that slides the heights and fixes the two
boundary circles extends by the identity through an embedding with invertible differential.
Applied to the tube round the second hole of the standard surface of genus two it moves the
boundary circle of the hole off itself.

## Main results

* `Surface.HoleTwist.geometricIntersection_holeLoop_self`: the boundary circle of the second
  hole has intersection number zero with itself.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface.HoleTwist

open StandardModel Hyperelliptic GenusTwo

/-- The slide `t ↦ (1 + s) t / (1 + s t)` of the heights. -/
def slide (s : unitInterval) : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun t := ⟨(1 + s) * t / (1 + s * t), by
    have hs := s.2.1
    have h0 := t.2.1
    have h1 := t.2.2
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith⟩
  invFun t := ⟨t / (1 + s - s * t), by
    have hs := s.2.1
    have h0 := t.2.1
    have h1 := t.2.2
    have : (0 : ℝ) < 1 + s - s * t := by nlinarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_one this]
    nlinarith⟩
  left_inv t := by
    have hs := s.2.1
    have h0 := t.2.1
    have h1 : (1 + (s : ℝ) * t) ≠ 0 := by positivity
    have h2 : (1 + (s : ℝ)) ≠ 0 := by positivity
    apply Subtype.ext
    dsimp only
    rw [show (1 + (s : ℝ)) - s * ((1 + s) * t / (1 + s * t)) = (1 + s) / (1 + s * t) by
      field_simp
      ring]
    field_simp
  right_inv t := by
    have hs := s.2.1
    have h0 := t.2.1
    have h1 := t.2.2
    have h2 : (1 + (s : ℝ) - s * t) ≠ 0 := by nlinarith
    have h3 : (1 + (s : ℝ)) ≠ 0 := by positivity
    apply Subtype.ext
    dsimp only
    rw [show 1 + (s : ℝ) * (t / (1 + s - s * t)) = (1 + s) / (1 + s - s * t) by
      field_simp
      ring]
    field_simp
  continuous_toFun := Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop)
    fun t => by have := s.2.1; have := t.2.1; positivity) _
  continuous_invFun := Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop)
    fun t => by have := s.2.1; have := t.2.1; have := t.2.2; nlinarith) _

/-- The slide is continuous in the parameter and the height together. -/
theorem continuous_slide : Continuous fun q : unitInterval × Icc (0 : ℝ) 1 => slide q.1 q.2 := by
  refine Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_) _
  have := q.1.2.1
  have := q.2.2.1
  positivity

/-- The slide moves only the heights strictly between the two ends. -/
theorem slide_eq_self (s : unitInterval) {t : Icc (0 : ℝ) 1}
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : slide s t = t := by
  apply Subtype.ext
  show (1 + (s : ℝ)) * t / (1 + s * t) = t
  rcases ht with h | h <;> rw [h]
  · simp
  · rw [mul_one, mul_one, div_self (by have := s.2.1; positivity)]

/-- The interior points of the tube are interior points of its image. -/
theorem mem_interior_range_tube {p : Circle × Icc (0 : ℝ) 1} (h0 : 0 < (p.2 : ℝ))
    (h1 : (p.2 : ℝ) < 1) : tube p ∈ interior (range tube) := by
  have hloc := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint contMDiff_tube
    (AnnulusExtension.isInteriorPoint_annulus h0 h1) (bijective_mfderiv_tube p)
  refine interior_maximal ?_ hloc.localInverse.open_source hloc.localInverse_mem_source
  exact fun x hx => ⟨hloc.localInverse x, hloc.localInverse_right_inv hx⟩

/-- A map is continuous on the image of an embedding when its composite with the embedding is
continuous. -/
theorem continuousOn_range_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {i : A → B} (hi : IsEmbedding i) {f : B → C} (h : Continuous (f ∘ i)) :
    ContinuousOn f (range i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (h.comp hi.toHomeomorph.symm.continuous).congr fun x => ?_
  show f (i (hi.toHomeomorph.symm x)) = f x.1
  rw [show i (hi.toHomeomorph.symm x) = x.1 from
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply x)]

/-- Sliding the heights of the tube, extended by the identity, is continuous. -/
theorem continuous_extend_slide {T : Type*} [TopologicalSpace T]
    (Φ : T → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (hΦ : Continuous fun q : T × Icc (0 : ℝ) 1 => Φ q.1 q.2)
    (hfix : ∀ (s : T) (t : Icc (0 : ℝ) 1), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) → Φ s t = t) :
    Continuous fun q : T × standard 2 =>
      AnnulusExtension.extend tube (fun p => (p.1, Φ q.1 p.2)) q.2 := by
  have he : IsClosedEmbedding tube :=
    contMDiff_tube.continuous.isClosedEmbedding injective_tube
  let A : Set (T × standard 2) := Prod.snd ⁻¹' range tube
  let B : Set (T × standard 2) := Prod.snd ⁻¹' (interior (range tube))ᶜ
  have hAB : A ∪ B = univ := eq_univ_of_forall fun q => by
    by_cases h : q.2 ∈ range tube
    exacts [Or.inl h, Or.inr fun hi => h (interior_subset hi)]
  have hA : IsClosed A := he.isClosed_range.preimage continuous_snd
  have hB : IsClosed B := isOpen_interior.isClosed_compl.preimage continuous_snd
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · have hr : range (Prod.map (id : T → T) tube) = A := by
      ext q
      simp [A]
    rw [← hr]
    refine continuousOn_range_of_comp ((IsEmbedding.id).prodMap he.isEmbedding) ?_
    have hcomp : Continuous fun q : T × (Circle × Icc (0 : ℝ) 1) =>
        tube (q.2.1, Φ q.1 q.2.2) :=
      contMDiff_tube.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (hΦ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    refine hcomp.congr fun q => ?_
    exact (AnnulusExtension.extend_apply injective_tube
      (fun p : Circle × Icc (0 : ℝ) 1 => (p.1, Φ q.1 p.2)) q.2).symm
  · refine continuous_snd.continuousOn.congr fun q hq => ?_
    by_cases h : q.2 ∈ range tube
    · obtain ⟨p, hp⟩ := h
      have hend : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
        by_contra hne
        push Not at hne
        exact hq (hp ▸ mem_interior_range_tube (lt_of_le_of_ne p.2.2.1 (Ne.symm hne.1))
          (lt_of_le_of_ne p.2.2.2 hne.2))
      show AnnulusExtension.extend tube _ q.2 = q.2
      rw [← hp, AnnulusExtension.extend_apply injective_tube, hfix _ _ hend]
    · exact AnnulusExtension.extend_of_notMem _ h

/-- The boundary circle of the second hole is the middle circle of the tube. -/
theorem holeLoop_eq_tube (z : Circle) :
    holeLoop 2 1 z ∈ tube '' {p | (p.2 : ℝ) = 1 / 2} := by
  obtain ⟨h2, hxy⟩ := (mem_range_holeLoop_iff 1 _).1 (mem_range_self z)
  rw [holeCentre_two_one] at hxy
  set q := holeLoop 2 1 z
  set a := (q : EuclideanSpace ℝ (Fin 3)) 0
  set b := (q : EuclideanSpace ℝ (Fin 3)) 1
  have hw : Complex.mk (6 * (a - 1 / 2)) (6 * b) ∈ Submonoid.unitSphere ℂ := by
    show Complex.mk (6 * (a - 1 / 2)) (6 * b) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    show (6 * (a - 1 / 2)) ^ 2 + (6 * b) ^ 2 = 1
    nlinarith
  refine ⟨(⟨_, hw⟩, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, Subtype.ext ?_⟩
  ext i
  have hl : level (1 / 2) = 0 := by norm_num [level]
  fin_cases i
  · show 1 / 2 + radius (level (1 / 2)) * (6 * (a - 1 / 2)) = a
    rw [hl]; norm_num [radius]; ring
  · show radius (level (1 / 2)) * (6 * b) = b
    rw [hl]; norm_num [radius]; ring
  · show level (1 / 2) * Real.sqrt _ = (q : EuclideanSpace ℝ (Fin 3)) 2
    rw [hl, h2]; simp

/-- The boundary circle of the second hole can be pushed off itself. -/
theorem geometricIntersection_holeLoop_self :
    geometricIntersection (range (holeLoop 2 1)) (range (holeLoop 2 1)) = 0 := by
  let g : unitInterval → (Circle × Icc (0 : ℝ) 1) ≃ₜ Circle × Icc (0 : ℝ) 1 := fun s =>
    (Homeomorph.refl Circle).prodCongr (slide s)
  have hjoint := continuous_extend_slide (fun s t => slide s t) continuous_slide
    fun s _ => slide_eq_self s
  have hc : ∀ s, Continuous (AnnulusExtension.extend tube (g s)) := fun s =>
    hjoint.comp (Continuous.prodMk_right s)
  have hc' : ∀ s, Continuous (AnnulusExtension.extend tube (g s).symm) := fun s =>
    (continuous_extend_slide (T := Unit) (fun _ t => (slide s).symm t)
      ((slide s).symm.continuous.comp continuous_snd) fun _ t ht =>
        (slide s).symm_apply_eq.2 (slide_eq_self s ht).symm).comp (Continuous.prodMk_right ())
  let h : unitInterval → standard 2 ≃ₜ standard 2 := fun s =>
    AnnulusExtension.extendHomeomorph injective_tube (g s) (hc s) (hc' s)
  have h0 : h 0 = Homeomorph.refl _ := by
    ext1 x
    show AnnulusExtension.extend tube (g 0) x = x
    by_cases hx : x ∈ range tube
    · obtain ⟨p, rfl⟩ := hx
      rw [AnnulusExtension.extend_apply injective_tube]
      exact congrArg tube (Prod.ext rfl (Subtype.ext (by
        show (1 + ((0 : unitInterval) : ℝ)) * p.2 / (1 + ((0 : unitInterval) : ℝ) * p.2) = p.2
        simp)))
    · exact AnnulusExtension.extend_of_notMem _ hx
  have hiso : IsotopicWithCompactSupport (range (holeLoop 2 1))
      (h 1 '' range (holeLoop 2 1)) :=
    ⟨h, hjoint, h0, ⟨range tube, isCompact_range contMDiff_tube.continuous,
      fun _ x hx => AnnulusExtension.extend_of_notMem _ hx⟩, rfl⟩
  rw [geometricIntersection_congr_left hiso]
  refine geometricIntersection_eq_zero_of_disjoint_self (Set.disjoint_left.2 ?_)
  rintro _ ⟨y, ⟨z, rfl⟩, rfl⟩ ⟨w, hw⟩
  obtain ⟨p, hp, hpz⟩ := holeLoop_eq_tube z
  obtain ⟨p', hp', hpw⟩ := holeLoop_eq_tube w
  have he : tube p' = tube (g 1 p) := by
    rw [hpw, hw, ← hpz]
    exact AnnulusExtension.extend_apply injective_tube _ p
  have h2 : (p'.2 : ℝ) = (1 + 1) * p.2 / (1 + 1 * p.2) :=
    congrArg (fun r : Circle × Icc (0 : ℝ) 1 => (r.2 : ℝ)) (injective_tube he)
  rw [show (p'.2 : ℝ) = 1 / 2 from hp', show (p.2 : ℝ) = 1 / 2 from hp] at h2
  norm_num at h2

end Surface.HoleTwist
