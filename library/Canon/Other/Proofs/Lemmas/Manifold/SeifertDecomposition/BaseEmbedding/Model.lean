import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding.HalfPlane
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding.Handle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeTorus

/-!
# The double of the holed half sphere as a sphere with tori

Off the discs of radius `2/5` about `0`, `1`, … the double of the upper half of the sphere less the
small discs is the sphere less those discs, and over each half disc it is a torus less a disc.

## Main results

* `Canon.BaseEmbedding.IsHalfDouble.exists_pieces`: the pieces and their circles.
-/

noncomputable section

open Set Metric Filter Topology Complex OnePoint Function
open scoped ComplexConjugate

namespace Canon.BaseEmbedding

variable {g : ℕ} {S : Type*} [TopologicalSpace S] {Φ : Bool → OnePoint ℂ → S}

/-- Complex conjugation of the sphere. -/
def sphereConj : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjLIE.toHomeomorph.onePointCongr

@[simp]
theorem sphereConj_coe (z : ℂ) : sphereConj (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl

@[simp]
theorem sphereConj_infty : sphereConj ∞ = ∞ := rfl

@[simp]
theorem sphereConj_sphereConj (p : OnePoint ℂ) : sphereConj (sphereConj p) = p := by
  induction p using OnePoint.rec <;> simp

/-- The sphere less the open discs of radius `2/5` about `0`, `1`, …. -/
def outerPart (g : ℕ) : Set (OnePoint ℂ) := (⋃ k : Fin g, (↑) '' ball ((k : ℕ) : ℂ) (2 / 5))ᶜ

theorem coe_mem_outerPart_iff {z : ℂ} :
    (z : OnePoint ℂ) ∈ outerPart g ↔ ∀ k : Fin g, 2 / 5 ≤ ‖z - (k : ℕ)‖ := by
  simp [outerPart, coe_injective.mem_set_image, dist_eq_norm]

theorem infty_mem_outerPart : (∞ : OnePoint ℂ) ∈ outerPart g := by simp [outerPart]

theorem sphereConj_mem_outerPart {p : OnePoint ℂ} (hp : p ∈ outerPart g) :
    sphereConj p ∈ outerPart g := by
  induction p using OnePoint.rec with
  | infty => exact infty_mem_outerPart
  | coe z =>
    rw [sphereConj_coe, coe_mem_outerPart_iff]
    intro k
    have := coe_mem_outerPart_iff.1 hp k
    rwa [← Complex.norm_conj, map_sub, map_natCast] at this

/-- Two circles in a Hausdorff space with one range differ by a homeomorphism of the circle. -/
theorem exists_homeomorph_of_range_eq [T2Space S] {P Q : Circle → S} (hP : Continuous P)
    (hP' : Injective P) (hQ : Continuous Q) (hQ' : Injective Q) (h : range P = range Q) :
    ∃ α : Circle ≃ₜ Circle, ∀ z, P (α z) = Q z := by
  let f : Circle ≃ₜ range P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective P hP') (hP.subtype_mk _)
  let q : Circle ≃ₜ range Q :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective Q hQ') (hQ.subtype_mk _)
  refine ⟨(q.trans (Homeomorph.setCongr h.symm)).trans f.symm, fun z => ?_⟩
  exact congrArg Subtype.val (f.apply_symm_apply _)

/-- A double of the holed half sphere consists of the sphere less the discs and tori less discs. -/
theorem IsHalfDouble.exists_pieces [T2Space S] (hΦ : IsHalfDouble g Φ) :
    ∃ (d : ℂ → Torus) (e : OnePoint ℂ → S) (f : Fin g → Torus → S)
      (α : Fin g → Circle ≃ₜ Circle),
      ContinuousOn d (closedBall 0 2) ∧ InjOn d (closedBall 0 2) ∧
      ContinuousOn e (outerPart g) ∧ InjOn e (outerPart g) ∧
      (∀ k, ContinuousOn (f k) (d '' ball 0 1)ᶜ ∧ InjOn (f k) (d '' ball 0 1)ᶜ) ∧
      (∀ k, ∀ z : Circle, f k (d (α k z)) = e ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * z : ℂ))) ∧
      (e '' outerPart g ∪ ⋃ k, f k '' (d '' ball 0 1)ᶜ) = univ ∧
      (∀ k, ∀ p ∈ outerPart g, ∀ t ∈ (d '' ball 0 1)ᶜ, e p = f k t → t ∈ d '' sphere 0 1) ∧
      Pairwise fun k l => Disjoint (f k '' (d '' ball 0 1)ᶜ) (f l '' (d '' ball 0 1)ᶜ) := by
  classical
  obtain ⟨d, Z, hdc, hdi, hZc, hZm, hZs, hZe, hZr, hZo⟩ := exists_handleMap
  set T : Set Torus := (d '' ball 0 1)ᶜ
  have hhalf : ∀ z : ℂ, (z : OnePoint ℂ) ∈ halfSphere ↔ 0 ≤ z.im := fun z => by
    simp [halfSphere, coe_injective.mem_set_image]
  have hfix : ∀ p ∈ halfSphere, sphereConj p ∈ halfSphere →
      p ∈ holedRim g ∧ sphereConj p = p := fun p h1 h2 => by
    induction p using OnePoint.rec with
    | infty => exact ⟨Or.inl (mem_insert _ _), rfl⟩
    | coe z =>
      rw [sphereConj_coe, hhalf, conj_im, neg_nonneg] at h2
      have h0 : z.im = 0 := le_antisymm h2 ((hhalf z).1 h1)
      exact ⟨Or.inl (mem_insert_of_mem _ (mem_image_of_mem _ h0)),
        by rw [sphereConj_coe, conj_eq_iff_im.2 h0]⟩
  have houter : ∀ p ∈ outerPart g, p ∈ halfSphere → p ∈ holedHalf g := fun p hp hh => by
    refine ⟨hh, fun h => ?_⟩
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h
    have h1 := coe_mem_outerPart_iff.1 hp k
    rw [mem_ball_iff_norm] at hz
    have h2 := norm_sub_le_norm_sub_add_norm_sub z (holeCentre k) ((k : ℕ) : ℂ)
    have h3 : holeCentre k - ((k : ℕ) : ℂ) = ((3 / 10 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [holeCentre]
    rw [h3, norm_mul, norm_real, norm_I, mul_one] at h2
    norm_num at h2
    linarith
  have hclosed : IsClosed halfSphere := by
    have : halfSphereᶜ = (↑) '' {z : ℂ | z.im < 0} := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [halfSphere]
      | coe z => simp [hhalf, coe_injective.mem_set_image]
    exact ⟨this ▸ isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)⟩
  set e : OnePoint ℂ → S := fun p =>
    if p ∈ halfSphere then Φ true p else Φ false (sphereConj p) with he
  have heT : ∀ p ∈ halfSphere, e p = Φ true p := fun p hp => if_pos hp
  have heF : ∀ p, sphereConj p ∈ halfSphere → e p = Φ false (sphereConj p) := fun p hp => by
    by_cases h : p ∈ halfSphere
    · rw [heT p h, (hfix p h hp).2, hΦ.eq_of_mem_rim true false p (hfix p h hp).1]
    · exact if_neg h
  have hside : ∀ p : OnePoint ℂ, p ∈ halfSphere ∨ sphereConj p ∈ halfSphere := fun p => by
    induction p using OnePoint.rec with
    | infty => exact Or.inl (mem_insert _ _)
    | coe z =>
      rcases le_total 0 z.im with h | h
      · exact Or.inl ((hhalf z).2 h)
      · exact Or.inr (by rw [sphereConj_coe, hhalf, conj_im]; linarith)
  -- the handles
  have hmemA : ∀ (k : Fin g), ∀ z ∈ halfHandle,
      ((((k : ℕ) : ℂ) + z : ℂ) : OnePoint ℂ) ∈ holedHalf g := fun k z hz => by
    refine ⟨(hhalf _).2 (by simpa using hz.1), fun h => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rw [coe_injective.mem_set_image, mem_ball_iff_norm] at hl
    rcases eq_or_ne k l with rfl | hkl
    · rw [show (((k : ℕ) : ℂ) + z) - holeCentre k = z - ⟨0, 3 / 10⟩ by
        apply Complex.ext <;> simp [holeCentre]] at hl
      linarith [hz.2.2]
    · have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
        have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by simpa [sub_eq_zero] using Fin.val_ne_of_ne hkl
        exact_mod_cast Int.one_le_abs this
      have h2 := (abs_re_le_norm _).trans hl.le
      have h3 := (abs_re_le_norm z).trans hz.2.1
      simp [holeCentre] at h2
      rw [abs_le] at h2 h3
      rcases le_abs.1 h1 with h | h <;> linarith
  have hrimA : ∀ (k : Fin g), ∀ z ∈ halfHandle,
      ((((k : ℕ) : ℂ) + z : ℂ) : OnePoint ℂ) ∈ holedRim g ↔ z ∈ halfHandleRim := fun k z hz => by
    have hk : (((k : ℕ) : ℂ) + z) - holeCentre k = z - ⟨0, 3 / 10⟩ := by
      apply Complex.ext <;> simp [holeCentre]
    simp only [holedRim, halfEdge, mem_union, mem_insert_iff, coe_ne_infty, false_or, mem_iUnion,
      coe_injective.mem_set_image, mem_sphere_iff_norm, mem_ofPred_eq, halfHandleRim]
    refine or_congr (by simp) ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨k, hk ▸ h⟩⟩
    rcases eq_or_ne k l with rfl | hkl
    · exact hk ▸ hl
    · have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
        have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by simpa [sub_eq_zero] using Fin.val_ne_of_ne hkl
        exact_mod_cast Int.one_le_abs this
      have h2 := (abs_re_le_norm _).trans hl.le
      have h3 := (abs_re_le_norm z).trans hz.2.1
      simp [holeCentre] at h2
      rw [abs_le] at h2 h3
      rcases le_abs.1 h1 with h | h <;> linarith
  set f : Fin g → Torus → S := fun k t =>
    Φ (decide (0 ≤ (t.2 : ℂ).im)) ((((k : ℕ) : ℂ) + Z t : ℂ)) with hf
  have hfs : ∀ k, ∀ t ∈ T, ∀ b : Bool, (if b then 0 ≤ (t.2 : ℂ).im else (t.2 : ℂ).im ≤ 0) →
      f k t = Φ b ((((k : ℕ) : ℂ) + Z t : ℂ)) := fun k t ht b hb => by
    by_cases h0 : (t.2 : ℂ).im = 0
    · exact hΦ.eq_of_mem_rim _ _ _ ((hrimA k _ (hZm ht)).2 ((hZr t ht).1 h0))
    · cases b
      · simp only [Bool.false_eq_true, if_false] at hb
        simp [f, not_le.2 (lt_of_le_of_ne hb h0)]
      · simp only [if_true] at hb
        simp [f, hb]
  -- two points with one image
  have hmeet : ∀ k, ∀ p ∈ outerPart g, ∀ t ∈ T, e p = f k t → t ∈ d '' sphere 0 1 := by
    intro k p hp t ht heq
    refine (hZo t ht).1 ?_
    have hmem := hmemA k _ (hZm ht)
    obtain ⟨q, hq, hqe⟩ : ∃ q ∈ outerPart g, q = ((((k : ℕ) : ℂ) + Z t : ℂ) : OnePoint ℂ) := by
      rcases hside p with h | h
      · rw [heT p h] at heq
        exact ⟨p, hp, (hΦ.eq_imp _ _ _ (houter p hp h) _ hmem heq).1⟩
      · rw [heF p h] at heq
        exact ⟨_, sphereConj_mem_outerPart hp,
          (hΦ.eq_imp _ _ _ (houter _ (sphereConj_mem_outerPart hp) h) _ hmem heq).1⟩
    subst hqe
    have := coe_mem_outerPart_iff.1 hq k
    rw [add_sub_cancel_left] at this
    exact le_antisymm (hZm ht).2.1 this
  have hec : ContinuousOn e (outerPart g) := by
    have hP : IsClosed (outerPart g) :=
      (isOpen_iUnion fun k => isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
    have hA : ContinuousOn e (outerPart g ∩ halfSphere) :=
      ((hΦ.continuousOn true).mono fun p hp => houter p hp.1 hp.2).congr fun p hp => heT p hp.2
    have hB : ContinuousOn e (outerPart g ∩ sphereConj ⁻¹' halfSphere) :=
      ((hΦ.continuousOn false).comp sphereConj.continuous.continuousOn fun p hp =>
        houter _ (sphereConj_mem_outerPart hp.1) hp.2).congr fun p hp => heF p hp.2
    refine (hA.union_of_isClosed hB (hP.inter hclosed)
      (hP.inter (hclosed.preimage sphereConj.continuous))).mono fun p hp => ?_
    exact (hside p).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩
  have hei : InjOn e (outerPart g) := fun p hp q hq heq => by
    have hpc := sphereConj_mem_outerPart hp
    have hqc := sphereConj_mem_outerPart hq
    have hrim : ∀ x ∈ outerPart g, x ∈ holedRim g → sphereConj x = x := by
      rintro x hx (h | h)
      · rcases h with rfl | ⟨z, hz, rfl⟩
        · rfl
        · rw [sphereConj_coe, conj_eq_iff_im.2 hz]
      · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h
        exfalso
        have h1 := coe_mem_outerPart_iff.1 hx k
        rw [mem_sphere_iff_norm] at hz
        have h2 := norm_sub_le_norm_sub_add_norm_sub z (holeCentre k) ((k : ℕ) : ℂ)
        have h3 : holeCentre k - ((k : ℕ) : ℂ) = ((3 / 10 : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [holeCentre]
        rw [h3, norm_mul, norm_real, norm_I, mul_one] at h2
        norm_num at h2
        linarith
    rcases hside p with h | h <;> rcases hside q with h' | h'
    · rw [heT p h, heT q h'] at heq
      exact (hΦ.eq_imp _ _ _ (houter p hp h) _ (houter q hq h') heq).1
    · rw [heT p h, heF q h'] at heq
      obtain ⟨e1, e2⟩ := hΦ.eq_imp _ _ _ (houter p hp h) _ (houter _ hqc h') heq
      have := hrim p hp (e2.resolve_left (by simp))
      rw [← this, e1, sphereConj_sphereConj]
    · rw [heF p h, heT q h'] at heq
      obtain ⟨e1, e2⟩ := hΦ.eq_imp _ _ _ (houter _ hpc h) _ (houter q hq h') heq
      have := hrim q hq (e1 ▸ e2.resolve_left (by simp))
      rw [← this, ← e1, sphereConj_sphereConj]
    · rw [heF p h, heF q h'] at heq
      exact sphereConj.injective (hΦ.eq_imp _ _ _ (houter _ hpc h) _ (houter _ hqc h') heq).1
  have hfc : ∀ k, ContinuousOn (f k) T := fun k => by
    have him : Continuous fun t : Torus => (t.2 : ℂ).im :=
      continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    have hT : IsClosed T := by
      have : IsOpen (d '' ball 0 1) := by
        refine isOpen_image_of_planeCharts hasPlaneCharts_plane
          (hasPlaneCharts_of_manifoldInterior_eq_univ
          isClosedTopologicalManifold_circle_prod.interior_eq_univ) isOpen_ball
          (hdc.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)))
          (hdi.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)))
      exact this.isClosed_compl
    have hpt : ContinuousOn (fun t => ((((k : ℕ) : ℂ) + Z t : ℂ) : OnePoint ℂ)) T :=
      continuous_coe.comp_continuousOn (continuousOn_const.add hZc)
    have h1 : ContinuousOn (f k) (T ∩ {t | 0 ≤ (t.2 : ℂ).im}) :=
      (((hΦ.continuousOn true).comp hpt fun t ht => hmemA k _ (hZm ht)).mono
        inter_subset_left).congr fun t ht => hfs k t ht.1 true (by simpa using ht.2)
    have h2 : ContinuousOn (f k) (T ∩ {t | (t.2 : ℂ).im ≤ 0}) :=
      (((hΦ.continuousOn false).comp hpt fun t ht => hmemA k _ (hZm ht)).mono
        inter_subset_left).congr fun t ht => hfs k t ht.1 false (by simpa using ht.2)
    exact (h1.union_of_isClosed h2 (hT.inter (isClosed_le continuous_const him))
      (hT.inter (isClosed_le him continuous_const))).mono fun t ht =>
        (le_total 0 (t.2 : ℂ).im).imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩
  have hfi : ∀ k, InjOn (f k) T := fun k t ht t' ht' heq => by
    obtain ⟨e1, e2⟩ := hΦ.eq_imp _ _ _ (hmemA k _ (hZm ht)) _ (hmemA k _ (hZm ht')) heq
    have hz : Z t = Z t' := add_left_cancel (coe_injective e1)
    obtain ⟨hw, hre⟩ := hZe t ht t' ht' hz
    refine Prod.ext hw (Subtype.ext (Complex.ext hre ?_))
    have hsq : ∀ φ : Circle, (φ : ℂ).re ^ 2 + (φ : ℂ).im ^ 2 = 1 := fun φ => by
      have := Circle.normSq_coe φ
      rw [normSq_apply] at this
      linarith
    have h0 := hsq t.2
    have h0' := hsq t'.2
    rw [hre] at h0
    have himsq : (t.2 : ℂ).im ^ 2 = (t'.2 : ℂ).im ^ 2 := by linarith
    rcases e2 with e2 | e2
    · rw [decide_eq_decide] at e2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 himsq with h | h
      · exact h
      · rcases le_or_gt 0 (t.2 : ℂ).im with hp | hp
        · linarith [e2.1 hp]
        · linarith [e2.2 (by linarith)]
    · have h1 := (hrimA k _ (hZm ht)).1 e2
      rw [(hZr t ht).2 h1, (hZr t' ht').2 (hz ▸ h1)]
  have hsphereT : ∀ z ∈ sphere (0 : ℂ) 1, d z ∈ T := by
    rintro z hz ⟨w, hw, hwz⟩
    have hsub : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
    have := hdi (hsub (ball_subset_closedBall hw)) (hsub (sphere_subset_closedBall hz)) hwz
    subst this
    simp at hz hw
    linarith
  -- the circles
  have hcirc : ∀ (k : Fin g) (z : Circle),
      ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * z : ℂ) : OnePoint ℂ) ∈ outerPart g := fun k z => by
    rw [coe_mem_outerPart_iff]
    intro l
    rcases eq_or_ne k l with rfl | hkl
    · rw [add_sub_cancel_left, norm_mul, norm_real, Circle.norm_coe]
      norm_num
    · have h1 : (1 : ℝ) ≤ ‖((k : ℕ) : ℂ) - ((l : ℕ) : ℂ)‖ := by
        refine le_trans ?_ (abs_re_le_norm _)
        have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by simpa [sub_eq_zero] using Fin.val_ne_of_ne hkl
        simp only [sub_re, natCast_re]
        exact_mod_cast Int.one_le_abs this
      have h2 : ‖((2 / 5 : ℝ) : ℂ) * (z : ℂ)‖ = 2 / 5 := by
        rw [norm_mul, norm_real, Circle.norm_coe]
        norm_num
      have h3 := norm_sub_norm_le (((k : ℕ) : ℂ) - (l : ℕ)) (-(((2 / 5 : ℝ) : ℂ) * (z : ℂ)))
      rw [norm_neg, h2, sub_neg_eq_add, sub_add_eq_add_sub] at h3
      linarith
  have hα : ∀ k : Fin g, ∃ α : Circle ≃ₜ Circle, ∀ z : Circle,
      f k (d (α z)) = e ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * z : ℂ)) := fun k => by
    have hd2 : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 2 := fun z =>
      mem_closedBall_zero_iff.2 (by rw [Circle.norm_coe]; norm_num)
    refine exists_homeomorph_of_range_eq (P := fun z : Circle => f k (d z))
      (Q := fun z : Circle => e ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * z : ℂ)))
      ((hfc k).comp_continuous (hdc.comp_continuous continuous_subtype_val hd2)
        fun z => hsphereT z z.2)
      (fun a b h => Subtype.ext (hdi (hd2 a) (hd2 b) (hfi k (hsphereT _ a.2) (hsphereT _ b.2) h)))
      (hec.comp_continuous (continuous_coe.comp (by fun_prop)) (hcirc k))
      (fun a b h => Subtype.ext (mul_left_cancel₀
        (by norm_num : ((2 / 5 : ℝ) : ℂ) ≠ 0)
        (add_left_cancel (coe_injective (hei (hcirc k a) (hcirc k b) h))))) ?_
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have ht := hsphereT _ z.2
      have hZt := (hZo _ ht).2 (mem_image_of_mem d z.2)
      have hhalfA := (hhalf _).2 (show 0 ≤ (((k : ℕ) : ℂ) + Z (d z)).im by simpa using (hZm ht).1)
      rcases le_total 0 ((d z).2 : ℂ).im with h | h
      · refine ⟨⟨Z (d z) / ((2 / 5 : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_div, hZt, norm_real]; norm_num
        · simp only
          rw [mul_div_cancel₀ _ (by norm_num), heT _ hhalfA, hfs k _ ht true (by simpa using h)]
      · refine ⟨⟨conj (Z (d z)) / ((2 / 5 : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_div, Complex.norm_conj, hZt, norm_real]; norm_num
        · simp only
          have hc : sphereConj ((((k : ℕ) : ℂ) + conj (Z (d z)) : ℂ) : OnePoint ℂ) =
              ((((k : ℕ) : ℂ) + Z (d z) : ℂ) : OnePoint ℂ) := by simp
          rw [mul_div_cancel₀ _ (by norm_num), heF _ (hc ▸ hhalfA), hc,
            hfs k _ ht false (by simpa using h)]
    · rintro ⟨z, rfl⟩
      set u := ((2 / 5 : ℝ) : ℂ) * (z : ℂ)
      have hu : ‖u‖ = 2 / 5 := by
        rw [norm_mul, norm_real, Circle.norm_coe]; norm_num
      have hA : ∀ v : ℂ, ‖v‖ = 2 / 5 → 0 ≤ v.im → v ∈ halfHandle := fun v hv hi => by
        refine ⟨hi, hv.le, ?_⟩
        have := norm_sub_norm_le v ⟨0, 3 / 10⟩
        have h3 : (⟨0, 3 / 10⟩ : ℂ) = ((3 / 10 : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
        rw [hv, h3, norm_mul, norm_real, norm_I] at this
        norm_num at this
        rw [h3]
        norm_num
        linarith
      obtain ⟨t, ht, hte⟩ : ∃ t ∈ T, f k t = e ((((k : ℕ) : ℂ) + u : ℂ)) := by
        rcases le_total 0 u.im with h | h
        · obtain ⟨t, ht, hZt, hb⟩ := hZs u (hA u hu h) true
          refine ⟨t, ht, ?_⟩
          rw [hfs k t ht true hb, hZt, heT _ ((hhalf _).2 (by simpa using h))]
        · obtain ⟨t, ht, hZt, hb⟩ := hZs (conj u) (hA _ (by rwa [Complex.norm_conj])
            (by simpa using h)) false
          refine ⟨t, ht, ?_⟩
          have hc : sphereConj ((((k : ℕ) : ℂ) + u : ℂ) : OnePoint ℂ) =
              ((((k : ℕ) : ℂ) + conj u : ℂ) : OnePoint ℂ) := by simp
          rw [hfs k t ht false hb, hZt, heF _ (by rw [hc, hhalf]; simpa using h), hc]
      obtain ⟨w, hw, rfl⟩ := hmeet k _ (hcirc k z) t ht hte.symm
      exact ⟨⟨w, hw⟩, hte⟩
  choose α hα using hα
  refine ⟨d, e, f, α, hdc, hdi, hec, hei, fun k => ⟨hfc k, hfi k⟩, hα, ?_, hmeet, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨b, p, hp, rfl⟩ := hΦ.exists_eq x
    by_cases hpo : p ∈ outerPart g
    · left
      cases b
      · refine ⟨sphereConj p, sphereConj_mem_outerPart hpo, ?_⟩
        rw [heF _ (by rw [sphereConj_sphereConj]; exact hp.1), sphereConj_sphereConj]
      · exact ⟨p, hpo, heT p hp.1⟩
    · right
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hpo)
      rw [mem_ball_iff_norm] at hz
      have hA : z - (k : ℕ) ∈ halfHandle := by
        refine ⟨by simpa using (hhalf z).1 hp.1, hz.le, not_lt.1 fun h => hp.2 ?_⟩
        refine mem_iUnion.2 ⟨k, mem_image_of_mem _ (mem_ball_iff_norm.2 ?_)⟩
        rwa [show z - holeCentre k = z - (k : ℕ) - ⟨0, 3 / 10⟩ by
          apply Complex.ext <;> simp [holeCentre]]
      obtain ⟨t, ht, hZt, hb⟩ := hZs _ hA b
      exact mem_iUnion.2 ⟨k, t, ht, by rw [hfs k t ht b hb, hZt, add_sub_cancel]⟩
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro x ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    have h0 := coe_injective (hΦ.eq_imp _ _ _ (hmemA l _ (hZm ht')) _ (hmemA k _ (hZm ht)) heq).1
    have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
      have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by simpa [sub_eq_zero] using Fin.val_ne_of_ne hkl
      exact_mod_cast Int.one_le_abs this
    have h2 := congrArg Complex.re h0
    simp at h2
    have h3 := abs_le.1 ((abs_re_le_norm _).trans (hZm ht).2.1)
    have h4 := abs_le.1 ((abs_re_le_norm _).trans (hZm ht').2.1)
    rcases le_abs.1 h1 with h | h <;> linarith

end Canon.BaseEmbedding
