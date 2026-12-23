import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel

/-!
# The link of a plat

A plat of a plane diffeomorphism that permutes the four points is covered by a link. The
permutation allows signs at the four points that alternate along both halves, so the two halves
may be oriented to agree near the plane, and a compact curve with a direction is a link.

## Main results

* `Canon.PlatModel.exists_link_image_platSet`
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter Real

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

lemma hasDerivAt_coords {γ : ℝ → E} {v : E} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i, HasDerivAt (fun s => γ s i) (v i) t := by
  refine ⟨fun h i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h, fun h => ?_⟩
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- The turning field of the circles at the rate `a + b y`. -/
def cupField (a b : ℝ) (q : E) : E := (a + b * q 1) • !₂[-q 2, 0, q 0]

lemma contDiff_cupField (a b : ℝ) : ContDiff ℝ ∞ (cupField a b) := by
  refine ContDiff.smul (f := fun q : E => a + b * q 1) (by fun_prop)
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma cupField_ne_zero {a b : ℝ} (hab : ∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0) {q : E}
    (hq : q ∈ cups) : cupField a b q ≠ 0 := by
  intro h
  rcases smul_eq_zero.1 h with h | h
  · exact hab _ hq.2 h
  · have h0 := congrArg (fun v : E => v 0) h
    have h2 := congrArg (fun v : E => v 2) h
    simp at h0 h2
    simpa [h0, h2] using hq.1

/-- The circle through a point of the cups, run at unit speed from it. -/
def cupCurve (q : E) (t : ℝ) : E :=
  !₂[cos t * q 0 - sin t * q 2, q 1, cos t * q 2 + sin t * q 0]

lemma cupCurve_mem {q : E} (hq : q ∈ cups) (t : ℝ) : cupCurve q t ∈ cups := by
  refine ⟨?_, by simpa [cupCurve] using hq.2⟩
  simp [cupCurve]
  linear_combination (sin t ^ 2 + cos t ^ 2) * hq.1 + sin_sq_add_cos_sq t

lemma cupCurve_zero (q : E) : cupCurve q 0 = q := by
  ext i; fin_cases i <;> simp [cupCurve]

lemma hasDerivAt_cupCurve (q : E) : HasDerivAt (cupCurve q) !₂[-q 2, 0, q 0] 0 := by
  rw [hasDerivAt_coords]
  intro i
  have hs := hasDerivAt_sin (0 : ℝ)
  have hc := hasDerivAt_cos (0 : ℝ)
  fin_cases i
  · simpa [cupCurve] using (hc.mul_const (q 0)).fun_sub (hs.mul_const (q 2))
  · simpa [cupCurve] using hasDerivAt_const (0 : ℝ) (q 1)
  · simpa [cupCurve] using (hc.mul_const (q 2)).fun_add (hs.mul_const (q 0))

/-- Near each of their points the circles are a straight line in smooth coordinates. -/
lemma exists_chart_cups {x : E} (hx : x ∈ cups) :
    ∃ ψ : OpenPartialHomeomorph E (ℝ × ℂ), x ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ∀ y ∈ ψ.source, y ∈ cups ↔ (ψ y).2 = 0 := by
  let h : E ≃ₜ E :=
    { toFun := fun q => !₂[q 0, q 2, q 1 - x 1]
      invFun := fun q => !₂[q 0, q 2 + x 1, q 1]
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hh : ContDiff ℝ ∞ h := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [h] <;> fun_prop
  have hh' : ContDiff ℝ ∞ h.symm := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [h] <;> fun_prop
  have hU : IsOpen {q : E | 0 < q 1 * x 1} := isOpen_lt continuous_const (by fun_prop)
  have hmem : ∀ q : E, 0 < q 1 * x 1 → (q ∈ cups ↔ h q ∈ (Link.unlink 1).image) := by
    intro q hq
    have hy : q 1 = x 1 ↔ q 1 ^ 2 = 1 := by
      refine ⟨fun e => e ▸ hx.2, fun e => ?_⟩
      rcases sq_eq_one_iff.1 e with e | e <;> rcases sq_eq_one_iff.1 hx.2 with e' | e' <;>
        rw [e, e'] at hq ⊢ <;> norm_num at hq
    constructor
    · intro hc
      have hn : ‖(⟨q 0, q 2⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        linear_combination hc.1
      refine mem_iUnion.2 ⟨(0 : Fin 1), (⟨q 0, q 2⟩ : ℂ).arg / (2 * π), ?_⟩
      have e : 2 * π * ((⟨q 0, q 2⟩ : ℂ).arg / (2 * π)) = (⟨q 0, q 2⟩ : ℂ).arg := by field_simp
      have hne : (⟨q 0, q 2⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hn
      ext i
      fin_cases i <;> simp [h, Link.unlink, Link.unitCircleAt, e, Complex.cos_arg hne,
        Complex.sin_arg, hn, hy.2 hc.2]
    · intro hi
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 hi
      have hj : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast Nat.lt_one_iff.1 j.2
      have h0 := congrArg (fun v : E => v 0) ht
      have h1 := congrArg (fun v : E => v 1) ht
      have h2 := congrArg (fun v : E => v 2) ht
      simp [h, Link.unlink, Link.unitCircleAt, hj] at h0 h1 h2
      refine ⟨?_, hy.1 (by linarith)⟩
      rw [← h0, ← h1]
      linarith [sin_sq_add_cos_sq (2 * π * t)]
  have hx0 : 0 < x 1 * x 1 := by nlinarith [hx.2]
  obtain ⟨ψ, hψx, hψ, hψs, hψm⟩ := (Link.unlink 1).exists_straightChart ((hmem x hx0).1 hx)
  refine ⟨(h.toOpenPartialHomeomorph.trans ψ).restrOpen _ hU, ⟨⟨trivial, hψx⟩, hx0⟩, ?_, ?_, ?_⟩
  · exact (hψ.comp hh.contDiffOn fun y hy => hy).mono fun y hy => hy.1.2
  · exact (hh'.comp_contDiffOn hψs).mono fun y hy => hy.1.1
  · exact fun y hy => (hmem y hy.2).trans (hψm _ hy.1.2)

/-- A diffeomorphism of space carries the field of the circles to a field on their image. -/
def pushField (Φ : E ≃ₘ[ℝ] E) (a b : ℝ) (r : E) : E :=
  fderiv ℝ Φ (Φ.symm r) (cupField a b (Φ.symm r))

lemma contDiff_pushField (Φ : E ≃ₘ[ℝ] E) (a b : ℝ) : ContDiff ℝ ∞ (pushField Φ a b) :=
  ((Φ.contDiff.fderiv_right le_rfl).comp Φ.symm.contDiff).clm_apply
    ((contDiff_cupField a b).comp Φ.symm.contDiff)

lemma fderiv_apply_cupField (Φ : E ≃ₘ[ℝ] E) (a b : ℝ) (q : E) :
    HasDerivAt (fun t => Φ (cupCurve q t)) (fderiv ℝ Φ q !₂[-q 2, 0, q 0]) 0 ∧
      fderiv ℝ Φ q (cupField a b q) = (a + b * q 1) • fderiv ℝ Φ q !₂[-q 2, 0, q 0] :=
  ⟨((Φ.contDiff.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_cupCurve q) (cupCurve_zero q).symm, map_smul _ _ _⟩

lemma pushField_ne_zero (Φ : E ≃ₘ[ℝ] E) {a b : ℝ} (hab : ∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0)
    {r : E} (hr : r ∈ Φ '' cups) : pushField Φ a b r ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := hr
  intro h
  rw [pushField, Φ.symm_apply_apply] at h
  refine cupField_ne_zero hab hq ?_
  have hid := (((Φ.symm.contDiff.differentiable (by simp)) (Φ q)).hasFDerivAt.comp q
    ((Φ.contDiff.differentiable (by simp)) q).hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq (.of_forall fun y => Φ.symm_apply_apply y))
  have := congrArg (fun L : E →L[ℝ] E => L (cupField a b q)) hid
  simpa [h] using this.symm

/-- Where an image of the circles is vertical over the four points, the field carried to it is
vertical, with the height of the field of the circles as its speed. -/
lemma pushField_near {Φ : E ≃ₘ[ℝ] E} (h2 : ∀ q, Φ q 2 = q 2)
    (hP : ∀ q : E, |q 2| < 1 / 4 → q ∈ cups → (Φ q 0, Φ q 1) ∈ endPoints) (a b : ℝ) {q : E}
    (hq : q ∈ cups) (hz : |q 2| < 1 / 4) :
    pushField Φ a b (Φ q) = !₂[0, 0, (a + b * q 1) * q 0] := by
  rw [pushField, Φ.symm_apply_apply]
  obtain ⟨hd, hv⟩ := fderiv_apply_cupField Φ a b q
  rw [hv]
  generalize fderiv ℝ Φ q !₂[-q 2, 0, q 0] = v at hd
  have hfin : endPoints.Finite := by
    refine (({1, -1} : Set ℝ).toFinite.prod ({1, -1} : Set ℝ).toFinite).subset fun p hp => ?_
    simpa [endPoints, sq_eq_one_iff] using hp
  have hc : Continuous fun t => cupCurve q t := by unfold cupCurve; fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |cupCurve q t 2| < 1 / 4 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [cupCurve_zero] using hz)
  have hflat : ∀ᶠ t in 𝓝 (0 : ℝ),
      (Φ (cupCurve q t) 0, Φ (cupCurve q t) 1) = (Φ q 0, Φ q 1) := by
    have hΦ := Φ.continuous
    have hcont : ContinuousAt (fun t => (Φ (cupCurve q t) 0, Φ (cupCurve q t) 1)) 0 :=
      (show Continuous fun t => (Φ (cupCurve q t) 0, Φ (cupCurve q t) 1) by fun_prop).continuousAt
    have hev := hcont.preimage_mem_nhds
      ((hfin.subset (sdiff_subset (t := {(Φ q 0, Φ q 1)}))).isClosed.isOpen_compl.mem_nhds
        (x := (Φ (cupCurve q 0) 0, Φ (cupCurve q 0) 1)) (by simp [cupCurve_zero]))
    filter_upwards [hev, hnear] with t ht ht'
    by_contra hne
    exact ht ⟨hP _ ht' (cupCurve_mem hq t), hne⟩
  have hcomp : ∀ i, HasDerivAt (fun t => Φ (cupCurve q t) i) (v i) 0 := hasDerivAt_coords.1 hd
  have e0 : v 0 = 0 := (hcomp 0).unique ((hasDerivAt_const (0 : ℝ) (Φ q 0)).congr_of_eventuallyEq
    (hflat.mono fun t ht => congrArg Prod.fst ht))
  have e1 : v 1 = 0 := (hcomp 1).unique ((hasDerivAt_const (0 : ℝ) (Φ q 1)).congr_of_eventuallyEq
    (hflat.mono fun t ht => congrArg Prod.snd ht))
  have e2 : v 2 = q 0 := (hcomp 2).unique ((hasDerivAt_coords.1 (hasDerivAt_cupCurve q) 2
    ).congr_of_eventuallyEq (.of_forall fun t => h2 _))
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- An affine rate on the two circles that gives each of their ends the sign of its image, when
the ends of each circle have opposite signs. -/
lemma exists_rate {g : ℝ × ℝ → ℝ} (h : ∀ y : ℝ, y ^ 2 = 1 → g (-1, y) = -g (1, y))
    (hg : ∀ p ∈ endPoints, g p ^ 2 = 1) :
    ∃ a b : ℝ, (∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0) ∧
      ∀ p ∈ endPoints, (a + b * p.2) * p.1 = g p := by
  have key : ∀ y : ℝ, y ^ 2 = 1 →
      (g (1, 1) + g (1, -1)) / 2 + (g (1, 1) - g (1, -1)) / 2 * y = g (1, y) := fun y hy => by
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> ring
  refine ⟨(g (1, 1) + g (1, -1)) / 2, (g (1, 1) - g (1, -1)) / 2, fun y hy h0 => ?_,
    fun p hp => ?_⟩
  · rw [key y hy] at h0
    simpa [h0] using hg (1, y) ⟨one_pow 2, hy⟩
  · obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := hp
    rw [key y hy]
    rcases sq_eq_one_iff.1 hx with rfl | rfl
    · simp
    · simp [h y hy]

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-- Signs at the four points that are opposite on the ends of each circle, and also at the images
of these ends. -/
lemma exists_rates (hf : f '' endPoints = endPoints) :
    ∃ a b c d : ℝ, (∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0) ∧ (∀ y : ℝ, y ^ 2 = 1 → c + d * y ≠ 0) ∧
      ∀ p ∈ endPoints, (c + d * p.2) * p.1 = (a + b * (f p).2) * (f p).1 := by
  have hmem : ∀ x y : ℝ, x ^ 2 = 1 → y ^ 2 = 1 → f (x, y) ∈ endPoints := fun x y hx hy =>
    (mem_endPoints_iff hf _).2 ⟨hx, hy⟩
  let P : Finset (ℝ × ℝ) := ({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ)
  have hP : (P : Set (ℝ × ℝ)) = endPoints := by
    ext p; simp [P, endPoints, sq_eq_one_iff]
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have hsum : ∀ s : ℝ × ℝ → ℝ, s (f (1, 1)) + s (f (1, -1)) + (s (f (-1, 1)) + s (f (-1, -1))) =
      s (1, 1) + s (1, -1) + (s (-1, 1) + s (-1, -1)) := fun s => by
    have e : ∀ t : ℝ × ℝ → ℝ,
        ∑ p ∈ P, t p = t (1, 1) + t (1, -1) + (t (-1, 1) + t (-1, -1)) := fun t => by
      simp [P, Finset.sum_product, Finset.sum_pair hne]
    rw [← e (fun p => s (f p)), ← e s]
    refine Finset.sum_nbij f (fun p hp => ?_) f.injective.injOn (fun p hp => ?_) fun _ _ => rfl
    · rw [← Finset.mem_coe, hP] at hp ⊢
      exact (mem_endPoints_iff hf p).2 hp
    · rw [hP] at hp ⊢
      rwa [hf]
  have main : ∀ a b : ℝ, (∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0) →
      (∀ p ∈ endPoints, ((a + b * p.2) * p.1) ^ 2 = 1) →
      (∀ y : ℝ, y ^ 2 = 1 → (a + b * (f (-1, y)).2) * (f (-1, y)).1 =
        -((a + b * (f (1, y)).2) * (f (1, y)).1)) →
      ∃ a b c d : ℝ, (∀ y : ℝ, y ^ 2 = 1 → a + b * y ≠ 0) ∧
        (∀ y : ℝ, y ^ 2 = 1 → c + d * y ≠ 0) ∧
        ∀ p ∈ endPoints, (c + d * p.2) * p.1 = (a + b * (f p).2) * (f p).1 := by
    intro a b hab hsq h
    obtain ⟨c, d, hcd, hg⟩ := exists_rate (g := fun p => (a + b * (f p).2) * (f p).1) h
      fun p hp => hsq _ ((mem_endPoints_iff hf p).2 hp)
    exact ⟨a, b, c, d, hab, hcd, hg⟩
  by_cases hA : (f (-1, 1)).1 = -(f (1, 1)).1
  · refine main 1 0 (fun y _ => by simp) (fun p hp => by simpa using hp.1) fun y hy => ?_
    have := hsum Prod.fst
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simp at this ⊢ <;> linarith
  · have h1 := hmem 1 1 (one_pow 2) (one_pow 2)
    have h2 := hmem (-1) 1 (by norm_num) (one_pow 2)
    have hx : (f (-1, 1)).1 = (f (1, 1)).1 := by
      rcases sq_eq_one_iff.1 h1.1 with e | e <;> rcases sq_eq_one_iff.1 h2.1 with e' | e' <;>
        rw [e, e'] at hA ⊢ <;> norm_num at hA
    have hy' : (f (-1, 1)).2 = -(f (1, 1)).2 := by
      have : (f (-1, 1)).2 ≠ (f (1, 1)).2 := fun e => by
        have h : ((-1 : ℝ), (1 : ℝ)) = (1, 1) := f.injective (Prod.ext hx e)
        norm_num at h
      rcases sq_eq_one_iff.1 h1.2 with e | e <;> rcases sq_eq_one_iff.1 h2.2 with e' | e' <;>
        simp [e, e'] at this ⊢
    refine main 0 1 (fun y hy => by simpa using fun h : y = 0 => by simp [h] at hy)
      (fun p hp => by simp [mul_pow, hp.1, hp.2]) fun y hy => ?_
    have := hsum fun p => p.2 * p.1
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simp [hx, hy'] at this ⊢
    linarith

/-- The lower map carries the ends of the circles near the plane over the four points. -/
lemma lowerMap_mem_endPoints (hf : f '' endPoints = endPoints) {q : E} (hz : |q 2| < 1 / 4)
    (hq : q ∈ cups) : (lowerMap f q 0, lowerMap f q 1) ∈ endPoints := by
  simpa [lowerMap_apply, planeLift_apply] using
    (mem_endPoints_iff hf (straighten q 0, straighten q 1)).2
      ((straighten_mem_endPoints hz.le).2 hq)

/-- The plat is compact. -/
lemma isCompact_platSet : IsCompact (platSet f) := by
  have hc : IsCompact cups := by
    refine (isCompact_closedBall (0 : E) 2).of_isClosed_subset isClosed_cups fun q hq => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    exact ⟨by norm_num, by simp [Fin.sum_univ_three]; linarith [hq.1, hq.2]⟩
  exact ((hc.inter_right (isClosed_le continuous_const (by fun_prop))).image
    straighten.continuous).union
      ((hc.inter_right (isClosed_le (by fun_prop) continuous_const)).image (lowerMap f).continuous)

/-- A chart of an image of the circles, cut down to an open set, in which the field carried to
it is tangent. -/
lemma exists_chart_image (Φ : E ≃ₘ[ℝ] E) (a b : ℝ) {V : E → E} {S O : Set E} (hO : IsOpen O)
    (hS : ∀ y ∈ O, y ∈ S ↔ y ∈ Φ '' cups)
    (hV : ∀ y ∈ O, y ∈ S → V y = pushField Φ a b y) {x : E} (hxO : x ∈ O) (hxS : x ∈ S) :
    ∃ ψ : OpenPartialHomeomorph E (ℝ × ℂ), x ∈ ψ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ y ∈ ψ.source, y ∈ S ↔ (ψ y).2 = 0) ∧
      ∀ y ∈ ψ.source, y ∈ S → (fderiv ℝ ψ y (V y)).2 = 0 := by
  obtain ⟨q, hq, rfl⟩ := (hS x hxO).1 hxS
  obtain ⟨ψ, hψx, hψ, hψs, hψm⟩ := exists_chart_cups hq
  set χ := (Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ).restrOpen O hO
  have hsrc : ∀ y ∈ χ.source, Φ.symm y ∈ ψ.source ∧ y ∈ O := fun y hy => ⟨hy.1.2, hy.2⟩
  have hχ : ContDiffOn ℝ ∞ χ χ.source :=
    (hψ.comp Φ.symm.contDiff.contDiffOn fun y hy => hy).mono fun y hy => (hsrc y hy).1
  have hχs : ContDiffOn ℝ ∞ χ.symm χ.target :=
    (Φ.contDiff.comp_contDiffOn hψs).mono fun y hy => hy.1.1
  have hmem : ∀ y ∈ χ.source, y ∈ S ↔ (χ y).2 = 0 := fun y hy => by
    rw [hS y (hsrc y hy).2, show (χ y).2 = (ψ (Φ.symm y)).2 from rfl, ← hψm _ (hsrc y hy).1]
    exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [Φ.symm_apply_apply],
      fun h => ⟨_, h, Φ.apply_symm_apply y⟩⟩
  refine ⟨χ, ⟨⟨trivial, by simpa using hψx⟩, hxO⟩, hχ, hχs, hmem, fun y hy hyS => ?_⟩
  rw [hV y (hsrc y hy).2 hyS]
  obtain ⟨z, hz, rfl⟩ := (hS y (hsrc y hy).2).1 hyS
  rw [pushField, Φ.symm_apply_apply, (fderiv_apply_cupField Φ a b z).2, map_smul, Prod.smul_snd]
  have hc : ContinuousAt (fun t => Φ (cupCurve z t)) 0 :=
    (fderiv_apply_cupField Φ a b z).1.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (cupCurve z t) ∈ S := by
    filter_upwards [hc.preimage_mem_nhds (hO.mem_nhds
      (by simpa [cupCurve_zero] using (hsrc _ hy).2))] with t ht
    exact (hS _ ht).2 ⟨_, cupCurve_mem hz t, rfl⟩
  have h0 := fderiv_chart_velocity hχ hmem (fderiv_apply_cupField Φ a b z).1 hev
    (by simpa [cupCurve_zero] using hy)
  rw [cupCurve_zero] at h0
  rw [h0, smul_zero]

/-- A plat is covered by a link. -/
theorem exists_link_image_platSet (hf : f '' endPoints = endPoints) :
    ∃ L : Link, L.image = platSet f := by
  obtain ⟨a, b, c, d, hab, hcd, hrate⟩ := exists_rates hf
  let V : E → E := fun r => if 0 ≤ r 2 then pushField straighten a b r
    else pushField (lowerMap f) c d r
  -- near the plane both fields are the same
  have hagree : ∀ r ∈ platSet f, |r 2| < 1 / 4 →
      pushField straighten a b r = pushField (lowerMap f) c d r := by
    intro r hr hz
    obtain ⟨q', hq', hr'⟩ := (mem_platSet_iff_of_le hf (abs_lt.1 hz).2.le).1 hr
    obtain ⟨q, hq, rfl⟩ := (straighten_mem_image_iff hf hz.le).2 ⟨q', hq', hr'⟩
    have h2 : q' 2 = q 2 := by simpa using congrArg (fun v : E => v 2) hr'
    rw [straighten_apply_two] at hz
    rw [pushField_near straighten_apply_two
      (fun p hp hp' => (straighten_mem_endPoints hp.le).2 hp') a b hq hz, ← hr',
      pushField_near (lowerMap_apply_two f) (fun p hp => lowerMap_mem_endPoints hf hp) c d hq'
        (h2 ▸ hz)]
    have h0 := congrArg (fun v : E => v 0) hr'
    have h1 := congrArg (fun v : E => v 1) hr'
    simp [lowerMap_apply, planeLift_apply, straighten_apply, h2] at h0 h1
    have key := hrate (verticalStretch (q 2) * q' 0, q' 1) (by
      simpa [straighten_apply, h2] using (straighten_mem_endPoints (h2 ▸ hz.le)).2 hq')
    simp only at key
    rw [h0, h1] at key
    have hl := (verticalStretch_pos (q 2)).ne'
    have e : (a + b * q 1) * q 0 = (c + d * q' 1) * q' 0 :=
      mul_left_cancel₀ hl (by linear_combination -key)
    rw [e]
  have hup : ∀ r ∈ platSet f, -(1 / 4) < r 2 → V r = pushField straighten a b r :=
    fun r hr hz => by
      by_cases h : 0 ≤ r 2
      · simp [V, h]
      · simp [V, h, hagree r hr (abs_lt.2 ⟨hz, by linarith⟩)]
  have hlow : ∀ r ∈ platSet f, r 2 < 1 / 4 → V r = pushField (lowerMap f) c d r :=
    fun r hr hz => by
      by_cases h : 0 ≤ r 2
      · simp [V, h, hagree r hr (abs_lt.2 ⟨by linarith, hz⟩)]
      · simp [V, h]
  have hOu : IsOpen {r : E | -(1 / 4) < r 2} := isOpen_lt continuous_const (by fun_prop)
  have hOl : IsOpen {r : E | r 2 < 1 / 4} := isOpen_lt (by fun_prop) continuous_const
  have hSu : ∀ y : E, -(1 / 4) < y 2 → (y ∈ platSet f ↔ y ∈ straighten '' cups) := fun y hy => by
    rcases le_total 0 (y 2) with h | h
    · exact mem_platSet_iff_of_nonneg hf h
    · rw [mem_platSet_iff_of_le hf (by linarith),
        straighten_mem_image_iff hf (abs_le.2 ⟨hy.le, by linarith⟩)]
  have hSl : ∀ y : E, y 2 < 1 / 4 → (y ∈ platSet f ↔ y ∈ lowerMap f '' cups) := fun y hy =>
    mem_platSet_iff_of_le hf hy.le
  refine (Link.exists_of_orientedArcs (isCompact_platSet (f := f)) (T := fun r => {V r})
    (fun r _ => convex_singleton _) (fun r hr h0 => ?_) (fun x hx => ?_) fun x hx => ?_).imp
    fun L hL => hL.1
  · rw [mem_singleton_iff] at h0
    rcases le_total 0 (r 2) with h | h
    · exact pushField_ne_zero straighten hab ((hSu r (by linarith)).1 hr)
        (hup r hr (by linarith) ▸ h0.symm)
    · exact pushField_ne_zero (lowerMap f) hcd ((hSl r (by linarith)).1 hr)
        (hlow r hr (by linarith) ▸ h0.symm)
  · rcases le_total 0 (x 2) with h | h
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_chart_image straighten a b hOu hSu
        (fun y hy hy' => hup y hy' hy) (show -(1 / 4) < x 2 by linarith) hx
      exact ⟨χ, h1, h2, h3, h4, fun y hy hyS v hv => hv ▸ h5 y hy hyS⟩
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_chart_image (lowerMap f) c d hOl hSl
        (fun y hy hy' => hlow y hy' hy) (show x 2 < 1 / 4 by linarith) hx
      exact ⟨χ, h1, h2, h3, h4, fun y hy hyS v hv => hv ▸ h5 y hy hyS⟩
  · rcases le_total 0 (x 2) with h | h
    · exact ⟨_, hOu.mem_nhds (show -(1 / 4) < x 2 by linarith), _,
        (contDiff_pushField straighten a b).contDiffOn, fun y hy hyS => (hup y hyS hy).symm⟩
    · exact ⟨_, hOl.mem_nhds (show x 2 < 1 / 4 by linarith), _,
        (contDiff_pushField (lowerMap f) c d).contDiffOn, fun y hy hyS => (hlow y hyS hy).symm⟩

end Canon.PlatModel

end
