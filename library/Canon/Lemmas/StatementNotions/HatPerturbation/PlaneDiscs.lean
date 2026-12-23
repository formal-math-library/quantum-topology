/-
Discs of the plane that are cut out transversally or not, in the first symmetric product.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FurtherTheory.FloerNaturality.RationalAxis
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.SphereComplex
import Canon.Lemmas.StatementNotions.HatPerturbation.CarriedClass

/-!
# Discs of the plane that are not cut out transversally

Between the unit circle and the real axis with a spike at the origin the bigon of the upper half of
the unit disc is not cut out transversally, and all other discs between the corners are.  Between
the imaginary axis and the rational points of the real axis the constant disc at the origin is not.
The plane is its own first symmetric product, so this is so there.

## Main results

* `StatementNotions.PlaneDiscs.isTransverseClass_or`: the classes other than that of the bigon.
* `StatementNotions.PlaneDiscs.exists_bigon`: the class of the bigon.
* `StatementNotions.PlaneDiscs.exists_constant`: the class of the constant disc.
-/

open Set Metric HeegaardFloer PlaneModel FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.StripExamples
open FurtherTheory.RationalAxis (rationalAxis imaginaryAxis)
open scoped Manifold ContDiff Real

namespace StatementNotions.PlaneDiscs

/-! ### In the plane -/

/-- A point of the upper half of the unit disc above the spike. -/
noncomputable def above : ℂ := ⟨0, 3 / 4⟩

/-- It is off the curves. -/
theorem above_notMem : above ∉ ⋃ i, spikedAxis i ∪ arc i := by
  rw [mem_iUnion]
  rintro ⟨_, (h | h) | h⟩
  · norm_num [above] at h
  · exact absurd h.2 (by norm_num [above])
  · have := h.1
    rw [← Complex.abs_im_eq_norm.2 (by simp [above])] at this
    norm_num [above] at this

/-- The two curves meet at `1` and `-1`. -/
theorem eq_of_mem {w : ℂ} (h : w ∈ spikedAxis 0) (h' : w ∈ arc 0) : w = -1 ∨ w = 1 := by
  rcases h with h | ⟨h, h1⟩
  · exact (ModelDisk.eq_one_or_eq_neg_one_of_im_eq_zero h h'.1).symm
  · rw [Complex.abs_im_eq_norm.2 h, h'.1] at h1
    norm_num at h1

/-- A function on the circle that runs on the axis with the spike and on the circle winds around
the point above the spike as often as its ends say. -/
theorem hasWinding_above {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ spikedAxis 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ arc 0) {n : ℤ}
    (hn : f Complex.I - f (-Complex.I) = 2 * n) :
    ModelDisk.HasWinding (fun z => f z - above) n := by
  have key : ModelDisk.HasWinding (fun z => Complex.I * (f z - above)) n := by
    refine ModelDisk.hasWinding_of_slitPlane (g := fun z => Complex.I * (f z - above))
      (continuousOn_const.mul (hc.sub continuousOn_const))
      (fun z hz hre => Or.inl ?_) (fun z hz hre => ?_) ?_
    · have h : (f z).im ≤ 1 / 2 := by
        rcases hα z hz hre with h | h
        · rw [h]; norm_num
        · exact (abs_le.1 h.2).2
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, above]
      linarith
    · obtain ⟨h1, h2⟩ := hβ z hz hre
      rw [Complex.mem_slitPlane_iff, or_iff_not_imp_right, not_not]
      intro h
      have h0 : (f z).re = 0 := by simpa [above] using h
      rcases eq_or_eq_neg_of_sq_eq_sq (f z).im 1 (by
        have := Complex.sq_norm (f z)
        rw [h1, Complex.normSq_apply, h0] at this
        linarith) with h4 | h4
      · rw [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, h4]
        norm_num [above]
      · exact absurd (Complex.ext (by simp [h0]) (by simp [h4])) h2
    · have hI : ‖(Complex.I : ℂ)‖ = 1 := by simp
      have hI' : ‖(-Complex.I : ℂ)‖ = 1 := by simp
      have a1 : Complex.arg (Complex.I * (-1 - above)) - Complex.arg (-(Complex.I * (-1 - above))) =
          -π := by
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [above])]
        ring
      have a2 : Complex.arg (Complex.I * (1 - above)) - Complex.arg (-(Complex.I * (1 - above))) =
          π := by
        rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [above])]
        ring
      have hre : (f Complex.I).re - (f (-Complex.I)).re = 2 * n := by
        simpa using congrArg Complex.re hn
      rcases eq_of_mem (hα _ hI (by simp)) (hβ _ hI (by simp)) with h1 | h1 <;>
      rcases eq_of_mem (hα _ hI' (by simp)) (hβ _ hI' (by simp)) with h2 | h2 <;>
      rw [h1, h2] at hre ⊢ <;> simp only [Complex.neg_re, Complex.one_re, a1, a2] at hre ⊢ <;>
      linear_combination π * hre
  have h0 : ModelDisk.HasWinding (fun _ => -Complex.I) 0 :=
    ModelDisk.hasWinding_zero_of_forall_ne_zero continuousOn_const fun _ _ => by simp
  have := (h0.mul key).congr (h := fun z => f z - above) fun z _ => by
    linear_combination -(f z - above) * Complex.I_mul_I
  rwa [zero_add] at this

/-- So does the boundary of a disc between the two curves. -/
theorem hasWinding_of_isWhitneyDisk {u : C(closedBall (0 : ℂ) 1, ℂ)} {x y : ℂ}
    (hu : IsWhitneyDisk (spikedAxis 0) (arc 0) x y u) {n : ℤ} (hn : y - x = 2 * n) :
    ModelDisk.HasWinding (fun z => diskExtension u z - above) n := by
  have hm : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  refine hasWinding_above ((continuousOn_diskExtension u).mono sphere_subset_closedBall)
    (fun z hz hre => ?_) (fun z hz hre => ?_) ?_
  · rw [diskExtension_of_mem u (hm z hz)]
    exact hu.2.2.1 _ hz hre
  · rw [diskExtension_of_mem u (hm z hz)]
    exact hu.2.2.2 _ hz hre
  · rw [diskExtension_of_mem u (hm _ (by simp)), diskExtension_of_mem u (hm _ (by simp)),
      hu.2.1 _ rfl, hu.1 _ rfl, hn]

/-- The multiplicity above the spike of a class between the two curves. -/
theorem eq_of_hasClassMultiplicity {x y : Fin 1 → ℂ}
    {φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
      (torus.model (fun p : Fin 1 → ℂ => p) arc) x y} {m n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) spikedAxis arc above φ m)
    (hn : y 0 - x 0 = 2 * n) : m = n := by
  obtain ⟨U, hU, -, hm⟩ := h
  rw [← planeDisk_eval U] at hU
  exact (hasWinding_of_hasMultiplicity_eval hm).unique
    (hasWinding_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hU) hn)

/-- Between the corners every class but that of the bigon is cut out transversally. -/
theorem isTransverseClass_spiked {x y : Fin 1 → ℂ} (hx : x ∈ ({single (-1), single 1} : Set _))
    (hy : y ∈ ({single (-1), single 1} : Set _)) (hxy : y 0 - x 0 ≠ 2)
    (φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
      (torus.model (fun p : Fin 1 → ℂ => p) arc) x y) :
    IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) spikedAxis arc
      standardStructure φ := by
  have hsame : ∀ c : ℂ, c = -1 ∨ c = 1 → ∀ φ, IsKnotFilteredComplex.IsTransverseClass
      (x := single c) (y := single c) (fun p : Fin 1 → ℂ => p) spikedAxis arc standardStructure φ :=
    fun c hc φ => isTransverseClass_corner (fun _ h => Or.inl h) (fun _ h => h.imp_right And.left)
      hc φ
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hsame _ (Or.inl rfl) φ
  · exact absurd (by norm_num) hxy
  · -- a disc in this direction winds backwards
    rintro u ⟨-, hW, -, hhol⟩
    rw [← planeDisk_eval u] at hW hhol
    have h := (hasWinding_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hW) (n := -1)
      (by norm_num)).nonneg (continuousOn_diskExtension_sub _ _)
        (((isHolomorphicDisk_planeDisk_iff _).1 hhol).sub_const _)
    exact absurd h (by norm_num)
  · exact hsame _ (Or.inr rfl) φ

/-- A Maslov index for a family of curves is one for larger curves. -/
theorem hasMaslovIndex_mono {a a' b : Fin 1 → Set ℂ} (h : ∀ i, a i ⊆ a' i) {x y : Fin 1 → ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {μ : ℤ}
    (hμ : HasMaslovIndex (fun p : Fin 1 → ℂ => p) a b x y u μ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) a' b x y u μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, ⟨hc, P, τ, D, hα⟩, hβ, ⟨p, v, w, hp, hx, hΘx⟩,
    ⟨p', v', w', hp', hy, hΘy⟩, h0⟩ := hμ
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, ⟨hc, P, τ, D, fun t ht => ⟨(hα t ht).1, fun k =>
      ((hα t ht).2.1 k).imp (@h k _) (isTangentVector_mono (h k)), (hα t ht).2.2⟩⟩, hβ,
    ⟨p, v, w, hp, fun k => (hx k).imp (@h k _) (.imp_left (isTangentVector_mono (h k))), hΘx⟩,
    ⟨p', v', w', hp', fun k => (hy k).imp (@h k _) (.imp_left (isTangentVector_mono (h k))), hΘy⟩,
    h0⟩

/-! ### In the first symmetric product -/

/-- The charts of the first power of the plane are those of the plane. -/
theorem chartedSpace_eq : FirstPower.chartedSpace ℂ = chartedSpaceSelf (Fin 1 → ℂ) := by
  have key : (OpenPartialHomeomorph.pi fun _ : Fin 1 => OpenPartialHomeomorph.refl ℂ) =
      OpenPartialHomeomorph.refl (Fin 1 → ℂ) := by
    ext <;> simp
  refine ChartedSpace.ext ?_ (funext fun x => key)
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [show f = fun _ => OpenPartialHomeomorph.refl ℂ from funext fun i => hf i (mem_univ _)]
    exact key
  · rintro rfl
    exact ⟨fun _ => OpenPartialHomeomorph.refl ℂ, fun i _ => rfl, key⟩

/-- The plane is its own first symmetric product. -/
theorem exists_diffeomorph : ∃ Φ : (Fin 1 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
    SymmetricProductSpace ℂ 1, ∀ p, Φ p = SymmetricProductSpace.mk p := by
  rw [← chartedSpace_eq]
  exact ⟨FirstPower.symmDiffeomorph ℂ, fun _ => rfl⟩

/-- The bigon lies in the closed upper half plane. -/
theorem im_bigonMap_nonneg {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (bigonMap z).im := by
  have hn : ∀ w, ‖Complex.exp (Complex.I * bigonMap w)‖ = Real.exp (-(bigonMap w).im) := fun w => by
    rw [Complex.norm_exp]
    simp
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) (C := 1)
    (f := fun w => Complex.exp (Complex.I * bigonMap w)) isBounded_ball
    (.mk_ball (differentiableOn_bigonMap.const_mul _).cexp
      (continuousOn_const.mul continuousOn_bigonMap).cexp)
    (fun w hw => ?_) (z := z) (by rwa [closure_ball _ one_ne_zero])
  · rw [hn, Real.exp_le_one_iff] at h
    linarith
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [hn, Real.exp_le_one_iff, neg_nonpos]
    rcases le_total 0 w.re with h | h
    · exact (im_bigonMap_of_re_nonneg hw h).ge
    · exact im_bigonMap_nonneg_of_re_nonpos hw h

/-- The bigon has a multiplicity at every point off the curves, which is not negative. -/
theorem exists_hasMultiplicity_bigon {p : ℂ} (hp : p ∉ ⋃ i, spikedAxis i ∪ arc i) :
    ∃ m ≥ 0, HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk bigonDisk) m := by
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hp
  obtain ⟨h1, h2⟩ := hp 0
  have him : p.im ≠ 0 := fun h => h1 (Or.inl h)
  rcases lt_trichotomy ‖p‖ 1 with hn | hn | hn
  · rcases him.lt_or_gt with h | h
    · exact ⟨0, le_rfl, (hasMultiplicity_bigonDisk_iff_of_off (Or.inl ⟨hn, h⟩)).2 rfl⟩
    · exact ⟨1, zero_le_one, (hasMultiplicity_bigonDisk_iff_of_im_pos hn h).2 rfl⟩
  · obtain rfl : p = -Complex.I := by_contra fun h => h2 ⟨hn, h⟩
    refine ⟨0, le_rfl, (hasMultiplicity_iff_of_forall_ne fun z hz => ?_).2 rfl⟩
    have := im_bigonMap_nonneg z.2
    rw [← bigonDisk_apply, hz] at this
    norm_num at this
  · exact ⟨0, le_rfl, (hasMultiplicity_bigonDisk_iff_of_off (Or.inr ⟨hn, him⟩)).2 rfl⟩

/-- Multiplication by `i` on the first symmetric product of the plane. -/
noncomputable abbrev symStructure :
    EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- **Classes of the plane are classes of its first symmetric product**, with the same indices and
multiplicities, and cut out transversally as in the plane. -/
theorem exists_classEquiv (a b : Fin 1 → Set ℂ) (x y : Fin 1 → ℂ) :
    ∃ e : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) a)
        (torus.model (fun p : Fin 1 → ℂ => p) b) x y ≃
        WhitneyClass (torus a) (torus b) (SymmetricProductSpace.mk x) (SymmetricProductSpace.mk y),
      ∀ φ, (∀ μ, IsMaslovIndex a b (e φ) μ ↔
          HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) a b φ μ) ∧
        (∀ p n, IsClassMultiplicity a b p (e φ) n ↔
          HasClassMultiplicity (fun p : Fin 1 → ℂ => p) a b p φ n) ∧
        (IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a b symStructure (e φ) ↔
          IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) a b standardStructure
            φ) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph
  have h := ModuliTransport.intertwines_smul_I Φ
  rw [← hΦ x, ← hΦ y]
  refine ⟨MaslovTransport.classEquiv Φ.toHomeomorph hΦ a b x y, fun φ =>
    ⟨ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ hΦ a b φ,
      fun p n => ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph hΦ a b p φ n,
      fun ht => ?_, isTransverseClass_classEquiv (Φ := ModuliTransport.realDiffeomorph Φ) h
        isAlmostComplexPath_standardStructure hΦ⟩⟩
  -- carried back, the class is the given one
  have hback := isTransverseClass_classEquiv (q' := fun p : Fin 1 → ℂ => p)
    (Φ := (ModuliTransport.realDiffeomorph Φ).symm) h.symm
    (ModuliTransport.isAlmostComplexPath_of_intertwines h isAlmostComplexPath_standardStructure)
    (fun p => (congrArg Φ.symm (hΦ p).symm).trans (Φ.symm_apply_apply p)) ht
  have key : ∀ {x' y' : Fin 1 → ℂ} (u' : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ))
      (hu' : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) a)
        (torus.model (fun p : Fin 1 → ℂ => p) b) x' y' u') (u hu), u' = u → x' = x → y' = y →
      IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) a b standardStructure
          (Quot.mk _ ⟨u', hu'⟩ : WhitneyClass _ _ x' y') →
        IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) a b standardStructure
          (Quot.mk _ ⟨u, hu⟩ : WhitneyClass _ _ x y) := by
    rintro _ _ _ _ _ _ rfl rfl rfl h
    exact h
  obtain ⟨u, hu⟩ := φ
  exact key _ _ _ hu (ContinuousMap.ext fun z => Φ.symm_apply_apply (u z))
    (Φ.symm_apply_apply x) (Φ.symm_apply_apply y) hback

/-- The corners of the axis with a spike and the circle. -/
def corners : Set (SymmetricProductSpace ℂ 1) :=
  SymmetricProductSpace.mk '' {single (-1), single 1}

/-- **Between the corners a class is cut out transversally or has multiplicity one** above the
spike. -/
theorem isTransverseClass_or {x y : SymmetricProductSpace ℂ 1} (hx : x ∈ corners)
    (hy : y ∈ corners) (φ : WhitneyClass (torus spikedAxis) (torus arc) x y) :
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk spikedAxis arc symStructure φ ∨
      IsClassMultiplicity spikedAxis arc above φ 1 := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨e, he⟩ := exists_classEquiv spikedAxis arc x y
  obtain ⟨φ, rfl⟩ := e.surjective φ
  by_cases hxy : y 0 - x 0 = 2
  · right
    have hoff := above_notMem
    simp only [mem_iUnion, mem_union, not_exists, not_or] at hoff
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (hoff k).1) (fun k => (hoff k).2)
      (e φ)
    rwa [eq_of_hasClassMultiplicity (((he φ).2.1 _ _).1 hn) (n := 1) (by rw [hxy]; norm_num)] at hn
  · exact Or.inl ((he φ).2.2.2 (isTransverseClass_spiked hx hy hxy φ))

/-- **The class of the bigon** has Maslov index one, has no negative multiplicity, misses the points
outside the unit disc and is not cut out transversally. -/
theorem exists_bigon : ∃ x ∈ corners, ∃ y ∈ corners,
    ∃ φ : WhitneyClass (torus spikedAxis) (torus arc) x y, IsMaslovIndex spikedAxis arc φ 1 ∧
      (∀ p ∉ ⋃ i, spikedAxis i ∪ arc i, ∃ m ≥ 0, IsClassMultiplicity spikedAxis arc p φ m) ∧
      IsClassMultiplicity spikedAxis arc (2 * Complex.I) φ 0 ∧
      ¬ IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk spikedAxis arc
        symStructure φ := by
  obtain ⟨hW, hno⟩ := exists_bigon_spiked_not_isOver
  obtain ⟨e, he⟩ := exists_classEquiv spikedAxis arc (single (-1)) (single 1)
  obtain ⟨h1, h2, h3⟩ := he (Quot.mk _ ⟨_, hW⟩)
  refine ⟨_, mem_image_of_mem _ (Or.inl rfl), _, mem_image_of_mem _ (Or.inr rfl), _,
    (h1 1).2 ⟨_, hW, rfl, hasMaslovIndex_mono (fun _ _ => Or.inl)
      ((hasMaslovIndex_iff_one_of_isWhitneyDisk isWhitneyDisk_planeDisk_bigonDisk).2 rfl)⟩,
    fun p hp => (exists_hasMultiplicity_bigon hp).imp fun m hm =>
      ⟨hm.1, (h2 p m).2 ⟨_, hW, rfl, hm.2⟩⟩,
    (h2 _ 0).2 ⟨_, hW, rfl, (hasMultiplicity_bigonDisk_iff_of_off (Or.inr ⟨by simp, by simp⟩)).2
      rfl⟩, fun h => ?_⟩
  obtain ⟨r, hr, hmap, -⟩ := h3.1 h _
    ⟨isAlmostComplexPath_standardStructure, hW, rfl, isHolomorphicDisk_planeDisk_bigonDisk⟩
  exact hno r hr hmap

/-- The constant disc at a corner has Maslov index zero and no multiplicities. -/
theorem exists_constant_corner : ∃ x ∈ corners,
    ∃ φ : WhitneyClass (torus spikedAxis) (torus arc) x x, IsMaslovIndex spikedAxis arc φ 0 ∧
      ∀ p ∉ ⋃ i, spikedAxis i ∪ arc i, IsClassMultiplicity spikedAxis arc p φ 0 := by
  have h1 : (1 : ℂ) ∈ arc 0 := ⟨norm_one, fun h => by simpa using congrArg Complex.re h⟩
  have hW : ∀ {A : Fin 1 → Set ℂ}, (∀ w : ℂ, w.im = 0 → w ∈ A 0) →
      IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) A)
        (torus.model (fun p : Fin 1 → ℂ => p) arc) (single 1) (single 1)
        (planeDisk (ContinuousMap.const _ 1)) := fun hA =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => FirstPower.mem_torus_model_iff.2
      (hA _ Complex.one_im), fun _ _ _ => FirstPower.mem_torus_model_iff.2 h1⟩
  obtain ⟨e, he⟩ := exists_classEquiv spikedAxis arc (single 1) (single 1)
  obtain ⟨h2, h3, -⟩ := he (Quot.mk _ ⟨_, hW fun _ h => Or.inl h⟩)
  refine ⟨_, mem_image_of_mem _ (Or.inr rfl), _, (h2 0).2 ⟨_, hW fun _ h => Or.inl h, rfl,
    hasMaslovIndex_mono (fun _ _ => Or.inl) ((hasMaslovIndex_iff_zero_of_isWhitneyDisk
      (hW (A := axis) fun _ h => h)).2 rfl)⟩, fun p hp => (h3 p 0).2 ⟨_, hW fun _ h => Or.inl h,
    rfl, (hasMultiplicity_iff_of_forall_ne fun z hz => hp (mem_iUnion.2 ⟨0, Or.inr ?_⟩)).2 rfl⟩⟩
  rw [← hz]
  exact h1

/-- **The class of the constant disc** at the crossing of the imaginary axis and the rational points
of the real axis has Maslov index zero, misses the points off the imaginary axis and is not cut out
transversally. -/
theorem exists_constant :
    ∃ φ : WhitneyClass (torus rationalAxis) (torus imaginaryAxis) (SymmetricProductSpace.mk 0)
        (SymmetricProductSpace.mk 0), IsMaslovIndex rationalAxis imaginaryAxis φ 0 ∧
      IsClassMultiplicity rationalAxis imaginaryAxis (1 + Complex.I) φ 0 ∧
      ¬ IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk rationalAxis imaginaryAxis
        symStructure φ := by
  obtain ⟨φ, hμ, hφ⟩ := FurtherTheory.RationalAxis.exists_not_isTransverseClass
  obtain ⟨e, he⟩ := exists_classEquiv rationalAxis imaginaryAxis 0 0
  refine ⟨e φ, ((he φ).1 0).2 hμ, ?_, fun h => hφ ((he φ).2.2.1 h)⟩
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := 1 + Complex.I) (a := rationalAxis)
    (b := imaginaryAxis) (fun _ h => by simpa using h.1) (fun _ h => by simp at h) (e φ)
  suffices h : 0 = n by rwa [h]
  obtain ⟨U, hU, -, hm⟩ := ((he φ).2.1 _ _).1 hn
  rw [← planeDisk_eval U] at hU
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_planeDisk_iff.1 hU
  have hz : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  refine (ModelDisk.hasWinding_of_slitPlane ((continuousOn_diskExtension_sub _ _).mono
    sphere_subset_closedBall) (fun z hn hre => Or.inr ?_) (fun z hn hre => Or.inl ?_) ?_).unique
    (hasWinding_of_hasMultiplicity_eval hm)
  · rw [diskExtension_of_mem _ (hz z hn), Complex.sub_im, (h3 ⟨z, hz z hn⟩ hn hre).1]
    simp
  · rw [diskExtension_of_mem _ (hz z hn), Complex.neg_re, Complex.sub_re,
      show _ = (0 : ℝ) from h4 ⟨z, hz z hn⟩ hn hre]
    simp
  · rw [diskExtension_of_mem _ (hz _ (by simp)), diskExtension_of_mem _ (hz _ (by simp)),
      h2 _ rfl, h1 _ rfl]
    simp

end StatementNotions.PlaneDiscs
