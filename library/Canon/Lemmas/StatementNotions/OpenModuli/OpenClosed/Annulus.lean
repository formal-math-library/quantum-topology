/-
Simply connected parts of the collars of open and closed boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.FiniteCohomology
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace
import Canon.StatementNotions.OpenModuli.OpenClosedFamily
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Simply connected parts of collars

The collar of an open boundary is simply connected. The collar of a closed boundary is an annulus,
which is covered by two simply connected parts, the annuli without a ray.

## Main results

* `StatementNotions.OpenModuli.exists_parts`
-/

open Set Topology Function Complex
open scoped Real

noncomputable section

namespace StatementNotions.OpenModuli

/-- The annulus `1 < |z| < 8`. -/
def annulus : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 8}

theorem isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The logarithms of the points of the annulus outside the negative ray. -/
def logAnnulus : Set ℂ := Ioo 0 (Real.log 8) ×ℂ Ioo (-π) π

theorem mem_annulus_of_log {u w : ℂ} (hu : ‖u‖ = 1) (h : w.re ∈ Ioo 0 (Real.log 8)) :
    u * exp w ∈ annulus := by
  show 1 < ‖_‖ ∧ ‖_‖ < 8
  rw [norm_mul, hu, one_mul, norm_exp]
  exact ⟨Real.one_lt_exp_iff.2 h.1, (Real.lt_log_iff_exp_lt (by norm_num)).1 h.2⟩

/-- The annulus without the ray opposite to `u`. -/
def logSlit (u : ℂ) (hu : ‖u‖ = 1) (w : logAnnulus) : annulus :=
  ⟨u * exp w, mem_annulus_of_log hu w.2.1⟩

theorem isOpenEmbedding_logSlit (u : ℂ) (hu : ‖u‖ = 1) : IsOpenEmbedding (logSlit u hu) := by
  have h0 : u ≠ 0 := fun h => by simp [h] at hu
  have h1 : IsOpenEmbedding
      fun w : logAnnulus => (⟨w, w.2.2⟩ : expOpenPartialHomeomorph.source) := by
    refine .of_comp _ expOpenPartialHomeomorph.open_source.isOpenEmbedding_subtypeVal ?_
    exact (isOpen_Ioo.reProdIm isOpen_Ioo).isOpenEmbedding_subtypeVal
  refine .of_comp _ isOpen_annulus.isOpenEmbedding_subtypeVal ?_
  exact (Homeomorph.mulLeft₀ u h0).isOpenEmbedding.comp
    (expOpenPartialHomeomorph.isOpenEmbedding_restrict.comp h1)

theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage reLm).inter (ht.linear_preimage imLm)

instance : ContractibleSpace logAnnulus :=
  (convex_reProdIm (convex_Ioo 0 (Real.log 8)) (convex_Ioo (-π) π)).contractibleSpace
    ⟨⟨Real.log 2, 0⟩, ⟨Real.log_pos one_lt_two, Real.log_lt_log two_pos (by norm_num)⟩,
      neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩

theorem mem_range_logSlit {u : ℂ} {hu : ‖u‖ = 1} {z : annulus} :
    z ∈ range (logSlit u hu) ↔ u⁻¹ * z ∈ slitPlane := by
  have h0 : u ≠ 0 := fun h => by simp [h] at hu
  constructor
  · rintro ⟨w, rfl⟩
    show u⁻¹ * (u * exp w) ∈ _
    rw [inv_mul_cancel_left₀ h0]
    exact expOpenPartialHomeomorph.map_source w.2.2
  · intro h
    have h1 := expOpenPartialHomeomorph.map_target h
    have hz : ‖u⁻¹ * z.1‖ = ‖z.1‖ := by rw [norm_mul, norm_inv, hu, inv_one, one_mul]
    refine ⟨⟨log (u⁻¹ * z), ⟨?_, ?_⟩, h1⟩, Subtype.ext ?_⟩
    · rw [log_re, hz]
      exact Real.log_pos z.2.1
    · rw [log_re, hz]
      exact Real.log_lt_log (one_pos.trans z.2.1) z.2.2
    · show u * exp (log (u⁻¹ * z)) = z
      rw [exp_log (slitPlane_ne_zero h), mul_inv_cancel_left₀ h0]

/-- Points of the annulus on the same side of the real line are joined there. -/
theorem joinedIn_annulus {x y : annulus} (h : 0 < x.1.im * y.1.im) :
    JoinedIn {z : annulus | z.1.im ≠ 0} x y := by
  obtain ⟨u, hu, hx, hy⟩ : ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ 0 < (u * x).im ∧ 0 < (u * y).im := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨1, .inl rfl, by simpa, by simpa⟩
    · exact ⟨-1, .inr rfl, by simpa, by simpa⟩
  have hu1 : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
  have hu2 : ∀ z, u * (u * z) = z := fun z => by rcases hu with rfl | rfl <;> simp
  have hW := (convex_reProdIm (convex_Ioo 0 (Real.log 8)) (convex_Ioo 0 π)).isPathConnected
    ⟨⟨Real.log 2, π / 2⟩, ⟨Real.log_pos one_lt_two, Real.log_lt_log two_pos (by norm_num)⟩,
      by positivity, by linarith [Real.pi_pos]⟩
  have : PathConnectedSpace (Ioo 0 (Real.log 8) ×ℂ Ioo 0 π) :=
    isPathConnected_iff_pathConnectedSpace.1 hW
  let f : (Ioo 0 (Real.log 8) ×ℂ Ioo 0 π) → annulus := fun w =>
    ⟨u * exp w, mem_annulus_of_log hu1 w.2.1⟩
  have hf : Continuous f :=
    (continuous_const.mul (continuous_exp.comp continuous_subtype_val)).subtype_mk _
  have key : ∀ z : annulus, 0 < (u * z).im → z ∈ range f := fun z hz => by
    have h0 : u * z ≠ 0 := fun h => by simp [h] at hz
    have hn : ‖u * z.1‖ = ‖z.1‖ := by rw [norm_mul, hu1, one_mul]
    refine ⟨⟨log (u * z), ⟨?_, ?_⟩, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [log_re, hn]
      exact Real.log_pos z.2.1
    · rw [log_re, hn]
      exact Real.log_lt_log (one_pos.trans z.2.1) z.2.2
    · rw [log_im]
      exact (arg_nonneg_iff.2 hz.le).lt_of_ne fun h => hz.ne' (arg_eq_zero_iff.1 h.symm).2
    · rw [log_im]
      exact arg_lt_pi_iff.2 (.inr hz.ne')
    · show u * exp (log (u * z)) = z
      rw [exp_log h0, hu2]
  refine ((isPathConnected_range hf).joinedIn _ (key x hx) _ (key y hy)).mono ?_
  rintro _ ⟨w, rfl⟩
  have hw : (exp w.1).im ≠ 0 := by
    rw [exp_im]
    exact (mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo w.2.2)).ne'
  show (u * exp w).im ≠ 0
  rcases hu with rfl | rfl
  · rwa [one_mul]
  · rwa [neg_one_mul, neg_im, neg_ne_zero]

/-- The set `f '' P` is covered by two closed sets in simply connected open sets, whose overlap is
joined to finitely many points. -/
def HasParts {H S : Type*} [TopologicalSpace H] [TopologicalSpace S] (f : H → S) (P : Set H) :
    Prop :=
  ∃ E C : Bool → Set S, (∀ s, IsOpen (E s) ∧ IsPathConnected (E s) ∧ IsRelSimplyConnected (E s) ∧
    C s ⊆ E s ∧ IsClosed (C s) ∧ C s ⊆ f '' P) ∧
    (∀ x ∈ f '' interior P, ∃ s, x ∈ interior (C s)) ∧
    ∃ G : Set S, G.Finite ∧ ∀ x ∈ C true ∩ C false, ∃ y ∈ G, JoinedIn (E true ∩ E false) x y

/-- The part of the annulus that is far from the ray opposite to `u`. -/
def sector (u : ℂ) : Set annulus := {z | -‖z.1‖ / 2 ≤ (u * z).re}

theorem isClosed_sector (u : ℂ) : IsClosed (sector u) := isClosed_le (by fun_prop) (by fun_prop)

theorem mem_interior_sector {u : ℂ} {z : annulus} (h : -‖z.1‖ / 2 < (u * z).re) :
    z ∈ interior (sector u) := by
  have ho : IsOpen {z : annulus | -‖z.1‖ / 2 < (u * z).re} := isOpen_lt (by fun_prop) (by fun_prop)
  exact interior_maximal (ofPred_subset_ofPred.2 fun _ => le_of_lt) ho h

theorem sector_subset {u : ℂ} (hu : ‖u‖ = 1) (hu' : u = 1 ∨ u = -1) :
    sector u ⊆ range (logSlit u hu) := by
  intro z hz
  refine mem_range_logSlit.2 ?_
  have h1 : u⁻¹ = u := by rcases hu' with rfl | rfl <;> simp
  have hn : ‖u * z.1‖ = ‖z.1‖ := by rw [norm_mul, hu, one_mul]
  rw [h1]
  by_cases h : (u * z.1).im = 0
  · refine .inl ?_
    have h2 : |(u * z.1).re| = ‖z.1‖ := (abs_re_eq_norm.2 h).trans hn
    have h3 : -‖z.1‖ / 2 ≤ (u * z.1).re := hz
    have h4 : 1 < ‖z.1‖ := z.2.1
    rcases abs_cases (u * z.1).re with h | h <;> linarith
  · exact .inr h

theorem im_ne_zero_of_mem_sector {z : annulus} (h : z ∈ sector 1) (h' : z ∈ sector (-1)) :
    z.1.im ≠ 0 := fun h0 => by
  have h1 : |z.1.re| = ‖z.1‖ := abs_re_eq_norm.2 h0
  have h2 : -‖z.1‖ / 2 ≤ (1 * z.1).re := h
  have h3 : -‖z.1‖ / 2 ≤ (-1 * z.1).re := h'
  have h4 : 1 < ‖z.1‖ := z.2.1
  rw [one_mul] at h2
  rw [neg_one_mul, neg_re] at h3
  rcases abs_cases z.1.re with h | h <;> linarith

/-- An annulus has parts. -/
theorem hasParts_annulus {S : Type*} [TopologicalSpace S] {f : annulus → S} (hf : IsOpenEmbedding f)
    {P : Set annulus} (hP : IsClosed P) (hfP : ∀ Q ⊆ P, IsClosed Q → IsClosed (f '' Q)) :
    HasParts f P := by
  let u : Bool → ℂ := fun s => cond s 1 (-1)
  have hu : ∀ s, ‖u s‖ = 1 := fun s => by cases s <;> simp [u]
  have hu' : ∀ s, u s = 1 ∨ u s = -1 := fun s => by cases s <;> simp [u]
  refine ⟨fun s => f '' range (logSlit (u s) (hu s)), fun s => f '' (P ∩ sector (u s)), fun s => ?_,
    ?_, f '' (Subtype.val ⁻¹' {2 * I, -2 * I}), ?_, ?_⟩
  · dsimp only
    rw [← range_comp]
    have hg := hf.comp (isOpenEmbedding_logSlit (u s) (hu s))
    refine ⟨hg.isOpen_range, isPathConnected_range hg.continuous, isRelSimplyConnected_range hg, ?_,
      hfP _ inter_subset_left (hP.inter (isClosed_sector _)), image_mono inter_subset_left⟩
    rw [range_comp]
    exact image_mono (inter_subset_right.trans (sector_subset _ (hu' s)))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, z ∈ interior (sector (u s)) := by
      have h2 : 1 < ‖z.1‖ := z.2.1
      rcases le_total 0 z.1.re with h | h
      · refine ⟨true, mem_interior_sector ?_⟩
        simp only [u, cond_true, one_mul]
        linarith
      · refine ⟨false, mem_interior_sector ?_⟩
        simp only [u, cond_false, neg_one_mul, neg_re]
        linarith
    refine ⟨s, hf.isOpenMap.image_interior_subset _ ⟨z, ?_, rfl⟩⟩
    rw [interior_inter]
    exact ⟨hz, hs⟩
  · exact ((toFinite _).preimage Subtype.val_injective.injOn).image f
  · rintro x ⟨⟨z, ⟨-, hz⟩, rfl⟩, w, ⟨-, hw⟩, e⟩
    obtain rfl := hf.injective e
    obtain ⟨y, hy, hyz⟩ : ∃ y : annulus, y.1 ∈ ({2 * I, -2 * I} : Set ℂ) ∧ 0 < w.1.im * y.1.im := by
      have h2 : ∀ z ∈ ({2 * I, -2 * I} : Set ℂ), z ∈ annulus := by
        rintro z (rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩
      rcases (im_ne_zero_of_mem_sector hz hw).lt_or_gt with h | h
      · exact ⟨⟨-2 * I, h2 _ (.inr rfl)⟩, .inr rfl, mul_pos_of_neg_of_neg h (by simp)⟩
      · exact ⟨⟨2 * I, h2 _ (.inl rfl)⟩, .inl rfl, mul_pos h (by simp)⟩
    refine ⟨f y, ⟨y, hy, rfl⟩, ?_⟩
    have h : ∀ s, ∀ z : annulus, z.1.im ≠ 0 → z ∈ range (logSlit (u s) (hu s)) := fun s z hz => by
      refine mem_range_logSlit.2 (.inr ?_)
      cases s <;> simpa [u] using hz
    refine ((joinedIn_annulus hyz).map hf.continuous).mono ?_
    exact subset_inter (image_mono (h true)) (image_mono (h false))

variable {c o : ℕ}

theorem norm_mk_sub (x : Plane) : ‖(⟨x 1, x 0 - 9⟩ : ℂ)‖ = ‖x - !₂[9, 0]‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  simp [add_comm]

/-- The collar of a closed boundary is an annulus. -/
def collarAnnulus (k : Fin c) : collar (.inl k : Fin c ⊕ Fin o) ≃ₜ annulus where
  toFun x := ⟨⟨x.1.1 1, x.1.1 0 - 9⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_mk_sub]
    exact x.2⟩
  invFun z := ⟨⟨!₂[z.1.im + 9, z.1.re], by
    have h := (abs_im_le_norm z.1).trans_lt z.2.2
    show 0 ≤ z.1.im + 9
    linarith [(abs_lt.1 h).1]⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [← norm_mk_sub, show (⟨_, _⟩ : ℂ) = z.1 from Complex.ext (by simp) (by simp)]
    exact z.2⟩
  left_inv x := Subtype.ext (Subtype.ext (by ext i; fin_cases i <;> simp))
  right_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  continuous_toFun := by
    have h : Continuous fun x : collar (.inl k : Fin c ⊕ Fin o) => equivRealProdCLM.symm
        ((x.1.1 1, x.1.1 0 - 9) : ℝ × ℝ) := by fun_prop
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous fun z : annulus => (!₂[z.1.im + 9, z.1.re] : Plane) := by fun_prop
    exact (h.subtype_mk _).subtype_mk _

/-- Collars have parts. -/
theorem hasParts_collar {S : Type*} [TopologicalSpace S] (i : Fin c ⊕ Fin o) {f : collar i → S}
    (hf : IsOpenEmbedding f) {P : Set (collar i)} (hP : IsClosed P)
    (hfP : ∀ Q ⊆ P, IsClosed Q → IsClosed (f '' Q)) : HasParts f P := by
  rcases i with k | k
  · let e := collarAnnulus (o := o) k
    have he : ∀ Q : Set annulus, f ∘ e.symm '' Q = f '' (e ⁻¹' Q) := fun Q => by
      rw [image_comp, e.image_symm]
    have he' : ∀ Q, f ∘ e.symm '' (e.symm ⁻¹' Q) = f '' Q := fun Q => by
      rw [he, ← preimage_comp, e.symm_comp_self, preimage_id]
    obtain ⟨E, C, h₁, h₂, h₃⟩ := hasParts_annulus (hf.comp e.symm.isOpenEmbedding)
      (hP.preimage e.symm.continuous) fun Q hQ hQ' =>
        (he Q).symm ▸ hfP _ (fun z hz => by simpa using hQ hz) (hQ'.preimage e.continuous)
    rw [← e.symm.preimage_interior, he'] at h₂
    rw [he'] at h₁
    exact ⟨E, C, h₁, h₂, h₃⟩
  · have : SimplyConnectedSpace (collar (.inr k : Fin c ⊕ Fin o)) :=
      inferInstanceAs (SimplyConnectedSpace halfAnnulus)
    refine ⟨fun _ => range f, fun _ => f '' P, fun _ => ⟨hf.isOpen_range,
      isPathConnected_range hf.continuous, isRelSimplyConnected_range hf, image_subset_range _ _,
      hfP P subset_rfl hP, subset_rfl⟩, fun x hx => ⟨true, hf.isOpenMap.image_interior_subset _ hx⟩,
      {f (Classical.arbitrary _)}, finite_singleton _, fun x hx => ⟨_, rfl, ?_⟩⟩
    rw [inter_self]
    exact (isPathConnected_range hf.continuous).joinedIn _ (image_subset_range _ _ hx.1) _ ⟨_, rfl⟩

end StatementNotions.OpenModuli
