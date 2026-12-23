import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Disjoint smooth arcs across the disc

Two systems of disjoint smooth arcs across the closed unit disc, transversal to the circle, with
the same ends and the same points near the circle, are carried onto each other by a motion of the
plane with compact support in the open disc. The proof moves the disc onto the half plane.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A smooth embedded arc across the closed unit disc that meets the circle transversally. -/
structure IsSmoothDiscArc (u : ℝ → ℂ) : Prop extends IsDiscArc u where
  smooth : ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ u U
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0
  transverse : ∀ t : ℝ, t = 0 ∨ t = 1 → deriv (fun x => normSq (u x)) t ≠ 0

/-- The map of the disc to the half plane that takes the point `b` of the circle to infinity. -/
def cayley (b z : ℂ) : ℂ := I * (b + z) / (b - z)

/-- The inverse of `cayley`. -/
def cayleyInv (b w : ℂ) : ℂ := b * (w - I) / (w + I)

variable {b : ℂ}

lemma cayley_im (hb : ‖b‖ = 1) (z : ℂ) :
    (cayley b z).im = (1 - normSq z) / normSq (b - z) := by
  have hb' : normSq b = 1 := by rw [normSq_eq_norm_sq, hb, one_pow]
  rw [cayley, div_im, ← sub_div]
  congr 1
  simp only [normSq_apply] at hb' ⊢
  simp
  linarith

lemma cayleyInv_cayley (hb : b ≠ 0) {z : ℂ} (hz : z ≠ b) : cayleyInv b (cayley b z) = z := by
  have h1 : b - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : cayley b z + I ≠ 0 := by
    rw [cayley, div_add' _ _ _ h1]
    refine div_ne_zero ?_ h1
    rw [show I * (b + z) + I * (b - z) = 2 * I * b by ring]
    simp [hb, I_ne_zero]
  rw [cayleyInv, div_eq_iff h2, cayley]
  field_simp
  ring

lemma cayley_cayleyInv (hb : b ≠ 0) {w : ℂ} (hw : w + I ≠ 0) :
    cayleyInv b w ≠ b ∧ cayley b (cayleyInv b w) = w := by
  have hne : cayleyInv b w ≠ b := fun e => by
    rw [cayleyInv, div_eq_iff hw] at e
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hb (by linear_combination -e)
  refine ⟨hne, ?_⟩
  rw [cayley, div_eq_iff (sub_ne_zero.2 hne.symm), cayleyInv]
  field_simp
  ring

lemma infinite_sphere : (sphere (0 : ℂ) 1).Infinite := by
  have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun x : Ioo (0 : ℝ) 1 => (Circle.exp x : ℂ)) (fun x y e => Subtype.ext ?_)
    fun x => by simp
  exact Circle.exp_injOn_Ico (a := 0) (b := 1) (by linarith [Real.two_le_pi])
    ⟨x.2.1.le, x.2.2⟩ ⟨y.2.1.le, y.2.2⟩ (Subtype.ext e)

lemma ne_of_mem_ball (hb : ‖b‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ≠ b := fun e => by
  rw [mem_ball_zero_iff, e, hb] at hz
  exact lt_irrefl _ hz

lemma add_I_ne_zero {w : ℂ} (hw : w ∈ upperHalfSet) : w + I ≠ 0 := fun e => by
  have h : 0 < w.im := hw
  have := congrArg Complex.im e
  simp at this
  linarith

lemma mapsTo_cayley (hb : ‖b‖ = 1) : MapsTo (cayley b) (ball 0 1) upperHalfSet := fun z hz => by
  show 0 < (cayley b z).im
  rw [cayley_im hb]
  refine div_pos ?_ (normSq_pos.2 (sub_ne_zero.2 (ne_of_mem_ball hb hz).symm))
  have := mem_ball_zero_iff.1 hz
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

lemma mapsTo_cayleyInv (hb : ‖b‖ = 1) :
    MapsTo (cayleyInv b) upperHalfSet (ball 0 1) := fun w hw => by
  obtain ⟨hne1, e⟩ := cayley_cayleyInv (b := b) (fun e => by simp [e] at hb) (add_I_ne_zero hw)
  have h : 0 < (cayley b (cayleyInv b w)).im := by rw [e]; exact hw
  rw [cayley_im hb, div_pos_iff_of_pos_right (normSq_pos.2 (sub_ne_zero.2 hne1.symm)),
    sub_pos, normSq_eq_norm_sq] at h
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (cayleyInv b w)]

lemma contDiffOn_cayley : ContDiffOn ℝ ∞ (cayley b) {b}ᶜ :=
  (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).mul
    ((contDiffOn_const.sub contDiffOn_id).inv fun _ hz => sub_ne_zero.2 (Ne.symm hz))

lemma contDiffOn_cayleyInv : ContDiffOn ℝ ∞ (cayleyInv b) {w | w + I ≠ 0} :=
  (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).mul
    ((contDiffOn_id.add contDiffOn_const).inv fun _ hw => hw)

/-- The map to the half plane takes smooth arcs across the disc to arcs in the half plane. -/
lemma IsSmoothDiscArc.cayley_arc {u : ℝ → ℂ} (hu : IsSmoothDiscArc u) (hb : ‖b‖ = 1)
    (h0 : u 0 ≠ b) (h1 : u 1 ≠ b) : IsHalfPlaneArc (cayley b ∘ u) := by
  obtain ⟨U, hU, hsub, hus⟩ := hu.smooth
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ b := fun t ht => by
    rcases ht.1.eq_or_lt with r | r
    · rwa [← r]
    rcases ht.2.eq_or_lt with r' | r'
    · rwa [r']
    intro e
    have := mem_ball_zero_iff.1 (hu.mapsTo ⟨r, r'⟩)
    rw [e, hb] at this
    exact lt_irrefl _ this
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (deriv u t) t := fun t ht =>
    ((hus.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)).hasDerivAt
  have hcd : ∀ z : ℂ, z ≠ b → HasDerivAt (cayley b) (2 * I * b / (b - z) ^ 2) z := fun z hz => by
    refine (((hasDerivAt_id z).const_add b).const_mul I |>.div
      ((hasDerivAt_id z).const_sub b) (sub_ne_zero.2 hz.symm)).congr_deriv ?_
    simp only [id_eq]
    ring
  have himd : ∀ t : ℝ, t = 0 ∨ t = 1 → (deriv (cayley b ∘ u) t).im ≠ 0 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hn : normSq (u t) = 1 := by
      rw [normSq_eq_norm_sq]
      rcases ht with rfl | rfl
      exacts [by rw [hu.norm_zero, one_pow], by rw [hu.norm_one, one_pow]]
    have h2 : DifferentiableAt ℝ (fun x => normSq (b - u x)) t := by
      simp only [normSq_eq_norm_sq]
      exact (((hd t htI).differentiableAt.const_sub b).norm ℝ
        (sub_ne_zero.2 (hne t htI).symm)).pow 2
    have h3 : DifferentiableAt ℝ (fun x => normSq (u x)) t := by
      simp only [normSq_eq_norm_sq]
      exact (((hd t htI).differentiableAt).norm ℝ fun e => by simp [e] at hn).pow 2
    have hq : normSq (b - u t) ≠ 0 := by simp [sub_eq_zero, (hne t htI).symm]
    have h4 := ((h3.hasDerivAt.const_sub 1).div h2.hasDerivAt hq).congr_of_eventuallyEq
      (f₁ := fun x => (cayley b (u x)).im) (Eventually.of_forall fun x => cayley_im hb (u x))
    rw [← (imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hcd _ (hne t htI)).comp t (hd t htI)).differentiableAt.hasDerivAt).unique h4 |>.symm.trans
      (imCLM_apply _)]
    rw [hn, sub_self, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (hu.transverse t ht)) hq) (pow_ne_zero 2 hq)
  refine ⟨⟨U ∩ u ⁻¹' {b}ᶜ, hus.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
    fun t ht => ⟨hsub ht, hne t ht⟩,
    contDiffOn_cayley.comp (hus.mono inter_subset_left) fun t ht => ht.2⟩, fun t ht => ?_,
    fun s hs t ht e => hu.injOn hs ht ?_, fun t ht => ?_, ?_, ?_, himd 0 (.inl rfl),
    himd 1 (.inr rfl)⟩
  · rw [((hcd _ (hne t ht)).comp t (hd t ht)).deriv]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hb0)
      (pow_ne_zero 2 (sub_ne_zero.2 (hne t ht).symm))) (hu.deriv_ne t ht)
  · rw [← cayleyInv_cayley hb0 (hne s hs), ← cayleyInv_cayley hb0 (hne t ht)]
    exact congrArg _ e
  · show 0 < (cayley b (u t)).im
    rw [cayley_im hb]
    refine div_pos ?_ (normSq_pos.2 (sub_ne_zero.2 (hne t (Ioo_subset_Icc_self ht)).symm))
    have := mem_ball_zero_iff.1 (hu.mapsTo ht)
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (u t)]
  · show (cayley b (u 0)).im = 0
    rw [cayley_im hb, normSq_eq_norm_sq, hu.norm_zero, one_pow, sub_self, zero_div]
  · show (cayley b (u 1)).im = 0
    rw [cayley_im hb, normSq_eq_norm_sq, hu.norm_one, one_pow, sub_self, zero_div]

/-- Two systems of disjoint smooth arcs across the disc with the same ends and the same points
near the circle are carried onto each other by a motion with compact support in the open disc. -/
theorem exists_motion_discArcs {n : ℕ} {u v : Fin n → ℝ → ℂ} (hu : ∀ i, IsSmoothDiscArc (u i))
    (hv : ∀ i, IsSmoothDiscArc (v i)) (hdu : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hdv : Pairwise (Disjoint on fun i => v i '' Icc 0 1)) (h0 : ∀ i, v i 0 = u i 0)
    (h1 : ∀ i, v i 1 = u i 1) {ρ : ℝ} (hρ : ρ < 1)
    (hset : (⋃ i, u i '' Icc 0 1) \ closedBall 0 ρ = (⋃ i, v i '' Icc 0 1) \ closedBall 0 ρ) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ ball 0 1 ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i, T.toFun 1 '' (u i '' Icc 0 1) = v i '' Icc 0 1 := by
  -- a point of the circle that is no end
  obtain ⟨b, hb, hbend⟩ : ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ i, u i 0 ≠ b ∧ u i 1 ≠ b := by
    obtain ⟨b, hb, hn⟩ := infinite_sphere.exists_notMem_finset
      ((Finset.univ.image fun i => u i 0) ∪ Finset.univ.image fun i => u i 1)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hn
    exact ⟨b, by simpa using hb, fun i => ⟨hn.1 i, hn.2 i⟩⟩
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb
  have hne : ∀ (w : Fin n → ℝ → ℂ), (∀ i, IsSmoothDiscArc (w i)) → (∀ i, w i 0 = u i 0) →
      (∀ i, w i 1 = u i 1) → ∀ i, ∀ z ∈ w i '' Icc 0 1, z ≠ b := by
    rintro w hw e0 e1 i _ ⟨t, ht, rfl⟩ e
    rcases ht.1.eq_or_lt with r | r
    · exact (hbend i).1 (by rw [← e0 i, r, e])
    rcases ht.2.eq_or_lt with r' | r'
    · exact (hbend i).2 (by rw [← e1 i, ← r', e])
    have := mem_ball_zero_iff.1 ((hw i).mapsTo ⟨r, r'⟩)
    rw [e, hb] at this
    exact lt_irrefl _ this
  have hne' := hne v hv h0 h1
  have hne'' := hne u hu (fun _ => rfl) fun _ => rfl
  set u' : Fin n → ℝ → ℂ := fun i => cayley b ∘ u i
  set v' : Fin n → ℝ → ℂ := fun i => cayley b ∘ v i
  have hdis : ∀ (w : Fin n → ℝ → ℂ), (∀ i, ∀ z ∈ w i '' Icc 0 1, z ≠ b) →
      Pairwise (Disjoint on fun i => w i '' Icc 0 1) →
      Pairwise (Disjoint on fun i => (cayley b ∘ w i) '' Icc 0 1) := fun w hwb hdw i j hij => by
    simp only [Function.onFun, image_comp, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := congrArg (cayleyInv b) e
    rw [cayleyInv_cayley hb0 (hwb j y hy), cayleyInv_cayley hb0 (hwb i x hx)] at this
    exact (hdw hij).le_bot ⟨hx, this ▸ hy⟩
  have hgerm : ∀ (i : Fin n) (t₀ : ℝ) (S : Set ℝ), t₀ = 0 ∨ t₀ = 1 →
      (∀ᶠ t in 𝓝[S] t₀, t ∈ Icc (0 : ℝ) 1) → v i t₀ = u i t₀ →
      ∀ᶠ t in 𝓝[S] t₀, v' i t ∈ u' i '' Icc 0 1 := by
    intro i t₀ S ht hS he
    have htI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨U, hU, hsub, hus⟩ := (hv i).smooth
    have htend : Tendsto (v i) (𝓝[S] t₀) (𝓝 (u i t₀)) :=
      he ▸ (hus.contDiffAt (hU.mem_nhds (hsub htI))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hout : u i t₀ ∈ (closedBall (0 : ℂ) ρ)ᶜ ∩ (⋃ j : {j // j ≠ i}, u j.1 '' Icc 0 1)ᶜ := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hn : ‖u i t₀‖ = 1 := by
          rcases ht with rfl | rfl
          exacts [(hu i).norm_zero, (hu i).norm_one]
        rw [mem_closedBall_zero_iff, hn] at h
        linarith
      · obtain ⟨⟨j, hj⟩, hmem⟩ := mem_iUnion.1 h
        exact (hdu hj).le_bot ⟨hmem, mem_image_of_mem _ htI⟩
    have hopen : IsOpen ((closedBall (0 : ℂ) ρ)ᶜ ∩ (⋃ j : {j // j ≠ i}, u j.1 '' Icc 0 1)ᶜ) :=
      isClosed_closedBall.isOpen_compl.inter (isCompact_iUnion fun j : {j // j ≠ i} =>
        isCompact_Icc.image_of_continuousOn (hu j.1).continuousOn).isClosed.isOpen_compl
    filter_upwards [hS, htend (hopen.mem_nhds hout)] with t ht' hh
    obtain ⟨hρt, hother⟩ := hh
    have hmem : v i t ∈ (⋃ j, u j '' Icc 0 1) \ closedBall 0 ρ := by
      rw [hset]; exact ⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ ht'⟩, hρt⟩
    obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 hmem.1
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨s, hs, congrArg (cayley b) e⟩
    · exact (hother (mem_iUnion.2 ⟨⟨j, hj⟩, s, hs, e⟩)).elim
  obtain ⟨T, K, hK, hKH, hTf, hT⟩ := exists_motion_halfPlaneArcs n u' v'
    (fun i => (hu i).cayley_arc hb (hbend i).1 (hbend i).2)
    (fun i => (hv i).cayley_arc hb (by rw [h0]; exact (hbend i).1) (by rw [h1]; exact (hbend i).2))
    (hdis u hne'' hdu) (hdis v hne' hdv) (fun i => congrArg (cayley b) (h0 i))
    (fun i => congrArg (cayley b) (h1 i))
    (fun i => hgerm i 0 (Ici 0) (.inl rfl)
      (Icc_mem_nhdsGE zero_lt_one) (h0 i))
    (fun i => hgerm i 1 (Iic 1) (.inr rfl)
      (Icc_mem_nhdsLE zero_lt_one) (h1 i))
  have hballb : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ≠ b := fun hz => ne_of_mem_ball hb hz
  have hmaps := mapsTo_cayleyInv hb
  have hmaps' := mapsTo_cayley hb
  obtain ⟨T', hT'f, hT'⟩ := exists_motion_conj isOpen_upperHalfSet isOpen_ball
    (contDiffOn_cayleyInv.mono fun _ => add_I_ne_zero) (contDiffOn_cayley.mono fun _ => hballb)
    hmaps hmaps' (fun w hw => (cayley_cayleyInv hb0 (add_I_ne_zero hw)).2)
    (fun z hz => cayleyInv_cayley hb0 (hballb hz)) T hK hKH hTf
  have hK' : cayleyInv b '' K ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hmaps (hKH hx)
  refine ⟨T', cayleyInv b '' K,
    hK.image_of_continuousOn
      (contDiffOn_cayleyInv.continuousOn.mono fun _ hx => add_I_ne_zero (hKH hx)), hK', hT'f,
    fun i => ?_⟩
  have hkey : ∀ z ∈ u i '' Icc 0 1,
      T'.toFun 1 z = cayleyInv b (T.toFun 1 (cayley b z)) := by
    intro z hz
    have hzb := hne'' i z hz
    by_cases hz1 : z ∈ ball (0 : ℂ) 1
    · have := hT' 1 (cayley b z) (hmaps' hz1)
      rwa [cayleyInv_cayley hb0 hzb] at this
    · have hni : ¬ 0 < (cayley b z).im := fun h => hz1 (by
        have := hmaps (show cayley b z ∈ upperHalfSet from h)
        rwa [cayleyInv_cayley hb0 hzb] at this)
      rw [hT'f 1 z fun h => hz1 (hK' h), hTf 1 _ fun h => hni (hKH h),
        cayleyInv_cayley hb0 hzb]
  rw [image_congr hkey, ← image_image (cayleyInv b), ← image_image (T.toFun 1)]
  have hi := hT i
  simp only [u', v', image_comp] at hi
  rw [hi, image_image]
  exact (image_congr fun z hz => cayleyInv_cayley hb0 (hne' i z hz)).trans (image_id' _)

end Canon.PlaneCurves

end
