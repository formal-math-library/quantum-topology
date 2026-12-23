/-
Curves nearly within nodal data read in other coordinates and along automorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CollarEnd
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer
import Mathlib.Logic.Equiv.Bool

/-!
# Changing the coordinates

When each small disc of one coordinate system lies in the disc of radius `r'` of another at the
same points, the region between is an annulus, so a curve nearly within outside the small discs is
so by the same map outside the larger ones.  Precomposing with a biholomorphism carrying the
special points to the special points moves the coordinates, so a curve nearly within a stable
curve is so by the map composed with an isomorphism, in any coordinates at small radius.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.change_coordinates`
* `StableMappingClass.Moduli.IsNearlyWithinBy.comp_biholomorph`
* `StableMappingClass.Moduli.eventually_isNearlyWithinBy_comp_iso`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {D : StableNodalCurve g n} {X ι : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- Between a small disc of one coordinate and a disc of another at the same point lies a
cylinder. -/
theorem exists_cylinder_between {z z' : OpenPartialHomeomorph X ℂ} {p : X} {r r' : ℝ}
    (hz : p ∈ z.source ∧ z p = 0) (hz' : p ∈ z'.source ∧ z' p = 0)
    (ht : closedBall 0 r ⊆ z.target) (ht' : closedBall 0 r' ⊆ z'.target) (hr : 0 < r)
    (hr' : 0 < r') (hsub : z.symm '' closedBall 0 r ⊆ z'.symm '' ball 0 r') :
    ∃ c : C(Circle × I, X), Injective c ∧
      range c = z'.symm '' closedBall 0 r' \ z.symm '' ball 0 r ∧
      c '' {w | w.2 = 0} = rim z r ∧ c '' {w | w.2 = 1} = rim z' r' := by
  let Φ : ℂ → ℂ := fun v => z' (z.symm v) / r'
  have hr0 : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  have hΦ : ∀ v, ‖v‖ ≤ r →
      ‖Φ v‖ < 1 ∧ z'.symm (r' * Φ v) = z.symm v ∧ z.symm v ∈ z'.source := fun v hv => by
    obtain ⟨v', hv', he⟩ := hsub ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
    have hT := ht' (ball_subset_closedBall hv')
    have h1 : Φ v = v' / r' := by simp only [Φ, ← he, z'.right_inv hT]
    refine ⟨?_, by rw [h1, mul_div_cancel₀ _ hr0, he], he ▸ z'.map_target hT⟩
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le, div_lt_one hr']
    exact mem_ball_zero_iff.1 hv'
  have hΦinj : InjOn Φ (closedBall 0 r) := fun v hv w hw h => by
    refine z.symm.injOn (ht hv) (ht hw) ?_
    rw [← (hΦ v (mem_closedBall_zero_iff.1 hv)).2.1, ← (hΦ w (mem_closedBall_zero_iff.1 hw)).2.1,
      h]
  have hp : z.symm 0 = p := by rw [← hz.2, z.left_inv hz.1]
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, hp, hz'.2, zero_div]
  have hball : ball 0 r ⊆ z.target := ball_subset_closedBall.trans ht
  have hΦopen : IsOpen (Φ '' (ball 0 r \ {0})) := by
    rw [show Φ = (fun x => x / (r' : ℂ)) ∘ z' ∘ z.symm from rfl, image_comp, image_comp]
    refine (Homeomorph.mulRight₀ ((r' : ℂ))⁻¹ (inv_ne_zero hr0)).isOpenMap _
      (z'.isOpen_image_of_subset_source
        (z.isOpen_image_symm_of_subset_target (isOpen_ball.sdiff isClosed_singleton)
          (sdiff_subset.trans hball)) ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact (hΦ v (mem_ball_zero_iff.1 hv.1).le).2.2
  let q : Circle × ℝ → ℂ := fun w => Φ (((r * w.2 : ℝ) : ℂ) * w.1)
  have hn : ∀ (u : Circle) {t : ℝ}, 0 ≤ t → ‖((r * t : ℝ) : ℂ) * u‖ = r * t := fun u t h => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hr.le h)]
  have hle : ∀ (u : Circle) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖((r * t : ℝ) : ℂ) * u‖ ≤ r :=
    fun u t h => (hn u h.1).trans_le (mul_le_of_le_one_right hr.le h.2)
  have hne : ∀ (u : Circle) {t : ℝ}, 0 < t → ((r * t : ℝ) : ℂ) * u ≠ 0 := fun u t h =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hr h).ne') (Circle.coe_ne_zero u)
  have himage : ∀ S : Set ℝ, S ⊆ Icc 0 1 →
      q '' (univ ×ˢ S) = Φ '' {v | ∃ t ∈ S, ‖v‖ = r * t} := fun S hS => by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨_, ⟨t, ht, hn u (hS ht).1⟩, rfl⟩
    · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
      refine ⟨(Jordan.dir v, t), ⟨trivial, ht⟩, ?_⟩
      simp only [q, ← hv, norm_mul_dir]
  have hIoo : q '' (univ ×ˢ Ioo 0 1) = Φ '' (ball 0 r \ {0}) := by
    rw [himage _ Ioo_subset_Icc_self]
    congr 1
    ext v
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
    refine ⟨?_, fun ⟨hv, h0⟩ => ⟨‖v‖ / r, ⟨div_pos (norm_pos_iff.2 h0) hr,
      (div_lt_one hr).2 hv⟩, (mul_div_cancel₀ _ hr.ne').symm⟩⟩
    rintro ⟨t, ht, hv⟩
    exact ⟨hv.trans_lt (mul_lt_of_lt_one_right hr ht.2),
      norm_pos_iff.1 (hv ▸ mul_pos hr ht.1)⟩
  have hqc : ContinuousOn q (univ ×ˢ Icc 0 1) := by
    refine ContinuousOn.comp (g := Φ) (t := closedBall 0 r) ?_ (by fun_prop)
      fun w hw => mem_closedBall_zero_iff.2 (hle w.1 hw.2)
    exact (z'.continuousOn.comp (z.continuousOn_symm.mono ht)
      fun v hv => (hΦ v (mem_closedBall_zero_iff.1 hv)).2.2).div_const _
  obtain ⟨e, he, her, he0, he1⟩ := exists_cylinder_collar_end hqc
    (fun u => by simp only [q, mul_zero, Complex.ofReal_zero, zero_mul, hΦ0])
    (fun u t ht0 h => hne u ht0.1 (hΦinj
      (mem_closedBall_zero_iff.2 (hle u (Ioc_subset_Icc_self ht0)))
      (mem_closedBall_self hr.le) (h.trans hΦ0.symm)))
    (fun u t ht0 => (hΦ _ (hle u (Ioc_subset_Icc_self ht0))).1)
    (fun v hv w hw h => by
      have h' := hΦinj (mem_closedBall_zero_iff.2 (hle v.1 (Ioc_subset_Icc_self hv.2)))
        (mem_closedBall_zero_iff.2 (hle w.1 (Ioc_subset_Icc_self hw.2))) h
      have h2 : v.2 = w.2 := mul_left_cancel₀ hr.ne' <| by
        rw [← hn v.1 hv.2.1.le, ← hn w.1 hw.2.1.le, h']
      refine Prod.ext (Circle.ext ?_) h2
      rw [h2] at h'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_pos hr hw.2.1).ne') h')
    (hIoo ▸ hΦopen)
  have hins : insert (0 : ℂ) (q '' (univ ×ˢ Ioo 0 1)) = Φ '' ball 0 r := by
    rw [hIoo, show insert (0 : ℂ) (Φ '' (ball 0 r \ {0})) = Φ '' insert 0 (ball 0 r \ {0}) by
      rw [image_insert_eq, hΦ0], insert_sdiff_singleton,
      insert_eq_self.2 (mem_ball_self hr)]
  have hscale : ∀ y ∈ range e, (r' : ℂ) * y ∈ closedBall (0 : ℂ) r' := fun y hy => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'.le]
    exact mul_le_of_le_one_right hr'.le (mem_closedBall_zero_iff.1 (her.subset hy).1)
  let c : C(Circle × I, X) := ⟨fun w => z'.symm (r' * e w), z'.continuousOn_symm.comp_continuous
    (continuous_const.mul e.continuous) fun w => ht' (hscale _ (mem_range_self w))⟩
  have hc : ∀ S, c '' S = (fun y : ℂ => z'.symm (r' * y)) '' (e '' S) := fun S =>
    image_comp (fun y : ℂ => z'.symm (r' * y)) e S
  refine ⟨c, fun v w h => he (mul_left_cancel₀ hr0 (z'.symm.injOn
    (ht' (hscale _ (mem_range_self v))) (ht' (hscale _ (mem_range_self w))) h)), ?_, ?_, ?_⟩
  · rw [← image_univ, hc, image_univ, her, hins]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hy
      have hmem : (r' : ℂ) * y ∈ closedBall (0 : ℂ) r' := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'.le]
        exact mul_le_of_le_one_right hr'.le hy
      refine ⟨mem_image_of_mem _ hmem, ?_⟩
      rintro ⟨v, hv, he'⟩
      refine hy' ⟨v, hv, ?_⟩
      simp only [Φ, he', z'.right_inv (ht' hmem), mul_div_cancel_left₀ _ hr0]
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      refine ⟨v / r', ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩,
        congrArg z'.symm (mul_div_cancel₀ v hr0)⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le, div_le_one hr']
        exact mem_closedBall_zero_iff.1 hv
      · rintro ⟨w, hw, he'⟩
        refine hx ⟨w, hw, ?_⟩
        rw [← (hΦ w (mem_ball_zero_iff.1 hw).le).2.1, he', mul_div_cancel₀ v hr0]
  · rw [hc, he0, ← image_univ, ← image_comp]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨u, -, rfl⟩
      refine ⟨((r * 1 : ℝ) : ℂ) * u, mem_sphere_zero_iff_norm.2 ?_,
        ((hΦ _ (hle u ⟨zero_le_one, le_rfl⟩)).2.1).symm⟩
      rw [hn u zero_le_one, mul_one]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨Jordan.dir v, trivial, ?_⟩
      simp only [comp_apply, q, mul_one, ← hv, norm_mul_dir]
      exact (hΦ v hv.le).2.1
  · rw [hc, he1]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_mul, mem_sphere_zero_iff_norm.1 hy, Complex.norm_real,
        Real.norm_of_nonneg hr'.le, mul_one]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v / r', mem_sphere_zero_iff_norm.2 ?_, congrArg z'.symm (mul_div_cancel₀ v hr0)⟩
      rw [norm_div, mem_sphere_zero_iff_norm.1 hv, Complex.norm_real,
        Real.norm_of_nonneg hr'.le, div_self hr'.ne']

/-- **Changing the coordinates.**  If the closed discs of radius `r` of one coordinate system lie
in the discs of radius `r'` of another at the same points, a curve nearly within outside the first
is so by the same map outside the second. -/
theorem IsNearlyWithinBy.change_coordinates {p : (ι × Bool) ⊕ Fin n → X}
    {z z' : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r r' ε : ℝ} {h : X → D.carrier}
    (hz : IsCoordinateSystem p z) (hz' : IsCoordinateSystem p z') (hr : 0 < r) (hr1 : r ≤ 1)
    (hr' : 0 < r') (hr'1 : r' ≤ 1)
    (hsub : ∀ s, (z s).symm '' closedBall 0 r ⊆ (z' s).symm '' ball 0 r')
    (hD : IsNearlyWithinBy z r ε D h) : IsNearlyWithinBy z' r' ε D h := by
  have hsame : ∀ s t x, x ∈ (z' s).symm '' closedBall 0 r' →
      x ∈ (z' t).symm '' closedBall 0 r' → s = t := fun s t x hs ht => by
    by_contra hne
    exact Set.disjoint_left.1 (hz'.2 hne) (image_mono (closedBall_subset_closedBall hr'1) hs)
      (image_mono (closedBall_subset_closedBall hr'1) ht)
  have hin : ∀ s x, x ∈ (z s).symm '' closedBall 0 r → x ∈ (z' s).symm '' closedBall 0 r' :=
    fun s x hx => image_mono ball_subset_closedBall (hsub s hx)
  refine hD.of_collars
    (K := fun s => (z' s).symm '' closedBall 0 r' \ (z s).symm '' ball 0 r) ?_ ?_ ?_ ?_ ?_ ?_
    (fun s t x hs ht => hsame s t x hs.1 ht.1) fun s =>
      exists_cylinder_between ⟨(hz.1 s).2.1, (hz.1 s).2.2.1⟩ ⟨(hz'.1 s).2.1, (hz'.1 s).2.2.1⟩
        ((closedBall_subset_closedBall hr1).trans (hz.1 s).2.2.2)
        ((closedBall_subset_closedBall hr'1).trans (hz'.1 s).2.2.2) hr hr' (hsub s)
  · rintro s x ⟨hx, hx'⟩ t ht
    obtain rfl := hsame s t x hx (hin t x (image_mono ball_subset_closedBall ht))
    exact hx' ht
  · exact fun x hx s hs => hx s (hsub s (image_mono ball_subset_closedBall hs))
  · intro x hx
    by_cases h' : x ∈ core z' r'
    · exact .inl h'
    obtain ⟨s, hs⟩ : ∃ s, x ∈ (z' s).symm '' ball 0 r' := not_forall_not.1 h'
    exact .inr (mem_iUnion.2 ⟨s, image_mono ball_subset_closedBall hs, hx s⟩)
  · refine fun s => Subset.antisymm ?_ fun x hx =>
      ⟨⟨image_mono sphere_subset_closedBall hx, ?_⟩, hz'.rim_subset_core hr'1 s hx⟩
    · rintro _ ⟨⟨⟨v, hv, rfl⟩, -⟩, hc⟩
      rw [mem_closedBall_zero_iff] at hv
      exact ⟨v, mem_sphere_zero_iff_norm.2
        (le_antisymm hv ((hz'.symm_mem_core_iff hr'1 (hv.trans hr'1)).1 hc)), rfl⟩
    · exact fun hb =>
        hz'.rim_subset_core hr'1 s hx s (hsub s (image_mono ball_subset_closedBall hb))
  · exact fun s => Set.disjoint_left.2 fun x hx hc =>
      hc s (hsub s (image_mono sphere_subset_closedBall hx))
  · exact fun s t x hx hxt => hsame s t x (hin s x (image_mono sphere_subset_closedBall hx)) hxt.1

variable [RiemannSurface X]

/-- **Precomposing with a biholomorphism** moves the coordinates, the pairs being renamed and
possibly turned round. -/
theorem IsNearlyWithinBy.comp_biholomorph {Y ι' : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}
    {h : X → D.carrier} (γ : RiemannSurface.Biholomorph Y X) (π : ι' ≃ ι)
    (τ : ι' → Bool ≃ Bool) (hD : IsNearlyWithinBy z r ε D h) :
    IsNearlyWithinBy (fun s => (biholHomeomorph γ).toOpenPartialHomeomorph.trans
      (z (Equiv.sumCongr (Equiv.prodShear π τ) (Equiv.refl (Fin n)) s))) r ε D
      (h ∘ γ.toEquiv) := by
  set E := Equiv.sumCongr (Equiv.prodShear π τ) (Equiv.refl (Fin n))
  set w : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph Y ℂ := fun s =>
    (biholHomeomorph γ).toOpenPartialHomeomorph.trans (z (E s))
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcover⟩ := hD
  have himage : ∀ s S, γ.toEquiv '' ((w s).symm '' S) = (z (E s)).symm '' S := fun s S => by
    rw [image_image]
    exact image_congr fun v _ => γ.toEquiv.apply_symm_apply _
  have hrim : ∀ s, γ.toEquiv '' rim (w s) r = rim (z (E s)) r := fun s => himage s _
  have hcore : γ.toEquiv '' core w r = core z r := by
    ext x
    obtain ⟨y, rfl⟩ := γ.toEquiv.surjective x
    rw [γ.toEquiv.injective.mem_set_image]
    refine ⟨fun hy t ht => hy (E.symm t) ?_, fun hy s hs => hy (E s) ?_⟩
    · rwa [← γ.toEquiv.injective.mem_set_image, himage, E.apply_symm_apply]
    · rwa [← himage, γ.toEquiv.injective.mem_set_image]
  have hmem : ∀ y ∈ core w r, γ.toEquiv y ∈ core z r := fun y hy =>
    hcore.subset (mem_image_of_mem _ hy)
  have hd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 γ.toEquiv :=
    contMDiff_real_of_mdifferentiable γ.mdifferentiable_toFun
  refine ⟨γ.toEquiv ⁻¹' U, neck ∘ π, cap, hU.preimage γ.mdifferentiable_toFun.continuous,
    fun y hy => hKU (hmem y hy), hh.comp hd.contMDiffOn subset_rfl,
    hinj.comp γ.toEquiv.injective.injOn fun y hy => hy, ?_, ?_, fun k => ?_, fun i => ?_,
    ?_, ?_⟩
  · simpa using HasDilatationLE.comp (hdil.mono hcore.subset le_rfl)
      (hasDilatationLE_of_isOpenEmbedding γ.mdifferentiable_toFun
        (biholHomeomorph γ).isOpenEmbedding (core w r) le_rfl)
      (fun y _ => hd.contMDiffAt.mdifferentiableAt one_ne_zero)
      (fun y hy => (hh.contMDiffAt (hU.mem_nhds (hKU (hmem y hy)))).mdifferentiableAt one_ne_zero)
      (by simp)
  · rwa [image_comp, hcore]
  · simp only [image_comp, hcore, hrim]
    change IsNeck D (h '' rim (z (.inl (π k, τ k false))) r)
        (h '' rim (z (.inl (π k, τ k true))) r) (neck (π k)) ∧ _ =
      h '' rim (z (.inl (π k, τ k false))) r ∪ h '' rim (z (.inl (π k, τ k true))) r
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ : (τ k false = false ∧ τ k true = true) ∨
        (τ k false = true ∧ τ k true = false) := by
      have := (τ k).injective.ne Bool.false_ne_true
      cases h₀ : τ k false <;> cases h₁' : τ k true <;> simp_all
    · rw [h₁, h₂]
      exact hneck (π k)
    · rw [h₁, h₂]
      exact ⟨(hneck (π k)).1.symm, (hneck (π k)).2.trans (union_comm _ _)⟩
  · simp only [image_comp, hcore, hrim]
    exact hcap i
  · intro s t hst
    have hE : Sum.elim (neck ∘ π) cap = Sum.elim neck cap ∘ Sum.map π id := by
      ext (k | i) <;> rfl
    rw [hE]
    exact hdisj ((Sum.map_injective.2 ⟨π.injective, injective_id⟩).ne hst)
  · rw [image_comp, hcore]
    refine Eq.trans ?_ hcover
    congr 2
    exact π.surjective.iUnion_comp _

/-- **Composing with an isomorphism.**  For small radius a curve nearly within `C` is nearly
within `C'` by the map composed with an isomorphism of `C'` with `C`, in any coordinates. -/
theorem eventually_isNearlyWithinBy_comp_iso {C C' : StableNodalCurve g n}
    {γ : RiemannSurface.Biholomorph C'.carrier C.carrier} (hγ : IsNodalIso C' C γ)
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    {z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z)
    (hz' : IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z') {r' : ℝ}
    (hr' : 0 < r') (hr'1 : r' ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (ε : ℝ) (E : StableNodalCurve g n) (h : C.carrier → E.carrier),
      IsNearlyWithinBy z r ε E h → IsNearlyWithinBy z' r' ε E (h ∘ γ.toEquiv) := by
  classical
  obtain ⟨π, hπ⟩ := hγ.exists_equiv
  let τ : Fin C'.nodes → Bool ≃ Bool := fun k =>
    if C.node (π k) = (γ.toEquiv (C'.node k).1, γ.toEquiv (C'.node k).2) then Equiv.refl Bool
    else Equiv.boolNot
  set e := Equiv.sumCongr (Equiv.prodShear π τ) (Equiv.refl (Fin n))
  set p' := Sum.elim (toNodalCurve C').branch C'.mark
  have hp : ∀ s, Sum.elim (toNodalCurve C).branch C.mark (e s) = γ.toEquiv (p' s) := by
    rintro (⟨k, b⟩ | i)
    · change (if τ k b then (C.node (π k)).2 else (C.node (π k)).1) =
        γ.toEquiv (if b then (C'.node k).2 else (C'.node k).1)
      by_cases hk : C.node (π k) = (γ.toEquiv (C'.node k).1, γ.toEquiv (C'.node k).2)
      · cases b <;> simp [τ, hk]
      · have hτ : τ k = Equiv.boolNot := if_neg hk
        rw [(hπ k).resolve_left hk, hτ]
        cases b <;> simp
    · exact hγ.2 i
  let H := (biholHomeomorph γ).toOpenPartialHomeomorph
  have hw : IsCoordinateSystem p' fun s => H.trans (z (e s)) := by
    refine ⟨fun s => ⟨?_, ⟨mem_univ _, ?_⟩, ?_, ?_⟩, fun s t hst => ?_⟩
    · have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (H.trans (z (e s))) (H.trans (z (e s))).source :=
        ((contMDiffOn_of_mem_maximalAtlas (hz.1 (e s)).1).mdifferentiableOn (by simp)).comp
          γ.mdifferentiable_toFun.mdifferentiableOn fun y hy => hy.2
      exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (contMDiffOn_omega_of_mdifferentiableOn (H.trans (z (e s))).open_source hd)
        (contMDiffOn_omega_of_mdifferentiableOn (H.trans (z (e s))).open_target
          (mdifferentiableOn_symm_of_holomorphic hd))
    · change γ.toEquiv (p' s) ∈ (z (e s)).source
      exact hp s ▸ (hz.1 (e s)).2.1
    · change z (e s) (γ.toEquiv (p' s)) = 0
      rw [← hp]
      exact (hz.1 (e s)).2.2.1
    · exact fun v hv => ⟨(hz.1 (e s)).2.2.2 hv, mem_univ _⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact Set.disjoint_left.1 (hz.2 (e.injective.ne hst)) (mem_image_of_mem _ hu)
        ⟨v, hv, γ.toEquiv.symm.injective huv⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ s,
      (H.trans (z (e s))).symm '' closedBall 0 r ⊆ (z' s).symm '' ball 0 r' := by
    refine (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_all.2 fun s => Eventually.filter_mono nhdsWithin_le_nhds ?_)
    have hopen : IsOpen ((z' s).symm '' ball 0 r') := (z' s).isOpen_image_symm_of_subset_target
      isOpen_ball ((ball_subset_ball hr'1).trans (ball_subset_closedBall.trans (hz'.1 s).2.2.2))
    have hmem : p' s ∈ (z' s).symm '' ball 0 r' := ⟨0, mem_ball_self hr', by
      rw [← (hz'.1 s).2.2.1, (z' s).left_inv (hz'.1 s).2.1]⟩
    have h1 := (H.trans (z (e s))).tendsto_symm (hw.1 s).2.1 (hopen.mem_nhds hmem)
    rw [(hw.1 s).2.2.1] at h1
    obtain ⟨η, hη, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h1
    filter_upwards [eventually_lt_nhds hη] with r hr
    exact image_subset_iff.2 ((closedBall_subset_closedBall hr.le).trans hsub)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr0 ε E h hE
  exact (hE.comp_biholomorph γ π τ).change_coordinates hw hz' hr0 hr.1 hr' hr'1 hr.2

end StableMappingClass.Moduli
