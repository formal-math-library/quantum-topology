/-
Tubes of the link of a knot and the cores of solid tori, for the slide of a pass.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassBand
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The tube of a pass

Around each core a solid torus thinner than the radius of the pass, whose unit discs end at the
depth `1` of the band, and around the knot one that misses all of these, make a tube of the link
of the knot and the cores, the cores run in the sense of the turn.

## Main statements

* `SkeinStructure.NullType.PassArc.exists_tube`: the tube.
-/

open Real Metric Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {ι : Type*} {κ : ι → ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A smooth immersion of `ℝ × ℂ` read in `ℝ⁴` is one for the product structure of tubes. -/
theorem tube_fields {f : ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hf : ContDiff ℝ ∞ fun p => (f p : EuclideanSpace ℝ (Fin 4)))
    (hi : ∀ p, Function.Injective (fderiv ℝ (fun p => (f p : EuclideanSpace ℝ (Fin 4))) p)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
      ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f :=
    ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 hf) fun p => (f p).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ⟨h, fun p => mfderiv_injective_of_fderiv_coe (h.mdifferentiableAt (by simp)) (hi p)⟩

/-- The converse of `tube_fields`. -/
theorem coe_tube_fields {f : ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hi : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) :
    ContDiff ℝ ∞ (fun p => (f p : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ p, Function.Injective (fderiv ℝ (fun p => (f p : EuclideanSpace ℝ (Fin 4))) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf hi
  have hf' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f := hf
  have hi' : ∀ p : ℝ × ℂ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) := hi
  refine ⟨contMDiff_iff_contDiff.1
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞)).comp hf'),
    fun p => ?_⟩
  have hc : fderiv ℝ (fun q => (f q : (EuclideanSpace ℝ (Fin 4)))) p =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (f p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp p ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))
      (hf'.mdifferentiableAt (by simp))
  rw [hc]
  exact (Manifold.injective_mfderiv_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := 3) (f p)).comp
    (hi' p)

/-- The image of a closed solid torus of a framed family is closed. -/
theorem isClosed_image_tube (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (y : ι)
    {R : ℝ} (hR : R ≤ 1) : IsClosed (κ y '' (univ ×ˢ closedBall (0 : ℂ) R)) := by
  have he : κ y '' (univ ×ˢ closedBall (0 : ℂ) R) =
      κ y '' (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) R) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hm := toIcoMod_mem_Ico' two_pi_pos t
    have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.1 hw).trans hR
    refine ⟨(toIcoMod two_pi_pos 0 t, w), ⟨⟨hm.1, hm.2.le⟩, hw⟩, ?_⟩
    refine (hk.apply_eq_iff hw1 hw1).2
      ⟨rfl, rfl, Clasper.exp_mul_I_eq_of_sub_eq (k := -toIcoDiv two_pi_pos 0 t) ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [he]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((hk.2.1 y).continuousOn.mono
      (prod_mono (subset_univ _) (closedBall_subset_closedBall hR)))).isClosed

namespace PassArc

variable (A : PassArc κ K K')

/-- The radius at the parallel. -/
def innerRadius : ℝ := passRadius A.radius 1

/-- The radius that bounds the solid tori around the cores. -/
def outerRadius : ℝ := √((A.innerRadius ^ 2 + A.radius ^ 2) / 2)

/-- The amount of shrinking. -/
def shrink : ℝ := 2 * A.innerRadius ^ 2 / (A.radius ^ 2 - A.innerRadius ^ 2)

/-- The plane pressed into a disc whose point `1` is at the parallel. -/
def coreDisc (w : ℂ) : ℂ :=
  ((A.innerRadius * √(1 + A.shrink) : ℝ) : ℂ) * Circle.exp (A.dir + A.len / 2) *
    Knot.radialShrink A.shrink w

/-- The coordinates of the solid tori around the cores. -/
def coreMap (p : ℝ × ℂ) : ℝ × ℂ := (A.sign * p.1, A.coreDisc p.2)

/-- The radius at the parallel is positive. -/
theorem innerRadius_pos : 0 < A.innerRadius := (passRadius_mem A.radius_pos A.radius_lt 1).1

/-- The parallel is nearer the core than the meridian arc. -/
theorem innerRadius_lt : A.innerRadius < A.radius :=
  (strictAnti_passRadius A.radius_pos A.radius_lt zero_lt_one).trans_eq (passRadius_zero _)

/-- The amount of shrinking is positive. -/
theorem shrink_pos : 0 < A.shrink :=
  div_pos (by have := A.innerRadius_pos; positivity)
    (sub_pos.2 (pow_lt_pow_left₀ A.innerRadius_lt A.innerRadius_pos.le two_ne_zero))

/-- The bounding radius is below that of the meridian arc. -/
theorem outerRadius_lt : A.outerRadius < A.radius := by
  rw [outerRadius, sqrt_lt' A.radius_pos]
  nlinarith [A.innerRadius_lt, A.innerRadius_pos]

/-- The distance of a pressed point from the core, squared. -/
theorem norm_coreDisc_sq (w : ℂ) : ‖A.coreDisc w‖ ^ 2 =
    A.innerRadius ^ 2 *
      ((1 + A.shrink) * Complex.normSq w / (1 + A.shrink * Complex.normSq w)) := by
  have hs := A.shrink_pos
  rw [coreDisc, ← Complex.normSq_eq_norm_sq, map_mul, map_mul,
    Knot.normSq_radialShrink hs.le, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Circle.norm_coe, one_pow, mul_one, ← sq, mul_pow, sq_sqrt (by linarith)]
  ring

/-- The pressed plane stays within the bounding radius. -/
theorem norm_coreDisc_le (w : ℂ) : ‖A.coreDisc w‖ ≤ A.outerRadius := by
  refine abs_le_of_sq_le_sq' ?_ (sqrt_nonneg _) |>.2
  have hs := A.shrink_pos
  have hn := Complex.normSq_nonneg w
  have hden : 0 < 1 + A.shrink * Complex.normSq w := by positivity
  have h1 : (1 + A.shrink) * Complex.normSq w / (1 + A.shrink * Complex.normSq w) ≤
      (1 + A.shrink) / A.shrink := by
    rw [div_le_div_iff₀ hden hs]
    nlinarith
  have hrho := A.innerRadius_pos
  have hlt := pow_lt_pow_left₀ A.innerRadius_lt hrho.le two_ne_zero
  rw [sq_sqrt (by positivity), A.norm_coreDisc_sq]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
  rw [shrink]
  field_simp [(sub_pos.2 hlt).ne', hrho.ne']
  ring

/-- The pressed unit disc stays inside the parallel. -/
theorem norm_coreDisc_lt_innerRadius {w : ℂ} (hw : ‖w‖ < 1) : ‖A.coreDisc w‖ < A.innerRadius := by
  refine lt_of_pow_lt_pow_left₀ 2 A.innerRadius_pos.le ?_
  rw [A.norm_coreDisc_sq]
  refine mul_lt_of_lt_one_right (by have := A.innerRadius_pos; positivity) ?_
  have hn : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hs := A.shrink_pos
  have := Complex.normSq_nonneg w
  rw [div_lt_one (by positivity)]
  linarith

/-- The bounding radius is at most one. -/
theorem outerRadius_le_one : A.outerRadius ≤ 1 := (A.outerRadius_lt.trans A.radius_lt).le

/-- The coordinates lie in the open solid torus. -/
theorem norm_coreMap_snd (p : ℝ × ℂ) : ‖(A.coreMap p).2‖ < 1 :=
  ((A.norm_coreDisc_le p.2).trans_lt A.outerRadius_lt).trans A.radius_lt

/-- The centre goes to the core. -/
theorem coreDisc_zero : A.coreDisc 0 = 0 := by simp [coreDisc]

/-- The point `1` goes to the parallel. -/
theorem coreDisc_one :
    A.coreDisc 1 = passPoint A.radius 1 (A.dir + A.len / 2) := by
  have h : √(1 + A.shrink) ≠ 0 := (sqrt_pos.2 (by linarith [A.shrink_pos])).ne'
  rw [coreDisc, passPoint, Knot.radialShrink, map_one, mul_one, Complex.real_smul, mul_one,
    innerRadius]
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 h]

/-- The pressing of the plane is injective. -/
theorem injective_coreDisc : Function.Injective A.coreDisc := fun w w' h => by
  refine Knot.radialShrink_injective A.shrink_pos.le (mul_left_cancel₀ (mul_ne_zero ?_ ?_) h)
  · exact Complex.ofReal_ne_zero.2 (mul_ne_zero A.innerRadius_pos.ne'
      (sqrt_pos.2 (by linarith [A.shrink_pos])).ne')
  · exact Circle.coe_ne_zero _

/-- The coordinates of the solid tori are smooth. -/
theorem contDiff_coreMap : ContDiff ℝ ∞ A.coreMap :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul
    (Knot.contDiff_radialShrink (g := fun _ : ℝ × ℂ => A.shrink) contDiff_const contDiff_snd
      fun _ => A.shrink_pos.le))

/-- The coordinates of the solid tori are immersed. -/
theorem fderiv_coreMap_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ A.coreMap p) := by
  set c : ℂ := ((A.innerRadius * √(1 + A.shrink) : ℝ) : ℂ) * Circle.exp (A.dir + A.len / 2)
  set G := fun p : ℝ × ℂ => (p.1, Knot.radialShrink A.shrink p.2)
  set M : ℝ × ℂ →L[ℝ] ℝ × ℂ := (A.sign • ContinuousLinearMap.id ℝ ℝ).prodMap
    (c • ContinuousLinearMap.id ℝ ℂ)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (Knot.contDiff_radialShrink
    (g := fun _ : ℝ × ℂ => A.shrink) contDiff_const contDiff_snd fun _ => A.shrink_pos.le)
  have hMG : A.coreMap = M ∘ G := funext fun q => by simp [coreMap, coreDisc, M, G, c]
  rw [hMG, fderiv_comp p M.differentiableAt (hG.differentiable (by simp) p), M.fderiv]
  intro v v' h
  refine Knot.fderiv_prod_radialShrink_injective A.shrink_pos.le p ?_
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero A.innerRadius_pos.ne'
    (sqrt_pos.2 (by linarith [A.shrink_pos])).ne')) (Circle.coe_ne_zero _)
  have hs : A.sign ≠ 0 := left_ne_zero_of_mul_eq_one A.sign_mul_self
  simpa [M, hc, hs, Prod.ext_iff] using h

/-- The complement of the solid tori around the cores. -/
def outside : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (⋃ y, κ y '' (univ ×ˢ closedBall (0 : ℂ) A.outerRadius))ᶜ

/-- The complement of the solid tori around the cores is open. -/
theorem isOpen_outside : IsOpen A.outside := by
  have := A.framed.1
  exact (isClosed_iUnion_of_finite fun y =>
    isClosed_image_tube A.framed y A.outerRadius_le_one).isOpen_compl

/-- The knot stays outside the solid tori around the cores. -/
theorem carrier_subset_outside : K.carrier ⊆ A.outside := by
  intro z hz hmem
  rw [Kirby.carrier_knot] at hz
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨y, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hmem
  rw [mem_closedBall_zero_iff] at hq
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  rw [← apply_toIcoMod K A.start] at he
  rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with hb | hb
  · rw [← A.meridian_eq ⟨hm.1, hb⟩, meridian, passTube] at he
    obtain ⟨-, hw, -⟩ := (A.framed.apply_eq_iff (hq.trans A.outerRadius_le_one)
      (norm_passMap_snd A.radius_pos A.radius_lt _).le).1 he
    rw [hw, passMap, norm_passPoint A.radius_pos A.radius_lt, passRadius_zero] at hq
    linarith [A.outerRadius_lt]
  · exact A.off_tubes _ ⟨hb, hm.2⟩ y ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2
      (hq.trans A.outerRadius_lt.le)⟩, he⟩

/-- The senses of the components: the knot keeps its own, the cores take that of the turn. -/
def senses (m : ℕ) : Fin (m + 1) → Bool := Fin.cases false fun _ => decide (A.sign = -1)

/-- A core read in its new sense is turned by the sign. -/
theorem flip_senses {m : ℕ} (i : Fin m) (t : ℝ) :
    Knot.Link.flip (A.senses m i.succ) t = A.sign * t := by
  rcases A.sign_eq with h | h <;> simp [senses, Knot.Link.flip, h]
  norm_num

/-- **The tube of a pass.** -/
theorem exists_tube {m : ℕ} (e : Fin m ≃ ι)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (hK : L 0 = K 0)
    (hcore : ∀ i t, L i.succ t = κ (e i) (t, 0)) :
    ∃ T : Knot.Tube (L.reorient (A.senses m)),
      ∀ i p, T i.succ p = κ (e i) (A.coreMap p) := by
  obtain ⟨T₀, hT₀⟩ := Knot.Tube.exists_closedTube_subset_sphere K A.isOpen_outside
    A.carrier_subset_outside
  set G := fun p : ℝ × ℂ => (p.1, Knot.radialShrink 1 p.2)
  have hball : ∀ w : ℂ, ‖Knot.radialShrink 1 w‖ ≤ 1 := fun w => by
    have h := Knot.mul_normSq_radialShrink_lt zero_le_one w
    rw [one_mul, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (Knot.radialShrink 1 w)]
  have hin : ∀ p, T₀ 0 (G p) ∈ A.outside := fun p =>
    hT₀ (mem_iUnion.2 ⟨0, G p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hball p.2)⟩, rfl⟩)
  have hout : ∀ (i : Fin m) p, κ (e i) (A.coreMap p) ∉ A.outside := fun i p h =>
    h (mem_iUnion.2 ⟨e i, A.coreMap p,
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (A.norm_coreDisc_le p.2)⟩, rfl⟩)
  set F : Fin (m + 1) → ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Fin.cases (fun p => T₀ 0 (G p)) fun i p => κ (e i) (A.coreMap p) with hF
  have hfields : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (F i) ∧
      ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (F i) p) := by
    refine Fin.cases ?_ fun i => ?_
    · obtain ⟨h1, h2⟩ := coe_tube_fields (T₀.contMDiff 0) (T₀.mfderiv_injective 0)
      have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (Knot.contDiff_radialShrink
        (g := fun _ : ℝ × ℂ => 1) contDiff_const contDiff_snd fun _ => zero_le_one)
      refine tube_fields (f := fun p => T₀ 0 (G p)) (h1.comp hG) fun p => ?_
      rw [show (fun p => (T₀ 0 (G p) : (EuclideanSpace ℝ (Fin 4)))) =
          (fun q => (T₀ 0 q : EuclideanSpace ℝ (Fin 4))) ∘ G from rfl,
        fderiv_comp p (h1.differentiable (by simp) _) (hG.differentiable (by simp) p)]
      exact (h2 _).comp (Knot.fderiv_prod_radialShrink_injective zero_le_one p)
    · have hc : ∀ p, ContDiffAt ℝ ∞
          (fun q => (κ (e i) q : EuclideanSpace ℝ (Fin 4))) (A.coreMap p) := fun p =>
        contDiffAt_coe_tube A.framed (e i) (A.norm_coreMap_snd p)
      refine tube_fields (f := fun p => κ (e i) (A.coreMap p))
        (contDiff_iff_contDiffAt.2 fun p => (hc p).comp p A.contDiff_coreMap.contDiffAt) fun p => ?_
      rw [show (fun p => (κ (e i) (A.coreMap p) : EuclideanSpace ℝ (Fin 4))) =
          (fun q => (κ (e i) q : EuclideanSpace ℝ (Fin 4))) ∘ A.coreMap
          from rfl,
        fderiv_comp p ((hc p).differentiableAt (by simp))
          (A.contDiff_coreMap.differentiable (by simp) p)]
      exact (fderiv_coe_tube_injective A.framed (e i) (A.norm_coreMap_snd p)).comp
        (A.fderiv_coreMap_injective p)
  refine ⟨{ toFun := F
            contMDiff' := fun i => (hfields i).1
            periodic' := ?_
            mfderiv_injective' := fun i => (hfields i).2
            injective' := ?_
            core' := ?_ }, fun i p => rfl⟩
  · refine Fin.cases (fun t w => T₀.periodic 0 t _) fun i t w => ?_
    obtain ⟨j, hj⟩ := A.sign_mul_int 1
    push_cast at hj
    exact (A.framed.apply_eq_iff (A.norm_coreMap_snd _).le (A.norm_coreMap_snd _).le).2
      ⟨rfl, rfl, Clasper.exp_mul_I_eq_of_sub_eq (k := j) (by
        simp only
        linear_combination hj)⟩
  · refine Fin.cases (Fin.cases (fun s t w w' h => ?_) fun j s t w w' h => ?_)
      fun i => Fin.cases (fun s t w w' h => ?_) fun j s t w w' h => ?_
    · obtain ⟨-, hw, hk⟩ := T₀.injective h
      exact ⟨rfl, Knot.radialShrink_injective zero_le_one hw, hk⟩
    · exact absurd ((show T₀ 0 (G (s, w)) = κ (e j) (A.coreMap (t, w')) from h) ▸ hin (s, w))
        (hout j (t, w'))
    · exact absurd ((show T₀ 0 (G (t, w')) = κ (e i) (A.coreMap (s, w)) from h.symm) ▸ hin (t, w'))
        (hout i (s, w))
    · obtain ⟨he, hw, hx⟩ := (A.framed.apply_eq_iff (A.norm_coreMap_snd (s, w)).le
        (A.norm_coreMap_snd (t, w')).le).1 h
      obtain ⟨k, hk⟩ := Clasper.exists_int_of_exp_mul_I_eq hx
      refine ⟨congrArg Fin.succ (e.injective he), A.injective_coreDisc hw, ?_⟩
      simp only at hk
      obtain ⟨k', hk'⟩ := A.sign_mul_int k
      exact ⟨k', by linear_combination A.sign * hk - (s - t) * A.sign_mul_self + hk'⟩
  · refine Fin.cases (fun t => ?_) fun i t => ?_
    · change T₀ 0 (t, Knot.radialShrink 1 0) = L 0 (Knot.Link.flip false t)
      rw [Knot.radialShrink_zero, T₀.core, Knot.Link.flip_false, hK]
    · change κ (e i) (A.coreMap (t, 0)) = L i.succ (Knot.Link.flip (A.senses m i.succ) t)
      rw [hcore, A.flip_senses, coreMap, A.coreDisc_zero]

end PassArc

end SkeinStructure.NullType

end
