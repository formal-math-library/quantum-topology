import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Clearing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.RegularTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Separation.Lemmas

/-!
# Sutures crossed one way

A class of a piece that vanishes on the filled sutures has a map that crosses the sutures
transversally and misses one on the filled ones. With fewest crossings it crosses each suture one
way only: otherwise two neighbouring crossings, seen from one side in between, are cleared.

## Main definitions

* `Canon.Sutured.Piece.IsCrossingMap`

## Main results

* `Canon.Sutured.Piece.exists_isCrossingMap`
* `Canon.Sutured.Piece.exists_isCrossingMap_oneWay`
-/

noncomputable section

open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A map of a class that does not vanish, transversal to the sutures, missing one on the filled
ones. -/
structure IsCrossingMap (P : Piece N) (φ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x ∈ P.side, ‖φ x‖ = 1
  ne_one_of_filled : ∀ x ∈ P.filled, φ x ≠ 1
  transverse_sutures : ∀ x ∈ P.sutures, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, P.sign y, (φ y).im)) x)
  no_angle : ¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
    ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x

variable {P : Piece N} {φ : N → ℂ}

/-- A submersion composed with a submersion is one. -/
theorem surjective_mfderiv_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : N → V} {Q : V → W} {x : N}
    (hQ : DifferentiableAt ℝ Q (F x)) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F x)
    (hQs : Surjective (fderiv ℝ Q (F x))) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y => Q (F y)) x) := by
  rw [show (fun y => Q (F y)) = Q ∘ F from rfl,
    mfderiv_comp x (I' := 𝓘(ℝ, V)) hQ.mdifferentiableAt hF, mfderiv_eq_fderiv]
  exact hQs.comp hs

/-- A turn by a continuous function keeps a class from vanishing. -/
theorem no_angle_mul_exp {d : N → ℝ} (hd : ContinuousOn d P.side)
    (h : ¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x) :
    ¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x * (Circle.exp (d x) : ℂ) := by
  rintro ⟨θ, hθ, hθe⟩
  refine h ⟨fun x => θ x - d x, hθ.sub hd, fun x hx => ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθe x hx, Circle.coe_exp,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A class that vanishes on the filled sutures without vanishing has a smooth map that misses one
on them. -/
private theorem exists_map_ne_one (hc : HasClassOffFilled P) :
    ∃ φ : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ ∧ (∀ x ∈ P.side, ‖φ x‖ = 1) ∧
      (∀ x ∈ P.filled, φ x ≠ 1) ∧ ¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x := by
  obtain ⟨g, hg, ⟨L, hL, hLg⟩, hno⟩ := hc
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hfc : IsClosed P.filled := P.isClosed_filled
  have hsc : IsClosed P.side := isClosed_le continuous_const P.continuous_height
  obtain ⟨L₁, hL₁⟩ := ContinuousMap.exists_restrict_eq hfc
    ⟨fun x : P.filled => L x, continuousOn_iff_continuous_domRestrict.1 hL⟩
  have hL₁' : ∀ x ∈ P.filled, L₁ x = L x := fun x hx =>
    congrArg (fun f : C(P.filled, ℝ) => f ⟨x, hx⟩) hL₁
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hsc
    ⟨fun x : P.side => ((g x * Circle.exp (π - L₁ x) : Circle) : ℂ),
      continuous_subtype_val.comp ((continuousOn_iff_continuous_domRestrict.1 hg).mul
        (Circle.exp.continuous.comp (continuous_const.sub
          (L₁.continuous.comp continuous_subtype_val))))⟩
  have hG' : ∀ x ∈ P.side, G x = ((g x * Circle.exp (π - L₁ x) : Circle) : ℂ) := fun x hx =>
    congrArg (fun f : C(P.side, ℂ) => f ⟨x, hx⟩) hG
  obtain ⟨h, hh, -⟩ := G.continuous.exists_contMDiff_approx (𝓡 3) (⊤ : ℕ∞)
    (continuous_const (y := (1 / 2 : ℝ))) fun _ => by norm_num
  have hre : ∀ x ∈ P.side, 0 < (h x * conj (G x)).re := fun x hx => by
    have hn : ‖G x‖ = 1 := by rw [hG' x hx, Circle.norm_coe]
    have h1 : ‖h x * conj (G x) - 1‖ < 1 / 2 := by
      rw [show h x * conj (G x) - 1 = (h x - G x) * conj (G x) by
        rw [sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num,
        norm_mul, Complex.norm_conj, hn, mul_one, ← dist_eq_norm]
      exact hh x
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith
  have hne : ∀ x ∈ P.side, h x ≠ 0 := fun x hx h0 => by simpa [h0] using hre x hx
  obtain ⟨U, hU, hsU, hUc⟩ := exists_open_between_and_isCompact_closure P.isCompact_side
    (isOpen_ne_fun h.contMDiff.continuous continuous_const) hne
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hU.isClosed_compl hsc (Set.disjoint_left.2 fun x hx hx' => hx (hsU hx'))
  set φ : N → ℂ := fun x => ((χ x * ‖h x‖⁻¹ : ℝ) : ℂ) * h x
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := fun x => by
    by_cases hx : h x = 0
    · have : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet
          (show x ∈ Uᶜ from fun hxU => (hUc.1 (subset_closure hxU)) hx))] with y hy
        simp [φ, hy]
      exact contMDiffAt_const.congr_of_eventuallyEq this
    · have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => χ y * ‖h y‖⁻¹) x :=
        χ.contMDiff.contMDiffAt.mul ((((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)) :
          ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹) (h x)).contMDiffAt.comp x (h.contMDiff x))
      exact ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt).comp x
        ((Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hc).prodMk_space (h.contMDiff x))
  have hφs : ∀ x ∈ P.side, φ x = ((‖h x‖⁻¹ : ℝ) : ℂ) * h x := fun x hx => by
    simp [φ, hχ1.self_of_nhdsSet x hx]
  have hn1 : ∀ x ∈ P.side, ‖φ x‖ = 1 := fun x hx => by simp [hφs x hx, hne x hx]
  have hφre : ∀ x ∈ P.side, 0 < (φ x * conj (G x)).re := fun x hx => by
    rw [hφs x hx, mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne x hx))) (hre x hx)
  refine ⟨φ, hφ, hn1, fun x hx h1 => ?_, fun ⟨θ, hθ, hθe⟩ => hno ?_⟩
  · have hxs : x ∈ P.side := edge_subset_side (P.filled_subset hx).1
    have hGx : G x = -1 := by
      rw [hG' x hxs, hL₁' x hx, ← hLg x hx, ← Circle.exp_add, add_sub_cancel, Circle.coe_exp,
        Complex.exp_pi_mul_I]
    have := hφre x hxs
    rw [h1, hGx] at this
    norm_num at this
  · refine ⟨fun x => θ x - Complex.arg (φ x * conj (G x)) - π + L₁ x, ?_, fun x hx => ?_⟩
    · refine ((hθ.sub fun x hx => ?_).sub continuousOn_const).add L₁.continuous.continuousOn
      exact ((Complex.continuousAt_arg (Or.inl (hφre x hx))).comp
        (f := fun y => φ y * conj (G y)) (hφ.continuous.mul
          (Complex.continuous_conj.comp G.continuous)).continuousAt).continuousWithinAt
    · have harg : ∀ z : ℂ, ‖z‖ = 1 → (Circle.exp (Complex.arg z) : ℂ) = z := fun z hz => by
        rw [Circle.coe_exp]
        simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
      have hGn : ‖G x‖ = 1 := by rw [hG' x hx, Circle.norm_coe]
      have he : (Circle.exp (θ x) : ℂ) = φ x := by rw [Circle.coe_exp, hθe x hx]
      have ha := harg (φ x * conj (G x)) (by rw [norm_mul, Complex.norm_conj, hn1 x hx, hGn,
        one_mul])
      have hkey : Circle.exp (θ x) =
          Circle.exp (Complex.arg (φ x * conj (G x))) * (g x * Circle.exp (π - L₁ x)) := by
        refine Circle.ext ?_
        rw [Circle.coe_mul, ha, he, ← hG' x hx, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hGn]
        norm_num
      show Circle.exp (θ x - Complex.arg (φ x * conj (G x)) - π + L₁ x) = g x
      rw [show θ x - Complex.arg (φ x * conj (G x)) - π + L₁ x =
          θ x - Complex.arg (φ x * conj (G x)) - (π - L₁ x) by ring,
        Circle.exp_sub, Circle.exp_sub, hkey]
      rw [mul_div_cancel_left, mul_div_cancel_right]

/-- Such a class has a map transversal to the sutures. -/
theorem exists_isCrossingMap (hc : HasClassOffFilled P) : ∃ φ, P.IsCrossingMap φ := by
  obtain ⟨φ, hφ, hn, hf, hno⟩ := exists_map_ne_one hc
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have hae := exists_regular_turn (β := fun _ => (1 : ℝ)) hG hφ contMDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun x hx => P.transverse x (congrArg Prod.fst hx)
      (by rw [show P.sign x = 0 from congrArg Prod.snd hx, abs_zero]; exact zero_le_one))
    fun x _ h => absurd h one_ne_zero
  -- the filled sutures stay off one under small turns
  obtain ⟨ε, hε, hεf⟩ : ∃ ε > (0 : ℝ), ∀ α, |α| < ε → ∀ x ∈ P.filled,
      φ x * (Circle.exp (-(α * 1)) : ℂ) ≠ 1 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      ((P.isCompact_edge.of_isClosed_subset P.isClosed_filled
        fun x hx => (P.filled_subset hx).1).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun α x => φ x * (Circle.exp (-(α * 1)) : ℂ) ≠ 1) fun x hx =>
        ((show Continuous fun p : ℝ × N => φ p.2 * (Circle.exp (-(p.1 * 1)) : ℂ) from
          (hφ.continuous.comp continuous_snd).mul (continuous_subtype_val.comp
            (Circle.exp.continuous.comp (continuous_fst.mul continuous_const).neg))).continuousAt
              (x := ((0 : ℝ), x))).eventually_ne (by simpa using hf x hx))
    exact ⟨ε, hε, fun α hα x hx => h (by rwa [Real.dist_eq, sub_zero]) x hx⟩
  obtain ⟨α, hα, hαt⟩ : ∃ α ∈ Ioo (0 : ℝ) (min ε 1), ∀ x, (P.height x, P.sign x) = (0 : ℝ × ℝ) →
      φ x * (Circle.exp (-(α * 1)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun y => ((P.height y, P.sign y), (φ y * (Circle.exp (-(α * 1)) : ℂ)).im)) x) := by
    by_contra! hall
    have hnull : volume (Ioo (0 : ℝ) (min ε 1)) = 0 :=
      measure_mono_null (fun α hα => by
        obtain ⟨x, hx0, hx1, hns⟩ := hall α hα
        exact fun hP => hns (hP ⟨hα.1, hα.2.trans_le (min_le_right _ _)⟩ x hx0 hx1)) (ae_iff.1 hae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith [lt_min hε one_pos]
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ y * (Circle.exp (-(α * 1)) : ℂ) :=
    (contDiff_id.mul contDiff_const).contMDiff.comp hφ
  refine ⟨fun y => φ y * (Circle.exp (-(α * 1)) : ℂ), hψ,
    fun x hx => by rw [norm_mul, hn x hx, Circle.norm_coe, one_mul],
    fun x hx => hεf α (by rw [abs_of_pos hα.1]; exact hα.2.trans_le (min_le_left _ _)) x hx,
    fun x hx h1 => ?_, no_angle_mul_exp continuousOn_const hno⟩
  let L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  exact surjective_mfderiv_comp L.differentiableAt
    ((hG.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hψ)) x |>.mdifferentiableAt (by simp))
    (by rw [L.fderiv]; exact L.surjective) (hαt x (Prod.ext hx.1 hx.2) h1)

/-! ### A parameter of a suture -/

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near a crossing the imaginary part is injective on the sutures. -/
theorem IsCrossingMap.exists_injOn_im (h : P.IsCrossingMap φ) {x : N} (hx : x ∈ P.sutures)
    (h1 : φ x = 1) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ InjOn (fun y => (φ y).im) (P.sutures ∩ O) := by
  set F : N → ℝ × ℝ × ℝ := fun y => (P.height y, P.sign y, (φ y).im)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := P.isCompactSide.contMDiff.prodMk_space
    (P.contMDiff_sign.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff))
  have hb : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F x) := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F x
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).2 (h.transverse_sutures x hx h1), h.transverse_sutures x hx h1⟩
  obtain ⟨Φ, hxΦ, hFΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    hF.contMDiffOn (mem_univ x) hb
  refine ⟨Φ.source, Φ.open_source, hxΦ, fun y hy z hz hyz => Φ.toPartialEquiv.injOn hy.2 hz.2 ?_⟩
  show Φ y = Φ z
  rw [← hFΦ hy.2, ← hFΦ hz.2]
  exact Prod.ext (hy.1.1.trans hz.1.1.symm) (Prod.ext (hy.1.2.trans hz.1.2.symm) hyz)

omit [T2Space N] [SigmaCompactSpace N] in
/-- There are finitely many crossings. -/
theorem IsCrossingMap.finite_rim_sutures (h : P.IsCrossingMap φ) :
    (P.rim φ ∩ P.sutures).Finite := by
  have hK : IsCompact (P.rim φ ∩ P.sutures) := P.isCompact_sutures.inter_left
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq h.contMDiff.continuous continuous_const))
  choose O hO hxO hinj using fun x : ↥(P.rim φ ∩ P.sutures) =>
    h.exists_injOn_im x.2.2 x.2.1.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
  refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hxt, hinj x ⟨x.2.2, hxO x⟩ ⟨hy.2, hyx⟩ (by simp only [x.2.1.2, hy.1.2])⟩

variable {x : N}

omit [T2Space N] [SigmaCompactSpace N] in
/-- The images of neighbourhoods along a parameter are neighbourhoods in the sutures. -/
theorem image_mem_nhdsWithin_sutures (c : connectedComponentIn P.sutures x ≃ₜ Circle) {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) :
    (fun s => (c.symm (Circle.exp s) : N)) '' S ∈ 𝓝[P.sutures] (c.symm (Circle.exp t) : N) := by
  set y : connectedComponentIn P.sutures x := c.symm (Circle.exp t)
  obtain ⟨O, hO, hyO, hOC⟩ := P.isCurve_sutures.exists_nhds_subset_component
    (connectedComponentIn_subset _ _ y.2)
  have hC : connectedComponentIn P.sutures x ∈ 𝓝[P.sutures] (y : N) :=
    mem_nhdsWithin.2 ⟨O, hO, hyO, fun z hz =>
      (connectedComponentIn_eq y.2).symm ▸ hOC ⟨hz.2, hz.1⟩⟩
  show (fun s => (c.symm (Circle.exp s) : N)) '' S ∈ 𝓝[P.sutures] (y : N)
  rw [← nhdsWithin_inter_of_mem' hC, inter_eq_right.2 (connectedComponentIn_subset _ _),
    ← map_nhds_subtype_val y, show (fun s => (c.symm (Circle.exp s) : N)) '' S =
      Subtype.val '' (c.symm '' (Circle.exp '' S)) by simp only [image_image]]
  exact image_mem_map (c.symm.isOpenMap.image_mem_nhds
    (isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds hS))

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Along a parameter of a suture the map has an angle. -/
theorem exists_angle_parameter (hφ : Continuous φ) (hn : ∀ y ∈ P.side, ‖φ y‖ = 1)
    (c : connectedComponentIn P.sutures x ≃ₜ Circle) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t)) := by
  have hf : Continuous fun t : ℝ => (⟨φ (c.symm (Circle.exp t)), mem_sphere_zero_iff_norm.2
      (hn _ (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2).1.ge)⟩ : Circle) :=
    (hφ.comp (continuous_subtype_val.comp
      (c.symm.continuous.comp Circle.exp.continuous))).subtype_mk _
  obtain ⟨L, hL, hLe⟩ := exists_circleExp_lift hf 0
  exact ⟨fun t => 2 * π * L t, continuous_const.mul hL, fun t => congrArg Subtype.val (hLe t)⟩

section Parameter

variable {c : connectedComponentIn P.sutures x ≃ₜ Circle} {θ : ℝ → ℝ} (hθ : Continuous θ)
  (hθe : ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t)))

include hθ hθe

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Full turns of the parameter shift the angle. -/
theorem exists_angle_shift (n : ℤ) : ∃ a, ∀ u, θ (u + n * (2 * π)) = θ u + a := by
  set D := fun u => θ (u + n * (2 * π)) - θ u
  have hcount : (range D).Countable :=
    (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
      rintro _ ⟨u, rfl⟩
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (show Circle.exp (θ (u + n * (2 * π))) =
        Circle.exp (θ u) from Subtype.ext (by
          rw [hθe, hθe, Circle.exp_eq_exp.2 ⟨n, rfl⟩]))
      exact ⟨i, by simp only [D]; linarith⟩
  refine ⟨D 0, fun u => ?_⟩
  have : D u = D 0 := hcount.isTotallyDisconnected _ subset_rfl
    (isPreconnected_range ((hθ.comp (continuous_add_const _)).sub hθ)) (mem_range_self u)
    (mem_range_self 0)
  simp only [D] at this ⊢
  linarith

omit [T2Space N] [SigmaCompactSpace N] in
/-- At a crossing the angle rises or falls. -/
theorem IsCrossingMap.exists_strict_angle (h : P.IsCrossingMap φ) {t : ℝ}
    (ht : φ (c.symm (Circle.exp t)) = 1) :
    ∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε)) ∨ StrictAntiOn θ (Icc (t - ε) (t + ε)) := by
  set p := fun s => (c.symm (Circle.exp s) : N)
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ s, p s ∈ P.sutures := fun s =>
    connectedComponentIn_subset _ _ (c.symm (Circle.exp s)).2
  obtain ⟨O, hO, htO, hinj⟩ := h.exists_injOn_im (hps t) ht
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 ((hO.preimage hp).mem_nhds htO)
  have hπ := Real.pi_pos
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos,
    hθ.continuousOn.strictMonoOn_of_injOn_Icc'
      (by linarith [lt_min (half_pos hε) one_pos]) fun a ha b hb hab => ?_⟩
  have hmem : ∀ s ∈ Icc (t - min (ε / 2) 1) (t + min (ε / 2) 1), p s ∈ P.sutures ∩ O := fun s hs =>
    ⟨hps s, hεO (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (ε / 2) 1])⟩
  have he : p a = p b := hinj (hmem a ha) (hmem b hb) (by
    show (φ (p a)).im = (φ (p b)).im
    rw [← hθe, ← hθe, hab])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext he))
  have h2 := min_le_right (ε / 2) 1
  have hm0 : m = 0 := by
    have hlo : (-1 : ℝ) < m := by nlinarith [Real.pi_gt_three, ha.1, hb.2]
    have hhi : (m : ℝ) < 1 := by nlinarith [Real.pi_gt_three, ha.2, hb.1]
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    omega
  simpa [hm0] using hm

/-- With fewest crossings the angle does not rise at one and fall at the next. -/
private theorem IsCrossingMap.not_up_down (h : P.IsCrossingMap φ)
    (hmin : ∀ ψ, P.IsCrossingMap ψ →
      (P.rim φ ∩ P.sutures).ncard ≤ (P.rim ψ ∩ P.sutures).ncard)
    {u w : ℝ} (huw : u < w) (hu : φ (c.symm (Circle.exp u)) = 1)
    (hw : φ (c.symm (Circle.exp w)) = 1)
    (hnone : ∀ s ∈ Ioo u w, φ (c.symm (Circle.exp s)) ≠ 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hup : StrictMonoOn θ (Icc (u - ε) (u + ε)))
    (hdown : StrictAntiOn θ (Icc (w - η) (w + η))) : False := by
  set p := fun s => (c.symm (Circle.exp s) : N) with hpdef
  have hπ := Real.two_pi_pos
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ s, p s ∈ P.sutures := fun s =>
    connectedComponentIn_subset _ _ (c.symm (Circle.exp s)).2
  have hpeq : ∀ {a b : ℝ}, p a = p b ↔ ∃ m : ℤ, a = b + m * (2 * π) := fun {a b} =>
    ⟨fun e => Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext e)),
      fun e => congrArg (fun z => (c.symm z : N)) (Circle.exp_eq_exp.2 e)⟩
  have hone : ∀ s, φ (p s) = 1 ↔ ∃ m : ℤ, θ s = m * (2 * π) := fun s => by
    rw [← hθe, Circle.coe_eq_one, Circle.exp_eq_one]
  -- the interval is shorter than a full turn
  have hper : p (u + 2 * π) = p u := hpeq.2 ⟨1, by simp⟩
  have hw2 : w < u + 2 * π := by
    rcases lt_trichotomy w (u + 2 * π) with h' | rfl | h'
    · exact h'
    · obtain ⟨a, ha⟩ := exists_angle_shift hθ hθe 1
      simp only [Int.cast_one, one_mul] at ha
      set r := min ε η
      have hr : 0 < r := lt_min hε hη
      have h1 := hup (a := u) ⟨by linarith, by linarith⟩ (b := u + r)
        ⟨by linarith, by linarith [min_le_left ε η]⟩ (by linarith)
      have h2 := hdown (a := u + 2 * π) ⟨by linarith, by linarith⟩ (b := u + r + 2 * π)
        ⟨by linarith, by linarith [min_le_right ε η]⟩ (by linarith)
      rw [ha u, ha (u + r)] at h2
      linarith
    · exact absurd (show φ (p (u + 2 * π)) = 1 by rw [hper]; exact hu)
        (hnone _ ⟨by linarith, h'⟩)
  -- in between the angle lies in one turn above its value
  obtain ⟨k, hk⟩ := (hone u).1 hu
  have hav : ∀ s ∈ Ioo u w, ∀ m : ℤ, θ s ≠ m * (2 * π) := fun s hs m e =>
    hnone s hs ((hone s).2 ⟨m, e⟩)
  set r := min (min ε η) ((w - u) / 2)
  have hr : 0 < r := lt_min (lt_min hε hη) (by linarith)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrη : r ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hrw : r ≤ (w - u) / 2 := min_le_right _ _
  obtain ⟨b, hb, hbk, hbk1⟩ : ∃ b ∈ Ioo u w, θ u < θ b ∧ θ b < θ u + 2 * π := by
    obtain ⟨b, hb, hbd⟩ : ∃ b ∈ Ioo u (u + r), |θ b - θ u| < 2 * π := by
      obtain ⟨d, hd, hdd⟩ := Metric.continuousAt_iff.1 (hθ.continuousAt (x := u)) (2 * π) hπ
      exact ⟨u + min r d / 2, ⟨by linarith [lt_min hr hd],
        by linarith [min_le_left r d]⟩, by
          rw [← Real.dist_eq]
          refine hdd ?_
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith [lt_min hr hd])]
          linarith [min_le_right r d, lt_min hr hd]⟩
    exact ⟨b, ⟨hb.1, by linarith [hb.2]⟩, hup ⟨by linarith, by linarith⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ hb.1, by linarith [(abs_lt.1 hbd).2]⟩
  have hband : ∀ s ∈ Ioo u w, θ u < θ s ∧ θ s < θ u + 2 * π := fun s hs => by
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · obtain ⟨z, hz, hzv⟩ := isPreconnected_Ioo.intermediate_value hs hb hθ.continuousOn
        ⟨hle, hbk.le⟩
      exact hav z hz k (by rw [hzv, hk])
    · obtain ⟨z, hz, hzv⟩ := isPreconnected_Ioo.intermediate_value hb hs hθ.continuousOn
        ⟨hbk1.le, hle⟩
      exact hav z hz (k + 1) (by rw [hzv, hk]; push_cast; ring)
  have hwk : θ w = θ u := by
    obtain ⟨m, hm⟩ := (hone w).1 hw
    have hcl : w ∈ closure (Ioo u w) := by rw [closure_Ioo huw.ne]; exact right_mem_Icc.2 huw.le
    have hlo : θ u ≤ θ w := closure_minimal (fun s hs => (hband s hs).1.le)
      (isClosed_le continuous_const hθ) hcl
    have hlt : θ w < θ u + 2 * π := (hdown ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (show w - r < w by linarith)).trans
        (hband (w - r) ⟨by linarith, by linarith⟩).2
    rw [hm, hk] at hlo hlt ⊢
    have h1 : (k : ℝ) ≤ m := le_of_mul_le_mul_right hlo hπ
    have h2 : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith) hπ.le
    have : k ≤ m ∧ m < k + 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [show m = k by omega]
  -- the arc between is cleared
  set W := p '' Ioo u w
  have hWX : W ⊆ P.sutures := image_subset_iff.2 fun s _ => hps s
  have hclW : closure W = p '' Icc u w := by
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hp).isClosed) ?_
    rw [← closure_Ioo huw.ne]
    exact image_closure_subset_closure_image hp
  have hend : ∀ z ∈ closure W \ W, ∃ e, (e = u ∨ e = w) ∧ p e = z := fun z hz => by
    obtain ⟨e, he, rfl⟩ := hclW.le hz.1
    rcases he.1.eq_or_lt with h' | h'
    · exact ⟨e, Or.inl h'.symm, rfl⟩
    rcases he.2.eq_or_lt with h'' | h''
    · exact ⟨e, Or.inr h'', rfl⟩
    exact absurd ⟨e, ⟨h', h''⟩, rfl⟩ hz.2
  have hmem : ∀ {s}, s ∈ Ioo (w - 2 * π) (u + 2 * π) → (p s ∈ W ↔ s ∈ Ioo u w) := fun {s} hs => by
    refine ⟨fun hsW => ?_, fun h' => ⟨s, h', rfl⟩⟩
    obtain ⟨b', hb', e⟩ := hsW
    obtain ⟨m, hm⟩ := hpeq.1 e
    have h1 : (-1 : ℝ) < m := by nlinarith [hs.1, hs.2, hb'.1, hb'.2]
    have h2 : (m : ℝ) < 1 := by nlinarith [hs.1, hs.2, hb'.1, hb'.2]
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    obtain rfl : m = 0 := by omega
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    rwa [← hm]
  have hsin : ∀ e, θ e = θ u → φ (p e) = 1 → ∀ s, |θ s - θ e| < π →
      (0 < (φ (p s)).im ↔ θ u < θ s) := fun e he h1 s hs => by
    rw [← hθe, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hk]
    obtain ⟨h3, h4⟩ := abs_lt.1 hs
    rw [he, hk] at h3 h4
    rw [show Real.sin (θ s) = Real.sin (θ s - k * (2 * π)) from
      (Real.sin_sub_int_mul_two_pi _ k).symm]
    refine ⟨fun hpos => lt_of_not_ge fun hle => ?_, fun hlt =>
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    exact hpos.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have hfr : ∀ z ∈ closure W \ W, φ z = 1 ∧ ∀ᶠ y in 𝓝[P.sutures] z,
      (y ∈ W ↔ 0 < (φ y).im) ∧ (φ y = 1 → y ∈ closure W) := fun z hz => by
    obtain ⟨e, hee, rfl⟩ := hend z hz
    have he1 : φ (p e) = 1 := by rcases hee with rfl | rfl; exacts [hu, hw]
    have hev : θ e = θ u := by rcases hee with rfl | rfl; exacts [rfl, hwk]
    refine ⟨he1, ?_⟩
    obtain ⟨d, hd, hdπ⟩ := Metric.continuousAt_iff.1 (hθ.continuousAt (x := e)) π Real.pi_pos
    set q := min (min d r) ((u + 2 * π - w) / 2)
    have hq : 0 < q := lt_min (lt_min hd hr) (by linarith)
    filter_upwards [image_mem_nhdsWithin_sutures c (Ioo_mem_nhds (show e - q < e by linarith)
      (show e < e + q by linarith))] with y hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hqd : q ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have hqr : q ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    have hq2 : q ≤ (u + 2 * π - w) / 2 := min_le_right _ _
    have hsd : |θ s - θ e| < π := by
      rw [← Real.dist_eq]
      refine hdπ ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hmain : (s ∈ Ioo u w ↔ θ u < θ s) ∧ (θ s = θ u → s = e) := by
      rcases hee with rfl | rfl
      · have hsI : s ∈ Icc (e - ε) (e + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have heI : e ∈ Icc (e - ε) (e + ε) := ⟨by linarith, by linarith⟩
        exact ⟨⟨fun h' => hup heI hsI h'.1, fun h' =>
          ⟨(hup.lt_iff_lt heI hsI).1 h', by linarith [hs.2]⟩⟩, fun h' => hup.injOn hsI heI h'⟩
      · have hsI : s ∈ Icc (e - η) (e + η) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have heI : e ∈ Icc (e - η) (e + η) := ⟨by linarith, by linarith⟩
        refine ⟨⟨fun h' => ?_, fun h' => ⟨by linarith [hs.1], (hdown.lt_iff_gt heI hsI).1 (by
          rwa [hwk])⟩⟩, fun h' => hdown.injOn hsI heI (h'.trans hwk.symm)⟩
        rw [← hwk]
        exact hdown hsI heI h'.2
    have hloc : s ∈ Ioo (w - 2 * π) (u + 2 * π) := by
      rcases hee with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
    refine ⟨(hmem hloc).trans (hmain.1.trans (hsin e hev he1 s hsd).symm), fun h1 => ?_⟩
    obtain ⟨m, hm⟩ := (hone s).1 h1
    have hkm : m = k := by
      rw [hev, hm, hk] at hsd
      obtain ⟨h3, h4⟩ := abs_lt.1 hsd
      have h5 : (m : ℝ) < k + 1 := by nlinarith
      have h6 : (k : ℝ) < m + 1 := by nlinarith
      have : m < k + 1 ∧ k < m + 1 := ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
      omega
    rw [hmain.2 (by rw [hm, hkm, hk])]
    exact hz.1
  have hBF : Disjoint P.filled (closure W \ W) :=
    Set.disjoint_left.2 fun z hz hz' => h.ne_one_of_filled z hz (hfr z hz').1
  obtain ⟨H, hH, hlev, hHc⟩ := exists_clearing h.contMDiff P.isCompact_sutures
    (fun z hz => h.norm_eq_one z (edge_subset_side hz.1)) hWX (fun z hz => by
      obtain ⟨b', hb', rfl⟩ := hz
      exact mem_of_superset (image_mem_nhdsWithin_sutures c (isOpen_Ioo.mem_nhds hb')) subset_rfl)
    hfr P.isClosed_filled hBF
  set ψ := fun y => φ y * (Circle.exp (-(2 * π * H y)) : ℂ)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := (show ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      q.1 * (Circle.exp (-(2 * π * q.2)) : ℂ) by
    simp only [Circle.coe_exp]
    exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_snd).neg).mul contDiff_const).cexp).contMDiff.comp
        (h.contMDiff.prodMk_space hH)
  have hsame : ∀ z ∈ P.sutures, (z ∈ P.filled ∨ φ z = 1 ∧ z ∉ closure W \ W) → ψ =ᶠ[𝓝 z] φ := by
    intro z hz hz'
    rcases hHc z hz hz' with ⟨-, hz⟩ | ⟨-, hz⟩ <;> filter_upwards [hz] with y hy <;>
      simp [ψ, hy, Circle.exp_neg]
  have hψc : P.IsCrossingMap ψ := by
    refine ⟨hψ, fun z hz => by
        simp only [ψ]; rw [norm_mul, h.norm_eq_one z hz, Circle.norm_coe, one_mul],
      fun z hz => ?_, fun z hz h1 => ?_,
      no_angle_mul_exp ((continuous_const.mul hH.continuous).neg).continuousOn h.no_angle⟩
    · rw [(hsame z (P.filled_subset hz) (Or.inl hz)).eq_of_nhds]
      exact h.ne_one_of_filled z hz
    · obtain ⟨hz1, hzF⟩ := (hlev z hz).1 h1
      rw [(show (fun y => (P.height y, P.sign y, (ψ y).im)) =ᶠ[𝓝 z]
        fun y => (P.height y, P.sign y, (φ y).im) from
          (hsame z hz (Or.inr ⟨hz1, hzF⟩)).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact h.transverse_sutures z hz hz1
  have hpu : p u ∈ closure W \ W := ⟨hclW.ge ⟨u, left_mem_Icc.2 huw.le, rfl⟩,
    fun h' => lt_irrefl u ((hmem ⟨by linarith, by linarith⟩).1 h').1⟩
  refine (hmin ψ hψc).not_gt (Set.ncard_lt_ncard ⟨fun z hz =>
    ⟨⟨hz.1.1, ((hlev z hz.2).1 hz.1.2).1⟩, hz.2⟩, fun hsub => ?_⟩ h.finite_rim_sutures)
  exact ((hlev _ (hps u)).1 (hsub ⟨⟨(hps u).1, hu⟩, hps u⟩).1.2).2 hpu

end Parameter

/-- Not strictly rising and falling about one point. -/
private theorem not_strictMonoOn_strictAntiOn {θ : ℝ → ℝ} {t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : StrictMonoOn θ (Icc (t - a) (t + a))) (h' : StrictAntiOn θ (Icc (t - b) (t + b))) :
    False := by
  have hm : 0 < min a b := lt_min ha hb
  exact (h (a := t) ⟨by linarith, by linarith⟩ (b := t + min a b)
    ⟨by linarith, by linarith [min_le_left a b]⟩ (by linarith)).asymm
      (h' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [min_le_right a b]⟩ (by linarith))

/-- A class off the filled sutures has a map that crosses each suture one way: along a parameter
its angle rises at every crossing. -/
theorem exists_isCrossingMap_oneWay (hc : HasClassOffFilled P) :
    ∃ φ, P.IsCrossingMap φ ∧ ∀ x ∈ P.sutures,
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
        (∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t))) ∧
        ∀ t, φ (c.symm (Circle.exp t)) = 1 → ∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε)) := by
  classical
  obtain ⟨φ₀, h₀⟩ := exists_isCrossingMap hc
  have hex : ∃ n, ∃ φ, P.IsCrossingMap φ ∧ (P.rim φ ∩ P.sutures).ncard = n := ⟨_, φ₀, h₀, rfl⟩
  obtain ⟨φ, h, hn⟩ := Nat.find_spec hex
  have hmin : ∀ ψ, P.IsCrossingMap ψ →
      (P.rim φ ∩ P.sutures).ncard ≤ (P.rim ψ ∩ P.sutures).ncard := fun ψ hψ =>
    hn.trans_le (Nat.find_min' hex ⟨ψ, hψ, rfl⟩)
  refine ⟨φ, h, fun x hx => ?_⟩
  obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
  obtain ⟨θ, hθ, hθe⟩ := exists_angle_parameter h.contMDiff.continuous h.norm_eq_one c
  set Z := {t : ℝ | φ (c.symm (Circle.exp t)) = 1}
  by_cases hall : ∀ t ∈ Z, ∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε))
  · exact ⟨c, θ, hθ, hθe, hall⟩
  by_cases hnone : ∀ t ∈ Z, ∃ ε > 0, StrictAntiOn θ (Icc (t - ε) (t + ε))
  · -- all fall: reverse the parameter
    have he : ∀ t, (c.trans (Homeomorph.inv Circle)).symm (Circle.exp t) =
        c.symm (Circle.exp (-t)) := fun t => by simp [Circle.exp_neg]
    refine ⟨c.trans (Homeomorph.inv Circle), fun t => θ (-t), hθ.comp continuous_neg,
      fun t => by rw [he]; exact hθe (-t), fun t ht => ?_⟩
    rw [he] at ht
    obtain ⟨ε, hε, hanti⟩ := hnone (-t) ht
    exact ⟨ε, hε, fun a ha b hb hab => hanti ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)⟩
  -- otherwise a rise is next to a fall
  exfalso
  push Not at hall hnone
  obtain ⟨t₀, ht₀, hnu⟩ := hall
  obtain ⟨s, hs, hnd⟩ := hnone
  obtain ⟨ε₀, hε₀, h0⟩ := h.exists_strict_angle hθ hθe ht₀
  have hanti₀ : StrictAntiOn θ (Icc (t₀ - ε₀) (t₀ + ε₀)) := h0.resolve_left (hnu ε₀ hε₀)
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_strict_angle hθ hθe hs
  have hmono₁ : StrictMonoOn θ (Icc (s - ε₁) (s + ε₁)) := h1.resolve_right (hnd ε₁ hε₁)
  -- a fall after the rise
  obtain ⟨n, hn⟩ : ∃ n : ℤ, s < t₀ + n * (2 * π) := by
    refine ⟨⌊(s - t₀) / (2 * π)⌋ + 1, ?_⟩
    have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((s - t₀) / (2 * π)))
    push_cast
    linarith
  set t₁ := t₀ + n * (2 * π)
  have ht₁ : t₁ ∈ Z := by
    show φ (c.symm (Circle.exp t₁)) = 1
    rw [Circle.exp_eq_exp.2 ⟨n, rfl⟩]
    exact ht₀
  have hanti₁ : StrictAntiOn θ (Icc (t₁ - ε₀) (t₁ + ε₀)) := by
    obtain ⟨a, ha⟩ := exists_angle_shift hθ hθe n
    intro p hp q hq hpq
    rw [← sub_add_cancel p (n * (2 * π)), ← sub_add_cancel q (n * (2 * π)), ha, ha]
    have := hanti₀ (a := p - n * (2 * π)) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (b := q - n * (2 * π)) ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by linarith)
    linarith
  set U := {t ∈ Z | ∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε))}
  set D := {t ∈ Z | ∃ ε > 0, StrictAntiOn θ (Icc (t - ε) (t + ε))}
  have hZ : IsClosed Z := isClosed_eq (h.contMDiff.continuous.comp (continuous_subtype_val.comp
    (c.symm.continuous.comp Circle.exp.continuous))) continuous_const
  have hsplit : ∀ t ∈ Z, t ∈ U ∨ t ∈ D := fun t ht => by
    obtain ⟨ε, hε, h'⟩ := h.exists_strict_angle hθ hθe ht
    exact h'.imp (fun h' => ⟨ht, ε, hε, h'⟩) fun h' => ⟨ht, ε, hε, h'⟩
  have hUD : ∀ t ∈ U, t ∉ D := fun t ⟨_, a, ha, h'⟩ ⟨_, b, hb, h''⟩ =>
    not_strictMonoOn_strictAntiOn ha hb h' h''
  -- near a point of one kind are only crossings of this kind
  have hopen : ∀ (A : Set ℝ) (R : (ℝ → ℝ) → Set ℝ → Prop),
      (∀ {S T : Set ℝ}, R θ S → T ⊆ S → R θ T) →
      A = {t ∈ Z | ∃ ε > 0, R θ (Icc (t - ε) (t + ε))} → ∀ t ∈ A, ∀ᶠ z in 𝓝 t, z ∈ Z → z ∈ A := by
    rintro A R hR rfl t ⟨_, ε, hε, h'⟩
    filter_upwards [Ioo_mem_nhds (show t - ε / 2 < t by linarith) (show t < t + ε / 2 by linarith)]
      with z hz hzZ
    exact ⟨hzZ, ε / 2, half_pos hε,
      hR h' (Icc_subset_Icc (by linarith [hz.1]) (by linarith [hz.2]))⟩
  have hUc : IsClosed U := isClosed_of_closure_subset fun t ht => by
    have htZ : t ∈ Z := closure_minimal (fun z hz => hz.1) hZ ht
    refine (hsplit t htZ).resolve_right fun htD => ?_
    obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.1 ht _
      (hopen D (fun f S => StrictAntiOn f S) (fun h hT => h.mono hT) rfl t htD)
    exact hUD z hzU (hz hzU.1)
  have hDc : IsClosed D := isClosed_of_closure_subset fun t ht => by
    have htZ : t ∈ Z := closure_minimal (fun z hz => hz.1) hZ ht
    refine (hsplit t htZ).resolve_left fun htU => ?_
    obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 ht _
      (hopen U (fun f S => StrictMonoOn f S) (fun h hT => h.mono hT) rfl t htU)
    exact hUD z (hz hzD.1) hzD
  obtain ⟨u, ⟨huU, hu⟩, humax⟩ := (isCompact_Icc.inter_left hUc).exists_isGreatest
    (s := U ∩ Icc s t₁) ⟨s, ⟨hs, ε₁, hε₁, hmono₁⟩, le_rfl, hn.le⟩
  obtain ⟨w, ⟨hwD, hw⟩, hwmin⟩ := (isCompact_Icc.inter_left hDc).exists_isLeast
    (s := D ∩ Icc u t₁) ⟨t₁, ⟨ht₁, ε₀, hε₀, hanti₁⟩, hu.2, le_rfl⟩
  have huw : u < w := hw.1.lt_of_ne fun e => hUD u huU (e ▸ hwD)
  obtain ⟨a, ha, hup⟩ := huU.2
  obtain ⟨b, hb, hdown⟩ := hwD.2
  refine h.not_up_down hθ hθe hmin huw huU.1 hwD.1 (fun z hz hz1 => ?_) ha hb hup hdown
  rcases hsplit z hz1 with hzU | hzD
  · exact (humax ⟨hzU, hu.1.trans hz.1.le, hz.2.le.trans hw.2⟩).not_gt hz.1
  · exact (hwmin ⟨hzD, hz.1.le, hz.2.le.trans hw.2⟩).not_gt hz.2

end Canon.Sutured.Piece

end
