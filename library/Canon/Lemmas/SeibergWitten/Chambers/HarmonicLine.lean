/-
The harmonic one-forms of a framed three-manifold with first Betti number one.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The line of harmonic one-forms

On a closed connected three-manifold with first Betti number one let `t` be a class of infinite
order.  There is a map to the circle whose class is positive on `t`; the harmonic part of its
angular form spans the harmonic forms, and the harmonic part of the angular form of a map of
class `β` is `β t / α t` times it.

## Main results

* `Manifold.FrameHodge.exists_eq_frameDeriv_of_isWindingHom_zero`: class zero means exact.
* `Manifold.FrameHodge.exists_harmonicLine`: the line.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FrameHodge

/-- In a group of rank one a homomorphism to the integers which vanishes on an element of
infinite order is zero. -/
theorem eq_zero_of_apply_eq_zero_of_rank_le_one {A : Type u} [AddCommGroup A] [inst : Module ℤ A]
    (h : Module.rank ℤ A ≤ 1) {t : A} (ht : ¬ IsOfFinAddOrder t) {γ : A →+ ℤ} (h0 : γ t = 0) :
    γ = 0 := by
  obtain rfl : inst = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  refine AddMonoidHom.ext fun z => ?_
  by_contra hne
  have hli : LinearIndependent ℤ ![z, t] := LinearIndependent.pair_iff.2 fun m n hmn => by
    have h1 := congrArg γ hmn
    simp only [map_add, map_zsmul, h0, map_zero, smul_eq_mul, mul_zero, add_zero] at h1
    have hm : m = 0 := (mul_eq_zero.1 h1).resolve_right hne
    rw [hm, zero_smul, zero_add] at hmn
    refine ⟨hm, by_contra fun hn => ht ?_⟩
    exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, hmn⟩
  have h2 := hli.cardinal_lift_le_rank.trans (Cardinal.lift_le.2 h)
  norm_num at h2

/-- The derivative along the frame of a difference. -/
theorem frameDeriv_fun_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (e : Fin 3 → (x : M) → TangentSpace I x)
    (i : Fin 3) {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    frameDeriv e i (f - g) x = frameDeriv e i f x - frameDeriv e i g x := by
  show mvfderiv I (fun y => f y - g y) x (e i x) = _
  rw [mvfderiv_fun_sub hf hg]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] in
/-- **A map of class zero has exact angular form.** -/
theorem exists_eq_frameDeriv_of_isWindingHom_zero {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (h : IsWindingHom F (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x i, angularForm I F x (fun _ => e i x) = frameDeriv e i f x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I _
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_zero h
  have hsm : ContMDiff I 𝓘(ℝ) ∞ g := fun x₀ => by
    obtain ⟨a, V, hV, hx₀, ha, hexp, -⟩ := CircleLattice.exists_angle hF h.2.1 x₀
    choose n hn using fun y => CircleLattice.turn_eq_turn_iff.1
      ((hg y).symm.trans (hexp y) : CircleLattice.turn (g y) = CircleLattice.turn (a y))
    have hc : ContinuousAt (fun y => (n y : ℝ)) x₀ := by
      refine (g.continuous.continuousAt.sub (ha x₀ hx₀).continuousAt).congr ?_
      exact Filter.Eventually.of_forall hn
    have hn₀ : ∀ᶠ y in nhds x₀, n y = n x₀ := by
      have h1 := Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousAt_iff.2
        (show ContinuousAt ((fun m : ℤ => (m : ℝ)) ∘ n) x₀ from hc)
      exact h1 ((isOpen_discrete {n x₀}).mem_nhds rfl)
    refine ((ha x₀ hx₀).add contMDiffAt_const).congr_of_eventuallyEq (f := fun y => a y + n x₀) ?_
    filter_upwards [hn₀] with y hy
    rw [← hy, ← hn y]
    ring
  refine ⟨g, hsm, fun x i => ?_⟩
  have hFg : F = fun y => CircleLattice.turn (g y) := funext fun y => hg y
  rw [hFg]
  exact angularForm_exp_apply I (hsm.mdifferentiableAt (by simp)) _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [ConnectedSpace M] in
/-- The angular form of a map to the circle is a harmonic form plus an exact one. -/
theorem exists_harmonic_angularForm (he : IsLocalFrameOn I E ∞ e univ) {F : M → ℂ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) :
    ∃ (h : M → Fin 3 → ℝ) (f : M → ℝ), h ∈ harmonicForms he ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x i, angularForm I F x (fun _ => e i x) = h x i + frameDeriv e i f x := by
  obtain ⟨hs, hd⟩ := CircleLattice.smooth_closed_angularForm hF h1
  obtain ⟨hb, -, hcl⟩ := frameCurl_apply_eq_zero he hs hd
  obtain ⟨h, f, hh, hf, heq⟩ := exists_harmonic_add_frameDeriv he hb hcl
  refine ⟨h, f, hh, hf, fun x i => ?_⟩
  rw [show (fun _ : Fin 1 => e i x) = ![e i x] from List.ofFn_inj.mp rfl]
  exact heq x i

/-- **The line of harmonic forms.**  When the first Betti number is one and `t` has infinite
order, one map to the circle with class positive on `t` has a harmonic part which spans all
harmonic forms, and every other such harmonic part is the multiple given by the values on
`t`. -/
theorem exists_harmonicLine (he : IsLocalFrameOn I E ∞ e univ) (hb : bettiNumber 1 M = 1)
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t) :
    ∃ (h : M → Fin 3 → ℝ) (F : M → ℂ) (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) (f : M → ℝ),
      h ∈ harmonicForms he ∧ h ≠ 0 ∧ (∀ b ∈ harmonicForms he, ∃ c : ℝ, b = c • h) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F α ∧ 0 < α t ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ x i, angularForm I F x (fun _ => e i x) = h x i + frameDeriv e i f x) ∧
      ∀ (G : M → ℂ) (β : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
        ContMDiff I 𝓘(ℝ, ℂ) ∞ G → IsWindingHom G β →
          ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ x i,
            angularForm I G x (fun _ => e i x) =
              (β t : ℝ) / α t * h x i + frameDeriv e i g x := by
  classical
  have hrank : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≤ 1 := by
    rw [← bettiNumber_eq_rank 1 M, hb]
  obtain ⟨F₁, α₁, hF₁, hw₁, hne₁⟩ := exists_isWindingHom_apply_ne_zero I ht
  -- pairs of a harmonic part and a class
  let S : Set ((M → Fin 3 → ℝ) × ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)) :=
    {p | ∃ (G : M → ℂ) (g : M → ℝ), p.1 ∈ harmonicForms he ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧
      IsWindingHom G p.2 ∧ ContMDiff I 𝓘(ℝ) ∞ g ∧
      ∀ x i, angularForm I G x (fun _ => e i x) = p.1 x i + frameDeriv e i g x}
  have hex : ∀ (G : M → ℂ) β, ContMDiff I 𝓘(ℝ, ℂ) ∞ G → IsWindingHom G β → ∃ b, (b, β) ∈ S :=
    fun G β hG hβ => by
      obtain ⟨b, g, hbh, hg, heq⟩ := exists_harmonic_angularForm he hG hβ.2.1
      exact ⟨b, G, g, hbh, hG, hβ, hg, heq⟩
  obtain ⟨b₁, hb₁⟩ := hex F₁ α₁ hF₁ hw₁
  let T : AddSubgroup _ := AddSubgroup.ofSub S ⟨_, hb₁⟩ (by
    rintro p ⟨A, a, hp, hA, hAw, ha, hAe⟩ q ⟨B, b, hq, hB, hBw, hb', hBe⟩
    have hB' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (B x) :=
      Complex.conjCLE.contDiff.comp_contMDiff hB
    have hdiv : (fun x => A x * starRingEnd ℂ (B x)) = fun x => A x / B x := funext fun x => by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hBw.2.1]
      simp
    refine ⟨fun x => A x * starRingEnd ℂ (B x), a - b, Submodule.add_mem _ hp
      (Submodule.neg_mem _ hq), (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      (hA.prodMk_space hB'), ?_, ha.sub hb', fun x i => ?_⟩
    · rw [hdiv, Prod.snd_add, Prod.snd_neg, ← sub_eq_add_neg]
      exact isWindingHom_div hAw hBw
    · rw [angularForm_mul I (hA.mdifferentiableAt (by simp)) (hB'.mdifferentiableAt (by simp))
        (hAw.2.1 x) (by simp [hBw.2.1]), ContinuousAlternatingMap.add_apply,
        CircleLattice.angularForm_conj hB hBw.2.1, Pi.neg_apply,
        ContinuousAlternatingMap.neg_apply, hAe, hBe,
        frameDeriv_fun_sub_apply e i (ha.mdifferentiableAt (by simp)) (hb'.mdifferentiableAt (by simp))]
      simp only [Prod.fst_add, Prod.fst_neg, Pi.add_apply, Pi.neg_apply]
      ring)
  have hzero : ∀ b, (b, 0) ∈ T → b = 0 := by
    rintro b ⟨G, g, hbh, hG, hGw, hg, hGe⟩
    obtain ⟨f, hf, hfe⟩ := exists_eq_frameDeriv_of_isWindingHom_zero (e := e) hG hGw
    refine eq_zero_of_mem_harmonicForms he hbh (hf.sub hg) fun x k => ?_
    refine (?_ : _ = frameDeriv e k (f - g) x)
    rw [frameDeriv_fun_sub_apply e k (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
      ← hfe x k, hGe]
    ring
  -- choose the sign
  obtain ⟨h, α, hpT, hpos⟩ : ∃ h α, (h, α) ∈ T ∧ 0 < α t := by
    rcases lt_or_gt_of_ne hne₁ with hlt | hgt
    · exact ⟨-b₁, -α₁, T.neg_mem (show (b₁, α₁) ∈ T from hb₁), neg_pos.2 hlt⟩
    · exact ⟨b₁, α₁, hb₁, hgt⟩
  have hprop : ∀ b β, (b, β) ∈ T → b = ((β t : ℝ) / α t) • h := fun b β hbT => by
    have hm := T.sub_mem (T.zsmul_mem hbT (α t)) (T.zsmul_mem hpT (β t))
    simp only [Prod.smul_mk, Prod.mk_sub_mk] at hm
    have hcl : α t • β - β t • α = 0 :=
      eq_zero_of_apply_eq_zero_of_rank_le_one hrank ht (by simp [mul_comm])
    rw [hcl] at hm
    have h0 := hzero _ hm
    rw [sub_eq_zero] at h0
    funext x i
    have h1 := congrFun (congrFun h0 x) i
    have hα : ((α t : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul] at h1 ⊢
    field_simp
    linarith
  obtain ⟨F, f, hhh, hF, hw, hf, hFe⟩ := hpT
  have hmult : ∀ (G : M → ℂ) β, ContMDiff I 𝓘(ℝ, ℂ) ∞ G → IsWindingHom G β →
      ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ x i,
        angularForm I G x (fun _ => e i x) = (β t : ℝ) / α t * h x i + frameDeriv e i g x :=
    fun G β hG hβ => by
      obtain ⟨b, g, hbh, hg, heq⟩ := exists_harmonic_angularForm he hG hβ.2.1
      refine ⟨g, hg, fun x i => ?_⟩
      rw [heq x i, congrFun (congrFun (hprop b β ⟨G, g, hbh, hG, hβ, hg, heq⟩) x) i]
      simp
  have hspan : ∀ b ∈ harmonicForms he, ∃ c : ℝ, b = c • h := fun b hbh => by
    obtain ⟨n, Φ, hΦ, hΦ1, hsp⟩ := CircleLattice.exists_angularForm_span (I := I) (M := M)
    have hbs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => b x i :=
      contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero hbh).1
    obtain ⟨r, q, hq, hθ⟩ := hsp (ofFrame he fun i x => b x i) (isSmoothForm_ofFrame he hbs)
      (extDeriv_ofFrame_eq_zero he hbs ((mem_harmonicForms he).1 hbh).2.1)
    choose β hβ using fun m => exists_isWindingHom_of_compact I (hΦ m).continuous (hΦ1 m)
    choose g hg hge using fun m => hmult _ _ (hΦ m) (hβ m)
    refine ⟨∑ m, r m * ((β m t : ℝ) / α t), sub_eq_zero.1 ?_⟩
    refine eq_zero_of_mem_harmonicForms he
      (Submodule.sub_mem _ hbh (Submodule.smul_mem _ _ hhh))
      (f := fun x => ∑ m, r m * g m x + q x) ?_ fun x i => ?_
    · exact (ContMDiff.sum fun m _ => contMDiff_const.mul (hg m)).add hq
    · have hbx : b x i = ∑ m, r m * angularForm I (Φ m) x ![e i x] + frameDeriv e i q x := by
        rw [← ofFrame_apply_frame he (fun i x => b x i) i x]
        exact hθ x (e i x)
      have hsum : frameDeriv e i (fun y => ∑ m, r m * g m y + q y) x =
          ∑ m, r m * frameDeriv e i (g m) x + frameDeriv e i q x :=
        CircleLattice.mvfderiv_sum_mul_add r (f := g) (g := q) (x := x)
          (fun m => (hg m).mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)) (e i x)
      have hang : ∀ m, angularForm I (Φ m) x ![e i x] =
          (β m t : ℝ) / α t * h x i + frameDeriv e i (g m) x := fun m => by
        rw [← hge m x i]
        exact congrArg (angularForm I (Φ m) x) (List.ofFn_inj.mp rfl)
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hbx, hsum]
      simp only [hang, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      ring
  have hne : h ≠ 0 := fun h0 => by
    have hT : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => CircleLattice.turn (-f y) :=
      CircleLattice.contDiff_turn.comp_contMDiff hf.neg
    have hang : angularForm I (fun y => F y * CircleLattice.turn (-f y)) = 0 := funext fun x => by
      refine form_ext_frame he fun v => ?_
      have hv : (fun j => e (v j) x) = fun _ => e (v 0) x := funext fun j => by fin_cases j; rfl
      rw [hv, angularForm_mul I (hF.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
        (hw.2.1 x) (CircleLattice.norm_turn _), ContinuousAlternatingMap.add_apply, hFe, h0]
      have h2 : angularForm I (fun y => CircleLattice.turn (-f y)) x (fun _ => e (v 0) x) =
          -frameDeriv e (v 0) f x := by
        refine (angularForm_exp_apply I ((hf.neg).mdifferentiableAt (by simp)) _).trans ?_
        show mvfderiv I (fun y => -f y) x (e (v 0) x) = _
        rw [mvfderiv_fun_neg, neg_apply]
        rfl
      rw [h2]
      simp
    have hw' := isWindingHom_mul hw (isWindingHom_turn (X := M) hf.neg.continuous)
    rw [add_zero] at hw'
    have hlc := isLocallyConstant_of_angularForm_eq_zero
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space hT)) hw'.2.1 hang
    have := eq_zero_of_isWindingHom_const I hw' fun x y => hlc.apply_eq_of_preconnectedSpace x y
    exact hpos.ne' (DFunLike.congr_fun this t)
  exact ⟨h, F, α, f, hhh, hne, hspan, hF, hw, hpos, hf, hFe, hmult⟩

end Manifold.FrameHodge
