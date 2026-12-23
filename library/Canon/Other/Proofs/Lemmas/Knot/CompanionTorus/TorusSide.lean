import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CutTorus
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Canon.Other.Proofs.Manifold.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Compressing a side of a smooth torus

The boundary torus of a smooth open solid torus in the three-sphere is the regular zero level of a
smooth function positive outside it. A loop of such a torus which is not null-homotopic there but
is null-homotopic in a side, off a closed set, gives a thick compressing disc of that side off the
closed set.

## Main results

* `Canon.exists_tubeLevel`
* `Canon.exists_compressing_thickDisc`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A loop of the torus is homotopic to a curve `p μ + q λ`. -/
theorem exists_homotopic_torusCurve (γ : C(Circle, Torus)) :
    ∃ p q : ℤ, γ.Homotopic (torusCurve p q) := by
  obtain ⟨θ, q, hq⟩ := exists_eq_exp_mul_zpow (ContinuousMap.fst.comp γ)
  obtain ⟨φ, p, hp⟩ := exists_eq_exp_mul_zpow (ContinuousMap.snd.comp γ)
  exact ⟨p, q, ⟨⟨⟨fun x => (Circle.exp ((1 - (x.1 : ℝ)) * θ x.2) * x.2 ^ q,
      Circle.exp ((1 - (x.1 : ℝ)) * φ x.2) * x.2 ^ p), by fun_prop⟩,
    fun z => by simpa [Prod.ext_iff] using And.intro (hq z).symm (hp z).symm,
    fun z => by simp [torusCurve]⟩⟩⟩

/-- The boundary torus of a smooth open solid torus in the sphere is the regular zero set of a
smooth function that is positive outside the solid torus. -/
theorem exists_tubeLevel {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hd : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) :
    ∃ H : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ y, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) ∧
      (∀ y, H y = 0 ↔ ∃ p, ‖p.2‖ = 1 ∧ f p = y) ∧
      ∀ y, 0 ≤ H y ↔ y ∉ f '' {p | ‖p.2‖ < 1} := by
  classical
  obtain ⟨σ, hσ, hσid, hσ1, -, -, hσpos, hσzero⟩ := exists_signProfile
  have hσnn : ∀ u, 0 ≤ σ u ↔ 0 ≤ u := fun u => by
    simp only [le_iff_lt_or_eq, hσpos, eq_comm (a := (0 : ℝ)), hσzero]
  have hl : ∀ p, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f p := fun p =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiffOn hf.injective.injOn
      (fun y _ => ⟨hd y, by
        let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f y
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).1 (hd y)⟩) (mem_univ p)
  let H₀ : Circle × ℂ → ℝ := fun p => σ (‖p.2‖ ^ 2 - 1)
  let H : SphereThree → ℝ := Function.extend f H₀ 1
  have hH : ∀ p, H (f p) = H₀ p := fun p => hf.injective.extend_apply _ _ _
  have hH' : ∀ y ∉ range f, H y = 1 := fun y hy => by
    simp only [H, Function.extend_apply' _ _ _ hy, Pi.one_apply]
  have hzero : ∀ y, H y = 0 ↔ ∃ p, ‖p.2‖ = 1 ∧ f p = y := fun y => by
    by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      rw [hH, hσzero, sub_eq_zero, sq_eq_one_iff,
        or_iff_left (by linarith [norm_nonneg p.2] : ‖p.2‖ ≠ -1)]
      exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, h, hq⟩ => hf.injective hq ▸ h⟩
    · rw [hH' y hy]
      exact iff_of_false one_ne_zero fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
  have hH₀s : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ H₀ :=
    hσ.contMDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.comp contMDiff_snd)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := fun y => by
    by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨Φ, hp, hΦ⟩ := hl p
      refine ((hH₀s.contMDiffAt).comp (f p) (Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds ((hΦ hp).symm ▸ Φ.map_source hp)))).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds ((hΦ hp).symm ▸ Φ.map_source hp)] with z hz
      have e : f (Φ.invFun z) = z := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
      conv_lhs => rw [← e, hH]
      rfl
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have hK : IsClosed (f '' {p | ‖p.2‖ ≤ 2}) := by
        refine (IsCompact.image ?_ hf.continuous).isClosed
        rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 2} = univ ×ˢ closedBall 0 2 by ext p; simp]
        exact isCompact_univ.prod (isCompact_closedBall _ _)
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases hzr : z ∈ range f
      · obtain ⟨q, rfl⟩ := hzr
        have : 2 < ‖q.2‖ := not_le.1 fun h => hz ⟨q, h, rfl⟩
        rw [hH, show H₀ q = 1 from hσ1 _ (by nlinarith)]
      · exact hH' z hzr
  refine ⟨H, hsmooth, fun y hy hd0 => ?_, hzero, fun y => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (hzero y).1 hy
    let c : ℝ → SphereThree := fun s => f (p.1, (1 + s) • p.2)
    have hc0 : c 0 = f p := by simp [c]
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 :=
      (hs.comp (contMDiff_const.prodMk
        ((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff)).mdifferentiableAt
        (by simp)
    have hder : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 - 1) 2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
    have hev : (fun s => H (c s)) =ᶠ[𝓝 0] fun s => (1 + s) ^ 2 - 1 := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), |(1 + s) ^ 2 - 1| < 1 / 2 :=
        ((show Continuous fun s : ℝ => |(1 + s) ^ 2 - 1| by fun_prop).tendsto 0).eventually_lt_const
          (by norm_num)
      filter_upwards [this] with s hs
      show H (f _) = _
      rw [hH]
      simp only [H₀, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
      exact hσid _ hs.le
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H (c 0) := hsmooth.mdifferentiableAt (by simp)
    have hcomp := (hfd.hasMFDerivAt.comp 0 hc.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have h0 := DFunLike.congr_fun
      (hasMFDerivAt_unique hcomp hder.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (c 0) = 0 := by rw [hc0]; exact hd0
    rw [hd'] at h0
    have h2 : (0 : ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) (1 : ℝ) := h0
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    norm_num at h2
  · by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      rw [hH, hσnn, sub_nonneg, one_le_sq_iff₀ (norm_nonneg _)]
      exact ⟨fun h ⟨q, hq, e⟩ => (hf.injective e ▸ hq : ‖p.2‖ < 1).not_ge h,
        fun h => not_lt.1 fun h' => h ⟨p, h', rfl⟩⟩
    · rw [hH' y hy]
      exact iff_of_true zero_le_one fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩

/-- A loop of a torus, regular zero level of a smooth function on the sphere, which is not
null-homotopic in the torus but is null-homotopic in the side `0 ≤ H` off a closed set, gives a
thick disc of that side off the closed set with a non-trivial rim. Inside the rim its middle is
the regular zero set of a smooth function. -/
theorem exists_compressing_thickDisc {H : SphereThree → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ y, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) {e : Torus × ℝ → SphereThree}
    (he : IsOpenEmbedding e) (hzero : ∀ y, H y = 0 ↔ y ∈ range fun x => e (x, 0))
    {C : Set SphereThree} (hC : IsClosed C) {γ : C(Circle, Torus)} (hγ : ¬ γ.Nullhomotopic)
    (γX : C(Circle, {y // y ∉ C ∧ 0 ≤ H y})) (hγX : ∀ z, (γX z : SphereThree) = e (γ z, 0))
    (hnull : γX.Nullhomotopic) :
    ∃ (d : ℂ × ℝ → SphereThree) (J : Circle × ℝ → Torus), IsOpenEmbedding d ∧
      (∀ p, d p ∉ C) ∧ (∀ p, d p ∈ (range fun x => e (x, 0)) ↔ ‖p.1‖ = 1) ∧
      (∀ p, 0 ≤ H (d p) ↔ ‖p.1‖ ≤ 1) ∧ IsOpenEmbedding J ∧
      (∀ (z : Circle) (s : ℝ), e (J (z, s), 0) = d ((z : ℂ), s)) ∧
      IsNontrivialSimpleClosedCurve (range fun z => J (z, 0)) ∧
      ∃ (O : Set SphereThree) (G : SphereThree → ℝ), IsOpen O ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧
        (∀ y ∈ O, G y = 0 → (∃ w, y = d (w, 0)) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0) ∧
        ∀ w : ℂ, ‖w‖ < 1 → d (w, 0) ∈ O ∧ G (d (w, 0)) = 0 := by
  classical
  have hm : IsEmbedding fun x : Torus => e (x, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let mid : Torus ≃ₜ range fun x => e (x, 0) := hm.toHomeomorph
  obtain ⟨F₀, hF₀⟩ := exists_disc_extension_of_nullhomotopic hnull
  let F : EuclideanSpace ℝ (Fin 2) → SphereThree := fun p =>
    if hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F₀ ⟨p, hp⟩ else e (γ 1, 0)
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F₀.continuous).congr fun p => ?_
    show (F₀ p : SphereThree) = F p.1
    simp only [F, dif_pos p.2]
  have hFX : MapsTo F (closedBall 0 1) {y | y ∈ Cᶜ ∧ 0 ≤ H y} := fun p hp => by
    simp only [F, dif_pos hp]
    exact (F₀ ⟨p, hp⟩).2
  let R := Complex.orthonormalBasisOneI.repr
  let toC : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun u => ⟨R.symm u, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
  let γS : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ Cᶜ ∧ H y = 0}) :=
    ⟨fun u => ⟨γX (toC u), (γX (toC u)).2.1, (hzero _).2 ⟨γ (toC u), (hγX _).symm⟩⟩,
      (continuous_subtype_val.comp (γX.continuous.comp toC.continuous)).subtype_mk _⟩
  have hγF : ∀ u, (γS u : SphereThree) = F u := fun u => by
    have hu := sphere_subset_closedBall u.2
    have hr : R (toC u : ℂ) = (u : EuclideanSpace ℝ (Fin 2)) := R.apply_symm_apply _
    have h0 := congrArg Subtype.val (hF₀ (toC u) (hr ▸ hu))
    simp only [F, dif_pos hu]
    refine h0.symm.trans ?_
    exact congrArg (fun p => (F₀ p : SphereThree)) (Subtype.ext hr)
  let ρ : C({y // y ∈ Cᶜ ∧ H y = 0}, Torus) :=
    ⟨fun y => mid.symm ⟨y, (hzero _).1 y.2.2⟩, mid.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩
  have hρ : ∀ y, e (ρ y, 0) = y := fun y => congrArg Subtype.val (mid.apply_symm_apply _)
  let fromC : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨R (z : ℂ), mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z))⟩, by fun_prop⟩
  have hρn : ¬ (ρ.comp γS).Nullhomotopic := fun hn => hγ (by
    convert hn.comp_left fromC using 1
    refine ContinuousMap.ext fun z => hm.injective ?_
    show e (γ z, 0) = e (ρ (γS (fromC z)), 0)
    rw [hρ]
    show _ = (γX (toC (fromC z)) : SphereThree)
    rw [show toC (fromC z) = z from Subtype.ext (R.symm_apply_apply _), hγX])
  obtain ⟨d, δ, hd, hdW, hd0, hdV, hδ, hδn, hmid⟩ :=
    exists_thickDisc_regularMiddle hC.isOpen_compl hH.contMDiffOn (fun y _ => hreg y) hF hFX γS hγF
      ρ hρn
  have hmeet : ∀ p, d p ∈ (range fun x => e (x, 0)) ↔ ‖p.1‖ = 1 := fun p =>
    (hzero _).symm.trans (hd0 p)
  obtain ⟨J₀, hJ₀, hJ₀d⟩ := exists_rim_band he
    (hd.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) hmeet
  let c : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hc0 : (c 0 : ℝ) = 0 := by simp [c, orderIsoIooNegOneOne, Set.codRestrict]
  have hcd : IsOpenEmbedding fun p : ℂ × ℝ => d (p.1, (c p.2 : ℝ)) :=
    hd.comp (IsOpenEmbedding.id.prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding))
  refine ⟨fun p => d (p.1, (c p.2 : ℝ)), fun q => J₀ (q.1, c q.2), hcd,
    fun p => hdW (mem_range_self _), fun p => hmeet _, fun p => hdV _,
    hJ₀.comp (IsOpenEmbedding.id.prodMap c.isOpenEmbedding), fun z s => hJ₀d z (c s), ?_, ?_⟩
  · let cz : C(Circle, Torus) := ⟨fun z => J₀ (z, c 0), hJ₀.continuous.comp (by fun_prop)⟩
    refine ⟨cz, (cz.continuous.isClosedEmbedding fun a b hab =>
      congrArg Prod.fst (hJ₀.injective hab)).isEmbedding, rfl, ?_⟩
    rwa [show cz = ρ.comp δ from ContinuousMap.ext fun z => hm.injective (by
      show e (J₀ (z, c 0), 0) = e (ρ (δ z), 0)
      rw [hρ, hδ, hJ₀d, hc0]
      rfl)]
  · simpa only [hc0] using hmid

end Canon

end
