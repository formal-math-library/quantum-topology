/-
The meridian of the branch plane of a completion.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.FlatTubes
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.PlaneBranching
import Canon.Lemmas.SingularHomology.CirclePower

/-!
# The meridian upstairs

Over a tube of the plane a totally branched completion is the root chart.  So a circle around
the plane upstairs dies in the completion and goes `n` times around the plane downstairs, where
small circles generate the first homology of the complement.

## Main results

* `FarTopology.CG.exists_branchMeridian`: a dying class of degree `n`.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology CassonGordon TopManifold
open SingularHomology

noncomputable section

namespace FarTopology.CG

variable {Q : Type} [TopologicalSpace Q] {D : Set Q}

/-- **The meridian upstairs.** -/
theorem exists_branchMeridian (hQb : IsOpen (boundary 4 Q)ᶜ) {f : ℝ × ℝ → ↥(boundary 4 Q)ᶜ}
    (hf : IsClosedEmbedding f) (hfr : range f = Subtype.val ⁻¹' D)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(boundary 4 Q)ᶜ))] {E : Type} [TopologicalSpace E] {π : E → ↥Dᶜ} {τ : E ≃ₜ E}
    (hb : IsTotallyBranched π τ) (hπ : IsCoveringMap π) {n : ℕ} (hn : 0 < n)
    (hcard : ∀ y, Nat.card (π ⁻¹' {y}) = n)
    (hbd : ∀ v : Completion π, Completion.proj v ∉ boundary 4 Q → v ∉ boundary 4 (Completion π))
    {f' : ℝ × ℝ → ↥(boundary 4 (Completion π))ᶜ}
    (hfr' : range f' = Subtype.val ⁻¹' (Completion.proj ⁻¹' D)) {E₀ : Type} [TopologicalSpace E₀]
    {π₀ : C(E₀, ↥(range f)ᶜ)} (h : E₀ ≃ₜ ↥(range f')ᶜ)
    (hproj : ∀ a, Completion.proj (h a).1.1 = (π₀ a).1.1)
    (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range f)ᶜ) →+ ℤ) (hd : Function.Surjective d) :
    ∃ m : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E₀),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((complIncl f').comp (h : C(E₀, ↥(range f')ᶜ))))).hom m = 0 ∧
      (d ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom π₀)).hom m)).natAbs = n := by
  let M := ModuleCat.of ℤ ℤ
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M
  obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat (0 : ℝ × ℝ)
  -- the tube
  have : ContractibleSpace ↥(ball (0 : ℝ × ℝ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  have : LocallyPathConnectedSpace ↥(ball (0 : ℝ × ℝ) r) := isOpen_ball.locallyPathConnectedSpace
  have hnorm : ∀ v : ℂ, v ∈ ball (0 : ℂ) r →
      complexPlane v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
    fun v hv => by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 hv
  let inc : ↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : ℂ) r) → ↥e.source := fun y =>
    ⟨((y.1 : ℝ × ℝ), complexPlane y.2), hsub ⟨y.1.2, hnorm _ y.2.2⟩⟩
  have hinc : IsOpenEmbedding inc := IsOpenEmbedding.of_comp inc
    e.open_source.isOpenEmbedding_subtypeVal
    (((Homeomorph.refl (ℝ × ℝ)).prodCongr complexPlane.toHomeomorph).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal))
  let ι : ↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : ℂ) r) → Q := fun y =>
    ((e (inc y) : ↥(boundary 4 Q)ᶜ) : Q)
  have hι : IsOpenEmbedding ι :=
    hQb.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding_restrict.comp hinc)
  have hιD : ∀ y, ι y ∈ D ↔ (y.2 : ℂ) = 0 := fun y => by
    rw [show ι y ∈ D ↔ e (inc y) ∈ range f from (Set.ext_iff.1 hfr _).symm, (he _ (inc y).2).1]
    exact map_eq_zero_iff complexPlane complexPlane.injective
  obtain ⟨hpc, ⟨e₁⟩, -⟩ := FoxMilnor.punctured_product_homology ↥(ball (0 : ℝ × ℝ) r) hr
  let θ := puncturedTubeHomeomorph he hsub
  let jP : C(↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}), ↥Dᶜ) :=
    ⟨fun y => ⟨(θ y).1.1, fun hD => (θ y).2.2 (hfr.superset hD)⟩, by fun_prop⟩
  have hconn : IsPathConnected (π ⁻¹' (Subtype.val ⁻¹' range ι)) := by
    obtain ⟨a, ha⟩ := hb.2.2 _ ((hιD (⟨0, mem_ball_self hr⟩, ⟨0, mem_ball_self hr⟩)).2 rfl)
      (range ι) (hι.isOpen_range.mem_nhds (mem_range_self _))
    refine hb.isPathConnected_preimage hπ ?_ ha
    convert isPathConnected_range jP.continuous using 1
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hv : (y.2 : ℂ) ≠ 0 := fun h0 => x.2 (hy ▸ (hιD y).2 h0)
      exact ⟨(y.1, ⟨complexPlane y.2, hnorm _ y.2.2,
        fun h0 => hv ((map_eq_zero_iff complexPlane complexPlane.injective).1 h0)⟩), Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(y.1, ⟨complexPlane.symm y.2.1, ?_⟩), ?_⟩
      · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
        exact mem_ball_zero_iff.1 y.2.2.1
      · show ((e ((y.1 : ℝ × ℝ), complexPlane (complexPlane.symm y.2.1)) : ↥(boundary 4 Q)ᶜ) : Q) =
          ((e ((y.1 : ℝ × ℝ), y.2.1) : ↥(boundary 4 Q)ᶜ) : Q)
        rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨g, hg, hgp, -⟩ := exists_completionChart hπ hn hcard hr hι hιD hconn
  -- a small disc upstairs
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ^ n < r := by
    refine ⟨min 1 r / 2, by positivity, by linarith [min_le_left 1 r], ?_⟩
    exact (pow_le_of_le_one (by positivity) (by linarith [min_le_left 1 r]) hn.ne').trans_lt
      (by linarith [min_le_right 1 r])
  have hroot : ∀ w : ↥(closedBall (0 : ℂ) 1), (ρ : ℂ) * w ∈ rootDisc r n := fun w => by
    show ((ρ : ℂ) * w) ^ n ∈ ball 0 r
    rw [mem_ball_zero_iff, norm_pow, norm_mul, Complex.norm_of_nonneg hρ.le]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 w.2)) n).trans_lt hρr
  let a₀ : ↥(ball (0 : ℝ × ℝ) r) := ⟨0, mem_ball_self hr⟩
  let Δ : C(↥(closedBall (0 : ℂ) 1), ↥(boundary 4 (Completion π))ᶜ) :=
    ⟨fun w => ⟨g (a₀, ⟨_, hroot w⟩), hbd _ (by rw [hgp]; exact (e _).2)⟩,
      (hg.continuous.comp (continuous_const.prodMk
        ((continuous_const.mul continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
  let bd : C(Circle, ↥(closedBall (0 : ℂ) 1)) :=
    ⟨fun u => ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, by fun_prop⟩
  let Γ : C(Circle, ↥(range f')ᶜ) := ⟨fun u => ⟨Δ (bd u), fun hu => by
    have h1 : Completion.proj (g (a₀, ⟨_, hroot (bd u)⟩)) ∈ D := hfr'.subset hu
    rw [hgp, hιD, snd_rootPoint_eq_zero_iff hn] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero u) h1⟩,
    (Δ.continuous.comp bd.continuous).subtype_mk _⟩
  -- the small circle downstairs
  have hsmall : ∀ u : Circle, complexPlane (((ρ ^ n : ℝ) : ℂ) * (u : ℂ)) ∈
      ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0} := fun u => by
    refine ⟨hnorm _ ?_, fun h0 => ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by positivity), Circle.norm_coe,
        mul_one]
      exact hρr
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (pow_ne_zero n hρ.ne')) (Circle.coe_ne_zero u)
        ((map_eq_zero_iff complexPlane complexPlane.injective).1 h0)
  let c₀ : C(Circle, ↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) :=
    ⟨fun u => (a₀, ⟨_, hsmall u⟩), continuous_const.prodMk ((complexPlane.continuous.comp
      (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩
  have hnrm : ∀ y : ↥(ball (0 : ℝ × ℝ) r) ×
      ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}),
      (‖(y.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹ : ℝ) •
        complexPlane.symm (y.2 : EuclideanSpace ℝ (Fin 2)) ∈ Submonoid.unitSphere ℂ := fun y => by
    have h0 : (y.2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := y.2.2.2
    simp [Submonoid.unitSphere, h0]
  let nrm : C(↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}), Circle) :=
    ⟨fun y => ⟨_, hnrm y⟩,
      (((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun y =>
        norm_ne_zero_iff.2 y.2.2.2).smul (complexPlane.symm.continuous.comp
          (continuous_subtype_val.comp continuous_snd))).subtype_mk hnrm⟩
  have hret : nrm.comp c₀ = ContinuousMap.id Circle := ContinuousMap.ext fun u => Circle.ext (by
    show (‖complexPlane (((ρ ^ n : ℝ) : ℂ) * (u : ℂ))‖⁻¹ : ℝ) •
      complexPlane.symm (complexPlane (((ρ ^ n : ℝ) : ℂ) * (u : ℂ))) = _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply, norm_mul,
      Complex.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero n hρ.ne'),
      Complex.ofReal_one, one_mul]
    rfl)
  let φM : ↑M ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  let ch := Hurewicz.circleHomologyOneEquiv φM
  let g₁ := ch.symm 1
  have hgen : ∀ a, a = ch a • g₁ := fun a => ch.injective (by
    rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  have hm₀ : IsUnit (e₁ ((F.map (TopCat.ofHom c₀)).hom g₁)) := by
    refine IsUnit.of_mul_eq_one (ch ((F.map (TopCat.ofHom nrm)).hom (e₁.symm 1))) ?_
    rw [← smul_eq_mul, ← map_zsmul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one,
      e₁.symm_apply_apply]
    have h1 := congrArg (fun q => (F.map (TopCat.ofHom q)).hom g₁) hret
    simp only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply] at h1
    rw [h1, show TopCat.ofHom (ContinuousMap.id Circle) = 𝟙 _ from rfl, F.map_id]
    exact ch.apply_symm_apply 1
  have hc₀ : Function.Surjective (F.map (TopCat.ofHom c₀)).hom := fun x => by
    refine ⟨(e₁ ((F.map (TopCat.ofHom c₀)).hom g₁) * e₁ x) • g₁, e₁.injective ?_⟩
    rw [map_zsmul, map_zsmul, smul_eq_mul, mul_right_comm, Int.isUnit_mul_self hm₀, one_mul]
  let ι₁ : C(↥(e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r) \ range f), ↥(range f)ᶜ) :=
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hι₁ : Function.Surjective (F.map (TopCat.ofHom ι₁)).hom :=
    surjective_homology_puncturedTube hf hflat he hr hsub
  let θc : C(↥(ball (0 : ℝ × ℝ) r) × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}),
    ↥(e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r) \ range f)) := θ
  have hθ : Function.Surjective (F.map (TopCat.ofHom θc)).hom :=
    (singularHomologyLinearEquivOfHomeomorph M 1 θ).surjective
  let c := ι₁.comp (θc.comp c₀)
  have hc : Function.Surjective (F.map (TopCat.ofHom c)).hom := by
    simp only [c, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact (hι₁.comp hθ).comp hc₀
  have hv : (d ((F.map (TopCat.ofHom c)).hom g₁)).natAbs = 1 := by
    obtain ⟨x, hx⟩ := hd 1
    obtain ⟨a, rfl⟩ := hc x
    rw [hgen a, map_zsmul, map_zsmul, smul_eq_mul] at hx
    exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hx))
  -- the class
  let hs : C(↥(range f')ᶜ, E₀) := h.symm
  refine ⟨(F.map (TopCat.ofHom (hs.comp Γ))).hom g₁, ?_, ?_⟩
  · have hfac : ((complIncl f').comp (h : C(E₀, ↥(range f')ᶜ))).comp (hs.comp Γ) =
        Δ.comp bd := ContinuousMap.ext fun u => congrArg Subtype.val (h.apply_symm_apply (Γ u))
    refine (ConcreteCategory.congr_hom (F.map_comp (TopCat.ofHom (hs.comp Γ))
      (TopCat.ofHom ((complIncl f').comp (h : C(E₀, ↥(range f')ᶜ))))).symm g₁).trans ?_
    rw [← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, F.map_comp]
    have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : Subsingleton (F.obj (TopCat.of ↥(closedBall (0 : ℂ) 1))) :=
      ModuleCat.subsingleton_of_isZero
        ((isAcyclic_of_contractibleSpace M (closedBall (0 : ℂ) 1)).2 1 one_ne_zero)
    show (F.map (TopCat.ofHom Δ)).hom ((F.map (TopCat.ofHom bd)).hom g₁) = 0
    rw [Subsingleton.elim ((F.map (TopCat.ofHom bd)).hom g₁) 0, map_zero]
  · have hfac : π₀.comp (hs.comp Γ) =
        c.comp ⟨fun u : Circle => u ^ (n : ℤ), continuous_zpow n⟩ := ContinuousMap.ext fun u => by
      refine Subtype.ext (Subtype.ext ((hproj _).symm.trans ?_))
      rw [ContinuousMap.comp_apply, show h (hs (Γ u)) = Γ u from h.apply_symm_apply _]
      show Completion.proj (g (a₀, ⟨_, hroot (bd u)⟩)) = _
      rw [hgp]
      refine congrArg (fun w => ((e ((0 : ℝ × ℝ), complexPlane w) : ↥(boundary 4 Q)ᶜ) : Q)) ?_
      show ((ρ : ℂ) * (u : ℂ)) ^ n = ((ρ ^ n : ℝ) : ℂ) * ((u ^ (n : ℤ) : Circle) : ℂ)
      rw [mul_pow, zpow_natCast, Circle.coe_pow, Complex.ofReal_pow]
    have h1 := congrArg (fun q => (F.map (TopCat.ofHom q)).hom g₁) hfac
    simp only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply] at h1
    show (d ((F.map (TopCat.ofHom π₀)).hom ((F.map (TopCat.ofHom (hs.comp Γ))).hom
      g₁))).natAbs = n
    simp only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h1, Hurewicz.circle_zpow_map φM n g₁]
    simp only [map_zsmul, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hv, mul_one]

end FarTopology.CG
