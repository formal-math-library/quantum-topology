/-
The small loop round a puncture and the homeomorphisms that preserve the orientation there.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Surface.PunctureMarking
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The loop round a puncture

A small circle round the puncture `p` generates, as a normal subgroup, the kernel of
`π₁(S ∖ p) → π₁(S)`, so its class generates the kernel of the extension read in `S ∖ p` over the
surface group.  An orientation-preserving diffeomorphism fixing `p` moves a small circle to a
freely homotopic one, so it fixes this class: it fixes `J` in every marking over the surface
group.

## Main results

* `Surface.PunctureMarking.puncturedExtensionAut_loopClass`: a free homotopy fixes the class.
* `Surface.PunctureMarking.punctureKernel_eq_normalClosure`: the boundary of a disc generates.
* `Surface.PunctureMarking.exists_disc_homotopic`: small circles move by free homotopies.
* `Surface.PunctureMarking.congr_puncturedExtensionAut_centre`: `J` is fixed.
-/

open Set Metric Topology Filter FlatConnection
open scoped Manifold ContDiff unitInterval commutatorElement

noncomputable section

namespace Surface.PunctureMarking

/-! ### Free loops in the extension -/

/-- The class at `q` of a free loop, carried along a path from its first point. -/
def loopClass {X : Type*} [TopologicalSpace X] (c : C(Circle, X)) {q : X} (δ : Path (c 1) q) :
    FundamentalGroup.Concat X q :=
  MulOpposite.op
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.circleClass c))

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)}

/-- A loop null-homotopic in `S` is central in the extension. -/
theorem commute_mk_of_mem_punctureKernel {z : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hz : z ∈ punctureKernel p q) (x : FundamentalGroup.Concat ({p}ᶜ : Set S) q) :
    (QuotientGroup.mk z : PuncturedExtension p q) * QuotientGroup.mk x =
      QuotientGroup.mk x * QuotientGroup.mk z := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq]
  rw [show (x * z)⁻¹ * (z * x) = ⁅z⁻¹, x⁻¹⁆ by rw [commutatorElement_def]; group,
    Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (inv_mem hz) (Subgroup.mem_top _)

/-- A homeomorphism that moves a free loop to a freely homotopic one fixes its class in the
extension, if the loop dies in `S`. -/
theorem puncturedExtensionAut_loopClass (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S)
    (hF : ∀ x, (F x : S) = f x) (γ : Path (F q) q) (c : C(Circle, ({p}ᶜ : Set S)))
    (δ : Path (c 1) q) (hc : loopClass c δ ∈ punctureKernel p q)
    (hom : c.Homotopic ((F : C(({p}ᶜ : Set S), ({p}ᶜ : Set S))).comp c)) :
    puncturedExtensionAut F f hF γ (QuotientGroup.mk (loopClass c δ)) =
      QuotientGroup.mk (loopClass c δ) := by
  obtain ⟨H⟩ := hom
  let F' : C(({p}ᶜ : Set S), ({p}ᶜ : Set S)) := F
  let gen : FundamentalGroup Circle 1 := FundamentalGroup.circleClass (ContinuousMap.id Circle)
  set ε : Path (c 1) q := (H.evalAt 1).trans ((δ.map F'.continuous).trans γ) with hε
  have h : (F.mulAutFundamentalGroup γ (loopClass c δ)).unop =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ε (FundamentalGroup.circleClass c) := by
    have h1 : (F.mulAutFundamentalGroup γ (loopClass c δ)).unop =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map F' q (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
            (FundamentalGroup.circleClass c))) := rfl
    have h2 : FundamentalGroup.map F' (c 1) (FundamentalGroup.circleClass c) =
        FundamentalGroup.map (F'.comp c) 1 gen := rfl
    have h3 : FundamentalGroup.circleClass c = FundamentalGroup.map c 1 gen := rfl
    rw [h1, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, h2, hε,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, h3,
      ← FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy H 1 gen]
  have hl : FundamentalGroup.fundamentalGroupMulEquivOfPath ε (FundamentalGroup.circleClass c) =
      MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans ε)))
        (loopClass c δ).unop := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans δ.symm ε]
    exact congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath ε)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ _).symm
  set l : FundamentalGroup.Concat ({p}ᶜ : Set S) q :=
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans ε)))
  have hz : F.mulAutFundamentalGroup γ (loopClass c δ) = l⁻¹ * loopClass c δ * l := by
    refine MulOpposite.unop_injective ?_
    rw [h, hl, MulAut.conj_apply]
    simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, l, MulOpposite.unop_op, mul_assoc]
  change QuotientGroup.mk (F.mulAutFundamentalGroup γ (loopClass c δ)) = _
  rw [hz, QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_assoc,
    commute_mk_of_mem_punctureKernel hc, ← mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel,
    QuotientGroup.mk_one, one_mul]

/-- The boundary circle of a disc about the puncture generates the loops that die in the surface. -/
theorem punctureKernel_eq_normalClosure [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)]
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) : punctureKernel p q = Subgroup.normalClosure {loopClass c δ} := by
  let C₀ : Set S := (D '' ball 0 1)ᶜ
  have hne : ∀ a : C₀, (a : S) ≠ p := fun a e => a.2 ⟨0, mem_ball_self one_pos, h0.trans e.symm⟩
  let ι : C(C₀, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι' : C(C₀, ({p}ᶜ : Set S)) := ⟨fun a => ⟨a, hne a⟩, ι.continuous.subtype_mk _⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal
  have hrange : range ι = C₀ := Subtype.range_coe
  have : PathConnectedSpace C₀ := by
    have hD' := PunctureGroup.isOpenEmbedding_halfDisc hD
    have h0' : PunctureGroup.halfDisc D 0 = p := by simp [PunctureGroup.halfDisc, h0]
    have hmem : ∀ y : ({p}ᶜ : Set S), discPush (PunctureGroup.halfDisc D) 1 (y : S) ∈ C₀ := by
      intro y h
      rw [← PunctureGroup.halfDisc_image_ball] at h
      exact PunctureGroup.discPush_one_mem hD'.injective (fun e => y.2 (e.trans h0')) h
    refine Function.Surjective.pathConnectedSpace (f := fun y => (⟨_, hmem y⟩ : C₀))
      (fun a => ⟨⟨a, hne a⟩, Subtype.ext (discPush_of_notMem_image_ball hD'.injective ?_ 1)⟩) ?_
    · rw [PunctureGroup.halfDisc_image_ball]
      exact a.2
    · refine (Continuous.subtype_mk ?_ _)
      exact (PunctureGroup.continuousOn_discPush_compl_centre hD').comp_continuous
        (f := fun y : ({p}ᶜ : Set S) => ((1 : ℝ), (y : S))) (by fun_prop)
        fun y e => y.2 (e.trans h0')
  have hmem : ∀ z, D (circlePlane z) ∈ C₀ := by
    rintro z ⟨v, hv, hvz⟩
    rw [hD.injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let c₀ : C(Circle, C₀) := ⟨fun z => ⟨D (circlePlane z), hmem z⟩,
    (hD.continuous.comp continuous_circlePlane).subtype_mk _⟩
  obtain rfl : c = ι'.comp c₀ := ContinuousMap.ext fun z => Subtype.ext (hc z)
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc D hD ι hι hrange c₀ (fun _ => rfl)
    (FundamentalGroup.circleLoop c₀) fun _ => rfl
  subst h0
  have hbij : Function.Bijective (FundamentalGroup.map ι' (c₀ 1)) :=
    PunctureGroup.bijective_map_compl_disc hD ι' hι hrange (c₀ 1)
  set lp : FundamentalGroup C₀ (c₀ 1) := FundamentalGroup.circleClass c₀ with hlp
  have hkerι : (FundamentalGroup.map ι (c₀ 1)).ker ≤ Subgroup.normalClosure {lp} := by
    obtain ⟨Ψ, hΨ, -⟩ := hfill (QuotientGroup.mk' (Subgroup.normalClosure {lp}))
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
    intro y hy
    rw [← QuotientGroup.eq_one_iff]
    have h := DFunLike.congr_fun hΨ y
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hy] at h
    exact h.symm.trans (map_one Ψ)
  have hincl : ∀ y₀, (MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map ι' (c₀ 1) y₀)) ∈ punctureKernel (D 0) q ↔
      FundamentalGroup.map ι (c₀ 1) y₀ = 1) := fun y₀ => by
    rw [mem_punctureKernel, concatMap_rfl, MulOpposite.op_eq_one_iff, MulOpposite.unop_op,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath, MulEquiv.map_eq_one_iff]
    exact Eq.congr_left (FundamentalGroup.map_comp_apply (inclusion (D 0)) ι' (c₀ 1) y₀).symm
  let Φ : FundamentalGroup C₀ (c₀ 1) →* FundamentalGroup.Concat ({D 0}ᶜ : Set S) q :=
    MonoidHom.mk' (fun y₀ => (MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map ι' (c₀ 1) y₀)))⁻¹) fun a b => by
        rw [map_mul, map_mul, MulOpposite.op_mul, mul_inv_rev]
  have hΦlp : Φ lp = (loopClass (ι'.comp c₀) δ)⁻¹ := rfl
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨x, hx⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).surjective y.unop
    obtain ⟨y₀, rfl⟩ := hbij.2 x
    obtain rfl : MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map ι' (c₀ 1) y₀)) = y := by rw [hx, MulOpposite.op_unop]
    have h : y₀ ∈ (Subgroup.normalClosure {loopClass (ι'.comp c₀) δ}).comap Φ := by
      refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
        (hkerι (MonoidHom.mem_ker.2 ((hincl y₀).1 hy)))
      rw [SetLike.mem_coe, Subgroup.mem_comap, hΦlp]
      exact inv_mem (Subgroup.subset_normalClosure rfl)
    rw [Subgroup.mem_comap] at h
    exact inv_mem_iff.1 h
  · refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
    exact (hincl lp).2 hkill

/-! ### Small circles under a derivative of positive determinant -/

/-- Near a fixed point at which the derivative has positive determinant a map moves every small
circle about the point by a free homotopy avoiding the point. -/
theorem exists_radius_homotopy {a : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hφ : HasFDerivAt φ A a)
    (ha : φ a = a) (hA : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)) {R : ℝ}
    (hR : 0 < R) (hφc : ContinuousOn φ (ball a R)) :
    ∃ r > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ c₀ c₁ : C(Circle, (ball a R \ {a} : Set (EuclideanSpace ℝ (Fin 2)))),
        c₀.Homotopic c₁ ∧ (∀ z, (c₀ z : EuclideanSpace ℝ (Fin 2)) = a + ρ • circlePlane z) ∧
          ∀ z, (c₁ z : EuclideanSpace ℝ (Fin 2)) = φ (a + ρ • circlePlane z) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    with hMdef
  have hMA : ∀ v, Matrix.toEuclideanLin M v = A v := fun v =>
    LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v
  have hMdet : M ∈ Matrix.DetPos (Fin 2) := by
    have h : LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
      rw [show Matrix.toEuclideanLin M = Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2))
        (PiLp.basisFun 2 ℝ (Fin 2)) M from
          LinearEquiv.congr_fun (Matrix.toLpLin_eq_toLin 2 2) M, LinearMap.det_toLin]
    rw [hMdef, LinearEquiv.apply_symm_apply] at h
    change 0 < M.det
    rw [hMdef, ← h]
    exact hA
  obtain ⟨P, hP⟩ := (Matrix.joinedIn_detPos_one hMdet).symm
  let G : I × Circle → EuclideanSpace ℝ (Fin 2) := fun tz =>
    Matrix.toEuclideanLin (P tz.1) (circlePlane tz.2)
  have hGc : Continuous G := by
    have hc := continuous_circlePlane
    simp only [G, Matrix.toLpLin_apply]
    fun_prop
  have hG0 : ∀ tz, G tz ≠ 0 := fun tz h => by
    have h' : Matrix.mulVec (P tz.1) (circlePlane tz.2).ofLp = 0 := by
      simpa [G, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h
    have h'' := Matrix.eq_zero_of_mulVec_eq_zero (ne_of_gt (hP tz.1)) h'
    have := norm_circlePlane tz.2
    rw [(WithLp.ofLp_eq_zero 2).1 h'', norm_zero] at this
    exact zero_ne_one this
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
  have hAc : Continuous fun z => ‖A (circlePlane z)‖ :=
    (A.continuous.comp continuous_circlePlane).norm
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hAc.continuousOn
  have hA1 : ∀ z, G (1, z) = A (circlePlane z) := fun z => by simp [G, hMA]
  set k := ‖A (circlePlane z₀)‖ with hk
  have hkpos : 0 < k := norm_pos_iff.2 (by rw [← hA1]; exact hG0 _)
  have hkB : k ≤ B := by rw [hk, ← hA1]; exact hB _ (mem_univ _)
  have hev := hφ.isLittleO.def (half_pos hkpos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hev⟩ := hev
  refine ⟨(min (η / 2) (min (R / (2 * (B + k + 1))) (R / 2)) : ℝ),
    lt_min (half_pos hη) (lt_min (div_pos hR (by linarith)) (half_pos hR)), fun ρ hρ hρr => ?_⟩
  have hρη : ρ < η := lt_of_le_of_lt (hρr.trans (min_le_left _ _)) (half_lt_self hη)
  have hρR : ρ < R := lt_of_le_of_lt (hρr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (half_lt_self hR)
  have hρB : ρ * (B + k + 1) < R := by
    have h := hρr.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at h
    nlinarith
  set d : Circle → EuclideanSpace ℝ (Fin 2) :=
    fun z => φ (a + ρ • circlePlane z) - a - ρ • A (circlePlane z) with hd
  have hnorm : ∀ z, ‖ρ • circlePlane z‖ = ρ := fun z => by
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg hρ.le]
  have hdle : ∀ z, ‖d z‖ ≤ k / 2 * ρ := fun z => by
    have h := hev (y := a + ρ • circlePlane z) (by rw [dist_eq_norm, add_sub_cancel_left, hnorm]; exact hρη)
    simp only [ha, add_sub_cancel_left, map_smul, hnorm] at h
    exact h
  have hmem₁ : ∀ tz, a + ρ • G tz ∈ ball a R \ {a} := fun tz => by
    refine ⟨?_, fun e => ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith [hB tz (mem_univ _)]
    · rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at e
      exact hG0 tz (e.resolve_left hρ.ne')
  have hmem₂ : ∀ tz : I × Circle,
      a + ρ • A (circlePlane tz.2) + (tz.1 : ℝ) • d tz.2 ∈ ball a R \ {a} := fun tz => by
    have hs : ‖(tz.1 : ℝ) • d tz.2‖ ≤ k / 2 * ρ := by
      rw [norm_smul, Real.norm_of_nonneg tz.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) tz.1.2.2).trans (hdle _)
    have hl : k ≤ ‖A (circlePlane tz.2)‖ := hz₀ (mem_univ _)
    refine ⟨?_, fun e => ?_⟩
    · rw [mem_ball_iff_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg hρ.le, ← hA1]
      nlinarith [hB (1, tz.2) (mem_univ _)]
    · rw [mem_singleton_iff, add_assoc, add_eq_left, add_eq_zero_iff_eq_neg] at e
      have := congrArg norm e
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hρ.le] at this
      nlinarith
  have hcirc : Continuous fun z => a + ρ • circlePlane z :=
    continuous_const.add (continuous_circlePlane.const_smul ρ)
  have hball : ∀ z, a + ρ • circlePlane z ∈ ball a R := fun z => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hnorm]; exact hρR
  have hdc : Continuous d :=
    ((hφc.comp_continuous hcirc hball).sub continuous_const).sub
      ((A.continuous.comp continuous_circlePlane).const_smul ρ)
  have hm₂ : Continuous fun tz : I × Circle =>
      a + ρ • A (circlePlane tz.2) + (tz.1 : ℝ) • d tz.2 :=
    (continuous_const.add ((A.continuous.comp (continuous_circlePlane.comp
      continuous_snd)).const_smul ρ)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hdc.comp continuous_snd))
  let Φ₁ : C(I × Circle, (ball a R \ {a} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨fun tz => ⟨_, hmem₁ tz⟩, (continuous_const.add (hGc.const_smul ρ)).subtype_mk _⟩
  let Φ₂ : C(I × Circle, (ball a R \ {a} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨fun tz => ⟨_, hmem₂ tz⟩, hm₂.subtype_mk _⟩
  let c₀ := Φ₁.comp ((ContinuousMap.const Circle (0 : I)).prodMk (ContinuousMap.id _))
  let c₁ := Φ₂.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id _))
  let cm := Φ₁.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id _))
  have h12 : ∀ z, Φ₂ (0, z) = cm z := fun z => Subtype.ext <| by simp [Φ₂, cm, Φ₁, hA1]
  refine ⟨c₀, c₁, ?_, fun z => ?_, fun z => ?_⟩
  · refine ContinuousMap.Homotopic.trans (g := cm) ⟨⟨Φ₁, fun _ => rfl, fun _ => rfl⟩⟩
      ⟨⟨Φ₂, h12, fun _ => rfl⟩⟩
  · change a + ρ • G (0, z) = _
    simp only [G, P.source, Matrix.toLpLin_apply, Matrix.one_mulVec]
  · change a + ρ • A (circlePlane z) + ((1 : I) : ℝ) • d z = _
    simp [hd]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- An orientation-preserving diffeomorphism fixing the puncture moves the boundary circle of
some disc about it by a free homotopy in the punctured surface. -/
theorem exists_disc_homotopic (o : Manifold.Orientation (𝓡 2) S) {f : S ≃ₜ S}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (ho : o.PreservesAt o f p) (hfp : f p = p)
    (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (hF : ∀ x, (F x : S) = f x) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))),
      IsOpenEmbedding D ∧ D 0 = p ∧ (∀ z, (c z : S) = D (circlePlane z)) ∧
        c.Homotopic ((F : C(({p}ᶜ : Set S), ({p}ᶜ : Set S))).comp c) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) p with he
  set a := e p with hea
  have hpe : p ∈ e.source := mem_chart_source _ p
  obtain ⟨A, hAv, hAo⟩ := ho
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hor : ∀ x, x = p → o.toFun x = (o.toFun p :
      Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) := by rintro x rfl; rfl
  have hm := ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, hfp, modelWithCornersSelf_coe, range_id] at hm
  set D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f p
    with hD'
  have hφ : HasFDerivAt (fun v => e (f (e.symm v))) D' a := hasFDerivWithinAt_univ.1 (by exact hm)
  have hdet : 0 < LinearMap.det
      (D' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    have h : (D' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ext fun v => (hAv v).symm
    rw [h]
    exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A' A'.finrank_eq _).1
      (hAo.trans (hor _ hfp))
  have hfix : e (f (e.symm a)) = a := by rw [hea, e.left_inv hpe, hfp]
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' (f ⁻¹' e.source)) :=
    e.isOpen_inter_preimage_symm (e.open_source.preimage f.continuous)
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU a ⟨e.map_source hpe, by
    rw [mem_preimage, mem_preimage, hea, e.left_inv hpe, hfp]; exact hpe⟩
  have hφc : ContinuousOn (fun v => e (f (e.symm v))) (ball a R) :=
    e.continuousOn.comp (f.continuous.comp_continuousOn
      (e.continuousOn_symm.mono fun v hv => (hRU hv).1)) fun v hv => (hRU hv).2
  obtain ⟨r, hr, hsmall⟩ := exists_radius_homotopy hφ hfix hdet hR hφc
  set s := min r R
  have hs : 0 < s := lt_min hr hR
  let T := (OpenPartialHomeomorph.univBall a s).trans e.symm
  have hTs : T.source = univ := by
    refine eq_univ_of_forall fun v => ⟨by simp, ?_⟩
    have h := (OpenPartialHomeomorph.univBall a s).map_source (x := v) (by simp)
    rw [OpenPartialHomeomorph.univBall_target a hs] at h
    exact (hRU (ball_subset_ball (min_le_right _ _) h)).1
  set ρ := s * (√(1 + (1 : ℝ) ^ 2))⁻¹ with hρ
  have hρpos : 0 < ρ := by positivity
  have hρr : ρ ≤ r := (mul_le_of_le_one_right hs.le (inv_le_one_of_one_le₀
    (Real.one_le_sqrt.2 (by norm_num)))).trans (min_le_left _ _)
  have hT : ∀ z, T (circlePlane z) = e.symm (a + ρ • circlePlane z) := fun z => by
    simp only [T, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    congr 1
    rw [OpenPartialHomeomorph.univBall, dif_pos hs]
    simp [norm_circlePlane, hρ, smul_smul, add_comm, OpenPartialHomeomorph.univUnitBall]
  obtain ⟨c₀, c₁, hom, h₀, h₁⟩ := hsmall ρ hρpos hρr
  have hne : ∀ w : (ball a R \ {a} : Set (EuclideanSpace ℝ (Fin 2))),
      e.symm w ∈ ({p}ᶜ : Set S) := fun w h => w.2.2 (by
    have := e.right_inv (hRU w.2.1).1
    rw [mem_singleton_iff.1 h] at this
    exact this.symm)
  let j : C((ball a R \ {a} : Set (EuclideanSpace ℝ (Fin 2))), ({p}ᶜ : Set S)) :=
    ⟨fun w => ⟨e.symm w, hne w⟩, ((e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun w => (hRU w.2.1).1)).subtype_mk _⟩
  refine ⟨T, j.comp c₀, T.isOpenEmbedding hTs, ?_, fun z => ?_, ?_⟩
  · simp [T, hea, e.left_inv hpe]
  · rw [hT]
    exact congrArg e.symm (h₀ z)
  · have h : (F : C(({p}ᶜ : Set S), ({p}ᶜ : Set S))).comp (j.comp c₀) = j.comp c₁ :=
      ContinuousMap.ext fun z => Subtype.ext <| by
        change (F (j (c₀ z)) : S) = e.symm (c₁ z)
        rw [hF, h₁]
        change f (e.symm (c₀ z)) = _
        rw [h₀]
        refine (e.left_inv ?_).symm
        have := (hRU ((c₀ z).2.1)).2
        rwa [h₀] at this
    rw [h]
    exact (ContinuousMap.Homotopic.refl j).comp hom

/-- An orientation-preserving diffeomorphism fixing the puncture fixes `J` in every marking over
the surface group. -/
theorem congr_puncturedExtensionAut_centre {g : ℕ} [T2Space S]
    [PathConnectedSpace ({p}ᶜ : Set S)]
    {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
    {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) (o : Manifold.Orientation (𝓡 2) S) {f : S ≃ₜ S}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (ho : o.PreservesAt o f p) (hfp : f p = p)
    (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (hF : ∀ x, (F x : S) = f x) (γ : Path (F q) q) :
    MulAut.congr μ (puncturedExtensionAut F f hF γ) (SurfaceGroupExtension.centre g) =
      SurfaceGroupExtension.centre g := by
  obtain ⟨D, c, hD, h0, hc, hom⟩ := exists_disc_homotopic o hf ho hfp F hF
  let δ := PathConnectedSpace.somePath (c 1) q
  have hK := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hz : loopClass c δ ∈ punctureKernel p q := hK ▸ Subgroup.subset_normalClosure rfl
  set z : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ) with hzd
  have : (Subgroup.zpowers z).Normal := ⟨fun n hn x => by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    induction x using QuotientGroup.induction_on with
    | _ x =>
      have h : Commute z (QuotientGroup.mk x) := commute_mk_of_mem_punctureKernel hz x
      rw [← (h.zpow_left i).eq, mul_inv_cancel_right]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) i⟩
  obtain ⟨w, hw⟩ := μ.surjective (SurfaceGroupExtension.centre g)
  induction w using QuotientGroup.induction_on with
  | _ y =>
    have hy : y ∈ punctureKernel p q := by
      rw [mem_punctureKernel]
      refine m.map_eq_one_iff.1 ((hl y).symm.trans ?_)
      rw [hw]
      simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
    rw [hK] at hy
    have hy' : y ∈ (Subgroup.zpowers z).comap (QuotientGroup.mk' _) :=
      Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers z).comap (QuotientGroup.mk' _))
        (singleton_subset_iff.2 (Subgroup.mem_zpowers z)) hy
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hy'
    have hcongr : ∀ x, MulAut.congr μ (puncturedExtensionAut F f hF γ) (μ x) =
        μ (puncturedExtensionAut F f hF γ x) := fun x => by
      simp only [MulAut.congr]
      exact congrArg μ (congrArg _ (μ.symm_apply_apply x))
    rw [← hw, hcongr]
    refine congrArg μ ?_
    change puncturedExtensionAut F f hF γ (QuotientGroup.mk' _ y) = QuotientGroup.mk' _ y
    rw [← hi, map_zpow, hzd, puncturedExtensionAut_loopClass F f hF γ c δ hz hom]

end Surface.PunctureMarking
