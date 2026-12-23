/-
Forms with logarithmic corners on configurations of boundary points alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BoundaryShape
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Gluing

/-!
# The closed end of integrating out the bulk points

When no bulk point is left, a form with logarithmic corners in every patch is a form on
configurations of the closed boundary which extends to the compactified configurations up to
logarithms: near each limit of configurations the shapes in a patch are smooth in positions and
normalised clusters, and so are the coordinates of a model tree read from them, while the
logarithms of the relative scales are differences of those of the scales plus smooth functions.

## Main results

* `QuantisationTheory.BVBFV.exists_cornerExpansion_boundary`: the expansion near a limit.
* `QuantisationTheory.BVBFV.isLogForm_of_isBulkLogForm`: the closed end.
-/

open Set Filter Function
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m q D : ℕ} {Q : PolarisedManifold n}

/-- A velocity of boundary points read in a patch and carried back is itself. -/
theorem tangentMapN_fderiv_reading {ε : Q.N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (C : Patch Q)
    {G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)} (hG : ContDiff ℝ ∞ G) {O : Set Q.N}
    (hO : IsOpen O) (hGC : ∀ y ∈ O, horizontalLift n (G (ε y)) ∈ C.domain ∧ C.toN (G (ε y)) = y)
    {y : Q.N} (hy : y ∈ O) (w : EuclideanSpace ℝ (Fin n)) :
    C.tangentMapN (G (ε y))
        (fderiv ℝ (G ∘ ε ∘ (extChartAt (𝓡 n) y).symm) (extChartAt (𝓡 n) y y) w) = w := by
  set a := extChartAt (𝓡 n) y y with ha
  set g := G ∘ ε ∘ (extChartAt (𝓡 n) y).symm with hg
  have hga : g a = G (ε y) := by simp [g, a]
  have hev : C.toN ∘ g =ᶠ[𝓝 a] (extChartAt (𝓡 n) y).symm := by
    have hsymm : ContinuousAt (extChartAt (𝓡 n) y).symm a := continuousAt_extChartAt_symm y
    have hmem : ∀ᶠ z in 𝓝 a, (extChartAt (𝓡 n) y).symm z ∈ O :=
      hsymm.eventually (hO.mem_nhds (by rw [ha, extChartAt_to_inv]; exact hy))
    filter_upwards [hmem] with z hz
    exact (hGC _ hz).2
  have hgd : DifferentiableAt ℝ g a :=
    (hG.differentiable (by simp) _).comp a
      (((contMDiffOn_iff_contDiffOn.1 (hε.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
        ).contDiffAt ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
          ).differentiableAt (by simp))
  have hN : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) C.toN (g a) :=
    (C.contMDiffAt_toN _ (by rw [hga]; exact (hGC y hy).1)).mdifferentiableAt (by simp)
  have hsrc : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := mem_chart_source _ y
  have hd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hsrc
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have h1 := mfderiv_comp a hN hgd.mdifferentiableAt
  rw [hev.mfderiv_eq, hd, mfderiv_eq_fderiv, hga] at h1
  exact (congrArg (fun T => T w) h1).symm.trans
    (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source y))

/-- The product of powers of the logarithms of all scales, through the monomial. -/
theorem prod_log_clusterScale (x : Fin m → EuclideanSpace ℝ (Fin D)) (p : Finset (Fin m) → ℕ) :
    ∏ S, Real.log (clusterScale x S) ^ p S =
      (∏ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ¬2 ≤ S.card), (0 : ℝ) ^ p S) *
        logarithmicMonomial x p := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun S : Finset (Fin m) => 2 ≤ S.card), mul_comm, logarithmicMonomial]
  congr 1
  refine Finset.prod_congr rfl fun S hS => ?_
  rw [clusterScale_eq_norm, clusterCLM_eq_zero_of_card_le_one
    (by have := (Finset.mem_filter.1 hS).2; omega)]
  simp

variable {γ : (Fin 0 → Q.M) → (Fin m → Q.N) → ConfigurationVector n 0 m [⋀^Fin q]→L[ℝ] ℝ}

/-- **Velocities read in the patch and in tree coordinates**: the derivative of a map `Ψ` after
coordinates `L` which give back the readings of configurations carries velocities to themselves. -/
theorem configurationDeriv_reading {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {ε : Q.N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (hεe : Topology.IsEmbedding ε)
    (C : Patch Q) {G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)} (hG : ContDiff ℝ ∞ G)
    {O : Set Q.N} (hO : IsOpen O)
    (hGC : ∀ y ∈ O, horizontalLift n (G (ε y)) ∈ C.domain ∧ C.toN (G (ε y)) = y)
    {Oz : Set (BlowupSpace D m)} (hOz : IsOpen Oz) {y : Fin m → Q.N} {L : BlowupSpace D m → T}
    {Ψ : T → Fin 0 ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hL : ContDiffAt ℝ ∞ L (blowupMap (ε ∘ y))) (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ z : Fin m → Q.N, Injective z → blowupMap (ε ∘ z) ∈ Oz →
      Ψ (L (blowupMap (ε ∘ z))) = boundaryLift fun b => G (ε (z b)))
    (hy : Injective y) (hyz : blowupMap (ε ∘ y) ∈ Oz) (hyO : ∀ b, y b ∈ O)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) :
    C.configurationDeriv (boundaryLift fun b => G (ε (y b)))
        (fderiv ℝ Ψ (L (blowupMap (ε ∘ y))) (fderiv ℝ L (blowupMap (ε ∘ y))
          (fderiv ℝ blowupMap (ε ∘ y) fun b => (show EuclideanSpace ℝ (Fin D) from
            mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y b) (w b))))) =
      ContinuousLinearMap.inr ℝ _ _ w := by
  set u₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun b => extChartAt (𝓡 n) (y b) (y b) with hu₀
  set Eu : (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m → EuclideanSpace ℝ (Fin D) :=
    fun u b => ε ((extChartAt (𝓡 n) (y b)).symm (u b)) with hEu
  have hEu₀ : Eu u₀ = ε ∘ y := funext fun b => by simp [Eu, u₀]
  have hψ : ∀ b, DifferentiableAt ℝ (ε ∘ (extChartAt (𝓡 n) (y b)).symm) (u₀ b) := fun b =>
    ((contMDiffOn_iff_contDiffOn.1 (hε.comp_contMDiffOn (contMDiffOn_extChartAt_symm (y b)))
      ).contDiffAt ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))
        ).differentiableAt (by simp)
  have hEud : HasFDerivAt Eu (ContinuousLinearMap.pi fun b =>
      (fderiv ℝ (ε ∘ (extChartAt (𝓡 n) (y b)).symm) (u₀ b)).comp
        (ContinuousLinearMap.proj b)) u₀ :=
    hasFDerivAt_pi.2 fun b => HasFDerivAt.comp (g := ε ∘ (extChartAt (𝓡 n) (y b)).symm)
      (f := fun u : Fin m → EuclideanSpace ℝ (Fin n) => u b) u₀ (hψ b).hasFDerivAt
      (hasFDerivAt_apply b u₀)
  set v : Fin m → EuclideanSpace ℝ (Fin D) := fun b =>
    (show EuclideanSpace ℝ (Fin D) from
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y b) (w b)) with hv
  have hvel : ∀ b, fderiv ℝ (ε ∘ (extChartAt (𝓡 n) (y b)).symm) (u₀ b) (w b) = v b := by
    intro b
    refine (fderiv_comp_extChartAt_symm hε (y b) (mem_extChartAt_target (y b)) (w b)).trans
      ((congrArg (fun p : Q.N => (show EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε p
          (tangentCoordChange (𝓡 n) (y b) p p (w b)))) (extChartAt_to_inv (y b))).trans ?_)
    exact congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y b))
      (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source (y b)))
  set pl : (Fin m → EuclideanSpace ℝ (Fin D)) → Fin 0 ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x => boundaryLift fun b => G (x b) with hpl
  have hpld : ContDiff ℝ ∞ pl :=
    contDiff_boundaryLift.comp (contDiff_pi.2 fun b => hG.comp (contDiff_apply ℝ _ b))
  have hinj : Injective (ε ∘ y) := hεe.injective.comp hy
  have hevu : (fun u => Ψ (L (blowupMap (Eu u)))) =ᶠ[𝓝 u₀] fun u => pl (Eu u) := by
    have hcont : ContinuousAt (fun u : Fin m → EuclideanSpace ℝ (Fin n) => fun b =>
        (extChartAt (𝓡 n) (y b)).symm (u b)) u₀ :=
      continuousAt_pi.2 fun b => (continuousAt_extChartAt_symm (y b)).comp_of_eq
        (continuous_apply b).continuousAt rfl
    have hinjO : IsOpen {y' : Fin m → Q.N | Injective y'} := by
      have : {y' : Fin m → Q.N | Injective y'} =
          ⋂ (a : Fin m) (b : Fin m), {y' | a ≠ b → y' a ≠ y' b} := by
        ext y'; simp [Injective, not_imp_not]
      rw [this]
      refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
      by_cases hab : a = b
      · simp [hab]
      · simpa [hab] using isOpen_ne_fun (continuous_apply a) (continuous_apply b)
    have hev1 : ∀ᶠ u in 𝓝 u₀, Injective fun b => (extChartAt (𝓡 n) (y b)).symm (u b) :=
      hcont.eventually (hinjO.mem_nhds (by
        show Injective fun b => (extChartAt (𝓡 n) (y b)).symm (u₀ b)
        simpa [u₀] using hy))
    have hev2 : ∀ᶠ u in 𝓝 u₀, blowupMap (Eu u) ∈ Oz :=
      ((contDiffAt_blowupMap hinj).continuousAt.comp_of_eq hEud.continuousAt hEu₀).eventually
        (hOz.mem_nhds (by rw [comp_apply, hEu₀]; exact hyz))
    filter_upwards [hev1, hev2] with u h1 h2
    exact hpos _ h1 h2
  have hBd : DifferentiableAt ℝ blowupMap (ε ∘ y) :=
    (contDiffAt_blowupMap hinj).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun x => Ψ (L (blowupMap x)))
      ((fderiv ℝ Ψ (L (blowupMap (ε ∘ y)))).comp
        ((fderiv ℝ L (blowupMap (ε ∘ y))).comp (fderiv ℝ blowupMap (ε ∘ y)))) (ε ∘ y) :=
    HasFDerivAt.comp (g := Ψ) (f := fun x => L (blowupMap x)) (ε ∘ y)
      (hΨ.differentiable (by simp) _).hasFDerivAt
      (HasFDerivAt.comp (g := L) (f := blowupMap) (ε ∘ y)
        (hL.differentiableAt (by simp)).hasFDerivAt hBd.hasFDerivAt)
  have h2 := (hEu₀ ▸ h1).comp u₀ hEud
  have h3 := (hEu₀ ▸ (hpld.differentiable (by simp) (ε ∘ y)).hasFDerivAt).comp u₀ hEud
  have h4 := congrArg (fun T => T w) ((h2.congr_of_eventuallyEq hevu.symm).unique h3)
  simp only [ContinuousLinearMap.comp_apply] at h4
  rw [show (ContinuousLinearMap.pi fun b => (fderiv ℝ (ε ∘ (extChartAt (𝓡 n) (y b)).symm)
    (u₀ b)).comp (ContinuousLinearMap.proj b)) w = v from funext fun b => hvel b] at h4
  rw [hEu₀] at h4
  refine (congrArg _ h4).trans ?_
  refine Prod.ext (funext fun i => i.elim0) (funext fun b => ?_)
  show C.tangentMapN (horizontalPart (pl (ε ∘ y) (Sum.inr b)))
    (horizontalProj n (fderiv ℝ pl (ε ∘ y) v (Sum.inr b))) = w b
  have hd : HasFDerivAt (fun x : Fin m → EuclideanSpace ℝ (Fin D) => pl x (Sum.inr b))
      ((horizontalLift n).comp ((fderiv ℝ G (ε (y b))).comp (ContinuousLinearMap.proj b)))
      (ε ∘ y) :=
    (horizontalLift n).hasFDerivAt.comp _
      ((hG.differentiable (by simp) (ε (y b))).hasFDerivAt.comp (ε ∘ y)
        (hasFDerivAt_apply b (ε ∘ y)))
  have he := congrArg (fun T => T v)
    ((hasFDerivAt_pi'.1 (hpld.differentiable (by simp) (ε ∘ y)).hasFDerivAt (Sum.inr b)).unique
      hd)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at he
  rw [he, horizontalProj_eq_horizontalPart, horizontalPart_horizontalLift]
  show C.tangentMapN (horizontalPart (horizontalLift n (G (ε (y b))))) _ = _
  rw [horizontalPart_horizontalLift, ← hvel b]
  have hGd := (hG.differentiable (by simp) (ε (y b)))
  have hcomp := fderiv_comp (u₀ b) (by simpa [u₀] using hGd) (hψ b)
  have h := tangentMapN_fderiv_reading hε C hG hO
    hGC (hyO b) (w b)
  change fderiv ℝ (G ∘ ε ∘ (extChartAt (𝓡 n) (y b)).symm) (u₀ b) = _ at hcomp
  rw [hcomp] at h
  simpa [u₀] using h

/-- **The expansion near a limit of configurations.** -/
theorem exists_cornerExpansion_boundary (hn : 1 ≤ n) [Nonempty Q.N] (hγ : IsBulkLogForm γ)
    {ε : Q.N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (hεe : Topology.IsEmbedding ε)
    (hdε : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → Q.N | Injective y})) :
    ∃ (O : Set (BlowupSpace D m)) (J : ℕ) (p : Fin J → Finset (Fin m) → ℕ)
      (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ),
      IsOpen O ∧ z₀ ∈ O ∧ (∀ j, ContDiffOn ℝ ∞ (Θ j) O) ∧
        ∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → ∀ w,
          (γ Fin.elim0 y).compContinuousLinearMap (ContinuousLinearMap.inr ℝ _ _) w =
            ∑ j, logarithmicMonomial (ε ∘ y) (p j) * blowupPullback ε (Θ j) y w := by
  classical
  -- a patch with the limit positions
  have hlim : ∀ b, ∃ c, ε c = z₀.1 b := fun b => by
    have hcl : IsClosed (range ε) := (isCompact_range hε.continuous).isClosed
    exact (hcl.preimage ((continuous_apply b).comp continuous_fst)).closure_subset_iff.2
      (by rintro _ ⟨y, -, rfl⟩; exact ⟨y b, rfl⟩) hz₀
  choose c hc using hlim
  obtain ⟨C, hC⟩ := exists_patch hn ‹Nonempty Q.N› (Finset.univ.image fun b => Q.incl (c b))
  obtain ⟨G, E, O, hG, hE, hO, hcO, hGE⟩ := exists_boundaryReading hε hεe hdε C
    (Finset.univ.image c) (fun a ha => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      exact hC _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hcO' : ∀ b, c b ∈ O := fun b => hcO (by simp)
  obtain ⟨Oz, hOz, hz₀Oz, hread, hlog, hconf⟩ := exists_readingShape hε.continuous hεe hG hE hO
    (fun y hy => (hGE y hy).2.2) hz₀ fun b => ⟨c b, hcO' b, hc b⟩
  set X : (Fin m → Q.N) → Fin 0 ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => boundaryLift fun b => G (ε (y b)) with hX
  have hhalf : ∀ y, Injective y → blowupMap (ε ∘ y) ∈ Oz →
      IsHalfConfiguration (boundaryWall 0 m) (X y) := by
    intro y hy hyz
    refine ⟨?_, fun p _ => boundaryLift_apply_zero _ p, fun p hp => ?_⟩
    · rintro (i | a) (j | b) h <;> try exact Fin.elim0 ‹Fin 0›
      have h' : G (ε (y a)) = G (ε (y b)) := by
        simpa [X, boundaryLift] using congrArg (horizontalProj n) h
      refine congrArg Sum.inr (hy (hεe.injective ?_))
      rw [← (hGE _ ((hconf y hy hyz).1 a)).2.2, h', (hGE _ ((hconf y hy hyz).1 b)).2.2]
    · rcases p with i | b
      exacts [i.elim0, absurd (by simp) hp]
  -- the tree of the limit shapes
  have hz₁ : readingShape G z₀ ∈
      closure (halfBlowupMap '' {x | IsHalfConfiguration (boundaryWall 0 m) x}) := by
    have hz : z₀ ∈ closure
        (Oz ∩ (fun y => blowupMap (ε ∘ y)) '' {y : Fin m → Q.N | Injective y}) :=
      hOz.inter_closure ⟨hz₀Oz, hz₀⟩
    refine closure_mono ?_ ((hread.continuousOn.continuousAt (hOz.mem_nhds hz₀Oz)
      ).continuousWithinAt.mem_closure_image hz)
    rintro _ ⟨_, ⟨hyz, y, hy, rfl⟩, rfl⟩
    exact ⟨X y, hhalf y hy hyz, ((hconf y hy hyz).2.1).symm⟩
  obtain ⟨𝒯, hadm, -⟩ := exists_modelTree_of_mem_closure hz₁
  set L : BlowupSpace D m → TreeCoords (Fin 0 ⊕ Fin m) n :=
    fun z => 𝒯.shapeCoords (readingShape G z) with hLdef
  have hL : ContDiffOn ℝ ∞ L Oz := 𝒯.contDiff_shapeCoords.comp_contDiffOn hread
  have hposition : 𝒯.position (L z₀) = (readingShape G z₀).1 :=
    closure_minimal (t := {z | 𝒯.position (𝒯.shapeCoords z) = z.1})
      (by rintro _ ⟨x, hx, rfl⟩; exact 𝒯.position_shapeCoords hx)
      (isClosed_eq ((contDiff_pi.2 𝒯.contDiff_position).comp 𝒯.contDiff_shapeCoords).continuous
        continuous_fst) hz₁
  obtain ⟨V, hV, hV₀, J, p, g, hg, hexp⟩ := hγ C 𝒯 (L z₀) hadm fun i => by
    rw [hposition]
    rcases i with i | b
    · exact i.elim0
    · show horizontalLift n (G (z₀.1 b)) ∈ C.domain
      exact hc b ▸ (hGE _ (hcO' b)).1
  obtain ⟨A, hA, hA₀, hAadm⟩ := 𝒯.exists_isOpen_isAdmissible hadm
  set O' := Oz ∩ L ⁻¹' (V ∩ A) with hO'def
  have hO' : IsOpen O' := hL.continuousOn.isOpen_inter_preimage hOz (hV.inter hA)
  set s₀ : Set (BlowupSpace D m) :=
    O' ∩ (fun y => blowupMap (ε ∘ y)) '' {y : Fin m → Q.N | Injective y} with hs₀
  have hposL : ∀ y, Injective y → blowupMap (ε ∘ y) ∈ Oz →
      𝒯.position (L (blowupMap (ε ∘ y))) = X y ∧
        ∀ B ∈ 𝒯.nodes, 0 < (L (blowupMap (ε ∘ y))).1 B := fun y hy hyz => by
    simp only [hLdef, (hconf y hy hyz).2.1]
    exact ⟨𝒯.position_shapeCoords (hhalf y hy hyz),
      fun B hB => 𝒯.shapeCoords_pos (hhalf y hy hyz) hB⟩
  -- the logarithms of the relative scales
  set ℓ : Finset (Fin m) → BlowupSpace D m → ℝ :=
    fun S z => Real.log (clusterScale z.1 S) with hℓ
  have hcard : ∀ B ∈ 𝒯.nodes, 2 ≤ B.1.card := fun B hB => by
    have hproper := 𝒯.isProperCluster_of_mem hB
    by_contra hlt
    obtain ⟨i, hi⟩ := hproper.1
    have h1 : B.1 = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj => (Finset.card_le_one.1 (by omega)) j hj i hi⟩
    rcases i with i | b
    · exact i.elim0
    refine hproper.2.2 (Sum.inr b) (Prod.ext h1.symm ?_)
    cases hf : B.2 with
    | false => exact absurd (by simp) (Finset.disjoint_left.1 (hproper.2.1 hf) hi)
    | true => simp [leafCluster]
  have hlogL : ∀ B : {B // B ∈ 𝒯.nodes},
      IsLogSmoothOn ℓ O' s₀ fun z => 𝒯.scaleLog B (L z) := by
    intro B
    have hrad : ∀ A ∈ 𝒯.nodes, IsLogSmoothOn ℓ O' s₀ fun z =>
        Real.log (clusterRadius A (readingShape G z).1) := fun A hA => by
      refine ((isLogSmoothOn_apply (boundaryCluster A)).add
        (isLogSmoothOn_of_contDiffOn ((hlog A (hcard A hA)).mono inter_subset_left))).congr ?_
      rintro _ ⟨hz, y, hy, rfl⟩
      exact (hconf y hy hz.1).2.2 A (hcard A hA)
    obtain ⟨i, hi⟩ := 𝒯.nonempty_fst B.1 B.2
    rcases 𝒯.leastNode_spec (p := fun C => B.1 ≤ C ∧ B.1 ≠ C) (i := i)
      (fun C hC => hC.1.1 hi) with ⟨hup, -⟩ | ⟨R, hR, hRp, hup, -⟩
    · refine (hrad B.1 B.2).congr ?_
      rintro _ ⟨hz, y, hy, rfl⟩
      simp only [ModelTree.scaleLog, hLdef, (hconf y hy hz.1).2.1]
      refine congrArg Real.log ?_
      show shapeFactor _ B.1 (shapeAt _ (𝒯.upperLevel B.1)) = _
      rw [ModelTree.upperLevel, hup]
      exact (shapeFactor_halfBlowupMap _ (v := (halfBlowupMap _).1) (one_smul ℝ _).symm).trans
        (one_mul _)
    · refine ((hrad B.1 B.2).add ((isLogSmoothOn_of_contDiffOn
        (contDiffOn_const (c := (-1 : ℝ)))).smul (hrad R hR))).congr ?_
      rintro _ ⟨hz, y, hy, rfl⟩
      have hx := hhalf y hy hz.1
      have hRpos := clusterRadius_pos (𝒯.isProperCluster_of_mem hR) hx
      have hBpos := clusterRadius_pos (𝒯.isProperCluster_of_mem B.2) hx
      simp only [ModelTree.scaleLog, hLdef, (hconf y hy hz.1).2.1]
      change Real.log (shapeFactor _ B.1 (shapeAt _ (𝒯.upperLevel B.1))) = _
      rw [ModelTree.upperLevel, hup, shapeFactor_halfBlowupMap _ (a := (clusterRadius R (X y))⁻¹)
        (by
          change relativePositions B.1 ((clusterRadius R (X y))⁻¹ • relativePositions R (X y)) = _
          rw [relativePositions_smul, relativePositions_relativePositions ⟨i, hi⟩ hRp.1]),
        Real.log_mul (inv_ne_zero hRpos.ne') hBpos.ne', Real.log_inv]
      simp only [smul_eq_mul, halfBlowupMap, X]
      ring
  have hform : IsLogSmoothOn ℓ O' s₀ fun z => (𝒯.pullbackForm (C.modelForm γ) (L z)
      ).compContinuousLinearMap (fderiv ℝ L z) := by
    refine (IsLogSmoothOn.finsetSum Finset.univ fun j _ =>
      (IsLogSmoothOn.finsetProd Finset.univ fun B _ => (hlogL B).pow (p j B)).smul
        (isLogSmoothOn_of_contDiffOn
          (F := fun z => (g j (L z)).compContinuousLinearMap (fderiv ℝ L z)) ?_)).congr ?_
    · exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((hg j).comp (hL.mono inter_subset_left) fun z hz => hz.2.1).prodMk
          ((hL.fderiv_of_isOpen hOz (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).mono inter_subset_left))
    · rintro _ ⟨hz, y, hy, rfl⟩
      have ht := (hposL y hy hz.1).2
      rw [hexp _ ⟨hz.2.1, hAadm _ hz.2.2 fun B hB => (ht B hB).le, ht⟩]
      ext v
      simp
  obtain ⟨J', p', Θ, hΘ, hsum⟩ := hform
  refine ⟨O', J', p', fun j z => (∏ S ∈ Finset.univ.filter
      (fun S : Finset (Fin m) => ¬2 ≤ S.card), (0 : ℝ) ^ p' j S) • Θ j z,
    hO', ⟨hz₀Oz, hV₀, hA₀⟩, fun j => (hΘ j).const_smul _, fun y hy hyz w => ?_⟩
  set v : Fin q → Fin m → EuclideanSpace ℝ (Fin D) := fun a b =>
    (show EuclideanSpace ℝ (Fin D) from
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y b) (w a b)) with hv
  have hpoints : C.boundaryPoints (X y) = y := funext fun b => by
    show C.toN (horizontalPart (horizontalLift n (G (ε (y b))))) = _
    rw [horizontalPart_horizontalLift]
    exact (hGE _ ((hconf y hy hyz.1).1 b)).2.1
  have hdir : ∀ a, C.configurationDeriv (X y) (fderiv ℝ 𝒯.position (L (blowupMap (ε ∘ y)))
      (fderiv ℝ L (blowupMap (ε ∘ y)) (fderiv ℝ blowupMap (ε ∘ y) (v a)))) =
        ContinuousLinearMap.inr ℝ _ _ (w a) := fun a =>
    configurationDeriv_reading hε hεe C hG hO (fun z hz => ⟨(hGE z hz).1, (hGE z hz).2.1⟩) hOz
      (hL.contDiffAt (hOz.mem_nhds hyz.1)) (contDiff_pi.2 𝒯.contDiff_position)
      (fun z hz hzO => (hposL z hz hzO).1) hy hyz.1 (hconf y hy hyz.1).1 (w a)
  have hmain := congrArg (fun T => T fun a => fderiv ℝ blowupMap (ε ∘ y) (v a))
    (hsum _ ⟨hyz, y, hy, rfl⟩)
  simp only [ModelTree.pullbackForm, Patch.modelForm, (hposL y hy hyz.1).1, hpoints,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hmain
  rw [show C.bulkPoints (X y) = Fin.elim0 from funext fun i => i.elim0] at hmain
  simp only [comp_def] at hdir hmain
  simp only [hdir] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [blowupPullback, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hℓ, v,
    prod_log_clusterScale]
  simp only [blowupMap, comp_def]
  ring

/-- **The closed end**: a form with logarithmic corners in every patch on configurations of
boundary points alone is smooth at distinct points and extends to the compactified configurations
up to logarithms. -/
theorem isLogForm_of_isBulkLogForm (hn : 1 ≤ n) (hγ : IsBulkLogForm γ) :
    IsLogForm fun y => (γ Fin.elim0 y).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) _) := by
  have hcorners : (formTerm fun y => (γ Fin.elim0 y).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) _)
      ).HasLogarithmicCorners := by
    intro D ε hε hεe hdε
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨1, fun _ => 0, fun _ _ => ((γ Fin.elim0 Fin.elim0).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ _ _)).compContinuousLinearMap 0,
        fun _ => contDiff_const, fun y _ w => ?_⟩
      rw [Subsingleton.elim y Fin.elim0]
      have hone : logarithmicMonomial (ε ∘ (Fin.elim0 : Fin 0 → Q.N)) 0 = 1 := by
        simp [logarithmicMonomial]
      simp only [Fin.sum_univ_one, blowupPullback, hone, one_mul,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext a
      exact congrArg (ContinuousLinearMap.inr ℝ _ _) (Subsingleton.elim _ _)
    · by_cases hN : Nonempty Q.N
      · exact exists_cornerExpansion_of_local hε.continuous _
          fun z₀ hz₀ => exists_cornerExpansion_boundary hn hγ hε hεe hdε hz₀
      · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0,
          fun y _ _ => absurd ⟨y ⟨0, hm⟩⟩ hN⟩
  exact ⟨isSmooth_of_hasLogarithmicCorners hcorners, hcorners⟩

end QuantisationTheory.BVBFV

end
