/-
Collars of an end along which a function is constant on each slice, and pushes along them.
-/
import Canon.Lemmas.Manifold.BottomInverse
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.StableMappingClass.Bridge.CollarGermIsotopy
import Canon.Manifold.Morse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collars by levels

A non-negative function which vanishes on an end without being critical there is, on a suitable
collar of the end, a function of the parameter of the collar alone.  An isotopy of the end is then
extended along such a collar to a diffeomorphism which keeps every level of the function.

## Main results

* `Manifold.exists_collar_heights`: the collar on which the function is the parameter near the end.
* `Manifold.exists_collar_levels`: the collar on which the function is constant on each slice.
* `Manifold.exists_levelPush`: the extension of an isotopy of the end, with the path of
  diffeomorphisms to the identity.
-/

open Set Filter Function Topology Module StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [CompactSpace N] [T2Space N]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {c₀ c : EuclideanHalfSpace 1 × N → X} {g : X → ℝ}

omit [T2Space X] [T2Space N] [CompactSpace N] [IsManifold (𝓡 m) ∞ N]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- In the height of a non-negative function vanishing, but not critical, on the end of a collar
the projection to the end completes the coordinates. -/
private theorem bijective_mfderiv_levelMap
    (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hreg : ∀ y, ¬IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y))) (y : N) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (fun q => (halfLineMk (g (c₀ q)), q.2)) (halfLineMk 0, y)) := by
  have hB : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q => g (c₀ q) := hg.comp hc₀.contMDiff
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) (fun q => g (c₀ q)) (halfLineMk 0, y) with hD
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set D₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => g (c₀ (p, y))) (halfLineMk 0)
  have hsplit : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)), D (τ, w) =
      τ 0 * D₁ e := fun τ w => by
    have h := mfderiv_prod_eq_add_apply
      (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) ((halfLineMk 0, y) :
        EuclideanHalfSpace 1 × N)))
      (hB.mdifferentiableAt (by simp) (x := (halfLineMk 0, y)))
    have h2 : mfderiv (𝓡 m) 𝓘(ℝ) (fun z => g (c₀ (halfLineMk 0, z))) y = 0 := by
      rw [show (fun z => g (c₀ (halfLineMk 0, z))) = fun _ => (0 : ℝ) from funext hg0]
      exact mfderiv_const
    have hτ : τ = τ 0 • e := by
      ext i
      fin_cases i
      simp [e]
    refine h.trans ?_
    refine (congrArg₂ (· + ·) ?_ (DFunLike.congr_fun h2 w)).trans (add_zero _)
    exact (congrArg D₁ hτ).trans (map_smul _ _ _)
  have hne : D₁ e ≠ 0 := by
    intro h0
    refine hreg y ⟨hg.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
    have hd := hc₀ (halfLineMk 0, y)
    obtain ⟨⟨τ, w⟩, hp⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hp' : mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀ (halfLineMk 0, y) (τ, w) = v := by
      rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hd (by simp)]
      exact hp
    have hcomp := mfderiv_comp (halfLineMk 0, y) (hg.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    have hDp : D (τ, w) = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ) g (c₀ (halfLineMk 0, y)) v := by
      rw [← hp']
      exact DFunLike.congr_fun hcomp _
    rw [hsplit, h0, mul_zero] at hDp
    exact hDp.symm
  set L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (fun q => (halfLineMk (g (c₀ q)), q.2)) (halfLineMk 0, y)
  have hinj : Injective L := (injective_mfderiv_prodMk_halfLineMk_iff hB (fun q => hnn _) y).2 hne
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

omit [T2Space X] in
/-- **A collar by heights.**  A non-negative smooth function which vanishes on the end of a collar
and is not critical there is, on some collar of this end which lies in the given one, an increasing
function of the parameter, and the parameter itself near the end. -/
theorem exists_collar_heights (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hi₀ : Injective c₀) (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hreg : ∀ y, ¬IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y))) :
    ∃ (c : EuclideanHalfSpace 1 × N → X) (κ : ℝ → ℝ),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = c₀ (halfLineMk 0, y)) ∧ range c ⊆ range c₀ ∧
      (∀ s y, g (c (s, y)) = κ (halfLineCoord s)) ∧ StrictMono κ ∧ ∃ a > 0, ∀ t ≤ a, κ t = t := by
  set Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (g (c₀ q)), q.2)
  have hΘ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ :=
    (contMDiff_halfLineMk_comp (hg.comp hc₀.contMDiff) fun q => hnn _).prodMk contMDiff_snd
  have hΘ0 : ∀ y, Θ (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by simp [Θ, hg0]
  have hloc : ∀ y, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ
      (halfLineMk 0, y) := fun y => by
    refine isLocalDiffeomorphAt_of_comp_left hi₀ (hc₀ _)
      (isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary
        (c := c₀ ∘ Θ) (hc₀.contMDiff.comp hΘ) y ?_ (Eventually.of_forall fun y' => ?_))
    · rw [mfderiv_comp _ (hc₀.contMDiff.mdifferentiableAt (by simp))
        (hΘ.mdifferentiableAt (by simp))]
      have hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀
          (Θ (halfLineMk 0, y))) := by
        rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hc₀ _) (by simp)]
        exact ((hc₀ _).mfderivToContinuousLinearEquiv (by simp)).bijective
      exact hbij.comp (bijective_mfderiv_levelMap hc₀ hg hnn hg0 hreg y)
    · show c₀ (Θ (halfLineMk 0, y')) ∈ _
      rw [hΘ0]
      exact hb y'
  obtain ⟨σ, κ, hσd, hσi, -, hσ0, hσ, hκm, a, ha, hκ⟩ :=
    exists_bottomInverse hΘ0 hloc isOpen_univ fun _ => mem_univ _
  have hκ0 : κ 0 = 0 := hκ 0 ha.le
  refine ⟨c₀ ∘ σ, κ, fun p => (hσd p).comp _ _ (hc₀ _), hi₀.comp hσi, fun y => congrArg c₀ (hσ0 y),
    range_comp_subset_range _ _, fun s y => ?_, hκm, a, ha, hκ⟩
  have h := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hσ (s, y))
  have h2 : halfLineCoord (halfLineMap κ s) = κ (halfLineCoord s) :=
    halfLineCoord_map (hκ0 ▸ hκm.monotone (halfLineCoord_nonneg _))
  rw [← h2]
  simpa [Θ, hnn] using h

omit [T2Space X] in
/-- **A collar by levels.**  A non-negative smooth function which vanishes on the end of a collar
and is not critical there takes one value on each slice of some collar of this end, which lies in
the given one. -/
theorem exists_collar_levels (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hi₀ : Injective c₀) (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hreg : ∀ y, ¬IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y))) :
    ∃ c : EuclideanHalfSpace 1 × N → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = c₀ (halfLineMk 0, y)) ∧ range c ⊆ range c₀ ∧
      ∀ s y y', g (c (s, y)) = g (c (s, y')) := by
  obtain ⟨c, κ, hc, hi, h0, hr, hg, -⟩ := exists_collar_heights hc₀ hi₀ hb hg hnn hg0 hreg
  exact ⟨c, hc, hi, h0, hr, fun s y y' => (hg s y).trans (hg s y').symm⟩

omit [IsManifold (𝓡 m) ∞ N] [T2Space N] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- **Extending an isotopy along a collar.**  An isotopy `φ` of an end is extended by a collar to a
path of diffeomorphisms `Ψ`, jointly continuous, which fix the points off the collar and keep
every function that is constant on the slices of the collar. -/
theorem exists_levelPush (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hi : Injective c) {φ : ℝ → N ≃ₘ⟮𝓡 m, 𝓡 m⟯ N}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × N => φ p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × N => (φ p.1).symm p.2)
    (hφ0 : ∀ y, φ 0 y = y) :
    ∃ Ψ : ℝ → X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      Continuous (fun p : ℝ × X => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ t y, Ψ t (c (halfLineMk 0, y)) = c (halfLineMk 0, φ t y)) ∧
      (∀ t, ∀ x ∉ range c, Ψ t x = x) ∧
      (∀ t y, Ψ t (c (halfLineMk 2, y)) = c (halfLineMk 2, y)) ∧
      ∀ g : X → ℝ, (∀ s y y', g (c (s, y)) = g (c (s, y'))) → ∀ t x, g (Ψ t x) = g x := by
  set θ : EuclideanHalfSpace 1 × N → ℝ := fun q => Real.smoothTransition (1 - halfLineCoord q.1)
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) ∞ θ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst)
  let Γ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (EuclideanHalfSpace 1 × N) := fun t =>
    { toFun := fun q => (q.1, φ (t * θ q) q.2)
      invFun := fun q => (q.1, (φ (t * θ q)).symm q.2)
      left_inv := fun q => by simp [θ]
      right_inv := fun q => by simp [θ]
      contMDiff_toFun := contMDiff_fst.prodMk
        (hφ.comp (((contDiff_const.mul contDiff_id).contMDiff.comp hθ).prodMk contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk
        (hφ'.comp (((contDiff_const.mul contDiff_id).contMDiff.comp hθ).prodMk contMDiff_snd)) }
  have hR : ∀ (t : ℝ) (q : EuclideanHalfSpace 1 × N), 1 ≤ halfLineCoord q.1 → Γ t q = q :=
    fun t q hq => by
      show (q.1, φ (t * θ q) q.2) = q
      rw [show θ q = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, hφ0]
  refine ⟨fun t => collarMapDiffeomorph hc hi (Γ t) (hR t), ?_, fun x => ?_, fun t y => ?_,
    fun t x hx => collarMap_of_notMem_range hx _, fun t y => ?_, fun g hg t x => ?_⟩
  · have hΓc : Continuous fun p : ℝ × (EuclideanHalfSpace 1 × N) => Γ p.1 p.2 :=
      (continuous_fst.comp continuous_snd).prodMk (hφ.continuous.comp
        ((continuous_fst.mul (hθ.continuous.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have hq := hc q
      have h1 : ContinuousAt (fun p : ℝ × X => (p.1, hq.localInverse p.2)) (t, c q) :=
        continuousAt_fst.prodMk (ContinuousAt.comp' (g := hq.localInverse)
          hq.localInverse_contMDiffAt.continuousAt continuousAt_snd)
      refine ((hc.contMDiff.continuous.comp hΓc).continuousAt.comp' h1).congr ?_
      filter_upwards [(hq.localInverse.open_source.preimage continuous_snd).mem_nhds
        (x := (t, c q)) hq.localInverse_mem_source] with p hp
      show c (Γ p.1 (hq.localInverse p.2)) = collarMap c (Γ p.1) p.2
      conv_rhs => rw [← hq.localInverse_right_inv hp, collarMap_apply hi]
    · refine continuousAt_snd.congr ?_
      filter_upwards [((isClosed_image_halfLineCoord_le hc.contMDiff.continuous
        1).isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, x))
          fun ⟨q, _, h⟩ => hx ⟨q, h⟩] with p hp
      exact (collarMap_of_notMem_image hi (hR p.1) hp).symm
  · show collarMap c (Γ 0) x = x
    rw [show (Γ 0 : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id from
      funext fun q => show (q.1, φ (0 * θ q) q.2) = q by simp [hφ0], collarMap_id hi]
  · show collarMap c (Γ t) (c _) = _
    rw [collarMap_apply hi]
    show c (halfLineMk 0, φ (t * θ (halfLineMk 0, y)) y) = _
    rw [show θ (halfLineMk 0, y) = 1 by simp [θ], mul_one]
  · show collarMap c (Γ t) (c _) = _
    rw [collarMap_apply hi, hR t _ (by simp)]
  · show g (collarMap c (Γ t) x) = g x
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [collarMap_apply hi]
      exact hg q.1 _ q.2
    · rw [collarMap_of_notMem_range hx]

end Manifold
