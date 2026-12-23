/-
Bands across framed points of a thickened surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Class
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Bands which depend only on framed points

Finitely many stated tangles of framed curves in `F × ℝ` are thickened by bands in one common way:
the transversal of a band at a framed point of one of the curves depends on this framed point alone.
So tangles that share framed points have thickenings that agree there.

## Main result

* `Links5.exists_thickening`: the common transversals.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity IsFramedLinkBand)
open Canon.Skein (FramedPoint arcVelocity endTime thickeningModel)
open Skein.OtherBridge (squash squash_zero contDiff_squash abs_squash_le hasDerivAt_squash_zero
  exists_embedding_retraction mfderiv_leftInverse_apply)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### The cut-off near the ends -/

/-- Near a parameter at which the framing of an arc is upright it can be tilted without becoming
tangent. -/
theorem eventually_isBeside_tilt {arc : ℝ → FramedPoint F}
    (hs : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ arc (Icc 0 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![arcVelocity (fun u => (arc u).proj) t, (arc t).vector])
    {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (h : (arc e).vector.1 = 0) :
    ∀ᶠ t in 𝓝 e, ∀ l ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      IsBeside (arcVelocity (fun u => (arc u).proj) t) (arc t).vector (tilt l (arc t)).vector := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun l hl => ?_
  set s : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc 0 1
  have hfst : ContinuousOn Prod.fst s := continuous_fst.continuousOn
  have hA : ContinuousOn (fun t => (⟨(arc t).proj, arcVelocity (fun u => (arc u).proj) t⟩ :
      FramedPoint F)) (Icc 0 1) :=
    (contMDiffOn_arcVelocity_family (γ := fun p => (arc p.2).proj)
      (((Bundle.contMDiff_proj _).comp_contMDiffOn hs).comp contDiff_snd.contMDiff.contMDiffOn
        fun p hp => hp.2)).continuousOn.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
          fun t ht => ⟨mem_univ _, ht⟩
  have hV : ContinuousOn (fun z : ℝ × ℝ => arc z.1) s := hs.continuousOn.comp hfst fun z hz => hz
  have hT : ContinuousOn (fun z : ℝ × ℝ => tilt z.2 (arc z.1)) s :=
    contMDiff_tilt.continuous.comp_continuousOn (continuous_snd.continuousOn.prodMk hV)
  refine eventually_nhdsWithin_iff.1 (eventually_isBeside (s := s) (x := (e, l))
    (A := fun z : ℝ × ℝ => (⟨(arc z.1).proj, arcVelocity (fun u => (arc u).proj) z.1⟩ :
      FramedPoint F)) (hA.comp hfst (fun z hz => hz) _ he) (hV _ he) (hT _ he) (fun _ _ => rfl)
        (fun _ _ => rfl) he ?_)
  show IsBeside (arcVelocity (fun u => (arc u).proj) e) (arc e).vector (tilt l (arc e)).vector
  rw [tilt_of_eq_zero _ h]
  exact isBeside_self.2 (hi e he)

/-- **A cut-off function for finitely many tangles.**  It is zero near the ends of the arcs and one
on the loops, and the framings stay beside the arcs when their horizontal parts are multiplied by
it. -/
theorem exists_cutOff [T2Space F] {ι : Type*} [Finite ι] (α : ι → Canon.Skein.StatedTangle F) :
    ∃ l : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ l ∧ (∀ k i t, l ((α k).loop i t).proj.1 = 1) ∧
      (∀ k j b, ∀ᶠ x in 𝓝 ((α k).arc j (endTime b)).proj.1, l x = 0) ∧
      ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => ((α k).arc j u).proj) t)
        ((α k).arc j t).vector (tilt (l ((α k).arc j t).proj.1) ((α k).arc j t)).vector := by
  have := Fintype.ofFinite ι
  have hb := fun k => (α k).isTangleBand
  -- near the ends every tilt will do
  have hη : ∀ k j, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc η (1 - η) → ∀ l ∈ Icc (0 : ℝ) 1,
      IsBeside (arcVelocity (fun u => ((α k).arc j u).proj) t) ((α k).arc j t).vector
        (tilt l ((α k).arc j t)).vector := fun k j => by
    have h (b : Bool) := Metric.eventually_nhds_iff.1 (eventually_isBeside_tilt ((hb k).smooth j)
      ((hb k).independent j) (Canon.Skein.endTime_mem b) (by
        obtain ⟨c, -, e⟩ := (hb k).vertical j b
        exact congrArg Prod.fst e))
    obtain ⟨δ, hδ, h0⟩ := h false
    obtain ⟨δ', hδ', h1⟩ := h true
    refine ⟨min δ δ', lt_min hδ hδ', fun t ht hn l hl => ?_⟩
    rcases lt_or_ge t (min δ δ') with hlt | hge
    · refine h0 ?_ l hl ht
      rw [Real.dist_eq, endTime, cond_false, sub_zero, abs_of_nonneg ht.1]
      exact hlt.trans_le (min_le_left _ _)
    · have : 1 - min δ δ' < t := lt_of_not_ge fun hc => hn ⟨hge, hc⟩
      refine h1 ?_ l hl ht
      rw [Real.dist_eq, endTime, cond_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact (by linarith : 1 - t < min δ δ').trans_le (min_le_right _ _)
  choose η hη hgood using hη
  have hl : ∀ k i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => ((α k).loop i t).proj.1 := fun k i =>
    contMDiff_fst.comp ((Bundle.contMDiff_proj _).comp ((hb k).loops.smooth i))
  have ha : ∀ k j, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => ((α k).arc j t).proj.1) (Icc 0 1) :=
    fun k j => contMDiff_fst.comp_contMDiffOn
      ((Bundle.contMDiff_proj _).comp_contMDiffOn ((hb k).smooth j))
  have hsub : ∀ k j, Icc (η k j) (1 - η k j) ⊆ Ioo 0 1 := fun k j t ht =>
    ⟨(hη k j).trans_le ht.1, ht.2.trans_lt (by linarith [hη k j])⟩
  -- the part of the surface that the cut-off has to avoid
  set C : Set F := ⋃ k, (⋃ i, range fun t => ((α k).loop i t).proj.1) ∪
    ⋃ j, (fun t => ((α k).arc j t).proj.1) '' Icc (η k j) (1 - η k j) with hC
  have hCc : IsCompact C := isCompact_iUnion fun k => (isCompact_iUnion fun i => by
      have hp : Periodic (fun t => ((α k).loop i t).proj.1) 1 := fun t =>
        congrArg (fun x : FramedPoint F => x.proj.1) ((hb k).loops.periodic i t)
      rw [← hp.image_Icc one_pos 0]
      exact isCompact_Icc.image (hl k i).continuous).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn
      ((ha k j).continuousOn.mono ((hsub k j).trans Ioo_subset_Icc_self)))
  have hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x := by
    intro x hx
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    rcases hx with hx | hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact (hb k).loop_interior i t
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact (hb k).arc_interior j t (hsub k j ht)
  have hf : ∀ p : Σ k, Fin (α k).numArcs × Bool,
      ∃ f : SmoothBumpFunction (𝓡∂ 2) ((α p.1).arc p.2.1 (endTime p.2.2)).proj.1,
        tsupport f ⊆ Cᶜ := fun p => by
    obtain ⟨f, -, h⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2)
      ((α p.1).arc p.2.1 (endTime p.2.2)).proj.1).mem_iff.1
        (hCc.isClosed.isOpen_compl.mem_nhds fun hx =>
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi _ hx)
            ((hb p.1).end_boundary p.2.1 p.2.2))
    exact ⟨f, h⟩
  choose f hf using hf
  have h1 : ∀ x ∈ C, ∏ p, (1 - f p x) = 1 := fun x hx => Finset.prod_eq_one fun p _ => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hf p h hx, sub_zero]
  refine ⟨fun x => ∏ p, (1 - f p x), ?_, fun k i t => h1 _ (mem_iUnion.2 ⟨k, .inl (mem_iUnion.2
    ⟨i, t, rfl⟩)⟩), fun k j b => ?_, fun k j t ht => ?_⟩
  · exact contMDiff_finsetProd fun p _ => contMDiff_const.sub (f p).contMDiff
  · filter_upwards [(f ⟨k, j, b⟩).eventuallyEq_one] with x hx
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, j, b⟩) (by rw [hx]; simp)
  · by_cases hm : t ∈ Icc (η k j) (1 - η k j)
    · have e : ∏ p, (1 - f p ((α k).arc j t).proj.1) = 1 :=
        h1 _ (mem_iUnion.2 ⟨k, .inr (mem_iUnion.2 ⟨j, t, hm, rfl⟩)⟩)
      simp only [e, tilt_one]
      exact isBeside_self.2 ((hb k).independent j t ht)
    · exact hgood k j t ht hm _ ⟨Finset.prod_nonneg fun p _ => sub_nonneg.2 (f p).le_one,
        Finset.prod_le_one (fun p _ => sub_nonneg.2 (f p).le_one) fun p _ =>
          sub_le_self _ (f p).nonneg⟩

/-! ### The transversals -/

/-- **Transversals of framed points.**  Each framed point has a curve across it, which depends on
this point alone.  For the points of a compact set `K` over the interior, and where the smooth
function `l` is zero, its velocity is the vector of the point with the horizontal part multiplied by
`l`, and the curves are smooth along smooth families of such points. -/
theorem exists_transversals [T2Space F] {l : F → ℝ} (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ l)
    {K : Set (FramedPoint F)} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.proj.1) :
    ∃ R : FramedPoint F → ℝ → F × ℝ,
      (∀ x : FramedPoint F, l x.proj.1 • x.vector.1 = 0 → ∀ s,
        R x s = (x.proj.1, x.proj.2 + s * x.vector.2)) ∧
      (∀ x ∈ K, ∀ s, (𝓡∂ 2).IsInteriorPoint (R x s).1) ∧
      (∀ x : FramedPoint F, x ∈ K ∨ l x.proj.1 = 0 →
        coreFrame (fun p => R x p.2) 0 = tilt (l x.proj.1) x) ∧
      ∀ (D : Set ℝ) (A : ℝ → FramedPoint F), ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A D →
        (∀ t ∈ D, A t ∈ K ∨ ∀ᶠ x in 𝓝 (A t).proj.1, l x = 0) →
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ => R (A p.1) p.2)
            (D ×ˢ univ) := by
  classical
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨fun x => isEmptyElim x.proj.1, fun x => isEmptyElim x.proj.1,
      fun x => isEmptyElim x.proj.1, fun x => isEmptyElim x.proj.1,
      fun _ A => isEmptyElim (A 0).proj.1⟩
  have hp : ContMDiff thickeningModel.tangent thickeningModel ∞ fun x : FramedPoint F => x.proj :=
    Bundle.contMDiff_proj _
  have hx : ContMDiff thickeningModel.tangent (𝓡∂ 2) ∞ fun x : FramedPoint F => x.proj.1 :=
    contMDiff_fst.comp hp
  have hE : ContMDiff thickeningModel.tangent ((𝓡∂ 2).tangent.prod 𝓘(ℝ).tangent) ∞
      fun x : FramedPoint F => equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ x :=
    contMDiff_equivTangentBundleProd
  have hk : ContMDiff thickeningModel.tangent 𝓘(ℝ) ∞ fun x : FramedPoint F => x.vector.2 :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp (contMDiff_snd.comp hE)
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ := exists_embedding_retraction
    (I := 𝓡∂ 2) (hK.image hx.continuous) (by rintro _ ⟨x, hx, rfl⟩; exact hKi x hx)
  have hxU : ∀ x ∈ K, x.proj.1 ∈ U := fun x h => hKU ⟨x, h, rfl⟩
  set W' : Set (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) := W ∩ π ⁻¹' (𝓡∂ 2).interior F with hW'
  have hW'o : IsOpen W' := hπ.continuousOn.isOpen_inter_preimage hW
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  let g : FramedPoint F → Fin N → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
    (tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) j
      (equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ x).1).2
  have hg : ContMDiff thickeningModel.tangent 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) ∞ g :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ)
      𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ)).comp
      ((hj.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_fst.comp hE))
  let G : FramedPoint F × ℝ → Fin N → EuclideanSpace ℝ (Fin 2) × ℝ := fun z =>
    j z.1.proj.1 + (z.2 * l z.1.proj.1) • g z.1
  have hG : ContMDiff (thickeningModel.tangent.prod 𝓘(ℝ))
      𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) ∞ G :=
    ((hj.comp hx).comp contMDiff_fst).add
      ((contMDiff_snd.mul ((hl.comp hx).comp contMDiff_fst)).smul (hg.comp contMDiff_fst))
  have hG0 : ∀ x : FramedPoint F, G (x, 0) = j x.proj.1 := fun x => by simp [G]
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → ∀ x ∈ K, G (x, s) ∈ W' := by
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, G (x, s) ∈ W' := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
      refine ((hG.continuous.comp continuous_swap).tendsto (0, x)).eventually_mem
        (hW'o.mem_nhds ?_)
      show G (x, 0) ∈ W'
      rw [hG0]
      refine ⟨hjW ⟨_, hxU x hx, rfl⟩, ?_⟩
      show π (j x.proj.1) ∈ (𝓡∂ 2).interior F
      rw [hπj _ (hxU x hx)]
      exact hKi x hx
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ / 2, half_pos hδ, fun s hs => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  let X : FramedPoint F → ℝ → F := fun x s =>
    if x.proj.1 ∈ U then π (G (x, squash δ s)) else x.proj.1
  have hXU : ∀ x : FramedPoint F, x.proj.1 ∈ U → ∀ s, X x s = π (G (x, squash δ s)) :=
    fun x h s => if_pos h
  have hX : ∀ x : FramedPoint F, l x.proj.1 • x.vector.1 = 0 → ∀ s, X x s = x.proj.1 :=
    fun x h s => by
      by_cases hU : x.proj.1 ∈ U
      · let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin N → EuclideanSpace ℝ (Fin 2) × ℝ :=
          mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) j x.proj.1
        have e : (squash δ s * l x.proj.1) • P x.vector.1 = 0 := by
          rw [mul_smul, ← map_smul, h, map_zero, smul_zero]
        rw [hXU x hU]
        refine Eq.trans (congrArg π ?_) (hπj _ hU)
        show j x.proj.1 + (squash δ s * l x.proj.1) • P x.vector.1 = j x.proj.1
        rw [e, add_zero]
      · exact if_neg hU
  refine ⟨fun x s => (X x s, x.proj.2 + s * x.vector.2), fun x h s => Prod.ext (hX x h s) rfl,
    fun x h s => ?_, fun x h => ?_, fun D A hA h => ?_⟩
  · show (𝓡∂ 2).IsInteriorPoint (X x s)
    rw [hXU x (hxU x h)]
    exact (hGδ _ (abs_squash_le hδ s) x h).2
  · have hd : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (X x) 0 L ∧ X x 0 = x.proj.1 ∧
          L 1 = l x.proj.1 • x.vector.1 := by
      rcases h with h | h
      · have h1 : HasDerivAt (fun s => G (x, squash δ s)) ((1 * l x.proj.1) • g x) 0 :=
          (((hasDerivAt_squash_zero δ).mul_const (l x.proj.1)).smul_const (g x)).const_add
            (j x.proj.1)
        have e : G (x, squash δ 0) = j x.proj.1 := by rw [squash_zero, hG0]
        let P : (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          mfderiv 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 2) π (j x.proj.1)
        have h2 : HasMFDerivAt 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 2) π
            (G (x, squash δ 0)) P := by
          rw [e]
          exact ((hπ.contMDiffAt (hW.mem_nhds (hjW ⟨_, hxU x h, rfl⟩))).mdifferentiableAt
            (by simp)).hasMFDerivAt
        refine ⟨P.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 * l x.proj.1) • g x)),
          (HasMFDerivAt.comp (g := π) (0 : ℝ) h2 h1.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun s => hXU x (hxU x h) s), ?_, ?_⟩
        · rw [hXU x (hxU x h), e, hπj _ (hxU x h)]
        · show P ((1 : ℝ) • (1 * l x.proj.1) • g x) = _
          rw [one_smul, one_mul, map_smul]
          exact congrArg (l x.proj.1 • ·)
            (mfderiv_leftInverse_apply hj hU hW hπ hjW hπj (hxU x h) x.vector.1)
      · have h0 : l x.proj.1 • x.vector.1 = 0 := by rw [h, zero_smul]
        exact ⟨0, (hasMFDerivAt_const x.proj.1 (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => hX x h0 s), hX x h0 0, h0.symm⟩
    obtain ⟨L, hL, h0, hL1⟩ := hd
    refine Bundle.TotalSpace.ext (Prod.ext h0 ?_) (heq_of_eq ?_)
    · show x.proj.2 + 0 * x.vector.2 = x.proj.2
      rw [zero_mul, add_zero]
    · have hw := bandWidth_of_fst (t := 0) (b := fun p => (X x p.2, x.proj.2 + p.2 * x.vector.2))
        (z := x.proj.2) (k := x.vector.2) (fun s => rfl) hL
      rwa [hL1] at hw
  · have hA' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun p : ℝ × ℝ => A p.1)
        (D ×ˢ univ) := hA.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1
    have hxA := hx.comp_contMDiffOn hA'
    refine ContMDiffOn.prodMk (fun p hp => ?_) ((contMDiff_snd.comp_contMDiffOn
      (hp.comp_contMDiffOn hA')).add
        (contDiff_snd.contMDiff.contMDiffOn.mul (hk.comp_contMDiffOn hA')))
    rcases h p.1 hp.1 with h | h
    · have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          (fun p : ℝ × ℝ => G (A p.1, squash δ p.2)) (D ×ˢ univ) p :=
        (hG.comp_contMDiffOn (hA'.prodMk
          ((contDiff_squash δ).comp contDiff_snd).contMDiff.contMDiffOn)) p hp
      have h2 := hπ.contMDiffAt (hW.mem_nhds (hGδ _ (abs_squash_le hδ p.2) _ h).1)
      refine (h2.comp_contMDiffWithinAt p h1).congr_of_eventuallyEq ?_ (hXU _ (hxU _ h) _)
      filter_upwards [(hxA p hp).continuousWithinAt.eventually_mem
        (hU.mem_nhds (hxU _ h))] with q hq
      exact hXU _ hq _
    · have h0 : ∀ x : FramedPoint F, l x.proj.1 = 0 → ∀ s, X x s = x.proj.1 := fun x h =>
        hX x (by rw [h, zero_smul])
      refine (hxA p hp).congr_of_eventuallyEq ?_ (h0 _ h.self_of_nhds _)
      filter_upwards [(hxA p hp).continuousWithinAt.eventually h] with q hq
      exact h0 _ hq _

/-! ### The thickenings -/

/-- Smooth periodic bands are a germ when their framed cores are a framed link in the interior. -/
theorem isBandGerm_of_coreFrame {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i))
    (hp : ∀ i s t, c i (s + 1, t) = c i (s, t)) (h : IsFramedLinkBand fun i => coreFrame (c i))
    (hi : ∀ i s, (𝓡∂ 2).IsInteriorPoint (c i (s, 0)).1) : IsBandGerm thickeningModel c := by
  refine OtherBridge.isBandGerm_of_linearIndependent hs hp (fun i t => ?_) h.injective fun i t =>
    (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hi i t) (mem_boundary_thickening.1 hb)
  have e := bandWidth_eq (R := univ) (b := c i) (t := t) (by simp)
    ((hs i).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [mfderivWithin_univ] at e
  have hi := h.independent i t
  rw [show (coreFrame (c i) t).2 = _ from e] at hi
  rw [OtherBridge.coreVel_eq_curveVelocity i (hs i)]
  exact hi

/-- **Common thickenings.**  Finitely many tangles of framed curves are thickened by bands with
transversals that depend only on the framed points. -/
theorem exists_thickening [T2Space F] {ι : Type*} [Finite ι] (α : ι → Canon.Skein.StatedTangle F) :
    ∃ R : FramedPoint F → ℝ → F × ℝ,
      (∀ x : FramedPoint F, x.vector.1 = 0 → ∀ s, R x s = (x.proj.1, x.proj.2 + s * x.vector.2)) ∧
      ∀ k, ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ →
        IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
          (fun i (p : ℝ × ℝ) => R ((α k).loop i p.1) (w * p.2))
          (fun j (p : ℝ × ℝ) => R ((α k).arc j p.1) (w * p.2)) ∧
        IsAlong (α k).loop (α k).arc
          (fun i (p : ℝ × ℝ) => R ((α k).loop i p.1) (w * p.2))
          (fun j (p : ℝ × ℝ) => R ((α k).arc j p.1) (w * p.2)) := by
  obtain ⟨l, hl, hl1, hl0, hside⟩ := exists_cutOff α
  have hb := fun k => (α k).isTangleBand
  have ha : ∀ k j, ContinuousOn (fun t => ((α k).arc j t).proj.1) (Icc 0 1) := fun k j =>
    (contMDiff_fst.comp_contMDiffOn
      ((Bundle.contMDiff_proj _).comp_contMDiffOn ((hb k).smooth j))).continuousOn
  -- the framed points at which the cut-off does not vanish nearby
  let J := fun k (j : Fin (α k).numArcs) =>
    Icc (0 : ℝ) 1 ∩ (fun t => ((α k).arc j t).proj.1) ⁻¹' {x | ∀ᶠ y in 𝓝 x, l y = 0}ᶜ
  set K : Set (FramedPoint F) :=
    ⋃ k, (⋃ i, range ((α k).loop i)) ∪ ⋃ j, (α k).arc j '' J k j with hK
  have hKc : IsCompact K := isCompact_iUnion fun k => (isCompact_iUnion fun i => by
      rw [← ((hb k).loops.periodic i).image_Icc one_pos 0]
      exact isCompact_Icc.image ((hb k).loops.smooth i).continuous).union
    (isCompact_iUnion fun j => (isCompact_Icc.of_isClosed_subset
      ((ha k j).preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_setOfPred_eventually_nhds.isClosed_compl) inter_subset_left).image_of_continuousOn
        (((hb k).smooth j).continuousOn.mono inter_subset_left))
  have hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.proj.1 := by
    intro x hx
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    rcases hx with hx | hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact (hb k).loop_interior i t
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      refine (hb k).arc_interior j t ⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩
      · rintro rfl
        exact ht.2 (hl0 k j false)
      · rintro rfl
        exact ht.2 (hl0 k j true)
  have hKl : ∀ k i t, (α k).loop i t ∈ K := fun k i t =>
    mem_iUnion.2 ⟨k, .inl (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  have hKa : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, (α k).arc j t ∈ K ∨
      ∀ᶠ x in 𝓝 ((α k).arc j t).proj.1, l x = 0 := fun k j t ht => by
    by_cases h : ∀ᶠ x in 𝓝 ((α k).arc j t).proj.1, l x = 0
    · exact .inr h
    · exact .inl (mem_iUnion.2 ⟨k, .inr (mem_iUnion.2 ⟨j, t, ⟨ht, h⟩, rfl⟩)⟩)
  obtain ⟨R, hR0, hRi, hRc, hRs⟩ := exists_transversals hl hKc hKi
  refine ⟨R, fun x h => hR0 x (by rw [h, smul_zero]), fun k => ?_⟩
  set c : Fin (α k).numLoops → ℝ × ℝ → F × ℝ := fun i p => R ((α k).loop i p.1) p.2 with hc
  set a : Fin (α k).numArcs → ℝ × ℝ → F × ℝ := fun j p => R ((α k).arc j p.1) p.2 with ha'
  have hcf : ∀ i t, coreFrame (c i) t = (α k).loop i t := fun i t => by
    refine (hRc _ (.inl (hKl k i t))).trans ?_
    rw [hl1, tilt_one]
  have haf : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      coreFrame (a j) t = tilt (l ((α k).arc j t).proj.1) ((α k).arc j t) := fun j t ht =>
    hRc _ ((hKa k j t ht).imp_right fun h => h.self_of_nhds)
  have hcs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i) := fun i => by
    have := hRs univ ((α k).loop i) ((hb k).loops.smooth i).contMDiffOn fun t _ => .inl (hKl k i t)
    rwa [univ_prod_univ, contMDiffOn_univ] at this
  have has : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun j => hRs _ _ ((hb k).smooth j) (hKa k j)
  have hcb : IsFramedLinkBand fun i => coreFrame (c i) := by
    rw [show (fun i => coreFrame (c i)) = (α k).loop from funext₂ hcf]
    exact (hb k).loops
  have hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a := by
    refine isTangleGerm_of_coreFrame (isBandGerm_of_coreFrame hcs (fun i s t => ?_) hcb
      fun i s => hRi _ (hKl k i s) 0) has (fun j t ht s => ?_) (fun j b s => ?_) ?_
    · exact congrArg (R · t) ((hb k).loops.periodic i s)
    · rcases hKa k j t (Ioo_subset_Icc_self ht) with h | h
      · exact hRi _ h s
      · rw [show a j (t, s) = _ from hR0 _ (by rw [h.self_of_nhds, zero_smul]) s]
        exact (hb k).arc_interior j t ht
    · have e := hR0 _ (by rw [(hl0 k j b).self_of_nhds, zero_smul])
      exact (congrArg Prod.fst (e s)).trans (congrArg Prod.fst (e 0)).symm
    · refine isTangleBand_reframe (hb k) hcb (fun i t => by rw [hcf]) (fun j => ?_)
        (fun j t ht => by rw [haf j t ht, tilt_proj]) (fun j t ht => ?_) fun j b => ?_
      · have hf := contMDiffOn_coreFrame (B := fun _ => a j) (uniqueDiffOn_Icc zero_lt_one)
          ((has j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
        exact hf.comp (f := fun t : ℝ => ((0 : ℝ), t))
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
      · rw [haf j t ht]
        exact (hside k j t ht).right
      · obtain ⟨v, hv, e⟩ := (hb k).vertical j b
        refine ⟨v, hv, ?_⟩
        rw [haf j _ (Canon.Skein.endTime_mem b), tilt_of_eq_zero _ (congrArg Prod.fst e), e]
  have hal : IsAlong (α k).loop (α k).arc c a := by
    refine ⟨fun i t => congrArg (·.proj) (hcf i t), fun j t ht => ?_, fun i t => ?_,
      fun j t ht => ?_⟩
    · exact congrArg (·.proj) (haf j t ht)
    · rw [show bandWidth (c i) t = ((α k).loop i t).vector from
        congrArg FramedPoint.vector (hcf i t)]
      exact isBeside_self.2 ((hb k).loops.independent i t)
    · rw [show bandWidth (a j) t = _ from congrArg FramedPoint.vector (haf j t ht)]
      exact hside k j t ht
  obtain ⟨w₀, hw₀, h⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  refine ⟨w₀, hw₀, fun w hw hle => ?_⟩
  rw [show (fun i (p : ℝ × ℝ) => R ((α k).loop i p.1) (w * p.2)) = thinBand w c from
      funext₂ fun i p => (thinBand_apply w c i p.1 p.2).symm,
    show (fun j (p : ℝ × ℝ) => R ((α k).arc j p.1) (w * p.2)) = thinBand w a from
      funext₂ fun j p => (thinBand_apply w a j p.1 p.2).symm]
  exact ⟨h 0 ⟨le_rfl, zero_le_one⟩ w hw hle, hal.thinBand hg hw⟩

end Links5
