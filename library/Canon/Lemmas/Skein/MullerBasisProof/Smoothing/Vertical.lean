/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.PlanarMoves
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Projection
import Canon.Lemmas.Skein.TangleIsotopyOpens
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Surface.NormalCurve
import Canon.Skein.MullerBasis
import Canon.Skein.VerticalBand

/-!
# A tangle over a simple diagram is vertical up to isotopy

A stated tangle whose projection is a simple diagram and whose bands meet every vertical line in
an interval is isotopic to the vertical bands over smooth curves with the same images. Every band
is the composition of a band of the plane, abscissa and height, with a smooth parametrisation of
its projection; the moves of planar bands then give three families of germs of tangles, which
join the thin bands of the tangle to thin vertical bands.

## Main definitions

* `Skein.MullerSmoothing.lift`: the lift of a curve of the surface to the thickened surface.
* `Skein.MullerSmoothing.stage`: the family of germs of a planar move over a curve.

## Main statements

* `Skein.MullerSmoothing.exists_vertical_of_ordConnected`: the vertical bands of a tangle over a
  simple diagram; their ends lie in the ends of the tangle with the same states.
-/

open Set Filter Function Skein.KRel
open scoped Topology ContDiff Manifold

noncomputable section

namespace Skein.MullerSmoothing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-! ### Planar maps over a curve -/

/-- The map of the plane into the thickened surface over the curve `δ`: the abscissa is read on
the curve, the ordinate is the height. -/
def lift (δ : ℝ → S) (p : ℝ × ℝ) : S × ℝ :=
  (δ p.1, p.2)

/-- A planar map composed with the lift of a smooth map is smooth. -/
theorem contMDiffOn_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ → S}
    {J : Set ℝ} {K : Set V} {g : V → ℝ × ℝ} (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ J)
    (hg : ContDiffOn ℝ ∞ g K) (hmaps : MapsTo (fun p => (g p).1) K J) :
    ContMDiffOn 𝓘(ℝ, V) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => lift δ (g p)) K :=
  (hδ.comp hg.fst.contMDiffOn hmaps).prodMk hg.snd.contMDiffOn

/-- The differential of a planar map over a regular curve is injective exactly when the
differential of the planar map is. -/
theorem injective_mfderivWithin_lift {δ : ℝ → S} {J : Set ℝ} {g : ℝ × ℝ → ℝ × ℝ}
    {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hδ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) δ J (g p).1)
    (hδ0 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) δ J (g p).1 ≠ 0)
    (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) K p) (hg : HasFDerivWithinAt g D K p)
    (hmaps : MapsTo (fun p => (g p).1) K J) :
    Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun p => lift δ (g p)) K p) ↔
      Function.Injective D := by
  set Dδ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) δ J (g p).1 with hDδ
  have hne : Dδ 1 ≠ 0 := fun e => hδ0 (ContinuousLinearMap.ext_ring e)
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (g q).1) K p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) := hg.fst.hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (g q).2) K p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) := hg.snd.hasMFDerivWithinAt
  have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => lift δ (g q)) K p
      ((Dδ.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D)) :=
    (hδ.hasMFDerivWithinAt.comp p h1 fun q hq => hmaps hq).prodMk h2
  rw [h.mfderivWithin hu]
  have happ : ∀ v : ℝ × ℝ, ((Dδ.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D)) v = ((D v).1 • Dδ 1, (D v).2) := fun v => by
    simp [← map_smul]
  refine ⟨fun hi v v' e => hi (((happ v).trans (by rw [e])).trans (happ v').symm),
    fun hi v v' e => hi ?_⟩
  have e' : ((D v).1 • Dδ 1, (D v).2) = ((D v').1 • Dδ 1, (D v').2) :=
    (happ v).symm.trans (Eq.trans e (happ v'))
  exact Prod.ext (smul_left_injective ℝ hne (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2

/-! ### The stages -/

/-- The family of germs of the planar move `G` over the curve `δ`: the time runs smoothly
through `[0, 1]` and the transversal variable is clamped into `[-1, 1]`. -/
def stage (δ : ℝ → S) (G : ℝ → ℝ × ℝ → ℝ × ℝ) (u : ℝ) (p : ℝ × ℝ) : S × ℝ :=
  lift δ (G (Real.smoothTransition u) (p.1, bandClamp p.2))

/-- Near the core the clamp of the transversal variable is the identity. -/
theorem hasFDerivAt_clamp (t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1, bandClamp p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (t, 0) := by
  refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually bandClamp_eventuallyEq] with p hp
  exact Prod.ext rfl hp

/-- **The planar moves of all components give a family of germs of tangles**, as soon as the
ends over one component of the boundary keep distinct heights. -/
theorem isTangleGermFamily_stage {n m : ℕ} {δ : Fin n → ℝ → S} {γ : Fin m → ℝ → S}
    [IsManifold (𝓡∂ 2) ∞ S] (hc : Surface.IsCurveSystem δ)
    (hγ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) (Icc 0 1))
    (hγ0 : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) x ≠ 0)
    (hγb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ∈ (𝓡∂ 2).boundary S ↔ x = 0 ∨ x = 1)
    (hγeq : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      γ k x = γ k' x' → k = k' ∧ x = x')
    (hne : ∀ k i t, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ≠ δ i t)
    {G : Fin n → ℝ → ℝ × ℝ → ℝ × ℝ} (hG : ∀ i, IsStripMove (G i))
    {F : Fin m → ℝ → ℝ × ℝ → ℝ × ℝ} (hF : ∀ k, IsRectMove (F k))
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k k', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ k t) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ k' t') →
        (F k u (t, 0)).2 = (F k' u (t', 0)).2 → k = k' ∧ t = t') :
    IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun u i => stage (δ i) (G i) u)
      (fun u k => stage (γ k) (F k) u) := by
  have hv : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hcl : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, bandClamp p.2) := contDiff_prodMap_bandClamp
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (Real.smoothTransition q.1, q.2.1, bandClamp q.2.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (contDiff_bandClamp.comp contDiff_snd.snd))
  have hmem : ∀ (u : ℝ) (k : Fin m) (t s : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (F k (Real.smoothTransition u) (t, bandClamp s)).1 ∈ Icc (0 : ℝ) 1 := fun u k t s ht =>
    (hF k).mem _ (hv u) _ ⟨ht, bandClamp_mem_Icc s⟩
  have hfst : ∀ (u : ℝ) (k : Fin m) (s : ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
      (F k (Real.smoothTransition u) (t, bandClamp s)).1 = t := by
    rintro u k s t (rfl | ht)
    · exact ((hF k).eq_zero_iff _ (hv u) _ ⟨hend 0 (Or.inl rfl), bandClamp_mem_Icc s⟩).2 rfl
    · obtain rfl : t = 1 := ht
      exact ((hF k).eq_one_iff _ (hv u) _ ⟨hend 1 (Or.inr rfl), bandClamp_mem_Icc s⟩).2 rfl
  have hval : ∀ (u : ℝ) (k : Fin m) (t : ℝ), stage (γ k) (F k) u (t, 0) =
      (γ k (F k (Real.smoothTransition u) (t, 0)).1, (F k (Real.smoothTransition u) (t, 0)).2) :=
    fun u k t => by simp [stage, lift]
  -- the slices of the moves
  have hsG : ∀ i v, ContDiffOn ℝ ∞ (G i v) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun i v =>
    (hG i).contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp => ⟨mem_univ v, hp⟩
  have hsF : ∀ k v, ContDiffOn ℝ ∞ (F k v) bandRect := fun k v =>
    (hF k).contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp => ⟨mem_univ v, hp⟩
  have hsc : ∀ i u, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (stage (δ i) (G i) u) := by
    intro i u
    rw [← contMDiffOn_univ]
    exact contMDiffOn_lift (hc.contMDiff i).contMDiffOn
      ((hsG i _).comp hcl.contDiffOn fun p _ => ⟨mem_univ _, bandClamp_mem_Icc p.2⟩)
      (mapsTo_univ _ _)
  refine ⟨fun i => ?_, fun k => ?_, fun u hu => ⟨⟨fun i => hsc i u, fun i t s => ?_, fun i t => ?_,
    fun i i' t t' e => ?_, fun i t => ?_⟩, fun k => ?_, fun k t ht => ?_,
    fun k k' t ht t' ht' e => ?_, fun i t k x hx e => ?_, fun k t ht s => ?_,
    fun k t ht s => ?_, fun k t ht => ?_, fun k k' t ht t' ht' hcomp hheq => ?_⟩⟩
  · rw [← contMDiffOn_univ]
    exact contMDiffOn_lift (hc.contMDiff i).contMDiffOn
      ((hG i).contDiffOn.comp hφ.contDiffOn fun q _ =>
        ⟨mem_univ _, mem_univ _, bandClamp_mem_Icc q.2.2⟩)
      (mapsTo_univ _ _)
  · exact contMDiffOn_lift (hγ k)
      ((hF k).contDiffOn.comp hφ.contDiffOn fun q hq =>
        ⟨mem_univ _, hq.2.1, bandClamp_mem_Icc q.2.2⟩)
      fun q hq => hmem q.1 k q.2.1 q.2.2 hq.2.1
  · show lift (δ i) (G i _ (t + 1, bandClamp s)) = lift (δ i) (G i _ (t, bandClamp s))
    rw [(hG i).add_one _ t _ (bandClamp_mem_Icc s)]
    simp only [lift, Prod.fst_add, Prod.snd_add, add_zero, (hc.periodic i) _]
  · set v := Real.smoothTransition u
    have hp : ((t, 0) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := ⟨mem_univ _, hI0⟩
    have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => G i v (p.1, bandClamp p.2))
        (fderivWithin ℝ (G i v) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (t, 0)) univ (t, 0) := by
      have h0 : ((fun p : ℝ × ℝ => (p.1, bandClamp p.2)) (t, 0)) = (t, 0) := by simp
      have h1 := ((hsG i v).differentiableOn (by simp) _ hp).hasFDerivWithinAt
      rw [← h0] at h1
      have h2 := h1.comp (t, 0) ((hasFDerivAt_clamp t).hasFDerivWithinAt (s := univ))
        (t := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) fun p _ => ⟨mem_univ _, bandClamp_mem_Icc p.2⟩
      rw [ContinuousLinearMap.comp_id] at h2
      simp only [bandClamp_zero] at h2
      exact h2
    rw [← mfderivWithin_univ]
    refine (injective_mfderivWithin_lift (δ := δ i) (J := univ) ?_ ?_
      (uniqueMDiffWithinAt_univ _) hd (mapsTo_univ _ _)).2
      ((injective_iff_planarJacobian_ne_zero _).2 ((hG i).jacobian_pos v (hv u) t).ne')
    · exact ((hc.contMDiff i).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    · rw [mfderivWithin_univ]
      exact hc.mfderiv_ne_zero i _
  · simp only [stage, bandClamp_zero, lift, Prod.mk.injEq] at e
    obtain ⟨rfl, k, hk⟩ := hc.eq_imp i i' _ _ e.1
    refine ⟨rfl, k, ?_⟩
    set v := Real.smoothTransition u
    have htr : ∀ (x : ℝ) (j : ℤ), G i v (x + j, 0) = G i v (x, 0) + ((j : ℝ), 0) := by
      intro x j
      have hp : Periodic (fun y => G i v (y, 0) - (y, 0)) 1 := fun y => by
        show G i v (y + 1, 0) - (y + 1, 0) = G i v (y, 0) - (y, 0)
        rw [(hG i).add_one v y 0 hI0]
        ext <;> simp
      have h2 := hp.int_mul j x
      simp only [mul_one] at h2
      rw [eq_add_of_sub_eq h2]
      ext <;> simp
      ring
    refine ((hG i).injOn v (hv u) ?_ : t' = t + k)
    show G i v (t', 0) = G i v (t + k, 0)
    rw [htr]
    exact Prod.ext (by simpa using hk) (by simpa using e.2.symm)
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hc.isInteriorPoint i _) (TangleStack.mem_boundary_prod_real_iff.1 hb)
  · exact contMDiffOn_lift (hγ k)
      ((hsF k _).comp hcl.contDiffOn fun p hp => ⟨hp.1, bandClamp_mem_Icc p.2⟩)
      fun p hp => hmem u k p.1 p.2 hp.1
  · set v := Real.smoothTransition u
    have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, hI0⟩
    have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => F k v (p.1, bandClamp p.2))
        (fderivWithin ℝ (F k v) bandRect (t, 0)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) := by
      have h0 : ((fun p : ℝ × ℝ => (p.1, bandClamp p.2)) (t, 0)) = (t, 0) := by simp
      have h1 := ((hsF k v).differentiableOn (by simp) _ hp).hasFDerivWithinAt
      rw [← h0] at h1
      have h2 := h1.comp (t, 0)
        ((hasFDerivAt_clamp t).hasFDerivWithinAt (s := Icc (0 : ℝ) 1 ×ˢ univ))
        (t := bandRect) fun p hp => ⟨hp.1, bandClamp_mem_Icc p.2⟩
      rw [ContinuousLinearMap.comp_id] at h2
      simp only [bandClamp_zero] at h2
      exact h2
    refine (injective_mfderivWithin_lift (δ := γ k) (J := Icc 0 1) ?_ ?_ ?_ hd
      fun p hp => hmem u k p.1 p.2 hp.1).2
      ((injective_iff_planarJacobian_ne_zero _).2 ((hF k).jacobian_pos v (hv u) t ht).ne')
    · exact (hγ k).mdifferentiableOn (by simp) _ (hmem u k t 0 ht)
    · exact hγ0 k _ (hmem u k t 0 ht)
    · exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc one_pos).prod uniqueDiffOn_univ) _ ⟨ht, mem_univ _⟩)
  · simp only [] at e
    rw [hval, hval, Prod.mk.injEq] at e
    obtain ⟨rfl, hx⟩ := hγeq k k' _ (by simpa using hmem u k t 0 ht) _
      (by simpa using hmem u k' t' 0 ht') e.1
    exact ⟨rfl, (hF k).injOn _ (hv u) ht ht' (Prod.ext hx e.2)⟩
  · exact hne k i _ _ (hmem u k x 0 hx) (congrArg Prod.fst e).symm
  · rw [TangleStack.mem_boundary_prod_real_iff]
    show γ k _ ∈ (𝓡∂ 2).boundary S ↔ _
    rw [hγb k _ (hmem u k t s ht), (hF k).eq_zero_iff _ (hv u) _ ⟨ht, bandClamp_mem_Icc s⟩,
      (hF k).eq_one_iff _ (hv u) _ ⟨ht, bandClamp_mem_Icc s⟩]
  · simp only [stage, lift, hfst u k _ t ht, hγb k t (hend t ht)]
    exact ⟨trivial, ht⟩
  · have heq : (fun s => (stage (γ k) (F k) u (t, s)).2) =ᶠ[𝓝 0]
        fun s => (F k (Real.smoothTransition u) (t, s)).2 := by
      filter_upwards [bandClamp_eventuallyEq] with s hs
      simp [stage, lift, hs]
    rw [heq.deriv_eq]
    exact (hF k).deriv_pos _ (hv u) t ht
  · have e1 : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ),
        (stage (γ k) (F k) u (t, 0)).1 = γ k t := fun k t ht => by
      simp only [stage, lift, hfst u k 0 t ht]
    rw [e1 k t ht, e1 k' t' ht'] at hcomp
    refine hh _ (hv u) k k' t ht t' ht' hcomp ?_
    simpa [stage, lift] using hheq

/-! ### Planar models -/

/-- **A closed band as a strip of the plane over its projection**, the transversal variable
reversed if need be so that the Jacobian is positive. -/
theorem exists_strip_model [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (i : Fin n) {δ : ℝ → S} {x : ℝ × ℝ → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ) (hδ0 : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) δ t ≠ 0)
    (hx : ContDiffOn ℝ ∞ x (univ ×ˢ Icc (-1 : ℝ) 1))
    (hx1 : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, x (t + 1, s) = x (t, s) + 1)
    (hcx : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, (c i p).1 = δ (x p))
    (hconn : ∀ X, ((fun p => (c i p).2) ''
      {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | x p = X}).OrdConnected) :
    ∃ (e : ℝ) (g : ℝ × ℝ → ℝ × ℝ), |e| = 1 ∧
      ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, g (t + 1, s) = g (t, s) + (1, 0)) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
        0 < planarJacobian (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) p)) ∧
      InjOn g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ X, ((fun p => (g p).2) ''
        {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected) ∧
      ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, lift δ (g p) = c i (p.1, e * p.2) := by
  set K : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 with hK
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  set g₀ : ℝ × ℝ → ℝ × ℝ := fun p => (x p, (c i p).2) with hg₀def
  have hg₀ : ContDiffOn ℝ ∞ g₀ K :=
    hx.prodMk (contMDiff_snd.comp (hb.1 i)).contDiff.contDiffOn
  have hlift : EqOn (fun p => lift δ (g₀ p)) (c i) K := fun p hp =>
    Prod.ext (hcx p hp).symm rfl
  have hne : ∀ p ∈ K, planarJacobian (fderivWithin ℝ g₀ K p) ≠ 0 := by
    intro p hp
    refine (injective_iff_planarJacobian_ne_zero _).1 ((injective_mfderivWithin_lift (δ := δ)
      (J := univ) ?_ ?_ (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu p hp))
      (hg₀.differentiableOn (by simp) p hp).hasFDerivWithinAt (mapsTo_univ _ _)).1 ?_)
    · exact (hδ.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    · rw [mfderivWithin_univ]
      exact hδ0 _
    · rw [mfderivWithin_congr hlift (hlift hp), mfderivWithin_eq_mfderiv
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu p hp))
        ((hb.1 i).mdifferentiableAt (by simp))]
      exact hb.2.2.1 i p.1 p.2 (abs_le.2 hp.2)
  -- the sign
  obtain ⟨e, he, hpos⟩ : ∃ e : ℝ, |e| = 1 ∧
      ∀ p ∈ K, 0 < e * planarJacobian (fderivWithin ℝ g₀ K p) := by
    have hKc : IsPreconnected K := isPreconnected_univ.prod isPreconnected_Icc
    have hc := continuousOn_planarJacobian uniqueDiffOn_univ hg₀
    by_cases h : ∃ p ∈ K, 0 < planarJacobian (fderivWithin ℝ g₀ K p)
    · obtain ⟨p₀, hp₀, h₀⟩ := h
      refine ⟨1, abs_one, fun p hp => ?_⟩
      rw [one_mul]
      exact planarJacobian_pos_of_pos isPreconnected_univ uniqueDiffOn_univ hg₀ hne hp₀ h₀ p hp
    · simp only [not_exists, not_and, not_lt] at h
      exact ⟨-1, by simp, fun p hp => by
        rw [neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (h p hp) (hne p hp)⟩
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  set φ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hφdef
  have hφ : ∀ p, φ p = (p.1, e * p.2) := fun p => rfl
  have hφK : MapsTo φ K K := fun p hp => by
    refine ⟨mem_univ _, abs_le.1 ?_⟩
    show |e * p.2| ≤ 1
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hp.2
  have hφφ : ∀ p, φ (φ p) = p := fun p => by
    rw [hφ, hφ]
    exact Prod.ext rfl (by show e * (e * p.2) = p.2; rw [← mul_assoc, hee, one_mul])
  have hadd : ∀ (t : ℝ) (k : ℤ), ∀ s ∈ Icc (-1 : ℝ) 1, x (t + k, s) = x (t, s) + k := by
    intro t k s hs
    have hp : Periodic (fun y => x (y, s) - y) 1 := fun y => by
      show x (y + 1, s) - (y + 1) = x (y, s) - y
      rw [hx1 y s hs]
      ring
    have h2 := hp.int_mul k t
    simp only [mul_one] at h2
    linarith
  refine ⟨e, g₀ ∘ φ, he, hg₀.comp φ.contDiff.contDiffOn hφK, fun t s hs => ?_, fun p hp => ?_,
    fun p hp q hq h => ?_, fun X => ?_, fun p hp => hlift (hφK hp)⟩
  · have hs' := (hφK (show (t, s) ∈ K from ⟨mem_univ _, hs⟩)).2
    simp only [comp_apply, hφ, hg₀def, Prod.mk_add_mk, add_zero]
    rw [hx1 t (e * s) hs', hb.2.1 i t]
  · rw [((hg₀.differentiableOn (by simp) _ (hφK hp)).hasFDerivWithinAt.comp p
      φ.hasFDerivWithinAt hφK).fderivWithin (hu p hp)]
    refine lt_of_lt_of_eq (hpos _ (hφK hp)) ?_
    set D := fderivWithin ℝ g₀ K (φ p)
    have h1 : φ (1, 0) = (1, 0) := by simp [hφ]
    have h2 : φ (0, 1) = e • ((0 : ℝ), (1 : ℝ)) := by simp [hφ]
    simp only [planarJacobian, ContinuousLinearMap.comp_apply, h1, h2, map_smul, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  · have h1 : c i (φ p) = c i (φ q) := by
      rw [← hlift (hφK hp), ← hlift (hφK hq)]
      exact congrArg (lift δ) h
    obtain ⟨-, hs, k, hk⟩ := hb.2.2.2.1 i i (φ p).1 (φ p).2 (φ q).1 (φ q).2
      (abs_le.2 (hφK hp).2) (abs_le.2 (hφK hq).2) h1
    have h3 : x (φ p) = x (φ q) := congrArg Prod.fst h
    rw [show φ q = ((φ p).1 + k, (φ p).2) from Prod.ext hk hs.symm,
      hadd _ k _ (hφK hp).2] at h3
    have hk0 : (k : ℝ) = 0 := by
      have e3 : x (φ p) = x ((φ p).1, (φ p).2) := rfl
      linarith
    rw [← hφφ p, ← hφφ q]
    exact congrArg φ (Prod.ext (by rw [hk, hk0, add_zero]) hs)
  · have heq : (fun p => ((g₀ ∘ φ) p).2) '' {p ∈ K | ((g₀ ∘ φ) p).1 = X} =
        (fun p => (c i p).2) '' {p ∈ K | x p = X} := by
      ext h
      constructor
      · rintro ⟨p, ⟨hp, hX⟩, rfl⟩
        exact ⟨φ p, ⟨hφK hp, hX⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hX⟩, rfl⟩
        refine ⟨φ p, ⟨hφK hp, ?_⟩, ?_⟩
        · show x (φ (φ p)) = X
          rw [hφφ]
          exact hX
        · show (c i (φ (φ p))).2 = _
          rw [hφφ]
    rw [heq]
    exact hconn X

/-! ### The vertical bands -/

/-- **Thin vertical bands of a tangle over a simple diagram.**  A stated tangle whose projection
is a simple diagram and whose bands meet every vertical line in an interval is isotopic to the
vertical bands over smooth regular curves which sweep out the diagram, with ends inside the ends
of the tangle with the same states. -/
theorem exists_vertical_of_ordConnected [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    (T : StatedSurfaceTangle (𝓡∂ 2) S) (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) :
    ∃ (n m : ℕ) (c : Fin n → ℝ → S) (γ : Fin m → ℝ → S) (ζ : Fin n → ℝ → ℝ)
      (η : Fin m → ℝ → ℝ) (ρ : ℝ) (σ : Fin m → Bool → ℤˣ)
      (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (c i) (ζ i) ρ)
        (fun k => verticalBand (γ k) (η k) ρ)),
      0 < ρ ∧ Surface.IsCurveSystem c ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) (Icc 0 1)) ∧
      (∀ k, ∀ x ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) x ≠ 0) ∧
      (∀ k, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ∈ (𝓡∂ 2).boundary S ↔ x = 0 ∨ x = 1) ∧
      (∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
        γ k x = γ k' x' → k = k' ∧ x = x') ∧
      (∀ k i t, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ≠ c i t) ∧
      (∀ i, ContDiff ℝ ∞ (ζ i) ∧ Periodic (ζ i) 1) ∧
      (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) ∧
      (⋃ i, range (c i)) ∪ (⋃ k, γ k '' Icc 0 1) = Prod.fst '' T.1.1 ∧
      Quot.mk StatedTangle.IsotopicB T =
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) ∧
      ∀ l, (StatedTangle.ofParam h σ).1.2 l ⊆ T.1.2 l := by
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
  rw [hB] at hD hf
  obtain ⟨hb, hasm, hader, hainj, habd, -⟩ := hp.1
  have hP := hD.1
  choose δ x hδ hδ0 hδper hδeq hδint hδrange hx hx1 hcx hconn using
    fun i => exists_loop_model hp hf hP i
  choose γ y hγ hγ0 hγinj hγb hγimg hy hymaps hy0 hy1 hay hconn' using
    fun k => exists_arc_model hp hf hP k
  have hsys : Surface.IsCurveSystem δ := ⟨hδ, hδper, hδ0, fun i i' t t' e => by
    by_cases hii : i = i'
    · subst hii
      exact ⟨rfl, hδeq i t t' e⟩
    · refine absurd ?_ (Set.disjoint_left.1 (disjoint_fst_bandPiece hp hf
        (Sum.inl_injective.ne hii)) ((hδrange i).subset (mem_range_self t)))
      exact e ▸ (hδrange i').subset (mem_range_self t'), hδint⟩
  have hγeq : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      γ k x = γ k' x' → k = k' ∧ x = x' := by
    intro k k' x hx x' hx' e
    by_cases hkk : k = k'
    · subst hkk
      exact ⟨rfl, hγinj k hx hx' e⟩
    · exact absurd (e ▸ (hγimg k').subset (mem_image_of_mem _ hx'))
        (Set.disjoint_left.1 (disjoint_fst_bandPiece hp hf (Sum.inr_injective.ne hkk))
          ((hγimg k).subset (mem_image_of_mem _ hx)))
  have hne : ∀ k i t, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ≠ δ i t := fun k i t x hx e =>
    Set.disjoint_left.1 (disjoint_fst_bandPiece hp hf Sum.inr_ne_inl)
      ((hγimg k).subset (mem_image_of_mem _ hx)) (e ▸ (hδrange i).subset (mem_range_self t))
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hyend : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, y k (t, s) = t := by
    rintro k t (rfl | ht) s hs
    · exact (hy0 k _ ⟨hend 0 (Or.inl rfl), hs⟩).2 rfl
    · obtain rfl : t = 1 := ht
      exact (hy1 k _ ⟨hend 1 (Or.inr rfl), hs⟩).2 rfl
  have haend : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a k (t, s)).1 = γ k t :=
    fun k t ht s hs => by rw [hay k _ ⟨hend t ht, hs⟩, hyend k t ht s hs]
  -- the planar models of the arcs
  set f : Fin m → ℝ × ℝ → ℝ × ℝ := fun k p => (y k p, (a k p).2) with hfdef
  have hfsm : ∀ k, ContDiffOn ℝ ∞ (f k) bandRect := fun k =>
    (hy k).prodMk (contMDiff_snd.comp_contMDiffOn (hasm k)).contDiffOn
  have hflift : ∀ k, EqOn (fun p => lift (γ k) (f k p)) (a k) bandRect := fun k p hp =>
    Prod.ext (hay k p hp).symm rfl
  have hfd : ∀ k, ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ (f k) bandRect p) := by
    intro k p hp'
    refine (injective_mfderivWithin_lift (δ := γ k) ((hγ k).mdifferentiableOn (by simp) _
      (hymaps k hp')) (hγ0 k _ (hymaps k hp')) (TangleStack.uniqueMDiffOn_bandRect p hp')
      ((hfsm k).differentiableOn (by simp) p hp').hasFDerivWithinAt (hymaps k)).1 ?_
    rw [mfderivWithin_congr (hflift k) (hflift k hp')]
    exact hader k p hp'
  choose η L₀ hL₀ hη hηend hGa using fun k => exists_rect_moves (hfsm k) (hfd k)
    (fun p hp' q hq e => (hainj k k p hp' q hq (by
      rw [← hflift k hp', ← hflift k hq]
      exact congrArg (lift (γ k)) e)).2)
    (hconn' k) (hymaps k) (hy0 k) (hy1 k) (fun t ht => hp.2.2.1 k t ht)
  choose s g hs hsg hsper hspos hsinj hsconn hslift using fun i =>
    exists_strip_model hb i (hδ i) (hδ0 i) (hx i) (hx1 i) (hcx i) (hconn i)
  choose ζ L₁ hL₁ hζ hζper hGc using fun i =>
    exists_strip_moves (hsg i) (hsper i) (hspos i) (hsinj i) (hsconn i)
  -- one slope for all components
  set L : ℝ := (∑ i, L₁ i) + (∑ k, L₀ k) + 1 with hLdef
  have hLi : ∀ i, L₁ i ≤ L := fun i => by
    have h1 := Finset.single_le_sum (fun j _ => (hL₁ j).le) (Finset.mem_univ i)
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hL₀ j).le
    linarith
  have hLk : ∀ k, L₀ k ≤ L := fun k => by
    have h1 := Finset.single_le_sum (fun j _ => (hL₀ j).le) (Finset.mem_univ k)
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hL₁ j).le
    linarith
  have hLpos : 0 < L := by
    have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hL₀ j).le
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hL₁ j).le
    linarith
  choose C₁ C₂ C₃ hC₁ hC₂ hC₃ hC10 hC20 hC30 hC31 using fun i => hGc i L (hLi i)
  choose A₁ A₂ A₃ hA₁ hA₂ hA₃ hA10 hA20 hA30 hA31 he₁ he₂ he₃ using fun k => hGa k L (hLk k)
  -- the end heights stay in the ends of the tangle
  have hhc : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ z ∈ Icc (a k (t, -1)).2 (a k (t, 1)).2,
      ∃ s ∈ Icc (-1 : ℝ) 1, (a k (t, s)).2 = z := by
    intro k t ht z hz
    exact intermediate_value_Icc (by norm_num) ((hasm k).continuousOn.snd.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hend t ht, hs⟩) hz
  have hsep : ∀ k k', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), ∀ z z' : ℝ,
      z ∈ (fun s => (a k (t, s)).2) '' Icc (-1) 1 →
      z' ∈ (fun s => (a k' (t', s)).2) '' Icc (-1) 1 →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ k t) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ k' t') →
        z = z' → k = k' ∧ t = t' := by
    rintro k k' t ht t' ht' _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩ hcc hz
    have hpq := hp.2.2.2 (a k (t, r)) (Or.inr (mem_iUnion.2 ⟨k, _, ⟨hend t ht, hr⟩, rfl⟩))
      (a k' (t', r')) (Or.inr (mem_iUnion.2 ⟨k', _, ⟨hend t' ht', hr'⟩, rfl⟩))
      ((habd k _ ⟨hend t ht, hr⟩).2 ht) ((habd k' _ ⟨hend t' ht', hr'⟩).2 ht')
      (by rwa [haend k t ht r hr, haend k' t' ht' r' hr']) hz
    obtain ⟨h1, h2⟩ := hainj k k' _ ⟨hend t ht, hr⟩ _ ⟨hend t' ht', hr'⟩ hpq
    exact ⟨h1, congrArg Prod.fst h2⟩
  have hηmem : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ),
      η k t ∈ (fun s => (a k (t, s)).2) '' Icc (-1) 1 := fun k t ht =>
    hhc k t ht _ ⟨(hηend k t ht).1.le, (hηend k t ht).2.le⟩
  have F₁ := isTangleGermFamily_stage hsys hγ hγ0 hγb hγeq hne hC₁ hA₁
    fun u hu k k' t ht t' ht' hcc e => hsep k k' t ht t' ht' _ _
      ⟨0, hI0, (he₁ k u hu t ht).symm⟩ ⟨0, hI0, (he₁ k' u hu t' ht').symm⟩ hcc e
  have F₂ := isTangleGermFamily_stage hsys hγ hγ0 hγb hγeq hne hC₂ hA₂
    fun u hu k k' t ht t' ht' hcc e => hsep k k' t ht t' ht' _ _
      (he₂ k u hu t ht) (he₂ k' u hu t' ht') hcc e
  have F₃ := isTangleGermFamily_stage hsys hγ hγ0 hγb hγeq hne hC₃ hA₃
    fun u hu k k' t ht t' ht' hcc e => hsep k k' t ht t' ht' _ _
      (by rw [he₃ k u hu t ht]; exact hηmem k t ht)
      (by rw [he₃ k' u hu t' ht']; exact hηmem k' t' ht') hcc e
  have hlink : ∀ {k : ℕ} (δ : Fin k → ℝ → S) (G G' : Fin k → ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ i, G' i 0 = G i 1) →
        (fun i => stage (δ i) (G' i) 0) = fun i => stage (δ i) (G i) 1 :=
    fun δ G G' h => by
      funext i p
      simp [stage, h, Real.smoothTransition.zero, Real.smoothTransition.one]
  have e₁ := F₁.thinIsotopic (L := ℤˣ)
  have e₂ := F₂.thinIsotopic (L := ℤˣ)
  have e₃ := F₃.thinIsotopic (L := ℤˣ)
  rw [hlink δ C₁ C₂ hC20, hlink γ A₁ A₂ hA20] at e₂
  rw [hlink δ C₂ C₃ hC30, hlink γ A₂ A₃ hA30] at e₃
  have g₁ : IsTangleGerm (𝓡∂ 2) _ (fun i => stage (δ i) (C₁ i) 1)
      (fun k => stage (γ k) (A₁ k) 1) := F₁.isTangleGerm ⟨zero_le_one, le_rfl⟩
  have g₂ : IsTangleGerm (𝓡∂ 2) _ (fun i => stage (δ i) (C₂ i) 1)
      (fun k => stage (γ k) (A₂ k) 1) := F₂.isTangleGerm ⟨zero_le_one, le_rfl⟩
  obtain ⟨w₀, hw₀, hiso⟩ := (e₁.trans g₁ e₂).trans g₂ e₃
  obtain ⟨ε₀, hε₀, hT₀⟩ := F₁.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε₁, hε₁, hT₁⟩ := F₃.exists_pos_forall_isTangleParam_thinBand
  -- the width
  obtain ⟨w, ⟨⟨⟨hw, hw0⟩, hw2⟩, ⟨hwε₀, hwε₁⟩⟩, hwη⟩ : ∃ w : ℝ,
      (((0 < w ∧ w ≤ w₀) ∧ w ≤ 1 / 4) ∧ w ≤ ε₀ ∧ w ≤ ε₁) ∧
      ∀ k, ∀ t ∈ ({0, 1} : Set ℝ),
        (a k (t, -1)).2 + L * w ≤ η k t ∧ η k t + L * w ≤ (a k (t, 1)).2 := by
    have hsmall : ∀ b : ℝ, 0 < b → ∀ᶠ w in 𝓝[>] (0 : ℝ), w ≤ b := fun b hb =>
      nhdsWithin_le_nhds (Iic_mem_nhds hb)
    have htend : Tendsto (fun w => L * w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun w => L * w) (𝓝 (0 : ℝ)) (𝓝 (L * 0)) :=
        tendsto_id.const_mul L
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hη' : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (a k (t, -1)).2 + L * w ≤ η k t ∧ η k t + L * w ≤ (a k (t, 1)).2 := by
      intro k t ht
      filter_upwards [htend.eventually (Iic_mem_nhds
          (show 0 < η k t - (a k (t, -1)).2 from sub_pos.2 (hηend k t ht).1)),
        htend.eventually (Iic_mem_nhds
          (show 0 < (a k (t, 1)).2 - η k t from sub_pos.2 (hηend k t ht).2))] with w h1 h2
      exact ⟨by linarith, by linarith⟩
    exact Eventually.exists (((((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hsmall w₀ hw₀)).and (hsmall (1 / 4) (by norm_num))).and
        ((hsmall ε₀ hε₀).and (hsmall ε₁ hε₁))).and
      (eventually_all.2 fun k => (toFinite ({0, 1} : Set ℝ)).eventually_all.2 (hη' k)))
  have hbc : ∀ r : ℝ, |r| ≤ 2 → bandClamp (w * r) = w * r := fun r hr => by
    refine bandClamp_of_abs_le ?_
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_mul hw2 hr (abs_nonneg r) (by norm_num)).trans (by norm_num)
  have h12 : ∀ {r : ℝ}, |r| ≤ 1 → |r| ≤ 2 := fun hr => hr.trans one_le_two
  have hwI : ∀ r : ℝ, |r| ≤ 1 → w * r ∈ Icc (-1 : ℝ) 1 := fun r hr =>
    hbc r (h12 hr) ▸ bandClamp_mem_Icc _
  -- the first bands are the thin bands of the tangle
  obtain ⟨h', hT'⟩ := hp.exists_isotopicB_thinBand_clampArc σ (T := T) (Prod.ext hB he) hw
    (hw2.trans (by norm_num))
  have hstartA : ∀ k, ∀ p ∈ bandRect,
      thinBand w (fun k => stage (γ k) (A₁ k) 0) k p = thinBand w (clampArc a) k p := by
    rintro k ⟨t, r⟩ ⟨ht, hr⟩
    rw [thinBand_apply, thinBand_apply, clampArc_apply]
    simp only [stage, Real.smoothTransition.zero, hA10]
    exact hflift k ⟨ht, bandClamp_mem_Icc _⟩
  have hstartC : bandSet (thinBand w fun i => stage (δ i) (C₁ i) 0) = bandSet (thinBand w c) := by
    have hval : ∀ i t r, |r| ≤ 1 → thinBand w (fun i => stage (δ i) (C₁ i) 0) i (t, r) =
        thinBand w c i (t, s i * r) := fun i t r hr => by
      rw [thinBand_apply, thinBand_apply]
      simp only [stage, Real.smoothTransition.zero, hC10, hbc r (h12 hr)]
      rw [hslift i (t, w * r) ⟨mem_univ _, hwI r hr⟩, mul_left_comm]
    have habs : ∀ i r, |r| ≤ 1 → |s i * r| ≤ 1 := fun i r hr => by
      rwa [abs_mul, hs i, one_mul]
    ext z
    constructor
    · rintro ⟨i, t, r, hr, rfl⟩
      exact ⟨i, t, s i * r, habs i r hr, (hval i t r hr).symm⟩
    · rintro ⟨i, t, r, hr, rfl⟩
      refine ⟨i, t, s i * r, habs i r hr, ?_⟩
      rw [hval i t _ (habs i r hr), ← mul_assoc, ← abs_mul_abs_self (s i), hs i, one_mul, one_mul]
  have hP₀ := hT₀ 0 ⟨le_rfl, zero_le_one⟩ w hw hwε₀
  have hstart : StatedTangle.ofParam h' σ = StatedTangle.ofParam hP₀ σ := Subtype.ext (by
    simp only [StatedTangle.ofParam_val, bandSystemSet, hstartC, arcBandSet_congr hstartA,
      bandEnds_congr hstartA])
  -- the last bands are vertical
  have hP₁ := hT₁ 1 ⟨zero_le_one, le_rfl⟩ w hw hwε₁
  have hendA : ∀ k, ∀ p ∈ bandRect, verticalBand (γ k) (η k) (L * w) p =
      thinBand w (fun k => stage (γ k) (A₃ k) 1) k p := by
    rintro k ⟨t, r⟩ ⟨ht, hr⟩
    rw [thinBand_apply]
    simp only [stage, Real.smoothTransition.one, hA31, hbc r (h12 (abs_le.2 hr)), lift,
      verticalBand, mul_assoc]
  have hvalC : ∀ i t r, |r| ≤ 2 → verticalBand (δ i) (ζ i) (L * w) (t, r) =
      thinBand w (fun i => stage (δ i) (C₃ i) 1) i (t, r) := fun i t r hr => by
    rw [thinBand_apply]
    simp only [stage, Real.smoothTransition.one, hC31, hbc r hr, lift, verticalBand, mul_assoc]
  have hendC : bandSet (fun i => verticalBand (δ i) (ζ i) (L * w)) =
      bandSet (thinBand w fun i => stage (δ i) (C₃ i) 1) := by
    ext z
    constructor <;> rintro ⟨i, t, r, hr, rfl⟩
    · exact ⟨i, t, r, hr, (hvalC i t r (h12 hr)).symm⟩
    · exact ⟨i, t, r, hr, hvalC i t r (h12 hr)⟩
  have hvert : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun i => verticalBand (δ i) (ζ i) (L * w))
      (fun k => verticalBand (γ k) (η k) (L * w)) := by
    refine (hP₁.congr_arcs hendA).congr_closed ?_ hendC
    refine hP₁.1.1.congr_of_eqOn (U := {r : ℝ | |r| < 2})
      (isOpen_lt continuous_abs continuous_const) (fun r hr => hr.trans_lt one_lt_two)
      (fun i => ((hδ i).comp contDiff_fst.contMDiff).prodMk
        (((hζ i).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).contMDiff)
      (fun i t r => ?_) fun i t r hr => hvalC i t r hr.le
    simp only [verticalBand, (hδper i) t, (hζper i) t]
  refine ⟨n, m, δ, γ, ζ, η, L * w, σ, hvert, mul_pos hLpos hw, hsys, hγ, hγ0, hγb, hγeq, hne,
    fun i => ⟨hζ i, hζper i⟩, hη, ?_, Quot.sound (hT'.trans ?_), fun l z hz => ?_⟩
  · rw [hB, ← iUnion_bandPiece, image_iUnion, iUnion_sum]
    simp only [hδrange, hγimg]
  · rw [hstart]
    refine hiso w hw hw0 σ _ _ rfl ?_
    simp only [StatedTangle.ofParam_val, bandSystemSet, hendC, arcBandSet_congr hendA,
      bandEnds_congr hendA]
  · rw [he]
    obtain ⟨k, r, hr, hz⟩ := hz
    have key : ∀ t ∈ ({0, 1} : Set ℝ), ∃ r' ∈ Icc (-1 : ℝ) 1,
        a k (t, r') = verticalBand (γ k) (η k) (L * w) (t, r) := by
      intro t ht
      obtain ⟨r', hr', e⟩ := hhc k t ht (η k t + L * w * r) (by
        obtain ⟨h1, h2⟩ := hwη k t ht
        have := abs_le.2 hr
        have h3 : |L * w * r| ≤ L * w := by
          rw [abs_mul, abs_of_pos (mul_pos hLpos hw)]
          exact mul_le_of_le_one_right (mul_pos hLpos hw).le this
        obtain ⟨h4, h5⟩ := abs_le.1 h3
        exact ⟨by linarith, by linarith⟩)
      exact ⟨r', hr', Prod.ext (haend k t ht r' hr') e⟩
    rcases hz with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · obtain ⟨r', hr', e⟩ := key 0 (Or.inl rfl)
      exact ⟨k, r', hr', Or.inl ⟨hl, e⟩⟩
    · obtain ⟨r', hr', e⟩ := key 1 (Or.inr rfl)
      exact ⟨k, r', hr', Or.inr ⟨hl, e⟩⟩

end Skein.MullerSmoothing
