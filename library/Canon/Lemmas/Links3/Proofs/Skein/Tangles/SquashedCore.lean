import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Cores
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.PushFamilies
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Isotopic tangles of bands have isotopic cores

A tangle of bands which leave the boundary transversally has a core, and squashing the heights into
the unit interval turns it into a tangle over the surface.  Its isotopy class depends only on the
isotopy class of the tangle of bands, and a framed tangle is the squashed core of a thickening.

## Main definitions and results

* `Published3.Links.Tangles.squash`: the change of heights.
* `Published3.Links.Tangles.squashedCore`: the squashed core of a tangle of bands.
* `Published3.Links.Tangles.isotopyStep_squashedCore_of_isotopicB`: invariance.
* `Published3.Links.Tangles.IsThickening.exists_squashedCore`: framed tangles are squashed cores.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {X : Set F} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- Transversal ends stay transversal in new parameters. -/
theorem isGood_comp_rectReparam (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (j : Fin m)
    (hg : IsGood (a j)) {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : Skein.IsRectReparam Ψ) : IsGood (a j ∘ Ψ) := by
  rintro ⟨t, s⟩ hp he
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (Ψ (t, s)) :=
    (h.1.2.1 j _ (hΨ.mapsTo hp)).mdifferentiableWithinAt (by simp)
  have h1 := (hd.hasMFDerivWithinAt.comp (t, s) (hΨ.contDiffOn.differentiableOn (by simp) _
    hp).hasFDerivWithinAt.hasMFDerivWithinAt hΨ.mapsTo).mfderivWithin
      (Skein.uniqueDiffOn_bandRect _ hp).uniqueMDiffWithinAt
  set v := fderivWithin ℝ Ψ Skein.bandRect (t, s) (1, 0) with hv
  have h2 : bandVel (a j ∘ Ψ) (t, s) =
      v.1 • bandVel (a j) (Ψ (t, s)) + v.2 • bandAcross (a j) (Ψ (t, s)) :=
    (DFunLike.congr_fun h1 _).trans (band_apply (a j) (Ψ (t, s)) v)
  obtain ⟨d, -, hd'⟩ := exists_bandAcross_eq h j ((hΨ.end_iff _ hp).2 he) (hΨ.mapsTo hp).2
  have h3 : v.1 ≠ 0 := fun h0 => by
    have h4 : (fderivWithin ℝ Ψ Skein.bandRect (t, s) (0, 1)).1 = 0 :=
      (uniqueDiffOn_Icc (by norm_num) s hp.2).eq_deriv _
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (derivWithin_transversal hΨ.contDiffOn hp.2 hp.1))
        ((hasDerivWithinAt_const s _ (Ψ (t, 0)).1).congr_of_mem
          (fun x hx => hΨ.end_fst t he x hx) hp.2)
    refine det_ne_zero_of_injective (hΨ.injective_fderivWithin _ hp) one_ne_zero ?_
    rw [h4, ← hv, h0]
    ring
  rw [h2, show bandAcross (a j) (Ψ (t, s)) = (0, d) from hd']
  have := hg _ (hΨ.mapsTo hp) ((hΨ.end_iff _ hp).2 he)
  simpa using ⟨h3, this⟩

/-- Transversality at the ends depends on the points of the rectangle. -/
theorem isGood_congr {g g' : ℝ × ℝ → F × ℝ} (h : IsGood g) (e : EqOn g' g Skein.bandRect) :
    IsGood g' := fun p hp he => by
  have h1 : bandVel g' p = bandVel g p := DFunLike.congr_fun
    (mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := thickeningModel) (f := g) (f₁ := g') (x := p)
      (s := Skein.bandRect) (fun q hq => e hq) (e hp)) ((1 : ℝ), (0 : ℝ))
  rw [h1]
  exact h p hp he

/-- All parametrisations of a tangle leave the boundary transversally if one does. -/
theorem isGood_of_eq [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (h' : Skein.IsTangleParam (𝓡∂ 2) X c' a')
    (hset : Skein.bandSystemSet c a = Skein.bandSystemSet c' a') (hg : ∀ j, IsGood (a j))
    (j : Fin m') : IsGood (a' j) := by
  obtain ⟨π, ρ, Φ, Ψ, -, -, -, hΨ, -, hΨa⟩ := h'.exists_reparam h hset.symm
  exact isGood_congr (isGood_comp_rectReparam h (ρ j) (hg (ρ j)) (hΨ j))
    fun p hp => (hΨa j p hp).symm

/-- A change of heights from the identity to one with values in the unit interval. -/
def squash (u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * t + Real.smoothTransition u * Real.sigmoid t

/-- It is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ fun q : ℝ × ℝ => squash q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.sigmoid q.2 :=
    (contDiff_sigmoid.of_le le_top).comp contDiff_snd
  exact ((contDiff_const.sub h1).mul contDiff_snd).add (h1.mul h2)

/-- It increases with positive speed. -/
theorem deriv_squash_pos (u t : ℝ) : 0 < deriv (squash u) t := by
  have h : HasDerivAt (squash u) ((1 - Real.smoothTransition u) * 1 +
      Real.smoothTransition u * (Real.sigmoid t * (1 - Real.sigmoid t))) t :=
    ((hasDerivAt_id t).const_mul _).add ((Real.hasDerivAt_sigmoid t).const_mul _)
  rw [h.deriv]
  have h1 := squashSpeed_pos t
  rw [squashSpeed] at h1
  rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · nlinarith [mul_pos h0 h1, Real.smoothTransition.le_one u]

/-- It begins with the identity. -/
theorem squash_zero (t : ℝ) : squash 0 t = t := by simp [squash]

/-- It ends in the unit interval. -/
theorem squash_one_mem (t : ℝ) : squash 1 t ∈ Ioo (0 : ℝ) 1 := by
  simpa [squash] using ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

/-- It keeps the unit interval. -/
theorem squash_mem (u : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : squash u t ∈ Ioo (0 : ℝ) 1 := by
  have := convex_Ioo (0 : ℝ) 1 ht ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
    (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u) (by ring)
  simpa [squash] using this

/-- The velocity over the surface depends on the projection to the surface. -/
theorem fst_bandVel_congr {g g' : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g Skein.bandRect)
    (hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g' Skein.bandRect)
    (e : ∀ q, (g' q).1 = (g q).1) {p : ℝ × ℝ} (hp : p ∈ Skein.bandRect) :
    (bandVel g' p).1 = (bandVel g p).1 := by
  have hv : ∀ {f : ℝ × ℝ → F × ℝ}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f Skein.bandRect →
      (bandVel f p).1 = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (f q).1) Skein.bandRect p
        ((1 : ℝ), (0 : ℝ)) := fun {f} hf => by
    have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_fst
      ((hf p hp).mdifferentiableWithinAt (by simp))
      (Skein.uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
    rw [mfderiv_fst] at hc
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1, 0)) hc).symm
  exact (hv hg').trans ((congrArg (fun k : ℝ × ℝ → F => (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) k
    Skein.bandRect p ((1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2))) (funext e)).trans (hv hg).symm)

variable [IsManifold (𝓡∂ 2) ∞ F]

section Squash

variable (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (u : ℝ)

omit [IsManifold (𝓡∂ 2) ∞ F] in
include h in
/-- A tangle of bands with squashed heights. -/
theorem isTangleParam_squash : Skein.IsTangleParam (𝓡∂ 2) X (fun i => Prod.map id (squash u) ∘ c i)
    fun j => Prod.map id (squash u) ∘ a j :=
  Skein.TangleStack.isTangleParam_push h
    (contDiff_squash.comp (contDiff_const.prodMk contDiff_id)) (deriv_squash_pos u)

omit [IsManifold (𝓡∂ 2) ∞ F] in
include h in
/-- Squashing the heights keeps the velocities over the surface. -/
theorem fst_bandVel_squash (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ Skein.bandRect) :
    (bandVel (Prod.map id (squash u) ∘ a j) p).1 = (bandVel (a j) p).1 :=
  fst_bandVel_congr (h.1.2.1 j) ((isTangleParam_squash h u).1.2.1 j) (fun _ => rfl) hp

omit [IsManifold (𝓡∂ 2) ∞ F] in
include h in
/-- Squashing the heights keeps transversal ends. -/
theorem transverse_squash {j : Fin m} {b : Bool} (hg : (bandVel (a j) (endTime b, 0)).1 0 ≠ 0) :
    (arcVelocity (fun t => (Prod.map id (squash u) ∘ a j) (t, 0)) (endTime b)).1 0 ≠ 0 := by
  have hb : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  rw [arcVelocity_middle ((isTangleParam_squash h u).1.2.1 j) hb,
    fst_bandVel_squash h u j ⟨hb, by norm_num⟩]
  exact hg

end Squash

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The squashed heights of a core. -/
theorem core_squash_mem (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (x : Fin n ⊕ Fin m)
    (t : ℝ) : (core (fun i => Prod.map id (squash 1) ∘ c i) (fun j => Prod.map id (squash 1) ∘ a j)
      x t).2 ∈ Ioo (0 : ℝ) 1 := by
  rcases x with i | j <;> exact squash_one_mem _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A good rectangle is transversal at the ends of its middle line. -/
theorem transverse_of_isGood {g : ℝ × ℝ → F × ℝ} (hg : IsGood g) (b : Bool) :
    (bandVel g (endTime b, 0)).1 0 ≠ 0 :=
  hg _ ⟨by cases b <;> simp [endTime], by norm_num⟩ (by cases b <;> simp [endTime])

/-- The core of a tangle of bands which leave the boundary transversally, with squashed heights. -/
def squashedCore (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg : ∀ j, IsGood (a j)) (σ : Fin m → Bool → ℤˣ) : Canon.Skein.StatedTangle F :=
  coreTangle (isTangleParam_squash h 1)
    (fun j b => transverse_squash h 1 (transverse_of_isGood (hg j) b))
    (fun x t _ => core_squash_mem c a x t) one_pos σ

/-- The squashed core depends on the tangle only. -/
theorem isotopyStep_squashedCore_of_eq [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hg : ∀ j, IsGood (a j))
    (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (hg' : ∀ j, IsGood (a' j))
    (hset : Skein.bandSystemSet c a = Skein.bandSystemSet c' a') {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hends : Skein.bandEnds a σ = Skein.bandEnds a' σ') :
    (squashedCore h hg σ).IsotopyStep (squashedCore h' hg' σ') := by
  refine isotopyStep_coreTangle_of_eq o _ _ ?_ (funext fun l => ?_) ?_ (fun j p hp he => ?_) _ _ _ _
  · rw [Skein.TangleStack.bandSystemSet_comp, Skein.TangleStack.bandSystemSet_comp, hset]
  · rw [Skein.TangleStack.bandEnds_comp, Skein.TangleStack.bandEnds_comp, hends]
  · rw [Skein.TangleStack.bandSystemSet_comp]
    rintro _ ⟨x, -, rfl⟩
    exact squash_one_mem _
  · rw [fst_bandVel_squash h' 1 j hp]
    exact hg' j p hp he

/-- The squashed cores of a smooth family of tangles are isotopic. -/
theorem isotopyStep_squashedCore_of_family {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hd : Skein.IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (C u) (A u))
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, IsGood (A u j)) (σ : Fin m → Bool → ℤˣ)
    (i₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    (squashedCore (h 0 i₀) (hg 0 i₀) σ).IsotopyStep (squashedCore (h 1 i₁) (hg 1 i₁) σ) :=
  isotopyStep_coreTangle_of_family (Skein.TangleStack.isSmoothBandDeformation_push hd
      (Hf := fun _ => squash 1) (contDiff_squash.comp (contDiff_const.prodMk contDiff_snd)))
    (fun u hu => isTangleParam_squash (h u hu) 1)
    (fun u hu j b => transverse_squash (h u hu) 1 (transverse_of_isGood (hg u hu j) b))
    (fun u _ x t _ => core_squash_mem (C u) (A u) x t) σ i₀ i₁

/-- **Isotopic tangles of bands have isotopic cores.** -/
theorem isotopyStep_squashedCore_of_isotopicB [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hg : ∀ j, IsGood (a j))
    (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (hg' : ∀ j, IsGood (a' j))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hiso : (Skein.StatedTangle.ofParam h σ).IsotopicB (Skein.StatedTangle.ofParam h' σ')) :
    (squashedCore h hg σ).IsotopyStep (squashedCore h' hg' σ') := by
  obtain ⟨k, l, C, A, σ₀, hd, hp, e₀, e₁⟩ := hiso
  obtain ⟨P, hPu, hP1, hPp, hP0, -, hPg⟩ := exists_pushFamilies hd hp
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hP0' : ∀ u, P 0 u = A u := fun u => funext (hP0 u)
  have g₀ : ∀ j, IsGood (A 0 j) := isGood_of_eq h (hp 0 i0) (congrArg Prod.fst e₀) hg
  have g₁ : ∀ j, IsGood (A 1 j) := isGood_of_eq h' (hp 1 i1) (congrArg Prod.fst e₁) hg'
  have f₀ := isotopyStep_squashedCore_of_family (hPu 0) (fun δ _ => hPp δ 0 i0)
    (fun δ _ j p hp he => hPg δ 0 i0 j p hp he (.inr (g₀ j p hp he))) σ₀ i0 i1
  have f₁ := isotopyStep_squashedCore_of_family hP1 (fun u hu => hPp 1 u hu)
    (fun u hu j p hp he => hPg 1 u hu j p hp he (.inl one_pos)) σ₀ i0 i1
  have f₂ := isotopyStep_squashedCore_of_family (hPu 1) (fun δ _ => hPp δ 1 i1)
    (fun δ _ j p hp he => hPg δ 1 i1 j p hp he (.inr (g₁ j p hp he))) σ₀ i0 i1
  refine statedStep_trans (isotopyStep_squashedCore_of_eq o h hg _ _ ?_ ?_) (statedStep_trans f₀
    (statedStep_trans f₁ (statedStep_trans (statedStep_symm f₂)
      (statedStep_symm (isotopyStep_squashedCore_of_eq o h' hg' _ _ ?_ ?_)))))
  · rw [hP0']
    exact congrArg Prod.fst e₀
  · rw [hP0']
    exact congrArg Prod.snd e₀
  · rw [hP0']
    exact congrArg Prod.fst e₁
  · rw [hP0']
    exact congrArg Prod.snd e₁

/-- **A framed tangle is the squashed core of a thickening.** -/
theorem IsThickening.exists_squashedCore [T2Space F] {α : Canon.Skein.StatedTangle F}
    {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ} (hT : IsThickening α T) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
      (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hg : ∀ j, IsGood (a j))
      (σ : Fin m → Bool → ℤˣ), T.IsotopicB (Skein.StatedTangle.ofParam h σ) ∧
        α.IsotopyStep (squashedCore h hg σ) := by
  obtain ⟨c, a, h, hT, hal⟩ := hT
  obtain ⟨P, hPu, -, hPp, hP0, hPh, hPg⟩ := exists_pushFamilies
    (Skein.TangleStack.isSmoothBandDeformation_const h.1) fun _ _ => h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 ∧ (endTime b = 0 ∨ endTime b = 1) := fun b => by
    cases b <;> simp [endTime]
  have hP0' : P 0 0 = a := funext (hP0 0)
  have hg : ∀ j, IsGood (P 1 0 j) := fun j p hp he => hPg 1 0 i0 j p hp he (.inl one_pos)
  refine ⟨_, _, c, P 1 0, hPp 1 0 i0, hg, fun j b => α.state (j, b), ⟨_, _, fun _ => c,
    fun δ => P δ 0, _, hPu 0, fun δ _ => hPp δ 0 i0, ?_, rfl⟩, ?_⟩
  · show T.1 = (Skein.bandSystemSet c (P 0 0), Skein.bandEnds (P 0 0) _)
    rw [hP0', hT]
  have htr : ∀ j b, (bandVel (a j) (endTime b, 0)).1 0 ≠ 0 := fun j b => by
    rw [← arcVelocity_middle (h.1.2.1 j) (hend b).1,
      show arcVelocity (fun t => a j (t, 0)) (endTime b) =
        arcVelocity (fun t => (α.arc j t).proj) (endTime b) from
      DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel) (s := Icc 0 1)
        (x := endTime b) (f := fun t => (α.arc j t).proj) (f₁ := fun t => a j (t, 0))
        (fun t ht => hal.arc_core j ht) (hal.arc_core j (hend b).1)) (1 : ℝ)]
    exact α.isTangleBand.transverse j b
  have hh : ∀ δ x, ∀ t ∈ coreDom x, (core (fun i => Prod.map id (squash δ) ∘ c i)
      (fun j => Prod.map id (squash δ) ∘ P δ 0 j) x t).2 ∈ Ioo (0 : ℝ) 1 := by
    rintro δ (i | j) t ht
    · refine squash_mem δ (t := (c i (t, 0)).2) ?_
      rw [hal.loop_core]
      exact α.isTangleBand.loop_height i t
    · refine squash_mem δ (t := (P δ 0 j (t, 0)).2) ?_
      rw [hPh, hal.arc_core j ht]
      exact α.isTangleBand.arc_height j t ht
  have hal' : IsAlong α.loop α.arc (fun i => Prod.map id (squash 0) ∘ c i)
      fun j => Prod.map id (squash 0) ∘ P 0 0 j := by
    have e : ∀ f : ℝ × ℝ → F × ℝ, Prod.map id (squash 0) ∘ f = f := fun f =>
      funext fun p => Prod.ext rfl (squash_zero _)
    simpa only [e, hP0] using hal
  have hfam := isotopyStep_coreTangle_of_family (Skein.TangleStack.isSmoothBandDeformation_push
      (hPu 0) contDiff_squash) (fun δ _ => isTangleParam_squash (hPp δ 0 i0) δ)
    (fun δ _ j b => transverse_squash (hPp δ 0 i0) δ (hPg δ 0 i0 j _ ⟨(hend b).1, by norm_num⟩
      (hend b).2 (.inr (htr j b)))) (fun δ _ => hh δ) (fun j b => α.state (j, b)) i0 i1
  exact statedStep_trans (isotopyStep_coreTangle_of_isAlong (isTangleParam_squash (hPp 0 0 i0) 0)
    hal' _ _) hfam

end Published3.Links.Tangles
