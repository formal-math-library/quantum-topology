/-
Turns of composite fields through the second circles of the seams.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Pieces
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamComposite

/-!
# Turning composites through the second circle

Near a middle torus a composite of outward fields can be turned towards the second circle of the
first side without acquiring zeros.  In the coordinates of matched data both turns and the
direction along the seam are constant vectors.

## Main definitions

* `SeibergWitten.TorsionSide.secondTurn`: the field turning the second circle.
* `SeibergWitten.TorsionSide.TorusCut.secondPart`: the turns, cut off near the middle tori.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsSeamComposite.exists_add_secondPart_eq`: coordinates.
* `SeibergWitten.TorsionSide.TorusCut.add_secondPart_ne_zero`: no zeros appear.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

attribute [local instance] finrank_real_complex_fact'

/-- The field turning the second circle of a thickened torus. -/
def secondTurn (p : Torus × ℝ) : TangentSpace endModel p :=
  ((0, (circleDirection p.1.2 : EuclideanSpace ℝ (Fin 1))), 0)

theorem contMDiff_secondTurn :
    ContMDiff endModel endModel.tangent ∞
      fun p => (⟨p, secondTurn p⟩ : TangentBundle endModel (Torus × ℝ)) :=
  contMDiff_equivTangentBundleProd_symm.comp
    ((((contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_fst).prodMk
        (contMDiff_circleDirection.comp contMDiff_snd)))).comp contMDiff_fst).prodMk
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_snd))

/-- The derivative of a circle turned at speed `2π`. -/
private theorem hasMFDerivAt_turn (a : Circle) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => a * Circle.exp (2 * Real.pi * s)) 0
      ((mfderiv 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) 0).comp
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ)) := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t => a * Circle.exp t) (2 * Real.pi * 0)
      (mfderiv 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) 0) := by
    rw [mul_zero]
    exact ((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  exact hf.comp 0 (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_mul _))

/-- The cover carries the first two coordinate vectors to turns of the circles at speed `2π`. -/
private theorem mfderiv_torusCover_single (y : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y (Pi.single 0 1) =
        (2 * Real.pi) • firstTurn (torusCover y) ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y (Pi.single 1 1) =
        (2 * Real.pi) • secondTurn (torusCover y) := by
  have key : ∀ (k : Fin 3) (γ : ℝ → Torus × ℝ)
      (D : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace endModel (γ 0)),
      (torusCover ∘ fun s : ℝ => y + s • (Pi.single k 1 : Fin 3 → ℝ)) = γ →
      HasMFDerivAt 𝓘(ℝ, ℝ) endModel γ 0 D →
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y (Pi.single k 1) :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = D (1 : ℝ) := by
    intro k γ D hfun hD
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (fun s : ℝ => y + s • (Pi.single k 1 : Fin 3 → ℝ)) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single k 1 : Fin 3 → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        ((ContinuousLinearMap.toSpanSingleton ℝ (Pi.single k 1 : Fin 3 → ℝ)).hasFDerivAt.const_add
          y)
    have hT : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover
        ((fun s : ℝ => y + s • (Pi.single k 1 : Fin 3 → ℝ)) 0)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y) := by
      rw [show (fun s : ℝ => y + s • (Pi.single k 1 : Fin 3 → ℝ)) 0 = y by simp]
      exact (contMDiff_torusCover.mdifferentiableAt (by simp)).hasMFDerivAt
    subst hfun
    refine Eq.trans ?_ (DFunLike.congr_fun (hasMFDerivAt_unique (hT.comp 0 hγ) hD) (1 : ℝ))
    exact congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y)
      (one_smul ℝ (Pi.single k 1 : Fin 3 → ℝ)).symm
  refine ⟨?_, ?_⟩
  · refine (key 0 (fun s => (((torusCover y).1.1 * Circle.exp (2 * Real.pi * s),
      (torusCover y).1.2), (torusCover y).2)) _ (funext fun s => ?_)
      (((hasMFDerivAt_turn _).prodMk (hasMFDerivAt_const _ _)).prodMk
        (hasMFDerivAt_const _ _))).trans ?_
    · simp [torusCover, mul_add, Circle.exp_add]
    · refine Prod.ext (Prod.ext ?_
        (smul_zero (A := EuclideanSpace ℝ (Fin 1)) (2 * Real.pi)).symm)
        (mul_zero (2 * Real.pi)).symm
      show mfderiv 𝓘(ℝ) (𝓡 1) (fun t => (torusCover y).1.1 * Circle.exp t) 0
        ((2 * Real.pi) • (1 : ℝ)) = _
      exact map_smul _ _ _
  · refine (key 1 (fun s => (((torusCover y).1.1,
      (torusCover y).1.2 * Circle.exp (2 * Real.pi * s)), (torusCover y).2)) _ (funext fun s => ?_)
      (((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_turn _)).prodMk
        (hasMFDerivAt_const _ _))).trans ?_
    · simp [torusCover, mul_add, Circle.exp_add]
    · refine Prod.ext (Prod.ext ?_ ?_) (mul_zero (2 * Real.pi)).symm
      · exact (smul_zero (A := EuclideanSpace ℝ (Fin 1)) (2 * Real.pi)).symm
      · show mfderiv 𝓘(ℝ) (𝓡 1) (fun t => (torusCover y).1.2 * Circle.exp t) 0
          ((2 * Real.pi) • (1 : ℝ)) = _
        exact map_smul _ _ _

/-- A combination of the turns and of the direction along the line is an image under the cover. -/
theorem mfderiv_torusCover_apply (y v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y v =
      (2 * Real.pi * v 0) • firstTurn (torusCover y) +
        (2 * Real.pi * v 1) • secondTurn (torusCover y) + v 2 • endDirection (torusCover y) := by
  have h : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    funext k
    fin_cases k <;> simp
  set D := mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y with hD
  have he := congrArg D h
  refine he.trans ?_
  refine (map_add D _ _).trans (congrArg₂ (· + ·) ((map_add D _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    ((map_smul D _ _).trans (congrArg (v 2 • ·) (mfderiv_torusCover_single_two y))))
  · refine (map_smul D _ _).trans ?_
    rw [hD, (mfderiv_torusCover_single y).1, smul_smul, mul_comm]
  · refine (map_smul D _ _).trans ?_
    rw [hD, (mfderiv_torusCover_single y).2, smul_smul, mul_comm]

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- A seam in its chart and in the coordinates of the datum. -/
theorem exists_torusCover_endCoord (k : Fin C.numSeams) (p : Torus × ℝ) :
    ∃ y, torusCover ((d (C.side (k, false)).1).endCoord (C.side (k, false)).2 y) = p ∧
      y 2 = p.2 := by
  obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover p
  refine ⟨((d _).endCoord (C.side (k, false)).2).symm v, by simp, ?_⟩
  have := (d _).endCoord_two (C.side (k, false)).2 (((d _).endCoord (C.side (k, false)).2).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  exact this.symm

variable (C) in
/-- Turns through the second circles near the middle tori. -/
def secondPart (σ : Fin C.numSeams → ℝ) : M.Field := fun x =>
  ∑ k, pushFieldZero (C.seamChart k) (fun p => (σ k * seamBump p.2) • secondTurn p) x

variable (C) in
theorem contMDiff_secondPart (σ : Fin C.numSeams → ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, C.secondPart σ x⟩ : TangentBundle (𝓡 3) M.carrier) :=
  ContMDiff.sum_section fun k _ =>
    contMDiff_pushFieldZero (C.isLocalDiffeomorph_seamChart k) (C.injective_seamChart k)
      (ContMDiff.smul_section (contMDiff_const.mul (seamBump.contDiff.contMDiff.comp
        contMDiff_snd)) contMDiff_secondTurn) (K := (univ : Set Torus) ×ˢ Icc (-1 : ℝ) 1)
      (isCompact_univ.prod isCompact_Icc) fun p hp => by
        have : 1 ≤ |p.2| := by
          by_contra hlt
          exact hp ⟨trivial, abs_le.1 (not_le.1 hlt).le⟩
        rw [seamBump.zero_of_le_dist (by simpa [seamBump] using this)]
        simp

/-- The turn on a seam. -/
theorem secondPart_seamChart (h : C.IsMatched d r) (σ : Fin C.numSeams → ℝ) (k : Fin C.numSeams)
    (p : Torus × ℝ) :
    C.secondPart σ (C.seamChart k p) = mfderiv endModel (𝓡 3) (C.seamChart k) p
      ((σ k * seamBump p.2) • secondTurn p) := by
  rw [secondPart, Finset.sum_eq_single k, pushFieldZero_apply (C.injective_seamChart k)]
  · intro l _ hl
    refine pushFieldZero_of_notMem_range _ ?_
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl, -⟩ := exists_torusCover_endCoord (d := d) k p
    obtain ⟨z, rfl, -⟩ := exists_torusCover_endCoord (d := d) l q
    exact hl (h.eq_of_seamCollar_eq (hq : C.seamCollar d l z = C.seamCollar d k y))
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- Below the seams there is no turn. -/
theorem secondPart_incl (h : C.IsMatched d r) (σ : Fin C.numSeams → ℝ) (a : ι)
    {z : (P a).carrier} (hz : ∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}) :
    C.secondPart σ (C.incl a z) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hr : C.incl a z ∈ range (C.seamChart k)
  · obtain ⟨p, hp⟩ := hr
    rw [← hp, pushFieldZero_apply (C.injective_seamChart k)]
    suffices 1 ≤ |p.2| by
      rw [seamBump.zero_of_le_dist (by simpa [seamBump] using this)]
      simp
    by_contra hlt
    push Not at hlt
    obtain ⟨y, rfl, hy2⟩ := exists_torusCover_endCoord (d := d) k p
    change C.seamCollar d k y = C.incl a z at hp
    rw [← hy2] at hlt
    have hinner : z ∈ (P a).inner := fun hm => by
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hm
      exact hz i ⟨q, le_trans (by norm_num : (-1 : ℝ) ≤ 0) hq, e⟩
    have hside : ∀ c w, w 2 < 0 → -1 < w 2 → C.sideMap d (k, c) w ≠ C.incl a z :=
      fun c w hw hw1 he => by
        have ha := C.eq_of_incl_eq _ _ _ (sideMap_mem_inner (d := d) (k, c) hw) _ hinner he
        subst ha
        refine hz _ ⟨_, ?_, (C.isOpenEmbedding_incl _).injective he⟩
        show -1 ≤ (d _).endCoord (C.side (k, c)).2 w 2
        rw [(d _).endCoord_two]
        exact hw1.le
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    rcases lt_trichotomy (y 2) 0 with hy | hy | hy
    · exact hside false y hy hlo hp
    · obtain ⟨q, hq, e'⟩ := sideMap_eq_incl_torusEnd (C := C) (d := d) (k, false) y
      exact C.incl_ne_middle a z hinner k q (hq.trans hy) (hp.symm.trans e')
    · exact hside true (seamFlip y) (by simpa [seamFlip] using hy)
        (by simp only [seamFlip, Matrix.cons_val]; linarith)
        ((h.seamCollar_eq_sideMap_true k y).symm.trans hp)
  · exact pushFieldZero_of_notMem_range _ hr

/-- A point is below height `-1` in a piece or within distance one of a middle torus. -/
theorem IsMatched.exists_low_or_seamCollar (h : C.IsMatched d r) (x : M.carrier) :
    (∃ a z, (∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}) ∧ C.incl a z = x) ∨
      ∃ k y, |y 2| ≤ 1 ∧ C.seamCollar d k y = x := by
  rcases C.cover x with ⟨a, z, hz, rfl⟩ | ⟨k, p, hp, rfl⟩
  · by_cases hhigh : ∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}
    · exact Or.inl ⟨a, z, hhigh, rfl⟩
    push Not at hhigh
    obtain ⟨i, p, hp, rfl⟩ := hhigh
    have hp0 : p.2 < 0 := ((P a).torusEnd_mem_inner_iff i p).1 hz
    obtain ⟨⟨k, c⟩, hs⟩ := C.side.surjective ⟨a, i⟩
    have key : ∀ τ : Σ a, Fin (P a).numEnds, C.side (k, c) = τ → ∀ q : Torus × ℝ,
        ∃ w, w 2 = q.2 ∧ C.sideMap d (k, c) w = C.incl τ.1 ((P _).torusEnd τ.2 q) :=
      fun τ hτ q => by
        subst hτ
        obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover q
        refine ⟨((d _).endCoord (C.side (k, c)).2).symm v, ?_, ?_⟩
        · have := (d _).endCoord_two (C.side (k, c)).2
            (((d _).endCoord (C.side (k, c)).2).symm v)
          rw [ContinuousLinearEquiv.apply_symm_apply] at this
          exact this.symm
        · simp [sideMap, TorusManifold.endMap, TorusManifold.endCollar]
    obtain ⟨w, hw, e⟩ := key ⟨a, i⟩ hs p
    refine Or.inr ⟨k, if c then seamFlip w else w, ?_, ?_⟩
    · cases c <;> simp [seamFlip, hw, abs_le] <;> constructor <;>
        linarith [show -1 ≤ p.2 from hp]
    · cases c
      · exact e
      · simp only [if_true]
        rw [h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]
        exact e
  · obtain ⟨y, hy, hy2⟩ := exists_torusCover_endCoord (d := d) k p
    refine Or.inr ⟨k, y, by simp [hy2, hp], ?_⟩
    show C.seamChart k (torusCover _) = _
    rw [hy]
    rfl

/-- A composite with turns through the second circle in the coordinates of a seam. -/
theorem IsSeamComposite.exists_add_secondPart_eq (h : C.IsMatched d r)
    {Q : ∀ a, (P a).OutwardField} {W : M.Field} (hW : C.IsSeamComposite Q W)
    (σ : Fin C.numSeams → ℝ) (k : Fin C.numSeams) {y : Fin 3 → ℝ} (hy : |y 2| ≤ 1) :
    ∃ a B : ℝ, 0 ≤ B ∧ a * y 2 ≤ 0 ∧ (1 / 2 ≤ |y 2| → a ≠ 0) ∧ ∀ s : ℝ,
      W (C.seamCollar d k y) + s • C.secondPart σ (C.seamCollar d k y) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y
          (((d _).endCoord (C.side (k, false)).2).symm
            ![B / (2 * Real.pi), s * (σ k * seamBump (y 2)) / (2 * Real.pi), a]) := by
  set A := (d (C.side (k, false)).1).endCoord (C.side (k, false)).2 with hA
  have hp2 : (torusCover (A y)).2 = y 2 := (d _).endCoord_two _ y
  obtain ⟨a, B, hB, ha, ha', hWk⟩ := hW.apply_seamChart k (torusCover (A y)) (by rwa [hp2])
  rw [hp2] at ha ha'
  refine ⟨a, B, hB, ha, ha', fun s => ?_⟩
  rw [show C.seamCollar d k y = C.seamChart k (torusCover (A y)) from rfl, hWk,
    secondPart_seamChart h, hp2]
  have hd := ((C.isLocalDiffeomorph_seamChart k _).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp y ((contMDiff_torusCover.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp y
        (hasMFDerivAt_iff_hasFDerivAt.2 (A.toContinuousLinearMap.hasFDerivAt (x := y))))
  rw [show C.seamCollar d k = C.seamChart k ∘ torusCover ∘ A from rfl]
  refine Eq.trans ?_ (DFunLike.congr_fun hd.mfderiv _).symm
  show _ = mfderiv endModel (𝓡 3) (C.seamChart k) (torusCover (A y))
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (A y) (A (A.symm _)))
  rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_torusCover_apply]
  set D := mfderiv endModel (𝓡 3) (C.seamChart k) (torusCover (A y))
  refine ((congrArg (_ + ·) (map_smul D s _).symm).trans (map_add D _ _).symm).trans ?_
  refine congrArg D ?_
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  simp only [Matrix.cons_val]
  rw [mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ, smul_smul]
  abel

/-- Adding turns through the second circle leaves a composite without zeros. -/
theorem add_secondPart_ne_zero (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField} {W : M.Field}
    (hW : C.IsSeamComposite Q W) (σ : Fin C.numSeams → ℝ) (s : ℝ) (x : M.carrier) :
    W x + s • C.secondPart σ x ≠ 0 := by
  rcases h.exists_low_or_seamCollar x with ⟨a, z, hz, rfl⟩ | ⟨k, y, hy, rfl⟩
  · simpa [secondPart_incl h σ a hz] using hW.ne_zero _
  · obtain ⟨a, B, -, -, -, e⟩ := hW.exists_add_secondPart_eq h σ k hy
    rw [e]
    intro h0
    set A := (d (C.side (k, false)).1).endCoord (C.side (k, false)).2
    have hinj := ((TorusCut.IsMatched.isTorusCollar_seamCollar (d := d) k 2).bijective_mfderiv y
      (mem_slab.2 (by linarith))).injective
    have h1 := (A.apply_symm_apply _).symm.trans
      ((congrArg A (hinj (h0.trans (map_zero _).symm))).trans (map_zero A))
    refine hW.ne_zero (C.seamCollar d k y) ?_
    have h2 : a = 0 := congrFun h1 2
    have h3 : B / (2 * Real.pi) = 0 := congrFun h1 0
    have e0 := e 0
    simp only [zero_smul, add_zero, zero_mul, zero_div, h2, h3] at e0
    rw [e0, show (![0, 0, 0] : Fin 3 → ℝ) = 0 by funext j; fin_cases j <;> rfl, map_zero]
    exact map_zero _

end TorusCut

end SeibergWitten.TorsionSide

end
