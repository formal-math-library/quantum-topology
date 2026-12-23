import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Canon.Other.Proofs.Skein.Curves

/-!
# Layered framed links of words of twists

A word of twists along bands of a surface is drawn in `ℝ³` along a collar of the surface: the
`k`-th band's core at level `k`, framed by one turn away from the framing of the surface, in the
sense opposite to the twist: surgery on it changes the gluing of the two sides by the twist. The
first letter is the lowest one and the first one applied.

## Main definitions

* `SignedBand F`: a band with a sign;
* `TwistWord.toDiffeomorph w`: the composite of the twists;
* `LayerCollar F`: an embedding of `F × ℝ` in `ℝ³`;
* `LayerCollar.layeredLink c w`: the framed link of a word;
* `LayerCollar.BoundsDiscBelow c x`: a curve at level zero bounds a disc missing the levels above.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A band on a surface with a sign: the twist along it in that sense. -/
structure SignedBand (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] where
  /-- The band. -/
  band : ℝ × ℝ → F
  isAnnularBand : IsAnnularBand (𝓡 2) band
  /-- The sense of the twist. -/
  sign : ℤˣ

namespace SignedBand

variable (b : SignedBand F)

/-- The middle curve of the band. -/
def core : SimpleClosedCurve (𝓡 2) F where
  toFun t := b.band (t, 0)
  contMDiff_toFun := b.isAnnularBand.contMDiff.comp
    (contDiff_id.prodMk contDiff_const).contMDiff
  periodic t := b.isAnnularBand.periodic t 0
  injective_mod _ _ h := (b.isAnnularBand.injective_mod _ _ h).2
  immersion t h0 := by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u => b.band (u, 0)) t
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (t, 0)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
      ((b.isAnnularBand.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt)
    rw [hc.mfderiv] at h0
    exact one_ne_zero (congrArg Prod.fst
      ((b.isAnnularBand.bijective_mfderiv (t, 0)).1 (h0.trans (map_zero _).symm)))

/-- The same band with the twist in the other sense. -/
def inverse : SignedBand F := ⟨b.band, b.isAnnularBand, -b.sign⟩

/-- The twist. -/
def twist : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := bandTwist b.isAnnularBand (b.sign : ℤ)

/-- The image of a band under a diffeomorphism, with the same sign. -/
def map {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') : SignedBand F' where
  band := φ ∘ b.band
  isAnnularBand :=
    { contMDiff := φ.contMDiff.comp b.isAnnularBand.contMDiff
      periodic := fun x s => congrArg φ (b.isAnnularBand.periodic x s)
      injective_mod := fun p q h => b.isAnnularBand.injective_mod p q (φ.injective h)
      bijective_mfderiv := fun q => by
        rw [mfderiv_comp q (φ.mdifferentiable (by simp) _)
          (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))]
        exact (bijective_differential (φ.isLocalDiffeomorph _) (by simp)).comp
          (b.isAnnularBand.bijective_mfderiv q) }
  sign := b.sign

end SignedBand

/-- The composite of the twists of a word, the first letter applied first. -/
def TwistWord.toDiffeomorph : List (SignedBand F) → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F
  | [] => Diffeomorph.refl (𝓡 2) F ∞
  | b :: w => b.twist.trans (TwistWord.toDiffeomorph w)

/-- An embedding in space of the product of a surface with the line. -/
structure LayerCollar (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] where
  /-- The embedding. -/
  toFun : F × ℝ → EuclideanSpace ℝ (Fin 3)
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ toFun
  injective : Injective toFun

namespace LayerCollar

variable (c : LayerCollar F)

/-- A band thickened at a level. -/
def thickBand (b : SignedBand F) (z : ℝ) (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c.toFun (b.band p.1, z + p.2)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A thickened band is smooth. -/
theorem contDiff_thickBand (b : SignedBand F) (z : ℝ) : ContDiff ℝ ∞ (c.thickBand b z) :=
  contMDiff_iff_contDiff.1 (c.isLocalDiffeomorph.contMDiff.comp
    ((b.isAnnularBand.contMDiff.comp contDiff_fst.contMDiff).prodMk
      (contDiff_const.add contDiff_snd).contMDiff))

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The differential of a thickened band, through those of the band and of the collar. -/
theorem fderiv_thickBand_apply (b : SignedBand F) (z : ℝ) (p v : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (c.thickBand b z) p v = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun
      (b.band p.1, z + p.2) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p.1 v.1, v.2) := by
  have hb := (b.isAnnularBand.contMDiff.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 2) (fun q : (ℝ × ℝ) × ℝ => b.band q.1) p _ :=
    hb.comp p (hasFDerivAt_fst (p := p)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ) (fun q : (ℝ × ℝ) × ℝ => z + q.2) p _ :=
    ((hasFDerivAt_snd (p := p)).const_add z).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (c.thickBand b z) p _ :=
    ((c.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt).comp p (h1.prodMk h2)
  rw [← mfderiv_eq_fderiv, h3.mfderiv]
  rfl

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A thickened band has injective differential. -/
theorem injective_fderiv_thickBand (b : SignedBand F) (z : ℝ) (p : (ℝ × ℝ) × ℝ) :
    Injective (fderiv ℝ (c.thickBand b z) p) := fun u v huv => by
  rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply] at huv
  have e := Prod.ext_iff.1 ((bijective_differential (c.isLocalDiffeomorph _) (by simp)).1 huv)
  exact Prod.ext ((b.isAnnularBand.bijective_mfderiv p.1).1 e.1) e.2

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A thickened band has period one. -/
theorem thickBand_add_int (b : SignedBand F) (z : ℝ) (q : (ℝ × ℝ) × ℝ) (m : ℤ) :
    c.thickBand b z (q + (((m : ℝ), 0), 0)) = c.thickBand b z q := by
  simp only [thickBand, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show q.1 + ((m : ℝ), (0 : ℝ)) = (q.1.1 + m, q.1.2) from Prod.ext rfl (add_zero _),
    b.isAnnularBand.apply_add_int]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The differential of a thickened band has period one. -/
theorem fderiv_thickBand_add_int (b : SignedBand F) (z : ℝ) (q : (ℝ × ℝ) × ℝ) (m : ℤ) :
    fderiv ℝ (c.thickBand b z) (q + (((m : ℝ), 0), 0)) = fderiv ℝ (c.thickBand b z) q := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fderiv ℝ · q) (funext fun p => c.thickBand_add_int b z p m)

/-- The direction in band coordinates in which the framing pushes at time `t`: one turn in the
sense opposite to `ε`. -/
def turn (ε : ℤˣ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((0, cos (2 * π * t)), -((ε : ℤ) : ℝ) * sin (2 * π * t))

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The core of a thickened band has period one. -/
theorem periodic_thickBand (b : SignedBand F) (z : ℝ) :
    Periodic (fun t => c.thickBand b z ((t, 0), 0)) 1 := fun t => by
  simp only [thickBand, b.isAnnularBand.periodic]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The velocity of the core of a thickened band. -/
theorem hasDerivAt_thickBand (b : SignedBand F) (z t : ℝ) :
    HasDerivAt (fun u => c.thickBand b z ((u, 0), 0))
      (fderiv ℝ (c.thickBand b z) ((t, 0), 0) ((1, 0), 0)) t := by
  have hd : DifferentiableAt ℝ (c.thickBand b z) ((t, 0), 0) :=
    (c.contDiff_thickBand b z).differentiable (by simp) _
  have hf : HasDerivAt (fun u : ℝ => ((u, (0 : ℝ)), (0 : ℝ))) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk (hasDerivAt_const t (0 : ℝ))
  exact hd.hasFDerivAt.comp_hasDerivAt t hf

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The velocity of the core of a thickened band nowhere vanishes. -/
theorem deriv_thickBand_ne_zero (b : SignedBand F) (z t : ℝ) :
    deriv (fun u => c.thickBand b z ((u, 0), 0)) t ≠ 0 := fun h => by
  have h' := c.injective_fderiv_thickBand b z _
    (((c.hasDerivAt_thickBand b z t).deriv.symm.trans h).trans (map_zero _).symm)
  simp at h'

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- One turn against the band frames the core of a thickened band. -/
theorem isFraming_turn (b : SignedBand F) (z : ℝ) :
    IsFraming (fun t => c.thickBand b z ((t, 0), 0))
      (fun t => fderiv ℝ (c.thickBand b z) ((t, 0), 0) (turn b.sign t)) := by
  have hs := c.contDiff_thickBand b z
  refine ⟨?_, fun t => ?_, fun t r h => ?_⟩
  · exact ((hs.fderiv_right le_rfl).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply
      ((contDiff_const.prodMk (contDiff_const.mul contDiff_id).cos).prodMk
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sin))
  · show fderiv ℝ (c.thickBand b z) ((t + 1, 0), 0) (turn b.sign (t + 1)) =
      fderiv ℝ (c.thickBand b z) ((t, 0), 0) (turn b.sign t)
    rw [show (((t + 1, 0), 0) : (ℝ × ℝ) × ℝ) = ((t, 0), 0) + ((((1 : ℤ) : ℝ), 0), 0) by simp,
      c.fderiv_thickBand_add_int]
    congr 1
    simp [turn, mul_add, cos_add_two_pi, sin_add_two_pi]
  · rw [(c.hasDerivAt_thickBand b z t).deriv, ← map_smul] at h
    have h' := Prod.ext_iff.1 (c.injective_fderiv_thickBand _ _ _ h)
    simp only [turn, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero,
      neg_eq_zero, mul_eq_zero, Int.cast_eq_zero, Units.ne_zero, false_or] at h'
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h'.1.2, h'.2] at this
    norm_num at this

/-- The framed link of a word: the `k`-th core at level `k`, framed by one turn against the
surface in the sense opposite to its sign. -/
def layeredLink (w : List (SignedBand F)) : SpatialFramedLink where
  numComponents := w.length
  curve i t := c.thickBand w[i] i ((t, 0), 0)
  smooth i := (c.contDiff_thickBand w[i] i).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  periodic i := c.periodic_thickBand w[i] i
  deriv_ne_zero i := c.deriv_thickBand_ne_zero w[i] i
  eq_imp i j s t h := by
    have e := Prod.ext_iff.1 (c.injective h)
    simp only [add_zero, Nat.cast_inj] at e
    obtain rfl : i = j := Fin.ext e.2
    exact ⟨rfl, ((w[i]).isAnnularBand.injective_mod _ _ e.1).2⟩
  framing i t := fderiv ℝ (c.thickBand w[i] i) ((t, 0), 0) (turn (w[i]).sign t)
  isFraming i := c.isFraming_turn w[i] i

/-- Words with Kirby equivalent layered links. -/
def Equivalent (v w : List (SignedBand F)) : Prop :=
  (c.layeredLink v).IsKirbyEquivalent (c.layeredLink w)

/-- The curve at level zero bounds a smooth disc whose inside misses the levels above. -/
def BoundsDiscBelow (x : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
    (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (Metric.closedBall 0 1) ∧
    d '' Metric.sphere 0 1 = (fun p => c.toFun (p, 0)) '' x.range ∧
    Disjoint (d '' Metric.ball 0 1) (c.toFun '' (univ ×ˢ Ici 0))

/-- The curve at level zero bounds a smooth disc whose inside misses the levels below. -/
def BoundsDiscAbove (x : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
    (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (Metric.closedBall 0 1) ∧
    d '' Metric.sphere 0 1 = (fun p => c.toFun (p, 0)) '' x.range ∧
    Disjoint (d '' Metric.ball 0 1) (c.toFun '' (univ ×ˢ Iic 0))

end LayerCollar

end Canon
