import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RegluingTwist

/-!
# The tube of a band in a collar

A band of the surface times the line is a tube in the collar whose levels are the band. The twist
of the levels is the twist along the band, and, read with the core reversed if need be, the tube
is oriented.

## Main results

* `Canon.bandTube_tubeCover`, `Canon.fibreTurn_bandTube`
* `Canon.isOrientedTube_or_reversed`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)
open RegluingTwist (levelTwist)

variable {F : Type} {A : Type} {C : F × ℝ → A} {e : ℝ × ℝ → F}

/-- The tube over a band: the imaginary part of the disc coordinate is the height in the collar. -/
def bandTube (C : F × ℝ → A) (e : ℝ × ℝ → F) : Circle × ℂ → A :=
  onSolidTorus fun p : ℝ × ℂ => C (e (p.1, p.2.re), p.2.im)

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The tube over a band on the universal cover. -/
theorem bandTube_tubeCover (he : IsAnnularBand (𝓡 2) e) (p : ℝ × ℂ) :
    bandTube C e (tubeCover p) = C (e (p.1, p.2.re), p.2.im) :=
  onSolidTorus_tubeCover (fun t z => by simp only [he.periodic]) p

/-- The coordinates `(t, x) ↦ ((t, Re x), Im x)`. -/
def tubeBandCoord : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)⟯ ((ℝ × ℝ) × ℝ) where
  toFun p := ((p.1, p.2.re), p.2.im)
  invFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := ((contDiff_fst.prodMk
    (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd).contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff
    exact ((contDiff_fst.contMDiff (n := ∞)).comp contMDiff_fst).prodMk_space
      (h.contMDiff.comp (((contDiff_snd.contMDiff (n := ∞)).comp contMDiff_fst).prodMk_space
        contMDiff_snd))

variable [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]

/-- The tube over a band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bandTube (hC : IsCollar C) (he : IsAnnularBand (𝓡 2) e) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (bandTube C e) := fun q => by
  obtain ⟨p, rfl⟩ := surjective_tubeCover q
  refine (CircleSurgery.isLocalDiffeomorph_tubeCover p).of_comp_right ?_
  rw [show bandTube C e ∘ tubeCover = (C ∘ Prod.map e id) ∘ tubeBandCoord from
    funext (bandTube_tubeCover he)]
  exact (tubeBandCoord.isLocalDiffeomorph p).comp _ _
    (((he.isLocalDiffeomorph _).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)).comp _ _ (hC.isLocalDiffeomorph _))

/-- The tube over a band is injective. -/
theorem injective_bandTube (hC : IsCollar C) (he : IsAnnularBand (𝓡 2) e) :
    Injective (bandTube C e) := fun q q' h => by
  obtain ⟨p, rfl⟩ := surjective_tubeCover q
  obtain ⟨p', rfl⟩ := surjective_tubeCover q'
  rw [bandTube_tubeCover he, bandTube_tubeCover he] at h
  have h1 := congrArg Prod.fst (hC.injective h)
  have h2 := congrArg Prod.snd (hC.injective h)
  obtain ⟨hre, k, hk⟩ := he.injective_mod _ _ h1
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) (Complex.ext hre h2)
  simp only at hk
  rw [hk]
  push_cast
  ring

omit [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] in
/-- The points of the tube over a set of band heights times a set of collar times. -/
theorem image_bandTube (he : IsAnnularBand (𝓡 2) e) (R S : Set ℝ) :
    bandTube C e '' (univ ×ˢ {x : ℂ | x.re ∈ R ∧ x.im ∈ S}) =
      C '' ((e '' (univ ×ˢ R)) ×ˢ S) := by
  ext a
  constructor
  · rintro ⟨q, ⟨-, hre, him⟩, rfl⟩
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    exact ⟨(e (p.1, p.2.re), p.2.im), ⟨⟨_, ⟨mem_univ _, hre⟩, rfl⟩, him⟩,
      (bandTube_tubeCover he p).symm⟩
  · rintro ⟨⟨x, s⟩, ⟨⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩, hs⟩, rfl⟩
    exact ⟨tubeCover (t, ⟨r, s⟩), ⟨mem_univ _, hr, hs⟩, bandTube_tubeCover he (t, ⟨r, s⟩)⟩

/-- The twist of the levels of the tube is the twist along the band. -/
theorem fibreTurn_bandTube (hC : IsCollar C) (he : IsAnnularBand (𝓡 2) e) (ε : ℤˣ) (x : F)
    (s : ℝ) : fibreTurn (bandTube C e) (levelTwist ε) (C (x, s)) =
      C (Band.twist e (ε : ℤ) x, s) := by
  have hinj := injective_bandTube hC he
  by_cases hx : x ∈ range e
  · obtain ⟨⟨t, r⟩, rfl⟩ := hx
    have h : C (e (t, r), s) = bandTube C e (tubeCover (t, ⟨r, s⟩)) :=
      (bandTube_tubeCover he (t, ⟨r, s⟩)).symm
    rw [h, fibreTurn_apply hinj, Band.twist_apply he]
    have hc : ((tubeCover (t, (⟨r, s⟩ : ℂ))).1 * levelTwist ε (⟨r, s⟩ : ℂ), (⟨r, s⟩ : ℂ)) =
        tubeCover (t + ((ε : ℤ) : ℝ) * Band.step r, (⟨r, s⟩ : ℂ)) := by
      refine Prod.ext ?_ rfl
      change Circle.exp (2 * Real.pi * t) * AngleTwist.annulusTwist r ^ (ε : ℤ) =
        Circle.exp (2 * Real.pi * (t + ((ε : ℤ) : ℝ) * Band.step r))
      rw [AngleTwist.annulusTwist, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add]
      congr 1
      ring
    exact (congrArg (bandTube C e) hc).trans (bandTube_tubeCover he _)
  · rw [Band.twist_of_notMem hx, fibreTurn_of_notMem]
    rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    rw [bandTube_tubeCover he] at hq
    exact hx ⟨_, congrArg Prod.fst (hC.injective hq)⟩

/-- The reversal of the core of a tube. -/
def coreReversal (p : Circle × ℂ) : Circle × ℂ := (p.1⁻¹, p.2)

/-- With the core reversed the twist of the levels is the opposite one. -/
theorem fibreTurn_comp_coreReversal {X : Type*} {τ : Circle × ℂ → X} (hτ : Injective τ)
    (ε : ℤˣ) (a : X) :
    fibreTurn (τ ∘ coreReversal) (levelTwist (-ε)) a = fibreTurn τ (levelTwist ε) a := by
  have hinj : Injective (τ ∘ coreReversal) := hτ.comp fun p q h =>
    Prod.ext (inv_injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  by_cases ha : a ∈ range τ
  · obtain ⟨p, rfl⟩ := ha
    have e : τ p = (τ ∘ coreReversal) (p.1⁻¹, p.2) := by simp [coreReversal]
    conv_lhs => rw [e, fibreTurn_apply hinj]
    rw [fibreTurn_apply hτ]
    refine congrArg τ (Prod.ext ?_ rfl)
    simp [coreReversal, levelTwist, mul_comm]
  · rw [fibreTurn_of_notMem ha, fibreTurn_of_notMem fun ⟨q, hq⟩ => ha ⟨_, hq⟩]

/-- The reversal of the core is a diffeomorphism. -/
def coreReversalDiffeo :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun := coreReversal
  invFun := coreReversal
  left_inv p := by simp [coreReversal]
  right_inv p := by simp [coreReversal]
  contMDiff_toFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd

open UnknotTube (V) in
/-- An embedded open solid torus in an oriented manifold is an oriented tube, with its core as it
is or reversed. -/
theorem isOrientedTube_or_reversed {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (o : ManifoldOrientation (𝓡 3) X) {τ : Circle × ℂ → X}
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ) :
    IsOrientedTube o (coreCircle τ) τ ∨
      IsOrientedTube o (coreCircle (τ ∘ coreReversal)) (τ ∘ coreReversal) := by
  have hl' : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ ∘ coreReversal) := fun p =>
    (coreReversalDiffeo.isLocalDiffeomorph p).comp _ _ (hl _)
  have he : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
  have hsplit : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ UnknotTube.splitEquiv :=
    (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).contDiff.contMDiff
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) :=
    he ▸ (hl.contMDiff.comp SolidTorus.contMDiff_cover).comp hsplit
  have hb : ∀ w : V, Bijective (differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) w) := by
    intro w
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
        (UnknotTube.splitEquiv w) := SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    have h2 := (hl (SolidTorus.cover (UnknotTube.splitEquiv w))).mdifferentiableAt (by simp)
    rw [he, differential_comp (h2.comp _ h1) (hsplit.mdifferentiableAt (by simp)),
      differential_comp h2 h1, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    refine ((bijective_differential (hl _) (by simp)).comp
      (SolidTorus.bijective_differential_cover _)).comp ?_
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv w =
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ) from
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv]
    exact UnknotTube.splitEquiv.bijective
  have hall : ∀ o' : ManifoldOrientation (𝓡 3) X,
      PreservesOrientationAt (standardOrientation 3) o' (τ ∘ solidTorusCoord) 0 → ∀ v,
        PreservesOrientationAt (standardOrientation 3) o' (τ ∘ solidTorusCoord) v := fun o' h v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hs y).of_le (by simp)) (fun y _ => hb y) (mem_univ (0 : V)) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb 0) with h | h
  · exact .inl ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hi, hl, rfl,
      fun v => ⟨finrank_euclideanSpace_fin,
        isPositiveFrame_differential_single (hall o h v)⟩⟩
  · refine .inr ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl'.isLocalHomeomorph
      (hi.comp coreReversalDiffeo.injective), hl', rfl,
      fun v => ⟨finrank_euclideanSpace_fin,
        isPositiveFrame_differential_single (f := (τ ∘ coreReversal) ∘ solidTorusCoord) ?_⟩⟩
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun u => !₂[-u 0, u 1, u 2]
        map_add' := fun u w => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c u => by ext i; fin_cases i <;> simp }
    have hdet : LinearMap.det L.toLinearMap = -1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [L, LinearMap.toMatrix_apply]
    have hL : (τ ∘ coreReversal) ∘ solidTorusCoord = (τ ∘ solidTorusCoord) ∘ L :=
      funext fun u => congrArg τ (Prod.ext (by simp [L, coreReversal, solidTorusCoord])
        (Complex.ext (by simp [L, coreReversal, solidTorusCoord])
          (by simp [L, coreReversal, solidTorusCoord])))
    have hLd : differential (𝓡 3) (𝓡 3) L v = L := L.hasFDerivAt.hasMFDerivAt.mfderiv
    have hLv : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) L v := by
      refine (preservesOrientationAt_or_neg ?_).resolve_left fun hp => ?_
      · rw [hLd]
        exact (LinearMap.equivOfDetNeZero L.toLinearMap (by rw [hdet]; norm_num)).bijective
      · unfold PreservesOrientationAt at hp
        rw [hLd] at hp
        linarith [(preservesOrientation_self_iff_det_pos _ _).1 hp]
    rw [hL]
    refine PreservesOrientationAt.comp (g := τ ∘ solidTorusCoord)
      (o' := -standardOrientation 3) ?_ hLv
      ((hs _).mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt
    exact preservesOrientationAt_neg_left_iff.2 (hall (-o) h _)

end Canon
