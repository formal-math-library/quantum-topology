import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position

/-!
# The linking matrix of a dual link

If surgery on a framed link `T` gives the sphere, the new tubes of some of its components being
tubes of a framed link `F` and those of the others missing `F`, then the linking matrix of `F` is,
up to signs, minus a block of the inverse of that of `T`.

## Main results

* `Canon.SpatialFramedLink.exists_linkingMatrix_eq_of_dualGluing`
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff

namespace Canon

open SphereThree

/-- The angles round a loop in the complement are the linking numbers with the components. -/
theorem Link.angleHom_loop (L : Link) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ j, AreDisjointLoops γ (L.curve j)) {y : ↥(L.sphereImage)ᶜ} (l : Path y y)
    (hl : ∀ t : unitInterval, (l t).1 = toSphereThree (γ t)) (j : Fin L.numComponents) :
    (L.angleHom y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd j =
      Canon.linkingNumber (hγ j) := by
  have hoff : ∀ t, γ t ∈ L.complement := fun t hm => by
    obtain ⟨k, s, e⟩ := mem_iUnion.1 hm
    exact (hγ k).apply_ne t s e.symm
  let z : ↥L.complement := ⟨γ 0, hoff 0⟩
  obtain rfl : y = L.complementMap z := Subtype.ext (l.source ▸ hl 0)
  let lC : Path z z :=
    { toFun := fun t => ⟨γ t, hoff t⟩
      continuous_toFun :=
        ((hγ j).contDiff_left.continuous.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa [z] using (hγ j).periodic_left 0) }
  obtain rfl : l = lC.map L.complementMap.continuous :=
    Path.ext (funext fun t => Subtype.ext (hl t))
  exact L.isLinkingHom_angleHom z γ hγ lC (fun t => rfl) j

namespace SpatialFramedLink

variable {F T : SpatialFramedLink} {k : ℕ}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {χ : SphereThree → SphereThree}
  {σT : Fin T.numComponents → ℝ × ℂ → SphereThree} {δ : ℝ}
  (e : Fin k ⊕ Fin F.numComponents ≃ Fin T.numComponents)

/-- The linking matrix of a link on whose dual surgery is done is unimodular, and that of the
dual link is up to signs minus a block of the inverse. -/
theorem exists_linkingMatrix_eq_of_dualGluing (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (g : T.toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT) (hδ : 0 < δ)
    (hout : ∀ q ∉ T.toLink.sphereImage, χ q ∉ F.toLink.sphereImage)
    (hinl : ∀ i p, σT (e (.inl i)) p ∉ F.toLink.sphereImage)
    (hinr : ∀ j p, σT (e (.inr j)) p = toSphereThree (τ j (p.1, squeeze δ p.2))) :
    IsUnit T.linkingMatrix.det ∧ ∃ s : Fin F.numComponents → ℤˣ, ∀ i j,
      F.linkingMatrix i j =
        -(s i * s j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j)) := by
  classical
  have hdet : IsUnit T.linkingMatrix.det := by
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    refine T.isUnit_det_of_forall_hom_eq_one hτT g fun x => eq_top_iff.2 fun z _ => ?_
    rw [show z = 1 from Subsingleton.elim (α := Path.Homotopic.Quotient x x) z _]
    exact one_mem _
  refine ⟨hdet, ?_⟩
  -- the tubes of `F` and the signs of their orientations
  set τ' : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun j p => τ j (p.1, squeeze δ p.2)
  have hτ' : F.toLink.HasTubeFramings τ' F.framingNumber := hτ.shrink fun _ => hδ
  let pos : Fin F.numComponents → Prop := fun l =>
    PreservesOrientationAt SolidTorus.coverManifoldOrientation (standardOrientation 3) (τ' l) 0
  let s : Fin F.numComponents → ℤˣ := fun l => if pos l then 1 else -1
  have hτld : ∀ {L : Link} {T' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)},
      L.IsOpenTubeFamily T' → ∀ (o : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (o' : ManifoldOrientation (𝓡 3) SphereThree),
      (∀ x, PreservesOrientationAt o o' toSphereThree x) → ∀ i,
      PreservesOrientationAt SolidTorus.coverManifoldOrientation o (T' i) 0 →
      PreservesOrientationAt SolidTorus.coverManifoldOrientation o'
        (fun p => toSphereThree (T' i p)) 0 := fun h o o' ho i hp =>
    PreservesOrientationAt.comp (g := toSphereThree) (ho _) hp
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((h.smooth i).differentiable (by simp) _).mdifferentiableAt
  have hneg : ∀ x, PreservesOrientationAt (-standardOrientation 3)
      (-ManifoldOrientation.sphere 3) toSphereThree x := fun x =>
    preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_toSphereThree x)
  have G := g.isSurgeryExchange
  -- a tube of the dual link is positive just when the tube of `F` is negative
  have hdual : ∀ l j, Canon.linkingNumber (hτT.1.areDisjointLoops_tubeMeridian (e (.inr l)) j) =
      if j = e (.inr l) then -(s l : ℤ) else 0 := by
    intro l j
    have key : ∀ o' : ManifoldOrientation (𝓡 3) SphereThree,
        (∀ p, PreservesOrientationAt SolidTorus.coverManifoldOrientation o'
          (fun p => toSphereThree (τT (e (.inr l)) p)) p) →
        IsSurgeryExchange o' o' (fun i p => toSphereThree (τT i p)) σT χ →
        PreservesOrientationAt SolidTorus.coverManifoldOrientation (-o')
          (fun p => toSphereThree (τ' l p)) 0 := fun o' hp h => by
      have := h.negative_of_positive hp 0
      rwa [show σT (e (.inr l)) = fun p => toSphereThree (τ' l p) from funext (hinr l)] at this
    have hn : IsSurgeryExchange (-ManifoldOrientation.sphere 3) (-ManifoldOrientation.sphere 3)
        (fun i p => toSphereThree (τT i p)) σT χ :=
      { G with preservesOrientation := fun x hx =>
          preservesOrientationAt_neg_neg_iff.2 (G.preservesOrientationAt hx) }
    rcases hτT.1.isTubeSystem_toSphereThree.positive_or_negative (ManifoldOrientation.sphere 3)
      (e (.inr l)) with hp | hp
    · have h1 := key _ hp G
      have hl : ¬ pos l := fun h =>
        (hτld hτ'.1 _ _ preservesOrientationAt_toSphereThree l h).not_neg h1
      have h2 : PreservesOrientationAt SolidTorus.coverManifoldOrientation (standardOrientation 3)
          (τT (e (.inr l))) 0 :=
        PreservesOrientationAt.of_comp_left (preservesOrientationAt_toSphereThree _) (hp 0)
          ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
          ((hτT.1.smooth _).differentiable (by simp) _).mdifferentiableAt
      rw [hτT.1.linkingNumber_tubeMeridian_of_positive h2]
      simp [s, hl]
    · have h1 := key _ hp hn
      rw [neg_neg] at h1
      have hl : pos l := PreservesOrientationAt.of_comp_left
        (preservesOrientationAt_toSphereThree _) h1
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
        ((hτ'.1.smooth _).differentiable (by simp) _).mdifferentiableAt
      have h2 : PreservesOrientationAt SolidTorus.coverManifoldOrientation (-standardOrientation 3)
          (τT (e (.inr l))) 0 :=
        PreservesOrientationAt.of_comp_left (hneg _) (hp 0)
          ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
          ((hτT.1.smooth _).differentiable (by simp) _).mdifferentiableAt
      rw [hτT.1.linkingNumber_tubeMeridian_of_negative h2]
      simp [s, hl]
  have hmer : ∀ l j, Canon.linkingNumber (hτ'.1.areDisjointLoops_tubeMeridian l j) =
      if j = l then (s l : ℤ) else 0 := by
    intro l j
    by_cases hl : pos l
    · rw [hτ'.1.linkingNumber_tubeMeridian_of_positive hl]
      simp [s, hl]
    · rw [hτ'.1.linkingNumber_tubeMeridian_of_negative]
      · simp [s, hl]
      refine (preservesOrientationAt_or_neg ?_).resolve_left hl
      rw [differential, mfderiv_eq_fderiv]
      exact hτ'.1.deriv_bijective l 0
  -- the map of the complements in the commutative quotient
  have := isPathConnected_iff_pathConnectedSpace.1 T.toLink.isPathConnected_complement
  obtain ⟨w⟩ : Nonempty ↥T.toLink.complement := inferInstance
  let J : C(↥T.toLink.complement, ↥(F.toLink.sphereImage)ᶜ) :=
    ⟨fun q => ⟨g.exteriorMap (T.toLink.complementMap q), hout _ (T.toLink.complementMap q).2⟩,
      (g.exteriorMap.continuous.comp T.toLink.complementMap.continuous).subtype_mk _⟩
  choose a ha using fun j => T.toLink.exists_eq_prod_zpow_angleHom w
    ((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ) j)).comp
      ((F.toLink.angleHom (J w)).comp (FundamentalGroup.map J w)))
  have key : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ i, AreDisjointLoops γ (T.curve i))
      {z : ↥T.toLink.complement} (l : Path z z) (_ : ∀ t : unitInterval, (l t).1 = γ t) (j),
      ∑ i, Canon.linkingNumber (hγ i) * (a j i).toAdd = (F.toLink.angleHom (J z)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (l.map J.continuous)))).toAdd j := by
    intro γ hγ z l hl j
    let c := PathConnectedSpace.somePath w z
    have hmap : ∀ {X : Type} [TopologicalSpace X] (f : C(↥T.toLink.complement, X)),
        FundamentalGroup.map f w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((c.trans l).trans c.symm))) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((c.map f.continuous).trans (l.map f.continuous)).trans (c.map f.continuous).symm)) :=
      fun f => congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
        (show ((c.trans l).trans c.symm).map f.continuous = _ by
          rw [Path.map_trans, Path.map_trans, Path.map_symm])
    have h := congrArg Multiplicative.toAdd (ha j (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))))
    simp only [MonoidHom.comp_apply, hmap, angleHom_trans_conj, toAdd_prod, toAdd_zpow,
      smul_eq_mul] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
    rw [T.toLink.angleHom_loop hγ _ (fun t => congrArg toSphereThree (hl t)) i]
  have lift : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, (∀ i, AreDisjointLoops γ (T.curve i)) →
      Continuous γ → γ 1 = γ 0 →
      ∃ (z : ↥T.toLink.complement) (l : Path z z), ∀ t : unitInterval, (l t).1 = γ t := by
    intro γ hγ hc hper
    have hoff : ∀ t, γ t ∈ T.toLink.complement := fun t hm => by
      obtain ⟨k, u, e⟩ := mem_iUnion.1 hm
      exact (hγ k).apply_ne t u e.symm
    exact ⟨⟨γ 0, hoff 0⟩,
      { toFun := fun t => ⟨γ t, hoff t⟩
        continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
        source' := rfl
        target' := Subtype.ext hper }, fun _ => rfl⟩
  have hu : unitPoint 0 = 1 := by simp [unitPoint]
  -- the longitudes of `T` go to the meridians of `F`, or bound discs
  have hrow : ∀ j, T.linkingMatrix *ᵥ (fun i => (a j i).toAdd) =
      Pi.single (e (.inr j)) (s j : ℤ) := by
    refine fun j => funext fun b => ?_
    obtain ⟨b, rfl⟩ := e.surjective b
    have hγ := hτT.1.areDisjointLoops_longitude (e b)
    obtain ⟨z, l, hl⟩ := lift hγ ((hτT.1.smooth _).continuous.comp (by fun_prop))
      (by simpa using hτT.1.periodic (e b) 0 1)
    have h := key _ hγ l hl j
    simp only [linkingNumber_longitude hτT] at h
    refine h.trans ?_
    have hJ : ∀ t : unitInterval,
        ((l.map J.continuous) t).1 = σT (e b) (0, unitPoint t) := fun t => by
      have h := g.gluing (e b) 0 t 1 one_pos
      simp only [Complex.ofReal_one, one_mul, hu] at h
      show χ (toSphereThree (l t).1) = _
      rw [hl, h]
    rcases b with b | b
    · -- a disc off `F`
      let D : C(ℂ, ↥(F.toLink.sphereImage)ᶜ) :=
        ⟨fun v => ⟨σT (e (.inl b)) (0, v), hinl b _⟩,
          ((continuous_iff_continuousAt.2 fun q =>
            (g.solid_localDiffeomorph _ q).contMDiffAt.continuousAt).comp
              (by fun_prop)).subtype_mk _⟩
      let p : Path (1 : ℂ) 1 :=
        { toFun := fun t => unitPoint t
          continuous_toFun := contDiff_unitPoint.continuous.comp continuous_subtype_val
          source' := hu
          target' := by rw [← hu, ← unitPoint_add_one 0]; simp }
      have hz : J z = D 1 := Subtype.ext (by
        refine ((congrArg Subtype.val (l.map J.continuous).source).symm.trans (hJ 0)).trans ?_
        simp [D, hu])
      have hp : l.map J.continuous = (p.map D.continuous).cast hz hz :=
        Path.ext (funext fun t => Subtype.ext (hJ t))
      have h0 : Path.Homotopic.Quotient.mk (l.map J.continuous) = .refl (J z) := by
        rw [hp]
        refine Path.Homotopic.Quotient.eq.2 ?_
        have h1 := (SimplyConnectedSpace.paths_homotopic p (Path.refl 1)).map D
        rw [show Path.refl (J z) = ((Path.refl (1 : ℂ)).map D.continuous).cast hz hz from
          Path.ext (funext fun _ => hz)]
        exact h1.pathCast hz hz
      rw [h0, Pi.single_eq_of_ne (by simp)]
      exact congrFun (congrArg Multiplicative.toAdd (map_one (F.toLink.angleHom (J z)))) j
    · rw [F.toLink.angleHom_loop (hτ'.1.areDisjointLoops_tubeMeridian b) _
        (fun t => by rw [hJ, hinr]) j, hmer]
      rcases eq_or_ne j b with rfl | hb
      · simp
      · rw [if_neg hb, Pi.single_eq_of_ne]
        simpa using hb.symm
  -- the meridians of the dual components go to the longitudes of `F`
  have hcol : ∀ i j, F.linkingMatrix i j = -(s i : ℤ) * (a j (e (.inr i))).toAdd := by
    intro i j
    have hγ := hτT.1.areDisjointLoops_tubeMeridian (e (.inr i))
    obtain ⟨z, l, hl⟩ := lift hγ ((hτT.1.smooth _).continuous.comp
      (continuous_const.prodMk contDiff_unitPoint.continuous))
      (by simp [← unitPoint_add_one 0])
    have h := key _ hγ l hl j
    rw [F.toLink.angleHom_loop (hτ'.1.areDisjointLoops_longitude i) _ (fun t => ?_) j,
      linkingNumber_longitude hτ'] at h
    · rw [← h]
      simp [hdual]
    · have h := g.gluing (e (.inr i)) t 0 1 one_pos
      simp only [Complex.ofReal_one, one_mul, hu] at h
      show χ (toSphereThree (l t).1) = _
      rw [hl, ← h, hinr]
  refine ⟨s, fun i j => ?_⟩
  have hcolumn : (fun b => (a j b).toAdd) =
      T.linkingMatrix⁻¹ *ᵥ Pi.single (e (.inr j)) (s j : ℤ) := by
    rw [← hrow j, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [hcol i j, congrFun hcolumn (e (.inr i))]
  simp [mul_assoc, mul_comm (T.linkingMatrix⁻¹ _ _)]

end SpatialFramedLink

end Canon
