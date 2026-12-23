import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.HandleSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Splice
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Canon.Other.Proofs.TQFT.TimesCircle

/-!
# A surface with a handle times the circle as a splice along straight tubes

The product with the circle of a surface with a handle is spliced from the products of the torus
of the handle and of the surface without it, along the straight tubes over their discs.

## Main definitions

* `Canon.straightTube`: the tube round a straight circle given by a plane chart.

## Main results

* `Canon.exists_tubeSplice_handleSum`
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

open QuantumRep (puncturedOpens)

section Straight

variable {S : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
  (d : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier) (p : ℂ → S.carrier)

/-- The tube round the straight circle over the centre of a plane chart. -/
def straightTube (x : Circle × ℂ) : N.carrier := d (p x.2, x.1)

variable {p}

lemma straightTube_injective (hi : Injective p) : Injective (straightTube d p) := fun _ _ h =>
  have h' := d.injective h
  Prod.ext (congrArg Prod.snd h' :) (hi (congrArg Prod.fst h' :))

lemma isLocalDiffeomorph_straightTube (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (straightTube d p) := fun x =>
  (((Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℂ) Circle ℂ ∞).isLocalDiffeomorph x).comp _ _
    ((hp _).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _))).comp _ _
    (d.isLocalDiffeomorph _)

/-- The core of a straight tube is the straight circle over the centre of the chart. -/
lemma mem_coreCircle_straightTube {x : N.carrier} :
    x ∈ coreCircle (straightTube d p) ↔ (d.symm x).1 = p 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [straightTube]
  · intro h
    exact ⟨(d.symm x).2, by
      show d (p 0, (d.symm x).2) = x
      rw [← h]
      exact d.apply_symm_apply x⟩

/-- A straight tube read on a cover of the circle by `y ↦ exp (k y)` carries framed points through
the differentials of the chart and of the cover. -/
private lemma tangentMap_straightTube_comp (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (k : ℝ)
    (x v : ℝ × ℂ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        (straightTube d p ∘ fun q : ℝ × ℂ => (Circle.exp (k * q.1), q.2)) ⟨x, v⟩ =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨(p x.2, Circle.exp (k * x.1)), (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p x.2 v.2,
          differential 𝓘(ℝ) (𝓡 1) Circle.exp (k * x.1) (k * v.1))⟩ := by
  let g : ℝ × ℂ → S.carrier × Circle := fun q => (p q.2, Circle.exp (k * q.1))
  have h1 := ((hp.mdifferentiableAt (x := x.2) (by simp)).hasMFDerivAt).comp x
    (HasFDerivAt.hasMFDerivAt (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))
  have h2 := ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp)
    (k * x.1)).hasMFDerivAt.comp x
      (HasFDerivAt.hasMFDerivAt ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul k))
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) g x _ := h1.prodMk h2
  rw [show straightTube d p ∘ (fun q : ℝ × ℂ => (Circle.exp (k * q.1), q.2)) = d ∘ g from rfl,
    tangentMap_comp_at _ (d.contMDiff.mdifferentiableAt (by simp)) hg.mdifferentiableAt]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) g x v = _
  rw [hg.mfderiv]
  rfl

/-- The framed points along the core of a straight tube. -/
lemma tangentMap_straightTube_tubeCover (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (t : ℝ) (u : ℂ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (straightTube d p ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), u)⟩ =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨(p 0, Circle.exp (2 * Real.pi * t)),
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p 0 u, (0 : EuclideanSpace ℝ (Fin 1)))⟩ := by
  refine (tangentMap_straightTube_comp d hp (2 * Real.pi) (t, 0) ((0 : ℝ), u)).trans ?_
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl ?_)))
  simp

/-- A straight tube carries a point and vector of the cover of the solid torus through the
differentials of the chart and of the cover of the circle. -/
lemma tangentMap_straightTube_coverPoint (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (x v : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (straightTube d p) (SolidTorus.coverPoint x v) =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨(p x.2, Circle.exp x.1), (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p x.2 v.2,
          differential 𝓘(ℝ) (𝓡 1) Circle.exp x.1 v.1)⟩ := by
  have hτ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (straightTube d p)
      (SolidTorus.cover x) :=
    (d.contMDiff.comp ((hp.comp contMDiff_snd).prodMk contMDiff_fst)).mdifferentiableAt (by simp)
  rw [SolidTorus.coverPoint, ← tangentMap_comp_at _ hτ
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))]
  have h := tangentMap_straightTube_comp d hp 1 x v
  simp only [one_mul] at h
  refine h.trans (congrArg _ (Bundle.TotalSpace.ext ?_ HEq.rfl))
  simp

end Straight

/-- The product of an oriented surface with the circle is a closed oriented manifold. -/
theorem ClosedOrientedManifold.exists_diffeomorph_prod_circle (T : ClosedOrientedManifold 2) :
    ∃ (N : ClosedOrientedManifold 3)
      (d : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier),
      IsOrientationPreserving (T.orientation.prod TQFT.circleOrientation) N.orientation d := by
  let d : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ T.TimesCircle :=
    (Diffeomorph.prodComm (𝓡 2) (𝓡 1) T.carrier Circle ∞).trans T.timesCircleDiffeomorph
  have hd : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) 1 d.symm := d.symm.contMDiff.of_le (by simp)
  have hb : ∀ z, Bijective (differential (𝓡 3) ((𝓡 2).prod (𝓡 1)) d.symm z) := fun z =>
    bijective_differential (d.symm.isLocalDiffeomorph z) (by simp)
  exact ⟨{ T.timesCircle with
      orientation := (T.orientation.prod TQFT.circleOrientation).comap d.symm hd hb }, d,
    IsOrientationPreserving.symm_diffeomorph (φ := d.symm)
      ((T.orientation.prod TQFT.circleOrientation).isOrientationPreserving_comap _ hd hb)⟩

/-- A map of surfaces times the circle, in the coordinates of two products. -/
private def timesCircleMap {A B : ClosedOrientedManifold 2} {M N : ClosedOrientedManifold 3}
    (d : (A.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier)
    (d' : (B.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier) (f : A.carrier → B.carrier) :
    M.carrier → N.carrier :=
  d' ∘ Prod.map f (id : Circle → Circle) ∘ d.symm

section TimesCircleMap

variable {A B : ClosedOrientedManifold 2} {M N : ClosedOrientedManifold 3}
  {d : (A.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier}
  {d' : (B.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier} {f : A.carrier → B.carrier}
  {x : M.carrier}

private lemma isLocalDiffeomorphAt_timesCircleMap
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (d.symm x).1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (timesCircleMap d d' f) x :=
  ((d.symm.isLocalDiffeomorph x).comp _ _
    (hf.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _))).comp _ _
    (d'.isLocalDiffeomorph _)

private lemma preservesOrientationAt_timesCircleMap
    (hd : IsOrientationPreserving (A.orientation.prod TQFT.circleOrientation) M.orientation d)
    (hd' : IsOrientationPreserving (B.orientation.prod TQFT.circleOrientation) N.orientation d')
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (d.symm x).1)
    (ho : PreservesOrientationAt A.orientation B.orientation f (d.symm x).1) :
    PreservesOrientationAt M.orientation N.orientation (timesCircleMap d d' f) x := by
  have hm : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1))
      (Prod.map f (id : Circle → Circle)) (d.symm x) :=
    (hf.mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
  have hp : PreservesOrientationAt (A.orientation.prod TQFT.circleOrientation)
      (B.orientation.prod TQFT.circleOrientation) (Prod.map f (id : Circle → Circle))
      (d.symm x) := by
    have hd : differential ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1))
        (Prod.map f (id : Circle → Circle)) (d.symm x) =
        (differential (𝓡 2) (𝓡 2) f (d.symm x).1).prodMap
          (differential (𝓡 1) (𝓡 1) (id : Circle → Circle) (d.symm x).2) :=
      ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
        mdifferentiableAt_id.hasMFDerivAt).mfderiv
    unfold PreservesOrientationAt
    rw [hd]
    exact PreservesOrientation.prodMap ho (isOrientationPreserving_id TQFT.circleOrientation _)
  exact PreservesOrientationAt.comp (hd' _)
    (PreservesOrientationAt.comp hp (hd.symm_diffeomorph x) hm
      (d.symm.contMDiff.mdifferentiableAt (by simp)))
    (d'.contMDiff.mdifferentiableAt (by simp))
    (hm.comp x (d.symm.contMDiff.mdifferentiableAt (by simp)))

end TimesCircleMap

/-- The product with the circle of a surface of genus `g + 1`, containing one of genus `g` less a
point, is spliced from the products with the circle of the torus of the handle and of the surface
of genus `g` along straight tubes over discs, that of the latter as small as wished. A
non-separating curve of the handle becomes a longitude of the torus. -/
theorem exists_tubeSplice_handleSum {g : ℕ} (G S : ClosedOrientedManifold 2)
    (NG NS : ClosedOrientedManifold 3)
    (hG : IsSurfaceOfType (g + 1) 0 G.carrier) (hS : IsSurfaceOfType g 0 S.carrier)
    (dG : (G.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (dS : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NS.carrier)
    (hdG : IsOrientationPreserving (G.orientation.prod TQFT.circleOrientation) NG.orientation dG)
    (hdS : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) NS.orientation dS)
    (x₀ : S.carrier) (e : puncturedOpens ({x₀} : Finset S.carrier) → G.carrier)
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving (S.orientation.restrict (puncturedOpens {x₀})) G.orientation e)
    (l : SimpleClosedCurve (𝓡 2) G.carrier)
    (hl : Disjoint l.range (range e)) (hln : IsConnected (l.range)ᶜ)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x₀) :
    ∃ (T : ClosedOrientedManifold 2) (NT : ClosedOrientedManifold 3) (_ : ConnectedSpace NT.carrier)
      (dT : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NT.carrier)
      (pT : ℂ → T.carrier) (p : ℂ → S.carrier) (fT : T.carrier → G.carrier)
      (ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (D : TubeSplice NT NS NG),
      IsOrientationPreserving (T.orientation.prod TQFT.circleOrientation) NT.orientation dT ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ pT ∧ Injective pT ∧
      Skein.IsPlaneChartAt (𝓡 2) p x₀ ∧ range p ⊆ O ∧
      D.tube₁ = straightTube dT pT ∧ D.tube₂ = straightTube dS p ∧
      (∀ a, a ≠ pT 0 → MDifferentiableAt (𝓡 2) (𝓡 2) fT a) ∧
      (∀ a z, D.map₁ (dT (a, z)) = dG (fT a, z)) ∧
      (∀ (y : puncturedOpens ({x₀} : Finset S.carrier)) z, D.map₂ (dS (y, z)) = dG (e y, z)) ∧
      ∀ t, ∃ a, a ∉ range pT ∧ fT a = l t ∧ ψ a = (Circle.exp (2 * Real.pi * t), 1) := by
  let P := puncturedOpens ({x₀} : Finset S.carrier)
  have hP : ∀ y, y ∈ P ↔ y ≠ x₀ := fun y => by simp [P, puncturedOpens]
  -- a disc about the point whose straight tube is oriented
  obtain ⟨p₀, hp₀, hp₀O⟩ := Skein.exists_isPlaneChartAt (finrank_euclideanSpace_fin (n := 2))
    (𝓡 2) x₀ BoundarylessManifold.isInteriorPoint hO
  have hbij : ∀ {p : ℂ → S.carrier}, Skein.IsPlaneChartAt (𝓡 2) p x₀ →
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p := fun hp =>
    isLocalDiffeomorph_of_bijective_mfderiv hp.contMDiff fun z => ⟨hp.injective_mfderiv z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential 𝓘(ℝ, ℂ) (𝓡 2) _ z).toLinearMap)
        (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1
        (hp.injective_mfderiv z)⟩
  obtain ⟨p, hp, hpO, hτ⟩ : ∃ p, Skein.IsPlaneChartAt (𝓡 2) p x₀ ∧ range p ⊆ O ∧
      IsOrientedTube NS.orientation (coreCircle (straightTube dS p)) (straightTube dS p) := by
    rcases isOrientedTube_or_discConj (o := NS.orientation)
        (IsLocalHomeomorph.isOpenEmbedding_of_injective
          (isLocalDiffeomorph_straightTube dS (hbij hp₀)).isLocalHomeomorph
          (straightTube_injective dS hp₀.isOpenEmbedding.injective))
        (isLocalDiffeomorph_straightTube dS (hbij hp₀)) rfl with h | h
    · exact ⟨p₀, hp₀, hp₀O, h⟩
    have hc : Skein.IsPlaneChartAt (𝓡 2) (p₀ ∘ Complex.conjCLE) x₀ :=
      { isOpenEmbedding := hp₀.isOpenEmbedding.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding
        contMDiff := hp₀.contMDiff.comp Complex.conjCLE.contDiff.contMDiff
        injective_mfderiv := fun z => by
          rw [mfderiv_comp z (hp₀.contMDiff.mdifferentiableAt (by simp))
            Complex.conjCLE.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
            Complex.conjCLE.fderiv]
          exact (hp₀.injective_mfderiv _).comp Complex.conjCLE.injective
        apply_zero := by rw [comp_apply, map_zero, hp₀.apply_zero] }
    refine ⟨_, hc, (range_comp_subset_range _ _).trans hp₀O, ?_⟩
    have hcore : coreCircle (straightTube dS (p₀ ∘ Complex.conjCLE)) =
        coreCircle (straightTube dS p₀) :=
      congrArg range (funext fun z => congrArg (straightTube dS p₀)
        (Prod.ext rfl (map_zero Complex.conjCLE) : (z, Complex.conjCLE 0) = (z, (0 : ℂ))))
    rw [hcore]
    exact h
  have hpl := hbij hp
  let o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ := S.orientation.comap p
    (hp.contMDiff.of_le (by simp)) fun z => bijective_differential (hpl z) (by simp)
  have hpo : IsOrientationPreserving o S.orientation p :=
    S.orientation.isOrientationPreserving_comap _ _ _
  -- the torus of the handle
  have hel : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e :=
    isLocalDiffeomorph_of_bijective_mfderiv he fun y => ⟨heo.injective_mfderiv y,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential (𝓡 2) (𝓡 2) e y).toLinearMap) rfl).1 (heo.injective_mfderiv y)⟩
  obtain ⟨T, pT, fT, ψ, hT, hpTl, hpTi, hpTo, hfd, hfi, hfo, hgl, hmem, hcov, hcurve⟩ :=
    exists_handleSum G S hG hS x₀ e hel hei heo l hl hln p hpl hp.isOpenEmbedding.injective
      hp.apply_zero o hpo
  obtain ⟨NT, dT, hdT⟩ := T.exists_diffeomorph_prod_circle
  have := hT.connectedSpace
  have hNT : ConnectedSpace NT.carrier := dT.surjective.connectedSpace dT.continuous
  -- the tube over the disc of the torus is oriented with that over the disc of the surface
  let h₀ : EuclideanSpace ℝ (Fin 3) → ℂ × Circle := Prod.swap ∘ solidTorusCoord
  have hh₀ : ∀ v, MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) h₀ v := fun v => by
    have hc : MDifferentiableAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) solidTorusCoord v :=
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)).comp v
        (UnknotTube.splitEquiv :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    exact (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst).comp v hc
  have hprod : ∀ {A : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 3}
      {dA : (A.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier} {q : ℂ → A.carrier},
      IsOrientationPreserving (A.orientation.prod TQFT.circleOrientation) M.orientation dA →
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ q → IsOrientationPreserving o A.orientation q →
      IsOrientationPreserving (o.prod TQFT.circleOrientation) M.orientation
          (dA ∘ Prod.map q (id : Circle → Circle)) ∧
        MDifferentiable (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (dA ∘ Prod.map q (id : Circle → Circle)) :=
    fun {A M dA q} hdA hq hqo =>
      have hm := (hq.contMDiff.mdifferentiable (by simp)).prodMap
        (mdifferentiable_id (I := 𝓡 1) (M := Circle))
      ⟨hdA.comp (hqo.prodMap (isOrientationPreserving_id _) (hq.contMDiff.mdifferentiable (by simp))
        mdifferentiable_id) (dA.contMDiff.mdifferentiable (by simp)) hm,
        (dA.contMDiff.mdifferentiable (by simp)).comp hm⟩
  obtain ⟨hFS, hFSd⟩ := hprod hdS hpl hpo
  obtain ⟨hFT, hFTd⟩ := hprod hdT hpTl hpTo
  have hτT : IsOrientedTube NT.orientation (coreCircle (straightTube dT pT))
      (straightTube dT pT) :=
    .of_preservesOrientationAt (IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalDiffeomorph_straightTube dT hpTl).isLocalHomeomorph
      (straightTube_injective dT hpTi)) (isLocalDiffeomorph_straightTube dT hpTl) rfl fun v =>
      PreservesOrientationAt.comp (g := dT ∘ Prod.map pT (id : Circle → Circle)) (f := h₀)
        (hFT _)
        (PreservesOrientationAt.of_comp_left (g := dS ∘ Prod.map p (id : Circle → Circle))
          (hFS _) (hτ.preservesOrientationAt_coord v) (hFSd _) (hh₀ v))
        (hFTd _) (hh₀ v)
  have htubes : ∀ {M : ClosedOrientedManifold 3} {τ : Circle × ℂ → M.carrier},
      IsOrientedTube M.orientation (coreCircle τ) τ →
      IsFramedLinkTubes M.orientation fun _ : Fin 1 => τ := fun h =>
    ⟨fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  -- the embedding read on the whole surface
  have : Nonempty G.carrier := ⟨l 0⟩
  let ê : S.carrier → G.carrier := Function.extend Subtype.val e fun _ => l 0
  have hêe : ∀ y : P, ê y = e y := fun y => Subtype.val_injective.extend_apply _ _ y
  have hêd : ∀ y, y ≠ x₀ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ê y := fun y hy =>
    IsLocalDiffeomorphAt.of_comp_right (P.isLocalDiffeomorph_val ⟨y, (hP y).2 hy⟩)
      ((hel ⟨y, (hP y).2 hy⟩).congr_of_eventuallyEq (.of_forall hêe) :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (ê ∘ Subtype.val) ⟨y, (hP y).2 hy⟩)
  have hêo : ∀ y, y ≠ x₀ → PreservesOrientationAt S.orientation G.orientation ê y :=
    fun y hy => PreservesOrientationAt.of_comp_right (f := Subtype.val)
      (x := (⟨y, (hP y).2 hy⟩ : P))
      (S.orientation.isOrientationPreserving_restrict P _)
      (PreservesOrientationAt.congr (f := e) (f' := ê ∘ Subtype.val) (heo ⟨y, (hP y).2 hy⟩)
        (.of_forall hêe))
      ((hêd y hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hS₀ : ∀ {x}, x ∉ coreCircle (straightTube dS p) → (dS.symm x).1 ≠ x₀ := fun hx h =>
    hx ((mem_coreCircle_straightTube dS).2 (h.trans hp.apply_zero.symm))
  have hT₀ : ∀ {x}, x ∉ coreCircle (straightTube dT pT) → (dT.symm x).1 ≠ pT 0 := fun hx h =>
    hx ((mem_coreCircle_straightTube dT).2 h)
  let D : TubeSplice NT NS NG :=
    { tube₁ := straightTube dT pT
      tube₂ := straightTube dS p
      isFramedLinkTubes₁ := htubes hτT
      isFramedLinkTubes₂ := htubes hτ
      map₁ := timesCircleMap dT dG fT
      map₂ := timesCircleMap dS dG ê
      isLocalDiffeomorphAt₁ := fun x hx =>
        isLocalDiffeomorphAt_timesCircleMap (hfd _ (hT₀ hx))
      isLocalDiffeomorphAt₂ := fun x hx =>
        isLocalDiffeomorphAt_timesCircleMap (hêd _ (hS₀ hx))
      preservesOrientationAt₁ := fun x hx =>
        preservesOrientationAt_timesCircleMap hdT hdG (hfd _ (hT₀ hx)) (hfo _ (hT₀ hx))
      preservesOrientationAt₂ := fun x hx =>
        preservesOrientationAt_timesCircleMap hdS hdG (hêd _ (hS₀ hx)) (hêo _ (hS₀ hx))
      injOn₁ := fun x hx y hy h => by
        have h' := dG.injective h
        exact dT.symm.injective (Prod.ext (hfi (hT₀ hx) (hT₀ hy) (congrArg Prod.fst h' :))
          (congrArg Prod.snd h' :))
      injOn₂ := fun x hx y hy h => by
        have h' := dG.injective h
        refine dS.symm.injective (Prod.ext ?_ (congrArg Prod.snd h' :))
        have h'' : ê (dS.symm x).1 = ê (dS.symm y).1 := congrArg Prod.fst h'
        rw [hêe ⟨_, (hP _).2 (hS₀ hx)⟩, hêe ⟨_, (hP _).2 (hS₀ hy)⟩] at h''
        exact congrArg Subtype.val (hei h'')
      map_tube := fun q hq => by
        have hy : p q.2⁻¹ ∈ P := (hP _).2 fun h =>
          inv_ne_zero hq (hp.isOpenEmbedding.injective (h.trans hp.apply_zero.symm))
        simp only [timesCircleMap, straightTube, comp_apply, Diffeomorph.symm_apply_apply,
          Prod.map_apply, id_eq]
        rw [hgl q.2 ⟨_, hy⟩ hq rfl, hêe ⟨_, hy⟩]
      mem_range_of_eq := fun x hx y hy h => by
        have h' := dG.injective h
        have h'' : fT (dT.symm x).1 = ê (dS.symm y).1 := congrArg Prod.fst h'
        rw [hêe ⟨_, (hP _).2 (hS₀ hy)⟩] at h''
        obtain ⟨w, hw⟩ := hmem _ _ (hT₀ hx) h''
        refine ⟨((dT.symm x).2, w), ?_⟩
        show dT (pT w, (dT.symm x).2) = x
        rw [hw]
        exact dT.apply_symm_apply x
      cover := eq_univ_of_forall fun z => by
        rcases hcov.ge (mem_univ (dG.symm z).1) with ⟨a, ha, hz⟩ | ⟨y, hy⟩
        · refine .inl ⟨dT (a, (dG.symm z).2), fun h => ?_, ?_⟩
          · exact ha (by simpa using (mem_coreCircle_straightTube dT).1 h)
          · simp [timesCircleMap, hz]
        · refine .inr ⟨dS (y, (dG.symm z).2), fun h => (hP _).1 y.2 ?_, ?_⟩
          · simpa [hp.apply_zero] using (mem_coreCircle_straightTube dS).1 h
          · simp [timesCircleMap, hêe, hy] }
  refine ⟨T, NT, hNT, dT, pT, p, fT, ψ, D, hdT, hpTl, hpTi, hp, hpO, rfl, rfl,
    fun a ha => (hfd a ha).mdifferentiableAt (by simp), fun a z => ?_, fun y z => ?_, hcurve⟩
  · show timesCircleMap dT dG fT _ = _
    simp [timesCircleMap]
  · show timesCircleMap dS dG ê _ = _
    simp [timesCircleMap, hêe]

end Canon

end
