import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.RelativeSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueDiffeo
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueForms
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.InteriorMove
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemGood
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemUnique
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.TubeFamilies
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Classes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.SimplyConnected

/-!
# The dual of a surgery on good tubes

A surgery of a simply connected filling on tubes of value one is diffeomorphic, by a map fixing
the end, to the model surgery in a ball.  So its spheres have a family of duals, which is that of
a second surgery to the same result.

## Main results

* `SimplyConnectedFour.exists_dualSystem_of_good`: the second surgery.
-/

open Set Function Filter Topology Canon
open BordismB (IsGluing glue glueInl glueInr isGluing_glue)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The frames of a tube carried into a second manifold. -/
theorem pushOn_frameLoop_to {Z Z' : ClosedFour} {T : CircleModel → Z.carrier}
    {T' : CircleModel → Z'.carrier} (hT : IsCircleTube Z T) (hT' : IsCircleTube Z' T')
    {g : Z.carrier → Z'.carrier} {B : Set Z.carrier} {B' : Set Z'.carrier} (hBo : IsOpen B)
    (hg : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g B)
    (hp : ∀ x ∈ B, Z.orientation.PreservesAt Z'.orientation g x) (hm : MapsTo g B B')
    (hB : ∀ θ, T (0, θ) ∈ B) (hB' : ∀ θ, T' (0, θ) ∈ B') (h : T' = g ∘ T) (θ : Circle) :
    pushOn g hBo hg hp hm (hT.frameLoop hB θ) = hT'.frameLoop hB' θ := by
  subst h
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  exact (tangentMap_comp_at ((coreLoop θ).1.1 i)
    (((hg.contMDiffAt (hBo.mem_nhds (hB θ))).mdifferentiableAt one_ne_zero))
    (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).symm

section Interior

variable {A L C : BordismB.ClosedOrientedManifold 3} {W : BordismB A L} {Y : BordismB L C}
  {Z : BordismB A C} {j₁ : W.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier}

/-- The tubes of a piece lie in its interior. -/
theorem IsCircleTubeIn.mem_interior {T : CircleModel → W.carrier} (hT : IsCircleTubeIn W T)
    (p : CircleModel) : T p ∈ (𝓡∂ 4).interior W.carrier :=
  ((hT.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The interior of a simply connected piece is simply connected in the gluing. -/
theorem simplyConnectedSpace_image_interior (h : IsGluing W Y Z j₁ j₂)
    [SimplyConnectedSpace W.carrier] :
    SimplyConnectedSpace ↥(j₁ '' (𝓡∂ 4).interior W.carrier) := by
  have hne : ((𝓡∂ 4).interior W.carrier).Nonempty :=
    ((𝓡∂ 4).dense_interior (M := W.carrier)).nonempty
  exact (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding.isSimplyConnected_image.2
    (simplyConnectedSpace_interior (𝓡∂ 4) W.carrier hne)

/-- The interior of a piece has a positive ball. -/
theorem exists_isBall_of_gluing {W : BordismB (BordismB.ClosedOrientedManifold.empty 3) L} {Y :
    BordismB L (BordismB.ClosedOrientedManifold.empty 3)} {Z : ClosedFour}
    {j₁ : W.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier} (h : IsGluing W Y Z j₁ j₂)
    (hne : ((𝓡∂ 4).interior W.carrier).Nonempty) : ∃ i : (EuclideanSpace ℝ (Fin 4)) → W.carrier,
        W.IsBall i := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨b, hb, hbi, hbp, -, hbO⟩ :=
    exists_positiveBall_subset (isOpen_image_interior h) ⟨w, hw, rfl⟩
  choose i hi hib using fun v => hbO (mem_range_self v)
  have hnot := fun v => notMem_outSeam_of_isInteriorPoint (hi v)
  have hcomp : j₁ ∘ i = b := funext hib
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left h.injective_left
      (h.isLocalDiffeomorphAt_left _ (hnot v)) (hcomp ▸ hb v)
  refine ⟨i, hloc, fun v v' e => hbi (by rw [← hib, ← hib, e]), fun v => ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (h.preservesAt_left _ (hnot v))
    (hcomp ▸ hbp v) ((h.isLocalDiffeomorphAt_left _ (hnot v)).mdifferentiableAt (by simp))
    ((hloc v).mdifferentiableAt (by simp))

end Interior

/-- **Moving a closed ball of a bordism into a piece**: the piece with the range of a closed ball
is a closed ball. -/
theorem nonempty_homeomorph_ball {A L C : BordismB.ClosedOrientedManifold 3}
    {B : BordismB A L} {W : BordismB A C} {j : B.carrier → W.carrier} (hj : Continuous j)
    (hinj : Injective j) {i : (EuclideanSpace ℝ (Fin 4)) → W.carrier} (hi : IsEmbedding i)
    (hr : range j = i '' Metric.closedBall 0 1) :
    Nonempty (B.carrier ≃ₜ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 4))) 1) :=
  ⟨((hj.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
    ((hi.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))).symm⟩

variable {N : BordismB.ClosedOrientedManifold 3}

/-- **The value of a tube of a ball** is one when its surgery in the double of the ball is spin:
seen in any closed manifold into which the ball goes. -/
theorem apply_frameLoop_ball {B : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    (BordismB.ClosedOrientedManifold.sphere 3)} {W : BordismB
    (BordismB.ClosedOrientedManifold.empty 3) N}
    {V : BordismB (BordismB.ClosedOrientedManifold.sphere 3) N} {j₁ : B.carrier → W.carrier} {j₂ :
        V.carrier → W.carrier}
    (hW : IsGluing B V W j₁ j₂) [SimplyConnectedSpace B.carrier] {M : BordismB
        (BordismB.ClosedOrientedManifold.empty 3) (BordismB.ClosedOrientedManifold.sphere 3)} {k :
        ℕ}
    {U : Fin k → CircleModel → B.carrier} {G : Fin k → SphereModel → M.carrier}
    {K : B.carrier → M.carrier} (h : IsSurgerySystem B M U G K)
    (hM : IsSpinOn (glue M B.reverse).orientation univ)
    {u : singularHomology 1 ↥(framesOn (glue W W.reverse).orientation
      (glueInl W W.reverse '' (𝓡∂ 4).interior W.carrier)) →+ ZMod 2}
    (hu : HandleCalculus.Wall.IsTurnOdd u)
    (i : Fin k) (hT : IsCircleTube (glue W W.reverse) (glueInl W W.reverse ∘ j₁ ∘ U i))
    (hTO : ∀ θ, (glueInl W W.reverse ∘ j₁ ∘ U i) (0, θ) ∈
      glueInl W W.reverse '' (𝓡∂ 4).interior W.carrier) :
    u (closedCurveClass (hT.frameLoop hTO)) = 1 := by
  obtain ⟨Φ, K₁, -, hD, -, -⟩ :=
    h.exists_glue_left (isGluing_glue B B.reverse) (isGluing_glue M B.reverse)
  set j : B.carrier → (glue B B.reverse).carrier := glueInl B B.reverse
  set S : Set (glue B B.reverse).carrier := j '' (𝓡∂ 4).interior B.carrier with hS
  have hSo : IsOpen S := isOpen_image_interior (isGluing_glue B B.reverse)
  have : SimplyConnectedSpace ↥S := simplyConnectedSpace_image_interior (isGluing_glue B B.reverse)
  have : Nonempty B.carrier := ⟨U i (0, 1)⟩
  set g : (glue B B.reverse).carrier → (glue W W.reverse).carrier :=
    glueInl W W.reverse ∘ j₁ ∘ invFun j
  have hgj : g ∘ j = glueInl W W.reverse ∘ j₁ := funext fun b =>
    congrArg (glueInl W W.reverse ∘ j₁)
      (leftInverse_invFun (isGluing_glue B B.reverse).injective_left b)
  have hint : ∀ b ∈ (𝓡∂ 4).interior B.carrier, j₁ b ∈ (𝓡∂ 4).interior W.carrier := fun b hb =>
    ((hW.isLocalDiffeomorphAt_left b (notMem_outSeam_of_isInteriorPoint hb)).isInteriorPoint_iff
      (by simp)).1 hb
  have hin : ∀ b ∈ (𝓡∂ 4).interior B.carrier,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (j b) ∧
        (glue B B.reverse).orientation.PreservesAt (glue W W.reverse).orientation g (j b) := by
    intro b hb
    have hb₀ := notMem_outSeam_of_isInteriorPoint hb
    have hb₁ := notMem_outSeam_of_isInteriorPoint (hint b hb)
    have hc : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (g ∘ j) b := by
      rw [hgj]
      exact IsLocalDiffeomorphAt.comp _ _ (hW.isLocalDiffeomorphAt_left b hb₀)
        ((isGluing_glue W W.reverse).isLocalDiffeomorphAt_left _ hb₁)
    have hl := Manifold.isLocalDiffeomorphAt_of_comp_right
      ((isGluing_glue B B.reverse).isLocalDiffeomorphAt_left b hb₀) hc
    refine ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right
      ((isGluing_glue B B.reverse).preservesAt_left b hb₀) ?_ (hl.mdifferentiableAt (by simp))
      (((isGluing_glue B B.reverse).isLocalDiffeomorphAt_left b hb₀).mdifferentiableAt (by simp))⟩
    rw [hgj]
    exact Manifold.Orientation.PreservesAt.comp ((isGluing_glue W W.reverse).preservesAt_left _ hb₁)
      (hW.preservesAt_left b hb₀)
      (((isGluing_glue W W.reverse).isLocalDiffeomorphAt_left _ hb₁).mdifferentiableAt (by simp))
      ((hW.isLocalDiffeomorphAt_left b hb₀).mdifferentiableAt (by simp))
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g S := by
    rintro _ ⟨b, hb, rfl⟩
    exact ((hin b hb).1.contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hp : ∀ x ∈ S,
      (glue B B.reverse).orientation.PreservesAt (glue W W.reverse).orientation g x := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hin b hb).2
  have hm : MapsTo g S (glueInl W W.reverse '' (𝓡∂ 4).interior W.carrier) := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨j₁ b, hint b hb, (congrFun hgj b).symm⟩
  have hUS : ∀ l p, (j ∘ U l) p ∈ S := fun l p =>
    ⟨U l p, (h.circleTube l).mem_interior p, rfl⟩
  have h1 := hD.apply_frameLoop_eq_one hM hSo hUS (hu.pull hSo hd hp hm) i
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at h1
  rw [← h1]
  refine congrArg (u ∘ closedCurveClass) (ContinuousMap.ext fun θ => ?_)
  exact (pushOn_frameLoop_to (hD.isCircleTube i) hT hSo hd hp hm (fun θ => hUS i (0, θ)) hTO
    (funext fun q => (congrFun hgj (U i q)).symm) θ).symm

/-- **The dual of a surgery on good tubes.**  A surgery of a simply connected filling of a
connected manifold on tubes of value one has a second family of spheres, dual to the first in
every simply connected capped result, which is that of a surgery from the filling too. -/
theorem exists_dualSystem_of_good {W W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) N}
    [ConnectedSpace N.carrier]
    [SimplyConnectedSpace W.carrier] {k : ℕ}
    {U : Fin k → CircleModel → W.carrier}
    {G : Fin k → SphereModel → W'.carrier} {K : W.carrier → W'.carrier}
    (h : IsSurgerySystem W W' U G K)
    (hgood : ∀ (u : singularHomology 1 ↥(framesOn (glue W W.reverse).orientation
        (glueInl W W.reverse '' (𝓡∂ 4).interior W.carrier)) →+ ZMod 2),
        HandleCalculus.Wall.IsTurnOdd u →
      ∀ j (hT : IsCircleTube (glue W W.reverse) (glueInl W W.reverse ∘ U j))
        (hTO : ∀ θ, glueInl W W.reverse (U j (0, θ)) ∈
          glueInl W W.reverse '' (𝓡∂ 4).interior W.carrier),
        u (closedCurveClass (hT.frameLoop hTO)) = 1) :
    SimplyConnectedSpace W'.carrier ∧
    ∃ (U₂ : Fin k → CircleModel → W.carrier) (G₂ : Fin k → SphereModel → W'.carrier)
      (K₂ : W.carrier → W'.carrier) (h₂ : IsSurgerySystem W W' U₂ G₂ K₂),
      ∀ (C : BordismB N (BordismB.ClosedOrientedManifold.empty 3)) [SimplyConnectedSpace (glue W'
          C).carrier]
        (Q : LinearMap.BilinForm ℤ (H₂ (glue W' C).carrier)),
        Manifold.IsHomologyIntersectionForm (glue W' C).orientation Q →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
        ∀ i j, Q (push₂ (inlMap W' C) (coreClass γ (h.sphereTube i)))
          (push₂ (inlMap W' C) (coreClass γ (h₂.sphereTube j))) = if i = j then 1 else 0 := by
  refine ⟨h.simplyConnectedSpace, ?_⟩
  have hgW := isGluing_glue W W.reverse
  set jW : W.carrier → (glue W W.reverse).carrier := glueInl W W.reverse
  set O : Set (glue W W.reverse).carrier := jW '' (𝓡∂ 4).interior W.carrier
  have : SimplyConnectedSpace ↥O := simplyConnectedSpace_image_interior hgW
  -- the ball of the model surgery
  obtain ⟨b, hb⟩ := exists_isBall_of_gluing hgW
    ((𝓡∂ 4).dense_interior (M := W.carrier)).nonempty
  obtain ⟨B, V, j₁, j₂, hW, -, hr, -, -, -⟩ :=
    BordismB.exists_isGluing_ball (by norm_num : 0 < 3) hb
  obtain ⟨eB⟩ := nonempty_homeomorph_ball hW.continuous_left hW.injective_left
    hb.isOpenEmbedding.isEmbedding hr
  have := Metric.contractibleSpace_closedBall (x := (0 : (EuclideanSpace ℝ (Fin 4)))) zero_le_one
  have : ContractibleSpace B.carrier := eB.contractibleSpace
  obtain ⟨M, hMc, UB, GB, KB, UB', GB', KB', hB, hB', hMsc, hMev, hdual⟩ :=
    exists_ballDualSystems k (X := B) ⟨eB⟩
  have hspin := isSpinOn_univ_of_hasEvenForm hMev
  obtain ⟨Φ, KR, hΦ, hR, -, -⟩ := hB.exists_glue_left hW (isGluing_glue M V)
  obtain ⟨Φ', KR', hΦ', hR', -, -⟩ := hB'.exists_glue_left hW (isGluing_glue M V)
  -- the move of the model tubes onto the given ones
  have hjtube : ∀ {T : CircleModel → W.carrier}, IsCircleTubeIn W T →
      IsCircleTube (glue W W.reverse) (jW ∘ T) := fun {T} hT => by
    have := hT.compTo (V := glue W W.reverse) (g := jW)
      (fun p => hgW.isLocalDiffeomorphAt_left _
        (notMem_outSeam_of_isInteriorPoint (hT.mem_interior p)))
      (fun p => hgW.preservesAt_left _ (notMem_outSeam_of_isInteriorPoint (hT.mem_interior p)))
      hgW.injective_left.injOn
    exact ⟨this.isLocalDiffeomorph, this.injective, this.preserves⟩
  have hjO : ∀ {T : CircleModel → W.carrier}, IsCircleTubeIn W T → ∀ p, (jW ∘ T) p ∈ O :=
    fun hT p => ⟨_, hT.mem_interior p, rfl⟩
  have hdisj : ∀ {T T' : CircleModel → W.carrier}, Disjoint (range T) (range T') →
      Disjoint (range (jW ∘ T)) (range (jW ∘ T')) := fun hd => by
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective hgW.injective_left hd
  obtain ⟨φ, ε, hφ, hε, hφU⟩ := exists_diffeomorph_tubes_within
    (T := fun i => jW ∘ j₁ ∘ UB i) (U := fun i => jW ∘ U i)
    (fun i => hjtube (hR.circleTube i)) (fun i => hjtube (h.circleTube i))
    (fun i l hil => hdisj (hR.disjoint_circles hil)) (fun i l hil => hdisj (h.disjoint_circles hil))
    (isOpen_image_interior hgW) (fun i => hjO (hR.circleTube i)) (fun i => hjO (h.circleTube i))
    (fun u hu i => by
      rw [hgood u hu i _ fun θ => hjO (h.circleTube i) (0, θ)]
      exact apply_frameLoop_ball hW hB hspin hu i _ _)
  obtain ⟨hφp, S, hS, hSO, hfix⟩ := hφ
  obtain ⟨ψ, hψp, hψ, hψin, hψout⟩ := exists_diffeomorph_of_support hgW φ hφp hS hSO hfix
  -- the given surgery is the model one
  have hh := h.thin (fun _ : Fin k => hε) (r := fun _ => ε)
  have hRψ := ((hR.thin (r := fun _ => ε) fun _ => hε).comp_source ψ hψp hψin hψout)
  have htubes : (fun i => ψ.symm ∘ thinCircle ε (j₁ ∘ UB i)) = fun i => thinCircle ε (U i) := by
    funext i p
    show ψ.symm (j₁ (UB i (squash ε p.1, p.2))) = U i (squash ε p.1, p.2)
    have e : ψ (U i (squash ε p.1, p.2)) = j₁ (UB i (squash ε p.1, p.2)) :=
      hgW.injective_left ((hψ _).trans (hφU i (squash ε p.1, p.2) (norm_squash_lt hε p.1).le))
    rw [← e, ψ.symm_apply_apply]
  rw [htubes] at hRψ
  obtain ⟨χ, hχp, hχin, hχout, hχG, -⟩ := hh.exists_diffeomorph_target hRψ
  have hχsin : ∀ a, χ.symm ((glue M V).inEnd a) = W'.inEnd a := fun a => by
    rw [← hχin, χ.symm_apply_apply]
  have hχsout : ∀ c, χ.symm ((glue M V).outEnd c) = W'.outEnd c := fun c => by
    rw [← hχout, χ.symm_apply_apply]
  refine ⟨_, _, _, (hR'.comp_source ψ hψp hψin hψout).map χ.symm hχp.diffeomorph_symm hχsin hχsout,
    fun C _ Q hQ γ hγ i l => ?_⟩
  -- the capped result is the model one
  have hA' := (isGluing_glue M V).assoc (isGluing_glue V C) (isGluing_glue (glue M V) C)
  obtain ⟨F₁, hF₁p, hF₁, -⟩ := exists_diffeomorph_of_isGluing (isGluing_glue W' C)
    (isGluing_glue (glue M V) C) χ hχp hχout
  obtain ⟨F₂, hF₂p, hF₂, -⟩ := exists_diffeomorph_of_isGluing hA' (isGluing_glue M (glue V C))
    (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞) (Manifold.Orientation.Preserves.id _) fun _ => rfl
  let F := F₁.trans F₂
  have hFp : (glue W' C).orientation.Preserves (glue M (glue V C)).orientation F :=
    hF₁p.diffeomorph_trans hF₂p
  have : SimplyConnectedSpace (glue M (glue V C)).carrier :=
    F.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : ConnectedSpace (BordismB.ClosedOrientedManifold.sphere 3).carrier :=
    BordismB.connectedSpace_sphere_carrier 2
  have : ConnectedSpace (glue V C).carrier :=
    connectedSpace_right_of_isGluing (isGluing_glue M (glue V C))
  obtain ⟨Q', hQ', -⟩ := existsUnique_form (glue M (glue V C)).orientation
  obtain ⟨P, R, hP, -, -, -, hPQ, -, -⟩ :=
    glue_forms M (glue V C) HomologySphere.isIntegralHomologySphere_unitSphere hQ'
  have hclass : ∀ {Gm : SphereModel → M.carrier} (hGm : IsSphereTubeIn M Gm)
      {G' : SphereModel → W'.carrier} (hG' : IsSphereTubeIn W' G')
      (Ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier),
      (⟨Ψ, Ψ.continuous⟩ : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id _) →
      (∀ s, χ (G' (s, 0)) = glueInl M V (Ψ (Gm (s, 0)))) →
      push₂ (⟨F, F.continuous⟩ : C(_, _)) (push₂ (inlMap W' C) (coreClass γ hG')) =
        push₂ (inlMap M (glue V C)) (coreClass γ hGm) := by
    intro Gm hGm G' hG' Ψ hΨ hs
    let cF₁ : C((glue W' C).carrier, (glue (glue M V) C).carrier) := ⟨F₁, F₁.continuous⟩
    let cF₂ : C((glue (glue M V) C).carrier, (glue M (glue V C)).carrier) := ⟨F₂, F₂.continuous⟩
    let jA : C(M.carrier, (glue (glue M V) C).carrier) := ⟨_, hA'.continuous_left⟩
    have e1 : push₂ cF₁ (push₂ (inlMap W' C) (coreClass γ hG')) =
        push₂ (inlMap (glue M V) C) (push₂ ⟨χ, χ.continuous⟩ (coreClass γ hG')) := by
      rw [push₂_comp, push₂_comp]
      exact LinearMap.congr_fun (push₂_congr hF₁) _
    have e2 : push₂ (⟨χ, χ.continuous⟩ : C(W'.carrier, (glue M V).carrier)) (coreClass γ hG') =
        push₂ (inlMap M V) (coreClass γ hGm) := by
      rw [coreClass, coreClass, push₂_comp, push₂_comp,
        show (⟨χ, χ.continuous⟩ : C(W'.carrier, (glue M V).carrier)).comp (coreMap hG') =
          ((inlMap M V).comp ⟨Ψ, Ψ.continuous⟩).comp (coreMap hGm) from ContinuousMap.ext hs]
      refine LinearMap.congr_fun (push₂_congr ?_) γ
      exact ContinuousMap.Homotopic.comp
        ((ContinuousMap.Homotopic.refl (inlMap M V)).comp hΨ)
        (ContinuousMap.Homotopic.refl (coreMap hGm))
    have e3 : push₂ cF₂ (push₂ jA (coreClass γ hGm)) =
        push₂ (inlMap M (glue V C)) (coreClass γ hGm) := by
      rw [push₂_comp]
      exact LinearMap.congr_fun (push₂_congr hF₂) _
    calc _ = push₂ cF₂ (push₂ cF₁ (push₂ (inlMap W' C) (coreClass γ hG'))) := by
          rw [push₂_comp cF₂ cF₁]
          rfl
      _ = push₂ cF₂ (push₂ jA (coreClass γ hGm)) := by
          rw [e1, e2, push₂_comp (inlMap (glue M V) C)]
          rfl
      _ = _ := e3
  refine (hQ.apply_map_diffeomorph hQ' F hFp _ _).symm.trans ?_
  show Q' (push₂ (⟨F, F.continuous⟩ : C(_, _)) _) (push₂ (⟨F, F.continuous⟩ : C(_, _)) _) = _
  rw [hclass (hB.sphereTube i) (h.sphereTube i) Φ hΦ ?_,
    hclass (hB'.sphereTube l) _ Φ' hΦ' ?_, hPQ]
  · exact hdual P hP γ hγ i l
  · intro s
    exact χ.apply_symm_apply _
  · intro s
    have e := hχG i (s, 0)
    simp only [thinSphere, squash_zero] at e
    exact e

end SimplyConnectedFour
