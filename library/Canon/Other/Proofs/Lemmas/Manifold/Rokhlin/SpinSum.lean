import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SphereSummand
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IsotopicFrames
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueJoin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Spin surgery presentations of connected sums

The union of a framed link and a small copy of another one far away presents the connected sum of
the manifolds that the two present, and the sublink of a spin structure of the sum is made up of
the sublinks of the structures of the summands that agree with it.

## Main results

* `Canon.SpatialFramedLink.exists_presentsSpin_join`
* `Canon.SpatialFramedLink.exists_presentsSpin_connectedSum`
-/

noncomputable section

open Set Function Metric Filter Topology Module TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink

open SpinBall (PosMatrix rowVector matrixParity)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map that is a local diffeomorphism preserving orientation off a set and injective there
carries a disc off that set to a disc. -/
private theorem isOrientedDisc_comp {M M' : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'} {u : E3 → M}
    (hu : IsOrientedDisc o u) {S : Set M} (hS : ∀ v, u v ∉ S) {f : M → M'}
    (hl : ∀ q ∉ S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q) (hi : InjOn f Sᶜ)
    (ho : ∀ q ∉ S, PreservesOrientationAt o o' f q) : IsOrientedDisc o' (f ∘ u) := by
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ u) := fun v =>
    (hu.isLocalDiffeomorph v).comp (g := f) (hg := hl _ (hS v))
  exact .of_isOrientationPreserving
    (.of_continuous_injective_isOpenMap hd.contMDiff.continuous
      (fun v w e => hu.isOpenEmbedding.injective (hi (hS v) (hS w) e)) hd.isOpenMap) hd
    fun v => (ho _ (hS v)).comp (hu.preservesOrientationAt v)
      ((hl _ (hS v)).mdifferentiableAt (by simp))
      ((hu.isLocalDiffeomorph v).mdifferentiableAt (by simp))

/-- The chart of the sphere about a point of space, squeezed into the ball of radius one. -/
private def farDisc (p v : E3) : SphereThree := toSphereThree (p + ballShrink v)

private theorem isOrientedDisc_farDisc (p : E3) :
    IsOrientedDisc (ManifoldOrientation.sphere 3) (farDisc p) := by
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  let f : E3 → E3 := fun v => p + ballShrink v
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun v =>
    (isLocalDiffeomorph_ballShrink v).comp (g := fun w : E3 => p + w)
      (hg := isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
        (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (mem_univ _)
        (by rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]; exact bijective_id))
  have hfo : ∀ v, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f v :=
    fun v => by
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun w _ => (hf w).contMDiffAt.of_le (by simp))
      (fun w _ => bijective_differential (hf w) (by simp)) (x := 0) (mem_univ _) ?_ (mem_univ v)
    refine PreservesOrientationAt.congr (f := fun v : E3 => p + v) ?_
      (eventually_of_mem (ball_mem_nhds (0 : E3) one_half_pos) fun w hw =>
        congrArg (p + ·) (ballShrink_of_norm_le (mem_ball_zero_iff.1 hw).le))
    show PreservesOrientation _ _ _
    rw [show differential (𝓡 3) (𝓡 3) (fun v : E3 => p + v) 0 = ContinuousLinearMap.id ℝ E3 from
      mfderiv_eq_fderiv.trans (((hasFDerivAt_id (0 : E3)).const_add p).fderiv)]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    simp
  have hc : ∀ y : E3, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree y := fun y =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun z _ => (preservesOrientationAt_toSphereThree z).bijective) (mem_univ _)
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (farDisc p) := fun v =>
    (hf v).comp (g := toSphereThree) (hg := hc _)
  exact .of_isOrientationPreserving
    (.of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (fun v w e => ballShrink_injective (add_left_cancel (toSphereThree_injective e)))
      hl.isOpenMap) hl
    fun v => PreservesOrientationAt.comp (g := toSphereThree) (f := f)
      (preservesOrientationAt_toSphereThree _) (hfo v) ((hc _).mdifferentiableAt (by simp))
      ((hf v).mdifferentiableAt (by simp))

/-- Squeezed tubes stay in a ball. -/
private theorem exists_norm_squeezed_le {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    (h : L.IsOpenTubeFamily τ) :
    ∃ R, 0 ≤ R ∧ ∀ i (q : ℝ × ℂ), ‖τ i (q.1, squeeze 1 q.2)‖ ≤ R := by
  have hb : ∀ i, ∃ R, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, ‖τ i q‖ ≤ R := fun i =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (h.smooth i).continuous.continuousOn
  choose R hR using hb
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  refine ⟨|M|, abs_nonneg M, fun i q => le_trans ?_ ((hM ⟨i, rfl⟩).trans (le_abs_self M))⟩
  obtain ⟨s, hs, e⟩ := Periodic.exists_mem_Ico₀ (f := fun s => τ i (s, squeeze 1 q.2))
    (fun s => h.periodic i s _) one_pos q.1
  rw [show τ i (q.1, squeeze 1 q.2) = τ i (s, squeeze 1 q.2) from e]
  exact hR i _ ⟨Ico_subset_Icc_self hs,
    mem_closedBall_zero_iff.2 (norm_squeeze_lt one_pos q.2).le⟩

variable {P Q N : ClosedOrientedManifold 3}

/-- The monodromy along disc circles of a gluing that is, near them, another one followed by an
isotopy and a map along which the spin structures agree. -/
private theorem monodromy_exteriorFrame_eq {U : Opens P.carrier} {φ : U → N.carrier}
    {K : Set P.carrier} {s : ManifoldSpinStructure P.orientation 3}
    {sN : ManifoldSpinStructure N.orientation 3} (hs : s.AgreesAlong sN φ K) {L G : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → P.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → P.carrier} (gL : L.IsSurgeryGluing P.orientation τ ψ σ)
    {T : Fin G.numComponents → ℝ × ℂ → E3} {F : SphereThree → N.carrier}
    {S : Fin G.numComponents → ℝ × ℂ → N.carrier} (gG : G.IsSurgeryGluing N.orientation T F S)
    {D : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P.carrier} (hD : IsIsotopicToIdIn (𝓡 3) univ D)
    {Φ : P.carrier → N.carrier} (hΦ : ∀ x : U, Φ x = φ x)
    (hΦd : ∀ x ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) Φ x) {a : ℝ} (ha : 0 < a) {p : E3}
    (cL : C(Circle, ↥L.complement)) (cG : C(Circle, ↥G.complement))
    (hc : ∀ z, (cG z).1 = p + a • (cL z).1)
    (hU : ∀ z, D (ψ (toSphereThree (cL z).1)) ∈ U ∧ D (ψ (toSphereThree (cL z).1)) ∉ K)
    (hF : ∀ z, (fun y => F (toSphereThree (p + a • y))) =ᶠ[𝓝 (cL z).1]
      fun y => Φ (D (ψ (toSphereThree y)))) :
    sN.monodromy (closedCurveClass (gG.exteriorFrame.comp cG)) =
      s.monodromy (closedCurveClass (gL.exteriorFrame.comp cL)) := by
  have gD := gL.comp_orientationPreserving D
    (hD.isCompactlyIsotopicToId.isOrientationPreserving)
  have hψd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (cL z).1 := fun z =>
    (gL.isLocalDiffeomorphAt_exterior (cL z).2).contMDiffAt.mdifferentiableAt (by simp)
  let c₀ : PosMatrix := ⟨a • (1 : Matrix (Fin 3) (Fin 3) ℝ), by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    positivity⟩
  have hscale : matrixParity (closedCurveClass (ContinuousMap.const Circle c₀)) = 0 := by
    rw [closedCurveClass_const, map_zero]
  have h1 := sN.monodromy_combine gG.exteriorFrame cG (ContinuousMap.const Circle c₀)
  rw [hscale, zero_add] at h1
  rw [← h1, ← s.monodromy_eq_of_isotopic hD (gL.exteriorFrame.comp cL)
    (gD.exteriorFrame.comp cL) fun z k => ?_]
  · refine hs.monodromy_eq hΦ hΦd _ _ (fun z _ => (hU z).1) (fun z _ => (hU z).2) fun z k => ?_
    show (PositiveFrames.combine c₀ (gG.exteriorFrame (cG z))).1 k = _
    rw [gG.combine_exteriorFrame]
    show _ = tangentMap (𝓡 3) (𝓡 3) Φ
      (tangentMap (𝓡 3) (𝓡 3) (D ∘ ψ ∘ toSphereThree) ⟨(cL z).1, EuclideanSpace.single k 1⟩)
    have hDψ : MDifferentiableAt (𝓡 3) (𝓡 3) (D ∘ ψ ∘ toSphereThree) (cL z).1 :=
      (D.mdifferentiable (by simp) _).comp _ (hψd z)
    have hFd : MDifferentiableAt (𝓡 3) (𝓡 3) (F ∘ toSphereThree) (p + a • (cL z).1) := by
      rw [← hc]
      exact (gG.isLocalDiffeomorphAt_exterior (cG z).2).contMDiffAt.mdifferentiableAt (by simp)
    have haff : HasFDerivAt (fun y : E3 => p + a • y) (a • ContinuousLinearMap.id ℝ E3)
        (cL z).1 := ((hasFDerivAt_id _).const_smul a).const_add p
    have hl : tangentMap (𝓡 3) (𝓡 3) (fun y : E3 => p + a • y)
        ⟨(cL z).1, EuclideanSpace.single k 1⟩ = ⟨(cG z).1, rowVector c₀.1 k⟩ := by
      rw [hc]
      refine congrArg (Bundle.TotalSpace.mk _) ?_
      rw [haff.hasMFDerivAt.mfderiv]
      show ((a • ContinuousLinearMap.id ℝ E3) (EuclideanSpace.single k 1) : E3) = _
      ext l
      fin_cases k <;> fin_cases l <;> simp [c₀, rowVector]
    rw [← hl, ← tangentMap_comp_at _ hFd haff.differentiableAt.mdifferentiableAt,
      ← tangentMap_comp_at _ (hΦd _ (hU z).1) hDψ]
    show (⟨_, _⟩ : TangentBundle (𝓡 3) N.carrier) = ⟨_, _⟩
    rw [show ((F ∘ toSphereThree) ∘ fun y : E3 => p + a • y) (cL z).1 =
      (Φ ∘ D ∘ ψ ∘ toSphereThree) (cL z).1 from (hF z).eq_of_nhds]
    exact congrArg (Bundle.TotalSpace.mk _) (DFunLike.congr_fun (hF z).mfderiv_eq _)
  · exact tangentMap_comp_at (g := D) (f := ψ ∘ toSphereThree)
      ⟨(cL z).1, EuclideanSpace.single k 1⟩ (D.mdifferentiable (by simp) _) (hψd z)

/-- The union of a link presenting a spin structure of a summand and of a small copy, beyond a
plane, of one presenting the other summand presents the connected sum, with a sublink made up of
those of structures that agree. -/
theorem exists_presentsSpin_join [ConnectedSpace P.carrier] [ConnectedSpace Q.carrier]
    {i : E3 → P.carrier} {j : E3 → Q.carrier} {ψ₁ : puncturedAt (𝓡 3) (i 0) → N.carrier}
    {ψ₂ : puncturedAt (𝓡 3) (j 0) → N.carrier}
    (h : IsOrientedConnectedSumBy P.orientation Q.orientation N.orientation i j ψ₁ ψ₂)
    {sP : ManifoldSpinStructure P.orientation 3} {sN : ManifoldSpinStructure N.orientation 3}
    (h₁ : sP.AgreesAlong sN ψ₁ (i '' closedBall 0 1)) {A B : SpatialFramedLink}
    {CA : Finset (Fin A.numComponents)} (hA : A.PresentsSpin CA sP)
    {τB : Fin B.numComponents → ℝ × ℂ → E3} {φB : SphereThree → Q.carrier}
    {σB : Fin B.numComponents → ℝ × ℂ → Q.carrier}
    (hB : B.toLink.HasTubeFramings τB B.framingNumber)
    (gB : B.toLink.IsSurgeryGluing Q.orientation τB φB σB) :
    ∃ (a : ℝ) (ha : 0 < a) (p : E3) (L : ℝ) (hap : A.IsApart (B.moved ha.ne' p))
      (CB' : Finset (Fin B.numComponents)),
      (∀ k t, A.curve k t 0 < L) ∧ (∀ k t, L < p 0 + a * B.curve k t 0) ∧
      (A.join (B.moved ha.ne' p) hap).PresentsSpin
        ((CA.disjSum CB').map (joinEquiv hap).toEmbedding) sN ∧
      ∀ (sQ : ManifoldSpinStructure Q.orientation 3) (CB : Finset (Fin B.numComponents)),
        sQ.AgreesAlong sN ψ₂ (j '' closedBall 0 1) → B.HasSublinkParity CB sQ φB → CB' = CB := by
  classical
  obtain ⟨τA₀, φA, σA₀, hτA₀, gA₀, hparA⟩ := hA
  -- thin tubes, in balls
  obtain ⟨RA, hRA0, hRA⟩ := exists_norm_squeezed_le hτA₀.1
  obtain ⟨RB, hRB0, hRB⟩ := exists_norm_squeezed_le hB.1
  have hτA := hτA₀.shrink (δ := fun _ => 1) fun _ => one_pos
  have gA := gA₀.shrink (δ := fun _ => 1) fun _ => one_pos
  have hτB := hB.shrink (δ := fun _ => 1) fun _ => one_pos
  have gB' := gB.shrink (δ := fun _ => 1) fun _ => one_pos
  set TA : Fin A.numComponents → ℝ × ℂ → E3 := fun k q => τA₀ k (q.1, squeeze 1 q.2)
  set TB : Fin B.numComponents → ℝ × ℂ → E3 := fun k q => τB k (q.1, squeeze 1 q.2)
  set c : ℝ := 2 * RB + 1 with hc_def
  have hc : 0 < c := by positivity
  have hcR : RB < c / 2 := by linarith
  set p : E3 := EuclideanSpace.single 0 (RA + 2)
  set u := farDisc p
  -- positions
  have hx : ∀ x : E3, |x 0| ≤ ‖x‖ := fun x => by
    simpa using PiLp.norm_apply_le (p := 2) x 0
  have hA0 : ∀ k q, TA k q 0 < RA + 1 := fun k q => by
    linarith [(abs_le.1 ((hx _).trans (hRA k q))).2]
  have hB0 : ∀ k q, RA + 1 < p 0 + c⁻¹ * TB k q 0 := fun k q => by
    have := (abs_le.1 ((hx _).trans (hRB k q))).1
    have h' : -(1 / 2) < c⁻¹ * TB k q 0 := by
      rw [inv_mul_eq_div, lt_div_iff₀ hc]
      linarith
    simp [p]
    linarith
  have hu0 : ∀ v : E3, RA + 1 < (p + ballShrink v).ofLp 0 := fun v => by
    simp [p]
    linarith [(abs_lt.1 ((hx _).trans_lt (norm_ballShrink_lt v))).1]
  have huA : ∀ k q v, u v ≠ toSphereThree (TA k q) := fun k q v e =>
    (hA0 k q).not_gt (toSphereThree_injective e ▸ hu0 v)
  have hwB : ∀ k q v, poleDisc c v ≠ toSphereThree (TB k q) := fun k q v =>
    poleDisc_ne_toSphereThree hc ((hRB k q).trans hcR.le) v
  have huL : ∀ v, u v ∉ A.toLink.sphereImage := fun v => by
    rw [← gA.tubes.tubeCores_toSphereThree]
    exact fun hm => let ⟨k, t, e⟩ := mem_iUnion.1 hm; huA k (t, 0) v e.symm
  have hwL : ∀ v, poleDisc c v ∉ B.toLink.sphereImage := fun v => by
    rw [← gB'.tubes.tubeCores_toSphereThree]
    exact fun hm => let ⟨k, t, e⟩ := mem_iUnion.1 hm; hwB k (t, 0) v e.symm
  -- the two gluings moved onto the discs
  have eA := gA.isSurgeryExchange
  have eB := gB'.isSurgeryExchange
  obtain ⟨D₁, hD₁, hD₁e⟩ := IsOrientedDisc.exists_isotopy_eqOn (by norm_num)
    (isOrientedDisc_comp (isOrientedDisc_farDisc p) huL gA.exterior_localDiffeomorph
      gA.exterior_injective fun q hq =>
        gA.preservesOrientationAt_exterior hq A.toLink.isClosed_sphereImage) h.disc₁
  obtain ⟨D₂, hD₂, hD₂e⟩ := IsOrientedDisc.exists_isotopy_eqOn (by norm_num)
    (isOrientedDisc_comp (isOrientedDisc_poleDisc hc) hwL gB'.exterior_localDiffeomorph
      gB'.exterior_injective fun q hq => preservesOrientationAt_neg_neg_iff.2
        (gB'.preservesOrientationAt_exterior hq B.toLink.isClosed_sphereImage)) h.disc₂
  have hD₁o := hD₁.isCompactlyIsotopicToId.isOrientationPreserving (o := P.orientation)
  have hD₂o := hD₂.isCompactlyIsotopicToId.isOrientationPreserving (o := Q.orientation)
  -- the sphere as the sum of two
  obtain ⟨θ₁, θ₂, hS, hθ₁, hθ₂⟩ := (isOrientedDisc_farDisc p).exists_sphereSummand hc
  let Θ₁ : SphereThree → SphereThree := fun x => if hx : x = u 0 then x else θ₁ ⟨x, hx⟩
  let Θ₂ : SphereThree → SphereThree := fun x => if hx : x = poleDisc c 0 then x else θ₂ ⟨x, hx⟩
  have dA : ∀ k q, toSphereThree (TA k q) ∉ u '' closedBall 0 1 := fun k q ⟨v, _, e⟩ =>
    huA k q v e
  have dB : ∀ k q, toSphereThree (TB k q) ∉ poleDisc c '' closedBall 0 1 := fun k q ⟨v, _, e⟩ =>
    hwB k q v e
  obtain ⟨S, F, hex, hF₁, hF₂⟩ := (eA.comp_diffeomorphism D₁.bijective D₁.isLocalDiffeomorph
      hD₁o).exists_connectedSum
    (eB.comp_diffeomorphism D₂.bijective D₂.isLocalDiffeomorph hD₂o) hS h dA hD₁e dB hD₂e
    (Θ₁ := Θ₁) (fun x => dif_neg x.2) (Θ₂ := Θ₂) fun x => dif_neg x.2
  -- the tubes of the union
  have hΘB : ∀ (y : E3), ‖y‖ ≤ RB → Θ₂ (toSphereThree y) = toSphereThree (p + c⁻¹ • y) :=
    fun y hy => by
    have hne : toSphereThree y ≠ poleDisc c 0 := by
      rw [poleDisc_zero]
      exact toSphereThree_ne_northPole y
    rw [show Θ₂ (toSphereThree y) = θ₂ ⟨_, hne⟩ from dif_neg hne, hθ₂ y hne (hy.trans hcR.le)]
    refine congrArg (fun w => toSphereThree (p + w)) (ballShrink_of_norm_le ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    linarith
  have hΘA : ∀ q, q ∉ u '' closedBall 0 1 → Θ₁ q = q := fun q hq => by
    have hne : q ≠ u 0 := fun e => hq ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
    rw [show Θ₁ q = θ₁ ⟨q, hne⟩ from dif_neg hne]
    exact hθ₁ _ hq
  set T : Fin (A.numComponents + B.numComponents) → ℝ × ℂ → E3 :=
    Fin.append TA fun k q => p + c⁻¹ • TB k q
  have hT : (Fin.append (fun k => Θ₁ ∘ fun q => toSphereThree (TA k q))
      fun k => Θ₂ ∘ fun q => toSphereThree (TB k q)) = fun k q => toSphereThree (T k q) := by
    funext k q
    induction k using Fin.addCases with
    | left k => simpa [T] using hΘA _ (dA k q)
    | right k => simpa [T] using hΘB _ (hRB k q)
  rw [hT] at hex
  have hAL : ∀ k t, A.curve k t 0 < RA + 1 := fun k t => by
    have := hA0 k (t, 0)
    rwa [show TA k (t, 0) = A.curve k t from hτA.1.core k t] at this
  have hBL : ∀ k t, RA + 1 < p 0 + c⁻¹ * B.curve k t 0 := fun k t => by
    have := hB0 k (t, 0)
    rwa [show TB k (t, 0) = B.curve k t from hτB.1.core k t] at this
  have hap : A.IsApart (B.moved (inv_pos.2 hc).ne' p) := fun k l t t' e => by
    have := hBL l t'
    rw [show p 0 + c⁻¹ * B.curve l t' 0 = A.curve k t 0 by simp [e, moved]] at this
    exact (hAL k t).not_gt this
  set G := A.join (B.moved (inv_pos.2 hc).ne' p) hap
  have hTG : G.toLink.HasTubeFramings T G.framingNumber :=
    hasTubeFramings_join_moved hτA hτB (inv_pos.2 hc) hap fun k q l r e => by
      have := hB0 l r
      rw [show p 0 + c⁻¹ * TB l r 0 = TA k q 0 by simp [e, TA, TB]] at this
      exact (hA0 k q).not_gt this
  have gG := hTG.1.isSurgeryGluing_of_isSurgeryExchange hex
  -- the two sides
  let Φ₁ : P.carrier → N.carrier := fun x =>
    if hx : x = i 0 then F SphereThree.northPole else ψ₁ ⟨x, hx⟩
  let Φ₂ : Q.carrier → N.carrier := fun x =>
    if hx : x = j 0 then F SphereThree.northPole else ψ₂ ⟨x, hx⟩
  have hΦ₁ : ∀ x : puncturedAt (𝓡 3) (i 0), Φ₁ x = ψ₁ x := fun x => dif_neg x.2
  have hΦ₂ : ∀ x : puncturedAt (𝓡 3) (j 0), Φ₂ x = ψ₂ x := fun x => dif_neg x.2
  have h0 : (0 : E3) ∈ closedBall (0 : E3) 1 := mem_closedBall_self zero_le_one
  set value : Fin G.numComponents → ZMod 2 := fun k =>
    sN.monodromy (closedCurveClass (gG.exteriorFrame.comp (gG.tubes.discCircle k)))
  have hleft : ∀ k : Fin A.numComponents,
      value (Fin.castAdd B.numComponents k) = if k ∈ CA then 1 else 0 := fun k => by
    rw [← (hasSublinkParity_iff gA CA sP).1 hparA k]
    have hx : ∀ z : Circle, D₁ (φA (toSphereThree (TA k (0, z)))) ∉ i '' closedBall 0 1 := by
      rintro z ⟨v, hv, e⟩
      refine huA k (0, z) v (gA.exterior_injective (huL v) ?_
        (D₁.injective ((hD₁e hv).trans e)))
      rw [← gA.tubes.tubeCores_toSphereThree]
      exact fun hm => Circle.coe_ne_zero z (eA.source_tubes.mem_tubeCores_iff.1 hm)
    refine monodromy_exteriorFrame_eq (a := 1) (p := 0) (Φ := Φ₁) h₁ gA gG hD₁ hΦ₁
      (fun x hx => ((h.isOpenPush₁ hΦ₁).isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
      one_pos _ _ (fun z => ?_)
      (fun z => ⟨fun e => hx z ⟨0, h0, e.symm⟩, hx z⟩) fun z => ?_
    · show T (Fin.castAdd _ k) (0, z) = 0 + (1 : ℝ) • TA k (0, z)
      simp [T]
    · refine eventually_of_mem (((eA.source_tubes.isOpen_compl_tubeCores.inter
        ((isCompact_closedBall _ _).image (isOrientedDisc_farDisc p).isOpenEmbedding.continuous
          ).isClosed.isOpen_compl).preimage continuous_toSphereThree).mem_nhds
        ⟨fun hm => Circle.coe_ne_zero z (eA.source_tubes.mem_tubeCores_iff.1 hm), dA k _⟩)
        fun y ⟨hy, hyu⟩ => ?_
      have hne : toSphereThree y ≠ u 0 := fun e => hyu ⟨0, h0, e.symm⟩
      obtain ⟨ha, e⟩ := hF₁ ⟨toSphereThree y, hne⟩ hy
      rw [hθ₁ ⟨toSphereThree y, hne⟩ hyu] at e
      show F (toSphereThree (0 + (1 : ℝ) • y)) = _
      rw [zero_add, one_smul]
      exact e.trans (hΦ₁ ⟨_, ha⟩).symm
  refine ⟨c⁻¹, inv_pos.2 hc, p, RA + 1, hap,
    Finset.univ.filter fun k => value (Fin.natAdd A.numComponents k) = 1, hAL, hBL,
    ⟨T, F, S, hTG, gG, (hasSublinkParity_iff gG _ sN).2 fun k => ?_⟩, fun sQ CB hs hpar => ?_⟩
  · obtain ⟨k, rfl⟩ := (joinEquiv hap).surjective k
    show value (joinEquiv hap k) = _
    refine Eq.trans ?_ (if_congr (Finset.mem_map' (joinEquiv hap).toEmbedding).symm rfl rfl)
    rcases k with k | k
    · refine Eq.trans ?_ (if_congr Finset.inl_mem_disjSum.symm rfl rfl)
      exact hleft k
    · refine Eq.trans ?_ (if_congr (Finset.inr_mem_disjSum.trans (Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ k)))).symm rfl rfl)
      exact (by decide : ∀ x : ZMod 2, x = if x = 1 then 1 else 0)
        (value (Fin.natAdd A.numComponents k))
  · have hright : ∀ k : Fin B.numComponents,
        value (Fin.natAdd A.numComponents k) = if k ∈ CB then 1 else 0 := fun k => by
      rw [← (hasSublinkParity_iff gB' CB sQ).1 hpar k]
      have hx : ∀ z : Circle, D₂ (φB (toSphereThree (TB k (0, z)))) ∉ j '' closedBall 0 1 := by
        rintro z ⟨v, hv, e⟩
        refine hwB k (0, z) v (gB'.exterior_injective (hwL v) ?_
          (D₂.injective ((hD₂e hv).trans e)))
        rw [← gB'.tubes.tubeCores_toSphereThree]
        exact fun hm => Circle.coe_ne_zero z (eB.source_tubes.mem_tubeCores_iff.1 hm)
      refine monodromy_exteriorFrame_eq (a := c⁻¹) (p := p) (Φ := Φ₂) hs gB' gG hD₂ hΦ₂
        (fun x hx => ((h.isOpenPush₂ hΦ₂).isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
        (inv_pos.2 hc) _ _ (fun z => ?_)
        (fun z => ⟨fun e => hx z ⟨0, h0, e.symm⟩, hx z⟩) fun z => ?_
      · show T (Fin.natAdd _ k) (0, z) = p + c⁻¹ • TB k (0, z)
        simp [T]
      · refine eventually_of_mem (((eB.source_tubes.isOpen_compl_tubeCores.preimage
          continuous_toSphereThree).inter isOpen_ball).mem_nhds
          ⟨fun hm => Circle.coe_ne_zero z (eB.source_tubes.mem_tubeCores_iff.1 hm),
            mem_ball_zero_iff.2 ((hRB k (0, z)).trans_lt hcR)⟩)
          fun y ⟨hy, hyb⟩ => ?_
        rw [mem_ball_zero_iff] at hyb
        have hne : toSphereThree y ≠ poleDisc c 0 := by
          rw [poleDisc_zero]
          exact toSphereThree_ne_northPole y
        obtain ⟨hb, e⟩ := hF₂ ⟨toSphereThree y, hne⟩ hy
        rw [hθ₂ y hne hyb.le] at e
        show F (toSphereThree (p + c⁻¹ • y)) = _
        refine Eq.trans (congrArg F ?_) (e.trans (hΦ₂ ⟨_, hb⟩).symm)
        refine congrArg (fun w => toSphereThree (p + w)) (ballShrink_of_norm_le ?_).symm
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
        linarith
    ext k
    rw [Finset.mem_filter, hright k]
    by_cases hk : k ∈ CB <;> simp [hk]

/-- A connected sum of two presented spin structures is presented with the sum of the residues. -/
theorem exists_presentsSpin_connectedSum [ConnectedSpace P.carrier] [ConnectedSpace Q.carrier]
    {i : E3 → P.carrier} {j : E3 → Q.carrier} {ψ₁ : puncturedAt (𝓡 3) (i 0) → N.carrier}
    {ψ₂ : puncturedAt (𝓡 3) (j 0) → N.carrier}
    (h : IsOrientedConnectedSumBy P.orientation Q.orientation N.orientation i j ψ₁ ψ₂)
    {sP : ManifoldSpinStructure P.orientation 3} {sQ : ManifoldSpinStructure Q.orientation 3}
    {sN : ManifoldSpinStructure N.orientation 3}
    (h₁ : sP.AgreesAlong sN ψ₁ (i '' closedBall 0 1))
    (h₂ : sQ.AgreesAlong sN ψ₂ (j '' closedBall 0 1)) {A B : SpatialFramedLink}
    {CA : Finset (Fin A.numComponents)} {CB : Finset (Fin B.numComponents)} {mA mB : ZMod 16}
    (hA : A.PresentsSpin CA sP) (hB : B.PresentsSpin CB sQ) (rA : A.HasRokhlinResidue CA mA)
    (rB : B.HasRokhlinResidue CB mB) :
    ∃ (G : SpatialFramedLink) (C : Finset (Fin G.numComponents)), G.PresentsSpin C sN ∧
      G.HasRokhlinResidue C (mA + mB) ∧ (A.IsFlat → B.IsFlat → G.IsFlat) := by
  obtain ⟨τB, φB, σB, hτB, gB, hparB⟩ := hB
  obtain ⟨a, ha, p, L, hap, CB', hAL, hBL, hG, hCB⟩ :=
    exists_presentsSpin_join h h₁ hA hτB gB
  obtain rfl := hCB sQ CB h₂ hparB
  exact ⟨_, _, hG, rA.join_moved rB ha hap hAL hBL,
    fun fA fB => fA.join_moved fB ha hap hAL hBL⟩

end Canon.SpatialFramedLink

end
