/-
Coordinates of the points of a family from a slice of curves with one more mark.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveHolomorphic
import Canon.Lemmas.StableMappingClass.Recon.Framed.AddPoint
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.Injective

/-!
# Lifting the points of a family into a slice

Near a point of a fibre off the marks, a chart of the total space of a ball family composed with a
lift gives the parameters of the curves with that point as one more mark in a rigid slice.  When
these are injective they are coordinates.

## Main results

* `StableMappingClass.Recon.exists_differentiableOn_inverse`.
* `StableMappingClass.Recon.BallFamilyData.exists_pointLift`.
* `StableMappingClass.Recon.Framing.exists_injOn_pointLift`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- An injective holomorphic map between open sets of one space has a holomorphic inverse. -/
theorem exists_differentiableOn_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → E} {O : Set E} (hO : IsOpen O)
    (hf : DifferentiableOn ℂ f O) (hinj : InjOn f O) :
    ∃ g : E → E, DifferentiableOn ℂ g (f '' O) ∧ IsOpen (f '' O) ∧ ∀ z ∈ O, g (f z) = z := by
  classical
  have := FiniteDimensional.complete ℂ E
  refine ⟨invFunOn f O, ?_, ?_, fun z hz => hinj.leftInvOn_invFunOn hz⟩
  all_goals
    have key : ∀ z ∈ O, ∃ A : E ≃L[ℂ] E, HasStrictFDerivAt f (A : E →L[ℂ] E) z := fun z hz => by
      refine ⟨(LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap
        (bijective_fderiv_of_injOn rfl hO hf hinj hz)).toContinuousLinearEquiv, ?_⟩
      exact ((contDiffOn_of_differentiableOn hO hf).contDiffAt (hO.mem_nhds hz)).hasStrictFDerivAt'
        ((hf.differentiableAt (hO.mem_nhds hz)).hasFDerivAt) (by simp)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, hA⟩ := key z hz
    exact (hA.to_local_left_inverse (eventually_of_mem (hO.mem_nhds hz) fun w hw =>
      hinj.leftInvOn_invFunOn hw)).hasFDerivAt.differentiableAt.differentiableWithinAt
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, hA⟩ := key z hz
    rw [← hA.map_nhds_eq_of_equiv]
    exact image_mem_map (hO.mem_nhds hz)

variable {g n d : ℕ}

/-- An isomorphism carrying the further point to the further point gives the same class. -/
theorem mk_extraMark_eq {C D : StableNodalCurve g n} (hC : C.nodes = 0) (hD : D.nodes = 0)
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) {x : C.carrier}
    {hx : x ∉ range C.mark} {y : D.carrier} {hy : y ∉ range D.mark} (hxy : e.toEquiv x = y) :
    StableNodalCurve.Moduli.mk (extraMark C hC x hx) =
      StableNodalCurve.Moduli.mk (extraMark D hD y hy) := by
  refine mk_eq_mk_iff.2 ⟨e, isNodalIso_of_equiv (finCongr (hC.trans hD.symm))
    (fun k => (Fin.cast hC k).elim0) fun j => ?_⟩
  induction j using Fin.lastCases with
  | last => simp only [extraMark, Fin.snoc_last]; exact hxy.symm
  | cast j => simp only [extraMark, Fin.snoc_castSucc]; exact he.2 j

/-- The same class comes from an isomorphism carrying the further point to the further point. -/
theorem exists_iso_of_mk_extraMark_eq {C D : StableNodalCurve g n} {hC : C.nodes = 0}
    {hD : D.nodes = 0} {x : C.carrier} {hx : x ∉ range C.mark} {y : D.carrier}
    {hy : y ∉ range D.mark} (h : StableNodalCurve.Moduli.mk (extraMark C hC x hx) =
      StableNodalCurve.Moduli.mk (extraMark D hD y hy)) :
    ∃ e : RiemannSurface.Biholomorph C.carrier D.carrier,
      IsNodalIso C D e ∧ e.toEquiv x = y := by
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 h
  refine ⟨e, isNodalIso_of_equiv (finCongr (hC.trans hD.symm))
    (fun k => (Fin.cast hC k).elim0) fun j => ?_, ?_⟩
  · simpa [extraMark] using he.2 j.castSucc
  · simpa [extraMark, eq_comm] using he.2 (Fin.last n)

namespace BallFamilyData

variable (B : BallFamilyData g n d)

/-- **The points near a point of a fibre lift into a slice.** -/
theorem exists_pointLift {S : BallFamilyData g (n + 1) (d + 1)} {C : StableNodalCurve g (n + 1)}
    (hS : IsRigidSlice S C) (b : BallBase d) {x : (B.curve b).carrier}
    (hx : x ∉ range (B.curve b).mark) (hC : StableNodalCurve.Moduli.mk
      (extraMark (B.curve b) (B.nodes_eq b) x hx) = StableNodalCurve.Moduli.mk C) :
    ∃ (Θ : OpenPartialHomeomorph B.total (Fin (d + 1) → ℂ))
      (ψ : (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ),
      B.incl b x ∈ Θ.source ∧ MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) Θ
        Θ.source ∧
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) Θ.symm Θ.target ∧
      DifferentiableOn ℂ ψ Θ.target ∧ ψ (Θ (B.incl b x)) = 0 ∧
      ∀ y ∈ Θ.source, ∃ (b' : BallBase d) (x' : (B.curve b').carrier)
        (hx' : x' ∉ range (B.curve b').mark) (hc : ψ (Θ y) ∈ ball (0 : Fin (d + 1) → ℂ) 1),
        B.incl b' x' = y ∧ StableNodalCurve.Moduli.mk (S.curve ⟨_, hc⟩) =
          StableNodalCurve.Moduli.mk (extraMark (B.curve b') (B.nodes_eq b') x' hx') := by
  obtain ⟨r, hr, hsub, Ψ, P, -, hmem, h0, hsnd, hd, hd', -, hP⟩ := B.exists_pointFamily b hx
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set A : (ℂ × (Fin d → ℂ)) ≃L[ℂ] (Fin (d + 1) → ℂ) :=
    (ContinuousLinearEquiv.prodComm ℂ ℂ (Fin d → ℂ)).trans
      (((ContinuousLinearEquiv.smulLeft (Units.mk0 (r : ℂ)⁻¹ (inv_ne_zero hr0))).prodCongr
        (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm).trans (appendEquiv d 1))
  have hA : ∀ p : ℂ × (Fin d → ℂ), A p = appendEquiv d 1 ((r : ℂ)⁻¹ • p.2, fun _ => p.1) :=
    fun _ => rfl
  -- the curve over the coordinates of a point
  have hcurve : ∀ y ∈ Ψ.source, ∀ hc : A (Ψ y) ∈ ball (0 : Fin (d + 1) → ℂ) 1,
      ∃ (b' : BallBase d) (x' : (B.curve b').carrier) (hx' : x' ∉ range (B.curve b').mark),
        B.incl b' x' = y ∧
          P.curve ⟨A (Ψ y), hc⟩ = extraMark (B.curve b') (B.nodes_eq b') x' hx' := by
    intro y hy hc
    obtain ⟨x', hx', hPc, hi⟩ := hP ⟨A (Ψ y), hc⟩
    refine ⟨_, x', hx', hi.trans ?_, hPc⟩
    have h1 : (baseFst ⟨A (Ψ y), hc⟩ : Fin d → ℂ) = (r : ℂ)⁻¹ • (Ψ y).2 := funext fun i => by
      simp [baseFst, hA, appendEquiv_apply]
    have h2 : (baseSnd ⟨A (Ψ y), hc⟩ : Fin 1 → ℂ) 0 = (Ψ y).1 := by
      simp [baseSnd, hA, appendEquiv_apply]
    rw [h1, h2, smul_inv_smul₀ hr0, Prod.mk.eta, Ψ.left_inv hy]
  have hA0 : A (Ψ (B.incl b x)) = 0 := by rw [h0]; exact map_zero A
  obtain ⟨b₁, x₁, hx₁, hi₁, hP₁⟩ := hcurve _ hmem (by rw [hA0]; exact mem_ball_self one_pos)
  obtain rfl : b₁ = b := Subtype.ext (by rw [← B.proj_incl b₁ x₁, hi₁, B.proj_incl])
  obtain rfl : x₁ = x := (B.isFibre_incl b₁).2.1 hi₁
  have hiso : Isomorphic (P.curve (ballCentre (d + 1))) C := by
    refine mk_eq_mk_iff.1 (Eq.trans ?_ hC)
    rw [← hP₁]
    exact congrArg (fun c => StableNodalCurve.Moduli.mk (P.curve c)) (Subtype.ext hA0.symm)
  obtain ⟨ρ, ⟨hρ, hρ1⟩, ψ, hψd, hψ0, hψ⟩ := hS.lift _ P hiso
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have := hψd.continuousOn.continuousAt (ball_mem_nhds _ hρ)
    rwa [ContinuousAt, hψ0] at this
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem (hψt (ball_mem_nhds (0 : Fin (d + 1) → ℂ) one_pos)) (ball_mem_nhds _ hρ))
  set Θ := (Ψ.transHomeomorph A.toHomeomorph).trans
    (OpenPartialHomeomorph.ofSet (ball 0 δ) isOpen_ball)
  have hsrc : ∀ y, y ∈ Θ.source ↔ y ∈ Ψ.source ∧ A (Ψ y) ∈ ball 0 δ := fun y => Iff.rfl
  have hΘ : (Θ : B.total → Fin (d + 1) → ℂ) = fun y => A (Ψ y) := rfl
  refine ⟨Θ, ψ, (hsrc _).2 ⟨hmem, by rw [hA0]; exact mem_ball_self hδ⟩, ?_, ?_,
    hψd.mono fun p hp => (hball hp.1).2, by simp only [hΘ]; rw [hA0, hψ0], fun y hy => ?_⟩
  · exact (A.toContinuousLinearMap.mdifferentiable.comp_mdifferentiableOn hd).mono
      fun y hy => hy.1
  · exact hd'.comp A.symm.toContinuousLinearMap.mdifferentiable.mdifferentiableOn fun p hp => hp.2
  · obtain ⟨hys, hyb⟩ := (hsrc y).1 hy
    obtain ⟨hy1, hy2⟩ := hball hyb
    obtain ⟨b', x', hx', hi, hPc⟩ := hcurve y hys (ball_subset_ball hρ1 hy2)
    exact ⟨b', x', hx', hy1, hi, (hψ ⟨_, ball_subset_ball hρ1 hy2⟩ hy1 hy2).trans
      (congrArg StableNodalCurve.Moduli.mk hPc)⟩

end BallFamilyData

/-- **In an injectively charted framed family the lift is injective** round a point fixed by no
automorphism. -/
theorem Framing.exists_injOn_pointLift (hn : 0 < n) (hg : 2 < 2 * g + n)
    {B : BallFamilyData g n d} (v : Framing B) {W : Set (BallBase d × (Fin n → ℂˣ))}
    (hW : IsOpen W) (hinj : InjOn (fun q => q.2 • v.classMap q.1) W) {b : BallBase d}
    {t : Fin n → ℂˣ} (hq : (b, t) ∈ W) {x : (B.curve b).carrier}
    (hfix : ∀ e, IsNodalIso (B.curve b) (B.curve b) e → e.toEquiv x = x → ∀ y, e.toEquiv y = y)
    {S : BallFamilyData g (n + 1) (d + 1)}
    {Θ : OpenPartialHomeomorph B.total (Fin (d + 1) → ℂ)}
    {ψ : (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ} (hmem : B.incl b x ∈ Θ.source)
    (hlift : ∀ y ∈ Θ.source, ∃ (b' : BallBase d) (x' : (B.curve b').carrier)
      (hx' : x' ∉ range (B.curve b').mark) (hc : ψ (Θ y) ∈ ball (0 : Fin (d + 1) → ℂ) 1),
      B.incl b' x' = y ∧ StableNodalCurve.Moduli.mk (S.curve ⟨_, hc⟩) =
        StableNodalCurve.Moduli.mk (extraMark (B.curve b') (B.nodes_eq b') x' hx')) :
    ∃ O ⊆ Θ.target, IsOpen O ∧ Θ (B.incl b x) ∈ O ∧ InjOn ψ O := by
  obtain ⟨N, hN, N', hN', hNN⟩ :=
    mem_nhds_prod_iff.1 (v.eventually_eq_of_iso hn hg hW hinj hq hfix)
  set M := interior (Θ.source ∩ (N ∩ N'))
  refine ⟨Θ '' M, ?_, Θ.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans inter_subset_left), mem_image_of_mem _ (mem_interior_iff_mem_nhds.2
      (inter_mem (Θ.open_source.mem_nhds hmem) (inter_mem hN hN'))), ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Θ.map_source (interior_subset hy).1
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
  obtain ⟨hy₁s, hy₁N, -⟩ := interior_subset hy₁
  obtain ⟨hy₂s, -, hy₂N⟩ := interior_subset hy₂
  obtain ⟨b₁, x₁, hx₁, hc₁, rfl, hm₁⟩ := hlift y₁ hy₁s
  obtain ⟨b₂, x₂, hx₂, hc₂, rfl, hm₂⟩ := hlift y₂ hy₂s
  obtain ⟨e, he, hex⟩ := exists_iso_of_mk_extraMark_eq (hm₁.symm.trans
    (Eq.trans (congrArg (fun c => StableNodalCurve.Moduli.mk (S.curve c))
      (Subtype.ext heq)) hm₂))
  exact congrArg Θ (hNN (mk_mem_prod hy₁N hy₂N) b₁ x₁ b₂ x₂ rfl rfl e he hex)

end StableMappingClass.Recon
