/-
Pushing a compact set across a planar annulus of a surface.
-/
import Canon.Lemmas.Bordism.PlanarDisc
import Canon.Lemmas.Bordism.GenusAnnulus
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.GluingSwap
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.PlanarDomain.PolarDiffeo
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.FiniteGeneration.BallEngulf
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Pushing a compact set across a planar annulus

Let `X` be a connected bordism of genus zero from the circle to the circle: an annulus.  This file
shows that a compact set of a surface which contains a copy of `X` can be pushed, along the
surface and inside the annulus, from the outgoing circle towards the incoming circle, by a smooth
family of injective orientation-preserving maps of the surface starting at the identity.  This
is the move which brings a compact set of a surface of finite type into the interior of a compact
piece, one end at a time.

The annulus is recognised as follows.  Capping off the outgoing circle by a disc gives a connected
bordism of genus zero with one boundary circle, which is a disc
(`BordismB.equiv_disc_of_genus_eq_zero`), so a smooth domain of the plane with image the closed
unit disc.  In this picture the annulus is the closed unit disc minus the image of the open unit
disc under a chart `h` of the cap, which extends over the collar of the capped circle to an
injective local diffeomorphism of the open disc of radius `3 / 2` into the open unit disc.  The
family is then the one of `BallEngulf.exists_family`, which squeezes the image of `h` and pushes
everything else towards the unit circle, implanted into the surface
(`Manifold.implantOn`).

## Main definitions and results

* `Manifold.IsSmoothDomain.isLocalDiffeomorphAt_invFun`: the inverse of the inclusion of a smooth
  domain is a local diffeomorphism at the points of which the domain is a neighbourhood.
* `BordismB.exists_isSmoothDomain_glue_cap`: a capped annulus is a smooth domain of the plane,
  the closed unit disc.
* `BordismB.capChart`: the chart of the cap and of the collar of the capped circle.
* `BordismB.exists_annulusModel`: the planar model of an annulus.
* `BordismB.exists_push_of_annulus`: the family which pushes a compact set across an annulus of a
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Linear maps near an invertible one differ from it by a map of positive determinant. -/
private theorem eventually_det_pos_of_continuousAt {D : ℝ → E →L[ℝ] E} {t₀ : ℝ}
    (hD : ContinuousAt D t₀) (A : E ≃ₗ[ℝ] E) (hA : ∀ v, D t₀ v = A v) :
    ∀ᶠ t in 𝓝 t₀, ∀ C : E ≃ₗ[ℝ] E, (∀ v, D t v = C (A v)) →
      0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℝ] E, ∀ v, R v = A.symm v :=
    ⟨LinearMap.toContinuousLinearMap (A.symm : E →ₗ[ℝ] E), fun _ => rfl⟩
  have h0 : Continuous fun K : E →L[ℝ] E => (K.comp R).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h3 : (D t₀).comp R = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun v => by
    change D t₀ (R v) = v
    rw [hR, hA, A.apply_symm_apply]
  have h4 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  have h2 : 0 < ((D t₀).comp R).det := by
    rw [h3, h4]
    exact one_pos
  have h1 : ∀ᶠ t in 𝓝 t₀, 0 < ((D t).comp R).det :=
    ((h0.tendsto (D t₀)).comp hD).eventually_const_lt h2
  filter_upwards [h1] with t ht C hC
  have h5 : (C : E →ₗ[ℝ] E) = (((D t).comp R : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    LinearMap.ext fun v => by
      change C v = D t (R v)
      rw [hR, hC, A.apply_symm_apply]
  rw [h5]
  exact ht

/-- For a jointly `C¹` family of maps with bijective differentials at a fixed point, preserving
orientation there is a locally constant condition on the parameter. -/
private theorem eventually_preservesAt_iff_of_family {o : Orientation I M} {f : ℝ → M → M}
    {x₀ : M} (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f t₀) x₀) := by
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      (hf t₀).continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H (f t₀ x₀)).source := mem_chart_source H (f t₀ x₀)
  -- the differentials in fixed coordinates
  obtain ⟨D, hD, hDx⟩ : ∃ D : ℝ → E →L[ℝ] E, ContinuousAt D t₀ ∧
      ∀ t, f t x₀ ∈ (chartAt H (f t₀ x₀)).source → ∀ v : E,
        D t v = tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀) (mfderiv I I (f t) x₀ v) := by
    refine ⟨inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₀,
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₀) contMDiffAt_const
        le_rfl).continuousAt, fun t ht v => ?_⟩
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₀ t v =
        tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E => L v) key
    exact h9.trans (congrArg (fun u => tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I (f t) x₀ u)) h8)
  have hL : ∀ L : E →L[ℝ] E, Function.Bijective L → ∃ A : E ≃ₗ[ℝ] E, ∀ v, A v = L v :=
    fun L h => ⟨LinearEquiv.ofBijective (L : E →ₗ[ℝ] E) h, fun _ => rfl⟩
  obtain ⟨A, hA⟩ := hL (mfderiv I I (f t₀) x₀) (hbij t₀)
  have h2 : ∀ u : E, tangentCoordChange I (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
    tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
  have hdet := eventually_det_pos_of_continuousAt hD A fun v =>
    (hDx t₀ hfx₀ v).trans ((h2 _).trans (hA v).symm)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H (f t₀ x₀)).source :=
    hc.eventually ((chartAt H (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o.locally_const (f t₀ x₀))
  have hsymm : ∀ (B : E ≃ₗ[ℝ] E) (a b : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) B a = b →
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) B.symm b = a := fun B a b h => by
    rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact h.symm
  filter_upwards [hdet, h5, h7] with t ht ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDB : ∀ v : E, D t v = B' (mfderiv I I (f t) x₀ v) := fun v =>
    (hDx t ht5 v).trans (hB' (mfderiv I I (f t) x₀ v)).symm
  obtain ⟨L, hLt⟩ := hL (mfderiv I I (f t) x₀) (hbij t)
  obtain ⟨C, hC⟩ : ∃ C : E ≃ₗ[ℝ] E, ∀ v, C (A v) = B' (L v) :=
    ⟨A.symm.trans (L.trans B'), fun v =>
      congrArg (fun u : E => B' (L u)) (A.symm_apply_apply v)⟩
  have hCA : ∀ v : E, D t v = C (A v) := fun v =>
    (hDB v).trans ((congrArg (fun u : E => B' u) (hLt v)).symm.trans (hC v).symm)
  have hCD : ∀ v : E, D t v = C (mfderiv I I (f t₀) x₀ v) := fun v =>
    (hCA v).trans (congrArg (fun u : E => C u) (hA v))
  have hpos : 0 < LinearMap.det (C : E →ₗ[ℝ] E) := ht C hCA
  have hpos' : 0 < LinearMap.det (C.symm : E →ₗ[ℝ] E) := by
    rw [LinearEquiv.det_coe_symm]
    exact inv_pos.2 hpos
  constructor
  · intro h
    have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t x₀))
        (mfderiv I I (f t) x₀) := h
    have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'.symm
        (by rw [_root_.Orientation.map_refl]; rfl)
        (by exact hsymm B' _ _ hB'o) h'
        (fun v => (B'.symm_apply_eq.2 (hDB v)).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C
      (by rw [_root_.Orientation.map_refl]; rfl)
      (by exact (_root_.Orientation.map_eq_iff_det_pos _ C (Fintype.card_fin _)).2 hpos) h1 hCD
  · intro h
    have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₀ x₀))
        (mfderiv I I (f t₀) x₀) := h
    have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C.symm
        (by rw [_root_.Orientation.map_refl]; rfl)
        (by exact (_root_.Orientation.map_eq_iff_det_pos _ C.symm (Fintype.card_fin _)).2 hpos')
        h' (fun v => (C.symm_apply_eq.2 (hCD v)).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'
      (by rw [_root_.Orientation.map_refl]; rfl) hB'o h1 hDB

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_contMDiffAt_family {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have hl : IsLocallyConstant fun t => o.PreservesAt o (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (eventually_preservesAt_iff_of_family hf hbij s).mono fun _ hs => propext hs
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace t₀ t) h₀

end Manifold

namespace Manifold.IsSmoothDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [Nonempty A] {ι : A → V}

/-- The inverse of the inclusion of a smooth domain is a local diffeomorphism at the points of
which the domain is a neighbourhood. -/
theorem isLocalDiffeomorphAt_invFun (hA : IsSmoothDomain I ι) {z : V} (hz : range ι ∈ 𝓝 z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ (invFun ι) z := by
  have hsub : interior (range ι) ⊆ range ι := interior_subset
  refine hA.isLocalDiffeomorphAt (β := invFun ι) (γ := ι) (S := interior (range ι))
    (U := ι ⁻¹' interior (range ι)) isOpen_interior
    (isOpen_interior.preimage hA.contMDiff.continuous) (fun v hv => ?_) (fun _ hx => hx)
    (fun v hv => invFun_eq (hsub hv)) (fun x _ => leftInverse_invFun hA.injective x) ?_
    hA.contMDiff.contMDiffOn (mem_interior_iff_mem_nhds.2 hz)
  · change ι (invFun ι v) ∈ interior (range ι)
    rw [invFun_eq (hsub hv)]
    exact hv
  · exact contMDiffOn_id.congr fun v hv => invFun_eq (hsub hv)

/-- The inclusion of a smooth domain is a local diffeomorphism at the points whose image has the
domain as a neighbourhood. -/
theorem isLocalDiffeomorphAt_of_mem_nhds (hA : IsSmoothDomain I ι) {a : A}
    (ha : range ι ∈ 𝓝 (ι a)) : IsLocalDiffeomorphAt I 𝓘(ℝ, V) ∞ ι a := by
  have h1 := hA.isLocalDiffeomorphAt_invFun ha
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ι ∘ invFun ι) (ι a) := by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl 𝓘(ℝ, V) V ∞).isLocalDiffeomorph (ι a)) ?_
    filter_upwards [ha] with v hv
    exact (invFun_eq hv).symm
  have h3 := isLocalDiffeomorphAt_of_comp_right h1 h2
  rwa [leftInverse_invFun hA.injective a] at h3

end Manifold.IsSmoothDomain

namespace BordismB

open PlanarDomain Manifold

section CapModel

variable (X : BordismB circle circle)

/-- A connected bordism from the circle to the circle stays connected when its outgoing circle
is capped off by a disc. -/
theorem connectedSpace_glue_cap [ConnectedSpace X.carrier] :
    ConnectedSpace (glue X disc.reverse).carrier := by
  have hc : ConnectedSpace disc.reverse.carrier := connectedSpace_disc
  have h := isGluing_glue X disc.reverse
  have h1 : IsConnected (range (glueInl X disc.reverse)) :=
    isConnected_range (continuous_glueInl X disc.reverse)
  have h2 : IsConnected (range (glueInr X disc.reverse)) :=
    isConnected_range (continuous_glueInr X disc.reverse)
  have hne : (range (glueInl X disc.reverse) ∩ range (glueInr X disc.reverse)).Nonempty :=
    ⟨glueInl X disc.reverse (X.outCollar (halfLineMk 0, (1 : Circle))), mem_range_self _,
      _, ((h.eq_iff _ _).2 ⟨(1 : Circle), rfl, rfl⟩).symm⟩
  have hu : IsConnected (univ : Set (glue X disc.reverse).carrier) := by
    rw [← h.range_union]
    exact IsConnected.union hne h1 h2
  exact connectedSpace_iff_univ.2 hu

/-- A connected bordism of genus zero from the circle to the circle has genus zero when its
outgoing circle is capped off by a disc. -/
theorem genus_glue_cap [ConnectedSpace X.carrier] (hg : ∀ c, genus X c = 0)
    (c : ConnectedComponents (glue X disc.reverse).carrier) :
    genus (glue X disc.reverse) c = 0 := by
  have hc : ConnectedSpace disc.reverse.carrier := connectedSpace_disc
  have hcirc := connectedSpace_circle
  have hY := connectedSpace_glue_cap X
  have h := isGluing_glue X disc.reverse
  have hin : Bijective (disc.reverse.compIn : ConnectedComponents circle.carrier → _) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun w =>
      ⟨ConnectedComponents.mk (1 : Circle), Subsingleton.elim _ _⟩⟩
  have hcap : ∀ w, genus disc.reverse w = 0 := fun w =>
    (genus_reverse disc w).trans (genus_disc w)
  have key := genus_eq_of_bijective_right X.compOut disc.reverse.compIn h.compMap (genus X)
    (genus disc.reverse) (genus (glue X disc.reverse)) hin h.compMap_edge
    (h.compMap_inl_injective hin) hcap (fun c => genus_glue h (hasGenus _) (hasGenus _) c)
    (ConnectedComponents.mk (X.outCollar (halfLineMk 0, (1 : Circle))))
  rw [Subsingleton.elim c (h.compMap (Sum.inl (ConnectedComponents.mk
    (X.outCollar (halfLineMk 0, (1 : Circle)))))), key, hg]

/-- **A capped annulus is a disc.**  A connected bordism of genus zero from the circle to the
circle whose outgoing circle is capped off by a disc is a smooth domain of the plane, the closed
unit disc, with the incoming circle going to the unit circle by the identity. -/
theorem exists_isSmoothDomain_glue_cap [ConnectedSpace X.carrier] (hg : ∀ c, genus X c = 0) :
    ∃ Θ : (glue X disc.reverse).carrier → ℂ, IsSmoothDomain (𝓡∂ 2) Θ ∧
      range Θ = closedBall 0 1 ∧
      ∀ w : Circle, Θ (glueInl X disc.reverse (X.inCollar (halfLineMk 0, w))) = w := by
  have hconn : ConnectedSpace (glue X disc.reverse).reverse.carrier := connectedSpace_glue_cap X
  have e : (glue X disc.reverse).reverse.Equiv disc :=
    equiv_disc_of_genus_eq_zero _ fun c =>
      (genus_reverse (glue X disc.reverse) c).trans (genus_glue_cap X hg c)
  obtain ⟨ψ, -, -, ε, hε, hout⟩ := e
  obtain ⟨ι, hι⟩ := disc_spec
  refine ⟨fun y => ι (ψ y), hι.1.isSmoothDomain.comp_diffeomorph ψ, ?_, fun w => ?_⟩
  · rw [← hι.2.1]
    exact ψ.surjective.range_comp ι
  · have h1 : ψ ((glue X disc.reverse).reverse.outCollar (halfLineMk 0, w)) =
        disc.outCollar (halfLineMk 0, w) :=
      hout _ (by simpa [halfLineMk_val_zero] using hε)
    change ι (ψ ((glue X disc.reverse).reverse.outCollar (halfLineMk 0, w))) = w
    rw [h1]
    exact (hι.outCollar_eq_polar (halfLineMk 0, w)).trans (by simp [polar_zero_one_zero])

end CapModel

section CapChart

variable (X : BordismB circle circle) {D : BordismB (ClosedOrientedManifold.empty 1) circle}
  {ι : D.carrier → ℂ} [Nonempty D.carrier]

/-- The chart of a disc capping off the outgoing circle of a bordism, extended over the collar of
that circle: a point of the closed unit disc goes to the point of the cap with this image in the
standard model `ι` of the disc, and a point `κ(t) w` outside it, `0 < t`, goes to the point at
height `t` over `w` of the outgoing collar. -/
def capChart (ι : D.carrier → ℂ) (z : ℂ) : (glue X D.reverse).carrier :=
  if ‖z‖ ≤ 1 then glueInr X D.reverse (invFun ι z : D.carrier)
  else glueInl X D.reverse (X.outCollar (halfLineMk (polarInv 0 1 z).1, (polarInv 0 1 z).2))

variable {X}

/-- The standard model of the disc is inverted on the closed unit disc. -/
theorem IsStandardDisc.apply_invFun (hι : IsStandardDisc D ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ι (invFun ι z) = z :=
  invFun_eq (by rw [← mem_range, hι.2.1]; simpa using hz)

/-- The point of the disc over a point of its radial collar. -/
theorem IsStandardDisc.invFun_polar (hι : IsStandardDisc D ι) {t : ℝ} (ht : t ≤ 0) (w : Circle) :
    invFun ι (polar 0 1 (t, w)) = D.outCollar (halfLineMk (-t), w) := by
  have h := hι.outCollar_eq_polar (halfLineMk (-t), w)
  rw [halfLineCoord_mk_of_nonneg (by linarith), neg_neg] at h
  rw [← h]
  exact leftInverse_invFun hι.1.1 _

/-- The point of the disc over a point of the unit circle. -/
theorem IsStandardDisc.invFun_coe (hι : IsStandardDisc D ι) (w : Circle) :
    invFun ι (w : ℂ) = D.outCollar (halfLineMk 0, w) := by
  have h := hι.invFun_polar le_rfl w
  rwa [polar_zero_one_zero, neg_zero] at h

/-- The norm of a point in terms of its polar coordinates around the unit circle. -/
theorem norm_eq_kappa_polarInv {z : ℂ} (h₁ : 1 / 2 < ‖z‖) (h₂ : ‖z‖ < 3 / 2) :
    ‖z‖ = kappa (polarInv 0 1 z).1 := by
  have h := polar_polarInv 0 one_pos (z := z) (by simpa using h₁) (by simpa using h₂)
  conv_lhs => rw [← h]
  exact norm_polar_zero_one _

/-- On the annulus of the polar coordinates the chart of the cap is the bicollar of the capped
circle, read backwards. -/
theorem capChart_eq_bicollar (hι : IsStandardDisc D ι) {z : ℂ} (h₁ : 1 / 2 < ‖z‖)
    (h₂ : ‖z‖ < 3 / 2) :
    capChart X ι z = bicollar X D.reverse (glueInl X D.reverse) (glueInr X D.reverse)
      (-(polarInv 0 1 z).1, (polarInv 0 1 z).2) := by
  have hz := polar_polarInv 0 one_pos (z := z) (by simpa using h₁) (by simpa using h₂)
  have hn := norm_eq_kappa_polarInv h₁ h₂
  refine Eq.trans ?_ ((isGluing_glue X D.reverse).bicollar_swap (polarInv 0 1 z))
  by_cases hp : (polarInv 0 1 z).1 ≤ 0
  · have hle : ‖z‖ ≤ 1 := by rw [hn]; exact kappa_le_one_iff.2 hp
    have hinv : invFun ι z =
        D.outCollar (halfLineMk (-(polarInv 0 1 z).1), (polarInv 0 1 z).2) := by
      conv_lhs => rw [← hz]
      exact hι.invFun_polar hp _
    have e1 : capChart X ι z = glueInr X D.reverse (invFun ι z : D.carrier) := if_pos hle
    exact e1.trans ((congrArg (glueInr X D.reverse) hinv).trans (if_pos hp).symm)
  · have hlt : ¬ ‖z‖ ≤ 1 := by rw [hn, kappa_le_one_iff]; exact hp
    have e1 : capChart X ι z = glueInl X D.reverse (X.outCollar
        (halfLineMk (polarInv 0 1 z).1, (polarInv 0 1 z).2)) := if_neg hlt
    exact e1.trans (if_neg hp).symm

/-- The bicollar of a glued bordism, read backwards, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bicollar_glue_neg {m : ℕ} {M N P : ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p : ℝ × N.carrier =>
        bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂) (-p.1, p.2)) p := by
  let ρ : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N.carrier) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
      (Diffeomorph.refl (𝓡 m) N.carrier ∞)
  exact ρ.isLocalDiffeomorphAt_comp_diffeomorph_iff.2
    (isLocalDiffeomorphAt_bicollar_glue W₁ W₂ (ρ p))

/-- The chart of the cap is a local diffeomorphism on the open disc of radius `3 / 2`. -/
theorem isLocalDiffeomorphAt_capChart (hι : IsStandardDisc D ι) {z : ℂ} (hz : ‖z‖ < 3 / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (capChart X ι) z := by
  by_cases h₁ : 1 / 2 < ‖z‖
  · have hpol : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (polarInv 0 1) z :=
      (polarPartialDiffeomorph 0 one_pos).symm.isLocalDiffeomorphAt _ _ _
        (show z ∈ {z : ℂ | 1 / 2 < ‖z - 0‖ ∧ ‖z - 0‖ < 3 * 1 / 2} by
          rw [mem_ofPred_eq, sub_zero]
          exact ⟨h₁, by linarith⟩)
    have hcomp := IsLocalDiffeomorphAt.comp (𝓡∂ 2) (glue X D.reverse).carrier hpol
      (isLocalDiffeomorphAt_bicollar_glue_neg X D.reverse (polarInv 0 1 z))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp ?_
    have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨h₁, hz⟩] with z' hz'
    exact (capChart_eq_bicollar hι hz'.1 hz'.2).symm
  · have hlt : ‖z‖ < 1 := by linarith [not_lt.1 h₁]
    have hnhds : range ι ∈ 𝓝 z := by
      rw [hι.2.1]
      exact closedBall_mem_nhds_of_mem (by simpa using hlt)
    have hinv : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) z :=
      hι.1.isSmoothDomain.isLocalDiffeomorphAt_invFun hnhds
    have hseam : invFun ι z ∉ D.reverse.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, hpz⟩
      have h3 : ι (D.outCollar p) = z := by
        have h4 : D.outCollar p = invFun ι z := hpz
        rw [h4, hι.apply_invFun hlt.le]
      have h5 : halfLineCoord p.1 = 0 := hp
      have h6 : polar 0 1 (0, p.2) = z := by
        have h7 := (hι.outCollar_eq_polar p).symm.trans h3
        rwa [h5, neg_zero] at h7
      have h8 := norm_polar_zero_one (0, p.2)
      rw [h6, kappa_zero] at h8
      linarith
    have hcomp := IsLocalDiffeomorphAt.comp (𝓡∂ 2) (glue X D.reverse).carrier hinv
      (isLocalDiffeomorphAt_glueInr X D.reverse (invFun ι z : D.carrier) hseam)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z' hz'
    exact (if_pos (le_of_lt hz')).symm

/-- The chart of the cap at a point of the closed unit disc. -/
theorem capChart_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    capChart X ι z = glueInr X D.reverse (invFun ι z : D.carrier) :=
  if_pos hz

/-- The chart of the cap at a point outside the closed unit disc. -/
theorem capChart_of_lt {z : ℂ} (hz : 1 < ‖z‖) :
    capChart X ι z = glueInl X D.reverse (X.outCollar
      (halfLineMk (polarInv 0 1 z).1, (polarInv 0 1 z).2)) :=
  if_neg (not_le.2 hz)

/-- Every point of the cap is in the image of the closed unit disc under the chart. -/
theorem glueInr_eq_capChart (hι : IsStandardDisc D ι) (c : D.carrier) :
    glueInr X D.reverse c = capChart X ι (ι c) := by
  have hc : ‖ι c‖ ≤ 1 := by
    have h : ι c ∈ closedBall (0 : ℂ) 1 := hι.2.1 ▸ mem_range_self c
    simpa using h
  rw [capChart_of_le hc, leftInverse_invFun hι.1.1 c]

/-- The chart of the cap carries the unit circle to the capped circle. -/
theorem capChart_coe (hι : IsStandardDisc D ι) (w : Circle) :
    capChart X ι (w : ℂ) = glueInl X D.reverse (X.outCollar (halfLineMk 0, w)) := by
  rw [capChart_of_le (Circle.norm_coe w).le, hι.invFun_coe w]
  exact (((isGluing_glue X D.reverse).eq_iff _ _).2 ⟨w, rfl, rfl⟩).symm

/-- A point of the cap that lies in the first piece is a point of the capped circle. -/
theorem norm_eq_one_of_glueInl_eq_capChart (hι : IsStandardDisc D ι) {x : X.carrier} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h : glueInl X D.reverse x = capChart X ι z) : ‖z‖ = 1 := by
  rw [capChart_of_le hz] at h
  obtain ⟨y, -, hy⟩ := ((isGluing_glue X D.reverse).eq_iff _ _).1 h
  have h1 : invFun ι z = D.outCollar (halfLineMk 0, y) := hy
  have h2 : ι (D.outCollar (halfLineMk 0, y)) = z := by rw [← h1, hι.apply_invFun hz]
  have h3 := (hι.outCollar_eq_polar (halfLineMk 0, y)).symm.trans h2
  rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero] at h3
  rw [← h3, norm_polar_zero_one, kappa_zero]

/-- The chart of the cap is injective on the open disc of radius `3 / 2`. -/
theorem injOn_capChart (hι : IsStandardDisc D ι) :
    InjOn (capChart X ι) (ball (0 : ℂ) (3 / 2)) := by
  have key : ∀ z z' : ℂ, ‖z‖ ≤ 1 → 1 < ‖z'‖ → ‖z'‖ < 3 / 2 → capChart X ι z ≠ capChart X ι z' := by
    intro z z' hz hz' hz'' h
    rw [capChart_of_lt hz'] at h
    have h1 := norm_eq_one_of_glueInl_eq_capChart hι hz h.symm
    rw [capChart_of_le hz] at h
    obtain ⟨y, hy, -⟩ := ((isGluing_glue X D.reverse).eq_iff _ _).1 h.symm
    have h2 := congrArg (fun p => halfLineCoord p.1) (X.injective_outCollar hy)
    have h3 : 0 < (polarInv 0 1 z').1 := by
      have h4 := norm_eq_kappa_polarInv (by linarith) hz''
      exact one_lt_kappa_iff.1 (h4 ▸ hz')
    simp only [halfLineCoord_mk_of_nonneg h3.le, halfLineCoord_mk_of_nonneg le_rfl] at h2
    linarith
  intro z hz z' hz' h
  rw [mem_ball_zero_iff] at hz hz'
  rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
  · rw [capChart_of_le h1, capChart_of_le h2] at h
    have h3 : (invFun ι z : D.carrier) = invFun ι z' := injective_glueInr X D.reverse h
    rw [← hι.apply_invFun h1, h3, hι.apply_invFun h2]
  · exact absurd h (key z z' h1 h2 hz')
  · exact absurd h.symm (key z' z h2 h1 hz)
  · rw [capChart_of_lt h1, capChart_of_lt h2] at h
    have h3 := X.injective_outCollar (injective_glueInl X D.reverse h)
    have h4 : 0 < (polarInv 0 1 z).1 :=
      one_lt_kappa_iff.1 (norm_eq_kappa_polarInv (by linarith) hz ▸ h1)
    have h5 : 0 < (polarInv 0 1 z').1 :=
      one_lt_kappa_iff.1 (norm_eq_kappa_polarInv (by linarith) hz' ▸ h2)
    have h6 := congrArg (fun p => halfLineCoord p.1) h3
    simp only [halfLineCoord_mk_of_nonneg h4.le, halfLineCoord_mk_of_nonneg h5.le] at h6
    have h7 : polarInv 0 1 z = polarInv 0 1 z' := Prod.ext h6 (Prod.mk.inj h3).2
    rw [← polar_polarInv 0 one_pos (z := z) (by simp; linarith) (by simpa using hz), h7,
      polar_polarInv 0 one_pos (z := z') (by simp; linarith) (by simpa using hz')]

/-- The chart of the cap misses the incoming circle of the bordism. -/
theorem capChart_ne_glueInl_inCollar (x : X.carrier) (hx : x ∈ range X.inCollar) (z : ℂ) :
    capChart X ι z ≠ glueInl X D.reverse x := by
  obtain ⟨p, rfl⟩ := hx
  intro h
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · rw [capChart_of_le h1] at h
    obtain ⟨y, hy, -⟩ := ((isGluing_glue X D.reverse).eq_iff _ _).1 h.symm
    exact X.inCollar_ne_outCollar _ _ hy
  · rw [capChart_of_lt h1] at h
    exact X.inCollar_ne_outCollar _ _ (injective_glueInl X D.reverse h).symm

end CapChart

section AnnulusModel

/-- A complex number of norm one is a point of the circle. -/
theorem exists_circle_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ w : Circle, (w : ℂ) = z := by
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h := norm_mul_dir h0
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact ⟨dir z, h⟩

/-- **The planar model of an annulus.**  A connected bordism `X` of genus zero from the circle to
the circle is a closed disc with an open disc removed: there are a continuous map `Θ` of `X` to
the plane with a left inverse `Ξ`, and an injective local diffeomorphism `h` of the open disc of
radius `3 / 2` into the open unit disc, such that the image of `Θ` is the closed unit disc minus
the image under `h` of the open unit disc.  The incoming circle goes to the unit circle by the
identity, the outgoing circle goes to the image of the unit circle by `h`, and `Ξ` is a local
diffeomorphism at the points of the open unit disc outside the image of the closed unit disc
under `h`.  Moreover `Θ` is smooth, and it carries the levels of the outgoing collar to the
images under `h` of the round circles about the origin: the point at height `t` over `w` goes to
`h (κ(t) w)`. -/
theorem exists_annulusModel (X : BordismB circle circle) [ConnectedSpace X.carrier]
    (hg : ∀ c, genus X c = 0) :
    ∃ (Θ : X.carrier → ℂ) (Ξ : ℂ → X.carrier) (h : ℂ → ℂ),
      Continuous Θ ∧ (∀ x, Ξ (Θ x) = x) ∧
      (∀ z ∈ ball (0 : ℂ) (3 / 2), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h z) ∧
      InjOn h (ball (0 : ℂ) (3 / 2)) ∧ h '' ball (0 : ℂ) (3 / 2) ⊆ ball 0 1 ∧
      range Θ = closedBall 0 1 \ h '' ball 0 1 ∧
      (∀ w : Circle, Θ (X.inCollar (halfLineMk 0, w)) = w) ∧
      (∀ w : Circle, Θ (X.outCollar (halfLineMk 0, w)) = h w) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ h '' closedBall 0 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Ξ z) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Θ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ w : Circle,
        Θ (X.outCollar (halfLineMk t, w)) = h (polar 0 1 (t, w)) := by
  have hD : Nonempty disc.carrier := connectedSpace_disc.toNonempty
  have hYc := connectedSpace_glue_cap X
  have hYne : Nonempty (glue X disc.reverse).carrier := hYc.toNonempty
  have hYne' : Nonempty (GlueCarrier X disc.reverse) := hYne
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨ΘY, hΘ, hrange, hin⟩ := exists_isSmoothDomain_glue_cap X hg
  have G := isGluing_glue X disc.reverse
  have hcover : ∀ y : (glue X disc.reverse).carrier, (∃ x, glueInl X disc.reverse x = y) ∨
      ∃ c : disc.carrier, glueInr X disc.reverse c = y := G.exists_eq
  have hle : ∀ y, ‖ΘY y‖ ≤ 1 := fun y => by
    have h1 : ΘY y ∈ closedBall (0 : ℂ) 1 := hrange ▸ mem_range_self y
    simpa using h1
  have hιle : ∀ c, ‖ι c‖ ≤ 1 := fun c => by
    have h1 : ι c ∈ closedBall (0 : ℂ) 1 := hι.2.1 ▸ mem_range_self c
    simpa using h1
  have hsphere : ∀ y, ‖ΘY y‖ = 1 →
      ∃ w : Circle, y = glueInl X disc.reverse (X.inCollar (halfLineMk 0, w)) := by
    intro y hy
    obtain ⟨w, hw⟩ := exists_circle_eq hy
    exact ⟨w, hΘ.injective (hw.symm.trans (hin w).symm)⟩
  have hlt : ∀ z, ‖ΘY (capChart X ι z)‖ < 1 := by
    intro z
    refine lt_of_le_of_ne (hle _) fun h2 => ?_
    obtain ⟨w, hw⟩ := hsphere _ h2
    exact capChart_ne_glueInl_inCollar _ (mem_range_self _) z hw
  have hnhds : ∀ z : ℂ, ‖z‖ < 1 → range ΘY ∈ 𝓝 z := fun z hz => by
    rw [hrange]
    exact closedBall_mem_nhds_of_mem (by simpa using hz)
  refine ⟨fun x => ΘY (glueInl X disc.reverse x),
    fun z => invFunOn (glueInl X disc.reverse) univ (invFun ΘY z),
    fun z => ΘY (capChart X ι z), ?_, ?_, ?_, ?_, ?_, ?_, hin, ?_, ?_, ?_, ?_⟩
  · exact hΘ.contMDiff.continuous.comp (continuous_glueInl X disc.reverse)
  · intro x
    have e1 : invFun ΘY (ΘY (glueInl X disc.reverse x)) = glueInl X disc.reverse x :=
      leftInverse_invFun hΘ.injective _
    have e2 : invFunOn (glueInl X disc.reverse) univ (glueInl X disc.reverse x) = x :=
      (injective_glueInl X disc.reverse).injOn.leftInvOn_invFunOn (mem_univ x)
    exact (congrArg (invFunOn (glueInl X disc.reverse) univ) e1).trans e2
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ (isLocalDiffeomorphAt_capChart hι hz)
      (hΘ.isLocalDiffeomorphAt_of_mem_nhds (hnhds _ (hlt z)))
  · intro z hz z' hz' h
    exact injOn_capChart hι hz hz' (hΘ.injective h)
  · rintro _ ⟨z, -, rfl⟩
    simpa using hlt z
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨by simpa using hle _, ?_⟩
      rintro ⟨z, hz, hzx⟩
      rw [mem_ball_zero_iff] at hz
      have h1 := norm_eq_one_of_glueInl_eq_capChart hι hz.le (hΘ.injective hzx).symm
      linarith
    · rintro ⟨hv, hvn⟩
      have hv' : v ∈ range ΘY := hrange ▸ hv
      obtain ⟨y, rfl⟩ := hv'
      rcases hcover y with ⟨x, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨x, rfl⟩
      · rw [glueInr_eq_capChart hι c] at hvn ⊢
        have h1 : ‖ι c‖ = 1 := by
          by_contra hne
          exact hvn ⟨ι c, by simpa using lt_of_le_of_ne (hιle c) hne, rfl⟩
        obtain ⟨w, hw⟩ := exists_circle_eq h1
        rw [← hw, capChart_coe hι w]
        exact ⟨_, rfl⟩
  · intro w
    change ΘY (glueInl X disc.reverse (X.outCollar (halfLineMk 0, w))) = ΘY (capChart X ι w)
    rw [capChart_coe hι w]
  · rintro z ⟨hz, hzn⟩
    rw [mem_ball_zero_iff] at hz
    have hzr := hnhds z hz
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ΘY) z :=
      hΘ.isLocalDiffeomorphAt_invFun hzr
    have h2 : ΘY (invFun ΘY z) = z := invFun_eq (mem_of_mem_nhds hzr : z ∈ range ΘY)
    obtain ⟨x, hx⟩ : ∃ x, glueInl X disc.reverse x = invFun ΘY z := by
      rcases hcover (invFun ΘY z) with ⟨x, hx⟩ | ⟨c, hc⟩
      · exact ⟨x, hx⟩
      · exfalso
        rw [glueInr_eq_capChart hι c] at hc
        refine hzn ⟨ι c, by simpa using hιle c, ?_⟩
        change ΘY (capChart X ι (ι c)) = z
        rw [hc, h2]
    have hxs : x ∉ X.outCollar '' {p | p.1.1 0 = 0} := by
      intro hmem
      obtain ⟨w, rfl⟩ : ∃ w : Circle, x = X.outCollar (halfLineMk 0, w) :=
        (IsGluing.mem_outSeam_iff X x).1 hmem
      refine hzn ⟨(w : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe], ?_⟩
      change ΘY (capChart X ι (w : ℂ)) = z
      rw [capChart_coe hι w, hx, h2]
    have h3 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
        (invFunOn (glueInl X disc.reverse) univ) (glueInl X disc.reverse x) :=
      isLocalDiffeomorphAt_invFunOn isOpen_univ (injective_glueInl X disc.reverse).injOn
        (mem_univ x) (isLocalDiffeomorphAt_glueInl X disc.reverse x hxs)
    exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) X.carrier h1 (by rw [← hx]; exact h3)
  · exact hΘ.contMDiff.comp G.contMDiff_left
  · intro t ht w
    change ΘY (glueInl X disc.reverse (X.outCollar (halfLineMk t, w))) =
      ΘY (capChart X ι (polar 0 1 (t, w)))
    rcases ht.eq_or_lt with rfl | ht
    · rw [polar_zero_one_zero, capChart_coe hι w]
    · have h1 : 1 < ‖polar 0 1 (t, w)‖ := by
        rw [norm_polar_zero_one]
        exact one_lt_kappa_iff.2 ht
      rw [capChart_of_lt h1, polarInv_polar 0 one_pos]

end AnnulusModel

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Pushing a compact set across a planar annulus.**  Let `X` be a connected bordism of genus
zero from the circle to the circle, mapped into the surface `F` by a continuous injective map `j`
which is a local diffeomorphism at the interior points of `X`.  Let `K` be a compact set of `F`
which misses the image of the outgoing circle and `V` an open set which contains the image of
the incoming circle.  Then there is a smooth family `Φ u` of injective orientation-preserving
maps of `F`, starting at the identity, which are the identity outside the image of `j` and carry
the image of `j` into itself, and such that `Φ 1` carries the points of `K` in the image of `j`
into `V`. -/
theorem exists_push_of_annulus (o : Manifold.Orientation I F) (X : BordismB circle circle)
    [ConnectedSpace X.carrier] (hg : ∀ c, genus X c = 0) {j : X.carrier → F} (hj : Continuous j)
    (hinj : Injective j)
    (hloc : ∀ x ∈ (𝓡∂ 2).interior X.carrier, IsLocalDiffeomorphAt (𝓡∂ 2) I ∞ j x)
    {K : Set F} (hK : IsCompact K) (hKd : ∀ w : Circle, j (X.outCollar (halfLineMk 0, w)) ∉ K)
    {V : Set F} (hV : IsOpen V) (hVin : ∀ w : Circle, j (X.inCollar (halfLineMk 0, w)) ∈ V) :
    ∃ Φ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u, Injective (Φ u)) ∧ (∀ u, o.Preserves o (Φ u)) ∧
      (∀ u, ∀ x ∉ range j, Φ u x = x) ∧ (∀ u, MapsTo (Φ u) (range j) (range j)) ∧
      ∀ x ∈ K ∩ range j, Φ 1 x ∈ V := by
  obtain ⟨Θ, Ξ, h, hΘc, hΞ, hhloc, hhinj, hhsub, hrange, hΘin, hΘout, hΞloc, -, -⟩ :=
    exists_annulusModel X hg
  have hΘinj : Injective Θ := LeftInverse.injective hΞ
  have hΘmem : ∀ x, Θ x ∈ closedBall (0 : ℂ) 1 \ h '' ball 0 1 := fun x =>
    hrange ▸ mem_range_self x
  have hnorm : ∀ x, ‖Θ x‖ ≤ 1 := fun x => by simpa using (hΘmem x).1
  have hhc : ContinuousOn h (closedBall 0 1) := fun z hz =>
    (hhloc z (closedBall_subset_ball (by norm_num) hz)).contMDiffAt.continuousAt.continuousWithinAt
  have hcl : IsClosed (h '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hhc).isClosed
  -- the open annulus of the plane and its parametrisation of the interior of the annulus
  set W : Set ℂ := ball 0 1 \ h '' closedBall 0 1 with hWdef
  have hWo : IsOpen W := isOpen_ball.sdiff hcl
  have hΘΞ : ∀ z ∈ W, Θ (Ξ z) = z := by
    intro z hz
    have hzr : z ∈ range Θ := by
      rw [hrange]
      exact ⟨ball_subset_closedBall hz.1, fun hz' => hz.2 (image_mono ball_subset_closedBall hz')⟩
    obtain ⟨x, rfl⟩ := hzr
    rw [hΞ]
  have hint : ∀ z ∈ W, Ξ z ∈ (𝓡∂ 2).interior X.carrier := by
    intro z hz
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (Ξ z)).resolve_right fun hb => ?_
    have hb' : Ξ z ∈ (𝓡∂ 2).boundary X.carrier := hb
    rw [X.boundary_eq] at hb'
    rcases hb' with hb' | hb'
    · obtain ⟨w, hw⟩ : ∃ w : Circle, Ξ z = X.inCollar (halfLineMk 0, w) :=
        (mem_image_halfLine_zero_iff X.inCollar (Ξ z)).1 hb'
      have h1 : z = w := by rw [← hΘΞ z hz, hw, hΘin]
      have h2 : ‖z‖ < 1 := by simpa using hz.1
      rw [h1, Circle.norm_coe] at h2
      exact lt_irrefl _ h2
    · obtain ⟨w, hw⟩ : ∃ w : Circle, Ξ z = X.outCollar (halfLineMk 0, w) :=
        (mem_image_halfLine_zero_iff X.outCollar (Ξ z)).1 hb'
      have h1 : z = h w := by rw [← hΘΞ z hz, hw, hΘout]
      exact hz.2 ⟨w, by rw [mem_closedBall_zero_iff, Circle.norm_coe], h1.symm⟩
  set q : ℂ → F := fun z => j (Ξ z) with hqdef
  have hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ q z := fun z hz =>
    IsLocalDiffeomorphAt.comp I F (hΞloc z hz) (hloc _ (hint z hz))
  have hqinj : InjOn q W := by
    intro z hz z' hz' hzz'
    have h1 : Ξ z = Ξ z' := hinj hzz'
    rw [← hΘΞ z hz, h1, hΘΞ z' hz']
  have hqΘ : ∀ x, Θ x ∈ W → q (Θ x) = j x := fun x _ => by rw [hqdef]; simp only [hΞ]
  -- the compact set to be moved, in the plane
  have hKc : IsCompact (Θ '' (j ⁻¹' K)) := ((hK.isClosed.preimage hj).isCompact).image hΘc
  have hKdisj : Disjoint (Θ '' (j ⁻¹' K)) (h '' closedBall 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have h2 : ‖z‖ = 1 := by
      rw [mem_closedBall_zero_iff] at hz
      exact le_antisymm hz (not_lt.1 fun hlt => (hΘmem x).2 ⟨z, by simpa using hlt, hzx⟩)
    obtain ⟨w, rfl⟩ := exists_circle_eq h2
    have h3 : x = X.outCollar (halfLineMk 0, w) := hΘinj (hzx.symm.trans (hΘout w).symm)
    exact hKd w (h3 ▸ hx)
  -- the points near the unit circle lie over `V`
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ x, 1 - ε < ‖Θ x‖ → j x ∈ V := by
    have hT : IsCompact (j ⁻¹' Vᶜ) := (hV.isClosed_compl.preimage hj).isCompact
    rcases (j ⁻¹' Vᶜ).eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun x _ => by_contra fun hx => ?_⟩
      have hx' : x ∈ j ⁻¹' Vᶜ := hx
      rw [hem] at hx'
      exact hx'
    · obtain ⟨x₀, hx₀, hmax⟩ := hT.exists_isMaxOn hne (continuous_norm.comp hΘc).continuousOn
      have hx₀lt : ‖Θ x₀‖ < 1 := by
        refine lt_of_le_of_ne (hnorm x₀) fun h1 => ?_
        obtain ⟨w, hw⟩ := exists_circle_eq h1
        have h2 : x₀ = X.inCollar (halfLineMk 0, w) := hΘinj (hw.symm.trans (hΘin w).symm)
        exact hx₀ (h2 ▸ hVin w)
      refine ⟨1 - ‖Θ x₀‖, by linarith, fun x hx => by_contra fun hxV => ?_⟩
      have h1 : ‖Θ x‖ ≤ ‖Θ x₀‖ := hmax (show x ∈ j ⁻¹' Vᶜ from hxV)
      linarith
  -- the engulfing family of the plane
  obtain ⟨Φ, hΦs, hΦ0, hΦinj, hΦd, ⟨δ, hδ, hΦδ⟩, ⟨ρ', hρ'1, hρ'2, hΦρ⟩, hΦK⟩ :=
    BallEngulf.exists_family (V := ℂ) (h := h) (ρ := 3 / 2) (by norm_num)
      (fun z => hhloc z z.2) hhinj hhsub hKc hKdisj hε
  have hΦloc : ∀ u z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ u) z := by
    intro u z
    have hsm : ContDiff ℝ ∞ (Φ u) := hΦs.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨D, hD⟩ := hΦd u z
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hsm.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, hD.fderiv]
    exact D.bijective
  -- the compact support of the family inside the annulus
  set C : Set ℂ := closedBall 0 (1 - δ / 2) \ h '' ball 0 ρ' with hCdef
  have hopen : IsOpen (h '' ball (0 : ℂ) ρ') :=
    isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun z hz =>
      hhloc z (ball_subset_ball hρ'2.le hz)
  have hCc : IsCompact C := (isCompact_closedBall 0 _).diff hopen
  have hCW : C ⊆ W := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_closedBall_zero_iff] at hz1
    refine ⟨by rw [mem_ball_zero_iff]; linarith, fun hz3 => hz2 ?_⟩
    exact image_mono (closedBall_subset_ball hρ'1) hz3
  have hid : ∀ u, ∀ z ∉ C, Φ u z = z := by
    intro u z hz
    by_cases hz1 : z ∈ closedBall (0 : ℂ) (1 - δ / 2)
    · have hz2 : z ∈ h '' ball 0 ρ' := by
        by_contra hz2
        exact hz ⟨hz1, hz2⟩
      obtain ⟨y, hy, rfl⟩ := hz2
      exact hΦρ u y hy
    · rw [mem_closedBall_zero_iff, not_le] at hz1
      exact hΦδ u z (by linarith)
  have hmaps : ∀ u, MapsTo (Φ u) W W := by
    intro u z hz
    by_cases hzC : z ∈ C
    · refine hCW ?_
      by_contra hC
      have h1 : Φ u (Φ u z) = Φ u z := hid u _ hC
      exact hC ((hΦinj u h1).symm ▸ hzC)
    · rw [hid u z hzC]
      exact hz
  have hqW : q '' W ⊆ range j := by
    rintro _ ⟨z, -, rfl⟩
    exact mem_range_self _
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × F => implantOn q W (Φ p.1) p.2) :=
    contMDiff_implantOn hWo hq hqinj hCc hCW hΦs (fun u z hz => hid u z hz)
      fun u z hz => hmaps u hz
  have hzero : ∀ x, implantOn q W (Φ 0) x = x := by
    intro x
    have h0 : Φ 0 = fun z => z := funext hΦ0
    rw [h0]
    exact implantOn_id hqinj x
  refine ⟨fun u => implantOn q W (Φ u), hsmooth, hzero,
    fun u => injective_implantOn hqinj (hΦinj u) (hmaps u), fun u x => ?_,
    fun u x hx => implantOn_of_notMem _ fun hx' => hx (hqW hx'), fun u x hx => ?_, ?_⟩
  · refine Manifold.preservesAt_of_contMDiffAt_family (f := fun u => implantOn q W (Φ u))
      (t₀ := 0) (fun s => ?_) (fun s => ?_) ?_ u
    · exact (hsmooth.of_le (by simp)).contMDiffAt
    · exact ((isLocalDiffeomorphAt_implantOn hWo hq hqinj hCc hCW (hΦloc s) (hid s)
        (hmaps s) x).mfderivToContinuousLinearEquiv (by simp)).bijective
    · have h0 : implantOn q W (Φ 0) = id := funext hzero
      rw [h0]
      exact Manifold.Orientation.Preserves.id o x
  · change implantOn q W (Φ u) x ∈ range j
    by_cases hx' : x ∈ q '' W
    · exact hqW (implantOn_mem_image hqinj (hmaps u) hx')
    · rw [implantOn_of_notMem _ hx']
      exact hx
  · rintro _ ⟨hxK, x, rfl⟩
    change implantOn q W (Φ 1) (j x) ∈ V
    by_cases hxW : Θ x ∈ W
    · have h1 : implantOn q W (Φ 1) (j x) = q (Φ 1 (Θ x)) := by
        rw [← hqΘ x hxW, implantOn_apply hqinj _ hxW]
      rw [h1]
      have h2 : Φ 1 (Θ x) ∈ W := hmaps 1 hxW
      have h3 : 1 - ε < ‖Θ (Ξ (Φ 1 (Θ x)))‖ := by
        rw [hΘΞ _ h2]
        exact hΦK _ ⟨x, hxK, rfl⟩
      exact hεV _ h3
    · have h1 : j x ∉ q '' W := by
        rintro ⟨z, hz, hzx⟩
        have h2 : Ξ z = x := hinj hzx
        exact hxW (by rw [← h2, hΘΞ z hz]; exact hz)
      rw [implantOn_of_notMem _ h1]
      have h2 : ‖Θ x‖ = 1 := by
        refine le_antisymm (hnorm x) (not_lt.1 fun hlt => hxW ⟨by simpa using hlt, fun hmem => ?_⟩)
        exact Set.disjoint_left.1 hKdisj ⟨x, hxK, rfl⟩ hmem
      exact hεV x (by rw [h2]; linarith)

end Push

end BordismB
