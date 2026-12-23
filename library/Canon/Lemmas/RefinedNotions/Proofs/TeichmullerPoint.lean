/-
The points of Teichmüller space are the representations that orientation-preserving homeomorphisms
onto quotients of the upper half-plane induce.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.BaseCurve
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.FuchsianLift
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# Points of Teichmüller space and orientation-preserving homeomorphisms

A discrete faithful representation of a surface group preserves the orientation, in Goldman's
sense, when an orientation-preserving homeomorphism of the surface onto the quotient of the upper
half-plane induces it.  `QuantumRep.SUn.IsTeichmullerPoint` asks instead that the polygon of the
relator have positive area.  The two conditions agree.

## Main definition

* `RefinedNotions.Induces`: a map to the quotient of the half-plane induces a representation.

## Main results

* `RefinedNotions.isTeichmullerPoint_of_range`: a representation that an orientation-preserving
  homeomorphism induces is a point of Teichmüller space.
* `RefinedNotions.isTeichmullerPoint_iff_exists_homeomorph`: the agreement of the two definitions.
-/

open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge LaszloRoute LaszloTransport
  QuantumRep.SUn Set
open GarsideBaxter.HigherTeichmuller (isDiscreteFaithful_comp_mulEquiv)
open scoped ContDiff Manifold MatrixGroups Topology unitInterval

noncomputable section

namespace RefinedNotions

section Covering

variable {E X Y G : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G E] {π : E → X}

/-- A homotopy of maps to the base of a quotient covering moves a point over the image of a base
point so that, for every loop and every element `a` of the group, the lift of the image of the loop
goes on ending at the translate of its first point by `a`. -/
theorem exists_moved_basePoint (hπ : IsQuotientCoveringMap π G) (F : C(I × Y, X)) {q : Y} {z : E}
    (hz : π z = F (0, q)) :
    ∃ z' : E, π z' = F (1, q) ∧ ∀ (γ : C(I, Y)), γ 0 = q → γ 1 = q → ∀ (a : G) (L : C(I, E)),
      L 0 = z → (∀ t, π (L t) = F (0, γ t)) → L 1 = a • z →
        ∀ L' : C(I, E), L' 0 = z' → (∀ t, π (L' t) = F (1, γ t)) → L' 1 = a • z' := by
  have hcov := hπ.isCoveringMap
  have := hπ.toContinuousConstSMul
  let β : C(I, X) := ⟨fun s => F (s, q), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let K := hcov.liftPath β z hz.symm
  have hK : ∀ s, π (K s) = F (s, q) := congrFun (hcov.liftPath_lifts β z hz.symm)
  have hK0 : K 0 = z := hcov.liftPath_zero β z hz.symm
  refine ⟨K 1, hK 1, fun γ h0 h1 a L hL0 hL hL1 L' hL'0 hL' => ?_⟩
  let H : C(I × I, X) := ⟨fun x => F (x.1, γ x.2),
    F.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  let Φ := hcov.liftHomotopy H L fun t => (hL t).symm
  have hΦ : ∀ x, π (Φ x) = F (x.1, γ x.2) :=
    congrFun (hcov.liftHomotopy_lifts H L fun t => (hL t).symm)
  have hΦ0 : ∀ t, Φ (0, t) = L t := hcov.liftHomotopy_zero H L fun t => (hL t).symm
  have e1 : (fun s : I => Φ (s, 1)) = fun s => a • K s :=
    hcov.eq_of_comp_eq (Φ.continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_const_smul a).comp K.continuous)
      (funext fun s => by simp [hΦ, h1, hπ.map_smul, hK]) 0 (by simp [hΦ0, hL1, hK0])
  have e0 : (fun s : I => Φ (s, 0)) = K :=
    hcov.eq_of_comp_eq (Φ.continuous.comp (continuous_id.prodMk continuous_const)) K.continuous
      (funext fun s => by simp [hΦ, h0, hK]) 0 (by simp [hΦ0, hL0, hK0])
  have e2 : (fun t : I => Φ (1, t)) = L' :=
    hcov.eq_of_comp_eq (Φ.continuous.comp (continuous_const.prodMk continuous_id)) L'.continuous
      (funext fun t => by simp [hΦ, hL']) 0 ((congrFun e0 1).trans hL'0.symm)
  exact (congrFun e2 1).symm.trans (congrFun e1 1)

end Covering

variable {g : ℕ}

/-- The map `f` of a punctured surface to the quotient `T` of the upper half-plane, with projection
`P`, induces the representation `h` through the marking `μ`, read at the point `z` over the image of
the base point: the image of a loop lifts to a path from `z` to the translate of `z` by the value of
`h` at the class of the loop. -/
def Induces {S T : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)}
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g) (P : ℂ → T) (f : S → T)
    (z : UpperHalfPlane) (h : SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  P z = f q ∧ ∀ (γ : Path q q) (L : C(I, UpperHalfPlane)), L 0 = z →
    (∀ t, P (L t) = f (γ t)) →
      L 1 = h (μ (QuotientGroup.mk (FundamentalGroup.Concat.mk γ))) • z

/-- A discrete faithful representation acts properly and cocompactly on the half-plane. -/
theorem isProperCocompact_of_discreteFaithful (hg : 2 ≤ g) {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : FockGoncharov.IsDiscreteFaithful (projectivise ι)) : IsProperCocompact ι := by
  have hp := isProperCocompact_of_isDiscreteFaithful hg hι
  have hc : ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
      IsCompact (((↑) : UpperHalfPlane → ℂ) ⁻¹' K) := fun K hK hK' =>
    (UpperHalfPlane.isEmbedding_coe.isInducing.isCompact_preimage_iff
      fun z hz => ⟨⟨z, hK' hz⟩, rfl⟩).2 hK
  obtain ⟨K, hK, hKz⟩ := hp.2
  refine ⟨fun K L hK hK' hL hL' => (hp.1 _ _ (hc K hK hK') (hc L hL hL')).subset ?_,
    ((↑) : UpperHalfPlane → ℂ) '' K, hK.image UpperHalfPlane.continuous_coe, ?_, fun z hz => ?_⟩
  · rintro γ ⟨z, hz, hγ⟩
    refine ⟨⟨z, hK' hz⟩, hz, ?_⟩
    rw [mem_preimage, ← moebius_coe]
    exact hγ
  · rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  · obtain ⟨γ, hγ⟩ := hKz ⟨z, hz⟩
    exact ⟨γ, _, hγ, (moebius_coe _ _).symm⟩

/-- A discrete faithful representation has the same image as some point of Teichmüller space. -/
theorem exists_isTeichmullerPoint_range (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hk : (Subgroup.center SL(2, ℝ)).comap h = Subgroup.zpowers (SurfaceGroupExtension.centre g))
    (hd : DiscreteTopology h.range) :
    ∃ j : RelatorGroup g →* SL(2, ℝ), IsProperCocompact j ∧ IsTeichmullerPoint (inflate j) ∧
      j.range = h.range := by
  obtain ⟨ι, rfl⟩ := exists_inflate_eq hc
  have hι : FockGoncharov.IsDiscreteFaithful (projectivise ι) :=
    isDiscreteFaithful_projectivise (range_inflate ι ▸ hd) fun γ hγ => by
      obtain ⟨y, rfl⟩ := Marking.toSurfaceGroup_surjective g γ
      rw [← MonoidHom.mem_ker, Marking.ker_toSurfaceGroup, ← hk]
      exact hγ
  have hp := isProperCocompact_of_discreteFaithful hg hι
  rcases (relatorArea_inflate_ne_zero (zero_lt_two.trans_le hg) hp).lt_or_gt with ha | ha
  · have hι' := isDiscreteFaithful_comp_mulEquiv hι (UnitaryBundles.handleSwap g)
    refine ⟨ι.comp (UnitaryBundles.handleSwap g).toMonoidHom,
      isProperCocompact_of_discreteFaithful hg hι', isTeichmullerPoint_inflate_iff.2 ⟨hι', ?_⟩, ?_⟩
    · rw [UnitaryBundles.relatorArea_comp_handleSwap]
      exact neg_pos.2 ha
    · rw [UnitaryBundles.range_comp_mulEquiv, range_inflate]
  · exact ⟨ι, hp, isTeichmullerPoint_inflate_iff.2 ⟨hι, ha⟩, (range_inflate ι).symm⟩

/-- The agreement for diffeomorphisms that carry the base points to given ones. -/
theorem isTeichmullerPoint_of_diffeomorph (hg : 2 ≤ g) {j : RelatorGroup g →* SL(2, ℝ)}
    (hp : IsProperCocompact j) (hh : IsTeichmullerPoint (inflate j))
    {S T : BordismB.ClosedOrientedManifold 2} (hS : Surface.IsOfType S.carrier g 0 0)
    {P : ℂ → T.carrier} (hP : IsSmoothUniformisation T j.range P)
    (e : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (he : T.orientation.Preserves S.orientation e)
    {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall ζ r ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hfar : ∀ γ x, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (j γ)
      (basePath (moebius (markedGenerator (inflate j) x) Complex.I) t)) ζ)
    {p : S.carrier} (hep : e (P ζ) = p) {q : ({p}ᶜ : Set S.carrier)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation S.orientation μ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hrange : h.range = j.range) (hind : Induces μ P e.symm UpperHalfPlane.I h) :
    IsTeichmullerPoint h := by
  subst hep
  have heq : e (P UpperHalfPlane.I) = q := by
    rw [hind.1]
    exact e.apply_symm_apply _
  obtain ⟨h', hT, -, hh'⟩ := exists_isTeichmullerPoint_puncturedDeck hg hp hh hS
    (diffeomorph_comp hP e he) hr hball hfar heq μ hμ
  have hP' := (diffeomorph_comp hP e he).isQuotientCoveringMap
  suffices h = h' from this ▸ hT
  refine MonoidHom.ext fun y => ?_
  rw [hh']
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (μ.symm y)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective w.unop
  obtain rfl : FundamentalGroup.Concat.mk γ = w := congrArg MulOpposite.op hγ
  let γ' : C(I, S.carrier) := (γ.map continuous_subtype_val).toContinuousMap
  have h0 : γ' 0 = e (P UpperHalfPlane.I) := (γ.map continuous_subtype_val).source.trans heq.symm
  let L := hP'.isCoveringMap.liftPath γ' UpperHalfPlane.I h0
  have hL0 : L 0 = UpperHalfPlane.I := hP'.isCoveringMap.liftPath_zero _ _ h0
  have hL : ∀ t, e (P (L t)) = γ t := congrFun (hP'.isCoveringMap.liftPath_lifts γ' _ h0)
  have hL1 := hind.2 γ L hL0 fun t => by
    rw [← hL]
    exact (e.symm_apply_apply _).symm
  rw [hw, μ.apply_symm_apply] at hL1
  rw [← hw]
  exact (congrArg Subtype.val (puncturedDeck_mk (hπ := hP') (e := ⟨UpperHalfPlane.I, heq⟩)
    (a := ⟨h y, hrange ▸ ⟨y, rfl⟩⟩) γ ⟨L, hL0, hL1⟩ hL)).symm

/-- **Homeomorphisms give points of Teichmüller space.**  If an orientation-preserving homeomorphism
of a marked surface onto the quotient of the half-plane by the image of `h` induces `h`, and some
point of Teichmüller space has the same image, then `h` is a point of Teichmüller space. -/
theorem isTeichmullerPoint_of_range (hg : 2 ≤ g) {S T : BordismB.ClosedOrientedManifold 2}
    (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier} {q : ({p}ᶜ : Set S.carrier)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation S.orientation μ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {j : RelatorGroup g →* SL(2, ℝ)} (hp : IsProperCocompact j)
    (hh : IsTeichmullerPoint (inflate j)) (hrange : j.range = h.range) {P : ℂ → T.carrier}
    (hP : IsSmoothUniformisation T h.range P)
    {f : S.carrier ≃ₜ T.carrier} (hf : S.orientation.HomeomorphPreserves T.orientation f)
    {z : UpperHalfPlane} (hind : Induces μ P f z h) : IsTeichmullerPoint h := by
  have := hS.connectedSpace
  obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hp fun x : Fin g × Fin 2 =>
    isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
  rw [← hrange] at hP
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType T.orientation S.orientation
    (isOfType_carrier hg hp hP) hS
  -- a diffeomorphism isotopic to `e ∘ f`
  have hint : ∀ {M : BordismB.ClosedOrientedManifold 2} (x : M.carrier), (𝓡 2).IsInteriorPoint x :=
    fun x => BoundarylessManifold.isInteriorPoint
  have hef : S.orientation.HomeomorphPreserves S.orientation (f.trans e.toHomeomorph) :=
    hf.trans_of_isInteriorPoint (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => e.mdifferentiable (by simp) x) fun x _ => he x) fun x _ => hint _
  obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough S.orientation
    (Surface.mem_homeoGroup_empty hef)
  let D : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier :=
    { d.toEquiv with
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup hd
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup hd }
  have hD : S.orientation.Preserves S.orientation D := hd.1.1.2.2
  -- the points are moved
  have hne : e (P ζ) ≠ e (P UpperHalfPlane.I) := fun h => by
    obtain ⟨γ, hγ⟩ := (apply_eq_iff hP (hball (Metric.mem_closedBall_self hr.le))
      UpperHalfPlane.I.im_pos).1 (e.injective h)
    have := hfar γ (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
    rw [basePath_zero] at this
    exact dist_pos.1 (hr.trans this) hγ
  have hpair : ∀ {a b : S.carrier}, a ≠ b → Function.Injective ![a, b] := fun h => by
    simpa [Function.Injective, Fin.forall_fin_two] using ⟨h, h.symm⟩
  obtain ⟨ψ, hψ, hψo, hψi⟩ := Manifold.exists_diffeomorph_forall_apply_eq
    (M := S.carrier) (by simp) (fun x => hint x) (x := ![D p, D q])
    (y := ![e (P ζ), e (P UpperHalfPlane.I)]) (hpair fun h => q.2 (D.injective h).symm) (hpair hne)
  let e' : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := (e.trans ψ.symm).trans D.symm
  have he' : T.orientation.Preserves S.orientation e' :=
    (he.diffeomorph_trans (hψo _).diffeomorph_symm).diffeomorph_trans hD.diffeomorph_symm
  have hep : e' (P ζ) = p := D.injective <| (D.apply_symm_apply _).trans <|
    ψ.injective <| (ψ.apply_symm_apply _).trans (hψ 0).symm
  have heq : e' (P UpperHalfPlane.I) = q := D.injective <| (D.apply_symm_apply _).trans <|
    ψ.injective <| (ψ.apply_symm_apply _).trans (hψ 1).symm
  -- a homotopy from `f`
  obtain ⟨H⟩ : ContinuousMap.Homotopic (f : C(S.carrier, T.carrier))
      (e'.symm.toHomeomorph : C(S.carrier, T.carrier)) := by
    have h1 := (hiso.homotopic.trans ((Surface.SmoothIsotopicThrough.isotopicThrough
      hψi).homotopic.comp (.refl (d : C(S.carrier, S.carrier)))))
    have h2 :=
      (ContinuousMap.Homotopic.refl (e.symm.toHomeomorph : C(S.carrier, T.carrier))).comp h1
    have h3 : (e.symm.toHomeomorph : C(S.carrier, T.carrier)).comp
        (f.trans e.toHomeomorph : C(S.carrier, S.carrier)) = f :=
      ContinuousMap.ext fun x => e.symm_apply_apply (f x)
    rw [← h3]
    exact h2
  obtain ⟨z', hz', key⟩ := exists_moved_basePoint hP.isQuotientCoveringMap H.toContinuousMap
    (q := (q : S.carrier)) (z := z) (hind.1.trans (H.map_zero_left _).symm)
  have hqI : P UpperHalfPlane.I = e'.symm q :=
    e'.injective (heq.trans (e'.apply_symm_apply _).symm)
  obtain ⟨⟨b, hb⟩, hbz⟩ := hP.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    (show P z' = P UpperHalfPlane.I from hz'.trans ((H.map_one_left _).trans hqI.symm))
  rw [hrange] at hb
  obtain ⟨y, rfl⟩ := hb
  replace hbz : h y • UpperHalfPlane.I = z' := hbz
  -- the representation read at `i`
  have h1 : IsTeichmullerPoint (h.comp (Marking.innerCentreAut g y⁻¹).1.toMonoidHom) := by
    refine isTeichmullerPoint_of_diffeomorph hg hp hh hS hP e' he' hr hball hfar hep hμ
      ((UnitaryBundles.range_comp_mulEquiv h _).trans hrange.symm) ⟨hqI, fun γ L hL0 hL => ?_⟩
    set w := μ (QuotientGroup.mk (FundamentalGroup.Concat.mk γ))
    let γ' : C(I, S.carrier) := (γ.map continuous_subtype_val).toContinuousMap
    have h0 : f (γ' 0) = P z := (congrArg f (γ.map continuous_subtype_val).source).trans hind.1.symm
    let L₀ := hP.isQuotientCoveringMap.isCoveringMap.liftPath
      ((f : C(S.carrier, T.carrier)).comp γ') z h0
    have hL₀0 : L₀ 0 = z := hP.isQuotientCoveringMap.isCoveringMap.liftPath_zero _ _ h0
    have hL₀ : ∀ t, P (L₀ t) = f (γ t) :=
      congrFun (hP.isQuotientCoveringMap.isCoveringMap.liftPath_lifts _ _ h0)
    have h2 := key γ' (γ.map continuous_subtype_val).source (γ.map continuous_subtype_val).target
      ⟨h w, hrange ▸ ⟨w, rfl⟩⟩ L₀ hL₀0 (fun t => (hL₀ t).trans (H.map_zero_left _).symm)
      (hind.2 γ L₀ hL₀0 hL₀) ⟨fun t => h y • L t, L.continuous.const_smul _⟩
      (by simp [hL0, hbz]) fun t => (hP.isQuotientCoveringMap.map_smul
        (⟨h y, hrange ▸ ⟨y, rfl⟩⟩ : j.range)).trans ((hL t).trans (H.map_one_left _).symm)
    replace h2 : h y • L 1 = h w • z' := h2
    rw [← hbz] at h2
    change L 1 = h (y⁻¹ * w * y⁻¹⁻¹) • UpperHalfPlane.I
    rw [map_mul, map_mul, inv_inv, mul_smul, mul_smul, ← h2, map_inv, inv_smul_smul]
  have h2 := Marking.isTeichmullerPoint_comp h1 (Marking.innerCentreAut g y)
  convert h2 using 1
  refine MonoidHom.ext fun x => ?_
  change h x = h (y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹)
  group

/-- The powers of the central generator are the kernel of a point of Teichmüller space. -/
theorem ker_eq_zpowers {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    h.ker = Subgroup.zpowers (SurfaceGroupExtension.centre g) :=
  le_antisymm (fun x (hx : h x = 1) => by
    rw [← hh.2.1, Subgroup.mem_comap, hx]
    exact one_mem _) (Subgroup.zpowers_le.2 hh.1)

/-- **Points of Teichmüller space come from homeomorphisms.**  Every point of Teichmüller space is
induced by an orientation-preserving homeomorphism of a given marked surface onto the quotient of
the half-plane. -/
theorem exists_homeomorph_of_isTeichmullerPoint (hg : 2 ≤ g) {S : BordismB.ClosedOrientedManifold 2}
    (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier} {q : ({p}ᶜ : Set S.carrier)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation S.orientation μ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    ∃ (P : ℂ → S.carrier) (f : S.carrier ≃ₜ S.carrier) (z : UpperHalfPlane),
      IsSmoothUniformisation S h.range P ∧ S.orientation.HomeomorphPreserves S.orientation f ∧
        Induces μ P f z h := by
  have := simplyConnectedSpace_upperHalfPlane
  have := hS.pathConnectedSpace
  have := hS.connectedSpace
  obtain ⟨j, rfl⟩ := exists_inflate_eq hh.1
  have hp := isProperCocompact_of_discreteFaithful hg (isTeichmullerPoint_inflate_iff.1 hh).1
  obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hp fun x : Fin g × Fin 2 =>
    isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
  obtain ⟨P, hP, rfl, hPI⟩ := exists_isSmoothUniformisation_apply hg hp hh S hS
    (hball (Metric.mem_closedBall_self hr.le)) UpperHalfPlane.I.im_pos (fun γ => dist_pos.1 (by
      have := hfar γ (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
      rw [basePath_zero] at this
      exact hr.trans this)) (Ne.symm q.2)
  obtain ⟨h', hT, hr', hκ⟩ :=
    exists_isTeichmullerPoint_puncturedDeck hg hp hh hS hP hr hball hfar hPI μ hμ
  -- the deck transformations
  have hq := hP.isQuotientCoveringMap
  let e : (fun z : UpperHalfPlane => P z) ⁻¹' {(q : S.carrier)} := ⟨UpperHalfPlane.I, hPI⟩
  let Δ : FundamentalGroup.Concat S.carrier q ≃* j.range :=
    (MulEquiv.op (hq.fundamentalGroupEquiv e)).trans (MulEquiv.opOp _).symm
  have hΔ : ∀ (γ : Path (q : S.carrier) q) (L : C(I, UpperHalfPlane)), L 0 = UpperHalfPlane.I →
      (∀ t, P (L t) = γ t) →
        L 1 = (Δ (FundamentalGroup.Concat.mk γ) : SL(2, ℝ)) • UpperHalfPlane.I := by
    intro γ L hL0 hL
    have h1 := (hq.isCoveringMap.eq_liftPath_iff' (γ := (γ : C(I, S.carrier)))
      (e := UpperHalfPlane.I) (γ_0 := γ.source.trans hPI.symm) (Γ := L)).2 ⟨funext hL, hL0⟩
    exact (congrArg (fun L : C(I, UpperHalfPlane) => L 1) h1).trans
      (hq.unop_fundamentalGroupToMulOpposite_smul (e := e)
        (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).symm
  have hdeck : ∀ (γ : Path q q), h' (μ (QuotientGroup.mk (FundamentalGroup.Concat.mk γ))) =
      Δ (FundamentalGroup.Concat.mk (γ.map continuous_subtype_val)) := fun γ => by
    rw [hκ, μ.symm_apply_apply]
    exact congrArg Subtype.val (puncturedDeck_mk_op _)
  -- two maps of the extension onto the fundamental group
  let u : SurfaceGroupExtension g →* FundamentalGroup.Concat S.carrier q :=
    Δ.symm.toMonoidHom.comp (h'.codRestrict j.range fun y => hr' ▸ ⟨y, rfl⟩)
  let v : SurfaceGroupExtension g →* FundamentalGroup.Concat S.carrier q :=
    Δ.symm.toMonoidHom.comp ((inflate j).codRestrict j.range fun y => ⟨_, rfl⟩)
  have hΔu : ∀ y, (Δ (u y) : SL(2, ℝ)) = h' y := fun y =>
    congrArg Subtype.val (Δ.apply_symm_apply _)
  have hΔv : ∀ y, (Δ (v y) : SL(2, ℝ)) = inflate j y := fun y =>
    congrArg Subtype.val (Δ.apply_symm_apply _)
  have hu : Function.Surjective u := fun x => by
    obtain ⟨y, hy⟩ : (Δ x : SL(2, ℝ)) ∈ h'.range := hr'.symm ▸ (Δ x).2
    exact ⟨y, Δ.injective (Subtype.ext ((hΔu y).trans hy))⟩
  have hv : Function.Surjective v := fun x => by
    obtain ⟨y, hy⟩ : (Δ x : SL(2, ℝ)) ∈ (inflate j).range :=
      (range_inflate j).symm ▸ (Δ x).2
    exact ⟨y, Δ.injective (Subtype.ext ((hΔv y).trans hy))⟩
  have hker : u.ker = v.ker := by
    have hw : ∀ (w : SurfaceGroupExtension g →* FundamentalGroup.Concat S.carrier q)
        (k : SurfaceGroupExtension g →* SL(2, ℝ)), (∀ y, (Δ (w y) : SL(2, ℝ)) = k y) →
          w.ker = k.ker := fun w k hwk => by
      ext y
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hwk, ← Δ.map_eq_one_iff]
      exact Subtype.ext_iff
    rw [hw u h' hΔu, hw v _ hΔv, ker_eq_zpowers hT, ker_eq_zpowers hh]
  let φ : MulAut (FundamentalGroup.Concat S.carrier q) :=
    (QuotientGroup.quotientKerEquivOfSurjective u hu).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective v hv))
  have hφ : ∀ y, φ (u y) = v y := fun y => by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective u hu).symm (u y) = QuotientGroup.mk y :=
      (MulEquiv.symm_apply_eq _).2 rfl
    change QuotientGroup.quotientKerEquivOfSurjective v hv (QuotientGroup.quotientMulEquivOfEq hker
      ((QuotientGroup.quotientKerEquivOfSurjective u hu).symm (u y))) = v y
    rw [h1]
    rfl
  -- the homeomorphism
  obtain ⟨f, hf, c, hfc⟩ := (Surface.toOuterMulAut_surjective_proved (one_le_two.trans hg) hS
    (q : S.carrier)).1 φ
  have hind : Induces μ P f ((Δ c : SL(2, ℝ)) • UpperHalfPlane.I) (inflate j) := by
    refine ⟨(hq.map_smul (Δ c)).trans (hPI.trans hf.symm), fun γ L hL0 hL => ?_⟩
    set y := μ (QuotientGroup.mk (FundamentalGroup.Concat.mk γ)) with hy
    let γ₁ : Path (q : S.carrier) q := γ.map continuous_subtype_val
    let γ₂ : Path (q : S.carrier) q := (γ₁.map f.continuous).cast hf.symm hf.symm
    have h1 : u y = FundamentalGroup.Concat.mk γ₁ :=
      Δ.injective (Subtype.ext ((hΔu y).trans (hdeck γ)))
    have h2 : inflate j y = (Δ c : SL(2, ℝ)) * Δ (FundamentalGroup.Concat.mk γ₂) *
        (Δ c : SL(2, ℝ))⁻¹ := by
      rw [← hΔv, ← hφ, h1, hfc γ₁, map_mul, map_mul, map_inv]
      rfl
    have h3 := hΔ γ₂ ⟨fun t => (Δ c : SL(2, ℝ))⁻¹ • L t, L.continuous.const_smul _⟩
      (by simp [hL0]) fun t => (hq.map_smul (Δ c)⁻¹).trans (hL t)
    replace h3 : (Δ c : SL(2, ℝ))⁻¹ • L 1 =
      (Δ (FundamentalGroup.Concat.mk γ₂) : SL(2, ℝ)) • UpperHalfPlane.I := h3
    rw [h2, mul_smul, mul_smul, inv_smul_smul, ← h3, smul_inv_smul]
  rw [← range_inflate] at hP
  rcases S.orientation.homeomorphPreserves_or_neg S.orientation f with hfo | hfo
  · exact ⟨P, f, _, hP, hfo, hind⟩
  -- a homeomorphism that reverses the orientation would induce the mirror image
  exfalso
  have hm : ∀ a, reflectConj a = Marking.mirror a := fun a => by
    ext i j
    change (reflection * a.1 * reflection) i j = (Marking.mirror a).1 i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection, Marking.coe_mirror, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  have hJ : ∀ y (z : UpperHalfPlane), mirrorMarking (inflate j) y • UpperHalfPlane.J • z =
      UpperHalfPlane.J • inflate j y • z := fun y z => by
    rw [← Marking.mirror_smul, ← hm]
    rfl
  have hJJ : ∀ z : UpperHalfPlane, UpperHalfPlane.J • UpperHalfPlane.J • z = z := fun z =>
    UpperHalfPlane.ext (by simp [UpperHalfPlane.coe_J_smul])
  have hPJ : ∀ z : UpperHalfPlane,
      P (-(starRingEnd ℂ) z) = P (UpperHalfPlane.J • z : UpperHalfPlane) := fun z => by
    rw [UpperHalfPlane.coe_J_smul]
  obtain ⟨hd, ha⟩ := isTeichmullerPoint_inflate_iff.1 hh
  have hd' := isDiscreteFaithful_comp_mulEquiv hd (UnitaryBundles.handleSwap g)
  have hT' := isTeichmullerPoint_mirror hd' (by
    rw [UnitaryBundles.relatorArea_comp_handleSwap]
    exact neg_neg_of_pos ha)
  have hrange : (Marking.mirror.comp (j.comp (UnitaryBundles.handleSwap g).toMonoidHom)).range =
      (mirrorMarking (inflate j)).range := by
    rw [MonoidHom.range_comp, UnitaryBundles.range_comp_mulEquiv, ← range_inflate,
      ← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun y => (hm _).symm)
  have hmir : IsTeichmullerPoint (mirrorMarking (inflate j)) :=
    isTeichmullerPoint_of_range hg hS hμ
      (isProperCocompact_of_discreteFaithful hg (isTeichmullerPoint_inflate_iff.1 hT').1) hT' hrange
      (T := S.reverse) hP.mirror (f := f) hfo
      (z := UpperHalfPlane.J • (Δ c : SL(2, ℝ)) • UpperHalfPlane.I)
      ⟨(hPJ _).trans ((congrArg (fun z : UpperHalfPlane => P z) (hJJ _)).trans hind.1),
        fun γ L hL0 hL => by
          have h1 := hind.2 γ ⟨fun t => UpperHalfPlane.J • L t,
            (continuous_const_smul UpperHalfPlane.J).comp L.continuous⟩ (by simp [hL0, hJJ])
            fun t => (hPJ _).symm.trans (hL t)
          replace h1 : UpperHalfPlane.J • L 1 = _ := h1
          rw [hJ, ← h1, hJJ]⟩
  have h1 := Marking.relatorArea_reflect (h' := mirrorMarking (inflate j)) hJ UpperHalfPlane.I
  rw [show UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I from
    UpperHalfPlane.ext (by simp [UpperHalfPlane.coe_J_smul])] at h1
  exact (neg_neg_of_pos ha).not_gt (h1 ▸ hmir.2.2.2)

/-- **The orientation of a marking.**  Let `h` be a representation of the extended surface group in
`SL(2, ℝ)` that is trivial on the centre, faithful and discrete modulo it.  It is a point of
Teichmüller space if and only if an orientation-preserving homeomorphism of the surface onto the
quotient of the upper half-plane, with the orientation of the half-plane, induces it.  Here `S` is
any closed oriented surface of genus `g` with a marking `μ` that preserves the orientation. -/
theorem isTeichmullerPoint_iff_exists_homeomorph (hg : 2 ≤ g)
    {S : BordismB.ClosedOrientedManifold 2} (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier}
    {q : ({p}ᶜ : Set S.carrier)} {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation S.orientation μ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hk : (Subgroup.center SL(2, ℝ)).comap h = Subgroup.zpowers (SurfaceGroupExtension.centre g))
    (hd : DiscreteTopology h.range) :
    IsTeichmullerPoint h ↔
      ∃ (T : BordismB.ClosedOrientedManifold 2) (P : ℂ → T.carrier) (f : S.carrier ≃ₜ T.carrier)
        (z : UpperHalfPlane), IsSmoothUniformisation T h.range P ∧
          S.orientation.HomeomorphPreserves T.orientation f ∧ Induces μ P f z h := by
  refine ⟨fun hh => ?_, fun ⟨T, P, f, z, hP, hf, hind⟩ => ?_⟩
  · obtain ⟨P, f, z, hP, hf, hind⟩ := exists_homeomorph_of_isTeichmullerPoint hg hS hμ hh
    exact ⟨S, P, f, z, hP, hf, hind⟩
  · obtain ⟨j, hp, hh, hj⟩ := exists_isTeichmullerPoint_range hg hc hk hd
    exact isTeichmullerPoint_of_range hg hS hμ hp hh hj hP hf hind

end RefinedNotions
