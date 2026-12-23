/-
A disc over a piece of a pants system has a non-commutative stabiliser.
-/
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Teichmuller.TwistCoordinate

/-!
# Discs over the pieces of a pants system

A piece of a pants system is a plane without two points, so two of its loops do not commute. If
a simply connected set were a component of the preimage of such a piece whose deck elements
commute, the two lifted products of these loops would be homotopic in it.

* `Teichmuller.nonempty_homeomorph_twicePuncturedPlane`: a piece is a plane without two points.
* `Teichmuller.isSimplyConnected_inside`: the inside of a Jordan curve is simply connected.
* `Teichmuller.false_of_commutative_disc`: there is no such set.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller

/-- A sphere without three points is a plane without two points. -/
theorem nonempty_homeomorph_twicePuncturedPlane {X : Type*} [TopologicalSpace X]
    (h : Surface.IsOfType X 0 0 3) :
    Nonempty (X ≃ₜ ↥Surface.PointPush.twicePuncturedPlane) := by
  classical
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  have hsphere : Nonempty (OnePoint ℂ ≃ₜ Surface.standard 0) := by
    obtain ⟨D', P', -, -, -, hP', ⟨e'⟩⟩ := Surface.isOfType_onePoint_complex
    refine ⟨e'.trans ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ _))⟩
    rw [Finset.card_eq_zero.1 hP']
    simp
  obtain ⟨φ⟩ := hsphere
  obtain ⟨x, hxi, hxr⟩ : ∃ x : Fin 3 → OnePoint ℂ, Function.Injective x ∧
      range x = φ ⁻¹' (P : Set (Surface.standard 0)) := by
    let f : Fin 3 ≃ ↥P := (P.equivFinOfCardEq hP).symm
    refine ⟨fun i => φ.symm (f i),
      fun i j hij => f.injective (Subtype.ext (φ.symm.injective hij)), ?_⟩
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      simp
    · intro hz
      exact ⟨f.symm ⟨φ z, hz⟩, by simp⟩
  set y : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
  have hyi : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp [y] at hij
  obtain ⟨ψ, hψ⟩ := Surface.exists_homeomorph_map_family
    (Surface.IsOfType.isPlanarAt Surface.isOfType_onePoint_complex) (Fin 3) x y hxi hyi
  have hcoe : IsEmbedding fun w : ↥Surface.PointPush.twicePuncturedPlane =>
      ((w : ℂ) : OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range (fun w : ↥Surface.PointPush.twicePuncturedPlane =>
      ((w : ℂ) : OnePoint ℂ)) = (range y)ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      simp only [mem_range, mem_compl_iff, OnePoint.coe_ne_infty, exists_false, false_iff, not_not]
      exact ⟨2, rfl⟩
    | coe z =>
      constructor
      · rintro ⟨w, hw⟩ ⟨i, hi⟩
        have hwz := OnePoint.coe_injective hw
        obtain ⟨h0, h1⟩ := Surface.PointPush.mem_twicePuncturedPlane.1 w.2
        fin_cases i <;> simp [y] at hi
        · exact h0 (hwz.trans hi.symm)
        · exact h1 (hwz.trans hi.symm)
      · intro hz
        exact ⟨⟨z, Surface.PointPush.mem_twicePuncturedPlane.2
          ⟨fun h => hz ⟨0, by simp [y, h]⟩, fun h => hz ⟨1, by simp [y, h]⟩⟩⟩, rfl⟩
  refine ⟨e.trans ((φ.symm.subtype (q := (· ∈ (range x)ᶜ)) fun a => ?_).trans
    ((ψ.subtype (q := (· ∈ (range y)ᶜ)) fun a => ?_).trans
    ((Homeomorph.setCongr hrange.symm).trans hcoe.toHomeomorph.symm)))⟩
  · rw [hxr, iUnion_of_empty, empty_union]
    simp
  · show a ∈ (range x)ᶜ ↔ ψ a ∈ (range y)ᶜ
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hψ i).symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, ψ.injective ((hψ i).trans hi)⟩

/-- The inside of a Jordan curve is simply connected. -/
theorem isSimplyConnected_inside {J : Set ℂ} (hJ : Jordan.IsJordanCurve J) :
    IsSimplyConnected (Jordan.inside J) := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨H, hHc, hHinj, -, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hγi
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = Metric.closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos]
    exact Metric.ball_union_sphere
  rw [hcell] at hHc hHinj
  have hsph : H '' Metric.sphere 0 1 = range γ := by
    rw [← Jordan.range_coe_circle, ← range_comp]
    exact congrArg range (funext hHγ)
  rw [← hsph, Jordan.inside_image_sphere hHc hHinj]
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hemb : IsEmbedding fun z : Metric.closedBall (0 : ℂ) 1 => H z :=
    (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hHc)
      fun a b e => Subtype.ext (hHinj a.2 b.2 e)).isEmbedding
  have hball : IsSimplyConnected
      ((Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹' Metric.ball 0 1) := by
    refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
    rw [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 Metric.ball_subset_closedBall]
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1))
  convert hemb.isSimplyConnected_image.2 hball using 1
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)}

/-- **No disc with commuting deck elements.** An open simply connected set free of the lifts of a
pants system, bounded by such lifts, is not preserved by commuting elements only. -/
theorem false_of_commutative_disc (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {R : Set ℍ}
    (hR : IsOpen R) (hsc : IsSimplyConnected R)
    (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
    (hcomm : ∀ γ ∈ Δ, ∀ δ ∈ Δ, (∃ z ∈ R, γ • z ∈ R) → (∃ z ∈ R, δ • z ∈ R) →
      ∀ z : ℍ, γ • δ • z = δ • γ • z) : False := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  set U : Set S := ⋃ i, range (c i)
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  set P : Set S := connectedComponentIn Uᶜ (p z₀)
  obtain ⟨e⟩ := nonempty_homeomorph_twicePuncturedPlane (hc.2.2.1 (p z₀) (hfree z₀ hz₀))
  -- a lift of a path of the piece that starts in the disc stays in it
  have hstay : ∀ (f : C(I, ℍ)), (∀ t, p (f t) ∈ P) → f 0 ∈ R → ∀ t, f t ∈ R := by
    intro f hf h0 t
    have hclopen : IsClopen (f ⁻¹' R) := by
      refine ⟨⟨?_⟩, hR.preimage f.continuous⟩
      have e : (f ⁻¹' R)ᶜ = f ⁻¹' (closure R)ᶜ := by
        ext s
        refine not_congr ⟨fun h => subset_closure h, fun h => ?_⟩
        by_contra hn
        exact connectedComponentIn_subset _ _ (hf s)
          (hfr (f s) ⟨h, by rwa [hR.interior_eq]⟩)
      rw [e]
      exact isClosed_closure.isOpen_compl.preimage f.continuous
    exact (hclopen.eq_univ ⟨0, h0⟩).symm.subset (mem_univ t)
  -- a point of the disc over the base point of the piece
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ R, p x = (e.symm Surface.PointPush.pantsBase : S) := by
    have hpc : PathConnectedSpace P := by
      have hconn : ConnectedSpace P := isConnected_iff_connectedSpace.1
        (isConnected_connectedComponentIn_iff.2 (hfree z₀ hz₀))
      have : LocallyPathConnectedSpace ↥Surface.PointPush.twicePuncturedPlane :=
        Surface.PointPush.twicePuncturedPlane.isOpen.locallyPathConnectedSpace
      have : ConnectedSpace ↥Surface.PointPush.twicePuncturedPlane :=
        e.surjective.connectedSpace e.continuous
      have := pathConnectedSpace_iff_connectedSpace.2 this
      exact e.symm.surjective.pathConnectedSpace e.symm.continuous
    let q : Path (⟨p z₀, mem_connectedComponentIn (hfree z₀ hz₀)⟩ : P)
        (e.symm Surface.PointPush.pantsBase) := PathConnectedSpace.somePath _ _
    let γ : C(I, S) := ⟨fun t => q t, by fun_prop⟩
    have h0 : γ 0 = p z₀ := by simp [γ]
    set l := cov.liftPath γ z₀ h0
    have hl : ∀ t, p (l t) = γ t := congrFun (cov.liftPath_lifts γ z₀ h0)
    refine ⟨l 1, hstay l (fun t => by rw [hl]; exact (q t).2)
      (by rw [cov.liftPath_zero]; exact hz₀) 1, ?_⟩
    rw [hl]
    simp [γ]
  -- lifts of loops of the piece at that point
  have hlift : ∀ a : Path (e.symm Surface.PointPush.pantsBase) (e.symm Surface.PointPush.pantsBase),
      ∃ γ ∈ Δ, ∃ l : Path x (γ • x), (∀ t, p (l t) = (a t : S)) ∧ ∀ t, l t ∈ R := by
    intro a
    let f : C(I, S) := ⟨fun t => a t, by fun_prop⟩
    have h0 : f 0 = p x := by simp [f, hxb]
    set l := cov.liftPath f x h0
    have hl : ∀ t, p (l t) = f t := congrFun (cov.liftPath_lifts f x h0)
    obtain ⟨γ, hγ, hγx⟩ := (hp.2.2.2 x (l 1)).1 (by rw [hl]; simp [f, hxb])
    refine ⟨γ, hγ, ⟨l, cov.liftPath_zero _ _ _, hγx.symm⟩, hl,
      hstay l (fun t => by rw [hl]; exact (a t).2) (by rw [cov.liftPath_zero]; exact hx)⟩
  let b₀ := Surface.PointPush.pantsLoopZero.map e.symm.continuous
  let b₁ := Surface.PointPush.pantsLoopOne.map e.symm.continuous
  obtain ⟨γ, hγ, l₀, hl₀, hl₀R⟩ := hlift b₀
  obtain ⟨δ, hδ, l₁, hl₁, hl₁R⟩ := hlift b₁
  have hγR : γ • x ∈ R := l₀.target ▸ hl₀R 1
  have hδR : δ • x ∈ R := l₁.target ▸ hl₁R 1
  -- the two products
  let m₀ : Path x (γ • δ • x) := l₀.trans (l₁.map (continuous_const_smul γ))
  let m₁ : Path x (γ • δ • x) :=
    (l₁.trans (l₀.map (continuous_const_smul δ))).cast rfl (hcomm γ hγ δ hδ ⟨x, hx, hγR⟩
      ⟨x, hx, hδR⟩ x)
  have hm₀ : ∀ t, p (m₀ t) = ((b₀.trans b₁) t : S) := by
    intro t
    simp only [m₀, Path.trans_apply]
    split_ifs <;> simp [hl₀, hl₁, hp.apply_smul hγ]
  have hm₁ : ∀ t, p (m₁ t) = ((b₁.trans b₀) t : S) := by
    intro t
    simp only [m₁, Path.cast_coe, Path.trans_apply]
    split_ifs <;> simp [hl₀, hl₁, hp.apply_smul hδ]
  have hb0 : m₀ 0 ∈ R := by simpa using hx
  have hb1 : m₁ 0 ∈ R := by simpa using hx
  have hm₀R := hstay m₀.toContinuousMap
    (fun t => by rw [Path.coe_toContinuousMap, hm₀]; exact ((b₀.trans b₁) t).2) hb0
  have hm₁R := hstay m₁.toContinuousMap
    (fun t => by rw [Path.coe_toContinuousMap, hm₁]; exact ((b₁.trans b₀) t).2) hb1
  have hzR : γ • δ • x ∈ R := m₀.target ▸ hm₀R 1
  have : SimplyConnectedSpace R := hsc.simplyConnectedSpace
  let n₀ : Path (⟨x, hx⟩ : R) ⟨γ • δ • x, hzR⟩ :=
    ⟨⟨fun t => ⟨m₀ t, hm₀R t⟩, m₀.continuous.subtype_mk _⟩, Subtype.ext m₀.source,
      Subtype.ext m₀.target⟩
  let n₁ : Path (⟨x, hx⟩ : R) ⟨γ • δ • x, hzR⟩ :=
    ⟨⟨fun t => ⟨m₁ t, hm₁R t⟩, m₁.continuous.subtype_mk _⟩, Subtype.ext m₁.source,
      Subtype.ext m₁.target⟩
  have hPR : ∀ z ∈ R, p z ∈ P := fun z hz =>
    ((hsc.isPathConnected.isConnected.image p hp.2.1.continuous.continuousOn).isPreconnected
      |>.subset_connectedComponentIn (mem_image_of_mem p hz₀)
        (by rintro _ ⟨w, hw, rfl⟩; exact hfree w hw)) (mem_image_of_mem p hz)
  let π : C(R, ↥Surface.PointPush.twicePuncturedPlane) :=
    ⟨fun w => e ⟨p w, hPR w w.2⟩, e.continuous.comp
      ((hp.2.1.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine Surface.PointPush.not_homotopic_pantsLoop_comm ?_
  have htr : ∀ (f g : Path Surface.PointPush.pantsBase Surface.PointPush.pantsBase) (t : I),
      ((f.map e.symm.continuous).trans (g.map e.symm.continuous)) t = e.symm ((f.trans g) t) :=
    fun f g t => by simp only [← Path.map_trans]; rfl
  have h := (SimplyConnectedSpace.paths_homotopic n₀ n₁).map π
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) h
  · show _ = e ⟨p (m₀ t), _⟩
    rw [← e.symm_apply_eq]
    exact Subtype.ext ((hm₀ t).trans (congrArg Subtype.val (htr _ _ t))).symm
  · show _ = e ⟨p (m₁ t), _⟩
    rw [← e.symm_apply_eq]
    exact Subtype.ext ((hm₁ t).trans (congrArg Subtype.val (htr _ _ t))).symm

end Teichmuller
