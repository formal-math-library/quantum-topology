/-
The turning of a map of an open surface that is the identity outside a compact set.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Surface.SupportedTurning.Plane
import Canon.Lemmas.Surface.SupportedTurning.Reading

/-!
# Turning on an open surface

Let `S` be a Riemann surface without compact components, with a trivialisation `τ` of its tangent
bundle, and `ψ` a homeomorphism that is the identity outside a compact set `K` each of whose
complementary components leaves every compact set, is smooth with positive derivative off finitely
many points of `K`, and carries every path between outside points that avoids these points to a
homotopic path.  In the trivialisation the complex part of the derivative has a logarithm that
vanishes outside `K`: on the universal cover of a component the lift of `ψ` fixes every point over
the outside, so the logarithm there vanishes over the outside, and it descends.

## Main results

* `Surface.exists_log_of_covering`: the logarithm on a component, from its universal cover.
* `Surface.exists_log_complexPart`: the logarithm.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

section Covering

variable {S E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [SimplyConnectedSpace E]
  {p : E → S} (hp : IsCoveringMap p) (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p)

include hp hd

omit [RiemannSurface S] [RiemannSurface E] in
/-- A map with a fixed point lifts to a simply connected covering, smoothly where it is smooth. -/
theorem exists_lift_contMDiffOn [LocallyPathConnectedSpace E] {g : S → S} {W : Set S}
    (hW : IsOpen W) (hgc : Continuous g) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g W) {e₀ : E}
    (hg₀ : g (p e₀) = p e₀) :
    ∃ F : E → E, Continuous F ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F (p ⁻¹' W) ∧ F e₀ = e₀ ∧
      ∀ e, p (F e) = g (p e) := by
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨g ∘ p, hgc.comp hp.continuous⟩ e₀ e₀ hg₀.symm
  refine ⟨F, F.continuous, fun e he => ContMDiffAt.contMDiffWithinAt ?_, hF₀, congrFun hF⟩
  obtain ⟨Φ, hΦm, hΦ⟩ := hd (F e)
  have hm : g (p e) ∈ Φ.target := by
    rw [show g (p e) = p (F e) from (congrFun hF e).symm, hΦ hΦm]
    exact Φ.map_source hΦm
  refine (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hm)).of_le (by simp)).comp e
    ((hg.contMDiffAt (hW.mem_nhds he)).comp e
      ((hd.contMDiff e).of_le (by simp)))).congr_of_eventuallyEq ?_
  filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦm)]
    with a ha
  show F a = Φ.symm (g (p a))
  rw [show g (p a) = p (F a) from (congrFun hF a).symm, hΦ ha]
  exact (Φ.left_inv ha).symm

/-- The logarithm on the image of a simply connected covering. -/
theorem exists_log_of_covering [SecondCountableTopology E] [NoncompactSpace E]
    {τ : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2) (hτ : ∀ x, Injective (τ x))
    (ψ : S ≃ₜ S) {P K : Set S} (hP : P.Finite) (hK : IsCompact K) (hPK : P ⊆ K)
    (hends : ∀ x ∉ K, ¬ IsCompact (closure (connectedComponentIn Kᶜ x))) (hoff : EqOn ψ id Kᶜ)
    (hψs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ Pᶜ) {M : S → ℂ →L[ℝ] ℂ}
    (hM : ∀ x v, M x (τ x v) = τ (ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x v))
    (hMc : ContinuousOn M Pᶜ) (hMp : ∀ x ∉ P, 0 < (M x).det)
    (hpath : ∀ {a b : S} (ha : a ∉ K) (hb : b ∉ K) (γ : Path a b), (∀ t, γ t ∉ P) →
      ((γ.map ψ.continuous).cast (hoff ha).symm (hoff hb).symm).Homotopic γ)
    {e₀ : E} (he₀ : p e₀ ∉ K) :
    ∃ l : S → ℂ, ContinuousOn l (range p \ P) ∧
      (∀ x ∈ range p, x ∉ P → Complex.exp (l x) = Complex.linearPart (M x)) ∧
      ∀ x ∈ range p, x ∉ K → l x = 0 := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace ℂ E
  have : Nonempty E := ⟨e₀⟩
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- the singular points on the covering
  have hP' : IsClosed (p ⁻¹' P) := hP.isClosed.preimage hp.continuous
  have hPK' : ∀ C, IsCompact C → (p ⁻¹' P ∩ C).Finite := fun C hC => by
    refine (hP.biUnion (t := fun q => C ∩ p ⁻¹' {q}) fun q _ => ?_).subset fun e he =>
      mem_biUnion (show p e ∈ P from he.1) (show e ∈ C ∩ p ⁻¹' {p e} from ⟨he.2, rfl⟩)
    exact (hC.inter_right (isClosed_singleton.preimage hp.continuous)).finite
      (IsDiscrete.mono ⟨(hp q).discreteTopology_fiber⟩ inter_subset_right)
  -- the lift of the map
  obtain ⟨F, hFc, hFs, hF₀, hF⟩ := exists_lift_contMDiffOn hp hd hP.isClosed.isOpen_compl
    ψ.continuous hψs (hoff he₀)
  obtain ⟨G, hGc, -, hG₀, hG⟩ := exists_lift_contMDiffOn hp hd isOpen_empty
    ψ.symm.continuous (g := ψ.symm) (fun x hx => hx.elim)
    (e₀ := e₀) (by conv_lhs => rw [← show ψ (p e₀) = p e₀ from hoff he₀, ψ.symm_apply_apply])
  have hGF : G ∘ F = id := hp.eq_of_comp_eq (hGc.comp hFc) continuous_id
    (funext fun e => by simp [hG, hF]) e₀ (by simp [hG₀, hF₀])
  have hFi : Injective F := LeftInverse.injective (congrFun hGF)
  -- the trivialisation and the derivative on the covering
  set τ' : ∀ e : E, TangentSpace 𝓘(ℝ, ℂ) e →L[ℝ] ℂ :=
    fun e => (τ (p e)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p e)
  have hτ'c : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) E => τ' v.1 v.2 :=
    hτc.comp (hd.contMDiff.continuous_tangentMap (by simp))
  have hτ' : ∀ e, Injective (τ' e) := fun e =>
    (hτ _).comp (hd.mfderivToContinuousLinearEquiv (by simp) e).injective
  have hM' : ∀ e ∉ p ⁻¹' P, ∀ v,
      (M ∘ p) e (τ' e v) = τ' (F e) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F e v) := fun e he v => by
    have h := congrArg (fun q : TangentBundle 𝓘(ℝ, ℂ) S => τ q.1 q.2)
      (congrFun (congrArg (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ))
        (funext fun a => hF a : p ∘ F = ψ ∘ p)) ⟨e, v⟩)
    simp only [tangentMap] at h
    rw [mfderiv_comp e (hd.contMDiff.mdifferentiableAt (by simp))
        ((hFs.contMDiffAt (hP'.isOpen_compl.mem_nhds he)).mdifferentiableAt one_ne_zero),
      mfderiv_comp e ((hψs.contMDiffAt (hP.isClosed.isOpen_compl.mem_nhds he)).mdifferentiableAt
          one_ne_zero)
        (hd.contMDiff.mdifferentiableAt (by simp))] at h
    exact (hM (p e) _).trans h.symm
  -- the points over the outside are fixed
  have hconn : IsPathConnected (p ⁻¹' P)ᶜ :=
    hP'.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨e₀, fun h => he₀ (hPK h)⟩, isPreconnected_compl_of_finite_inter hτ'c hτ' hPK'⟩
  have hFfix : ∀ e ∈ p ⁻¹' Kᶜ, F e = e := fun e he => by
    obtain ⟨g, hg⟩ := hconn.joinedIn e₀ (fun h => he₀ (hPK h)) e (fun h => he (hPK h))
    set γ := g.map hp.continuous
    have h := hpath he₀ he γ fun t => hg t
    have h₀ : γ.toContinuousMap 0 = p e₀ := γ.source
    have h₀' : ((γ.map ψ.continuous).cast (hoff he₀).symm (hoff he).symm).toContinuousMap 0 =
        p e₀ := ((γ.map ψ.continuous).cast _ _).source
    have e1 : g.toContinuousMap = hp.liftPath γ.toContinuousMap e₀ h₀ :=
      (hp.eq_liftPath_iff' _).2 ⟨rfl, g.source⟩
    have e2 : (⟨F, hFc⟩ : C(E, E)).comp g.toContinuousMap = hp.liftPath _ e₀ h₀' :=
      (hp.eq_liftPath_iff' _).2 ⟨funext fun t => hF (g t), show F (g 0) = e₀ by rw [g.source, hF₀]⟩
    have h1 := hp.liftPath_apply_one_eq_of_homotopicRel h e₀ h₀' h₀
    rw [← e1, ← e2] at h1
    simpa using h1
  -- components over the outside leave every compact set
  have hout : ∀ e, p e ∉ K → ¬ IsCompact (closure (connectedComponentIn (p ⁻¹' Kᶜ) e)) :=
    fun e he hc => by
    refine hends _ he ((hc.image hp.continuous).closure_of_subset fun y hy => ?_)
    have hC : IsPathConnected (connectedComponentIn Kᶜ (p e)) :=
      (hKo.connectedComponentIn).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 he)
    obtain ⟨γ, hγ⟩ := hC.joinedIn _ (mem_connectedComponentIn he) _ hy
    set Γ := hp.liftPath γ.toContinuousMap e γ.source
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.liftPath_lifts _ _ _)
    have hsub : range Γ ⊆ connectedComponentIn (p ⁻¹' Kᶜ) e :=
      (isPreconnected_range Γ.continuous).subset_connectedComponentIn
        ⟨0, hp.liftPath_zero _ _ _⟩
        (range_subset_iff.2 fun t => show p (Γ t) ∈ Kᶜ from
          (hΓ t).symm ▸ connectedComponentIn_subset _ _ (hγ t))
    exact ⟨Γ 1, subset_closure (hsub (mem_range_self 1)), by rw [hΓ, γ.target]⟩
  -- the logarithm on the covering
  obtain ⟨l, hl, hle, hl0, huniq⟩ := exists_log_on_plane hτ'c hτ' hFc hFi hP' hPK' hFs hM'
    (hMc.comp hp.continuous.continuousOn fun e he => he) (fun e he => hMp _ he)
    (hKo.preimage hp.continuous) (disjoint_left.2 fun e he he' => he (hPK he')) hFfix he₀
    (hout e₀ he₀)
  -- the deck homeomorphisms keep it
  have hinv : ∀ a b, p a ∉ P → p a = p b → l a = l b := fun a b ha hab => by
    obtain ⟨φ, hφ, hφa⟩ := hp.exists_homeomorph_of_simplyConnected hp a b hab
    have hpφ : ∀ c, p (φ c) = p c := congrFun hφ
    have hφP : ∀ c, p c ∉ P → φ c ∈ (p ⁻¹' P)ᶜ := fun c hc => by
      show p (φ c) ∉ P
      rwa [hpφ]
    have h := huniq (l ∘ φ) (hl.comp φ.continuous.continuousOn fun c hc => hφP c hc)
      (fun c hc => by rw [comp_apply, hle _ (hφP c hc), comp_apply, comp_apply, hpφ])
      (hl0 _ (show p (φ e₀) ∉ K by rwa [hpφ]) (hout _ (by rwa [hpφ]))) ha
    rw [← hφa]
    exact h.symm
  set m : S → ℂ := fun x => l (invFun p x)
  have hm : ∀ e, p e ∉ P → m (p e) = l e := fun e he =>
    (hinv e _ he (invFun_eq (f := p) ⟨e, rfl⟩).symm).symm
  refine ⟨m, ?_, fun x hx hxP => ?_, fun x hx hxK => ?_⟩
  · rintro x ⟨⟨e, rfl⟩, he⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hn : (p ⁻¹' P)ᶜ ∈ 𝓝 e := hP'.isOpen_compl.mem_nhds he
    rw [ContinuousAt, ← hp.isLocalHomeomorph.map_nhds_eq e, tendsto_map'_iff, hm e he]
    exact (hl.continuousAt hn).tendsto.congr' (eventually_of_mem hn fun a ha => (hm a ha).symm)
  · obtain ⟨e, rfl⟩ := hx
    rw [hm e hxP, hle e hxP]
    rfl
  · obtain ⟨e, rfl⟩ := hx
    rw [hm e fun h => hxK (hPK h)]
    exact hl0 e hxK (hout e hxK)

end Covering

/-- **The turning of a map that is the identity outside a compact set.**  On a Riemann surface
without compact components let the homeomorphism `ψ` be the identity outside `K`, whose
complementary components leave every compact set, be smooth with positive derivative off a finite
subset `P` of `K`, and carry paths between outside points that avoid `P` to homotopic paths.  Then
the complex part of its derivative, read in a positive trivialisation of the tangent bundle, has a
logarithm off `P` that vanishes outside `K`. -/
theorem exists_log_complexPart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SecondCountableTopology S]
    (hS : ∀ p : S, ¬ IsCompact (connectedComponent p))
    {τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ}
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2)
    (hτ : ∀ p, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (τ p))
    (ψ : S ≃ₜ S) {P K : Set S} (hP : P.Finite) (hK : IsCompact K) (hPK : P ⊆ K)
    (hends : ∀ p ∉ K, ¬ IsCompact (closure (connectedComponentIn Kᶜ p)))
    (hoff : EqOn ψ id Kᶜ) (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ Pᶜ)
    (hdet : ∀ p ∉ P, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p))
    (hpath : ∀ {a b : S} (ha : a ∉ K) (hb : b ∉ K) (p : Path a b), (∀ t, p t ∉ P) →
      ((p.map ψ.continuous).cast (hoff ha).symm (hoff hb).symm).Homotopic p) :
    ∃ ℓ : S → ℂ, ContinuousOn ℓ Pᶜ ∧ (∀ p ∉ K, ℓ p = 0) ∧
      ∀ p ∉ P, ∀ T : ℂ →L[ℝ] ℂ,
        T.comp (τ p) = (τ (ψ p)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p) →
        Complex.exp (ℓ p) = Complex.linearPart T := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hτi : ∀ x, Injective (τ x) := fun x => by
    let A : ℂ →L[ℝ] ℂ := τ x
    exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det (A : ℂ →ₗ[ℝ] ℂ)).2
      (isUnit_iff_ne_zero.2 (hτ x).ne'))).1
  have hψs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ Pᶜ := hsm.of_le (by simp)
  obtain ⟨M, hMc, hM⟩ := exists_continuous_reading hτc hτi hP.isClosed.isOpen_compl hψs
  have hMT : ∀ x (T : ℂ →L[ℝ] ℂ),
      T.comp (τ x) = (τ (ψ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x) → T = M x := fun x T hT => by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := surjective_of_injective_reading hτi x w
    exact (DFunLike.congr_fun hT v).trans (hM x v).symm
  have hMp : ∀ x ∉ P, 0 < (M x).det := fun x hx => by
    let A : ℂ →L[ℝ] ℂ := τ x
    let B : ℂ →L[ℝ] ℂ := τ (ψ x)
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x
    have h : (M x).comp A = B.comp D := ContinuousLinearMap.ext (hM x)
    have hA : 0 < A.det := hτ x
    have hBD : 0 < B.det * D.det := mul_pos (hτ (ψ x)) (hdet x hx)
    have h1 : (M x).det * A.det = B.det * D.det := by
      rw [← show ((M x).comp A).det = (M x).det * A.det from LinearMap.det_comp _ _, h]
      exact LinearMap.det_comp _ _
    exact (mul_pos_iff_of_pos_right hA).1 (h1 ▸ hBD)
  -- one component
  have key : ∀ x₁ : S, ∃ l : S → ℂ, ContinuousOn l (connectedComponent x₁ \ P) ∧
      (∀ x ∈ connectedComponent x₁, x ∉ P → Complex.exp (l x) = Complex.linearPart (M x)) ∧
      ∀ x ∈ connectedComponent x₁, x ∉ K → l x = 0 := fun x₁ => by
    set C := connectedComponent x₁
    have hC : IsClosed C := isClosed_connectedComponent
    have hCo : IsOpen C := isOpen_connectedComponent
    obtain ⟨x₀, hx₀, hx₀K⟩ : ∃ x₀ ∈ C, x₀ ∉ K := by
      by_contra! h
      exact hS x₁ (hK.of_isClosed_subset hC h)
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : LocallyPathConnectedSpace C := hCo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
    have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let _ : ChartedSpace ℂ C := (⟨C, hCo⟩ : TopologicalSpace.Opens S).instChartedSpace
    have hss := ChartedSpace.semilocallySimplyConnected ℂ C
    let c₀ : C := ⟨x₀, hx₀⟩
    have hq := UniversalCover.isCoveringMap_proj (x₀ := c₀) hss
    have := UniversalCover.simplyConnectedSpace (x₀ := c₀) hss
    set p : UniversalCover C c₀ → S := Subtype.val ∘ UniversalCover.proj
    have hp : IsCoveringMap p := fun x => by
      by_cases hx : x ∈ C
      · exact (IsEvenlyCovered.subtypeVal_comp C hCo (hq ⟨x, hx⟩)).to_isEvenlyCovered_preimage
      · have : IsEmpty (p ⁻¹' {x}) := ⟨fun e => hx (e.2 ▸ (UniversalCover.proj e.1).2)⟩
        exact IsEvenlyCovered.of_preimage_eq_empty _ (hC.isOpen_compl.mem_nhds hx)
          (eq_empty_iff_forall_notMem.2 fun e he => he (UniversalCover.proj e).2)
    have hrange : range p = C := by
      rw [range_comp, hq.surjective_of_pathConnectedSpace.range_eq, image_univ, Subtype.range_coe]
    let _ : ChartedSpace ℂ (UniversalCover C c₀) := hp.isLocalHomeomorph.pullbackChartedSpace
    have : T2Space (UniversalCover C c₀) := Port.t2Space_of_isCoveringMap hp
    have : IsManifold 𝓘(ℂ) ω (UniversalCover C c₀) :=
      hp.isLocalHomeomorph.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
    have : RiemannSurface (UniversalCover C c₀) := {}
    have : SecondCountableTopology (UniversalCover C c₀) :=
      Port.secondCountableTopology_of_isCoveringMap hq
    have : NoncompactSpace (UniversalCover C c₀) := ⟨fun h => hS x₁ (by
      show IsCompact C
      rw [← hrange, ← image_univ]
      exact h.image hp.continuous)⟩
    obtain ⟨l, hl, hle, hl0⟩ := exists_log_of_covering hp
      (hp.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℝ, ℂ) ∞) hτc hτi ψ hP hK hPK
      hends hoff hψs hM hMc hMp hpath (e₀ := UniversalCover.basepoint c₀) hx₀K
    rw [hrange] at hl hle hl0
    exact ⟨l, hl, hle, hl0⟩
  choose L hLc hLe hL0 using key
  let rep : S → S := fun x => (ConnectedComponents.mk x).out
  have hrep : ∀ x, x ∈ connectedComponent (rep x) := fun x => by
    rw [connectedComponent_eq_iff_mem.2 (ConnectedComponents.coe_eq_coe'.1
      (Quotient.out_eq (ConnectedComponents.mk x)))]
    exact mem_connectedComponent
  refine ⟨fun x => L (rep x) x, fun x hx => ContinuousAt.continuousWithinAt ?_,
    fun x hx => hL0 _ x (hrep x) hx, fun x hx T hT => ?_⟩
  · have hn : connectedComponent (rep x) \ P ∈ 𝓝 x :=
      (isOpen_connectedComponent.sdiff hP.isClosed).mem_nhds ⟨hrep x, hx⟩
    refine ((hLc (rep x)).continuousAt hn).congr (eventually_of_mem hn fun a ha => ?_)
    have : rep a = rep x := congrArg Quotient.out (ConnectedComponents.coe_eq_coe'.2
      (connectedComponent_eq (hrep x) ▸ connectedComponent_eq ha.1 ▸ mem_connectedComponent))
    show L (rep x) a = L (rep a) a
    rw [this]
  · rw [hMT x T hT]
    exact hLe _ x (hrep x) hx

end Surface
