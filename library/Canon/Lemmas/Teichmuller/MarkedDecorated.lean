/-
Decorated Teichmüller space as the space of marked surfaces with horocycles.
-/
import Canon.Lemmas.Teichmuller.HorocycleImage
import Canon.Lemmas.Teichmuller.MetricsUpToIsotopy
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap

/-!
# Marked surfaces with horocycles

The sources define the decorated Teichmüller space of a punctured surface `S` by classes of triples
`(X, φ, H)`: a complete hyperbolic surface `X` of finite area, a marking `φ`, which is a
homeomorphism from `S` to `X`, and a choice `H` of a horocycle about each cusp of `X`.  The library
takes the metrics on `S` itself, up to isotopy, with the lengths of the horocycles.  The two agree.

## Main definitions

* `Teichmuller.IsHyperbolicCover G P`: the covering `P` of a surface by the upper half-plane.
* `Teichmuller.MarkedDecoratedSurface ι`: the triples `(X, φ, H)`.

## Main results

* `Teichmuller.DecoratedSpace.exists_surjective_of_marked`: the comparison.
-/

open UpperHalfPlane Topology Filter Set
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Teichmuller

universe u

/-- The map `P` pulls the metric `G` of the surface `X` back to the metric `(dx² + dy²) / y²` of the
upper half-plane.  For a complete hyperbolic surface it is a universal covering, unique up to an
isometry of the upper half-plane. -/
def IsHyperbolicCover {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] (G : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : X => TangentSpace (𝓡 2) x)) (P : ℍ → X) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P ∧ ∀ (z : ℍ) (v : ℂ), G.inner (P z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P z v)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P z v) = ‖v‖ ^ 2 / z.im ^ 2

/-- **A marked surface with horocycles** `(X, φ, H)` over the punctured surface `S`: a complete
hyperbolic surface `X` of finite area, a homeomorphism `φ` from `S` to `X` and, for each puncture
`q`, a horocycle `H q` about the corresponding cusp of `X`.  The surface `X` carries the
orientation that `φ` preserves. -/
structure MarkedDecoratedSurface {S : Type u} {Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] (ι : S → Sbar) where
  /-- The surface `X`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  /-- The surface can be oriented. -/
  isOrientable : Manifold.IsOrientableB (𝓡 2) carrier
  /-- The metric of `X`. -/
  metric : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : carrier => TangentSpace (𝓡 2) x)
  /-- The metric is complete. -/
  isComplete : Riemannian.IsComplete metric
  /-- It is hyperbolic. -/
  hasConstantCurvature : Riemannian.HasConstantCurvature metric (-1)
  /-- It has finite area. -/
  volume_lt_top : Riemannian.volume metric < ⊤
  /-- The marking `φ`. -/
  marking : S ≃ₜ carrier
  /-- The horocycles `H`. -/
  horocycle : Puncture ι → Set carrier
  /-- They are covered by horocycles of the upper half-plane about the cusps. -/
  isHorocycle : ∀ q, ∃ (P : ℍ → carrier) (c : SL(2, ℝ)) (h : ℝ), IsHyperbolicCover metric P ∧
    IsCuspCoordinate ι (marking.symm ∘ P) q c ∧ 0 < h ∧ horocycle q = P '' liftedHorocycle c h

variable {S : Type u} {Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {g n : ℕ}

instance (a : MarkedDecoratedSurface ι) : TopologicalSpace a.carrier := a.topologicalSpace

instance (a : MarkedDecoratedSurface ι) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) a.carrier :=
  a.chartedSpace

instance (a : MarkedDecoratedSurface ι) : IsManifold (𝓡 2) ∞ a.carrier := a.isManifold

/-- A uniformisation of finite area, followed by a homeomorphism to another surface. -/
theorem IsFiniteAreaUniformization.comp_homeomorph {X : Type*} [TopologicalSpace X] {P : ℍ → X}
    (hP : IsFiniteAreaUniformization P) (φ : X ≃ₜ S) : IsFiniteAreaUniformization (φ ∘ P) := by
  obtain ⟨⟨Δ, hd, hq, hl, hf⟩, D, hD, hv⟩ := hP
  refine ⟨⟨Δ, hd, φ.isQuotientMap.comp hq, φ.isLocalHomeomorph.comp hl, fun z w => ?_⟩, D, ?_, hv⟩
  · simp only [Function.comp_apply, φ.injective.eq_iff]
    exact hf z w
  · rw [image_comp, hD, image_univ, φ.surjective.range_eq]

/-- An isometry over a homeomorphism isotopic to the identity carries the lifted horocycles about a
cusp to lifted horocycles of the same lengths. -/
theorem IsCuspCoordinate.exists_image_liftedHorocycle (hS : Surface.IsPuncturedSurface ι g n)
    {p p' : ℍ → S} {m : S ≃ₜ S} (hm : m.IsotopicB (Homeomorph.refl S)) {δ : ℍ ≃ᵢ ℍ}
    (hδ : ∀ z, p (δ z) = m (p' z)) {q : Puncture ι} {c' : SL(2, ℝ)}
    (hc : IsCuspCoordinate ι p' q c') :
    ∃ c, IsCuspCoordinate ι p q c ∧ ∀ h, δ '' liftedHorocycle c' h = liftedHorocycle c h := by
  obtain ⟨c, hc, him⟩ := hc.exists_of_isometry hS hm δ.isometry hδ
  refine ⟨c, hc, fun h => Set.ext fun u => ?_⟩
  obtain ⟨w, rfl⟩ := δ.surjective u
  rw [δ.injective.mem_set_image, mem_liftedHorocycle_iff, mem_liftedHorocycle_iff, him]

namespace MarkedDecoratedSurface

/-- The point `x` of the decorated space is that of the triple `a`: coverings of the surface carry
the metric of `x`, and the horocycles have the lengths recorded by `x`. -/
def IsPoint (a : MarkedDecoratedSurface ι) (x : DecoratedSpace ι) : Prop :=
  ∀ P, IsHyperbolicCover a.metric P →
    (∃ hp, x.forget = .mk (a.marking.symm ∘ P) hp) ∧
      ∀ q c, IsCuspCoordinate ι (a.marking.symm ∘ P) q c →
        a.horocycle q = P '' liftedHorocycle c (x.horocycleLength q)

variable (hS : Surface.IsPuncturedSurface ι g n) {a b : MarkedDecoratedSurface ι}
  {P Q : ℍ → a.carrier}
include hS

/-- The surface of a triple is connected and Hausdorff. -/
theorem connectedSpace_and_t2Space (a : MarkedDecoratedSurface ι) :
    ConnectedSpace a.carrier ∧ T2Space a.carrier := by
  have := hS.isOfType.t2Space
  have := hS.isOfType.connectedSpace
  exact ⟨a.marking.surjective.connectedSpace a.marking.continuous,
    a.marking.symm.isEmbedding.t2Space⟩

/-- A covering by the upper half-plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph (hP : IsHyperbolicCover a.metric P) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ P := by
  obtain ⟨_, _⟩ := a.connectedSpace_and_t2Space hS
  exact isLocalDiffeomorph_of_inner_mfderiv a.isComplete a.hasConstantCurvature hP.1 hP.2

/-- A covering of the surface gives a uniformisation of `S`. -/
theorem isFiniteAreaUniformization (hP : IsHyperbolicCover a.metric P) :
    IsFiniteAreaUniformization (a.marking.symm ∘ P) := by
  obtain ⟨_, _⟩ := a.connectedSpace_and_t2Space hS
  exact ((isFiniteAreaUniformization_iff_exists_metric a.isOrientable (isLocalDiffeomorph hS hP)).2
    ⟨a.metric, a.isComplete, a.hasConstantCurvature, a.volume_lt_top, hP.2⟩).comp_homeomorph _

variable (a) in
/-- The surface has a covering by the upper half-plane. -/
theorem exists_isHyperbolicCover : ∃ P, IsHyperbolicCover a.metric P := by
  obtain ⟨_, _⟩ := a.connectedSpace_and_t2Space hS
  obtain ⟨P, -, h⟩ := exists_isFiniteAreaUniformization_forall_iff a.isOrientable a.isComplete
    a.hasConstantCurvature a.volume_lt_top
  exact ⟨P, (h P).2 ⟨.refl ℍ, rfl⟩⟩

/-- Two coverings differ by an isometry of the upper half-plane. -/
theorem exists_eq_comp (hP : IsHyperbolicCover a.metric P) (hQ : IsHyperbolicCover a.metric Q) :
    ∃ γ : ℍ ≃ᵢ ℍ, ∀ z, Q (γ z) = P z := by
  obtain ⟨_, _⟩ := a.connectedSpace_and_t2Space hS
  obtain ⟨P₀, -, h⟩ := exists_isFiniteAreaUniformization_forall_iff a.isOrientable a.isComplete
    a.hasConstantCurvature a.volume_lt_top
  obtain ⟨γ, rfl⟩ := (h P).1 hP
  obtain ⟨δ, rfl⟩ := (h Q).1 hQ
  exact ⟨γ.trans δ.symm, fun z => congrArg P₀ (δ.apply_symm_apply (γ z))⟩

/-- A covering after an isometry of the upper half-plane is a covering. -/
theorem isHyperbolicCover_comp (hP : IsHyperbolicCover a.metric P) (γ : ℍ ≃ᵢ ℍ) :
    IsHyperbolicCover a.metric (P ∘ γ) := by
  obtain ⟨_, _⟩ := a.connectedSpace_and_t2Space hS
  obtain ⟨P₀, -, h⟩ := exists_isFiniteAreaUniformization_forall_iff a.isOrientable a.isComplete
    a.hasConstantCurvature a.volume_lt_top
  obtain ⟨δ, rfl⟩ := (h P).1 hP
  exact (h _).2 ⟨γ.trans δ, rfl⟩

variable (a) in
/-- Every triple has a point. -/
theorem exists_isPoint : ∃ x, a.IsPoint x := by
  obtain ⟨P₀, hP₀⟩ := a.exists_isHyperbolicCover hS
  choose P c h hP hc hpos hH using a.isHorocycle
  refine ⟨⟨.mk _ (isFiniteAreaUniformization hS hP₀), fun q => ⟨h q, hpos q⟩⟩, fun Q hQ =>
    ⟨⟨isFiniteAreaUniformization hS hQ, ?_⟩, fun q c' hc' => ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := exists_eq_comp hS hP₀ hQ
    exact FiniteAreaSpace.mk_eq_mk_iff.2
      ⟨.refl S, γ, isotopicB_refl, funext fun z => congrArg a.marking.symm (hγ z).symm⟩
  · obtain ⟨γ, hγ⟩ := exists_eq_comp hS (hP q) hQ
    obtain ⟨c'', hc'', hL⟩ := (hc q).exists_image_liftedHorocycle hS isotopicB_refl
      (p := a.marking.symm ∘ Q) fun z => congrArg a.marking.symm (hγ z)
    have e := hc''.image_liftedHorocycle_eq hS (isFiniteAreaUniformization hS hQ) hc' (h q)
    rw [image_comp, image_comp, a.marking.symm.injective.image_injective.eq_iff, ← hL,
      image_image] at e
    simpa only [hγ, ← hH] using e

/-- A covering has coordinates at all cusps. -/
theorem exists_isCuspCoordinate (hP : IsHyperbolicCover a.metric P) (q : Puncture ι) :
    ∃ c, IsCuspCoordinate ι (a.marking.symm ∘ P) q c := by
  obtain ⟨Q, c, -, hQ, hc, -⟩ := a.isHorocycle q
  obtain ⟨γ, hγ⟩ := exists_eq_comp hS hQ hP
  obtain ⟨c', hc', -⟩ := hc.exists_image_liftedHorocycle hS isotopicB_refl
    (p := a.marking.symm ∘ P) fun z => congrArg a.marking.symm (hγ z)
  exact ⟨c', hc'⟩

/-- The homeomorphism `m` sends the point of one triple to that of another exactly when there is an
isometry that fits. -/
theorem map_eq_iff {m : S ≃ₜ S} {x y : DecoratedSpace ι} (hx : a.IsPoint x) (hy : b.IsPoint y) :
    DecoratedSpace.map m x = y ↔ ∃ f : a.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ b.carrier,
      Riemannian.IsIsometry a.metric b.metric f ∧
        (∀ q, f '' a.horocycle q = b.horocycle (DecoratedSpace.punctureMap ι m q)) ∧
          ((m.symm.trans a.marking).trans f.toHomeomorph).IsotopicB b.marking := by
  obtain ⟨P, hP⟩ := a.exists_isHyperbolicCover hS
  obtain ⟨⟨hp, e⟩, hH⟩ := hx P hP
  have hPs : Function.Surjective P := fun z => by
    obtain ⟨Δ, hΔ⟩ := hp.1
    obtain ⟨w, hw⟩ := hΔ.2.1.surjective (a.marking.symm z)
    exact ⟨w, a.marking.symm.injective hw⟩
  have hPl := isLocalDiffeomorph hS hP
  have hmx : (DecoratedSpace.map m x).forget = .mk _ (hp.homeomorph_comp m) :=
    congrArg (FiniteAreaSpace.map m) e
  -- a homeomorphism `k` isotopic to the identity over an isometry carries the horocycles of `x`
  have key : ∀ {k : S ≃ₜ S} {γ : ℍ ≃ᵢ ℍ} {Q : ℍ → b.carrier} (q : Puncture ι),
      k.IsotopicB (Homeomorph.refl S) → (∀ z, b.marking.symm (Q (γ z)) =
        k (m (a.marking.symm (P z)))) → ∃ c c', IsCuspCoordinate ι (a.marking.symm ∘ P) q c ∧
        IsCuspCoordinate ι (b.marking.symm ∘ Q) (DecoratedSpace.punctureMap ι m q) c' ∧
        ∀ h, Q '' liftedHorocycle c' h = (Q ∘ γ) '' liftedHorocycle c h := fun q hk hγ => by
    obtain ⟨c, hc⟩ := exists_isCuspCoordinate hS hP q
    obtain ⟨c', hc', hL⟩ := (DecoratedSpace.isCuspCoordinate_comp hS m
      hc).exists_image_liftedHorocycle hS hk (p := b.marking.symm ∘ _) hγ
    exact ⟨c, c', hc, hc', fun h => by rw [← hL, image_comp]⟩
  constructor
  · rintro rfl
    obtain ⟨Q, hQ⟩ := b.exists_isHyperbolicCover hS
    obtain ⟨⟨hq, e'⟩, hH'⟩ := hy Q hQ
    obtain ⟨k, γ, hk, hγ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hmx.symm.trans e')
    let F : a.carrier ≃ₜ b.carrier := ((a.marking.symm.trans m).trans k).trans b.marking
    have hF : F ∘ P = Q ∘ γ := funext fun z =>
      (congrArg b.marking (congrFun hγ z)).trans (b.marking.apply_symm_apply _)
    have hQγ := isHyperbolicCover_comp hS hQ γ
    have hl' := isLocalDiffeomorph hS hQγ
    rw [← hF] at hQγ hl'
    have hl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F := fun x => by
      obtain ⟨z, rfl⟩ := hPs x
      exact (hPl z).of_comp_right (hl' z)
    refine ⟨hl.diffeomorphOfBijective F.bijective, (isIsometry_iff_comp hPl hPs hP.2).2 hQγ.2,
      fun q => ?_, ?_⟩
    · obtain ⟨c, c', hc, hc', h⟩ := key q hk fun z => (congrFun hγ z).symm
      rw [hH q c hc, hH' _ c' hc', h, ← hF, image_comp, show (DecoratedSpace.map m
        x).horocycleLength (DecoratedSpace.punctureMap ι m q) = x.horocycleLength q from
          congrArg x.horocycleLength (DecoratedSpace.punctureMap_symm_apply hS m q)]
      rfl
    · have e : (k.trans b.marking).IsotopicB b.marking := hk.trans_homeomorph (.refl b.marking)
      have h : (m.symm.trans a.marking).trans F = k.trans b.marking :=
        Homeomorph.ext fun z => by simp [F]
      rw [← h] at e
      exact e
  · rintro ⟨f, hf, hfH, hfI⟩
    have hQ : IsHyperbolicCover b.metric (f ∘ P) :=
      ⟨f.contMDiff.comp hP.1, (isIsometry_iff_comp hPl hPs hP.2).1 hf⟩
    obtain ⟨⟨hq, e'⟩, hH'⟩ := hy _ hQ
    have hk := hfI.trans_homeomorph (.refl b.marking.symm)
    rw [Homeomorph.self_trans_symm] at hk
    have hγ : ∀ z, b.marking.symm ((f ∘ P) (IsometryEquiv.refl ℍ z)) =
        (((m.symm.trans a.marking).trans f.toHomeomorph).trans b.marking.symm)
          (m (a.marking.symm (P z))) := fun z => by
      simp [show (IsometryEquiv.refl ℍ) z = z from rfl]
    have h0 : FiniteAreaSpace.mk _ (hp.homeomorph_comp m) = .mk _ hq :=
      FiniteAreaSpace.mk_eq_mk_iff.2 ⟨_, .refl ℍ, hk, funext fun z => (hγ z).symm⟩
    refine DecoratedSpace.ext (hmx.trans (h0.trans e'.symm)) (funext fun q => ?_)
    obtain ⟨c, c', hc, hc', h⟩ := key (DecoratedSpace.punctureMap ι m.symm q) hk hγ
    have hq' : DecoratedSpace.punctureMap ι m (DecoratedSpace.punctureMap ι m.symm q) = q :=
      DecoratedSpace.punctureMap_symm_apply hS m.symm q
    rw [hq'] at hc'
    have h1 := hfH (DecoratedSpace.punctureMap ι m.symm q)
    rw [hq', hH' q c' hc', hH _ c hc, ← image_comp] at h1
    refine Subtype.ext (hc'.eq_of_image_liftedHorocycle_eq hS hq (y.horocycleLength q).2 ?_)
    rw [image_comp, image_comp _ (f ∘ P), h]
    exact congrArg (image b.marking.symm) h1

/-- Every point is the only point of some triple. -/
theorem exists_forall_isPoint_eq (x : DecoratedSpace ι) :
    ∃ a : MarkedDecoratedSurface ι, ∀ y, a.IsPoint y → y = x := by
  obtain ⟨⟨p, hp⟩, hx⟩ := Quot.exists_rep x.forget
  have hc : ∀ q : Puncture ι, ∃ c, IsCuspCoordinate ι p q c := fun q => by
    obtain ⟨Δ, hΔ⟩ := hp.1
    obtain ⟨D, hDm, hDs, hDf⟩ := hp.exists_measurableSet
    obtain ⟨c, hc⟩ := hΔ.exists_isCuspChart hS hDm hDs hDf q.2
    exact ⟨c, hc.isCuspCoordinate hΔ⟩
  choose c hc using hc
  obtain ⟨_, _, _, _, G, hO, hl, hG, hG', hv, hm⟩ :=
    isFiniteAreaUniformization_iff_exists_surface.1 hp
  refine ⟨⟨S, hO, G, hG, hG', hv, .refl S, fun q => p '' liftedHorocycle (c q)
    (x.horocycleLength q), fun q => ⟨p, c q, _, ⟨hl.contMDiff, hm⟩, hc q,
      (x.horocycleLength q).2, rfl⟩⟩, fun y hy => ?_⟩
  obtain ⟨⟨_, e⟩, h⟩ := hy p ⟨hl.contMDiff, hm⟩
  exact DecoratedSpace.ext (e.trans hx) (funext fun q => (Subtype.ext
    ((hc q).eq_of_image_liftedHorocycle_eq hS hp (y.horocycleLength q).2 (h q (c q) (hc q)))).symm)

end MarkedDecoratedSurface

/-- **Decorated Teichmüller space is the space of marked surfaces with horocycles.**  Each triple
`(X, φ, H)` has a point: its metric is that of `X`, carried to `S` by the marking, and its
horocycles have the lengths of those of `X`.  Every point comes from a triple.  Two triples give the
same point exactly when an isometry `f` from `X` to `X'` carries `H` to `H'` and `f ∘ φ` is isotopic
to `φ'`.  A homeomorphism `m` of `S` sends the point of `(X, φ, H)` to that of `(X, φ ∘ m⁻¹, H)`. -/
theorem DecoratedSpace.exists_surjective_of_marked (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ F : MarkedDecoratedSurface ι → DecoratedSpace ι, Function.Surjective F ∧
      (∀ a : MarkedDecoratedSurface ι, a.IsPoint (F a)) ∧
      (∀ a b, F a = F b ↔ ∃ f : a.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ b.carrier,
        Riemannian.IsIsometry a.metric b.metric f ∧ (∀ q, f '' a.horocycle q = b.horocycle q) ∧
          (a.marking.trans f.toHomeomorph).IsotopicB b.marking) ∧
      ∀ (m : S ≃ₜ S) (a b : MarkedDecoratedSurface ι), map m (F a) = F b ↔
        ∃ f : a.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ b.carrier, Riemannian.IsIsometry a.metric b.metric f ∧
          (∀ q, f '' a.horocycle q = b.horocycle (punctureMap ι m q)) ∧
            ((m.symm.trans a.marking).trans f.toHomeomorph).IsotopicB b.marking := by
  choose F hF using fun a : MarkedDecoratedSurface ι => a.exists_isPoint hS
  refine ⟨F, fun x => ?_, hF, fun a b => ?_, fun m a b =>
    MarkedDecoratedSurface.map_eq_iff hS (hF a) (hF b)⟩
  · obtain ⟨a, ha⟩ := MarkedDecoratedSurface.exists_forall_isPoint_eq hS x
    exact ⟨a, ha _ (hF a)⟩
  · have h := MarkedDecoratedSurface.map_eq_iff hS (m := .refl S) (hF a) (hF b)
    simp only [map_refl hS, punctureMap_refl hS] at h
    exact h

end Teichmuller
