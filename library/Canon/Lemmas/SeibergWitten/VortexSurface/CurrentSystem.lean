/-
The official sign of a rigid current in terms of its linearised equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndMultiplicities
import Canon.Lemmas.FloerApplications.Taubes.Systems.KernelTransport
import Canon.Lemmas.FloerApplications.Taubes.Systems.PartSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialSign
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitPotential

/-!
# The sign of a rigid current by its linearised equation

The sign of a rigid current is given by the coherent sign of the linearised equation on its curve
and on the cylinders over its orbits of multiplicity one, with one further equation, which is not
zero on the translation of the curve, and by the signs of the framings at the ends.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_sign_eq`
-/

open Complex EmbeddedContact FarFloer.Taubes Function Manifold3 MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction)
open FurtherProofs.MonopoleKnot (DataPath)
open SeibergWitten.VortexLine
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

/-- The points of a finite set in the order of their values. -/
private theorem exists_strictMono {D O : Type*} [LinearOrder O] (S : Finset D) {f : D → O}
    (h : InjOn f S) : ∃ (m : ℕ) (q : Fin m → D), StrictMono (fun j => f (q j)) ∧
      ∀ p, p ∈ range q ↔ p ∈ S := by
  classical
  have h1 (j : Fin (S.image f).card) : ∃ p ∈ S, f p = (S.image f).orderEmbOfFin rfl j :=
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ rfl j)
  choose q hq hqf using h1
  refine ⟨_, q, fun i j hij => ?_, fun p => ⟨?_, fun hp => ?_⟩⟩
  · simpa only [hqf] using ((S.image f).orderEmbOfFin rfl).strictMono hij
  · rintro ⟨j, rfl⟩
    exact hq j
  · obtain ⟨j, hj⟩ : f p ∈ range ((S.image f).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f hp)
    exact ⟨j, h (hq j) hp ((hqf j).trans hj)⟩

/-- Framings of the equations at an end, in the frame of the end. -/
private theorem isFraming_turned {c : ℝ} (hc : c ≠ 0) (θ : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1) {A : ℝ → ℂ →L[ℝ] ℂ}
    {g : Border CylinderField CylinderField} (hg : g.IsFraming (cylinderOperator (switchedPotential
      (framedLoop c 0 1 A) fun t => complexPart (framedLoop c 0 1 A t)))
        cylinderFields cylinderFields cylinderForms) :
    (turnedBorder (θ / c) u g).IsFraming (cylinderOperator (switchedPotential (framedLoop c θ u A)
      fun t => complexPart (framedLoop c θ u A t)))
        cylinderFields cylinderFields cylinderForms := by
  have h2 : framedLoop 1 (θ / c) u (framedLoop c 0 1 A) = framedLoop c θ u A := by
    refine (framedLoop_framedLoop (u' := 1) _ _ _ (hu.differentiable (by simp))
      (differentiable_const (1 : ℂ)) (fun _ => norm_one) _).trans ?_
    simp only [Pi.one_apply, one_mul, add_zero, mul_div_cancel₀ _ hc]
  have h3 : framedLoop 1 (θ / c) u (fun t => complexPart (framedLoop c 0 1 A t)) =
      fun t => complexPart (framedLoop c θ u A t) := by
    rw [← h2]
    exact funext fun t => (complexPart_framedLoop ..).symm
  have h4 := isFraming_turnedBorder hu hp h1 (θ / c) hg
  rwa [h2, h3] at h4

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsRegularStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
  (hL : L < L₁)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)

section First

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {n : ℕ}
  (G : Fin (n + 1) → NormalGraph α J X E)

/-- Functions on the first of finitely many surfaces. -/
private theorem integral_first {w : (G 0).curve.Domain → ℂ} (hw : Continuous w)
    (hws : tsupport w ⊆ (G 0).curve.interior) (t : (G 0).curve.Domain → ℂ) :
    let μ := (surfaceMetric (isSurfaceField_graphs G)).volume
    let f (g : (G 0).curve.Domain → ℂ) : (graphsCurve G).Domain → ℂ :=
      onSum (.refl _) (Fin.cases g fun _ _ => 0)
    MemLp (fun z : surface (graphsCurve G) => f w z) 2 μ ∧
      ∫ z : surface (graphsCurve G), ⟪f w z, f t z⟫ ∂μ = ∫ z : surface (G 0).curve, ⟪w z, t z⟫
        ∂(surfaceMetric (G 0).isFramedCurve.isSurfaceField).volume := by
  intro μ f
  have h : IsSubsurface (G 0).curve (graphsCurve G) (toSum (.refl _) (fun k => (G k).curve) 0) :=
    ⟨isOpenEmbedding_toSum, fun _ => toSum_mem_punctures,
      chartAt_toSum (e := .refl _) (u := fun k => (G k).curve) (k := 0)⟩
  have h0 (g : (G 0).curve.Domain → ℂ) (z : (graphsCurve G).Domain)
      (hz : z ∉ range (toSum (.refl _) (fun k => (G k).curve) 0)) : f g z = 0 := by
    obtain ⟨j, z⟩ := z
    induction j using Fin.cases with
    | zero => exact (hz ⟨z, rfl⟩).elim
    | succ j => rfl
  exact ⟨(h.memLp_iff (isSurfaceField_graphs G) (G 0).isFramedCurve.isSurfaceField (f := f w)
      fun z _ => h0 w z).1 (memLp_of_tsupport_subset _ hw hws 2),
    (h.integral_eq (isSurfaceField_graphs G) (G 0).isFramedCurve.isSurfaceField
      (f := fun z => ⟪f w z, f t z⟫) fun z _ hz => by rw [h0 w z hz, inner_zero_left]).symm⟩

end First

include hα hJ in
/-- The integrals of the translations of a current. -/
private theorem integral_translation {k : Fin R.card} {t t' : (R.current k).curve.Domain → ℂ}
    (ht : (R.current k).IsTranslation R.addition 0 t)
    (ht' : (R.current k).IsTranslation R.addition 0 t') :
    let I (t : (R.current k).curve.Domain → ℂ) : ℝ :=
      ∫ z : surface (R.current k).curve, ((R.current k).weight z * t z).re
        ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume
    I t = I t' ∧ I t ≠ 0 := by
  intro I
  have h {t t' : (R.current k).curve.Domain → ℂ} (ht : (R.current k).IsTranslation R.addition 0 t)
      (ht' : (R.current k).IsTranslation R.addition 0 t') : I t = I t' :=
    integral_congr_ae (.of_forall fun z => by
      simp only [ht.eq_normalQuotient hα hJ.1 R.isLocalAddition z.2,
        ht'.eq_normalQuotient hα hJ.1 R.isLocalAddition z.2])
  obtain ⟨t₁, _, h₁, -, h1⟩ := (R.current k).translation_pos
  exact ⟨h ht ht', h ht h₁ ▸ left_ne_zero_of_mul h1.ne'⟩

include hP hα hn hJ hX in
/-- The limits of the linearised equation. -/
private theorem limit_eq {k : Fin R.card} {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
      (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
    ∀ N : OrbitEnds G' T, N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j) →
      N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1) →
      N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0) →
      N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1) →
      ∀ p ∈ (graphsCurve G').punctures, IsEndCover α (T (N.orbit p)).orbit (N.cover p) ∧
        (ContDiff ℝ ∞ (N.twist p) ∧ Periodic (N.twist p) 1 ∧ ∀ t, ‖N.twist p t‖ = 1) ∧
        onSum (.refl _) (fun j => (G' j).limit) p = N.limit p fun i t => R.flow i (0, t) := by
  intro G' N h₁ h₂ h₃ h₄ p hp
  simp only [OrbitEnds.limit, OrbitEnds.period, h₁, h₂, h₃, h₄]
  obtain ⟨j, z⟩ := p
  have hz := toSum_mem_punctures.1 hp
  induction j using Fin.cases with
  | zero =>
    exact ⟨(R.current k).isEndCover hα (R.upper k).1.2.1 (R.lower k).1.2.1 hz,
      (R.current k).twist_spec z hz, (R.current k).limit_eq z hz⟩
  | succ j =>
    obtain ⟨p, q, h7⟩ := hG j
    refine ⟨⟨one_pos, fun _ => rfl⟩, ⟨contDiff_const, fun _ => rfl, fun _ => norm_one⟩,
      (h7.limit_eq hP hα hn hJ.isCompatibleStructure R hz).trans ?_⟩
    exact congrArg (framedLoop · 0 1 _)
      (show (T (i j)).period = (1 : ℕ) * (T (i j)).period by rw [Nat.cast_one, one_mul])

include hP hα hn hJ hX hL hσ

/-- **The official sign of a rigid current** is the coherent sign of its linearised equation, with
one further equation, times the signs of the framings at the ends. -/
theorem exists_forall_sign_eq : ∃ g : ι → ℕ → Border CylinderField CylinderField,
    (∀ i m, IsEndCover α (T i).orbit m →
      let A := framedLoop (m * (T i).period) 0 1 fun t => R.flow i (0, t)
      (g i m).IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
          cylinderFields cylinderFields cylinderForms ∧ Even (g i m).m ∧
        (¬ IsHyperbolicOrbit α (T i).orbit → IsCanonicalFraming A (g i m))) ∧
    ∀ (k : Fin R.card) {n : ℕ}
      {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι},
      (∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
        (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q) →
      Injective i → (∀ j, j ∈ range i ↔ (R.current k).rest (T j).orbit ≠ 0) →
      let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
        Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
      let C := graphsCurve G'
      ∀ N : OrbitEnds G' T,
      N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j) →
      N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1) →
      N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0) →
      N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1) →
      ∀ {O : Type} [LinearOrder O] {rk : C.Domain → O} {ν},
      AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G') rk ν →
      InjOn rk C.punctures → (∀ p ∈ C.punctures, ∀ q ∈ C.punctures, rk p ≤ rk q →
        Precedes d.order (T (N.orbit p)).orbit (T (N.orbit q)).orbit) →
      ∀ {δ : ℝ}, 0 < δ → ∀ {E : C.Domain → ℝ → ℤ}, (∀ p ∈ C.punctures, AreSlowSigns σ₀ (Icc 0 δ)
        (fun x t => N.limit p (fun i t => R.flow i (0, t)) t - x • .id ℝ ℂ) (E p)) →
      ∀ t, (R.current k).IsTranslation R.addition 0 t →
      let S : SurfaceSystem C :=
        ⟨fun z => -(onSum (.refl _) (fun j => (G' j).potential) z).comp (.fst ℝ ℂ (ℂ × ℂ)),
          onSum (.refl _) fun j => (G' j).limit, 0, 1, Fin.elim0, fun _ => onSum (.refl _)
            (Fin.cases (fun z => conj ((R.current k).weight z)) fun _ _ => 0)⟩
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : C.Domain → ℤ, (∀ p ∈ C.punctures,
        HasEndSign σ₀ r (N.limit p fun i t => R.flow i (0, t)) (turnedBorder
          (N.phase p / N.period p) (N.twist p) (g (N.orbit p) (N.cover p))) (s p)) →
        (R.current k).sign = SignType.sign (∫ z : surface (R.current k).curve,
          ((R.current k).weight z * t z).re
            ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume) *
              (ν S * ∏ p ∈ C.punctures, E p 0 * E p r * s p) := by
  obtain ⟨g, hg, h⟩ := exists_forall_transportSign hP hα hn hJ hX hL R
  refine ⟨g, fun i m hm => ⟨(hg i m hm).1, (hg i m hm).2.1, (hg i m hm).2.2.2⟩, ?_⟩
  intro k n G i hG hi hi' G' C N hN₁ hN₂ hN₃ hN₄ O _ rk ν hν hrk hrk' δ hδ E hE t ht S
  obtain ⟨β, γ, hβγ, ⟨t₀, ht₀, h1, h2, h3, h4, h5⟩, hγ, h6⟩ := h k hG hi hi' N hN₁ hN₂ hN₃ hN₄
  have hend := limit_eq hP hα hn hJ hX R hG N hN₁ hN₂ hN₃ hN₄
  have hT := IsSurfacePotential.sum (e := .refl (Fin (n + 1))) fun j =>
    (G' j).isFramedCurve.isSurfacePotential
  choose m q hq using fun s : ℤˣ => exists_strictMono (C.punctures.filter fun p =>
    (onSum (.refl _) fun j => (G' j).side) p = s)
      (hrk.mono (Finset.coe_subset.2 (Finset.filter_subset ..)))
  have hq' (s : ℤˣ) (p : C.Domain) : p ∈ range (q s) ↔
      p ∈ C.punctures ∧ (onSum (.refl _) fun j => (G' j).side) p = s :=
    ((hq s).2 p).trans Finset.mem_filter
  have hqp (s : ℤˣ) (j : Fin (m s)) : q s j ∈ C.punctures := ((hq' s _).1 (mem_range_self j)).1
  obtain ⟨f, b, hf, hb, ha⟩ := h6 (q := q) fun s => ⟨.of_comp (f := rk) (hq s).1.injective, hq' s,
    fun j j' hj => hrk' _ (hqp s j) _ (hqp s j') ((hq s).1.monotone hj)⟩
  obtain ⟨hw, hwt⟩ := integral_first G' (w := fun z => conj ((R.current k).weight z))
    (continuous_conj.comp (R.current k).continuous_weight)
    ((tsupport_comp_subset (map_zero _) _).trans (R.current k).tsupport_subset) t₀
  obtain ⟨hI, hI0⟩ := integral_translation hα hJ R ht ht₀
  have hI' := hwt.trans ((integral_congr_ae (.of_forall fun z : surface (R.current k).curve => show
    ⟪conj ((R.current k).weight z), t₀ z⟫ = ((R.current k).weight z * t₀ z).re by
      rw [Complex.inner, conj_conj, mul_comm])).trans hI.symm)
  let g' (p : C.Domain) : Border CylinderField CylinderField :=
    turnedBorder (N.phase p / N.period p) (N.twist p) (g (N.orbit p) (N.cover p))
  have hlim (p : C.Domain) (hp : p ∈ C.punctures) :
      S.limit p = N.limit p fun i t => R.flow i (0, t) := (hend p hp).2.2
  have hg' (p : C.Domain) (hp : p ∈ C.punctures) : (g' p).IsFraming (cylinderOperator
      (switchedPotential (S.limit p) fun t => complexPart (S.limit p t))) cylinderFields
        cylinderFields cylinderForms ∧ Even (g' p).m ∧
          ∀ j, ∃ D : ℝ, ∀ s t, D < |s| → (g' p).ψ j s t = 0 := by
    obtain ⟨hm, ⟨hu, hu1, hun⟩, -⟩ := hend p hp
    obtain ⟨h7, h8, h9, -⟩ := hg _ _ hm
    refine ⟨?_, h8, fun j => ?_⟩
    · rw [hlim p hp]
      exact isFraming_turned (mul_pos (Nat.cast_pos.2 hm.1) (T (N.orbit p)).period_pos).ne' _ hu hu1
        hun h7
    · obtain ⟨D, hD⟩ := h9 j
      exact ⟨D, fun s t hs => mul_eq_zero_of_right _ (hD _ _ hs)⟩
  have hE' (p : C.Domain) (hp : p ∈ C.punctures) :
      AreSlowSigns σ₀ (Icc 0 δ) (fun x t => S.limit p t - x • .id ℝ ℂ) (E p) := by
    rw [hlim p hp]
    exact hE p hp
  filter_upwards [hν.eventually_transportSign_of_kernel hσ hT (fun s => ⟨(hq s).1, hq' s⟩) hβγ h1 h2
    ⟨h3, h4⟩ h5 hγ (g := g') hg' hf hb hδ hE' hw (hI'.trans_ne hI0)] with r hr s hs
  obtain ⟨ha0, hTS⟩ := hr s fun p hp => (show HasEndSign σ₀ r (S.limit p) _ _ by
    rw [hlim p hp]
    exact hs p hp)
  exact (ha _ hTS ha0).trans (congrArg (fun a : ℝ => (SignType.sign a : ℤ) * _) hI')

end SeibergWitten.VortexSurface
