/-
The sign of a rigid current by framings on functions on its surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndSection
import Canon.Lemmas.FloerApplications.Taubes.Gluing.FramedSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentComponents
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFramings

/-!
# The signs of rigid currents

The sign of a current is defined by framings of normal sections along its curves, followed by the
framings of the ends that the orientation data give. A rigid current consists of a curve and of
cylinders over closed orbits, with frames that are known in the tubes about the orbits. In these
frames the normal sections are functions on the union of the surfaces. So the sign compares framings
of operators on functions, followed by framings that belong to the tubes.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_transportSign`: **the signs** by such framings.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold Manifold3
open FurtherProofs.MonopoleKnot (DataPath)
open SeibergWitten.VortexLine Set
open SingularInstanton (Border TransportSign)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hP hα hn hJ R in
/-- **The end of a surface in a tube** in terms of the orientation data. -/
private theorem HasTubeEnd.label {X : Y → ℝ × Space →L[ℝ] ℝ × Space}
    {E : TangentBundle (𝓡 3) Y → Y} {C : NormalGraph α J X E} {i : ι} {m : ℕ} {θ a : ℝ} {u : ℝ → ℂ}
    {p : C.curve.Domain} (h : HasTubeEnd C (T i) (m * (T i).period) θ a u p) {x : ℝ} {b : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ b) (hbp : Periodic b (T i).period) (hb1 : ∀ t, ‖b t‖ = 1)
    (hx : d.start (T i).orbit = some (T i (x, 0))) (hT : d.period (T i).orbit = (T i).period)
    (hbd : ∀ t, modelDeriv (T i) (t, 0) (0, b t) = d.frame (T i).orbit (T i (t, 0))) :
    let c := m * (T i).period
    let ρ (t : ℝ) : ℂ := conj (b (c * (t + θ / c))) * u t
    (C.curve.IsEnd α p (C.side p) (T i).orbit m ∧ ∀ φ, IsReebFlow α φ → ∀ y ∈ d.start (T i).orbit,
      ∀ W ∈ 𝓝ˢ (diagonal Y), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((C.curve.map (C.curve.endPoint p (C.side p) (r, t))).2,
          φ (m * d.period (T i).orbit * (t + (θ / c + -(x / c)))) y) ∈ W) ∧
    Continuous ρ ∧ Periodic ρ 1 ∧ (∀ t, ‖ρ t‖ = 1) ∧ ∃ W : C.curve.Domain → ℂ,
      (∀ᶠ z in 𝓝[≠] p, C.frame z = complexLine α J (C.curve.map z).2 (normalPart α J C.curve z
        (0, d.frame (T i).orbit (C.curve.map z).2)) (W z)) ∧
      Tendsto (fun z => W z - ρ (endCoordinate C.curve p (C.side p) z).im) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨r, H, hH, -⟩ := R.exists_flow_zero i
  have hτ := (T i).period_pos
  have hr := (T i).range_core.symm
  have hE := h.isTubeEnd.isEnd hH hτ h.mem_punctures
  rw [← hr] at hE
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hE.1
  have hc : m * (T i).period ≠ 0 := (mul_pos hm hτ).ne'
  have hJT := structure_modelDeriv hP R i
  have hct (t : ℝ) : m * (T i).period * (t + θ / (m * (T i).period)) =
    m * (T i).period * t + θ := by field_simp
  obtain ⟨hu, hup, hu1⟩ := h.isTubeEnd.contDiff_frame hα hn hJ C.isFramedCurve hH hτ hJT
    h.mem_punctures
  obtain ⟨hψ, hψα, hψ1⟩ := d.isFrame _ hE.mem_reebOrbits
  obtain ⟨W, hW, hWu⟩ := h.isTubeEnd.exists_frame_eq hα hJ C.isFramedCurve.isCurve h.mem_punctures
    (hr ▸ hE) hJT hψ (fun y hy => ⟨hψα y, fun h0 => zero_ne_one
      ((ContinuousAlternatingMap.map_coord_zero _ 0 h0).symm.trans (hψ1 y (hr ▸ hy)))⟩) hψα hb1 hbd
  intro c ρ
  refine ⟨⟨hE, fun φ hφ y hy W hW => ?_⟩, ?_, fun t => ?_, fun t => ?_, W, hW, ?_⟩
  · obtain rfl : T i (x, 0) = y := Option.some_inj.1 (hx.symm.trans hy)
    filter_upwards [h.isTubeEnd.1 W hW] with r h1 t
    have h2 : φ (m * d.period (T i).orbit * (t + (θ / c + -(x / c)))) (T i (x, 0)) =
        T i (c * t + θ, 0) := by
      have hflow (t : ℝ) : φ t (T i (0, 0)) = T i (t, 0) := hH.flow_apply hα hφ t
      rw [← hflow x, ← flow_add hα hφ, hflow, hT]
      refine congrArg (fun s => T i (s, 0)) ?_
      simp only [c]
      field_simp
      ring
    rw [h2]
    exact h1 t
  · exact (continuous_conj.comp (hb.continuous.comp (by fun_prop))).mul hu.continuous
  · have h1 : c * (t + 1 + θ / c) = c * (t + θ / c) + m * (T i).period := by ring
    simp only [ρ]
    rw [h1, hup, hbp.nat_mul m]
  · simp only [ρ]
    rw [norm_mul, norm_conj, hb1, hu1, one_mul]
  · simpa only [ρ, c, hct] using hWu

include hP hα hn hJ R in
/-- The sign of a current whose components are given as graphs with ends in the tubes. -/
private theorem exists_framings_graphs {x : ι → ℝ} {b : ι → ℝ → ℂ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i) ∧ Periodic (b i) (T i).period ∧ (∀ t, ‖b i t‖ = 1) ∧
      d.start (T i).orbit = some (T i (x i, 0)) ∧ d.period (T i).orbit = (T i).period ∧
      ∀ t, modelDeriv (T i) (t, 0) (0, b i t) = d.frame (T i).orbit (T i (t, 0)))
    {p m : Set Y →₀ ℕ} (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
    {𝒞 : Set (ℝ × Y) →₀ ℕ} {a₀ : ℤ} (hs : HasCurrentSign d p m 𝒞 a₀)
    {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ}
    {G : Fin n → NormalGraph α J X E} (e : Fin n ≃ ↥𝒞.support)
    (he : ∀ j, (G j).curve.image = e j) (N : OrbitEnds G T) :
    let C := graphsCurve G
    let σ : C.Domain → ℤˣ := onSum (.refl _) fun j => (G j).side
    let l : C.Domain → ℤ := onSum (.refl _) fun j => (G j).turn
    let X : C.Domain → ℂ := onSum (.refl _) fun j => (G j).field
    let S : C.Domain → ℂ →L[ℝ] ℂ := onSum (.refl _) fun j => (G j).potential
    ∃ β γ : Border (C.Domain → ℂ) (C.Domain → ℂ),
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), IsBaseFraming C σ X S δ 0 β ∧ IsBaseFraming C σ X S δ 1 γ) ∧
      (∃ t ∈ surfaceSpace C σ, surfaceOperator C X S t = 0 ∧
        (∀ i, ∀ z ∈ (G i).curve.interior, complexLine α J ((G i).curve.map z).2 ((G i).frame z)
          (t ⟨i, z⟩) = normalPart α J (G i).curve z (1, 0)) ∧ β.m = 0 ∧ β.n = 1 ∧
            ∀ i, 0 < β.Q t i) ∧
      γ.IsComplexFraming (surfaceOperator C X fun z => complexPart (S z)) (fun f z => I * f z)
        (fun f z => I * f z) (surfaceSpace C σ) (surfaceSpace C σ) (surfaceForms C) ∧
      ∀ {m : ℤˣ → ℕ} {q : (s : ℤˣ) → Fin (m s) → C.Domain},
        (∀ s, Injective (q s) ∧ (∀ p, p ∈ range (q s) ↔ p ∈ C.punctures ∧ σ p = s) ∧
          ∀ j j', j ≤ j' →
            Precedes d.order (T (N.orbit (q s j))).orbit (T (N.orbit (q s j'))).orbit) →
        ∃ (f : (s : ℤˣ) → Fin (m s) → ℝ → Border (C.Domain → ℂ) (C.Domain → ℂ))
          (b' : ℤˣ → ℝ → C.Domain → ℝ),
          (∀ s j, IsNearEnd C (q s j) s (l (q s j)) atTop (fun t => (s : ℤ) * t) (f s j)
            (turnedBorder (N.phase (q s j) / N.period (q s j)) (N.twist (q s j))
              (turnedBorder (-(x (N.orbit (q s j)) / N.period (q s j)))
                (fun t => conj (b (N.orbit (q s j)) (N.period (q s j) * t)))
                  (d.framing (T (N.orbit (q s j))).orbit (N.cover (q s j)))))) ∧
          (∀ (s : ℤˣ) {K H r}, AreNecks σ l X (q s) K H r →
            AreSwitches C σ (fun p => switchValue (σ p)) (q s) H (switchValue (-s)) atTop
              (fun t _ => t) (b' s)) ∧
          ∀ a : ℤ, (∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator C X fun z =>
              partlyComplex ((1 - x) * b' (-1) t z + x * b' 1 t z) (S z)) (surfaceSpace C σ)
                (surfaceSpace C σ) (surfaceForms C) (chain β fun j => f (-1) j t)
                  (chain γ fun j => f 1 j t) a) → a ≠ 0 → a₀ = a := by
  obtain ⟨G, rfl⟩ : ∃ G' : ↥𝒞.support → NormalGraph α J X E, G = fun j => G' (e j) :=
    ⟨fun c => G (e.symm c), by simp⟩
  obtain ⟨O, K, θ, h, τ, hN⟩ := N
  obtain ⟨O, rfl⟩ := surjective_onSum (e := e) (u := fun c => (G c).curve) O
  obtain ⟨K, rfl⟩ := surjective_onSum (e := e) (u := fun c => (G c).curve) K
  obtain ⟨θ, rfl⟩ := surjective_onSum (e := e) (u := fun c => (G c).curve) θ
  obtain ⟨τ, rfl⟩ := surjective_onSum (e := e) (u := fun c => (G c).curve) τ
  have hE (k : ↥𝒞.support) (z) (hz : z ∈ (G k).curve.punctures) : ∃ a, HasTubeEnd (G k) (T (O k z))
      (K k z * (T (O k z)).period) (θ k z) a (τ k z) z := by
    obtain ⟨i, rfl⟩ := e.surjective k
    exact ⟨_, hN i z hz⟩
  choose a hE using hE
  let c (k : ↥𝒞.support) (z : (G k).curve.Domain) : ℝ := K k z * (T (O k z)).period
  let lab : EndLabels fun k => (G k).curve := fun k z => ((G k).side z, (T (O k z)).orbit, K k z,
    θ k z / c k z + -(x (O k z) / c k z))
  have key (k z hz) := (hE k z hz).label hP hα hn hJ R (hb _).1 (hb _).2.1 (hb _).2.2.1
    (hb _).2.2.2.1 (hb _).2.2.2.2.1 (hb _).2.2.2.2.2
  have hlab : lab.IsLabelling d := fun k z hz => (key k z hz).1
  have h1 := hs.exists_framings hα hn hJ hp hm hlab (fun k => by
    obtain ⟨i, rfl⟩ := e.surjective k
    exact he i) (fun k => (G k).isFramedCurve) (fun k z hz => (key k z hz).2) e
  simp only [turnedBorder_turnedBorder]
  exact h1

/-- A field along the curve that is the normal part of the translation. -/
private theorem _root_.EmbeddedContact.RigidCurrent.isTranslation
    {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ}
    {η : ℝ} {l : List ℝ} {p m : Set Y →₀ ℕ} (C : RigidCurrent d α' X E T B η l p m)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    {t : C.curve.Domain → ℂ} (ht : ∀ z ∈ C.curve.interior, complexLine α J (C.curve.map z).2
      (C.frame z) (t z) = normalPart α J C.curve z (1, 0)) : C.IsTranslation E 0 t := by
  obtain ⟨t₁, -, ht₁, -⟩ := C.translation_pos
  have hv := C.isFramedCurve
  have h1 (z) (hz : z ∈ C.curve.interior) : t z = t₁ z := by
    have hi := hv.injective_curveDeriv z hz
    have h0 : curveDeriv C.curve z 1 ≠ 0 := fun h => one_ne_zero (hi (h.trans (map_zero _).symm))
    have hh := hv.isCurve.2.2.2.2.2.1 z hz
    have hn := (hv.isTransverseFrame hα hJ).normalPart_ne_zero z ⟨hz, hi⟩
    rw [ht₁.eq_normalQuotient hα hJ hE hz, normalQuotient,
      ← normalPart_normalPart hα hJ hh h0 (1, 0), ← ht z hz, normalPart_complexLine hα hJ hh,
      ← quotientMap_apply, quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hn, mul_one]
  refine ⟨ht₁.1.congr h1, fun z hz => ?_⟩
  rw [h1 z hz]
  exact ht₁.2 z hz

/-- **The official signs** of the currents by framings on functions on their surfaces. -/
theorem exists_forall_transportSign (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v)) (hL : L < L₁)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) :
    ∃ g : ι → ℕ → Border CylinderField CylinderField,
    (∀ i m, IsEndCover α (T i).orbit m →
      let A := framedLoop (m * (T i).period) 0 1 fun t => R.flow i (0, t)
      (g i m).IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
          cylinderFields cylinderFields cylinderForms ∧ Even (g i m).m ∧
        (∀ j, ∃ D : ℝ, ∀ s t, D < |s| → (g i m).ψ j s t = 0) ∧
        (¬ IsHyperbolicOrbit α (T i).orbit → IsCanonicalFraming A (g i m))) ∧
    ∀ (k : Fin R.card) {n : ℕ}
      {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι},
      (∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
        (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q) →
      Injective i → (∀ j, j ∈ range i ↔ (R.current k).rest (T j).orbit ≠ 0) →
      let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
        Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
      let C := graphsCurve G'
      let σ : C.Domain → ℤˣ := onSum (.refl _) fun j => (G' j).side
      let l : C.Domain → ℤ := onSum (.refl _) fun j => (G' j).turn
      let X : C.Domain → ℂ := onSum (.refl _) fun j => (G' j).field
      let S : C.Domain → ℂ →L[ℝ] ℂ := onSum (.refl _) fun j => (G' j).potential
      ∀ N : OrbitEnds G' T,
      N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j) →
      N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1) →
      N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0) →
      N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1) →
      ∃ β γ : Border (C.Domain → ℂ) (C.Domain → ℂ),
        (∀ᶠ δ in 𝓝[>] (0 : ℝ), IsBaseFraming C σ X S δ 0 β ∧ IsBaseFraming C σ X S δ 1 γ) ∧
        (∃ t, (R.current k).IsTranslation R.addition 0 t ∧
          let t' : C.Domain → ℂ := onSum (.refl _) (Fin.cases t fun _ _ => 0)
          t' ∈ surfaceSpace C σ ∧ surfaceOperator C X S t' = 0 ∧ β.m = 0 ∧ β.n = 1 ∧
            ∀ i, 0 < β.Q t' i) ∧
        γ.IsComplexFraming (surfaceOperator C X fun z => complexPart (S z)) (fun f z => I * f z)
          (fun f z => I * f z) (surfaceSpace C σ) (surfaceSpace C σ) (surfaceForms C) ∧
        ∀ {m : ℤˣ → ℕ} {q : (s : ℤˣ) → Fin (m s) → C.Domain},
          (∀ s, Injective (q s) ∧ (∀ p, p ∈ range (q s) ↔ p ∈ C.punctures ∧ σ p = s) ∧
            ∀ j j', j ≤ j' →
              Precedes d.order (T (N.orbit (q s j))).orbit (T (N.orbit (q s j'))).orbit) →
          ∃ (f : (s : ℤˣ) → Fin (m s) → ℝ → Border (C.Domain → ℂ) (C.Domain → ℂ))
            (b : ℤˣ → ℝ → C.Domain → ℝ),
            (∀ s j, IsNearEnd C (q s j) s (l (q s j)) atTop (fun t => (s : ℤ) * t) (f s j)
              (turnedBorder (N.phase (q s j) / N.period (q s j)) (N.twist (q s j))
                (g (N.orbit (q s j)) (N.cover (q s j))))) ∧
            (∀ (s : ℤˣ) {K H r}, AreNecks σ l X (q s) K H r →
              AreSwitches C σ (fun p => switchValue (σ p)) (q s) H (switchValue (-s)) atTop
                (fun t _ => t) (b s)) ∧
            ∀ a : ℤ, (∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator C X fun z =>
                partlyComplex ((1 - x) * b (-1) t z + x * b 1 t z) (S z)) (surfaceSpace C σ)
                  (surfaceSpace C σ) (surfaceForms C) (chain β fun j => f (-1) j t)
                    (chain γ fun j => f 1 j t) a) → a ≠ 0 → (R.current k).sign = a := by
  choose x b h1 h2 h3 h4 h5 h6 h7 using exists_tubeFramings hP hα hn hJ.1 R
  refine ⟨fun i m => turnedBorder (-(x i / (m * (T i).period)))
    (fun t => conj (b i (m * (T i).period * t))) (d.framing (T i).orbit m),
    fun i m hm => (h7 i m hm).2, ?_⟩
  intro k n G i hG hi hi' G' C σ l X S N _ _ _ _
  obtain ⟨e, he0, he⟩ := exists_equiv_support hP hα hn hJ.1 hL R k hi hi'
  have he' (j) : (G' j).curve.image = e j := by
    refine Fin.cases he0.symm (fun j => ?_) j
    obtain ⟨p, q, h⟩ := hG j
    exact (h.curve_image_eq R.isLocalAddition).trans (he j).symm
  obtain ⟨β, γ, h8, ⟨t, ht, ht0, htX, hβ⟩, h9, h10⟩ := exists_framings_graphs hP hα hn hJ.1 R
    (fun i => ⟨h1 i, h2 i, h3 i, h4 i, h5 i, h6 i⟩) (R.upper k).1.2.1 (R.lower k).1.2.1
    (R.current k).hasCurrentSign e he' N
  refine ⟨β, γ, h8, ⟨fun z => t ⟨0, z⟩, (R.current k).isTranslation hα hJ.1 R.isLocalAddition
    (htX 0), ?_⟩, h9, h10⟩
  have h11 (j : Fin n) (z) : t ⟨j.succ, z⟩ = 0 := by
    by_cases hz : z ∈ (G j).curve.interior
    · obtain ⟨p, q, h⟩ := hG j
      have hv := (G j).isFramedCurve
      have h12 : IsOrbitCylinder α (G j).curve := ⟨_, ⟨_, _, hP.isReebOrbit _,
        LinearTube.range_core _⟩, h.curve_image_eq R.isLocalAddition⟩
      have h13 : complexLine α J ((G j).curve.map z).2 ((G j).frame z) (t ⟨j.succ, z⟩) = 0 :=
        (htX j.succ z hz).trans
          (h12.normalPart_eq_zero hα hn hJ.1 hv.isCurve hv.injective_curveDeriv hz)
      have h14 := quotientMap_complexLine hα hJ.1 ((G j).curve.map z).2 ((G j).frame z)
        ((G j).frame z) (t ⟨j.succ, z⟩)
      rwa [h13, map_zero, quotientMap_self hα hJ.1 _ (hv.ne_zero z hz), mul_one, eq_comm] at h14
    · exact ht.1 _ (toSum_mem_punctures.2 (not_not.1 hz))
  have h12 : onSum (.refl _) (fun j => Fin.cases (motive := fun j => (G' j).curve.Domain → ℂ)
      (fun z => t ⟨0, z⟩) (fun _ _ => 0) j) = t := by
    funext ⟨j, z⟩
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact (h11 j z).symm
  exact (congrArg (fun t => t ∈ surfaceSpace C σ ∧ surfaceOperator C X S t = 0 ∧ β.m = 0 ∧
    β.n = 1 ∧ ∀ i, 0 < β.Q t i) h12).mpr ⟨ht, ht0, hβ⟩

end SeibergWitten.VortexSurface
