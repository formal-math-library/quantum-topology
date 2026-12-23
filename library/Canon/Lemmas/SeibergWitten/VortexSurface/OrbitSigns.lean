/-
The signs of the hyperbolic orbits in the signs of rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndMultiplicities
import Canon.Lemmas.FloerApplications.Taubes.Systems.SignProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSigns

/-!
# Signs of the hyperbolic orbits

The official sign of a rigid current is given by framings at the ends of its curve. We compare it
with the sign of the linearised equation of the new curve. This equation is complex linear at the
elliptic orbits, and at the other ends we attach systems that make it so. Then the signs agree up to
signs of the hyperbolic orbits, which do not depend on the current.

## Main result

* `SeibergWitten.VortexSurface.exists_orbitSigns`
-/

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter
open Function Manifold Manifold3 MeasureTheory Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot (BorderFunction)
open FurtherProofs.MonopoleKnot (DataPath)
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

/-- Among finitely many values one is taken frequently. -/
private theorem exists_frequently_forall {X ι β : Type*} [Finite ι] [Finite β] {l : Filter X}
    [l.NeBot] {p : X → ι → β → Prop} (h : ∀ i, ∀ᶠ x in l, ∃ b, p x i b) :
    ∃ b : ι → β, ∃ᶠ x in l, ∀ i, p x i (b i) := by
  by_contra! h1
  obtain ⟨x, h2, h3⟩ := ((eventually_all.2 h).and (eventually_all.2 h1)).exists
  choose b hb using h2
  obtain ⟨i, hi⟩ := h3 b
  exact hi (hb i)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {d : FarFloer.Taubes.OrientationData α J} {X : Y → ℝ × Space →L[ℝ] ℝ × Space}

/-- Products over the punctures of all surfaces. -/
private theorem prod_punctures_cons {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ}
    (G : Fin (n + 1) → NormalGraph α J X E) {M : Type*} [CommMonoid M]
    (f : (graphsCurve G).Domain → M) :
    ∏ p ∈ (graphsCurve G).punctures, f p = (∏ p ∈ (G 0).curve.punctures, f ⟨0, p⟩) *
      ∏ j : Fin n, ∏ p ∈ (G j.succ).curve.punctures, f ⟨j.succ, p⟩ :=
  (Finset.prod_sigma _ _ f).trans (Fin.prod_univ_succ _)

section Current

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : ι → LinearTube e}

/-- The translation of the new curve of a current is unique. -/
theorem _root_.EmbeddedContact.RigidCurrent.eqOn_of_isTranslation {E : TangentBundle (𝓡 3) Y → Y}
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set Y →₀ ℕ}
    (C : RigidCurrent d α' X E T B η l p m) {t t' : C.curve.Domain → ℂ}
    (h : C.IsTranslation E C.function t) (h' : C.IsTranslation E C.function t') :
    EqOn t t' C.curve.interior := fun z hz => by
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨r, hr, hfr⟩ := C.isRigidGraph.exists_lt
  have h1 := (hbox j).isInvertible_normalDeriv hζ (w := C.function z)
    (((norm_fst_le (fieldJet C.field C.function z)).trans (hfr z hz)).trans_lt hr)
  rw [hζz] at h1
  obtain ⟨a, ha⟩ := h.2 z hz
  obtain ⟨a', ha'⟩ := h'.2 z hz
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (h1.injective (ha.trans ha'.symm))
  simpa using h2

/-- The integrals of the translations of both curves against the weight have the same sign. -/
theorem _root_.EmbeddedContact.RigidCurrent.exists_sign_eq {E : TangentBundle (𝓡 3) Y → Y}
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set Y →₀ ℕ}
    (C : RigidCurrent d α' X E T B η l p m) {t : C.curve.Domain → ℂ}
    (h : C.IsTranslation E C.function t) : ∃ t₀, C.IsTranslation E 0 t₀ ∧
      SignType.sign (∫ z : surface C.curve, (C.weight z * t z).re
        ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume) =
      SignType.sign (∫ z : surface C.curve, (C.weight z * t₀ z).re
        ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume) := by
  obtain ⟨t₀, t₁, h0, h1, h2⟩ := C.translation_pos
  refine ⟨t₀, h0, ?_⟩
  rw [integral_congr_ae (g := fun z : surface C.curve => (C.weight z * t₁ z).re)
    (.of_forall fun z => by simp only [C.eqOn_of_isTranslation h h1 z.2])]
  rcases mul_pos_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [sign_pos h3, sign_pos h4]
  · rw [sign_neg h3, sign_neg h4]

open Classical in
/-- At a hyperbolic orbit the ends of rigid currents have multiplicity one. -/
theorem isEndCover_current [T2Space Y] (hα : IsContactForm o α) (R : RigidCurrents d Γ L α' X T)
    {k : Fin R.card} {p : (R.current k).curve.Domain} (hp : p ∈ (R.current k).curve.punctures) :
    IsEndCover α (T ((R.current k).orbit p)).orbit ((R.current k).cover p) := by
  have h1 := ((R.current k).isEnd p hp).1
  refine ⟨h1, fun hh => le_antisymm ?_ h1⟩
  have h2 := (R.current k).sum_cover_add_rest hα (T ((R.current k).orbit p)).orbit
    ((R.current k).side p)
  have h3 : (if (R.current k).side p = 1 then (R.upper k).1.1 else (R.lower k).1.1)
      (T ((R.current k).orbit p)).orbit ≤ 1 := by
    split
    · exact (R.upper k).1.2.1.2 _ hh
    · exact (R.lower k).1.2.1.2 _ hh
  refine le_trans ?_ (h2.trans_le h3)
  exact (Finset.single_le_sum (f := (R.current k).cover) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨hp, rfl, rfl⟩)).trans (Nat.le_add_right _ _)

end Current

variable [CompactSpace Y] [T2Space Y] {P : DataPath Y} {T : ι → LinearTube (P.frame 0)}

section Orbit

variable {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}

variable (R) in
/-- The linear equations along the orbit `i`, in the frame of its tube, on the way from `J` to `X`.
-/
private def orbitPath (i : ι) (x : ℝ) : ℝ → ℂ →L[ℝ] ℂ :=
  polygonPath ((0 :: R.steps.reverse ++ [1]).map fun s =>
    framedLoop (T i).period 0 1 fun t => R.flow i (s, t)) x

private theorem orbitPath_zero (i : ι) :
    orbitPath R i 0 = framedLoop (T i).period 0 1 fun t => R.flow i (0, t) :=
  polygonPath_of_nonpos _ _ le_rfl

private theorem orbitPath_last (i : ι) : orbitPath R i (R.steps.length + 1) =
    framedLoop (T i).period 0 1 fun t => R.flow i (1, t) :=
  (polygonPath_of_le (by simp) (by simp)).trans (by simp)

private theorem isSymmetricLoop_framedLoop (i : ι) (s : ℝ) :
    IsSymmetricLoop (framedLoop (T i).period 0 1 fun t => R.flow i (s, t)) := by
  have h := isNondegeneratePotential_framedLoop (T i).period_pos (R.isNondegenerateLoop i s)
    one_pos 0 (u := 1) contDiff_const (fun _ => rfl) (by simp)
  rw [Nat.cast_one, one_mul] at h
  exact h.1

private theorem continuous_orbitPath (i : ι) :
    Continuous fun q : ℝ × ℝ => orbitPath R i q.1 q.2 := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  refine continuousOn_polygonPath fun f hf => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hf
  exact (isSymmetricLoop_framedLoop i s).contDiff.continuous.continuousOn

private theorem limitPath_eq_orbitPath {k : Fin R.card} {p : (R.current k).curve.Domain}
    (hp : p ∈ (R.current k).curve.punctures) (hc : (R.current k).cover p = 1) (x : ℝ) :
    let C := R.current k
    limitPath R k p x = framedLoop 1 (C.phase p / (T (C.orbit p)).period) (C.twist p)
      (orbitPath R (C.orbit p) x) := by
  have h1 := ((R.current k).twist_spec p hp).1.differentiable (by simp)
  have h2 (θ : ℝ) (u : ℝ → ℂ) (A B : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) :
      framedLoop 1 θ u (AffineMap.lineMap A B t) =
        AffineMap.lineMap (framedLoop 1 θ u A) (framedLoop 1 θ u B) t := by
    refine funext fun t' => ContinuousLinearMap.ext fun z => ?_
    simp only [AffineMap.lineMap_apply_module, framedLoop_apply, Pi.add_apply, Pi.smul_apply,
      add_apply, smul_apply, real_smul]
    push_cast
    ring
  intro C
  refine (limitPath_eq x).trans (Eq.trans ?_ (apply_polygonPath (h2 _ _) (by simp) x).symm)
  rw [List.map_map]
  refine congrArg (fun l : List (ℝ → ℂ →L[ℝ] ℂ) => polygonPath l x)
    (List.map_congr_left fun s _ => ?_)
  rw [hc, Nat.cast_one, one_mul]
  exact framedLoop_eq (T _).period_pos.ne' _ h1 _

end Orbit

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)

section Ends

variable (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (hJ : IsRegularStructure α J)
  (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v)) (k : Fin R.card)
  {p : (R.current k).curve.Domain} (hp : p ∈ (R.current k).curve.punctures)

include hσ hP hα hn hJ hX hp

/-- **The signs at an elliptic end** cancel. -/
theorem eventually_mul_eq_one (hs : (T ((R.current k).orbit p)).shear = 0)
    {g : Border CylinderField CylinderField} (hg : IsCanonicalFraming (limitPath R k p 0) g)
    {δ : ℝ} (hδ : 0 < δ) {E F : ℝ → ℤ}
    (hE : AreSlowSigns σ₀ (Icc 0 δ) (fun x t => limitPath R k p 0 t - x • .id ℝ ℂ) E)
    (hF : AreSlowSigns σ₀ (Icc 0 (R.steps.length + 1 : ℝ)) (limitPath R k p) F) :
    ∀ᶠ r in 𝓝[>] 0, ∀ s, HasEndSign σ₀ r (limitPath R k p 0) g s →
      E 0 * E r * s * (F 0 * F (R.steps.length + 1)) = 1 := by
  have hN : (0 : ℝ) ≤ R.steps.length + 1 := by positivity
  have h1 : 0 < min δ R.width := lt_min hδ R.width_pos
  have h2 := hσ.mul_eq_of_isCanonicalFraming (δ := min δ R.width) hg h1 hN (continuous_limitPath hp)
    rfl (fun t z => ?_) (fun x hx y _ => ?_) (hE.mono (Icc_subset_Icc_right
      (min_le_left _ _))) hF
  · filter_upwards [h2] with r hr s hs
    rw [hr s hs]
    have h3 := hF.1 0 (left_mem_Icc.2 hN)
    have h4 := hF.1 _ (right_mem_Icc.2 hN)
    linear_combination F (R.steps.length + 1) * F (R.steps.length + 1) * h3 + h4
  · rw [limitPath_last]
    simp only [framedLoop_apply, R.flow_one, hs, Pi.zero_apply]
    ring
  · obtain ⟨h3, h4⟩ := hasCylinderBound_limitPath hP hα hn hJ hX k hp y
    have h5 := isSymmetricLoop_sub_smul h3 x
    refine ⟨h3, (h4.of_norm_sub_le h3.contDiff.continuous h5.contDiff.continuous
      fun t _ => ?_).isNondegeneratePotential (by linarith [R.width_pos]) h5.contDiff⟩
    rw [sub_sub_cancel]
    refine (ContinuousLinearMap.opNorm_smul_le x _).trans ?_
    rw [ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hx.1]
    exact (hx.2.trans (min_le_right _ _)).trans_eq (by ring)

end Ends

variable (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsRegularStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
  (hL : L < L₁) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hP hα hn hJ hX hL hσ

open Classical in
/-- **The signs of the hyperbolic orbits.** -/
theorem exists_orbitSigns [Finite ι] {δ : ℝ} {f : ι → ValueBorder (ℝ × ℝ)}
    (hf : ∀ i, (T i).shear ≠ 0 → (f i).IsTest ∧ (turningSystem (T i).period δ 1
      (framedLoop (T i).period 0 1 fun t => R.flow i (1, t)) (f i)).IsRegular) :
    ∃ ζ : ι → ℤˣ, ∀ (k : Fin R.card) {n : ℕ}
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
      ∀ t, (R.current k).IsTranslation R.addition (R.current k).function t →
      let A p := N.limit p fun i t => R.flow i (1, t)
      let S : SurfaceSystem C := ⟨graphsTerm G' δ 0, A, 0, 1, Fin.elim0, fun _ => onSum (.refl _)
        (Fin.cases (fun z => conj ((R.current k).weight z)) fun _ _ => 0)⟩
      let s : ℤ := SignType.sign (∫ z : surface (R.current k).curve,
        ((R.current k).weight z * t z).re
          ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume)
      s * ν S * ∏ p ∈ C.punctures with (T (N.orbit p)).shear ≠ 0,
          (turningSystem (N.period p) δ 1 (A p) (N.border p f)).signBy σ₀ =
        (R.current k).sign * ∏ p ∈ C.punctures with (T (N.orbit p)).shear ≠ 0, ζ (N.orbit p) := by
  obtain ⟨g, hg, hsign⟩ := exists_forall_sign_eq hP hα hn hJ hX hL R hσ
  have hN : (0 : ℝ) ≤ R.steps.length + 1 := by positivity
  let I := {i : ι // (T i).shear ≠ 0 ∧ ∀ y ∈ Icc (0 : ℝ) (R.steps.length + 1),
    IsSymmetricLoop (orbitPath R i y) ∧ IsNondegeneratePotential (orbitPath R i y)}
  obtain ⟨ζ, hζ⟩ := exists_frequently_forall (l := 𝓝[>] (0 : ℝ)) (p := fun r (i : I) (z : ℤˣ) =>
    HasSignProduct σ₀ r (R.steps.length + 1) (orbitPath R i) (g i 1) (turningSystem (T i).period δ 1
      (orbitPath R i (R.steps.length + 1)) (f i)) z) fun i => by
    have h1 := (hg i 1 ⟨one_pos, fun _ => rfl⟩).1
    rw [Nat.cast_one, one_mul, ← orbitPath_zero] at h1
    exact hσ.eventually_hasSignProduct hN (continuous_orbitPath i.1) i.2.2 h1
      (by rw [orbitPath_last]; exact (hf i i.2.1).2)
  refine ⟨fun i => if h : _ then ζ ⟨i, h⟩ else 1, fun k n G i hG hi hi' N hN₁ hN₂ hN₃ hN₄ O _ rk ν
    hν hrk hprec t ht => ?_⟩
  let D := R.current k
  let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
    Fin.cons (D.toNormalGraph hα hJ.1 hX) G
  have hD {p} (hp : p ∈ D.curve.punctures) : ⟨0, p⟩ ∈ (graphsCurve G').punctures :=
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, hp⟩
  have hG' {j : Fin n} {p} (hp : p ∈ (G j).curve.punctures) :
      ⟨j.succ, p⟩ ∈ (graphsCurve G').punctures := Finset.mem_sigma.2 ⟨Finset.mem_univ _, hp⟩
  -- the loops and the framings at the ends
  let A (q : (graphsCurve G').Domain) : ℝ → ℂ →L[ℝ] ℂ := N.limit q fun i t => R.flow i (0, t)
  let B (q : (graphsCurve G').Domain) : Border CylinderField CylinderField :=
    turnedBorder (N.phase q / N.period q) (N.twist q) (g (N.orbit q) (N.cover q))
  have h1 (q) (hq : q ∈ (graphsCurve G').punctures) :
      IsEndCover α (T (N.orbit q)).orbit (N.cover q) ∧ ContDiff ℝ ∞ (N.twist q) ∧
        Periodic (N.twist q) 1 ∧ ∀ t, ‖N.twist q t‖ = 1 := by
    obtain ⟨j, p⟩ := q
    have hp := (Finset.mem_sigma.1 hq).2
    rw [hN₁, hN₂, hN₄]
    cases j using Fin.cases with
    | zero => exact ⟨isEndCover_current hα R hp, D.twist_spec p hp⟩
    | succ j => exact ⟨⟨one_pos, fun _ => rfl⟩, contDiff_const, fun _ => rfl, fun _ => norm_one⟩
  have h2 (q) (hq : q ∈ (graphsCurve G').punctures) :
      IsSymmetricLoop (A q) ∧ IsNondegeneratePotential (A q) := by
    obtain ⟨k1, k2, k3, k4⟩ := h1 q hq
    exact isNondegeneratePotential_framedLoop (T _).period_pos (R.isNondegenerateLoop _ 0) k1.1 _
      k2 k3 k4
  have h3 (q) (hq : q ∈ (graphsCurve G').punctures) : (B q).IsFraming (cylinderOperator
      (switchedPotential (A q) fun t => complexPart (A q t))) cylinderFields cylinderFields
        cylinderForms ∧ ((T (N.orbit q)).shear = 0 → IsCanonicalFraming (A q) (B q)) := by
    obtain ⟨k1, k2, k3, k4⟩ := h1 q hq
    have k5 : N.period q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 k1.1.ne') (T _).period_pos.ne'
    obtain ⟨k6, -, k7⟩ := hg _ _ k1
    refine ⟨isFraming_turnedBorder_div k4 k2 k3 k5 _ k6, fun k8 => ?_⟩
    rw [show A q = _ from framedLoop_eq k5 (N.phase q) (k2.differentiable (by simp)) _]
    exact (k7 fun k9 => (hP.isHyperbolicOrbit_iff _).1 k9 k8).turnedBorder k2 k3 k4 k6 _
  -- the signs of slow changes, and the official sign
  obtain ⟨δ₀, h4, hδ₀⟩ := (((Finset.eventually_all _).2 fun q hq =>
    eventually_isNondegeneratePotential_sub (h2 q hq).1).and self_mem_nhdsWithin).exists
  choose! E hE using fun q hq => hσ.exists_areSlowSigns_sub (h2 q hq).1 (h2 q hq).2 fun x hx =>
    (h4 q hq x hx).1
  choose! F hF using fun p (hp : p ∈ D.curve.punctures) => hσ.exists_areSlowSigns isCompact_Icc
    (convex_Icc (0 : ℝ) (R.steps.length + 1)) (continuous_limitPath hp).continuousOn fun x _ =>
      isNondegeneratePotential_limitPath hP hα hn hJ hX k hp x
  obtain ⟨κ, -, -, h5⟩ := exists_isRegular_weight hP hα hn hJ hX k hG hσ δ N hN₁ hN₂ hN₃ hN₄ hν hF
  obtain ⟨t₀, ht₀, h6⟩ := D.exists_sign_eq ht
  have h7 := hsign k hG hi hi' N hN₁ hN₂ hN₃ hN₄ hν hrk hprec hδ₀ hE t₀ ht₀
  have h8 (p : D.curve.Domain) : N.orbit ⟨0, p⟩ = D.orbit p ∧ N.cover ⟨0, p⟩ = D.cover p ∧
      N.phase ⟨0, p⟩ = D.phase p ∧ N.twist ⟨0, p⟩ = D.twist p :=
    ⟨congrFun hN₁ _, congrFun hN₂ _, congrFun hN₃ _, congrFun hN₄ _⟩
  have h9 (p : D.curve.Domain) : limitPath R k p 0 = A ⟨0, p⟩ := by
    obtain ⟨k1, k2, k3, k4⟩ := h8 p
    simp only [A, OrbitEnds.limit, OrbitEnds.period, k1, k2, k3, k4]
    exact limitPath_zero
  have h10 : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ D.curve.punctures, (T (D.orbit p)).shear = 0 → ∀ s,
      HasEndSign σ₀ r (A ⟨0, p⟩) (B ⟨0, p⟩) s → E ⟨0, p⟩ 0 * E ⟨0, p⟩ r * s *
        (F p 0 * F p (R.steps.length + 1)) = 1 := by
    refine (Finset.eventually_all _).2 fun p hp => ?_
    by_cases k1 : (T (D.orbit p)).shear = 0
    · have k2 := (h3 _ (hD hp)).2 ((h8 p).1 ▸ k1)
      have k3 := hE _ (hD hp)
      rw [← h9] at k2
      filter_upwards [eventually_mul_eq_one hσ hP hα hn hJ hX k hp k1 k2 hδ₀ ((h9 p).symm ▸ k3)
        (hF p hp)] with r hr _
      rwa [← h9]
    · exact .of_forall fun r k2 => absurd k2 k1
  obtain ⟨r, h11, ⟨h12, h13⟩, hr⟩ :=
    (hζ.and_eventually ((h7.and h10).and (Ioo_mem_nhdsGT hδ₀))).exists
  choose! s hs hs1 hsu using fun q hq =>
    hσ.exists_hasEndSign (h2 q hq).1 (h4 q hq) (h3 q hq).1 hr
  -- the three signs at each end
  let J (q : (graphsCurve G').Domain) : ℤ := E q 0 * E q r * s q
  let τ (q : (graphsCurve G').Domain) : ℤ := if (T (N.orbit q)).shear ≠ 0 then
    (turningSystem (N.period q) δ 1 (N.limit q fun i t => R.flow i (1, t)) (N.border q f)).signBy σ₀
    else 1
  let ξ (q : (graphsCurve G').Domain) : ℤ := if (T (N.orbit q)).shear ≠ 0 then
    (if h : _ then ζ ⟨N.orbit q, h⟩ else 1 : ℤˣ) else 1
  have h14 (q) (hq : q ∈ (graphsCurve G').punctures) : J q * J q = 1 := by
    have k1 := (hE q hq).1 0 (left_mem_Icc.2 hδ₀.le)
    have k2 := (hE q hq).1 r ⟨hr.1.le, hr.2.le⟩
    simp only [J]
    linear_combination E q r * E q r * s q * s q * k1 + s q * s q * k2 + hs1 q hq
  have h15 (q) : ξ q * ξ q = 1 := by
    simp only [ξ]
    split_ifs <;> simp
  have h16 (p) (hp : p ∈ D.curve.punctures) :
      J ⟨0, p⟩ * (F p 0 * F p (R.steps.length + 1)) * τ ⟨0, p⟩ = ξ ⟨0, p⟩ := by
    obtain ⟨k1, k2, k3, k4⟩ := h8 p
    by_cases k5 : (T (D.orbit p)).shear = 0
    · have k6 : ¬ (T (N.orbit ⟨0, p⟩)).shear ≠ 0 := not_not.2 (k1 ▸ k5)
      simp only [τ, ξ, if_neg k6, mul_one]
      exact h13 p hp k5 _ (hs _ (hD hp))
    · have k6 : D.cover p = 1 := (isEndCover_current hα R hp).2 ((hP.isHyperbolicOrbit_iff _).2 k5)
      obtain ⟨l1, l2, l3⟩ := D.twist_spec p hp
      let θ := D.phase p / (T (D.orbit p)).period
      have l4 : limitPath R k p = fun y => framedLoop 1 θ (D.twist p) (orbitPath R (D.orbit p) y) :=
        funext (limitPath_eq_orbitPath hp k6)
      have l5 : A ⟨0, p⟩ = framedLoop 1 θ (D.twist p) (orbitPath R (D.orbit p) 0) :=
        (h9 p).symm.trans (congrFun l4 0)
      have l6 : (T (D.orbit p)).shear ≠ 0 ∧ ∀ y ∈ Icc (0 : ℝ) (R.steps.length + 1),
          IsSymmetricLoop (orbitPath R (D.orbit p) y) ∧
            IsNondegeneratePotential (orbitPath R (D.orbit p) y) := by
        refine ⟨k5, fun y _ => ?_⟩
        have m1 := isNondegeneratePotential_limitPath hP hα hn hJ hX k hp y
        rw [l4] at m1
        exact isNondegeneratePotential_of_framedLoop l3 l1 l2 m1.1 m1.2
      obtain ⟨s', l7, l8⟩ := (h11 ⟨_, l6⟩).exists_hasEndSign hσ
        (by rw [orbitPath_last]; exact (hf _ k5).2) hr.1.le hN l1 l2 l3 (θ := θ)
        (E := E ⟨0, p⟩) (by rw [← l5]; exact (hE _ (hD hp)).mono (Icc_subset_Icc_right hr.2.le))
        (l4 ▸ hF p hp)
      have l9 : N.period ⟨0, p⟩ = (T (D.orbit p)).period := by
        simp only [OrbitEnds.period, k1, k2, k6, Nat.cast_one, one_mul]
      have l10 : B ⟨0, p⟩ = turnedBorder θ (D.twist p) (g (D.orbit p) 1) := by
        simp only [B, θ, l9, k1, k2, k3, k4, k6]
      have l11 : τ ⟨0, p⟩ = (turningSystem (T (D.orbit p)).period δ 1
          (framedLoop 1 θ (D.twist p) (orbitPath R (D.orbit p) (R.steps.length + 1)))
            ((f (D.orbit p)).turn θ (D.twist p))).signBy σ₀ := by
        rw [← congrFun l4 (R.steps.length + 1), limitPath_last]
        simp only [τ, k1, if_pos k5, l9, OrbitEnds.limit, OrbitEnds.border, k3, k4]
        simp only [k6, Nat.cast_one, one_mul, D, θ]
      have l12 : ξ ⟨0, p⟩ = ζ ⟨D.orbit p, l6⟩ := by
        simp only [ξ, k1, if_pos k5, dif_pos l6]
      rw [l11, l12, ← l8, hsu _ (hD hp) s' (by rw [l5, l10]; exact l7)]
  -- both ends of a cylinder have the same signs
  have h17 (j : Fin n) : ∏ p ∈ (G j).curve.punctures,
      (J ⟨j.succ, p⟩ * τ ⟨j.succ, p⟩ * ξ ⟨j.succ, p⟩) = 1 := by
    obtain ⟨p, q, hpq⟩ := hG j
    have k1 : (G j).curve.punctures = {p, q} :=
      Finset.coe_injective (by simpa using hpq.punctures_eq)
    have k2 : p ≠ q := by
      rintro rfl
      exact absurd (hpq.side_eq.1.symm.trans hpq.side_eq.2) (by decide)
    have hp := hG' (p := p) (by simp [k1])
    have hq := hG' (p := q) (by simp [k1])
    have k3 (x : (G j).curve.Domain) : N.orbit ⟨j.succ, x⟩ = i j ∧ N.cover ⟨j.succ, x⟩ = 1 ∧
        N.phase ⟨j.succ, x⟩ = 0 ∧ N.twist ⟨j.succ, x⟩ = 1 :=
      ⟨congrFun hN₁ _, congrFun hN₂ _, congrFun hN₃ _, congrFun hN₄ _⟩
    obtain ⟨a1, a2, a3, a4⟩ := k3 p
    obtain ⟨b1, b2, b3, b4⟩ := k3 q
    have k4 : J ⟨j.succ, p⟩ = J ⟨j.succ, q⟩ := by
      have l1 : A ⟨j.succ, p⟩ = A ⟨j.succ, q⟩ := by
        simp only [A, OrbitEnds.limit, OrbitEnds.period, a1, a2, a3, a4, b1, b2, b3, b4]
      have l2 : B ⟨j.succ, p⟩ = B ⟨j.succ, q⟩ := by
        simp only [B, OrbitEnds.period, a1, a2, a3, a4, b1, b2, b3, b4]
      have l3 : AreSlowSigns σ₀ _ (fun x t => A ⟨j.succ, p⟩ t - x • .id ℝ ℂ) _ := hE _ hp
      have l4 : HasEndSign σ₀ r (A ⟨j.succ, p⟩) (B ⟨j.succ, p⟩) _ := hs _ hp
      rw [l1] at l3 l4
      rw [l2] at l4
      simp only [J]
      rw [hsu _ hq _ l4, l3.mul_eq_mul (hE _ hq) (convex_Icc _ _) (left_mem_Icc.2 hδ₀.le)
        ⟨hr.1.le, hr.2.le⟩]
    have k5 : τ ⟨j.succ, p⟩ = τ ⟨j.succ, q⟩ := by
      simp only [τ, OrbitEnds.limit, OrbitEnds.border, OrbitEnds.period, a1, a2, a3, a4, b1, b2, b3,
        b4]
    have k6 : ξ ⟨j.succ, p⟩ = ξ ⟨j.succ, q⟩ := by simp only [ξ, a1, b1]
    have k7 : τ ⟨j.succ, q⟩ * τ ⟨j.succ, q⟩ = 1 := by
      by_cases l1 : (T (i j)).shear = 0
      · have l2 : ¬ (T (N.orbit ⟨j.succ, q⟩)).shear ≠ 0 := not_not.2 (b1 ▸ l1)
        simp only [τ, if_neg l2, mul_one]
      · have l2 : (f (i j)).turn 0 1 = f (i j) := by simp [ValueBorder.turn]
        simp only [τ, b1, if_pos l1, OrbitEnds.limit, OrbitEnds.border, OrbitEnds.period, b2, b3,
          b4, Nat.cast_one, one_mul, zero_div, l2]
        exact hσ.signBy_mul_self (hf _ l1).2
    rw [k1, Finset.prod_pair k2, k4, k5, k6]
    linear_combination τ ⟨j.succ, q⟩ * τ ⟨j.succ, q⟩ * (ξ ⟨j.succ, q⟩ * ξ ⟨j.succ, q⟩) * h14 _ hq +
      ξ ⟨j.succ, q⟩ * ξ ⟨j.succ, q⟩ * k7 + h15 ⟨j.succ, q⟩
  -- the products of the signs over all ends
  intro A' S' σ
  have h18 : ν S' = _ := h5
  have h19 := Finset.prod_congr rfl h16
  have h20 : ∏ j : Fin n, ∏ p ∈ (G j).curve.punctures,
      (J ⟨j.succ, p⟩ * τ ⟨j.succ, p⟩ * ξ ⟨j.succ, p⟩) = 1 := Finset.prod_eq_one fun j _ => h17 j
  have h21 : ∏ p ∈ D.curve.punctures, (J ⟨0, p⟩ * J ⟨0, p⟩) = 1 :=
    Finset.prod_eq_one fun p hp => h14 _ (hD hp)
  have h22 : ∏ j : Fin n, ∏ p ∈ (G j).curve.punctures, (J ⟨j.succ, p⟩ * J ⟨j.succ, p⟩) = 1 :=
    Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun p hp => h14 _ (hG' hp)
  have h23 : ∏ j : Fin n, ∏ p ∈ (G j).curve.punctures, (ξ ⟨j.succ, p⟩ * ξ ⟨j.succ, p⟩) = 1 :=
    Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun p _ => h15 _
  simp only [Finset.prod_mul_distrib] at h18 h19 h20 h21 h22 h23
  have h24 {w F a b c c' x x' : ℤ} (k1 : a * F * c = x) (k2 : b * c' * x' = 1) (k3 : a * a = 1)
      (k4 : b * b = 1) (k5 : x' * x' = 1) :
      σ * (w * F) * (c * c') = σ * (w * (a * b)) * (x * x') := by
    have k6 : c' = b * x' := by linear_combination b * x' * k2 - c' * x' * x' * k4 - c' * k5
    rw [← k1, k6]
    linear_combination -σ * w * F * c * b * x' * k3
  push_cast
  exact (congrArg₂ (fun x y => σ * x * y) h18 ((Finset.prod_filter _ _).trans
    (prod_punctures_cons G' τ))).trans ((h24 h19 h20 h21 h22 h23).trans (congrArg₂ (· * ·)
      ((h12 s hs).trans (congrArg₂ (fun x y => x * (_ * y)) (congrArg (fun x : SignType => (x : ℤ))
        h6.symm) (prod_punctures_cons G' J))) ((Finset.prod_filter _ _).trans
          (prod_punctures_cons G' ξ))).symm)

end SeibergWitten.VortexSurface
