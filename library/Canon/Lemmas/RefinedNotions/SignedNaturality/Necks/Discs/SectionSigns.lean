/-
The signs of discs in an open part of a manifold that is a crossed section of another one.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerApplications.Sutured.SystemRestriction
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.CrossedOrientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.NormalCoordinates

/-!
# Signs of discs in a crossed section

Let an open part of a manifold be a crossed section of a second one, such that the frames of two
pairs of tori correspond.  If the structures of the two manifolds can be scaled to the complex
structure together, a disc in the open part has the same sign in both manifolds, for a system of
signs and for the system that it induces in the lower dimension.

## Main definitions

* `RefinedNotions.SignedNecks.IsSectionFrame`: the frames correspond.
* `RefinedNotions.SignedNecks.IsSectionHomotopy`: the structures are scaled together.

## Main results

* `RefinedNotions.SignedNecks.IsSectionHomotopy.orientationSign_crossedRep`: signs of borders.
* `RefinedNotions.SignedNecks.hasDiskSign_section`: signs of discs.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Set TopologicalSpace HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured SeidelSmith
open Supplements.ContactIndependence (withAngle angleSigns isSignSystem_angleSigns
  isNormalised_angleSigns)

noncomputable section

namespace RefinedNotions.SignedNecks

section End

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}

/-- The limits of the frames of a representative in a crossed section. -/
theorem endLimit_frameInChart_crossedRep (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    {x y z : Z} {φ : WhitneyClass Aα Aβ x y} {r : StripRep d Z} (hr : r.IsOver φ) {σ : ℤˣ}
    (he : r.HasEnd z σ) {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : EndLimit (r.frameInChart z) l σ) :
    EndLimit ((crossedRep e c j N r).frameInChart (j z))
      (fun s => crossedFrame e j N z * blockMap e (l s) (TR.endRotation c s)) σ := by
  obtain ⟨R, -, hR, -, hm, -, -⟩ := exists_rep_end hr he
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set D := crossedDomain (d := d) (m := m) j z (j z)
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z
  have hjs := mem_extChartAt_source (I := 𝓘(ℝ, Fin m → ℂ)) (j z)
  have hxD : ex z ∈ D := mem_crossedDomain hzs hjs
  have hDo : IsOpen D := isOpen_crossedDomain j z (j z)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hDo _ hxD
  obtain ⟨R', hR'⟩ := exists_norm_sub_le_of_convergesAtEnd hm.convergesAtEnd (half_pos hρ)
  have hG : EndLimit (fun p => crossedChartFrame e j N z (j z) (ex (r.map p)))
      (fun _ => crossedChartFrame e j N z (j z) (ex z)) σ :=
    hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => crossedChartFrame e j N z (j z) a.2)
      (V := univ ×ˢ D) (isOpen_univ.prod hDo)
      ((h.contDiffOn_crossedChartFrame z (j z)).comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
      fun s _ => ⟨mem_univ _, hxD⟩
  have hB : EndLimit (fun p => blockMap e (r.frameInChart z p) (TR.endRotation c p.1))
      (fun s => blockMap e (l s) (TR.endRotation c s)) σ :=
    (hl.prodMk (EndLimit.of_fst (TR.contDiff_endRotation c).contDiffOn σ)).comp_contDiff
      (contDiff_blockMap_pair e)
  refine ((hG.mul hB).congr (T₀ := max R R') fun p hp hpR => ?_).congr_limit fun s _ => ?_
  · have h1 := hR p hp ((le_max_left _ _).trans hpR)
    have h2 := (hball (mem_ball_iff_norm.2 ((hR' p hp ((le_max_right _ _).trans hpR)).trans_lt
      (half_lt_self hρ)))).2
    rw [mem_preimage, Function.comp_apply, ex.left_inv h1] at h2
    exact h.frameInChart_crossedRep h1 h2
  · have h1 := h.chartDeriv_comp_crossedFrame hzs hjs
    rw [chartDeriv_self, chartDeriv_self, blockMap_one, one_mul, mul_one] at h1
    rw [h1]

end End

section Sign

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Fin (d + 1) → ℂ) Y] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y]
  [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] {Tα' Tβ' : Set Y} {F' : FramedTori (d := d + 1) Tα' Tβ'}
  {W : Opens X} {j : C(W, Y)} {N : W → (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {ϑ : ℝ}

/-- The frames of the tori at the points of the section are those in the open part and the normal
frame, which turns by the angle `ϑ`. -/
structure IsSectionFrame (ϑ : ℝ) (j : C(W, Y)) (N : W → (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))
    (F : FramedTori (d := d) Tα Tβ) (F' : FramedTori (d := d + 1) Tα' Tβ') : Prop where
  angle : ∀ z : W, (z : X) ∈ Tα ∩ Tβ → F'.angle (j z) = withAngle ϑ (F.angle z)
  frameα : ∀ z : W, (z : X) ∈ Tα → (F'.frameα (j z)).restrictScalars ℝ =
    crossedFrame (lastSplitting d) j N z * blockMap (lastSplitting d)
      ((F.frameα z).restrictScalars ℝ) (TR.endRotation (fun _ => ϑ) 1)
  frameβ : ∀ z : W, (z : X) ∈ Tβ → (F'.frameβ (j z)).restrictScalars ℝ =
    crossedFrame (lastSplitting d) j N z * blockMap (lastSplitting d)
      ((F.frameβ z).restrictScalars ℝ) 1

/-- The paths `P` join `J'` to one that is the complex structure near the tori, and the open part
with the scaled paths `J` is a crossed section for all of them. -/
structure IsSectionHomotopy (ϑ : ℝ) (j : C(W, Y)) (N : W → (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))
    (Tα Tβ : Set X) (Tα' Tβ' : Set Y) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y)
    (P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y) : Prop where
  isTamedPath : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα' Tβ' (P τ)
  continuousOn : ContinuousOn P (Icc 0 1)
  one : P 1 = Scaling.scaledPath (fun _ _ => 1) J'
  eventually_zero : ∀ᶠ y in 𝓝ˢ (Tα' ∪ Tβ'), ∀ (s : ℝ) (v : Fin (d + 1) → ℂ),
    P 0 s y v = Complex.I • v
  isCrossedSection : ∀ τ ∈ Icc (0 : ℝ) 1, IsCrossedSection (lastSplitting d) (fun _ => ϑ) j N
    (restrictPath W (Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J)) (P τ)
    (Subtype.val ⁻¹' Tα) (Subtype.val ⁻¹' Tβ) Tα' Tβ'

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  (h : IsSectionHomotopy ϑ j N Tα Tβ Tα' Tβ' J J' P) (hJ : IsTamedPath Tα Tβ J)
  (hJ' : IsTamedPath Tα' Tβ' J')

include h hJ hJ' in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] in
/-- The open part is a crossed section for the paths themselves. -/
theorem IsSectionHomotopy.isCrossedSection_one :
    IsCrossedSection (lastSplitting d) (fun _ => ϑ) j N (restrictPath W J) J'
      (Subtype.val ⁻¹' Tα) (Subtype.val ⁻¹' Tβ) Tα' Tβ' := by
  have h1 := h.isCrossedSection 1 (right_mem_Icc.2 zero_le_one)
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, P 1 s = J' s := fun s hs => by
    rw [h.one]
    exact scaledPath_one_of_tamed hJ' hs
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, restrictPath W (Scaling.scaledPath
      (fun _ _ => Real.smoothTransition 1) J) s = restrictPath W J s := fun s hs => by
    rw [Real.smoothTransition.one]
    exact funext fun z => congrFun (scaledPath_one_of_tamed hJ hs) z
  exact
    { h1 with
      intertwinesPaths := fun s hs z v => by
        have h2 := h1.intertwinesPaths s hs z v
        rwa [e1 s hs, e2 s hs] at h2
      normal_smul_I := fun s hs z w => by
        have h2 := h1.normal_smul_I s hs z w
        rwa [e1 s hs] at h2 }

variable {x y : W} {φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y}
  {r : StripRep d W} {b : StripBorder d}
  {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)}

include h hJ hJ' in
/-- **The signs of borders** in the open part and in the second manifold. -/
theorem IsSectionHomotopy.orientationSign_crossedRep (hd : 0 < d) (hFF : IsSectionFrame ϑ j N F F')
    (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally) (hs : IsModelSigns sgn) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator (restrictPath W J)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    orientationSign sgn F' (j x) (j y) J' (crossedRep (lastSplitting d) (fun _ => ϑ) j N r)
        (liftBorder (lastSplitting d) b) =
      orientationSign (angleSigns ϑ sgn) F x y J (inclRep r) b := by
  have h1 := h.isCrossedSection_one hJ hJ'
  have hr' := h1.isOver_crossedRep hr
  have hri := isOver_inclRep hr
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hri
  obtain ⟨hx', hy'⟩ := mem_inter_of_isOver hr'
  -- near the tori the first path is the complex structure
  obtain ⟨O, hO, hOT, hOI⟩ := mem_nhdsSet_iff_exists.1 h.eventually_zero
  obtain ⟨T, hT⟩ := exists_late_mem hr' hO (hOT (Or.inl hx'.1)) (hOT (Or.inl hy'.1))
  have hend : ∀ {z : W} {σ : ℤˣ}, r.HasEnd z σ → (z : X) ∈ Tα ∩ Tβ → ∀ l l',
      EndLimit ((inclRep r).frameInChart (z : X)) l σ →
      EndLimit ((crossedRep (lastSplitting d) (fun _ => ϑ) j N r).frameInChart (j z)) l' σ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        l s * L = (F.frameβ z).restrictScalars ℝ * M →
          l' s * blockMap (lastSplitting d) L 1 = (F'.frameβ (j z)).restrictScalars ℝ *
            blockMap (lastSplitting d) M (TR.endRotation (fun _ => ϑ) s) :=
    fun {z σ} he hz l l' hl hl' s hs L M hLM => by
    rw [frameInChart_inclRep] at hl
    rw [eqOn_of_endLimit hl' (endLimit_frameInChart_crossedRep h1 hr he hl) hs, hFF.frameβ z hz.2,
      mul_assoc, mul_assoc, blockMap_mul, blockMap_mul, hLM, mul_one, one_mul]
  refine orientationSign_liftBorder hd h1.isGeneric hs hJ hF hri hJ' hF' hr' h.isTamedPath
    h.continuousOn h.one Real.smoothTransition.contDiff
    (fun τ => ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩)
    Real.smoothTransition.zero Real.smoothTransition.one
    (fun τ hτ p hp => (h.isCrossedSection τ hτ).lead_crossedRep r hp) (fun _ _ => rfl)
    ⟨T, fun p hp hpe => ContinuousLinearMap.ext fun v => hOI ?_ p.1 v⟩ (hFF.angle x hx)
    (hFF.angle y hy) (fun t L hL w => ?_) (fun t L hL w => ?_)
    (hend hr.2.2.2.2.2.1 hx) (hend hr.2.2.2.2.2.2 hy) hb
  · rcases hpe with h0 | h0 | h0
    · have h2 := (map_edge_mem hr' p.2).2
      rw [show ((0 : ℝ), p.2) = p from Prod.ext h0.symm rfl] at h2
      exact hOT (Or.inr h2)
    · have h2 := (map_edge_mem hr' p.2).1
      rw [show ((1 : ℝ), p.2) = p from Prod.ext h0.symm rfl] at h2
      exact hOT (Or.inl h2)
    · exact hT p hp h0
  · set z := r.map (0, t)
    have hz : (z : X) ∈ Tβ := (map_edge_mem hri t).2
    have hL' : (r.frame (0, t)).comp L = (F.frameβ z).restrictScalars ℝ :=
      ContinuousLinearMap.ext hL
    have h3 : (crossedFrame (lastSplitting d) j N z * blockMap (lastSplitting d) (r.frame (0, t))
        (TR.endRotation (fun _ => ϑ) 0)) * blockMap (lastSplitting d) L 1 =
          (F'.frameβ (j z)).restrictScalars ℝ := by
      rw [mul_assoc, blockMap_mul, TR.endRotation_zero, mul_one, hFF.frameβ z hz]
      exact congrArg (fun A => _ * blockMap (lastSplitting d) A 1) hL'
    exact DFunLike.congr_fun h3 w
  · set z := r.map (1, t)
    have hz : (z : X) ∈ Tα := (map_edge_mem hri t).1
    have hL' : (r.frame (1, t)).comp L = (F.frameα z).restrictScalars ℝ :=
      ContinuousLinearMap.ext hL
    have h3 : (crossedFrame (lastSplitting d) j N z * blockMap (lastSplitting d) (r.frame (1, t))
        (TR.endRotation (fun _ => ϑ) 1)) * blockMap (lastSplitting d) L 1 =
          (F'.frameα (j z)).restrictScalars ℝ := by
      rw [mul_assoc, blockMap_mul, mul_one, hFF.frameα z hz]
      exact congrArg (fun A => _ * blockMap (lastSplitting d) A _) hL'
    exact DFunLike.congr_fun h3 w

end Sign

section Disc

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (Fin (d + 1) → ℂ) Y] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] {Tα' Tβ' : Set Y}
  {W : Opens X} {j : C(W, Y)} {N : W → (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {c : Fin 1 → ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {f : Y → Fin 1 → ℂ} {V : Set Y}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {x y : ↥(((↑) : W → X) ⁻¹' Tα ∩ ((↑) : W → X) ⁻¹' Tβ)}
  {φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) (x : W) y}
  {u : C(closedBall (0 : ℂ) 1, W)} {κ ε : ℤ}

/-- **The signs of discs** in the open part and in the second manifold. -/
theorem hasDiskSign_section
    (h : IsCrossedSection (lastSplitting d) c j N (restrictPath W J) J'
      (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) Tα' Tβ')
    (hV : IsNormalCoordinateOn J' j N f V) (hT : IsStraightPair (d := d + 1) Tα' Tβ')
    (hJ' : IsTamedPath Tα' Tβ' J')
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) (complexStructurePath (d := d + 1) Y))
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ𝒥 : J ∈ 𝒥) (hJ𝒥' : J' ∈ 𝒥')
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) (((↑) : W → X) ⁻¹' Tα)
      (((↑) : W → X) ⁻¹' Tβ) (x : W) y φ)
    (hκ : ∀ (r : StripRep d W) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator (restrictPath W J)) (stripSections d) (stripTargets d)
        (stripForms d) →
      o'.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J'
          (crossedRep (lastSplitting d) c j N r) (liftBorder (lastSplitting d) b) =
        κ * o.sign (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) J (inclRep r) b)
    (hε : o.HasDiskSign (x := inclPoint W x) (y := inclPoint W y) J (inclClass W φ)
      {v | IsTranslate (inclDisk u) v} ε) :
    o'.HasDiskSign (x := h.point x) (y := h.point y) J'
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} (κ * ε) := by
  obtain ⟨-, -, v, hv, r, b, hr, hmap, hl, hm, hn, hb, ⟨w, hw, hvel, hpos⟩, hsign⟩ :=
    (hasDiskSign_restrict_iff hJ𝒥 hac o hu).2 hε
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv
  have hvM := translate_mem_moduliSpace hu τ
  obtain ⟨r', hL, hr', hl', hs⟩ := h.exists_isLift_sign hV hT hJ' hI hvM hJ𝒥' o' hr.1 hmap hl
  obtain ⟨hb', hsb⟩ := hs b hb
  refine ⟨hJ𝒥', ⟨j.comp u, h.comp_mem_moduliSpace hJ'.1 hu, rfl⟩, j.comp (translate τ u), ?_,
    r', liftBorder (lastSplitting d) b, isSmoothlyOver_of_isOver hr', fun p hp => ?_, hl', hm, hn,
    hb', ⟨inclSection (lastSplitting d) w, comp_mem_stripSections (lastSplitting d).inl
      (fun _ hz => (lastSplitting d).inl_mem_realVectors hz) hw,
      h.isTranslationVelocity_inl hL hr.1 hw.1.2.1 hvel, fun i => ?_⟩, ?_⟩
  · obtain ⟨t, ht, h'⟩ := GLUB.isTranslate_translate τ u
    exact ⟨t, ht, fun z z' hz => congrArg j (h' z z' hz)⟩
  · rw [hL.map_eq]
    exact (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j _ _).symm
  · show 0 < b.Q (projSection (lastSplitting d) (inclSection (lastSplitting d) w)) i
    rw [show projSection (lastSplitting d) (inclSection (lastSplitting d) w) = w from
      funext fun p => (lastSplitting d).fst_inl _]
    exact hpos i
  · rw [hsb, hκ r b hr.1 hb, ← hsign]
    rfl

end Disc

end RefinedNotions.SignedNecks

end
