/-
The longitudinal surgery on the circle of a crossing.
-/
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingSetup
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.SurgeryFilling

/-!
# The longitudinal surgery at a crossing

The surgery along the parallel of a crossing circle is given by one map off the circle, read in
the whole twist tube of the box.  It fills the circle's end of the crossing link for every tube
of the link that is thin at the circle, so the tubes of the other components may be chosen in the
surgered manifold.

## Main results

* `SeibergWitten.TorsionSide.exists_thinTube`: a tube shrunk to a given radius.
* `SeibergWitten.TorsionSide.exists_crossingSurgery`: the link, the surgery and the fillings.
-/

open scoped Manifold ContDiff
open Set Knot SingularHomology Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- A tube shrunk into its solid tori of radius `ε` keeps its orientation. -/
theorem exists_thinTube [T2Space M] (T : Tube L) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : Tube L, (∀ i t w, T' i (t, w) = T i (t, ε • Clasper.discShrink w)) ∧
      ∀ o : Manifold.Orientation (𝓡 3) M, ∀ i,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
          o (T i) →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
          o (T' i) := by
  refine ⟨Clasper.shrinkTube (T.scale ε hε.ne'), fun i t w => ?_, fun o i h p => ?_⟩
  · show T i (t, (ε : ℂ) * Clasper.discShrink w) = _
    rw [Complex.real_smul]
  · have hfun : T.scale ε hε.ne' i = T i ∘ Tube.discScale ε hε.ne' :=
      funext fun q => congrArg (T i) (Tube.discScale_apply ε hε.ne' q).symm
    refine Manifold.Orientation.PreservesAt.comp (g := T.scale ε hε.ne' i)
      (f := Clasper.discMap Clasper.discShrink) ?_ (Clasper.preservesAt_discMap_discShrink p)
      (((T.scale ε hε.ne').contMDiff_self i).mdifferentiableAt (by simp))
      (Clasper.contDiff_discMap_discShrink.contMDiff.mdifferentiableAt (by simp))
    rw [hfun]
    refine Manifold.Orientation.PreservesAt.comp (g := T i) (h _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
      (Tube.discScale ε hε.ne').differentiableAt.mdifferentiableAt
    rw [ContinuousLinearEquiv.fderiv]
    have hA : ((Tube.discScale ε hε.ne' : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap LinearMap.id (ε • LinearMap.id) := by
      ext v <;> simp [Tube.discScale, Complex.real_smul]
    change 0 < LinearMap.det _
    rw [hA, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, Complex.finrank_real_complex]
    exact pow_pos hε 2

/-- A tube whose thinning preserves orientation does so. -/
theorem preserves_of_thinTube [T2Space M] {m : ℕ} {L₁ : Link (𝓡 3) M m} (T₁ : Tube L₁)
    (T : Tube L) {ε : ℝ} (hε : 0 < ε) {i : Fin m} {j : Fin n}
    {o : Manifold.Orientation (𝓡 3) M}
    (he : ∀ t w, T₁ i (t, w) = T j (t, ε • Clasper.discShrink w))
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (T₁ i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (T j) := by
  rcases T.preserves_or_preserves_neg j o Manifold3.stdOrientationRealComplex with hj | hj
  · exact hj
  · obtain ⟨T', hT', hpres⟩ := exists_thinTube T hε
    have hfun : (T₁ i : ℝ × ℂ → M) = T' j := funext fun ⟨t, w⟩ => (he t w).trans (hT' j t w).symm
    exact absurd (hpres _ _ hj) (by rw [← hfun]; exact T₁.not_preserves_neg i h)

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **The longitudinal surgery at a crossing.**  For all tubes of the crossing link that are thin
at the circle one map fills the end of the circle along its parallel. -/
theorem exists_crossingSurgery {m : ℕ} {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {a b : Fin m} {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hbox : IsBox L₀ a b Φ)
    (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L₀ j t)) :
    ∃ (L : Link (𝓡 3) S3 (m + 2)) (s : ℤˣ) (k : ℤ) (Y : Type)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : CompactSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (oY : Manifold.Orientation (𝓡 3) Y) (G : S3 → Y)
      (K : Link (𝓡 3) Y 1) (τ : Tube K) (s₁ s₂ : ℤˣ),
      (∀ j t, L j.castSucc.castSucc t = L₀.toSphere j t) ∧
      (∀ j t, twistMap (stereoInv ∘ Φ) (L j.castSucc.castSucc t) = L₁.toSphere j t) ∧
      (∀ t : ℝ, L (Fin.last (m + 1)) t =
        stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I)))) ∧
      InjOn G (range (L (Fin.last (m + 1))))ᶜ ∧
      (∀ x ∉ range (L (Fin.last (m + 1))), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) ∧
      (∀ x ∉ range (L (Fin.last (m + 1))), o3.PreservesAt oY G x) ∧
      G '' (range (L (Fin.last (m + 1))))ᶜ = (K.complement : Set Y) ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
        τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
          ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I))) ∧
      ∀ T₀ : Tube L, T₀.PreservesOrientation o3 →
        ∃ (T : Tube L) (q : ℤ) (ε : ℝ) (u : ℤˣ) (L' : Link (𝓡 3) Y (m + 1)) (T' : Tube L')
          (f : TorusFilling (linkPiece T o3) (linkPiece T' oY)) (g : C(Torus, Circle × ℂ)),
          0 < ε ∧ IsCrossingLink T s k ∧ (q = 1 ∨ q = -1) ∧
          TubeTurn T o3 q (twistMap (stereoInv ∘ Φ)) ∧
          (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
            (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) ∧
          (∀ (j : Fin (m + 1)) t w,
            T j.castSucc (t, w) = T₀ j.castSucc (t, ε • Clasper.discShrink w)) ∧
          (∀ j t, L' j t = G (L j.castSucc t)) ∧ (∀ j p, T' j p = G (T j.castSucc p)) ∧
          T'.PreservesOrientation oY ∧ f.slot = Fin.last (m + 1) ∧
          (∀ x : L.complement, (f.incl x).1 = G x) ∧ f.IsSlopeStandard ∧
          f.solidTorus.comp g = f.incl.comp ((linkPiece T o3).torus f.slot) ∧
          integralH1.map (ContinuousMap.fst.comp g)
              (integralH1.map meridianCurve integralH1.circleGenerator) =
            (u : ℤ) • integralH1.circleGenerator ∧
          integralH1.map (ContinuousMap.fst.comp g)
              (integralH1.map parallelCurve integralH1.circleGenerator) = 0 := by
  obtain ⟨L, s, k, hL, hL', hc, hall⟩ := hbox.exists_crossingLink hL₁
  obtain ⟨Tstd, hstd, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq L fun _ => 0
  obtain ⟨C, τ₀, hC, hτ₀, -, -, -⟩ := hbox.toSphere.exists_twistTube
  obtain ⟨c, hcp⟩ := τ₀.exists_conjOn_preserves o3
  set τc := τ₀.conjOn c with hτc
  have hrange : range (C 0) = range (L (Fin.last (m + 1))) :=
    congrArg range (funext fun t => (hC t).trans (hc t).symm)
  -- the tube of the circle of any tube of the link is a thinning of `τc`
  have hlast : ∀ (T : Tube L) (q : ℤ) (ε : ℝ), 0 < ε → T.PreservesOrientation o3 →
      (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
        (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) →
      ∀ t w, T (Fin.last (m + 1)) (t, w) = τc 0 (t, ε • Clasper.discShrink w) := by
    intro T q ε hε hT htube
    let b' : Bool := if q = 1 then false else true
    have he : ∀ t w, T (Fin.last (m + 1)) (t, w) =
        τ₀.conjOn (fun _ => b') 0 (t, ε • Clasper.discShrink w) := fun t w => by
      rw [htube, Tube.conjOn_apply, hτ₀]
      refine congrArg (fun v => stereoInv (Φ (tubeCoord v))) ?_
      by_cases hq : q = 1
      · simp [b', hq, Tube.discConjIf]
      · simp only [b', if_neg hq]
        rw [show ∀ v, Tube.discConjIf true (t, v) = (t, (starRingEnd ℂ) v) from fun v => rfl]
        simp [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
    have hb := preserves_of_thinTube T _ hε he (hT _)
    suffices hcb : c 0 = b' by
      intro t w
      rw [he, hτc, Tube.conjOn_apply, Tube.conjOn_apply, hcb]
    by_contra hne
    refine (τ₀.conjOn fun _ => b').not_preserves_neg 0 hb ?_
    have hconj : (τ₀.conjOn (fun _ => b') 0 : ℝ × ℂ → S3) =
        fun p => τc 0 (Tube.discConj p) := funext fun ⟨t, w⟩ => by
      rcases Bool.eq_false_or_eq_true b' with hb' | hb' <;>
        rcases Bool.eq_false_or_eq_true (c 0) with hc' | hc' <;>
        first
          | exact absurd (hc'.trans hb'.symm) hne
          | simp [hτc, Tube.conjOn_apply, hb', hc', Tube.discConjIf]
    rw [hconj]
    exact τc.preserves_comp_discConj 0 (by rw [Manifold.Orientation.neg_neg]; exact hcp 0)
  obtain ⟨Y, _, _, _, _, _, _, oY, G, K, τ, s₁, s₂, hs, hinj, hloc, hor, hGC, hformula⟩ :=
    exists_longitudinalMap τc fun j => Subsingleton.elim j 0 ▸ hcp 0
  rw [hrange] at hinj hloc hor hGC
  -- the formula on the whole twist tube
  let σ₁ : ℤˣ := if c 0 then -s₁ else s₁
  have hwhole : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
      τ 0 (((σ₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) := fun t w hw => by
    have h0 : stereoInv (Φ (tubeCoord (t, w))) = τc 0 (Tube.discConjIf (c 0) (t, w)) := by
      rw [hτc, Tube.conjOn_apply, Tube.discConjIf_discConjIf, hτ₀]
      rfl
    rw [h0]
    cases hc0 : c 0 with
    | false =>
      rw [show Tube.discConjIf false (t, w) = (t, w) from rfl, hformula t w hw]
      simp [σ₁, hc0]
    | true =>
      rw [show Tube.discConjIf true (t, w) = (t, (starRingEnd ℂ) w) from rfl,
        hformula t _ ((map_ne_zero (starRingEnd ℂ)).2 hw), Complex.norm_conj, Complex.arg_conj]
      refine τ.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
      by_cases hπ : Complex.arg w = Real.pi
      · exact ⟨(s₁ : ℤ), by simp [σ₁, hc0, hπ]; ring⟩
      · exact ⟨0, by simp [σ₁, hc0, hπ]⟩
  refine ⟨L, s, k, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oY, G, K, τ, σ₁, s₂, hL, hL', hc, hinj, hloc, hor, hGC, hwhole, fun T₀ hT₀ => ?_⟩
  obtain ⟨T, q, ε, hε, hlink, hq, hturn, htube, hrest⟩ := hall T₀ hT₀
  have hT := hlink.preservesOrientation
  obtain ⟨τ', hτ', -⟩ := exists_thinTube τ hε
  have hform : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (T (Fin.last (m + 1)) (t, w)) =
      τ' 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) := fun t w hw => by
    have hr : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    rw [hlast T q ε hε hT htube, hformula t _ (smul_ne_zero hε.ne' fun h0 =>
      hw (Clasper.discShrink_injective (h0.trans Clasper.discShrink_zero.symm))), hτ']
    simp only [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_norm, abs_of_pos hε,
      abs_of_pos hr]
    rw [smul_smul, smul_smul, smul_smul, Complex.real_smul, Complex.arg_real_mul _ (by positivity)]
    simp only [mul_assoc]
  obtain ⟨L', T', f, g, hL'G, hT'G, hT', hslot, hincl, hstand, hg, hgm, hgp⟩ :=
    exists_longitudinalFilling T hT τ' s₁ s₂ hs hinj hloc hor hGC hform
  exact ⟨T, q, ε, s₁, L', T', f, g, hε, hlink, hq, hturn, htube, hrest, hL'G, hT'G, hT', hslot,
    hincl, hstand, hg, hgm, hgp⟩

end SeibergWitten.TorsionSide

end
