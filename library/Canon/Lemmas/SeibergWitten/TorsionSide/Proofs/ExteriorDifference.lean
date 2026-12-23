/-
Differences of Euler structures of the result of a surgery, read on the exterior piece.
-/
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.RelativeDegree
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ChargeDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SmoothAdapted
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Euler structures of a surgery and degrees

Let a map `D` of the Euler structures of the result of a surgery to a group turn halved
differences of charges into combinations of meridians `μ`, and let the classes of the exterior
piece be read in the meridians by their linking numbers `κ`.  Then a winding class takes on a
difference of `D` the difference of the degrees.  If moreover `D` is local, two fields which agree
off the compact core of the piece and have the constant direction on its ends differ by the image
of the class of the piece with the differences of the degrees.

## Main results

* `SeibergWitten.TorsionSide.IsTubeEnds.degree_sub_eq_apply_sub`: degrees on the result.
* `SeibergWitten.TorsionSide.IsTubeEnds.exists_sub_eq_of_eqOn`: the class on the piece.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P] [Nonempty P]
  {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : P → M}
  {ρ : P → ℝ} {n₀ : P → Fin 3 → ℝ} {r : Fin L.numComponents → ℝ}
  {A : Type*} [AddCommGroup A] {D : SmoothEulerStructure (𝓡 3) M → A}
  {J : integralH1 M →+ A} {κ : integralH1 P →+ Fin L.numComponents → ℤ}
  {μ : Fin L.numComponents → A}
  (hE : IsTubeEnds σ he Φ ρ n₀ r) (hp : IsExteriorPiece L o σ e Φ)
  (g : L.IsSurgeryGluing o τ ψ σ)
  (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M) (k₁ k₂ : Fin L.numComponents → ℤ),
    L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
      ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
        D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
          D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
            ∑ j, m j • μ j)
  (hκ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3)) (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
    (γ : C(stdSimplex ℝ (Fin 2), P)), (∀ s, Φ (γ s) = ψ (toSphereThree (δ (s.1 1)))) →
      ∀ i, κ (cycleClass ℤ (singularChainComplexB ℤ P) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ)) i = Canon.linkingNumber (h i))

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [T2Space P] [SigmaCompactSpace P]
  [Nonempty P] in
/-- The field on the piece which goes to a given one. -/
theorem IsExteriorPiece.exists_pullback (hp : IsExteriorPiece L o σ e Φ)
    (v : (q : M) → TangentSpace (𝓡 3) q)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡 3) M))
    (hv0 : ∀ q, v q ≠ 0) :
    ∃ u : (x : P) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P)) ∧
      (∀ x, u x ≠ 0) ∧ ∀ x, differential (𝓡 3) (𝓡 3) Φ x (u x) = (v (Φ x) : E3) := by
  let u : (x : P) → TangentSpace (𝓡 3) x := fun x =>
    (Function.surjInv (hp.bijective_differential x).2 (v (Φ x)) : E3)
  have hu : ∀ x, differential (𝓡 3) (𝓡 3) Φ x (u x) = (v (Φ x) : E3) := fun x =>
    Function.surjInv_eq (hp.bijective_differential x).2 _
  refine ⟨u, fun x => contMDiffAt_section_pullback (hp.isLocalDiffeomorph x) (hv _)
    (Eventually.of_forall hu), fun x h => hv0 (Φ x) ?_, hu⟩
  refine (hu x).symm.trans ?_
  rw [h]
  exact map_zero _

include hκ in
omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  [T2Space P] [SigmaCompactSpace P] [Nonempty P] in
/-- The loops of the locus of a charge have the charge as linking numbers. -/
theorem locusCharge_eq_apply_sum {C : Canon.Link}
    (hC : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i))
    {γ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), P)}
    (hγ : ∀ j s, Φ (γ j s) = ψ (toSphereThree (C.curve j (s.1 1))))
    {z : Fin C.numComponents → integralH1 P} (hz : ∀ j, z j = cycleClass ℤ
      (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))) :
    L.locusCharge C hC = κ (∑ j, z j) := by
  funext i
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hz j]
    exact (hκ (C.curve j) (fun i => hC i j) (γ j) (hγ j) i).symm

include hE hp g hcharge hκ

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace P] [BorelSpace P]

/-- **Degrees on the result of the surgery.**  A winding class takes on the difference of the
values of two fields the difference of their degrees. -/
theorem IsTubeEnds.degree_sub_eq_apply_sub
    (hΦc : Continuous Φ) (hμ : ∀ x, J (integralH1.map ⟨Φ, hΦc⟩ x) = ∑ i, κ x i • μ i)
    (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    (oM : Manifold.Orientation (𝓡 3) M) (hΦo : oP.Preserves oM Φ)
    {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ)
    (hoM : ∀ x, ((heM.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oM.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {α : A →+ ℤ}
    (hα : IsWindingHom θ (α.comp J))
    {v v' : (q : M) → TangentSpace (𝓡 3) q}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡 3) M))
    (hv0 : ∀ q, v q ≠ 0) (hvr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, v' q⟩ : TangentBundle (𝓡 3) M))
    (hv'0 : ∀ q, v' q ≠ 0) (hv'r : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v') :
    IsTuraevClass.degree oM heM θ v - IsTuraevClass.degree oM heM θ v' =
      (α (D (SmoothEulerStructure.mk v hvr) - D (SmoothEulerStructure.mk v' hv'r)) : ℤ) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  -- smooth adapted representatives
  obtain ⟨w, hw, hwv, hwt⟩ := exists_smooth_adapted g heM ⟨v, hv.continuous, hv0⟩
  obtain ⟨w', hw', hwv', hwt'⟩ := exists_smooth_adapted g heM ⟨v', hv'.continuous, hv'0⟩
  have hd : ∀ {a b : (q : M) → TangentSpace (𝓡 3) q},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, a q⟩ : TangentBundle (𝓡 3) M)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) →
      (∀ q, a q ≠ 0) → (∀ q, b q ≠ 0) → SmoothEulerStructure.Homologous (𝓡 3) a b →
      IsTuraevClass.degree oM heM θ a = IsTuraevClass.degree oM heM θ b := fun ha hb ha0 hb0 h =>
    integral_wedgeOne_halfChernForm_eq_of_homologous oM heM hoM hθ hα.2.1 ha ha0 hb hb0 h
  rw [← hd hw hv w.ne_zero hv0 (Quotient.exact hwv),
    ← hd hw' hv' w'.ne_zero hv'0 (Quotient.exact hwv'),
    show SmoothEulerStructure.mk v hvr = _ from hwv.symm,
    show SmoothEulerStructure.mk v' hv'r = _ from hwv'.symm]
  obtain ⟨u, hu, hu0, huw⟩ := hp.exists_pullback w.toFun hw w.ne_zero
  obtain ⟨u', hu', hu'0, huw'⟩ := hp.exists_pullback w'.toFun hw' w'.ne_zero
  -- beyond the height `R` the piece is in the tori of radius one
  set R := ∑ i, |Real.log (r i)| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hK : IsCompact {x | ρ x ≤ R} := hE.isCompact_le R
  have hfar : ∀ x, R < ρ x → ∃ i, ∃ p : ℝ × ℂ,
      ‖p.2‖ < 1 ∧ ‖p.2‖ < r i ∧ Φ x = σ i p := by
    intro x hx
    obtain ⟨i, p, hpr, hxp⟩ := hE.cover x (hR0.trans_lt hx)
    refine ⟨i, p, ?_, hpr, hxp⟩
    rw [hE.height x i p hxp hpr] at hx
    have := Finset.single_le_sum (f := fun j => |Real.log (r j)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    refine (Real.log_neg_iff (norm_pos_iff.2 ((hp.snd_ne_zero_iff g i p).1 ⟨x, hxp⟩))).1 ?_
    linarith [le_abs_self (Real.log (r i))]
  have hside : ∀ {z : Canon.NonsingularVectorField 3 M} {a : (x : P) → TangentSpace (𝓡 3) x},
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (z (σ i p) : E3) =
        -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) →
      (∀ x, a x ≠ 0) → (∀ x, differential (𝓡 3) (𝓡 3) Φ x (a x) = (z (Φ x) : E3)) →
      ∀ x ∉ {x | ρ x ≤ R}, SeibergWitten.direction he a x 2 = 0 := by
    intro z a hz ha0 haz x hx
    have hx' : R < ρ x := not_le.1 hx
    obtain ⟨i, p, hp1, hpr, hxp⟩ := hfar x hx'
    obtain ⟨c, -, hc⟩ := exists_direction_eq_smul he a (ha0 x)
    have h2 : frameCoords he x (a x) 2 = 0 :=
      (hE.frameCoords_two hp g (hR0.trans_lt hx') hpr hxp).1
        ((-Canon.tubeSign (τ i) : ℝ) : ℂ) (by
          rw [haz, hxp, hz i p hp1.le, ← map_smul]
          exact congrArg _ (by simp [tubeVector]))
    rw [hc, Pi.smul_apply, h2, smul_zero]
  have hrad : ∀ x ∉ {x | ρ x ≤ R}, ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ Φ x = σ i p ∧
      ∀ a : TangentSpace (𝓡 3) x, differential (𝓡 3) (𝓡 3) Φ x a =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) → frameCoords he x a 2 < 0 := by
    intro x hx
    obtain ⟨i, p, hp1, hpr, hxp⟩ := hfar x (not_le.1 hx)
    refine ⟨i, p, hp1, hxp, fun a ha => ?_⟩
    rw [(hE.frameCoords_two hp g (hR0.trans_lt (not_le.1 hx)) hpr hxp).2 ha]
    norm_num
  have heq : ∀ q ∉ Φ '' {x | ρ x ≤ R}, w.toFun q = w'.toFun q := by
    intro q hq
    obtain ⟨i, p, hp1, rfl⟩ : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ σ i p = q := by
      by_cases hm : q ∈ range Φ
      · obtain ⟨x, rfl⟩ := hm
        obtain ⟨i, p, hp1, -, hxp⟩ := hfar x (not_le.1 fun h => hq ⟨x, h, rfl⟩)
        exact ⟨i, p, hp1.le, hxp.symm⟩
      · rw [hp.range_eq] at hm
        simp only [mem_ofPred_eq, not_forall, not_not] at hm
        obtain ⟨i, t, rfl⟩ := hm
        exact ⟨i, (t, 0), by simp, rfl⟩
    exact (hwt i p hp1).trans (hwt' i p hp1).symm
  have hrel := Cylinder.degree_sub_eq_of_isOpenEmbedding oM oP heM hoM he ho
    hp.isLocalDiffeomorph.contMDiff hp.isOpenEmbedding hΦo hθ hα.2.1 hw w.ne_zero hw' w'.ne_zero
    isCompact_univ (fun x hx => absurd (mem_univ x) hx) (fun x hx => absurd (mem_univ x) hx)
    hu hu0 hu' hu'0 hK (hside hwt hu0 huw) (hside hwt' hu'0 huw')
    (fun x => ⟨1, one_pos, (huw x).trans (one_smul ℝ _).symm⟩)
    (fun x => ⟨1, one_pos, (huw' x).trans (one_smul ℝ _).symm⟩) hK heq
  -- the charges
  obtain ⟨C, hC, hk, γ, hγ, hdeg⟩ := hp.exists_hasCharge_degree g oP ho w hwt hu hu0 hK
    (fun x _ => ⟨1, one_pos, by rw [one_smul, huw]⟩) (hside hwt hu0 huw) hrad
  obtain ⟨C', hC', hk', γ', hγ', hdeg'⟩ := hp.exists_hasCharge_degree g oP ho w' hwt' hu' hu'0 hK
    (fun x _ => ⟨1, one_pos, by rw [one_smul, huw']⟩) (hside hwt' hu'0 huw') hrad
  obtain ⟨m, hm, hDm⟩ := hcharge w w' _ _ hk hk'
  have hαΦ : IsWindingHom (θ ∘ Φ)
      ((α.comp J).comp (integralH1.map ⟨Φ, hΦc⟩).toAddMonoidHom) :=
    hα.comp_continuousMap ⟨Φ, hΦc⟩
  have h1 := hdeg _ (hθ.comp hp.isLocalDiffeomorph.contMDiff) _ hαΦ
  have h1' := hdeg' _ (hθ.comp hp.isLocalDiffeomorph.contMDiff) _ hαΦ
  let z : Fin C.numComponents → integralH1 P := fun j => cycleClass ℤ
    (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))
  let z' : Fin C'.numComponents → integralH1 P := fun j => cycleClass ℤ
    (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ' j))
  set f : integralH1 P →+ ℤ :=
    (α.comp J).comp (integralH1.map ⟨Φ, hΦc⟩).toAddMonoidHom with hf
  have hx2 : f (∑ j, z j - ∑ j, z' j) = 2 * α (∑ j, m j • μ j) := by
    show α (J (integralH1.map ⟨Φ, hΦc⟩ (∑ j, z j - ∑ j, z' j))) = _
    rw [hμ, map_sub, ← locusCharge_eq_apply_sum hκ hC hγ (z := z) fun _ => rfl,
      ← locusCharge_eq_apply_sum hκ hC' hγ' (z := z') fun _ => rfl, ← smul_eq_mul,
      ← map_zsmul α, Finset.smul_sum]
    refine congrArg α (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.sub_apply, hm j, add_sub_cancel_left, mul_zsmul]
  rw [hrel, hDm]
  have h2 : 2 * (IsTuraevClass.degree oP he (θ ∘ Φ) u - IsTuraevClass.degree oP he (θ ∘ Φ) u') =
      ((f (∑ j, z j - ∑ j, z' j) : ℤ) : ℝ) := by
    rw [mul_sub, h1, h1', map_sub, map_sum, map_sum, Int.cast_sub, Int.cast_sum, Int.cast_sum]
  rw [hx2, Int.cast_mul, Int.cast_two] at h2
  linarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The class on the piece.**  Let two fields agree outside the image of the piece below the
height `R` and be the images of two fields of the piece somewhat beyond `R`, which are equal and
have the constant direction from `R` on.  Then they differ by the image of the class whose values
are the differences of the degrees of the fields of the piece. -/
theorem IsTubeEnds.exists_sub_eq_of_eqOn
    (hlocal : ∀ (W K : Set M), IsOpen W → IsClosed K → K ⊆ W →
      ∀ {a a' b b' : (q : M) → TangentSpace (𝓡 3) q}
        (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
        (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
        (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
        (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
        (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
          D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
            D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
    (hκb : Bijective κ) (hΦc : Continuous Φ)
    (hμ : ∀ x, J (integralH1.map ⟨Φ, hΦc⟩ x) = ∑ i, κ x i • μ i)
    (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    {v v' : (q : M) → TangentSpace (𝓡 3) q}
    (hvr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv'r : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    {u u' : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P))
    (hu'0 : ∀ x, u' x ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) {η : ℝ} (hη : 0 < η)
    (huv : ∀ x, ρ x < R + η → differential (𝓡 3) (𝓡 3) Φ x (u x) = (v (Φ x) : E3))
    (huv' : ∀ x, ρ x < R + η → differential (𝓡 3) (𝓡 3) Φ x (u' x) = (v' (Φ x) : E3))
    (hdir : ∀ x, R < ρ x → SeibergWitten.direction he u x = n₀ x)
    (huu' : ∀ x, R < ρ x → u' x = u x)
    (heq : ∀ q ∉ Φ '' {x | ρ x ≤ R}, v q = v' q) :
    ∃ x : integralH1 P,
      D (SmoothEulerStructure.mk v hvr) - D (SmoothEulerStructure.mk v' hv'r) =
        J (integralH1.map ⟨Φ, hΦc⟩ x) ∧
      ∀ (θ : P → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → ∀ α : integralH1 P →+ ℤ, IsWindingHom θ α →
        IsTuraevClass.degree oP he θ u - IsTuraevClass.degree oP he θ u' = (α x : ℤ) := by
  classical
  obtain ⟨G, a, δ, hδ, ha, ha0, hGa, hau, hahor, hGthin⟩ :=
    hE.exists_adapted_extension hp g hu hu0 hR hdir
  set K : Set M := Φ '' {x | ρ x ≤ R} with hKdef
  set W : Set M := Φ '' {x | ρ x < R + min η (1 / 4)} with hWdef
  have hKc : IsClosed K := ((hE.isCompact_le R).image hΦc).isClosed
  have hWo : IsOpen W := hp.isOpenEmbedding.isOpenMap _
    (isOpen_lt hE.contMDiff.continuous continuous_const)
  have hKW : K ⊆ W := image_mono fun x (hx : ρ x ≤ R) =>
    show ρ x < R + min η (1 / 4) by linarith [lt_min hη (by norm_num : (0 : ℝ) < 1 / 4)]
  have hGv : ∀ q ∈ W, G.toFun q = v q := by
    rintro _ ⟨x, hx, rfl⟩
    refine ((hGa x).trans ?_).trans (huv x (lt_of_lt_of_le hx (by simp)))
    rw [hau x (hx.le.trans (by simp))]
  -- the second extension is the first one changed on the core
  let G'f : (q : M) → TangentSpace (𝓡 3) q := fun q => if q ∈ K then v' q else G.toFun q
  have hG'W : ∀ q ∈ W, G'f q = v' q := fun q hq => by
    by_cases hk : q ∈ K
    · exact if_pos hk
    · rw [show G'f q = G.toFun q from if_neg hk, hGv q hq, heq q hk]
  have hG'c : Continuous fun q => (⟨q, G'f q⟩ : TangentBundle (𝓡 3) M) :=
    continuous_iff_continuousAt.2 fun q => by
      by_cases hq : q ∈ W
      · refine hv'r.1.continuousAt.congr (eventually_of_mem (hWo.mem_nhds hq) fun y hy => ?_)
        exact congrArg (Bundle.TotalSpace.mk y) (hG'W y hy).symm
      · refine G.continuous_toFun.continuousAt.congr (eventually_of_mem
          (hKc.isOpen_compl.mem_nhds fun hk => hq (hKW hk)) fun y hy => ?_)
        exact congrArg (Bundle.TotalSpace.mk y) (show G.toFun y = G'f y from (if_neg hy).symm)
  let G' : Canon.NonsingularVectorField 3 M := ⟨G'f, hG'c, fun q => by
    by_cases hk : q ∈ K
    · rw [show G'f q = v' q from if_pos hk]
      exact hv'r.2.1 q
    · rw [show G'f q = G.toFun q from if_neg hk]
      exact G.ne_zero q⟩
  let a' : (x : P) → TangentSpace (𝓡 3) x := fun x => if ρ x ≤ R then u' x else a x
  have ha'u : ∀ x, ρ x ≤ R + 1 / 4 → a' x = u' x := fun x hx => by
    by_cases h : ρ x ≤ R
    · exact if_pos h
    · rw [show a' x = a x from if_neg h, hau x hx, huu' x (not_le.1 h)]
  have ha's : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, a' x⟩ : TangentBundle (𝓡 3) P) :=
    fun x => by
      rcases lt_or_ge (ρ x) (R + 1 / 4) with hx | hx
      · refine (hu' x).congr_of_eventuallyEq ?_
        filter_upwards [(hE.contMDiff.continuous.tendsto x).eventually (eventually_lt_nhds hx)]
          with y hy
        exact congrArg (Bundle.TotalSpace.mk y) (ha'u y hy.le)
      · refine (ha x).congr_of_eventuallyEq ?_
        filter_upwards [(hE.contMDiff.continuous.tendsto x).eventually
          (eventually_gt_nhds (show R < ρ x by linarith))] with y hy
        exact congrArg (Bundle.TotalSpace.mk y) (if_neg (not_le.2 hy))
  have ha'0 : ∀ x, a' x ≠ 0 := fun x => by
    by_cases h : ρ x ≤ R
    · rw [show a' x = u' x from if_pos h]
      exact hu'0 x
    · rw [show a' x = a x from if_neg h]
      exact ha0 x
  have hG'a : ∀ x, (G' (Φ x) : E3) = differential (𝓡 3) (𝓡 3) Φ x (a' x) := fun x => by
    show (G'f (Φ x) : E3) = _
    by_cases h : ρ x ≤ R
    · rw [show a' x = u' x from if_pos h, huv' x (by linarith)]
      exact if_pos ⟨x, h, rfl⟩
    · rw [show a' x = a x from if_neg h]
      refine (if_neg ?_).trans (hGa x)
      rintro ⟨y, hy, hyx⟩
      exact h (hp.isOpenEmbedding.injective hyx ▸ hy)
  obtain ⟨δ', hδ', hδ'le, hδ'r⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ i, δ' < r i * Real.exp (-R) := by
    have h : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ ∀ i, δ' < r i * Real.exp (-R) := by
      refine eventually_mem_nhdsWithin.and ((Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_le_nhds hδ)).and (eventually_all.2 fun i => Eventually.filter_mono
          nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos (hE.pos i) (Real.exp_pos _)))))
    exact h.exists
  have hG'thin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ' → (G' (σ i p) : E3) =
      -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := by
    intro i p hpδ
    refine (if_neg ?_).trans (hGthin i p (hpδ.trans hδ'le))
    rintro ⟨y, hy, hyp⟩
    have hz := norm_pos_iff.2 ((hp.snd_ne_zero_iff g i p).1 ⟨y, hyp⟩)
    have hlt : ‖p.2‖ < r i * Real.exp (-R) := hpδ.trans_lt (hδ'r i)
    have hle : ρ y ≤ R := hy
    rw [hE.height y i p hyp (hlt.trans_le (mul_le_of_le_one_right (hE.pos i).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 hR))))] at hle
    have := Real.log_lt_log hz hlt
    rw [Real.log_mul (hE.pos i).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have hhor : ∀ x, R < ρ x → SeibergWitten.direction he u x 2 = 0 := fun x hx =>
    hE.direction_two hp g (hR.trans_lt hx) (hdir x hx)
  obtain ⟨C, hC, hk, γ, hγ, hdeg⟩ := hE.exists_hasCharge_degree_of_extension hp g oP ho hu hu0
    hR hhor hδ ha ha0 hGa hau hahor hGthin
  obtain ⟨C', hC', hk', γ', hγ', hdeg'⟩ := hE.exists_hasCharge_degree_of_extension hp g oP ho
    hu' hu'0 hR (fun x hx => (congrFun (direction_congr he (huu' x hx)) 2).trans (hhor x hx))
    hδ' ha's ha'0 hG'a ha'u
    (fun x hx => (congrFun (direction_congr he
      (show a' x = a x from if_neg (not_le.2 hx))) 2).trans (hahor x hx)) hG'thin
  obtain ⟨m, hm, hDm⟩ := hcharge G G' _ _ hk hk'
  obtain ⟨x, hx⟩ := hκb.2 m
  refine ⟨x, ?_, fun θ hθ α hα => ?_⟩
  · rw [hμ, hx, ← hDm]
    exact hlocal W K hWo hKc hKW hvr hv'r (isRelativeVectorField_nonsingular G)
      (isRelativeVectorField_nonsingular G') heq (fun q hq => (if_neg hq).symm)
      (fun q hq => (hGv q hq).symm) fun q hq => (hG'W q hq).symm
  · let z : Fin C.numComponents → integralH1 P := fun j => cycleClass ℤ
      (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))
    let z' : Fin C'.numComponents → integralH1 P := fun j => cycleClass ℤ
      (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ' j))
    have h2 : ∑ j, z j - ∑ j, z' j = (2 : ℤ) • x := hκb.1 (by
      rw [map_sub, ← locusCharge_eq_apply_sum hκ hC hγ (z := z) fun _ => rfl,
        ← locusCharge_eq_apply_sum hκ hC' hγ' (z := z') fun _ => rfl, map_zsmul, hx]
      funext i
      simp [hm i])
    have h3 : 2 * (IsTuraevClass.degree oP he θ u - IsTuraevClass.degree oP he θ u') =
        ((α ((2 : ℤ) • x) : ℤ) : ℝ) := by
      rw [← h2, mul_sub, hdeg θ hθ α hα, hdeg' θ hθ α hα, map_sub, map_sum, map_sum,
        Int.cast_sub, Int.cast_sum, Int.cast_sum]
    rw [map_zsmul, smul_eq_mul, Int.cast_mul, Int.cast_two] at h3
    linarith

end SeibergWitten.TorsionSide
