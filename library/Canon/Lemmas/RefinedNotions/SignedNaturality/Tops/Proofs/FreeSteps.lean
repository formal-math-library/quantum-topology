/-
Short steps keep the homology of circles free.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.ExistingSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.TurnedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BandModels
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FreePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairProperties
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners

/-!
# Free pairs and short steps

Whether the homology of two families of circles has torsion depends on the circles alone, and the
families in the other order have the transposed complex.  In the model of a short step the new
circles have free homology exactly when the old ones have.

## Main results

* `RefinedNotions.SignedNaturality.hasFreeHomology_reverse`: the families in the other order.
* `RefinedNotions.SignedNaturality.IsFreePair.of_range_eq`: the same circles.
* `RefinedNotions.SignedNaturality.IsWitnessedStep.exists_isMoveModel`: the model of a short step.
* `RefinedNotions.SignedNaturality.isStepProperty_isFreePair`: short steps.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FurtherProofs.FloerNaturality
open FarFloer.Signs
open FurtherTheory.FloerNaturality (exists_hasProductDegree isTorsionAt_iff_isTorsionGenerator)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FloerTheory.BorderedUniqueness (torus_eq_of_perm)
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Circles

variable {E : PointedDiagram} {n : ℕ} {c c' : Fin n → Fin E.d → Circle → E.Surface}
  (hF : AreFamilies E c) (hF' : AreFamilies E c') {π : Fin n → Equiv.Perm (Fin E.d)}
  (hπ : ∀ i k, (range ∘ c' i) k = (range ∘ c i) (π i k)) {i j : Fin n}

/-- The identity carries every point to itself. -/
theorem carries_refl (x : SymmetricProductSpace E.Surface E.d) :
    Carries (Homeomorph.refl E.Surface) x x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨p, Equiv.refl _, rfl, rfl⟩

/-- The identity intertwines every path with itself. -/
theorem intertwinesPaths_refl
    (P : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)) :
    IntertwinesPaths (Homeomorph.refl E.Surface) P P :=
  ⟨id, carries_refl, fun r _ x v => by rw [mfderiv_id]; rfl⟩

include hF hF' hπ in
/-- **The same circles** have the same signs of discs, up to signs of the points. -/
theorem exists_hasCarriedSigns_of_perm (hij : i ≠ j) :
    ∃ ε, HasCarriedSigns (Homeomorph.refl E.Surface) (c i) (c j) (classTwist 1 ∅) ε (c' i) (c' j)
      (classTwist 1 ∅) := by
  have : NeZero E.d := ⟨E.d_pos.ne'⟩
  have key : ∀ {c : Fin n → Fin E.d → Circle → E.Surface} (hF : AreFamilies E c),
      IsSmoothFamily (c i) ∧ IsSmoothFamily (c j) ∧ CurveFamily.Crosses (c i) (c j) := fun hF =>
    ⟨(areCrossing_curve hF.multi).isSmoothFamily i, (areCrossing_curve hF.multi).isSmoothFamily j,
      hF.crosses i j hij⟩
  exact exists_hasCarriedSigns rfl ⟨mdifferentiable_id, mdifferentiable_id⟩ (key hF) (key hF')
    (fun k => (hπ i k).trans (image_id _).symm) (fun k => (hπ j k).trans (image_id _).symm) .rfl
    .rfl id fun h => absurd h (notMem_empty _)

/-- The signed numbers of discs for the same circles differ by signs at the generators. -/
theorem exists_discs_generatorOfPerm (hij : i ≠ j) (m : Fin E.k) :
    ∃ ε : hF.multi.Generator i j → ℤˣ, ∀ P : hF.multi.PathOn,
      IsTamedPath (torus (range ∘ c i)) (torus (range ∘ c j)) P → ∀ x y,
        (absoluteRule _ _).discs (D := hF'.multi) m P (generatorOfPerm hF hF' hπ i j hij x)
          (generatorOfPerm hF hF' hπ i j hij y) =
            ε x * ε y * (absoluteRule _ _).discs (D := hF.multi) m P x y := by
  obtain ⟨ε, hε⟩ := exists_hasCarriedSigns_of_perm hF hF' hπ hij
  refine ⟨ε, fun P hP x y => ?_⟩
  have := hε.discCount_eq hP (by rwa [torus_eq_of_perm (hπ i), torus_eq_of_perm (hπ j)])
    (intertwinesPaths_refl P) (x := x) (y := y) (x' := generatorOfPerm hF hF' hπ i j hij x)
    (y' := generatorOfPerm hF hF' hπ i j hij y) (carries_refl x.1) (carries_refl y.1) (w := E.w m)
    rfl
  rwa [SignRule.twist_classTwist_empty] at this

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

include hF hF' hπ in
/-- Free homology for the same circles. -/
theorem hasFreeHomology_of_perm (hij : i ≠ j) {m : Fin E.k} {Δ : MultiAnalyticData hF.multi}
    {P : hF.multi.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (h : (absoluteRule _ _).HasFreeHomology (D := hF.multi) m i j P) :
    (absoluteRule _ _).HasFreeHomology (D := hF'.multi) m i j P := by
  have : Finite (hF.multi.Generator i j) := (hF.multi.pair i j hij).finite_generator
  have : Finite (hF'.multi.Generator i j) := (hF'.multi.pair i j hij).finite_generator
  obtain ⟨ε, hε⟩ := exists_discs_generatorOfPerm hF hF' hπ hij m
  have ht := isTamedPath_of_isPath (A := Δ.pairData i j hij) hP.path
  let e : torsionGenerators hF.multi m i j ≃ torsionGenerators hF'.multi m i j :=
    (generatorOfPerm hF hF' hπ i j hij).subtypeEquiv fun x =>
      (isTorsionGenerator_perm_iff (hπ i) (hπ j) (generatorOfPerm hF hF' hπ i j hij)
        (fun _ => rfl) x).symm
  have h₁ := isTorsionFree_of_transpose (.refl _) (.refl _) 1 1
    (c' := fun y x : torsionGenerators hF.multi m i j =>
      (absoluteRule _ _).discs (D := hF.multi) m P x.1 y.1) (fun x y => by simp) h
  exact isTorsionFree_of_transpose e e (fun x => ε x.1) (fun x => ε x.1)
    (fun x y => (hε P ht y.1 x.1).trans (by ring)) h₁

end Circles

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Free homology of the families in the other order.** -/
theorem hasFreeHomology_reverse {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k}
    {i j : Fin N} {hij : i ≠ j} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (h : (absoluteRule _ _).HasFreeHomology m i j P) :
    (absoluteRule _ _).HasFreeHomology m j i fun s => P (1 - s) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j i) := (D.pair j i hij.symm).finite_generator
  obtain ⟨μ, ν, hμ⟩ := exists_disc_turnDisc D hij
  have ht := isTamedPath_of_isPath (A := Δ.pairData i j hij) hP.path
  let e : torsionGenerators D m i j ≃ torsionGenerators D m j i :=
    Equiv.subtypeEquiv ⟨swapGenerator, swapGenerator, fun _ => rfl, fun _ => rfl⟩ fun x =>
      (swapGenerator_mem_torsionGenerators_iff m hij).symm
  refine isTorsionFree_of_transpose e e (fun x => μ x.1) (fun x => ν x.1) (fun x y => ?_) h
  have := SignRule.discCount_reverse (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.transverse i j hij) (absoluteRule _ _) (hμ ht (x := x.1) (y := y.1)) (D.w m)
  exact this.trans (by push_cast; rfl)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The tops of waves are torsion generators. -/
theorem bandTop_mem_torsionGenerators {D : PointedDiagram} {Q' Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ} (h : IsBandModel D Q' Q G v)
    (hk : D.k = 1) (m : Fin D.k) {l l' : Fin 3} (hl : l.succ ≠ l'.succ) :
    bandTop h l l' ∈ torsionGenerators (bandQuadruple h) m l.succ l'.succ := by
  obtain ⟨gr, -, -, hgr, -⟩ := exists_top_of_lower_upper
    (E := (bandQuadruple h).pair l.succ l'.succ hl) hk h.bands_w (h.small l) (h.small l')
    (h.wave_ne fun e => hl (congrArg _ e)) rfl rfl
  refine (isTorsionAt_iff_isTorsionGenerator (E := (bandQuadruple h).pair l.succ l'.succ hl) hk m
    _).1 fun k hd => ?_
  have := (hgr _ _ _).1 hd
  omega

variable {E : PointedDiagram} {a c c' : Fin E.d → Circle → E.Surface}

/-- **Free pairs depend on the circles alone.** -/
theorem AreFree.of_range_eq {c c' : Fin 2 → Fin E.d → Circle → E.Surface} (h : AreFree E c)
    (hd : ∀ i, IsDiagramFamily E (c' i)) (hr : ∀ i, range (range ∘ c' i) = range (range ∘ c i)) :
    AreFree E c' := by
  obtain ⟨hF, hf⟩ := h
  obtain ⟨π, hπ⟩ := hF.exists_perm hd hr
  have hF' := hF.of_range_eq hd hr
  exact ⟨hF', fun m Δ P hP => hasFreeHomology_of_perm hF hF' hπ (by decide)
    (isRegularPath_dataOfPerm hF hF' hπ hP)
    (hf m (dataOfPerm hF hF' hπ Δ) P (isRegularPath_dataOfPerm hF hF' hπ hP))⟩

/-- Free pairs with the same circles. -/
theorem IsFreePair.of_range_eq (h : IsFreePair E a c) {a' c' : Fin E.d → Circle → E.Surface}
    (ha : IsDiagramFamily E a') (hc : IsDiagramFamily E c')
    (ea : range (range ∘ a') = range (range ∘ a)) (ec : range (range ∘ c') = range (range ∘ c)) :
    IsFreePair E a' c' :=
  AreFree.of_range_eq h (Fin.forall_fin_two.2 ⟨ha, hc⟩) (Fin.forall_fin_two.2 ⟨ea, ec⟩)

/-- **The model of a short step** with the absolute signs, for the same circles. -/
theorem IsWitnessedStep.exists_isMoveModel {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : E.k = 1)
    (h : IsWitnessedStep E a c c') (hj : MOV.SystemsJoined (range E.w) a c) (m : Fin E.k) :
    ∃ (b : Fin 4 → Fin E.d → Circle → E.Surface) (hA : AreFamilies E b), IsBlock hA.multi ∧
      range (range ∘ b 0) = range (range ∘ a) ∧ range (range ∘ b 1) = range (range ∘ c) ∧
      range (range ∘ b 2) = range (range ∘ c') ∧
      ∀ Δ : MultiAnalyticData hA.multi, ∃ J θ θ' θ'',
        (absoluteRule _ _).IsMoveModel (Q := hA.multi) m Δ J θ θ' θ'' ∧
        θ ∈ torsionGenerators hA.multi m 1 2 ∧ θ' ∈ torsionGenerators hA.multi m 2 3 ∧
        δ (hA.multi.pair 1 2 (by decide)) θ = (E.d : ℚ) / 2 ∧
        δ (hA.multi.pair 2 3 (by decide)) θ' = (E.d : ℚ) / 2 := by
  obtain ⟨Q, G, r, hr, hr1, hQ, hwit, hG, h0, h1, hoff⟩ := h.exists_bands
  have hG' : IsBandFamily (range E.w ∪ ↑(∅ : Finset E.Surface) ∪ Q) G := by simpa using hG
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel
    (D := withCircles h.lower h.left h.crosses_left) ⟨h.left.1, h.left.2, h.left.3, h.left.4⟩
    ⟨h.right.1, h.right.2, h.right.3, h.right.4⟩ h.crosses_left h.crosses_right hQ hwit hG' h0 hr
    hr1 h1 hoff
  obtain ⟨η, hη', hη⟩ := ((eventually_isMoveModel (D := withCircles h.lower h.left h.crosses_left)
    hk m hr hη₀ hφ (by simp) hb).and (Ioo_mem_nhdsGT hη₀)).exists
  have hM := hη' hη
  generalize hb η hη = M at hM
  have e0 : range (range ∘ bandCurve G 0) = range (range ∘ c) := congrArg range (funext fun i =>
    (hG.range_bandCurve_zero i).trans (h0 i).symm)
  have e1 : range (range ∘ bandCurve G (r, 0)) = range (range ∘ c') :=
    (congrArg range (funext (range_eq_bandCurve hG h1))).symm
  have hF := (areFamilies_bandQuadruple M).of_withCircles
  have top : ∀ {l l' : Fin 3} (hl : l.succ ≠ l'.succ),
      δ ((bandQuadruple M).pair l.succ l'.succ hl) (bandTop M l l') = (E.d : ℚ) / 2 := fun hl =>
    degree_top_of_waves hδ (E := (bandQuadruple M).pair _ _ hl) hk M.bands_w (M.small _) (M.small _)
      (M.wave_ne fun e => hl (congrArg _ e)) rfl rfl rfl
  refine ⟨_, hF, isBlock_bandQuadruple M hk
    (hj.trans (systemsJoined_of_range_eq hk h.left (hF.isDiagramFamily 1) e0)), rfl, e0, e1,
    fun Δ => ?_⟩
  obtain ⟨J, hJ⟩ := hM Δ
  exact ⟨J, _, _, _, hJ, bandTop_mem_torsionGenerators M hk m (l := 0) (l' := 1) (by decide),
    bandTop_mem_torsionGenerators M hk m (l := 1) (l' := 2) (by decide),
    top (l := 0) (l' := 1) (by decide), top (l := 1) (l' := 2) (by decide)⟩

/-- **The old circles** of a short step form a free pair when the new ones do. -/
theorem IsWitnessedStep.isFreePair (hk : E.k = 1) (h : IsWitnessedStep E a c c')
    (hj : MOV.SystemsJoined (range E.w) a c) (hf : IsFreePair E a c') : IsFreePair E a c := by
  obtain ⟨δ, hδ, -⟩ := exists_hasProductDegree
  let m : Fin E.k := ⟨0, hk ▸ one_pos⟩
  obtain ⟨b, hF, hB, e, e0, e1, hM⟩ := h.exists_isMoveModel hδ hk hj m
  obtain ⟨Δ⟩ := hF.multi.nonempty_multiAnalyticData
  obtain ⟨J, θ, θ', θ'', hJ, hθ, hθ', -, -⟩ := hM Δ
  have hσ := isLawful_twist_absoluteRule (D := hF.multi) 1 m
  rw [SignRule.twist_one] at hσ
  exact ((isFreePair_iff hF hk (hB.isAdmissible.pair (by decide)) m (hJ.path 0 1 (by decide))).2
    (hJ.hasFreeHomology hσ hB hθ hθ' ((isFreePair_iff hF hk (hB.isAdmissible.pair (by decide)) m
      (hJ.path 0 2 (by decide))).1 (hf.of_range_eq (hF.isDiagramFamily 0) (hF.isDiagramFamily 2)
        e e1)))).of_range_eq h.lower h.left e.symm e0.symm

/-- **The pair in the other order.** -/
theorem IsFreePair.symm (hk : E.k = 1) (hj : IsJoinedPair E a c) (h : IsFreePair E a c) :
    IsFreePair E c a := by
  obtain ⟨hF, hf⟩ := h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨Δ⟩ := MultiDiagram.nonempty_multiAnalyticData hF.multi
  obtain ⟨P, hP, -⟩ := exists_isRegularPath_common Δ Δ h10.symm
  exact (isFreePair_iff hF hk (i := 1) (j := 0) (hij := h10) hj.symm.isAdmissible ⟨0, hk ▸ one_pos⟩
    (isRegularPath_reverse hP)).2 (hasFreeHomology_reverse hP (hf _ Δ P hP))

/-- **Short steps keep free pairs.** -/
theorem isStepProperty_isFreePair (hk : E.k = 1) : IsStepProperty E (IsFreePair E) := by
  have key : ∀ {a c c' : Fin E.d → Circle → E.Surface}, IsWitnessedStep E a c c' →
      IsJoinedPair E a c → IsFreePair E a c → IsJoinedPair E a c' ∧ IsFreePair E a c' := by
    intro a c c' h hj hf
    obtain ⟨hF, hB⟩ := h.exists_isBlock hk hj.joined
    exact ⟨isJoinedPair_of_isBlock hF hB (i := 0) (j := 2) (by decide),
      h.symm.isFreePair hk (hj.joined.trans (h.joined hk)) hf⟩
  exact ⟨fun _ hj' ea ec h => h.of_range_eq hj'.lower hj'.upper ea ec,
    fun h hj hf => (key h hj hf).2, fun h hj hf =>
      have ⟨hj', hf'⟩ := key h hj.symm (hf.symm hk hj)
      hf'.symm hk hj'⟩

end RefinedNotions.SignedNaturality
