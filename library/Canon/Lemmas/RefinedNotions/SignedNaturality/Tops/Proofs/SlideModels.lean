/-
The models of handleslides with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.EvenDifferentials
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FreeMoves
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FreeSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SlideCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.SlideTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides

/-!
# The models of handleslides with signs

In the quadruple of a handleslide there is, near the complex structure, one rigid triangle at the
tops and one from each generator to its small translate.  The pairs of the three families that
differ by the slide and a translate have homology without torsion, and their differentials vanish
modulo two.  So with the absolute signs the tops are cycles, and the quadruple is the model of a
move.

## Main definitions

* `RefinedNotions.SignedNaturality.IsExactModel`: quadruples with exact counts.

## Main results

* `RefinedNotions.SignedNaturality.exists_isMoveModel_of_handleslide`: the model of a handleslide.
* `RefinedNotions.SignedNaturality.IsJoinedPair.isFreePair`: joined circles have free homology.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy FurtherTheory.FloerNaturality FloerTheory.AbsoluteGrading
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A quadruple of families of circles with *exact counts* near the complex structure: the last
three families have vanishing differentials modulo two, and there is one rigid triangle at the top
corners `θ`, `θ'`, `θ''` and one from each generator of the first two families to its translate. -/
structure IsExactModel {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q) (O : Set Q.PathOn)
    (θ : Q.Generator 1 2) (θ' : Q.Generator 2 3) (θ'' : Q.Generator 1 3) : Prop where
  /-- The paths of `O` are near the complex structure. -/
  nhds : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d))
  /-- The differentials of the last three families vanish modulo two. -/
  zero (i j : Fin 4) (h : i < j) : i ≠ 0 → (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
    (Q.pair i j h.ne).hatDifferential J = 0
  /-- The first top has periodic classes of all jumps. -/
  jumps : HasPrescribedJumps Q θ
  /-- There is a rigid class at the tops. -/
  exists_class : ∃ ψ : TriangleClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2))
    (torus (range ∘ Q.curve 3)) θ.1 θ'.1 θ''.1, IsWFreeTriangle Q.w ψ ∧
      IsTriangleIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) ψ 0
  /-- The third top is the only point of its degree. -/
  eq_top (v : Q.Generator 1 3)
    (φ : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) θ''.1 v.1) :
    IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 3) φ 0 →
      IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w φ → v = θ''
  /-- There is one rigid triangle at the tops. -/
  top : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ (rigidTriangles (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
        θ.1 θ'.1 θ''.1).ncard = 1
  /-- There is one rigid triangle from each generator to its translate. -/
  exists_translate : ∃ e : Q.Generator 0 1 ≃ Q.Generator 0 3,
    HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) ∅ θ''.1 e ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard = 1

namespace IsExactModel

variable {Q : MultiDiagram 4} {Δ : MultiAnalyticData Q} {O : Set Q.PathOn} {θ : Q.Generator 1 2}
  {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3} (M : IsExactModel Δ O θ θ' θ'')
include M

/-- Exact counts make a model over the field with two elements. -/
theorem quadrupleModel : QuadrupleModel Δ ∅ O θ θ' θ'' := by
  obtain ⟨ψ, hw, hμ⟩ := M.exists_class
  obtain ⟨e, htr, hsmall⟩ := M.exists_translate
  have h0 : ∀ {i j : Fin 4} (h : i < j) (_ : i ≠ 0) (x : Q.Generator i j),
      (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
        (Q.pair i j h.ne).hatDifferential J (Finsupp.single x 1) = 0 := fun {i j} h hi x => by
    obtain ⟨U, hU, hUd, hUP⟩ := M.zero i j h hi
    exact ⟨U, hU, hUd, fun J hJ => LinearMap.congr_fun (hUP J hJ) _⟩
  exact quadrupleModel_of_parts (E := ∅) M.nhds (by simp) (fun _ _ _ => Finset.sum_empty)
    (h0 (by decide) (by decide) θ) (h0 (by decide) (by decide) θ') (h0 (by decide) (by decide) θ'')
    M.jumps hw hμ (by simp) M.eq_top
    (fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP =>
      let ⟨L, hL, h⟩ := M.top J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
      ⟨L, hL, h ▸ odd_one⟩) (by simp) htr
    fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP =>
      let ⟨L, hL, h⟩ := hsmall J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
      ⟨L, hL, fun x => h x ▸ odd_one⟩

/-- **Exact counts make a model with signs** when the last three families have free homology. -/
theorem exists_isMoveModel [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : Q.k = 1) (hQ : Q.IsAdmissible)
    (m : Fin Q.k) (hθ : θ ∈ torsionGenerators Q m 1 2) (hθ' : θ' ∈ torsionGenerators Q m 2 3)
    (hθ'' : θ'' ∈ torsionGenerators Q m 1 3)
    (hfree : ∀ i j (h : i < j), i ≠ 0 → ∀ P, Δ.IsRegularPath 3 i j h.ne P →
      (absoluteRule _ _).HasFreeHomology m i j P) :
    ∃ J, (absoluteRule _ _).IsMoveModel m Δ J θ θ' θ'' := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ψ, hw, hμ⟩ := M.exists_class
  obtain ⟨e, htr, hsmall⟩ := M.exists_translate
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ M.nhds (fun (q : Bool) i j h J => q.rec (i ≠ 0 →
    (Q.pair i j h.ne).hatDifferential J = 0) (Δ.IsRegularPath 3 i j h.ne J)) fun q i j h => by
      cases q
      · by_cases hi : i = 0
        · exact HS.holdsForGenericPath_of_forall _ fun J h => absurd hi h
        · obtain ⟨U, hU, hd, hP⟩ := M.zero i j h hi
          exact ⟨U, hU, hd, fun J hJ _ => hP J hJ⟩
      · exact Δ.holdsForGenericPath_isRegularPath hp hp' h.ne
  have hreg (i j : Fin 4) (hij : i < j) : Δ.IsRegularPath 3 i j hij.ne (J i j) :=
    (hJ i j hij).2.2 true
  have hcyc {i j : Fin 4} (hij : i < j) (hi : i ≠ 0) {x : Q.Generator i j}
      (hx : x ∈ torsionGenerators Q m i j) (y) : (absoluteRule _ _).discs m (J i j) x y = 0 :=
    discs_eq_zero_of_hasFreeHomology hk (hQ.pair hij.ne) (hreg i j hij)
      (hfree i j hij hi _ (hreg i j hij)) ((hJ i j hij).2.2 false hi) hx y
  have r01 := hreg 0 1 (by decide)
  have r12 := hreg 1 2 (by decide)
  have r23 := hreg 2 3 (by decide)
  have r13 := hreg 1 3 (by decide)
  have r03 := hreg 0 3 (by decide)
  refine ⟨J, hreg, hcyc (by decide) (by decide) hθ, hcyc (by decide) (by decide) hθ',
    hcyc (by decide) (by decide) hθ'', ?_, ?_⟩
  · obtain ⟨L, hL, hone⟩ := M.top _ (hJ 1 2 (by decide)).1 _ (hJ 2 3 (by decide)).1 _
      (hJ 1 3 (by decide)).1 r12.path r23.path r13.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) r12.path
        r23.path r13.path)
    refine ⟨L, hL, ?_, fun v hv => by_contra fun hne => hv ?_⟩
    · have := isUnit_triangles_of_ncard_eq_one (m := m) hk r12 r23 r13 hL 1 hone
      rwa [SignRule.twist_one] at this
    · exact HS.eq_top_of_rigid M.jumps hw hμ M.eq_top
        (SignRule.nonempty_rigidTriangles hk (by decide) (by decide) (by decide) hne)
  · obtain ⟨L, hL, hone⟩ := hsmall _ (hJ 0 1 (by decide)).1 _ (hJ 1 3 (by decide)).1 _
      (hJ 0 3 (by decide)).1 r01.path r13.path r03.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) r01.path
        r13.path r03.path)
    obtain ⟨-, T, -, hT⟩ := id hL
    refine ⟨L, hL, SignRule.hasUnitDiagonal_of_translate _ hk m Δ hT htr fun x => ?_⟩
    have := isUnit_triangles_of_ncard_eq_one (m := m) hk r01 r13 r03 hL 1 (hone x)
    rwa [SignRule.twist_one] at this

end IsExactModel

section Base

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)
  {a : Fin D.d → Circle → D.Surface}

/-- **The exact model of a handleslide** over a base, for all small amplitudes. -/
theorem eventually_isExactModel (hw : range D.w ⊆ K) (ha : IsDiagramFamily D a)
    (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm₀ : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {Q : Set D.Surface} (hQs : Disjoint Q B.skeleton)
    (hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q ∧
        Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c)) ∧
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible ∧
        ∀ Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3),
          ∃ O θ θ' θ'', IsExactModel Δ O θ θ' θ'' ∧
            (∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top) ∧
            θ''.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  filter_upwards [hev, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num),
    B.eventually_hasPrescribedJumps hw a,
    eventually_ncard_slideSmall B hw ha hab hzeros hadm₀ finite_empty (empty_subset _) (by simp)]
    with η ⟨hη, hc, hx, h3, htips, hQ, hadm⟩ hη' hjumps hsmall
  refine ⟨hη, hc, hx, h3, hadm, fun Δ => ?_⟩
  have hη4 : |η| ≤ 1 / 4 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  obtain ⟨θ, θ', θ'', top, hcorners, hθ, hθ'', ψ, hψ, hμ, -, htop⟩ :=
    exists_ncard_slideTop hw hη hadm htips hQ hQs
  obtain ⟨O₁, hO₁, htop⟩ := htop Δ
  obtain ⟨e, htr, O₂, hO₂, hsc⟩ := hsmall.2 hc hx h3 Δ θ'' hθ'' hadm
  obtain ⟨h12, h23, h13⟩ := B.holdsForGenericPath_tops (fun F F' y y' hy hF hF' g C C' =>
    areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
      MinusMoves.holdsForGenericPath_hatSquare
      (fun M Δ u => Δ.holdsForGenericPaths_triangleFacts (z := u))
      (hasBandModels_of_fredholm hp hp' fun _ Δ _ _ _ h₁ h₂ h₃ =>
        Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1)
      hy hF hF' g C C') hw hη' hadm Δ
  refine ⟨O₁ ∩ O₂, θ, θ', θ'', ⟨inter_mem hO₁ hO₂, fun i j h hi => ?_, hjumps hc hx h3 θ,
    ⟨ψ, hψ, hμ⟩, fun v φ => B.eq_top_core_translate hw hη.1.ne' hη4 hθ'' v φ,
    fun J₁ m₁ J₂ m₂ J₃ m₃ => htop J₁ m₁.1 J₂ m₂.1 J₃ m₃.1,
    e, htr, fun J₁ m₁ J₂ m₂ J₃ m₃ => hsc J₁ m₁.2 J₂ m₂.2 J₃ m₃.2⟩, ⟨top, hcorners, hθ⟩, hθ''⟩
  have key : ∀ i j : Fin 4, i < j → i ≠ 0 → i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3 ∨ i = 1 ∧ j = 3 := by
    decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key i j h hi
  exacts [h12, h23, h13]

end Base

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} (hk : E.k = 1)
include hk

/-- **The model of a handleslide** with the absolute signs, for circles isotopic to given ones. -/
theorem exists_isMoveModel_of_handleslide {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (hδ' : HasProductDegree δ) {v c c' : Fin E.d → Circle → E.Surface} (h : IsJoinedPair E v c)
    (h' : IsJoinedPair E v c') (hs : IsSmoothHandleslide (range E.w) c c') (m : Fin E.k) :
    ∃ (b : Fin 4 → Fin E.d → Circle → E.Surface) (hA : AreFamilies E b), IsBlock hA.multi ∧
      IsSmoothCircleIsotopy (range E.w) v (b 0) ∧ IsSmoothCircleIsotopy (range E.w) c (b 1) ∧
      IsSmoothCircleIsotopy (range E.w) c' (b 2) ∧
      ∀ Δ : MultiAnalyticData hA.multi, ∃ J θ θ' θ'',
        (absoluteRule _ _).IsMoveModel (Q := hA.multi) m Δ J θ θ' θ'' ∧
        θ ∈ torsionGenerators hA.multi m 1 2 ∧ θ' ∈ torsionGenerators hA.multi m 2 3 ∧
        δ (hA.multi.pair 1 2 (by decide)) θ = (E.d : ℚ) / 2 ∧
        δ (hA.multi.pair 2 3 (by decide)) θ' = (E.d : ℚ) / 2 := by
  let D := withCircles h.lower h.upper h.crosses
  let D' := withCircles h'.lower h'.upper h'.crosses
  obtain ⟨B, hB, hcore, hslid⟩ := exists_slideBase_of_slide (D := D) (D' := D') (z := ∅) (z' := ∅)
    (Diffeomorph.refl 𝓘(ℂ) E.Surface ∞) (by simp) (image_id _) (by simp)
    (show IsSmoothHandleslide (range E.w ∪ ((∅ : Finset E.Surface) : Set E.Surface)) c c' by
      simpa using hs)
  obtain ⟨a, Q, ha, i₀, hab, -, -, hzeros, -, hKa, hadm₀, -, hQs, hev⟩ :=
    B.exists_firstFamily ((finite_range D'.w).union (Finset.finite_toSet _)) subset_union_left hcore
      hslid (disjoint_avoid_lower (D := D) (D' := D') (z := ∅) (Diffeomorph.refl 𝓘(ℂ) E.Surface ∞)
        (by simp) (by simp) rfl) (X := ∅) finite_empty
  obtain ⟨η, hη, hF, hX, h3, hadm, hmodel⟩ := (eventually_isExactModel B subset_union_left ha hab
    hzeros hadm₀ hQs hev).exists
  replace i₀ : IsSmoothCircleIsotopy (range E.w) v a := isSmoothCircleIsotopy_mono i₀
    subset_union_left
  have i₁ : IsSmoothCircleIsotopy (range E.w) c B.coreCurve := isSmoothCircleIsotopy_mono hB
    subset_union_left
  have i₂ : IsSmoothCircleIsotopy (range E.w) c' B.slidFamily :=
    isSmoothCircleIsotopy_mono B.isSmoothCircleIsotopy_slidFamily subset_union_left
  have hη1 : |(0 : ℝ)| + |η| < 1 := by
    rw [abs_zero, zero_add, abs_of_pos hη.1]
    linarith [hη.2]
  have i₃ : IsSmoothCircleIsotopy (range E.w) B.coreCurve (B.translateCurve η) :=
    isSmoothCircleIsotopy_mono (B.isSmoothCircleIsotopy_translateCurve (by simpa using hη1))
      subset_union_left
  have hA := AreFamilies.of_withCircles (E := E) (ha := h'.lower) (hb := h'.upper)
    (hx := h'.crosses) (c := B.families a η) ⟨by norm_num, hF, hX,
      fun _ _ _ => circleSet_inter_eq_empty (familiesQuadruple _ _ hF hX h3)⟩
  have hsys := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  have j₁ : MOV.SystemsJoined (range E.w) v B.coreCurve :=
    h.joined.tail ⟨hsys h.upper, hsys (hA.isDiagramFamily 1), .inl i₁⟩
  have hjoin : ∀ i, MOV.SystemsJoined (range E.w) v (B.families a η i) := fun i => by
    fin_cases i
    exacts [.single ⟨hsys h.lower, hsys (hA.isDiagramFamily 0), .inl i₀⟩, j₁,
      h'.joined.tail ⟨hsys h'.upper, hsys (hA.isDiagramFamily 2), .inl i₂⟩,
      j₁.tail ⟨hsys (hA.isDiagramFamily 1), hsys (hA.isDiagramFamily 3), .inl i₃⟩]
  have hB' : IsBlock hA.multi := ⟨hk, hadm, fun i j => (hjoin i).symm.trans (hjoin j)⟩
  -- the last three families form free pairs
  have free : ∀ {i j : Fin 4} (hij : i ≠ j) {b b' : Fin E.d → Circle → E.Surface},
      IsJoinedPair E b b' → IsFreePair E b b' →
      IsSmoothCircleIsotopy (range E.w) b (B.families a η i) →
      IsSmoothCircleIsotopy (range E.w) b' (B.families a η j) →
        IsFreePair E (B.families a η i) (B.families a η j) := fun hij _ _ hb hf k k' =>
    ((isStepProperty_isFreePair hk).iff_of_isotopy hk hb (isJoinedPair_of_isBlock hA hB' hij) k
      k').1 hf
  have back := fun {b b' b'' : Fin E.d → Circle → E.Surface}
      (k : IsSmoothCircleIsotopy (range E.w) b b') (k' : IsSmoothCircleIsotopy (range E.w) b b'') =>
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm k) k'
  have f₁₂ : IsFreePair E (B.families a η 1) (B.families a η 2) := by
    obtain ⟨b, b', hb, k, k', hf⟩ := exists_isFreePair_of_handleslide hk h.upper h'.upper hs
    exact free (by decide) hb hf (back k i₁) (back k' i₂)
  have i₁₃ := MOV.isSmoothCircleIsotopy_trans i₁ i₃
  have f₂₃ : IsFreePair E (B.families a η 2) (B.families a η 3) := by
    obtain ⟨b, b', hb, k, k', hf⟩ := exists_isFreePair_of_handleslide hk h'.upper h.upper
      (MOV.isSmoothHandleslide_symm hs)
    exact free (by decide) hb hf (back k i₂) (back k' i₁₃)
  have f₁₃ : IsFreePair E (B.families a η 1) (B.families a η 3) := by
    obtain ⟨b, b', hb, k, k', hf⟩ := exists_isFreePair_translate hk h.upper
    exact free (by decide) hb hf (MOV.isSmoothCircleIsotopy_trans k i₁)
      (MOV.isSmoothCircleIsotopy_trans k' i₁₃)
  refine ⟨_, hA, hB', i₀, i₁, i₂, fun Δ => ?_⟩
  obtain ⟨O, θ, θ', θ'', M, ⟨top, htop, hθ⟩, hθ''⟩ := hmodel Δ
  -- the degrees of the tops
  obtain ⟨ht, hd⟩ := hB'.degree_corner_of_quadrupleModel hδ hδ' M.quadrupleModel
    (B.isTopOfDegree_of_isTopCorners hη subset_union_left hF hX h3 htop hθ) fun x y hx ht => by
      have key := hδ.slide E h'.lower h'.upper h'.crosses B η a top hA.isDiagramFamily hX hk
        subset_union_left hη htop (h3 0 1 2 (by decide) (by decide) (by decide))
        ⟨c, c', h.upper, h'.upper, i₁, hs, i₂⟩ x y 0 0 hx (hθ ▸ ht)
      exact sub_eq_zero.1 (key.trans (by norm_num))
  have hG : IsBandFamily (range E.w) B.band := ⟨B.isBandFamily.isBand,
    B.isBandFamily.eq_of_apply_eq, fun i p hp hw => B.isBandFamily.notMem i p hp (.inl hw)⟩
  have hne : (0 : ℝ × ℝ) ≠ (0, η) := fun e => hη.1.ne (congrArg Prod.snd e)
  obtain ⟨gr, -, -, hgr, -⟩ := exists_top_of_lower_upper (E := hA.multi.pair 1 3 (by decide)) hk hG
    (v := 0) (v' := (0, η)) (by simp) hη1 hne rfl rfl
  have hd'' : δ (hA.multi.pair 1 3 (by decide)) θ'' = (E.d : ℚ) / 2 :=
    degree_top_of_waves hδ (E := hA.multi.pair 1 3 (by decide)) hk hG (v := 0) (v' := (0, η))
      (by simp) hη1 hne rfl rfl hθ''
  have hθt := (isTorsionAt_iff_isTorsionGenerator (E := hA.multi.pair 1 2 (by decide)) hk m θ).1 ht
  have ht'' : θ'' ∈ torsionGenerators hA.multi m 1 3 :=
    (isTorsionAt_iff_isTorsionGenerator (E := hA.multi.pair 1 3 (by decide)) hk m θ'').1
      fun k hd => by
        have := (hgr _ _ _).1 hd
        omega
  obtain ⟨ψ, -⟩ := M.exists_class
  have hθt' := (mem_torsionGenerators_iff_lower (D := hA.multi) hk m (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) (T := univ)
    (fun a _ b _ => windingSpan_eq_of_systemsJoined (hB'.joined a b)) (mem_univ _) (mem_univ _) hθt
    ψ).2 ht''
  have key : ∀ i j : Fin 4, i < j → i ≠ 0 → i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3 ∨ i = 1 ∧ j = 3 := by
    decide
  obtain ⟨J, hJ⟩ := M.exists_isMoveModel hk hadm m hθt hθt' ht'' fun i j hij hi P hP =>
    (isFreePair_iff hA hk (hadm.pair hij.ne) m hP).1 (by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key i j hij hi
      exacts [f₁₂, f₂₃, f₁₃])
  obtain ⟨K, -, hu, -⟩ := hJ.product
  have e := (SignRule.degree_of_triangles_ne_zero (hij := by decide) (hjl := by decide)
    (hil := by decide) hB' hδ' hθt hθt' hu.ne_zero).2
  exact ⟨J, θ, θ', θ'', hJ, hθt, hθt', hd, by linarith⟩

/-- **Moves keep free pairs.** -/
theorem isMoveProperty_isFreePair : IsMoveProperty E (IsFreePair E) where
  toIsStepProperty := isStepProperty_isFreePair hk
  translate := exists_isFreePair_translate hk
  slide {v c c'} p p' hs := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
    let m : Fin E.k := ⟨0, by omega⟩
    obtain ⟨b, hA, hB, i₀, i₁, i₂, hM⟩ := exists_isMoveModel_of_handleslide hk hδ hδ' p' p
      (MOV.isSmoothHandleslide_symm hs) m
    have q := fun {i j : Fin 4} (hij : i ≠ j) => isJoinedPair_of_isBlock hA hB hij
    refine ⟨b 0, b 2, b 1, q (by decide), q (by decide), i₀, i₂, i₁, fun hf => ?_⟩
    obtain ⟨Δ⟩ := hA.multi.nonempty_multiAnalyticData
    obtain ⟨J, θ, θ', θ'', M, hθ, hθ', -, -⟩ := hM Δ
    have hσ := isLawful_twist_absoluteRule (D := hA.multi) 1 m
    rw [SignRule.twist_one] at hσ
    exact (isFreePair_iff hA hk (hB.isAdmissible.pair (by decide)) m (M.path 0 1 (by decide))).2
      (M.hasFreeHomology hσ hB hθ hθ' ((isFreePair_iff hA hk (hB.isAdmissible.pair (by decide)) m
        (M.path 0 2 (by decide))).1 hf))

/-- **Joined circles have free homology** with the absolute signs. -/
theorem IsJoinedPair.isFreePair {a c : Fin E.d → Circle → E.Surface} (h : IsJoinedPair E a c) :
    IsFreePair E a c :=
  (isMoveProperty_isFreePair hk).of_isJoinedPair hk h

end RefinedNotions.SignedNaturality
