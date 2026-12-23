/-
The circles of a two-handle turned around, as an exchange on the surface of its first diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.PlainReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TripleReadings

/-!
# Official exchanges

On the surface of its first diagram the circles of a two-handle turned around are an exchange of the
second handlebody.  The paths of both diagrams are carried to paths for these circles there.

## Main results

* `RefinedNotions.isAdmissibleFamily_turned`: the circles.
* `RefinedNotions.mem_pairTuples_turned_iff`: the generators of the second diagram.
* `RefinedNotions.exists_isCarried_turned`: the path of the second diagram.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass
open RefinedNotions.SignedNaturality
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {s₀ : (reversed X₀).SpinClass}
  {s : (reversed X).SpinClass} {F : BasedSurface} {d₀ : D₀.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}

/-- **The circles of a two-handle turned around** are an exchange on the first surface. -/
theorem isAdmissibleFamily_turned (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ D₀ d₀ P) (hQ : IsDiagramPair s D d Q) (hd : 0 < D₀.genus + 1 - 1) :
    IsAdmissibleFamily (E := pointed D₀ hd) (0 : Fin 1)
      (exchangeSides (E := pointed D₀ hd) d₀ (0 : Fin 1) P Q) ![D₀.lower, D₀.upper, σ.third]
      ![0, 1, 2] := by
  have hM := areFamilies_tripleData σ.toTripleData hd
  have rel : ∀ {V : Body F} {i}, V.IsReadBy d₀ ((triple σ.toTripleData hd).curve i) →
      AreEquivalentFamilies D₀.basepoint (bodyCircles (E := pointed D₀ hd) d₀ (0 : Fin 1) V)
        ((triple σ.toTripleData hd).curve i) := fun {V i} hV =>
    hV.areEquivalentFamilies_bodyCircles (E := pointed D₀ hd) (m := (0 : Fin 1)) rfl hP.isReadOn
      ((triple σ.toTripleData hd).curve_isSmoothEmbedding i)
  exact ⟨hM, isAdmissible_triple σ hd, Fin.forall_fin_succ.2 ⟨rel (i := 0) hP.lower,
    Fin.forall_fin_succ.2 ⟨rel (i := 1) hP.upper, Fin.forall_fin_succ.2
      ⟨rel (i := 2) (isReadBy_third σ hσ hQ hd), fun i => i.elim0⟩⟩⟩⟩

/-- **The second diagram** of a two-handle turned around on the first surface. -/
theorem isDiagramMarking_turned (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ D₀ d₀ P) (hQ : IsDiagramPair s D d Q) {hd : 0 < D₀.genus + 1 - 1}
    {ha : IsDiagramFamily (pointed D₀ hd) σ.third} {hx : CurveFamily.Crosses D₀.lower σ.third} :
    IsDiagramMarking (withCircles (isDiagramFamily_lower (pointed D₀ hd)) ha hx) D
      (d₀.trans d.symm) := by
  obtain ⟨hl, hu, -, hw, -⟩ := σ.surfaceEquiv.2.1
  have hσ' : ⇑σ.surfaceEquiv.1 = d₀.trans d.symm := funext fun p =>
    d.injective ((hσ p).trans (d.apply_symm_apply _).symm)
  have he : F.IsReadOn ((pointed D₀ hd).w (0 : Fin 1)) d₀ := hP.isReadOn
  exact ⟨he.isOrientationPreservingOn hQ.isReadOn, fun _ => (congrFun hσ' _).symm.trans hw,
    hσ' ▸ hl, hσ' ▸ hu⟩

/-- **The points on the first surface** are generators of the second diagram. -/
theorem exists_carries_turned (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ D₀ d₀ P) (hQ : IsDiagramPair s D d Q) {hd : 0 < D₀.genus + 1 - 1}
    (v : (triple σ.toTripleData hd).Generator 0 2) :
    ∃ w : D.Generator, Carries σ.surfaceEquiv.1 v.1 w.1 := by
  have hf := areFamilies_tripleData σ.toTripleData hd
  obtain ⟨e, he⟩ := (isDiagramMarking_turned σ hσ hP hQ (ha := hf.isDiagramFamily 2)
    (hx := hf.crosses 0 2 (by decide))).exists_generatorEquiv
  have hσ' : ⇑σ.surfaceEquiv.1 = d₀.trans d.symm := funext fun p =>
    d.injective ((hσ p).trans (d.apply_symm_apply _).symm)
  exact ⟨e.symm v, hσ' ▸ (he _ _).2 (e.apply_symm_apply v).symm⟩

variable {n₀ : FloerVertex (reversed X₀) .hat s₀} {n : FloerVertex (reversed X) .hat s}
  (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
  {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **The generators of the second diagram** on the first surface have the label of the pair `Q`
when their structure has this pair. -/
theorem mem_pairTuples_turned_iff (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ n₀.diagram d₀ P) (hQ : IsDiagramPair s n.diagram d Q)
    {hd : 0 < n₀.diagram.genus + 1 - 1} {v : (triple σ.toTripleData hd).Generator 0 2}
    {w : n.diagram.Generator} (hv : Carries σ.surfaceEquiv.1 v.1 w.1) {t : (reversed X).SpinClass}
    (hw : w ∈ n.diagram.spinGenerators t) :
    v.1 ∈ pairTuples (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) Q n₀.diagram.lower σ.third ↔
      IsDiagramPair t n.diagram d Q := by
  have hf := areFamilies_tripleData σ.toTripleData hd
  have hσ' : ⇑σ.surfaceEquiv.1 = d₀.trans d.symm := funext fun p =>
    d.injective ((hσ p).trans (d.apply_symm_apply _).symm)
  exact mem_pairTuples_iff (E := pointed n₀.diagram hd) (m := (0 : Fin 1)) (y := v) rfl
    (isDiagramMarking_turned σ hσ hP hQ (ha := hf.isDiagramFamily 2)
      (hx := hf.crosses 0 2 (by decide))) (hσ' ▸ hv) hQ hw

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The paths of both diagrams** on the first surface. -/
theorem exists_isCarried_turned (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ n₀.diagram d₀ P) (hQ : IsDiagramPair s n.diagram d Q)
    (hR : IsUpperExchange P Q) (hd : 0 < n₀.diagram.genus + 1 - 1)
    (hd' : 0 < n.diagram.genus + 1 - 1) {ha : IsDiagramFamily (pointed n₀.diagram hd) σ.third}
    {hx : CurveFamily.Crosses n₀.diagram.lower σ.third} :
    ∃ (r : CirclePath (E := pointed n₀.diagram hd)
        (pairTuples (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) P) (isDiagramFamily_lower _)
        (isDiagramFamily_upper _) (pointed n₀.diagram hd).crosses (ownSurface n₀ hd))
      (q : CirclePath (E := pointed n₀.diagram hd)
        (pairTuples (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) Q) (isDiagramFamily_lower _) ha hx
        (ownSurface n₀ hd)),
      r.2.1 = n₀.path ∧ IntertwinesPaths σ.surfaceEquiv.1 q.2.1 n.path ∧
      IsCarried (P := pointed n₀.diagram hd) (Q := pointed n₀.diagram hd) (d₀.trans d₀.symm)
        (ownPath n₀ hd) r ∧
      ∀ t (ht : n.diagram.IsAdmissibleFor .hat t), IsDiagramPair t n.diagram d Q →
        IsCarried (P := pointed n.diagram hd') (Q := pointed n₀.diagram hd) (d.trans d₀.symm)
          (ownPath (withClass n ht) hd') q := by
  have hM := isAdmissibleFamily_turned σ hσ hP hQ hd
  have he : F.IsReadOn ((pointed n₀.diagram hd).w (0 : Fin 1)) d₀ := hP.isReadOn
  have hS {V : BodyPair F} := isSidedClass_isPairSetting (E := pointed n₀.diagram hd)
    (m := (0 : Fin 1)) (P := V) rfl he
  have hσ' : ∀ p, σ.surfaceEquiv.1 p = d₀.trans d.symm p := fun p =>
    d.injective ((hσ p).trans (d.apply_symm_apply _).symm)
  obtain ⟨-, -, -, -, -, hol⟩ := σ.surfaceEquiv.2.1
  have hm := isDiagramMarking_turned σ hσ hP hQ (ha := ha) (hx := hx)
  -- the path of the first diagram
  let r : CirclePath (E := pointed n₀.diagram hd)
      (pairTuples (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) P) (isDiagramFamily_lower _)
      (isDiagramFamily_upper _) (pointed n₀.diagram hd).crosses (ownSurface n₀ hd) :=
    (isDiagramMarking_refl (n := n₀.diagram) (hd := hd)).vertexDatum _
  let v : PairVertex (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) .hat P := ⟨_, _, _, _, _,
    hM.choose_spec.2 0, hM.choose_spec.2 1, hS.pair (isPairSetting_hat rfl hM (i := 0) (j := 1)
      (by decide) rfl rfl) (i := 0) (j := 1) (by decide) rfl rfl, _, r⟩
  have e₀ : d₀.trans d₀.symm = Diffeomorph.refl 𝓘(ℝ, ℂ) n₀.diagram.Surface ∞ :=
    Diffeomorph.ext fun p => d₀.symm_apply_apply p
  have hv : IsReadVertex n₀ (d₀.trans d₀.symm) v := isReadVertex_of_marking rfl hP
    (e₀ ▸ isDiagramMarking_refl) ⟨.refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩,
      fun p => (d₀.symm_apply_apply p).symm, isDiagramMarking_refl.intertwinesPaths n₀.path⟩
  -- the path of the second diagram
  let q' : CirclePath (E := pointed n.diagram hd') (fun _ _ => univ) (isDiagramFamily_lower _)
      (isDiagramFamily_upper _) (pointed n.diagram hd').crosses (ownSurface n hd') :=
    (isDiagramMarking_refl (n := n.diagram) (hd := hd')).vertexDatum _
  have hs : IsPairSetting (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) Q .hat
      ![n₀.diagram.lower, σ.third] {0} {1} := hS.pair (isPairSetting_hat rfl hM (i := 0) (j := 2)
    (by decide) (congrArg (bodyCircles (E := pointed n₀.diagram hd) d₀ (0 : Fin 1)) hR.lower_eq)
      rfl) (i := 0) (j := 2) (by decide) rfl rfl
  obtain ⟨q, hq⟩ := exists_isCarried_of_mdifferentiable (P := pointed n₀.diagram hd)
    (Q := pointed n.diagram hd') (Φ := d₀.trans d.symm) (Z := ownSurface n₀ hd)
    (S := pairTuples (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) Q) (S' := fun _ _ => univ)
    (hb := ha) (hab := hx) hol hσ'
    ⟨rfl, rfl, hm.orientation, fun _ _ => hm.basepoint (0 : Fin 1), hm.lower, hm.upper⟩
    (fun _ _ => trivial) ((hS.isSided hs).isDiscSetting (i := 0) (j := 1) (by simp)
      (by simp)).closed q'
  obtain ⟨κ, -, hκ, hJ⟩ := hq.path
  obtain rfl : κ = σ.surfaceEquiv.1 := Homeomorph.ext fun p => (hκ p).trans (hσ' p).symm
  let w : PairVertex (E := pointed n₀.diagram hd) d₀ (0 : Fin 1) .hat Q := ⟨_, _, _, _, _,
    hR.lower_eq ▸ hM.choose_spec.2 0, hM.choose_spec.2 2, hs, _, q⟩
  exact ⟨r, q, rfl, hJ, isCarried_ownPath (Q := pointed n₀.diagram hd) hd rfl hv, fun t ht h' =>
    isCarried_ownPath (Q := pointed n₀.diagram hd) (n := withClass n ht) hd' rfl
      (isReadVertex_of_marking (n := withClass n ht) (w := w) rfl h' hm ⟨_, hol, hσ', hJ⟩)⟩

end RefinedNotions
