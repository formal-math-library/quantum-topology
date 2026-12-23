/-
Bend morphisms of theories of necks and changes of the upper circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendExistence
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.CommonBends
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.TurnedBends

/-!
# Bend morphisms and changes of the upper circles

A disc is off three families `a, b, b'` of circles, and the model surface has one handle more there.
With the thin triple of the torus, whose first two circles are the standard ones, the new families
are again three families.  Over short necks changes and exchanges of the upper circles commute with
the maps `x ↦ x × {c}`.  So they commute with the bend morphisms.

## Main definitions

* `RefinedNotions.SignedNaturality.IsBentTurn`: the changes or exchanges for the new families are one
  morphism.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.comp_eq_of_isBentTurn`: changes and exchanges.
* `RefinedNotions.SignedNaturality.NeckTheory.upperHom_comp_of_isBendHom`: changes of the upper
  circles.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {M N : NeckPlace E} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {K : CircleTheory f m C} {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K')
  {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ b₂ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' b₂' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (hB₂ : N.Bends hc m S₂ Q₂ a₀ b₂ S₂' Q₂' a₀' b₂') (hQ₂' : IsSidedClass (E := N.model hc) m S₂' Q₂')
  (hR₂' : HasReferences (E := N.model hc) m Q₂' a₀' b₂')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'} {a : Fin 3 → CircleFamily E}
  (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))

variable (K') in
/-- The families `a`, with the circles `δ` of the torus, have changes or exchanges of the upper
circles, and these are the morphism `g` after the identifications. -/
structure IsBentTurn {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (g : K'.complex v ⟶ K'.complex v') : Prop where
  /-- The first two families are a setting. -/
  fst : Q' f ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1)] {0} {1}
  /-- The first and the last family are a setting. -/
  snd : Q₂' f ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 2) (δ 2)] {0} {1}
  /-- The morphism is the change or exchange. -/
  exists_isTurn : ∀ {X : MarkedSurface (N.model hc).Surface}
    (r : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
      ((H.addCircle N hc ha hδ).isDiagramFamily 1)
      ((H.addCircle N hc ha hδ).crosses 0 1 (by decide)) X)
    (q : CirclePath (E := N.model hc) S₂' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
      ((H.addCircle N hc ha hδ).isDiagramFamily 2)
      ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X) {ra rb hs ra' rb' hs'},
    ∃ t, K'.IsTurn r q t ∧ (K'.vertexIso hQ' hR' ⟨_, _, _, _, _, ra, rb, hs, X, r⟩ v).hom ≫ g =
      t ≫ (K'.vertexIso hQ₂' hR₂' ⟨_, _, _, _, _, ra', rb', hs', X, q⟩ v').hom

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hB in
/-- The tuples of points for circles on the torus to which an isotopy carries the coordinate
circles, with any parameters. -/
theorem areTuplesAbove_of_range_eq (hS' : DependsOnCircles S') {i j : Fin 3} (hij : i ≠ j)
    (ra : AreEquivalentFamilies (E.w m) a₀ (a i)) (rb : AreEquivalentFamilies (E.w m) b₀ (a j))
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    {ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hρ : IsTorusMotion ρ)
    (hα : range (δ i) = ρ '' range torusLower) (hβ : range (δ j) = ρ '' range torusUpper) :
    AreTuplesAbove H ha hδ i j S S' := by
  intro x p hp
  obtain ⟨h₁, h₂, h₃⟩ := N.isDiagramFamily_addCircle hc (H.isDiagramFamily i) (H.isDiagramFamily j)
    (H.crosses i j hij) (ha i) (ha j)
  have e₁ : (N.torusMotion hc hρ).family (N.addCircle hc (a i) torusLower) =
      N.addCircle hc (a i) (ρ ∘ torusLower) :=
    N.family_addCircle hc hρ (ha i) fun t => (mk_notMem_torusCoord_source t).1
  have e₂ : (N.torusMotion hc hρ).family (N.addCircle hc (a j) torusUpper) =
      N.addCircle hc (a j) (ρ ∘ torusUpper) :=
    N.family_addCircle hc hρ (ha j) fun t => (mk_notMem_torusCoord_source t).2
  have H' := H.addCircle N hc ha hδ
  have k := hB.mem_iff (ha i) (ha j) (H.isDiagramFamily i) (H.isDiagramFamily j) (H.crosses i j hij)
    hρ hρ hρ (range_comp ..).symm (range_comp ..).symm ra rb x.1 x.2 p (by
      rwa [range_comp, range_comp, ← hα, ← hβ])
  have r₁ : range (range ∘ N.addCircle hc (a i) (ρ ∘ torusLower)) =
      range (range ∘ N.addCircle hc (a i) (δ i)) := congrArg range
    (funext (N.range_addCircle hc (a i) ((range_comp _ _).trans hα.symm)))
  have r₂ : range (range ∘ N.addCircle hc (a j) (ρ ∘ torusUpper)) =
      range (range ∘ N.addCircle hc (a j) (δ j)) := congrArg range
    (funext (N.range_addCircle hc (a j) ((range_comp _ _).trans hβ.symm)))
  have d₁ := e₁ ▸ (N.torusMotion hc hρ).isDiagramFamily h₁
  have d₂ := e₂ ▸ (N.torusMotion hc hρ).isDiagramFamily h₂
  have d₃ := (N.torusMotion hc hρ).crosses h₁ h₂ h₃
  rw [e₁, e₂] at d₃
  exact Iff.trans ⟨fun h => hS' (H'.isDiagramFamily i) (H'.isDiagramFamily j) d₁ d₂
    (H'.crosses i j hij) r₁.symm r₂.symm h, fun h => hS' d₁ d₂ (H'.isDiagramFamily i)
      (H'.isDiagramFamily j) d₃ r₁ r₂ h⟩ k

namespace NeckTheory

include hM in
/-- **Bend morphisms commute with changes and exchanges of the upper circles.** -/
theorem comp_eq_of_isBentTurn (hQ : IsSidedClass m S Q) (hQ₂ : IsSidedClass m S₂ Q₂)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {n : ℕ}
    (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n)
    {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)}
    {h₀₁ : CurveFamily.Crosses (a 0) (a 1)} {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {Z : MarkedSurface E.Surface} {ra rb hs ra' rb' hs'}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData 0 1 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 1)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S₂ (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood M)
    (hw : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood N)
    {g g'} (hg : B.IsBendHom hB hQ' hR' hu v g) (hg' : B.IsBendHom hB₂ hQ₂' hR₂' hw v' g')
    {g₁ : K'.complex v ⟶ K'.complex v'}
    (hg₁ : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} {δ : Fin 3 → Circle → AngleTorus}
      (hδ : IsTorusSystem δ), IsTorusMotion σ →
        range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] → IsThinSystem δ ![1, 2, 0] →
          IsBentTurn K' hQ' hR' hQ₂' hR₂' H ha hδ g₁)
    (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₀' b₂' S₂' Q₂' a₀' b₂') {t}
    (ht : K.IsTurn (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z) (⟨_, q⟩ : CirclePath S₂ h₀ h₂ h₀₂ Z) t) :
    t ≫ g' = g ≫ g₁ := by
  have haM : ∀ i, M.Misses (a i) := Fin.forall_fin_succ.2 ⟨hu'.lower, Fin.forall_fin_succ.2
    ⟨hu'.upper, Fin.forall_fin_succ.2 ⟨hw'.upper, fun i => i.elim0⟩⟩⟩
  obtain ⟨ψ, hψ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨p, ⟨σ, hσ, δ, hδ, hσl, hr', hth, key⟩, hpu, hpw, hp⟩ :=
    ((B.upper H ha haM hM hn hn' hΔ hu'.isKeptBy hr hq ht).and_eventually
      ((hg.eventually_translated hQ hM hu' hψ h0 hor hid hev).and
        ((hg'.eventually_translated hQ₂ hM hw' hψ h0 hor hid hev).and hev))).exists
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key⟩ := key (ψ p) ⟨hor p, hid p, hp⟩
  have hT := hg₁ hδ hσ hr' hth
  let H' := H.addCircle N hc ha hδ
  have e₀ : range (δ 0) = Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞ '' range torusLower :=
    (congrFun hr' 0).trans (image_id _).symm
  have e₁ : range (δ 1) = Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞ '' range torusUpper :=
    (congrFun hr' 1).trans (image_id _).symm
  have e₀' : range (δ 0) = σ '' range torusLower := (congrFun hr' 0).trans hσl.symm
  have e₂ : range (δ 2) = σ '' range torusUpper := (congrFun hr' 2).trans (range_comp σ torusUpper)
  have A₁ := areTuplesAbove_of_range_eq hB H ha hS' (i := 0) (j := 1) (by decide) ra rb hδ
    isTorusMotion_refl e₀ e₁
  have A₀ := areTuplesAbove_of_range_eq hB₂ H ha hS₂' (i := 0) (j := 2) (by decide) ra' rb' hδ
    hσ e₀' e₂
  have r₀ : AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc (a 0) (δ 0)) :=
    N.areEquivalentFamilies_of_range_eq (hB.lower (σ := .refl _ _ _) hu.lower h₀ isTorusMotion_refl
      ra) (H'.isDiagramFamily 0) (congrFun hr' 0)
  have r₁ : AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc (a 1) (δ 1)) :=
    N.areEquivalentFamilies_of_range_eq (hB.upper (σ := .refl _ _ _) hu.upper h₁ isTorusMotion_refl
      rb) (H'.isDiagramFamily 1) (congrFun hr' 1)
  have r₂ : AreEquivalentFamilies ((N.model hc).w m) b₂' (N.addCircle hc (a 2) (δ 2)) :=
    N.areEquivalentFamilies_of_range_eq (hB₂.upper hw.upper h₂ hσ rb') (H'.isDiagramFamily 2)
      (congrFun hr' 2)
  have k₁ := hpu.lifted H ha (i := 0) (j := 1) hδ hS' hX' isTorusMotion_refl e₀ e₁ A₁
    (h₀' := H'.isDiagramFamily 0) (h₁' := H'.isDiagramFamily 1)
    (h₀₁' := H'.crosses 0 1 (by decide)) (ra' := r₀) (rb' := r₁) (hs' := hT.fst) U hU κ l hl S₁ hS₁
  have k₀ := hpw.lifted H ha (i := 0) (j := 2) hδ hS₂' hX₂' hσ e₀' e₂ A₀
    (h₀' := H'.isDiagramFamily 0) (h₁' := H'.isDiagramFamily 2)
    (h₀₁' := H'.crosses 0 2 (by decide)) (ra' := r₀) (rb' := r₂) (hs' := hT.snd) U hU κ l hl S₀ hS₀
  obtain ⟨b, ⟨X, Δ', P', R', hP₁, hR₁, hP₂, hR₂, -, hsq⟩, k₁, k₀⟩ := (key.and (k₁.and k₀)).exists
  obtain ⟨O₁, hO₁, k₁⟩ := k₁ X Δ' P' hP₁ hP₂
  obtain ⟨O₀, hO₀, k₀⟩ := k₀ X Δ' R' hR₁ hR₂
  obtain ⟨W₁, hW₁, W₀, hW₀, hsq⟩ := hsq S' S₂' A₁ A₀
  obtain ⟨P₁, hP₁', hP₁O⟩ := ((frequently_isRegularPath (markedMultiData (M := H'.multi) X Δ')
    (show (0 : Fin 3) ≠ 1 by decide) hP₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₁ hW₁))).exists
  obtain ⟨P₀, hP₀', hP₀O⟩ := ((frequently_isRegularPath (markedMultiData (M := H'.multi) X Δ')
    (show (0 : Fin 3) ≠ 2 by decide) hR₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₀ hW₀))).exists
  obtain ⟨i₁, hi₁, rfl⟩ := k₁ (lowPathOf _ hP₁') hP₁O.1
  obtain ⟨i₀, hi₀, rfl⟩ := k₀ (lowPathOf _ hP₀') hP₀O.1
  obtain ⟨t', ht', e⟩ := hT.exists_isTurn ⟨_, lowPathOf _ hP₁'⟩ ⟨_, lowPathOf _ hP₀'⟩ (ra := r₀)
    (rb := r₁) (hs := hT.fst) (ra' := r₀) (rb' := r₂) (hs' := hT.snd)
  have s := hsq ⟨_, lowPathOf _ hP₁'⟩ ⟨_, lowPathOf _ hP₀'⟩ rfl rfl hP₁O.2 hP₀O.2 hP₁' hP₀' hi₁ hi₀
    ht'
  exact (CommSq.vert_comp ⟨s⟩ ⟨e.symm⟩).w

variable (hQ : IsSidedClass m S Q) {Z : MarkedSurface E.Surface} {a b b' : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}

include hM in
/-- **Bend morphisms and changes of the upper circles.** -/
theorem upperHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (h : Q .minus ![a, b, b'] {0} {1, 2}) (H : AreFamilies E ![a, b, b'])
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb rb' hs hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha hb' hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S a b'} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a, b', ha, hb', hx', ra, rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hw : (⟨a, b', ha, hb', hx', ra, rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    {g g'} (hg : B.IsBendHom hB hQ' hR' hu v g) (hg' : B.IsBendHom hB hQ' hR' hw v g') :
    K.upperHom (hQ.isSided (hQ.of_minus h)) ⟨_, r⟩ ⟨_, q⟩ ≫ g' = g := by
  have hm : ∀ i, N.Misses (![a, b, b'] i) := Fin.forall_fin_succ.2 ⟨hu.lower, Fin.forall_fin_succ.2
    ⟨hu.upper, Fin.forall_fin_succ.2 ⟨hw.upper, fun i => i.elim0⟩⟩⟩
  obtain ⟨n, hn, hn'⟩ := exists_turnBounds (hQ.isSided h) H
  refine (comp_eq_of_isBentTurn hM B hB hQ' hR' hB hQ' hR' H hm hQ hQ hΔ hn hn' hr hq hu' hu hw' hw
    hg hg' (g₁ := 𝟙 (K'.complex v)) ?_ hS' hX' hS' hX' (.upper _ _)).trans (Category.comp_id g)
  intro σ δ hδ hσ hr' ht
  have h' := hB.upper_triple (hm 0) (hm 1) (hm 2) hσ hδ hr' ht (hQ.of_minus (f := f) h)
  refine ⟨hQ'.pair h' (i := 0) (j := 1) (by decide) (by simp) (by simp),
    hQ'.pair h' (i := 0) (j := 2) (by decide) (by simp) (by simp), ?_⟩
  intro X r q ra rb hs ra' rb' hs'
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra, rb, hs, X, r⟩
  let w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  have e := (K'.isEdgeRelation_vertexIso hQ' hR').upper u (hc := w.isUpper) (hx := w.crosses)
    (hc₀ := rb') (hs := hs') q (hQ'.isSided h') h'
  exact ⟨_, .upper (hQ'.isSided h') q, (Category.comp_id _).trans
    ((K'.vertexIso_comp hQ' hR' u w v).symm.trans
      (congrArg (· ≫ (K'.vertexIso hQ' hR' w v).hom) e))⟩

end NeckTheory

end RefinedNotions.SignedNaturality
