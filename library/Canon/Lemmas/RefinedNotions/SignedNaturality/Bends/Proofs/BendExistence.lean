/-
Bend morphisms of theories of necks exist.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendPaths

/-!
# Bend morphisms exist

Over short necks on a triple of families of circles there are maps `x ↦ x × {c}`.  With a third
family for the circles of a vertex this gives the bend morphism over the smaller discs.

## Main results

* `RefinedNotions.SignedNaturality.exists_turnBounds`: the bounds of low triangles for changes of the
  upper circles.
* `RefinedNotions.SignedNaturality.NeckTheory.exists_isBendHom`: the morphism.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The bounds of low triangles and discs for changes of the upper circles. -/
theorem exists_turnBounds {E : PointedDiagram} {m : Fin E.k} {S : TupleSystem E}
    {a : Fin 3 → CircleFamily E} (h : IsSided m .minus S a {0} {1, 2}) (H : AreFamilies E a) :
    ∃ n, HasLowTriangleBound H.multi (H.turnGens m S S) n ∧
      ∀ i j (hij : i < j),
        HasLowDomainBound (H.multi.pair i j hij.ne) (H.turnGens m S S i j) n := by
  obtain ⟨_, HK⟩ := h
  have h1 : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  exact exists_lowBounds_of_span (V := H.turnGens m S S) HK.one rfl
    (inf_le_left.trans (HK.upper.isBlock 1 (by simp) 2 (by simp)).le) le_sup_right
    (HK.strong h1 0 rfl 2 (by simp)) (HK.strong h1 0 rfl 1 (by simp))
    (HK.upper.hasBlockGuard HK.one (by decide) (by simp) (by simp) ∅)

namespace NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {L M N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K') {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')

/-- Near a path with maps `x ↦ x × {c}` there is a bend morphism. -/
theorem exists_isBendNear {u : CircleVertex m f S Q a₀ b₀} {hu : u.IsGood N}
    {p : PositiveDatum (D := hu.place.model hc) (hu.gens S')}
    (h : ∀ O ∈ 𝓝 (datumPath p),
      ∃ q : LowPath (D := hu.place.model hc) p.data 3 (hu.gens S') p.surface, q.1 ∈ O ∧
        ∃ b, B.IsNeck (AngleTorus.mk 1 1) u.path (hu.bend hB ⟨_, q⟩).path b) :
    ∃ g, B.IsBendNear hB hQ' hR' hu p.data p.path v g := by
  have hs := hQ'.isSided (hB.pair hu.lower hu.upper hu.strong)
  have hF := N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper
  have hS := hs.isStrong (i := 0) (j := 1) (by simp) (by simp) (ha := hF.1) (hb := hF.2.1)
    (hx := hF.2.2)
  obtain ⟨O₁, hO₁, O₂, hO₂, key⟩ := B.comp_transport u.path
    (PositiveDatum.IsStep.data p.surface p.data p.data p.path p.isPath p.isPath p.isPositive)
    (hk := hs.choose_spec.one) (hS := hS.1) (hord := hS.2)
  obtain ⟨q, hq', b, hb⟩ := h O₁ hO₁
  exact ⟨b ≫ (K'.vertexIso hQ' hR' (hu.bend hB ⟨_, q⟩) v).hom, O₂, hO₂, fun q' hq₂ =>
    ⟨_, key q q' hq' hq₂ hb, K'.comp_vertexIso_eq hQ' hR' (u' := hu.bend hB ⟨_, q'⟩)
      ((K'.isEdgeRelation_vertexIso hQ' hR').transport (hu.bend hB ⟨_, q⟩) ⟨_, q'⟩
        (hk := hs.choose_spec.one) (hS := hS.1) (hord := hS.2)
        (hB.pair hu.lower hu.upper hu.strong)) v b⟩⟩

include hQ in
/-- Bend morphisms exist for regular paths of two of three families. -/
theorem exists_isBendHom_of_isRegularPath (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {a b b' : CircleFamily E} (h : Q .minus ![a, b, b'] {0} {1, 2}) (F : AreFamilies E ![a, b, b'])
    {Δ : MultiAnalyticData F.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) (hb' : M.Misses b')
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    {Z : MarkedSurface E.Surface} {ra rb hs} (r : LowPath (D := withCircles ha hb hx)
      (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (hr : (markedMultiData (M := F.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N) :
    ∃ g, B.IsBendHom hB hQ' hR' hu v g := by
  have hk := (hQ.isSided hs).choose_spec.one
  have hst := (hQ.isSided hu.strong).isStrong (i := 0) (j := 1) (ha := ha) (hb := hb) (hx := hx)
    (by simp) (by simp)
  have haM : ∀ i, M.Misses (![a, b, b'] i) := Fin.forall_fin_succ.2 ⟨hu'.lower,
    Fin.forall_fin_two.2 ⟨hu'.upper, hb'⟩⟩
  have haN : ∀ i, N.Misses (![a, b, b'] i) := fun i j t h => haM i j t ((hM.mem_source _).1 h).1
  obtain ⟨n, hn, hn'⟩ := exists_turnBounds (hQ.isSided h) F
  obtain ⟨q, hq⟩ :=
    exists_lowPath_isRegularPath Δ (i := 0) (j := 2) (by decide) {x | x.1 ∈ S a b'} Z
  obtain ⟨l, hl⟩ := (hQ.isSided hu.strong).exists_hasLowDomainBound (ha := ha) (hb := hb) (hx := hx)
  obtain ⟨φ, hφ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨z, ⟨σ, _, δ, hδ, -, -, -, key⟩, ⟨p, hp, hp'⟩, hz⟩ :=
    ((B.upper F haN haM hM hn hn' hΔ hu'.isKeptBy (S := S) (S₂ := S)
      (h₂ := F.isDiagramFamily 2) hr hq (.upper (hQ.isSided (hQ.of_minus h)) ⟨_, q⟩)).and_eventually
        ((eventually_exists_isNeckReference (M := hu'.place) (N := hu.place) hc hM hu'.isQuiet
          hu'.isKeptBy r hk hst.1 hl hφ h0 hor hid hev).and hev)).exists
  obtain ⟨S₁, S₀, hS₁, -, U, hU, κ, l, hl, key⟩ := key (φ z) ⟨hor z, hid z, hz⟩
  obtain ⟨ε, hε, hp'⟩ := hp' U hU κ l hl S₁ hS₁
  obtain ⟨t, ⟨X, _, P', _, hneck, -, -, -, ⟨A, hA, hne⟩, -⟩, ht⟩ :=
    (key.and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨hpos, hj⟩ := hp' t ht X P' (hneck.of_eq (markedSurface_ext _ _ fun q =>
    congrArg X.map (extendTorusDiffeomorph_eq_self (σ := .refl _ _ _) (fun _ => rfl) hc.target q))
      HEq.rfl) A hA
  obtain ⟨g, hg⟩ := B.exists_isBendNear hB hQ' hR' v (hu := hu)
    (p := ⟨X, A, P', hA, hu.generators_eq hB ▸ hpos⟩) (hne S' fun x hx' =>
      hB.mem_iff hu.lower hu.upper ha hb hx isTorusMotion_refl isTorusMotion_refl isTorusMotion_refl
        (image_id _) (image_id _) ra rb x hx' _ ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩)
  exact ⟨g, (isBendOver_iff hp hu.isKeptBy r.2.1).2 (IsBendNear.of_isJoined hj.symm hg)⟩

include hQ hR H in
/-- **Bend morphisms exist** for the vertices that are standard on a larger disc. -/
theorem exists_isBendHom (hL : IsShrunkCoordinate N.coord L.coord (1 / 8))
    {u : CircleVertex m f S Q a₀ b₀} (hu' : u.IsGood L) (hu : u.IsGood N) :
    ∃ g, B.IsBendHom hB hQ' hR' hu v g := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 4) (l := 1 / 2)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  obtain ⟨b, hb, -, hMb, F, Δ, hΔ, hpath⟩ := hu'.exists_thirdFamily hQ hR H hM
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  let A : AnalyticData (withCircles u.isLower u.isUpper u.crosses) := Δ.pairData 0 1 (by decide)
  obtain ⟨O, hO, hcurve⟩ := eventually_exists_lowCurve
    (D := withCircles u.isLower u.isUpper u.crosses) hs.choose_spec.one hS.1 hS.2
    (⟨u.path.2.1, hpath _ _ u.path.2.2.1, u.path.2.2.2⟩ : LowPath A 3 u.gens u.surface)
  obtain ⟨P, hPO, hP⟩ := exists_isRegularPath_mem (Δ := Δ) (i := 0) (j := 1) (hij := by decide)
    (hpath _ _ u.path.2.2.1) hO
  obtain ⟨q, hq0, rfl, hq⟩ := hcurve P hPO
    ((isNearlySymmetricPathFor_markedMultiData (M := F.multi) u.surface Δ
      (show (0 : Fin 3) ≠ 1 by decide)).1 hP.path)
  have hA : ∀ r : LowPath A 3 u.gens u.surface, CircleVertex.IsGood M { u with path := ⟨A, r⟩ } :=
    fun r => ⟨(hu'.shrunk hM).lower, (hu'.shrunk hM).upper, hu.strong, (hu'.shrunk hM).isKeptBy, hΔ⟩
  obtain ⟨g, hg⟩ := B.exists_isBendHom_of_isRegularPath hQ hB hQ' hR' v hN hb F hΔ hMb (q 1) hP
    (ra := u.related_lower) (rb := u.related_upper) (hs := u.isSetting) (hA (q 1))
    ((hA (q 1)).shrunk hN)
  exact ⟨_, IsBendHom.comp_vertexIso_data hQ hR (r := ⟨A, q 0⟩)
    (hw := (hA (q 0)).shrunk hN) (congrArg Subtype.val hq0).symm
      (IsBendHom.comp_vertexIso_curve hQ hR (Y := fun _ => u.surface) (s := 0) (t := 1) hq
        (fun _ => hu.isKeptBy) hg)⟩

end NeckTheory

end RefinedNotions.SignedNaturality
