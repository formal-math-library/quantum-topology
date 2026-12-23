/-
Bend morphisms of two paths over one marked surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperBends

/-!
# Bend morphisms and paths

The identifications of the objects of two regular paths of data over one marked surface carry the
bend morphisms to each other.  The two paths need not be joined by regular ones; both are compared
with a vertex with other upper circles.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.exists_hasCommonBend`: the vertex with other upper
  circles.
* `RefinedNotions.SignedNaturality.NeckTheory.hasCommonBend_path`: two paths.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} (hS' : DependsOnCircles S')
  (H' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
    X.Carries (E := N.model hc) m S' Q' a₀' b₀' S' Q' a₀' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}

include H hS' H' in
/-- The paths of one data have the bend morphisms of one vertex with other upper circles. -/
theorem exists_hasCommonBend (hL : IsShrunkCoordinate N.coord L.coord (1 / 32))
    {u : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood L) :
    ∃ w : CircleVertex m f S Q a₀ b₀,
      (∃ (hw : w.IsGood N) (g : _), B.IsBendHom hB hQ' hR' hw v g) ∧
      ∀ r : LowPath u.path.1 3 u.gens u.surface,
        B.HasCommonBend hQ hR hB hQ' hR' v { u with path := ⟨_, r⟩ } w := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 4) (l := 1 / 8)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  obtain ⟨M', hM', hN'⟩ := NeckPlace.exists_between (L := M) (N := N) (r := 1 / 4) (l := 1 / 2)
    (by norm_num; exact hN) (by norm_num) (by norm_num)
  obtain ⟨b, hs, hb, hMb, hF, Δ, hΔ, hpath⟩ := hu.exists_thirdFamily hQ hR H hM
  have hs' := hQ.pair hs (i := 0) (j := 2) (by decide) (by simp) (by simp)
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (i := 0) (j := 2) (by decide)
    {x | x.1 ∈ S u.lower b} u.surface
  let w : CircleVertex m f S Q a₀ b₀ := ⟨u.lower, b, u.isLower, hF.isDiagramFamily 2,
    hF.crosses 0 2 (by decide), u.related_lower, hb, hQ.of_minus hs', u.surface, ⟨_, q⟩⟩
  have hΔ' : M'.IsQuietSet Δ.nearDiagonal := fun x ⟨a, ha, h⟩ =>
    hΔ x ⟨a, ha, ((hM'.mem_source a).1 h).1⟩
  have hw : w.IsGood M := ⟨(hu.shrunk hM).lower, hMb, hs', (hu.shrunk hM).isKeptBy, hΔ⟩
  have hwN : w.IsGood N := hw.shrunk hN
  refine ⟨w, ⟨hwN, B.exists_isBendHom hQ hR H hB hQ' hR' v hN hw hwN⟩, fun r => ?_⟩
  let A : AnalyticData (withCircles u.isLower u.isUpper u.crosses) := Δ.pairData 0 1 (by decide)
  have hA : ∀ r : LowPath A 3 u.gens u.surface, CircleVertex.IsGood M { u with path := ⟨A, r⟩ } :=
    fun r => ⟨(hu.shrunk hM).lower, (hu.shrunk hM).upper, hu.strong, (hu.shrunk hM).isKeptBy, hΔ⟩
  have key : ∀ r : LowPath A 3 u.gens u.surface,
      B.HasCommonBend hQ hR hB hQ' hR' v { u with path := ⟨A, r⟩ } w := by
    intro r
    have hd := hQ.isSided hu.strong
    have hS := hd.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
      (by simp) (by simp)
    obtain ⟨O, hO, hcur⟩ := eventually_exists_lowCurve
      (D := withCircles u.isLower u.isUpper u.crosses) hd.choose_spec.one hS.1 hS.2 r
    obtain ⟨J, hJO, hJ⟩ := exists_isRegularPath_mem (Δ := Δ) (i := 0) (j := 1) (hij := by decide)
      r.2.1 hO
    obtain ⟨p, rfl, rfl, hp⟩ := hcur J hJO
      ((isNearlySymmetricPathFor_markedMultiData u.surface Δ (by decide)).1 hJ.path)
    refine HasCommonBend.trans (w := { u with path := ⟨A, p 1⟩ }) ?_ ?_
      (B.exists_isBendHom hQ hR H hB hQ' hR' v hN (hA (p 1)) ((hA (p 1)).shrunk hN))
    · exact fun hu₀ hu₁ g g' hg hg' => (IsBendHom.comp_vertexIso_curve hQ hR (s := 0) (t := 1) hp
        (fun _ => hu₀.isKeptBy) hg').eq hg
    · intro hu₁ hw₁ g g' hg hg'
      have h₁ := upperHom_comp_of_isBendHom hN' B hB hQ' hR' hQ hS' H' hs hF hΔ' (p 1) q hJ hq
        ((hA (p 1)).shrunk hM') hu₁ (hw.shrunk hM') hw₁ hg hg'
      have h₂ := (K.isEdgeRelation_vertexIso hQ hR).upper { u with path := ⟨A, p 1⟩ } w.path
        (hc₀ := hb) (hs := hQ.of_minus hs') (hQ.isSided (hQ.of_minus hs)) (hQ.of_minus hs)
      exact (congrArg (· ≫ g') h₂).trans h₁
  let r' : LowPath A 3 u.gens u.surface := ⟨r.1, hpath _ _ r.2.1, r.2.2⟩
  refine HasCommonBend.trans (w := { u with path := ⟨A, r'⟩ }) (fun _ _ _ _ hg hg' => ?_) (key r')
    (B.exists_isBendHom hQ hR H hB hQ' hR' v hN (hA r') ((hA r').shrunk hN))
  exact (IsBendHom.comp_vertexIso_data hQ hR (u := { u with path := ⟨_, r⟩ }) (r := ⟨A, r'⟩) rfl
    hg').eq hg

include H hS' H' in
/-- **Other paths** over one marked surface. -/
theorem hasCommonBend_path (hL : IsShrunkCoordinate N.coord L.coord (1 / 32))
    {u : CircleVertex m f S Q a₀ b₀} {q : CirclePath S u.isLower u.isUpper u.crosses u.surface}
    (hu : u.IsGood L) (hw : CircleVertex.IsGood L { u with path := q }) :
    B.HasCommonBend hQ hR hB hQ' hR' v u { u with path := q } := by
  obtain ⟨P, hP, h, h', -⟩ := exists_common (D := withCircles u.isLower u.isUpper u.crosses) u.gens
    u.surface u.path.1 q.1 q.1
  obtain ⟨x, ⟨hx, hgx⟩, key⟩ := exists_hasCommonBend hQ hR H hS' H' (B := B) (hB := hB) (hQ' := hQ')
    (hR' := hR') (v := v) hL hu
  obtain ⟨y, ⟨hy, hgy⟩, key'⟩ := exists_hasCommonBend hQ hR H hS' H' (B := B) (hB := hB)
    (hQ' := hQ') (hR' := hR') (v := v) hL hw
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 4) (l := 1 / 8)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  have h₁ := (hu.withPath ⟨P, h, hP⟩).shrunk hM
  have h₂ := (hw.withPath ⟨P, h', hP⟩).shrunk hM
  have e₁ : B.HasCommonBend hQ hR hB hQ' hR' v u { u with path := ⟨u.path.1, P, h, hP⟩ } :=
    (key u.path.2).trans (key ⟨P, h, hP⟩).symm hgx
  have e₂ : B.HasCommonBend hQ hR hB hQ' hR' v { u with path := ⟨q.1, P, h', hP⟩ }
      { u with path := q } := (key' ⟨P, h', hP⟩).trans (key' q.2).symm hgy
  have e : B.HasCommonBend hQ hR hB hQ' hR' v { u with path := ⟨u.path.1, P, h, hP⟩ }
      { u with path := ⟨q.1, P, h', hP⟩ } := fun _ _ _ _ hg hg' =>
    (IsBendHom.comp_vertexIso_data (u := { u with path := ⟨u.path.1, P, h, hP⟩ })
      (r := ⟨q.1, P, h', hP⟩) hQ hR rfl hg').eq hg
  exact (e₁.trans e (B.exists_isBendHom hQ hR H hB hQ' hR' v hN h₁ (h₁.shrunk hN))).trans e₂
    (B.exists_isBendHom hQ hR H hB hQ' hR' v hN h₂ (h₂.shrunk hN))

end RefinedNotions.SignedNaturality.NeckTheory
