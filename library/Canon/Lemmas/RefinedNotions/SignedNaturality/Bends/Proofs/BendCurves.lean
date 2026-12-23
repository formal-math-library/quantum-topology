/-
Bend morphisms of one pair of families over the paths of a curve.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendChains

/-!
# Bend morphisms along curves

The identification of two vertices with the same circles carries the bend morphism of the one to
that of the other when the two paths are regular paths of a continuous curve, or one path with two
data.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom.eq`: there is one bend morphism.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom.comp_vertexIso_curve`: the paths of a curve.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom.comp_vertexIso_data`: one path with two data.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀) {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {hu : u.IsGood N} {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}

/-- **There is one bend morphism.** -/
theorem IsBendHom.eq {g g' : K.complex u ⟶ K'.complex v} (hg : B.IsBendHom hB hQ' hR' hu v g)
    (hg' : B.IsBendHom hB hQ' hR' hu v g') : g = g' := by
  have hP := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, κ, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hu.isQuiet
    hu.isKeptBy u.path.2.2.1 u.path.2.2.1 hP
  obtain ⟨δ, hδ, hg⟩ := hg U hU κ 1 h1 _ hP
  obtain ⟨δ', hδ', hg'⟩ := hg' U hU κ 1 h1 _ hP
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ hδ') (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨hbδ, hbδ'⟩ := lt_min_iff.1 hbm
  obtain ⟨X, R, hN, A, hA⟩ := hne b ⟨hb, hb'.le⟩
  have hN := (hN b ⟨le_rfl, hb'.le⟩).1
  exact (hg b ⟨hb, hbδ⟩ X R hN A hA).eq hA (hg' b ⟨hb, hbδ'⟩ X R hN A hA)

variable {Z : MarkedSurface E.Surface} {r : CirclePath S u.isLower u.isUpper u.crosses Z}
  {hw : CircleVertex.IsGood N { u with surface := Z, path := r }} {hpos hpos'}
  (h : PositiveDatum.IsStep (D := withCircles u.isLower u.isUpper u.crosses) (S := u.gens)
    ⟨u.surface, u.path.1, u.path.2.1, u.path.2.2.1, hpos⟩ ⟨Z, r.1, r.2.1, r.2.2.1, hpos'⟩)
include h

/-- **Bend morphisms near one path**, for two vertices with the same circles and one step between
their paths. -/
theorem IsBendNear.comp_vertexIso {A : AnalyticData (hu.place.model hc)}
    {X : MarkedSurface (N.model hc).Surface}
    {R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d)} {g}
    (hg : B.IsBendNear hB hQ' hR' hw A R v g) : B.IsBendNear hB hQ' hR' hu A R v
      ((K.vertexIso hQ hR u { u with surface := Z, path := r }).hom ≫ g) := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨O, hO, hg⟩ := hg
  refine ⟨O, hO, fun q hq => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hg q hq
  obtain ⟨O₁, hO₁, O₂, hO₂, key⟩ := B.transport_comp (hw.bend hB ⟨A, q⟩).path h
    (hk := hs.choose_spec.one) (hS := hS.1) (hord := hS.2)
  refine ⟨_, key u.path.2 r.2 (mem_of_mem_nhds hO₁) (mem_of_mem_nhds hO₂) hb, ?_⟩
  have e := (K.isEdgeRelation_vertexIso hQ hR).transport u r (hk := hs.choose_spec.one)
    (hS := hS.1) (hord := hS.2) hu.strong
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => (t ≫ b) ≫ _) e)

/-- **Bend morphisms** of two vertices with the same circles and one step between their paths, when
all short necks over both are joined. -/
theorem IsBendHom.comp_vertexIso {p q : PositiveDatum (hu.place.generators hc u.gens)}
    (hp : IsNeckReference (N := hu.place) hc u.path.1 u.path.2.1 p)
    (hq : IsNeckReference (N := hu.place) hc r.1 r.2.1 q) (hpq : p.IsJoined q) {g}
    (hg : B.IsBendHom hB hQ' hR' hw v g) : B.IsBendHom hB hQ' hR' hu v
      ((K.vertexIso hQ hR u { u with surface := Z, path := r }).hom ≫ g) :=
  (isBendOver_iff hp hu.isKeptBy u.path.2.2.1).2 (((IsBendNear.of_isJoined (hu := hw) hpq.symm
    ((isBendOver_iff (hu := hw) hq hw.isKeptBy r.2.2.1).1 hg))).comp_vertexIso hQ hR h)

omit h

/-- **The paths of a curve.**  The identifications carry the bend morphisms of the regular paths of
a continuous curve to each other. -/
theorem IsBendHom.comp_vertexIso_curve
    {A : AnalyticData (withCircles u.isLower u.isUpper u.crosses)} {Y : ℝ → MarkedSurface E.Surface}
    {q : ∀ t, LowPath A 3 u.gens (Y t)}
    (hq : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => Y (t₀ + t)) fun t => (q (t₀ + t)).1)
    (hY : ∀ t, N.IsKeptBy (Y t)) {s t : ℝ}
    {hu : CircleVertex.IsGood N { u with surface := Y s, path := ⟨A, q s⟩ }}
    {hw : CircleVertex.IsGood N { u with surface := Y t, path := ⟨A, q t⟩ }} {g}
    (hg : B.IsBendHom hB hQ' hR' hw v g) : B.IsBendHom hB hQ' hR' hu v
      ((K.vertexIso hQ hR { u with surface := Y s, path := ⟨A, q s⟩ }
        { u with surface := Y t, path := ⟨A, q t⟩ }).hom ≫ g) := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  have hpos := fun t => LowPath.isPositivePath (D := withCircles u.isLower u.isUpper u.crosses)
    hS.1 (q t)
  obtain ⟨p, hp⟩ := hu.exists_isNeckReference hQ (hc := hc) hq (fun t => (q t).2.1) hY hpos
  exact IsBendHom.comp_vertexIso (u := { u with surface := Y s, path := ⟨A, q s⟩ }) hQ hR
    (PositiveDatum.IsStep.curve (D := withCircles u.isLower u.isUpper u.crosses) (S := u.gens) Y A
      (fun t => (q t).1) hq (fun t => (q t).2.1) s t fun t _ => hpos t) (hp s) (hp t)
    .refl hg

/-- **One path with two data.** -/
theorem IsBendHom.comp_vertexIso_data {r : CirclePath S u.isLower u.isUpper u.crosses u.surface}
    (hr : u.path.2.1 = r.2.1) {hw : CircleVertex.IsGood N { u with path := r }} {g}
    (hg : B.IsBendHom hB hQ' hR' hw v g) :
    B.IsBendHom hB hQ' hR' hu v ((K.vertexIso hQ hR u { u with path := r }).hom ≫ g) := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨A, J, hJ, hlow⟩ := r
  obtain rfl : u.path.2.1 = J := hr
  have hpos := LowPath.isPositivePath (D := withCircles u.isLower u.isUpper u.crosses) hS.1
    u.path.2
  obtain ⟨p, hp⟩ := hu.exists_isNeckReference hQ (hc := hc) (K := fun _ => u.surface)
    (fun _ => isContinuousCurve_const (D := withCircles u.isLower u.isUpper u.crosses)
      u.path.2.2.1) (fun _ => u.path.2.2.1) (fun _ => hu.isKeptBy) fun _ => hpos
  obtain ⟨q, hq⟩ := hw.exists_isNeckReference hQ (hc := hc) (K := fun _ => u.surface)
    (fun _ => isContinuousCurve_const (D := withCircles u.isLower u.isUpper u.crosses) hJ)
    (fun _ => hJ) (fun _ => hu.isKeptBy) fun _ => hpos
  exact IsBendHom.comp_vertexIso hQ hR (PositiveDatum.IsStep.data
    (D := withCircles u.isLower u.isUpper u.crosses) (S := u.gens) u.surface u.path.1 A u.path.2.1
      u.path.2.2.1 hJ hpos)
    (hp 0) (hq 0) ((hp 0).isJoined (hq 0) hu.isQuiet hw.isQuiet hu.isKeptBy u.path.2.2.1 hJ) hg

end RefinedNotions.SignedNaturality.NeckTheory
