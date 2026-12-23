import Canon.Lemmas.LanglandsTheory.Translations.Proofs.CoordinateChange
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.CurvePoint
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.LoopUnits
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignDiagrams

/-!
# The sign of an exchange at a translation chain

The chains that a cocharacter glues at steps at one place are translation chains at a coordinate.
So the chains at which the sign of the exchange of two copies of a step is seen begin at such a
translation chain, at a point over an algebraically closed field that comes from no rational point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.atLabel`: steps of an operation with one label, at one place.

## Main results

* `SatakeTheory.SpacedSteps.exists_coordinate`: chains at steps at one place as translation chains.
* `SatakeTheory.exists_signDiagram`: the diagram.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

/-- Steps of an operation with one label, at one place. -/
def SpacedSteps.atLabel {k : Type u} [Field k] {K R : CommAlgCat.{u} k} {c : K}
    {ρ : FactorisationOperation.{w}} [Subsingleton (Label ρ)] (φ : K ⟶ R)
    (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j) :
    SpacedSteps.{u, w} c where
  operation := ρ
  algebra := R
  place _ := φ
  isUnit_sub i j h := (h (Subsingleton.elim i j ▸ (colour ρ).cluster.refl _)).elim
  sub_mem _ _ _ := by simp
  multiplicity := e
  reaches := he

section Coordinate

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{u + 1}}
  {hρ : (colour ρ).isHecke = true} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

omit [IsAlgClosed k] in
/-- A function that generates the ideal of the graph on the disc is a coordinate. -/
theorem isCoordinate_of_generator
    {v : (functionsFunctor.obj ((Translations.offNode hρ).disc fun _ => x) : Type u)ˣ}
    {a : (functionsFunctor.obj (Translations.pointDisc (ρ := ρ) x) : Type u)}
    (ha : graphsFunctionsIdeal (Translations.pointDisc (ρ := ρ) x) = Ideal.span {a})
    (hv : (functionsFunctor.map (Translations.aroundHom x (ρ'' := ρ)
      (Translations.offNode hρ))).hom a = v.val) : Translations.IsCoordinate v := by
  let D : PuncturedDiscData X := Translations.pointDisc (ρ := ρ) x
  have hb := bijective_toPuncturedAt (D := D) rfl
  obtain ⟨ϖ, hϖ⟩ := hb.2 a
  have hspan : discKer D.tuple 0 = Ideal.span {ϖ} := by
    rw [← Ideal.comap_map_of_bijective _ hb (I := discKer D.tuple 0),
      ← Ideal.comap_map_of_bijective _ hb (I := Ideal.span {ϖ}), Ideal.map_span,
      Set.image_singleton, hϖ]
    exact congrArg (Ideal.comap _) ha
  refine ⟨ϖ, fun i => (pointDiscIdeal_eq_discKer_of_card (Translations.card_pointDisc x) i).trans
    hspan, ?_⟩
  rw [← hv, ← hϖ]
  exact Translations.map_toPuncturedAt_of_map_eq_id (D := D)
      (Translations.aroundHom x (ρ'' := ρ) (Translations.offNode hρ)) rfl ϖ

/-- **A coordinate of the curve less its value at a point** is a coordinate on its punctured
disc. -/
theorem isCoordinate_of_coordinate {V : X.left.Opens} (hVa : IsAffineOpen V) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    {v : (functionsFunctor.obj ((Translations.offNode hρ).disc fun _ => x) : Type u)ˣ}
    (hv : v.val = curveValue (discCurvePoint ((Translations.offNode hρ).disc fun _ => x))
        (le_preimage_discCurvePoint (le_preimage_of_mem_disc (fun _ => hx) _)) t -
      ((Translations.offNode hρ).disc fun _ => x).baseHom (curveValue x hx t)) :
    Translations.IsCoordinate v := by
  let D : PuncturedDiscData X := Translations.pointDisc (ρ := ρ) x
  have hD : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V := fun q hq => by
    obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hx
  refine isCoordinate_of_generator (graphsFunctionsIdeal_eq_span_coordinate (D := D) rfl
    (Translations.card_pointDisc x) ((ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩) hVa hx
    (le_preimage_discCurvePoint hD) ht) ?_
  exact (map_curveValue_sub (Translations.aroundHom x (ρ'' := ρ) (Translations.offNode hρ)) hD
    (le_preimage_of_mem_disc (fun _ => hx) _)
    ((congrArg (· ≫ x) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)) hx hx t).trans
    hv.symm

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {K : CommAlgCat.{u} k} (p : ChartedPoint K X)
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (φ : K ⟶ R)

/-- **Steps at one place are glued by translations** at a coordinate. -/
theorem SpacedSteps.exists_coordinate :
    ∃ v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart 1)).disc
        fun _ => testHom φ ≫ p.point) : Type u)ˣ, Translations.IsCoordinate v ∧
      (∀ (q : ℕ) (e : Fin (q + 1) → Fin 1 → ℤ) he,
        (atLabel (ρ := Translations.stepsOperation.{u} q) φ e he).chain p T l =
          (Translations.translationChain (p := q) T v fun a => e a 0 • l).1) ∧
      ∀ (e : Fin 1 → Fin 1 → ℤ) he,
        (atLabel (ρ := Hecke.outputPart (Translations.stepsOperation.{u} 0)) φ e he).chain p T l =
          (Translations.translationPoint (p := 0) T v (e 0 0 • l)).1 := by
  let A : SpacedSteps.{u, u + 1} p.value := convolvedAt φ
  have hV : ⊤ ≤ (testHom φ ≫ p.point).left ⁻¹ᵁ p.opens := A.top_le_points p (0 : Fin 1)
  let n := Translations.offNode (Translations.isHecke_outputPart.{u} 1)
  have hu := isUnit_curveValue_sub (n.disc fun _ => testHom φ ≫ p.point) p.isAffineOpen
    (le_preimage_of_mem_disc (fun _ => hV) n) p.isCoordinate hV fun q hq m _ _ => by
      obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨(ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩, fun a => by simp⟩
  refine ⟨hu.unit, isCoordinate_of_coordinate p.isAffineOpen hV p.isCoordinate rfl,
    fun q e he => ?_, fun e he => ?_⟩
  · let f := Translations.offHom (Translations.isHecke_outputPart.{u} q)
      (Translations.isHecke_stepsOperation q) (𝟙 R) (Translations.eq_testHom_id_comp
        (x := testHom φ ≫ p.point))
    let z : LabelFunctions (Translations.disjoint_point (ρ := Translations.stepsOperation.{u} q)
      (testHom φ ≫ p.point)) := (atLabel (c := p.value) φ e he).functions p
    exact z.chain_units_eq T l e he (0 : Fin 1) (v := Translations.stepsUnit hu.unit)
      (map_curveValue_sub f (le_preimage_of_mem_disc (fun _ => hV) _)
        (le_preimage_of_mem_disc (fun _ => hV) _) Translations.eq_testHom_id_comp.symm hV hV
        p.coordinate)
  · let z : LabelFunctions (Translations.disjoint_point
      (ρ := Hecke.outputPart (Translations.stepsOperation.{u} 0)) (testHom φ ≫ p.point)) :=
      (atLabel (c := p.value) φ e he).functions p
    refine (z.chain_units_eq T l e he (hρ := Translations.isHecke_outputPart.{u} 0) (0 : Fin 1)
      (v := hu.unit) rfl).trans (congrArg (fun c => Translations.loopsChain
        (Translations.isHecke_outputPart 0) (testHom φ ≫ p.point)
        (Translations.cocharacterLoops T c hu.unit)) ?_)
    exact funext fun a => congrArg (fun a => e a 0 • l) (Subsingleton.elim (α := Fin 1) a 0)

end Coordinate

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
variable {X} in
/-- A point with a transcendental value comes from no rational point. -/
theorem ne_of_transcendental {L : Type u} [Field L] [Algebra k L]
    {x : testScheme (CommAlgCat.of k L) ⟶ X} {V : X.left.Opens} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    {t : Γ(X.left, V)} (ht : Transcendental k (curveValue x hx t : L))
    (x₀ : testScheme (CommAlgCat.of k k) ⟶ X) :
    x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k L)) ≫ x₀ := by
  rintro rfl
  have h₀ : ⊤ ≤ x₀.left ⁻¹ᵁ V := fun s _ => by
    let s' : (testScheme (CommAlgCat.of k L)).left := (⊥ : PrimeSpectrum L)
    have e : s = (testHom (CommAlgCat.ofHom (Algebra.ofId k L))).left s' :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact e ▸ hx (trivial : s' ∈ (⊤ : (testScheme (CommAlgCat.of k L)).left.Opens))
  refine ht ?_
  rw [← map_curveValue rfl h₀ hx]
  exact isAlgebraic_algebraMap (A := L) (curveValue x₀ h₀ t : k)

/-- **The diagram of the sign of an exchange at a translation chain**: over an algebraically closed
field, at a point that comes from no rational point. -/
theorem exists_signDiagram (hH : HopfAlgebra.IsReductive k H) (T : HopfAlgebra.BorelTorus k H Λ)
    (l : Λ →+ ℤ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L)
      (x : testScheme (CommAlgCat.of k L) ⟶ X)
      (v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart 1)).disc
        fun _ => x) : Type u)ˣ) (S : SignDiagram k H X (l T.twoRho)),
      (∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
        x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k L)) ≫ x₀) ∧ Translations.IsCoordinate v ∧
        S.convolved.chain = (Translations.translationChain T v fun _ => l).1 := by
  obtain ⟨L, _, _, hL, p, hp⟩ := exists_transcendental_value X
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨D, hD⟩ := exists_derivation_eq_one hp
  obtain ⟨m, hm, G, hG⟩ := SpacedSteps.exists_signGenerators hH T l hD
  obtain ⟨v, hv, e, -⟩ := SpacedSteps.exists_coordinate p T l (𝟙 (CommAlgCat.of k L))
  have hx : testHom (𝟙 _) ≫ p.point = p.point :=
    (congrArg (· ≫ p.point) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)
  exact ⟨L, _, _, hL, _, v, G.discDiagram (hD := hD) hm hG,
    fun x₀ h => ne_of_transcendental p.top_le hp x₀ (hx.symm.trans h), hv,
    (e 1 (fun _ _ => 1) (SpacedSteps.convolvedAt (c := p.value) (𝟙 _)).reaches).trans
      (by simp only [one_smul])⟩

end SatakeTheory
