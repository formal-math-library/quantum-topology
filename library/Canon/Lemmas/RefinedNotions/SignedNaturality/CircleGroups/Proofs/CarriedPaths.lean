/-
Diffeomorphisms carry the signed complexes of paths to each other.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.MarkedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedPaths

/-!
# Carried signed complexes

A diffeomorphism carries a path of two families of circles to one on another surface.  Then the
signed complex of the first path is a part of that of the second one, up to signs of the generators.
This makes one morphism of their groups, as the signs are unique up to signs of the classes.

## Main definitions

* `RefinedNotions.SignedNaturality.IsCarrySign`: the signs of the generators.
* `RefinedNotions.SignedNaturality.circleCarry`: the morphism.

## Main results

* `RefinedNotions.SignedNaturality.circleCarry_eq`: it is given by all such signs.
* `RefinedNotions.SignedNaturality.circleCarry_comp`: composites.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Joined points are carried to joined points. -/
theorem HasCarriedSigns.joinedPoints_iff {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d d' : ℕ} {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'}
    {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'} {h : S → S'} {ε : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ ε a' b' χ') {x y : Gen a b} {x' y' : Gen a' b'}
    (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1) :
    joinedPoints a' b' x' y' ↔ joinedPoints a b x y := by
  obtain @⟨a', b', χ', τ, rfl, -, -, hα, hβ, -⟩ := H
  obtain rfl : x' = hα.gen hβ x :=
    Subtype.ext ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 hx).symm
  obtain rfl : y' = hα.gen hβ y :=
    Subtype.ext ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 hy).symm
  exact (hα.cls hβ x y).nonempty_congr.symm

section Diagrams

variable {D D' D'' : PointedDiagram} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
  {Ψ : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D''.Surface} {Z : MarkedSurface D.Surface}
  {Z' : MarkedSurface D'.Surface} {Z'' : MarkedSurface D''.Surface} {W : C(D.Surface, Circle)}
  {W' : C(D'.Surface, Circle)} {W'' : C(D''.Surface, Circle)}

variable (D D' Φ Z Z' W W') in
/-- The signs `ε` of the generators of the diagram `D` with which the diffeomorphism `Φ` carries the
signed discs over the marked surface `Z` to those of `D'` over `Z'`. -/
def IsCarrySign (ε : D.Generator → ℤˣ) : Prop :=
  ∃ κ : Z.Carrier → Z'.Carrier, (∀ p, κ (Z.map p) = Z'.map (Φ p)) ∧
    HasCarriedSigns κ (markedDiagram D Z).lower (markedDiagram D Z).upper
      (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
        {(markedDiagram D Z).lower}) (ε ∘ (markedGenerator D Z).symm)
      (markedDiagram D' Z').lower (markedDiagram D' Z').upper
      (classTwist (W'.comp (Z'.map.symm.toHomeomorph : C(Z'.Carrier, D'.Surface)))
        {(markedDiagram D' Z').lower})

/-- Maps of marked surfaces are determined by the map of the surfaces. -/
theorem funext_map {T : Type*} {κ κ' : Z.Carrier → T} {g : D.Surface → T}
    (h : ∀ p, κ (Z.map p) = g p) (h' : ∀ p, κ' (Z.map p) = g p) : κ = κ' :=
  funext fun q => by
    obtain ⟨p, rfl⟩ := Z.map.surjective q
    exact (h p).trans (h' p).symm

/-- The tuples over marked surfaces are carried. -/
theorem carries_markedGenerator (h : IsCarriedDiagram D D' Φ) {κ : Z.Carrier → Z'.Carrier}
    (hκ : ∀ p, κ (Z.map p) = Z'.map (Φ p)) (x : D.Generator) :
    Carries κ (markedGenerator D Z x).1 (markedGenerator D' Z' (h.generatorEquiv x)).1 := by
  obtain ⟨p, σ, hp, hy⟩ := h.carries_iff.2 (rfl : h.generatorEquiv x = _)
  refine ⟨Z.map ∘ p, σ, ?_, ?_⟩
  · exact (SymFamily.symmetricMap_mk Z.map p).symm.trans (congrArg _ hp)
  · rw [show κ ∘ (Z.map ∘ p) ∘ σ = Z'.map ∘ Φ ∘ p ∘ σ from funext fun i => hκ _]
    exact (SymFamily.symmetricMap_mk Z'.map _).symm.trans (congrArg _ hy)

/-- Signs of two diffeomorphisms after each other. -/
theorem IsCarrySign.trans {ε : D.Generator → ℤˣ} {ε' : D'.Generator → ℤˣ}
    (hε : IsCarrySign D D' Φ Z Z' W W' ε) (hε' : IsCarrySign D' D'' Ψ Z' Z'' W' W'' ε')
    (h : IsCarriedDiagram D D' Φ) :
    IsCarrySign D D'' (Φ.trans Ψ) Z Z'' W W'' fun x => ε x * ε' (h.generatorEquiv x) := by
  obtain ⟨κ, hκ, H⟩ := hε
  obtain ⟨κ', hκ', H'⟩ := hε'
  refine ⟨κ' ∘ κ, fun p => (congrArg κ' (hκ p)).trans (hκ' _), ?_⟩
  have hg : ∀ x, Carries κ x.1
      (markedGenerator D' Z' (h.generatorEquiv ((markedGenerator D Z).symm x))).1 := fun x => by
    have := carries_markedGenerator h hκ ((markedGenerator D Z).symm x)
    rwa [Equiv.apply_symm_apply] at this
  have e : (fun x => ε x * ε' (h.generatorEquiv x)) ∘ (markedGenerator D Z).symm = fun x =>
      (ε ∘ (markedGenerator D Z).symm) x * (ε' ∘ (markedGenerator D' Z').symm)
        (markedGenerator D' Z' (h.generatorEquiv ((markedGenerator D Z).symm x))) :=
    funext fun x => by simp only [comp_apply, Equiv.symm_apply_apply]
  rw [e]
  exact H.comp hg H'

end Diagrams

variable {P Q R : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {Ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {S : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
  {hx : Crosses a b} {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z}
  {S' : TupleSystem Q} {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
  {hb' : IsDiagramFamily Q b'} {hx' : Crosses a' b'} {Z' : MarkedSurface Q.Surface}
  {r' : CirclePath S' ha' hb' hx' Z'} {S'' : TupleSystem R} {a'' b'' : CircleFamily R}
  {ha'' : IsDiagramFamily R a''} {hb'' : IsDiagramFamily R b''} {hx'' : Crosses a'' b''}
  {Z'' : MarkedSurface R.Surface} {r'' : CirclePath S'' ha'' hb'' hx'' Z''}
  {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)} {W'' : C(R.Surface, Circle)}

/-- The path of two families of circles is tamed. -/
theorem isTamedPath_circlePath (r : CirclePath S ha hb hx Z) :
    Orientation.IsTamedPath (torus (range ∘ (markedDiagram (withCircles ha hb hx) Z).lower))
      (torus (range ∘ (markedDiagram (withCircles ha hb hx) Z).upper)) r.2.1 :=
  FarFloer.Signs.isTamedPath_of_isPath r.2.2.1

/-- There are finitely many generators. -/
theorem finite_basis_circleComplex (W : C(P.Surface, Circle)) (m : Fin P.k)
    (r : CirclePath S ha hb hx Z) : Finite (circleComplex W m r).basis :=
  have := (withCircles ha hb hx).finite_generator
  inferInstanceAs (Finite {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b})

/-- **The signed complex of a carried path** is a part of that of the other path. -/
theorem IsCarrySign.isCarriedBy {ε : (withCircles ha hb hx).Generator → ℤˣ}
    (hε : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε)
    (h : IsCarried Φ r r') (m : Fin P.k) (m' : Fin Q.k) :
    (circleComplex W m r).IsCarriedBy (circleComplex W' m' r') (h.diagram.member h.mem)
      fun x => ε x.1 := by
  obtain ⟨κ, hκ, H⟩ := hε
  obtain ⟨κ', -, hκ', hi⟩ := h.path
  obtain rfl : κ' = κ := funext_map (D := P) hκ' hκ
  have hc := carries_markedGenerator h.diagram hκ
  have hj : ∀ x y : (withCircles ha hb hx).Generator, joinedPoints _ _
      (markedGenerator (withCircles ha' hb' hx') Z' (h.diagram.generatorEquiv x))
      (markedGenerator (withCircles ha' hb' hx') Z' (h.diagram.generatorEquiv y)) ↔
        joinedPoints _ _ (markedGenerator (withCircles ha hb hx) Z x)
          (markedGenerator (withCircles ha hb hx) Z y) := fun x y =>
    H.joinedPoints_iff (hc x) (hc y)
  refine ⟨h.diagram.injective_member h.mem, fun {x y} => hj x.1 y.1, fun {x v} hv => ?_,
    fun x y => ?_⟩
  · obtain ⟨y, hy⟩ := h.diagram.generatorEquiv.surjective v.1
    have hxy := (hj x.1 y).1 (by rw [hy]; exact hv)
    obtain ⟨y', hy', e⟩ := (isClassClosed_markedGenerator (D := withCircles ha hb hx) (X := Z)
      h.isClassClosed _ _ hxy).1 (mem_image_of_mem _ x.2)
    exact ⟨⟨y, (markedGenerator (withCircles ha hb hx) Z).injective e ▸ hy'⟩, Subtype.ext hy⟩
  · have := finite_basis_circleComplex W m r
    have := finite_basis_circleComplex W' m' r'
    refine (matrixMap_single_apply _ _ _ _).trans (Eq.trans ?_
      (congrArg (_ * ·) (matrixMap_single_apply _ _ _ _)).symm)
    rw [one_mul, one_mul]
    have := H.discCount_eq (isTamedPath_circlePath r) (isTamedPath_circlePath r') hi (hc x.1)
      (hc y.1) ((hκ _).trans (congrArg Z'.map (h.diagram.basepoint m m')))
    rwa [comp_apply, comp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- **Such signs exist** when the classes of the two surfaces agree. -/
theorem IsCarried.exists_isCarrySign (h : IsCarried Φ r r')
    (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W')) :
    ∃ ε, IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε := by
  obtain ⟨κ, hκ, hm, -⟩ := h.path
  obtain ⟨η, H⟩ := exists_hasCarriedSigns_lower (D := withCircles ha hb hx)
    (D' := withCircles ha' hb' hx') h.diagram hκ hm hW
  refine ⟨η ∘ markedGenerator (withCircles ha hb hx) Z, κ, hm, ?_⟩
  rwa [comp_assoc, Equiv.self_comp_symm]

/-- The signs are unique up to signs of the classes. -/
theorem IsCarrySign.isClassSign {ε ε' : (withCircles ha hb hx).Generator → ℤˣ}
    (h : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε)
    (h' : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε')
    (r : CirclePath S ha hb hx Z) (r' : CirclePath S' ha' hb' hx' Z') (m : Fin P.k) :
    (circleComplex W m r).IsClassSign ((fun x => ε x.1) * fun x => ε' x.1) := by
  obtain ⟨κ, hκ, H⟩ := h
  obtain ⟨κ', hκ', H'⟩ := h'
  obtain rfl : κ = κ' := funext_map (D := P) hκ hκ'
  rintro x y ⟨φ⟩
  have := H.mul_eq_mul H' (isTamedPath_circlePath r') φ
  simpa using this

variable (m : Fin P.k) (m' : Fin Q.k) (m'' : Fin R.k)

/-- **The morphism of a diffeomorphism** that carries one path to another one. -/
def circleCarry (h : IsCarried Φ r r')
    (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W')) :
    (circleComplex W m r).group ⟶ (circleComplex W' m' r').group :=
  ClassComplex.hom _ ((h.exists_isCarrySign hW).choose_spec.isCarriedBy h m m').isMap

variable {m m' m''} {h : IsCarried Φ r r'}
  {hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W')}

/-- **The morphism** is given by all signs with which the discs are carried. -/
theorem circleCarry_eq {ε : (withCircles ha hb hx).Generator → ℤˣ}
    (hε : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') Φ Z Z' W W' ε) :
    circleCarry m m' h hW = ClassComplex.hom _ (hε.isCarriedBy h m m').isMap :=
  ((h.exists_isCarrySign hW).choose_spec.isCarriedBy h m m').hom_eq (hε.isCarriedBy h m m')
    ((h.exists_isCarrySign hW).choose_spec.isClassSign hε r r' m)

/-- It is a monomorphism. -/
theorem mono_circleCarry : Mono (circleCarry m m' h hW) :=
  ((h.exists_isCarrySign hW).choose_spec.isCarriedBy h m m').mono_hom

/-- It is an isomorphism when all generators of the second path are reached. -/
theorem isIso_circleCarry
    (hS : ∀ x, h.diagram.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'} → x ∈ {x | x.1 ∈ S a b}) :
    IsIso (circleCarry m m' h hW) :=
  ((h.exists_isCarrySign hW).choose_spec.isCarriedBy h m m').isIso_hom fun v => by
    obtain ⟨y, hy⟩ := h.diagram.generatorEquiv.surjective v.1
    exact ⟨⟨y, hS y (hy ▸ v.2)⟩, Subtype.ext hy⟩

/-- **Composites.** -/
theorem circleCarry_comp {h' : IsCarried Ψ r' r''} {h'' : IsCarried (Φ.trans Ψ) r r''}
    {hW' : AgreeOn Ψ (circleSpan a' ⊓ circleSpan b') (cls W') (cls W'')}
    {hW'' : AgreeOn (Φ.trans Ψ) (circleSpan a ⊓ circleSpan b) (cls W) (cls W'')} :
    circleCarry m m' h hW ≫ circleCarry m' m'' h' hW' = circleCarry m m'' h'' hW'' := by
  obtain ⟨ε, hε⟩ := h.exists_isCarrySign hW
  obtain ⟨ε', hε'⟩ := h'.exists_isCarrySign hW'
  rw [circleCarry_eq hε, circleCarry_eq hε', (hε.isCarriedBy h m m').hom_comp_hom
    (hε'.isCarriedBy h' m' m''), circleCarry_eq (hε.trans hε' h.diagram)]
  have hι : h'.diagram.member h'.mem ∘ h.diagram.member h.mem = h''.diagram.member h''.mem :=
    funext fun x => Subtype.ext
      (IsCarriedDiagram.generatorEquiv_trans h.diagram h'.diagram h''.diagram x.1).symm
  congr 1
  exact congrArg (signedChains · _) hι

end RefinedNotions.SignedNaturality
