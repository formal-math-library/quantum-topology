/-
Changes of circles with signs commute with the diffeomorphisms of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ImageChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedIsos
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleLowerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleTurnHoms

/-!
# Changes of circles and diffeomorphisms

A diffeomorphism carries three families of circles of one surface to those of another one.  Then
changes of the upper and of the lower circles commute with the morphisms of the diffeomorphism, for
all paths.  So do exchanges of the upper circles, if the families on the second surface are the
images of those on the first one.

## Main results

* `RefinedNotions.SignedNaturality.circleUpperHom_comp_circleCarry`: changes of the upper circles.
* `RefinedNotions.SignedNaturality.circleTurnHom_comp_circleCarry`: exchanges of the upper circles.
* `RefinedNotions.SignedNaturality.circleLowerHom_comp_circleCarry`: changes of the lower circles.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Squares after changes of the two objects. -/
theorem comp_eq_of_squares {C : Type*} [Category* C] {A A₀ B B₀ A' A₀' B' B₀' : C} {a : A ⟶ A₀}
    {a' : A' ⟶ A₀'} {b : B₀ ⟶ B} {b' : B₀' ⟶ B'} {f₀ : A₀ ⟶ B₀} {f₀' : A₀' ⟶ B₀'} {f₁ : A₀ ⟶ B}
    {f₁' : A₀' ⟶ B'} {f : A ⟶ B} {f' : A' ⟶ B'} {k₀ : A₀ ⟶ A₀'} {k : A ⟶ A'} {l₀ : B₀ ⟶ B₀'}
    {l : B ⟶ B'} (e : f₀ ≫ l₀ = k₀ ≫ f₀') (ha : a ≫ k₀ = k ≫ a') (hb : b ≫ l = l₀ ≫ b')
    (e₁ : f₀ ≫ b = f₁) (e₂ : a ≫ f₁ = f) (e₁' : f₀' ≫ b' = f₁') (e₂' : a' ≫ f₁' = f') :
    f ≫ l = k ≫ f' := by
  rw [← e₂, ← e₁, ← e₂', ← e₁', Category.assoc, Category.assoc, hb, reassoc_of% e, reassoc_of% ha]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {m : Fin P.k}
  {m' : Fin Q.k} {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)}

section Families

variable {c : Fin 3 → CircleFamily P} {c' : Fin 3 → CircleFamily Q} {hf : AreFamilies P c}
  {hf' : AreFamilies Q c'} {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface}
  {S T : TupleSystem P} {S' T' : TupleSystem Q}
  {r : CirclePath S (hf.isDiagramFamily 0) (hf.isDiagramFamily 1) (hf.crosses 0 1 (by decide)) Z}
  {q : CirclePath T (hf.isDiagramFamily 0) (hf.isDiagramFamily 2) (hf.crosses 0 2 (by decide)) Z}
  {r' : CirclePath S' (hf'.isDiagramFamily 0) (hf'.isDiagramFamily 1)
    (hf'.crosses 0 1 (by decide)) Z'}
  {q' : CirclePath T' (hf'.isDiagramFamily 0) (hf'.isDiagramFamily 2)
    (hf'.crosses 0 2 (by decide)) Z'}

/-- **Morphisms of hat tops** commute with a diffeomorphism if the last two families have the same
windings, or if the circles on the second surface are the images of those on the first one with
their order and parameters. -/
theorem HasCircleHoms.commSq_circleCarry (H : HasCircleHoms W m S T c)
    (H' : HasCircleHoms W' m' S' T' c') (h : IsCarried Φ r r') (h' : IsCarried Φ q q') {hκ hκ'}
    (hc : (windingSpan (range (range ∘ (markedMulti hf.multi Z).curve 2)) ≤
          windingSpan (range (range ∘ (markedMulti hf.multi Z).curve 1)) ∧
        ∀ y ∈ torsionGenerators (markedMulti hf.multi Z) m 1 2, ∀ ⦃x v⦄,
          (markedMulti hf.multi Z).TriClass x y v →
            x ∈ markedPoint hf.multi Z 0 1 '' hf.gens S 0 1 →
              v ∈ markedPoint hf.multi Z 0 2 '' hf.gens T 0 2) ∨
      ∃ hd : Q.d = P.d, (∀ k, c' k = imageCircles Φ hd (c k)) ∧
        (∀ x, h'.diagram.generatorEquiv x ∈ hf'.gens T' 0 2 → x ∈ hf.gens T 0 2) ∧
          AgreeOn Φ (circleSpan (c 0) ⊓ (circleSpan (c 1) ⊔ circleSpan (c 2))) (cls W) (cls W')) :
    CommSq (H.hom r q) (circleCarry m m' h hκ) (circleCarry m m' h' hκ') (H'.hom r' q') := by
  have C := H.isUpperCorner.product
  have C' := H'.isUpperCorner.product
  have hM : IsCarriedMulti hf.multi hf'.multi id Φ := isCarriedMulti_of_curve (i := 0) (j := 1)
    (hij := by decide) h.diagram fun k => by
      fin_cases k
      exacts [h.diagram.lower, h.diagram.upper, h'.diagram.upper]
  obtain ⟨Δ, Δ', r₀, q₀, r₀', q₀', h₀, h₀', t, t', hr, hq, hr', hq', ht, ht', e⟩ :=
    exists_regular_upper_of_isCarried (hjl := by decide) (hκ₁ := hκ) (hκ₃ := hκ') h h' hM hc
      (H.hasChangedHoms Z).toHasUpperHoms (H'.hasChangedHoms Z').toHasUpperHoms
  obtain rfl : H.hom r₀ q₀ = t := upperPathHom_eq H.hasChangedHoms H.isUpperCorner hr hq ht
  obtain rfl : H'.hom r₀' q₀' = t' :=
    upperPathHom_eq H'.hasChangedHoms H'.isUpperCorner hr' hq' ht'
  exact ⟨comp_eq_of_squares e
    (circlePathIso_comp_circleCarry h h₀ (hk := C.one) (hS := C.fst) (hk' := C'.one)
      (hS' := C'.fst))
    (circlePathIso_comp_circleCarry h₀' h' (hk := C.one) (hS := C.top) (hk' := C'.one)
      (hS' := C'.top))
    (upperPathHom_comp_signedPathIso H.hasChangedHoms H.isUpperCorner C.one C.top r₀ q₀ q)
    (signedPathIso_comp_upperPathHom H.hasChangedHoms H.isUpperCorner C.one C.fst r r₀ q)
    (upperPathHom_comp_signedPathIso H'.hasChangedHoms H'.isUpperCorner C'.one C'.top r₀' q₀' q')
    (signedPathIso_comp_upperPathHom H'.hasChangedHoms H'.isUpperCorner C'.one C'.fst r' r₀' q')⟩

end Families

section Upper

variable {S T : TupleSystem P} {a b c : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hc : IsDiagramFamily P c} {hab : CurveFamily.Crosses a b}
  {hac : CurveFamily.Crosses a c} {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hab Z}

/-- **Changes of the upper circles** commute with a diffeomorphism. -/
theorem circleUpperHom_comp_circleCarry {q : CirclePath S ha hc hac Z} {S' : TupleSystem Q}
    {a' b' c' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
    {hc' : IsDiagramFamily Q c'} {hab' : CurveFamily.Crosses a' b'}
    {hac' : CurveFamily.Crosses a' c'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hab' Z'} {q' : CirclePath S' ha' hc' hac' Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    {hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W')}
    {hκ' : AgreeOn Φ (circleSpan a ⊓ circleSpan c) (cls W) (cls W')}
    (H : IsSided m .hat S ![a, b, c] {0} {1, 2})
    (H' : IsSided m' .hat S' ![a', b', c'] {0} {1, 2}) :
    circleUpperHom W m H r q ≫ circleCarry m m' h' hκ' =
      circleCarry m m' h hκ ≫ circleUpperHom W' m' H' r' q' := by
  have HZ := H.choose_spec.marked Z
  have h₁ : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := .inl rfl
  have h₂ : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := .inr rfl
  have e : CommSq (circleUpperHom W m H r q) (circleCarry m m' h hκ) (circleCarry m m' h' hκ')
      (circleUpperHom W' m' H' r' q') :=
    (hasCircleHoms_of_isSided W m H).commSq_circleCarry (hf := H.choose) (hf' := H'.choose)
      (hasCircleHoms_of_isSided W' m' H') h h' (.inl ⟨(HZ.upper.isBlock 2 h₂ 1 h₁).le,
        fun y hy x v ψ => (HZ.mem_upper 0 rfl 1 h₁ 2 h₂ (by decide) y hy x v ⟨ψ⟩).1⟩)
  exact e.w

variable {q : CirclePath T ha hc hac Z} {hd : Q.d = P.d} {S' T' : TupleSystem Q}
  {ha' : IsDiagramFamily Q (imageCircles Φ hd a)} {hb' : IsDiagramFamily Q (imageCircles Φ hd b)}
  {hc' : IsDiagramFamily Q (imageCircles Φ hd c)}
  {hab' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd b)}
  {hac' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd c)}
  {Z' : MarkedSurface Q.Surface} {r' : CirclePath S' ha' hb' hab' Z'}
  {q' : CirclePath T' ha' hc' hac' Z'}

/-- **Exchanges of the upper circles** commute with a diffeomorphism. -/
theorem circleTurnHom_comp_circleCarry (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    (hS : ∀ x, h'.diagram.generatorEquiv x ∈
      {x | x.1 ∈ T' (imageCircles Φ hd a) (imageCircles Φ hd c)} → x ∈ {x | x.1 ∈ T a c})
    (hκ : AgreeOn Φ (circleSpan a ⊓ (circleSpan b ⊔ circleSpan c)) (cls W) (cls W'))
    {hκb : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W')}
    {hκc : AgreeOn Φ (circleSpan a ⊓ circleSpan c) (cls W) (cls W')}
    (H : AreTurned W m S T ![a, b, c] ![0, 1, 2])
    (H' : AreTurned W' m' S' T' ![imageCircles Φ hd a, imageCircles Φ hd b, imageCircles Φ hd c]
      ![0, 1, 2]) :
    circleTurnHom W m H r q ≫ circleCarry m m' h' hκc =
      circleCarry m m' h hκb ≫ circleTurnHom W' m' H' r' q' := by
  have e : CommSq (circleTurnHom W m H r q) (circleCarry m m' h hκb) (circleCarry m m' h' hκc)
      (circleTurnHom W' m' H' r' q') :=
    (H.hasCircleHoms rfl rfl rfl).commSq_circleCarry (hf := H.areFamilies)
      (hf' := H'.areFamilies) (H'.hasCircleHoms rfl rfl rfl) h h'
      (.inr ⟨hd, fun k => by fin_cases k <;> rfl, hS, hκ⟩)
  exact e.w

end Upper

section Lower

section Families

variable {c : Fin 3 → CircleFamily P} {c' : Fin 3 → CircleFamily Q} {hf : AreFamilies P c}
  {hf' : AreFamilies Q c'} {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface}
  {S : TupleSystem P} {S' : TupleSystem Q}
  {r : CirclePath S (hf.isDiagramFamily 1) (hf.isDiagramFamily 2) (hf.crosses 1 2 (by decide)) Z}
  {q : CirclePath S (hf.isDiagramFamily 0) (hf.isDiagramFamily 2) (hf.crosses 0 2 (by decide)) Z}
  {r' : CirclePath S' (hf'.isDiagramFamily 1) (hf'.isDiagramFamily 2)
    (hf'.crosses 1 2 (by decide)) Z'}
  {q' : CirclePath S' (hf'.isDiagramFamily 0) (hf'.isDiagramFamily 2)
    (hf'.crosses 0 2 (by decide)) Z'}

/-- Changes of the lower circles of three families commute with a diffeomorphism. -/
theorem commSq_circleLowerMap (H : IsSided m .hat S c {0, 1} {2})
    (H' : IsSided m' .hat S' c' {0, 1} {2}) (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    {hκ hκ'} :
    CommSq (circleLowerMap W m H r q) (circleCarry m m' h hκ) (circleCarry m m' h' hκ')
      (circleLowerMap W' m' H' r' q') := by
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have m₀ : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := .inl rfl
  have m₁ : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := .inr rfl
  have HZ := H.choose_spec.marked Z
  have HZ' := H'.choose_spec.marked Z'
  have s₁ := H.choose_spec.isDiscSetting m₁ (mem_singleton 2) h₁₂
  have s₂ := H.choose_spec.isDiscSetting m₀ (mem_singleton 2) h₀₂
  have s₁' := H'.choose_spec.isDiscSetting m₁ (mem_singleton 2) h₁₂
  have s₂' := H'.choose_spec.isDiscSetting m₀ (mem_singleton 2) h₀₂
  have hM : IsCarriedMulti hf.multi hf'.multi id Φ := isCarriedMulti_of_curve (i := 1) (j := 2)
    (hij := h₁₂) h.diagram fun k => by
      fin_cases k
      exacts [h'.diagram.lower, h.diagram.lower, h.diagram.upper]
  obtain ⟨Δ, Δ', r₀, q₀, r₀', q₀', h₀, h₀', t, t', hr, hq, hr', hq', ht, ht', e⟩ :=
    exists_regular_lower_of_isCarried (hij := h₀₁) (hκ₂ := hκ) (hκ₃ := hκ') h h' hM
      (HZ.lower.isBlock 0 m₀ 1 m₁).le
      (fun x hx y v ψ => (HZ.mem_lower 0 m₀ 1 m₁ 2 rfl h₀₁ x hx y v ⟨ψ⟩).1)
      (hasChangedLowerHoms_of_isSideSetting HZ _ m₀ m₁ rfl h₀₁ h₁₂ h₀₂).toHasLowerHoms
      (hasChangedLowerHoms_of_isSideSetting HZ' _ m₀ m₁ rfl h₀₁ h₁₂ h₀₂).toHasLowerHoms
  obtain rfl : circleLowerMap W m H r₀ q₀ = t :=
    sideLowerHom_eq H.choose_spec W _ _ _ _ _ _ hr hq ht
  obtain rfl : circleLowerMap W' m' H' r₀' q₀' = t' :=
    sideLowerHom_eq H'.choose_spec W' _ _ _ _ _ _ hr' hq' ht'
  exact ⟨comp_eq_of_squares e
    (circlePathIso_comp_circleCarry h h₀ (hk := HZ.one) (hS := s₁) (hk' := HZ'.one) (hS' := s₁'))
    (circlePathIso_comp_circleCarry h₀' h' (hk := HZ.one) (hS := s₂) (hk' := HZ'.one)
      (hS' := s₂'))
    (sideLowerHom_comp_signedPathIso H.choose_spec W _ _ _ _ _ _ s₂ r₀ q₀ q)
    (signedPathIso_comp_sideLowerHom H.choose_spec W _ _ _ _ _ _ s₁ r r₀ q)
    (sideLowerHom_comp_signedPathIso H'.choose_spec W' _ _ _ _ _ _ s₂' r₀' q₀' q')
    (signedPathIso_comp_sideLowerHom H'.choose_spec W' _ _ _ _ _ _ s₁' r' r₀' q')⟩

end Families

/-- **Changes of the lower circles** commute with a diffeomorphism. -/
theorem circleLowerHom_comp_circleCarry {S : TupleSystem P} {a b c : CircleFamily P}
    {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b} {hc : IsDiagramFamily P c}
    {hbc : CurveFamily.Crosses b c} {hac : CurveFamily.Crosses a c} {Z : MarkedSurface P.Surface}
    {r : CirclePath S hb hc hbc Z} {q : CirclePath S ha hc hac Z} {S' : TupleSystem Q}
    {a' b' c' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
    {hc' : IsDiagramFamily Q c'} {hbc' : CurveFamily.Crosses b' c'}
    {hac' : CurveFamily.Crosses a' c'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' hb' hc' hbc' Z'} {q' : CirclePath S' ha' hc' hac' Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    {hκ : AgreeOn Φ (circleSpan b ⊓ circleSpan c) (cls W) (cls W')}
    {hκ' : AgreeOn Φ (circleSpan a ⊓ circleSpan c) (cls W) (cls W')}
    (H : IsSided m .hat S ![a, b, c] {0, 1} {2})
    (H' : IsSided m' .hat S' ![a', b', c'] {0, 1} {2}) :
    circleLowerHom W m H r q ≫ circleCarry m m' h' hκ' =
      circleCarry m m' h hκ ≫ circleLowerHom W' m' H' r' q' := by
  have e : CommSq (circleLowerHom W m H r q) (circleCarry m m' h hκ) (circleCarry m m' h' hκ')
      (circleLowerHom W' m' H' r' q') :=
    commSq_circleLowerMap (hf := H.choose) (hf' := H'.choose) H H' h h'
  exact e.w

end Lower

end RefinedNotions.SignedNaturality
