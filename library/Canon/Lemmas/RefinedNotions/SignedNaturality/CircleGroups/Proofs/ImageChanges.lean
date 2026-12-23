/-
Regular changes of circles commute with the diffeomorphisms of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedChoices
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.OrderedSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarrySquares

/-!
# Regular changes of carried circles

A diffeomorphism carries three families of circles of one surface to those of another one.  If hat
tops make unique morphisms on both surfaces, then there are regular paths that the diffeomorphism
carries to regular paths, and changes of the upper or of the lower circles that commute with the
diffeomorphism.  The two families that are changed have the same windings; for the upper circles the
diffeomorphism may keep the order and the parameters of all circles instead.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasCarriedSigns_families`: signs of the points.
* `RefinedNotions.SignedNaturality.exists_regular_upper_of_isCarried`,
  `RefinedNotions.SignedNaturality.exists_regular_lower_of_isCarried`: the paths and the changes.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {N : ℕ}
  {c : Fin N → CircleFamily P} {c' : Fin N → CircleFamily Q} {hf : AreFamilies P c}
  {hf' : AreFamilies Q c'} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface} {W : C(P.Surface, Circle)}
  {W' : C(Q.Surface, Circle)}

/-- A diffeomorphism carries families of circles if it does so for each of them. -/
theorem isCarriedMulti_of_curve
    (h : IsCarriedDiagram (hf.multi.pair i j hij) (hf'.multi.pair i j hij) Φ)
    (hc : ∀ k, (range fun n => range (Φ ∘ c k n)) = range (range ∘ c' k)) :
    IsCarriedMulti hf.multi hf'.multi id Φ where
  surjective := surjective_id
  genus := by
    have := (hf.multi.pair i j hij).d_add_one
    have := (hf'.multi.pair i j hij).d_add_one
    have := h.d_eq
    have := h.one
    have := h.one'
    change (hf'.multi.pair i j hij).genus = (hf.multi.pair i j hij).genus
    omega
  one := h.one
  one' := h.one'
  curve := hc
  w := h.basepoint

/-- Points on a marked surface that are carried to points of generators are such points. -/
theorem mem_image_markedPoint_of_carries {κ : Z.Carrier → Z'.Carrier}
    (hκ : ∀ x, κ (Z.map x) = Z'.map (Φ x))
    (h : IsCarriedDiagram (hf.multi.pair i j hij) (hf'.multi.pair i j hij) Φ)
    {S : Set (hf.multi.Generator i j)} {S' : Set (hf'.multi.Generator i j)}
    (hS : ∀ x, h.generatorEquiv x ∈ S' → x ∈ S) {v v'}
    (hv : v' ∈ markedPoint hf'.multi Z' i j '' S') (hc : Carries κ v.1 v'.1) :
    v ∈ markedPoint hf.multi Z i j '' S := by
  obtain ⟨x', hx', rfl⟩ := hv
  obtain ⟨x, rfl⟩ := (markedPoint hf.multi Z i j).surjective v
  refine mem_image_of_mem _ (hS x ?_)
  have e := (carries_markedGenerator h hκ x).unique hc
  rwa [(markedPoint hf'.multi Z' i j).injective (Subtype.ext e)]

/-- **Signs of the points** of two of the families, of which those in `A` count. -/
theorem exists_hasCarriedSigns_families (hM : IsCarriedMulti hf.multi hf'.multi id Φ)
    (hΦ : IsOrientationPreservingOn Φ univ) {κ : Z.Carrier ≃ₜ Z'.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z'.map (Φ p)) {A : Set (Fin N)} (hij : i ≠ j) (hA : j ∈ A → i ∈ A)
    (hW : i ∈ A → j ∉ A → AgreeOn Φ (circleSpan (c i) ⊓ circleSpan (c j)) (cls W) (cls W')) :
    ∃ p, HasCarriedSigns κ ((markedMulti hf.multi Z).curve i) ((markedMulti hf.multi Z).curve j)
      (sideTwist (M := hf.multi) W A Z) p ((markedMulti hf'.multi Z').curve i)
      ((markedMulti hf'.multi Z').curve j) (sideTwist (M := hf'.multi) W' A Z') := by
  have h₁ : ∀ a, (markedMulti hf.multi Z).curve a ∈ (markedMulti hf.multi Z).curve '' A ↔ a ∈ A :=
    fun _ => (injective_curve _).mem_set_image
  have h₂ : ∀ a, (markedMulti hf'.multi Z').curve a ∈ (markedMulti hf'.multi Z').curve '' A ↔
    a ∈ A := fun _ => (injective_curve _).mem_set_image
  exact exists_hasCarriedSigns_marked (hM.pair hΦ hij) hκ hm ((h₁ i).trans (h₂ i).symm)
    ((h₁ j).trans (h₂ j).symm) (fun h => (h₁ i).2 (hA ((h₁ j).1 h))) fun h h' =>
      hW ((h₁ i).1 h) fun hj => h' ((h₁ j).2 hj)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S T : TupleSystem P} {S' T' : TupleSystem Q} {m : Fin P.k}
  {m' : Fin Q.k}

/-- **Regular changes of the upper circles** commute with the diffeomorphism if the last two
families have the same windings, or if the circles on the second surface are the images of those on
the first one with their order and parameters. -/
theorem exists_regular_upper_of_isCarried
    {r : CirclePath S (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij) Z}
    {q : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z}
    {r' : CirclePath S' (hf'.isDiagramFamily i) (hf'.isDiagramFamily j) (hf'.crosses i j hij) Z'}
    {q' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil) Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q') (hM : IsCarriedMulti hf.multi hf'.multi id Φ)
    (hc : (windingSpan (range (range ∘ (markedMulti hf.multi Z).curve l)) ≤
          windingSpan (range (range ∘ (markedMulti hf.multi Z).curve j)) ∧
        ∀ y ∈ torsionGenerators (markedMulti hf.multi Z) m j l, ∀ ⦃x v⦄,
          (markedMulti hf.multi Z).TriClass x y v →
            x ∈ markedPoint hf.multi Z i j '' hf.gens S i j →
              v ∈ markedPoint hf.multi Z i l '' hf.gens T i l) ∨
      ∃ hd : Q.d = P.d, (∀ k, c' k = imageCircles Φ hd (c k)) ∧
        (∀ x, h'.diagram.generatorEquiv x ∈ hf'.gens T' i l → x ∈ hf.gens T i l) ∧
          AgreeOn Φ (circleSpan (c i) ⊓ (circleSpan (c j) ⊔ circleSpan (c l))) (cls W) (cls W'))
    (H : (sideRule (M := hf.multi) W {i} Z).HasUpperHoms (D := markedMulti hf.multi Z) m hij hjl hil
      (markedPoint hf.multi Z i j '' hf.gens S i j) (markedPoint hf.multi Z i l '' hf.gens T i l))
    (H' : (sideRule (M := hf'.multi) W' {i} Z').HasUpperHoms (D := markedMulti hf'.multi Z') m' hij
      hjl hil (markedPoint hf'.multi Z' i j '' hf'.gens S' i j)
      (markedPoint hf'.multi Z' i l '' hf'.gens T' i l)) {hκ₁ hκ₃} :
    ∃ (Δ : MultiAnalyticData hf.multi) (Δ' : MultiAnalyticData hf'.multi)
      (r₀ : CirclePath S (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij) Z)
      (q₀ : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z)
      (r₀' : CirclePath S' (hf'.isDiagramFamily i) (hf'.isDiagramFamily j) (hf'.crosses i j hij) Z')
      (q₀' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil) Z')
      (h₀ : IsCarried Φ r₀ r₀') (h₀' : IsCarried Φ q₀ q₀'), ∃ t t',
      (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i j hij r₀.2.1 ∧
      (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i l hil q₀.2.1 ∧
      (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i j hij r₀'.2.1 ∧
      (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i l hil q₀'.2.1 ∧
      IsSurfaceUpperHom (M := hf.multi) W {i} m hij hjl hil (hf.gens S i j) (hf.gens T i l) Δ
        r₀.2.1 q₀.2.1 t ∧
      IsSurfaceUpperHom (M := hf'.multi) W' {i} m' hij hjl hil (hf'.gens S' i j) (hf'.gens T' i l)
        Δ' r₀'.2.1 q₀'.2.1 t' ∧
      t ≫ circleCarry m m' h₀' hκ₃ = circleCarry m m' h₀ hκ₁ ≫ t' := by
  have hA : ∀ {P : PointedDiagram} {c : Fin N → CircleFamily P} (hf : AreFamilies P c)
      {Z : MarkedSurface P.Surface} {a : Fin N},
      (markedMulti hf.multi Z).curve a ∈ (markedMulti hf.multi Z).curve '' {i} ↔ a = i :=
    fun hf => (injective_curve _).mem_set_image
  obtain ⟨κ, hκ, hm, -⟩ := h.path
  obtain ⟨Δ, Δ', J, J', hJ, hJ', hJJ, hK⟩ := exists_carried_choices (M := hf.multi)
    (M' := hf'.multi) hM hκ hm h.diagram.orientation
  obtain ⟨K, K', hK, hK', hKK⟩ := hK hij hjl hil
  obtain ⟨θ, hθ⟩ := H.hasHatTop _ (hJ j l hjl)
  let r₀ : CirclePath S (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij) Z :=
    ⟨_, lowPathOf _ (hJ i j hij)⟩
  let q₀ : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z :=
    ⟨_, lowPathOf _ (hJ i l hil)⟩
  let r₀' : CirclePath S' (hf'.isDiagramFamily i) (hf'.isDiagramFamily j) (hf'.crosses i j hij)
    Z' := ⟨_, lowPathOf _ (hJ' i j hij)⟩
  let q₀' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil)
    Z' := ⟨_, lowPathOf _ (hJ' i l hil)⟩
  have h₀ : IsCarried Φ r₀ r₀' := ⟨h.diagram, h.mem, h.isClassClosed, κ, hκ, hm, hJJ i j⟩
  have h₀' : IsCarried Φ q₀ q₀' := ⟨h'.diagram, h'.mem, h'.isClassClosed, κ, hκ, hm, hJJ i l⟩
  obtain ⟨p, H₁⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i}) hM
    h.diagram.orientation hκ hm hij (fun h => (hij.symm h).elim) fun _ _ => hκ₁
  obtain ⟨_, H₂⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i}) hM
    h.diagram.orientation hκ hm hjl (fun h => (hil.symm h).elim) fun h => (hij.symm h).elim
  obtain ⟨s, H₃⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i}) hM
    h.diagram.orientation hκ hm hil (fun h => (hil.symm h).elim) fun _ _ => hκ₃
  obtain ⟨t, ht⟩ := H.exists_isSurfaceUpperHom (M := hf.multi) (hJ i j hij) (hJ i l hil) rfl
    hij.symm hil.symm
  obtain ⟨t', ht'⟩ := H'.exists_isSurfaceUpperHom (M := hf'.multi) (hJ' i j hij) (hJ' i l hil) rfl
    hij.symm hil.symm
  refine ⟨Δ, Δ', r₀, q₀, r₀', q₀', h₀, h₀', t, t', hJ i j hij, hJ i l hil, hJ' i j hij,
    hJ' i l hil, ht, ht', ?_⟩
  refine IsSurfaceUpperHom.comp_circleCarry (r := r₀) (q := q₀) (r' := r₀') (q' := q₀') hm ht ht' H
    H' (hJ i j hij) (hJ i l hil) (hJ' i j hij) (hJ' i l hil) h₀ h₀' H₁ H₃ rfl hij.symm hil.symm rfl
      hij.symm hil.symm fun hι₁ hι₃ => ?_
  have hw := (hm _).trans (congrArg Z'.map (h.diagram.basepoint m m'))
  obtain ⟨hs, hS⟩ | ⟨hd, hc, hS, hW⟩ := hc
  · exact hasUpperSquare_of_hasCarriedSigns H₁ H₂ H₃ hw (hJ i j hij) (hJ j l hjl) (hJ i l hil) hK
      (hJ' i j hij) (hJ' j l hjl) (hJ' i l hil) hK' (hJJ i j) (hJJ j l) (hJJ i l) hKK H.corner
      H'.corner hS (inf_le_left.trans hs) hι₁ hι₃ hθ
  · have he : ∀ a k, (markedMulti hf'.multi Z').curve a k =
        (κ : C(Z.Carrier, Z'.Carrier)) ∘ (markedMulti hf.multi Z).curve a (Fin.cast hd k) :=
      fun a k => funext fun t => (congrArg (fun f => Z'.map (f k t)) (hc a)).trans (hm _).symm
    refine hasUpperSquare_image (g := (κ : C(Z.Carrier, Z'.Carrier))) hd (he i) (he j) (he l) H₁ H₂
      H₃ ?_ ((hA hf).2 rfl) (fun h => hij ((hA hf).1 h).symm) (fun h => hil ((hA hf).1 h).symm)
      ((hA hf').2 rfl) (fun h => hij ((hA hf').1 h).symm) (fun h => hil ((hA hf').1 h).symm) hw
      (hJ i j hij) (hJ j l hjl) (hJ i l hil) hK (hJ' i j hij) (hJ' j l hjl) (hJ' i l hil) hK'
      (hJJ i j) (hJJ j l) (hJJ i l) hKK H.corner H'.corner (fun v v' hv hc =>
        mem_image_markedPoint_of_carries (hij := hil) hm h'.diagram hS hv hc) hι₁ hι₃ hθ
    rintro s ⟨hs, hs'⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hs'
    exact modEq_of_comp_pullback hm (hW _ ⟨comp_pullback_mem_of_marked hs, Submodule.mem_sup.2
      ⟨_, comp_pullback_mem_of_marked hy, _, comp_pullback_mem_of_marked hz, rfl⟩⟩)

/-- **Regular changes of the lower circles** commute with the diffeomorphism if the first two
families have the same windings. -/
theorem exists_regular_lower_of_isCarried
    {r : CirclePath S (hf.isDiagramFamily j) (hf.isDiagramFamily l) (hf.crosses j l hjl) Z}
    {q : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z}
    {r' : CirclePath S' (hf'.isDiagramFamily j) (hf'.isDiagramFamily l) (hf'.crosses j l hjl) Z'}
    {q' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil) Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q') (hM : IsCarriedMulti hf.multi hf'.multi id Φ)
    (hs : windingSpan (range (range ∘ (markedMulti hf.multi Z).curve i)) ≤
      windingSpan (range (range ∘ (markedMulti hf.multi Z).curve j)))
    (hS : ∀ x ∈ torsionGenerators (markedMulti hf.multi Z) m i j, ∀ ⦃y v⦄,
      (markedMulti hf.multi Z).TriClass x y v → y ∈ markedPoint hf.multi Z j l '' hf.gens S j l →
        v ∈ markedPoint hf.multi Z i l '' hf.gens T i l)
    (H : (sideRule (M := hf.multi) W {i, j} Z).HasLowerHoms (D := markedMulti hf.multi Z) m hij hjl
      hil (markedPoint hf.multi Z j l '' hf.gens S j l)
      (markedPoint hf.multi Z i l '' hf.gens T i l))
    (H' : (sideRule (M := hf'.multi) W' {i, j} Z').HasLowerHoms (D := markedMulti hf'.multi Z') m'
      hij hjl hil (markedPoint hf'.multi Z' j l '' hf'.gens S' j l)
      (markedPoint hf'.multi Z' i l '' hf'.gens T' i l)) {hκ₂ hκ₃} :
    ∃ (Δ : MultiAnalyticData hf.multi) (Δ' : MultiAnalyticData hf'.multi)
      (r₀ : CirclePath S (hf.isDiagramFamily j) (hf.isDiagramFamily l) (hf.crosses j l hjl) Z)
      (q₀ : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z)
      (r₀' : CirclePath S' (hf'.isDiagramFamily j) (hf'.isDiagramFamily l) (hf'.crosses j l hjl) Z')
      (q₀' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil) Z')
      (h₀ : IsCarried Φ r₀ r₀') (h₀' : IsCarried Φ q₀ q₀'), ∃ t t',
      (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 j l hjl r₀.2.1 ∧
      (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i l hil q₀.2.1 ∧
      (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 j l hjl r₀'.2.1 ∧
      (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i l hil q₀'.2.1 ∧
      IsSurfaceLowerHom (M := hf.multi) W {i, j} m hij hjl hil (hf.gens S j l) (hf.gens T i l) Δ
        r₀.2.1 q₀.2.1 t ∧
      IsSurfaceLowerHom (M := hf'.multi) W' {i, j} m' hij hjl hil (hf'.gens S' j l)
        (hf'.gens T' i l) Δ' r₀'.2.1 q₀'.2.1 t' ∧
      t ≫ circleCarry m m' h₀' hκ₃ = circleCarry m m' h₀ hκ₂ ≫ t' := by
  have hi : i ∈ ({i, j} : Set (Fin N)) := .inl rfl
  have hj : j ∈ ({i, j} : Set (Fin N)) := .inr rfl
  have hl : l ∉ ({i, j} : Set (Fin N)) := by simp [hil.symm, hjl.symm]
  obtain ⟨κ, hκ, hm, -⟩ := h.path
  obtain ⟨Δ, Δ', J, J', hJ, hJ', hJJ, hK⟩ := exists_carried_choices (M := hf.multi)
    (M' := hf'.multi) hM hκ hm h.diagram.orientation
  obtain ⟨K, K', hK, hK', hKK⟩ := hK hij hjl hil
  obtain ⟨θ, hθ⟩ := H.hasHatTop _ (hJ i j hij)
  let r₀ : CirclePath S (hf.isDiagramFamily j) (hf.isDiagramFamily l) (hf.crosses j l hjl) Z :=
    ⟨_, lowPathOf _ (hJ j l hjl)⟩
  let q₀ : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z :=
    ⟨_, lowPathOf _ (hJ i l hil)⟩
  let r₀' : CirclePath S' (hf'.isDiagramFamily j) (hf'.isDiagramFamily l) (hf'.crosses j l hjl)
    Z' := ⟨_, lowPathOf _ (hJ' j l hjl)⟩
  let q₀' : CirclePath T' (hf'.isDiagramFamily i) (hf'.isDiagramFamily l) (hf'.crosses i l hil)
    Z' := ⟨_, lowPathOf _ (hJ' i l hil)⟩
  have h₀ : IsCarried Φ r₀ r₀' := ⟨h.diagram, h.mem, h.isClassClosed, κ, hκ, hm, hJJ j l⟩
  have h₀' : IsCarried Φ q₀ q₀' := ⟨h'.diagram, h'.mem, h'.isClassClosed, κ, hκ, hm, hJJ i l⟩
  obtain ⟨_, H₁⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i, j}) hM
    h.diagram.orientation hκ hm hij (fun _ => hi) fun _ h => (h hj).elim
  obtain ⟨p, H₂⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i, j}) hM
    h.diagram.orientation hκ hm hjl (fun h => (hl h).elim) fun _ _ => hκ₂
  obtain ⟨s, H₃⟩ := exists_hasCarriedSigns_families (W := W) (W' := W') (A := {i, j}) hM
    h.diagram.orientation hκ hm hil (fun h => (hl h).elim) fun _ _ => hκ₃
  obtain ⟨t, ht⟩ := H.exists_isSurfaceLowerHom (M := hf.multi) (hJ j l hjl) (hJ i l hil) hi hj hl
  obtain ⟨t', ht'⟩ := H'.exists_isSurfaceLowerHom (M := hf'.multi) (hJ' j l hjl) (hJ' i l hil) hi hj
    hl
  refine ⟨Δ, Δ', r₀, q₀, r₀', q₀', h₀, h₀', t, t', hJ j l hjl, hJ i l hil, hJ' j l hjl,
    hJ' i l hil, ht, ht', ?_⟩
  refine IsSurfaceLowerHom.comp_circleCarry (r := r₀) (q := q₀) (r' := r₀') (q' := q₀') hm ht ht' H
    H' (hJ j l hjl) (hJ i l hil) (hJ' j l hjl) (hJ' i l hil) h₀ h₀' H₂ H₃ hi hj hl hi hj hl
      fun hι₂ hι₃ => ?_
  exact hasLowerSquare_of_hasCarriedSigns H₁ H₂ H₃
    ((hm _).trans (congrArg Z'.map (h.diagram.basepoint m m'))) (hJ i j hij) (hJ j l hjl)
    (hJ i l hil) hK (hJ' i j hij) (hJ' j l hjl) (hJ' i l hil) hK' (hJJ i j) (hJJ j l) (hJJ i l) hKK
    H.corner H'.corner hS (inf_le_right.trans (sup_le hs le_rfl)) hι₂ hι₃ hθ

end RefinedNotions.SignedNaturality
