/-
Diffeomorphisms that are sewn to a turn of the torus, and the maps that add a crossing.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.LastCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.AddedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendMotions

/-!
# Carried crossings

A torus takes the place of a disc of a surface.  A diffeomorphism of the surface that turns the disc
is sewn to one of the torus that keeps the coordinate circles.  The two carry the signed complexes
of circles off the disc, and of these with a coordinate circle each, to those of the images.  This
commutes with the maps `x ↦ x × {p}` for the crossing `p` of the coordinate circles.

## Main results

* `RefinedNotions.SignedNaturality.isCarrySign_of_eq`: the signs of the generators of circles that are
  carried with their parameters.
* `RefinedNotions.SignedNaturality.isCarrySign_of_isLastChange`: those of circles whose last ones get
  other parameters.
* `RefinedNotions.SignedNaturality.IsCrossingHom.comp_circleCarry`: the maps commute.
-/

open CategoryTheory Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.NeckTriangles Bruschlinsky RefinedNotions.SignedNecks
open FarFloer.Signs hiding crossAngle
open FloerTheory.AbsoluteGrading (mem_newMap_source)
open FloerAnalysis.Orientation
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

section Parameters

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- Circles that are carried with their parameters. -/
theorem carriesCircles_of_eq (h : ∀ k, a' k = τ ∘ a k) : CarriesCircles τ a a' :=
  ⟨1, fun k => (congrArg range (h k)).trans (range_comp _ _)⟩

/-- **Circles carried with their parameters**: the signs of the generators are those by which the
characters differ. -/
theorem hasCarriedSigns_of_eq (h : ∀ k, a' k = τ ∘ a k) (k : ∀ k, b' k = τ ∘ b k)
    (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b') {χ : ClassCharacter S d}
    {χ' : ClassCharacter S' d} {δ : Gen a b → ℤˣ}
    (hδ : ∀ ⦃x y : Gen a b⦄ (φ : Cls a b x y), χ'.disc ((carriesCircles_of_eq h).cls
      (carriesCircles_of_eq k) x y φ) = δ x * δ y * χ.disc φ) :
    HasCarriedSigns τ a b χ δ a' b' χ' := by
  obtain rfl : (fun k => τ ∘ a k) = a' := funext fun k => (h k).symm
  obtain rfl : (fun k => τ ∘ b k) = b' := funext fun l => (k l).symm
  refine .intro τ rfl H H' (carriesCircles_of_eq h) (carriesCircles_of_eq k)
    fun x y φ J J' hJ hJ' hi r hr β hβ => ?_
  have alg : ∀ p q t : ℤˣ, p * q * (t * (p * q * t)) = 1 := by decide
  rw [hδ, alg, Units.val_one, one_mul]
  exact sign_discOrientation_comp τ H.1 H.2.1 H.2.2 hJ hJ' hi hr β

end Parameters

/-- The circles of a pointed diagram are smooth families that cross. -/
theorem isSmoothFamily_pointed (D : PointedDiagram) :
    IsSmoothFamily D.lower ∧ IsSmoothFamily D.upper ∧ Crosses D.lower D.upper :=
  ⟨⟨D.isCurveFamily_lower, D.contMDiff_lower⟩, ⟨D.isCurveFamily_upper, D.contMDiff_upper⟩,
    D.crosses⟩

/-- Signs of the generators over the marked surfaces. -/
theorem IsCarrySign.of_marked {D D' : PointedDiagram}
    {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {Z : MarkedSurface D.Surface}
    {Z' : MarkedSurface D'.Surface} {W : C(D.Surface, Circle)} {W' : C(D'.Surface, Circle)}
    {κ : Z.Carrier → Z'.Carrier} (hκ : ∀ p, κ (Z.map p) = Z'.map (Φ p))
    {η : Gen (markedDiagram D Z).lower (markedDiagram D Z).upper → ℤˣ}
    (H : HasCarriedSigns κ (markedDiagram D Z).lower (markedDiagram D Z).upper
      (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
        {(markedDiagram D Z).lower}) η (markedDiagram D' Z').lower (markedDiagram D' Z').upper
      (classTwist (W'.comp (Z'.map.symm.toHomeomorph : C(Z'.Carrier, D'.Surface)))
        {(markedDiagram D' Z').lower})) {ε : D.Generator → ℤˣ}
    (h : ∀ x, ε x = η (markedGenerator D Z x)) : IsCarrySign D D' Φ Z Z' W W' ε := by
  obtain rfl : ε = η ∘ markedGenerator D Z := funext h
  refine ⟨κ, hκ, ?_⟩
  rwa [comp_assoc, Equiv.self_comp_symm]

section CarrySigns

variable {P : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface}
  {a b a₁ b₁ : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
  {hx : Crosses a b} {ha₁ : IsDiagramFamily P a₁} {hb₁ : IsDiagramFamily P b₁}
  {hx₁ : Crosses a₁ b₁} {Z Z₁ : MarkedSurface P.Surface} {W W₁ : C(P.Surface, Circle)}
  {κ : Z.Carrier ≃ₜ Z₁.Carrier}
  {δ : Gen (markedDiagram (withCircles ha hb hx) Z).lower
    (markedDiagram (withCircles ha hb hx) Z).upper → ℤˣ}

/-- **Signs of circles that are carried with their parameters.** -/
theorem isCarrySign_of_eq (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z₁.map (Φ p)) (h : ∀ k, a₁ k = Φ ∘ a k) (k : ∀ k, b₁ k = Φ ∘ b k)
    (hδ : ∀ {x y} (φ : Cls (markedDiagram (withCircles ha hb hx) Z).lower
      (markedDiagram (withCircles ha hb hx) Z).upper x y),
      (classTwist ((W₁.comp (Z₁.map.symm.toHomeomorph : C(Z₁.Carrier, P.Surface))).comp
        (κ : C(Z.Carrier, Z₁.Carrier))) {(markedDiagram (withCircles ha hb hx) Z).lower}).disc φ =
      δ x * δ y * (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, P.Surface)))
        {(markedDiagram (withCircles ha hb hx) Z).lower}).disc φ) :
    IsCarrySign (withCircles ha hb hx) (withCircles ha₁ hb₁ hx₁) Φ Z Z₁ W W₁
      (δ ∘ markedGenerator (withCircles ha hb hx) Z) := by
  let τ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z₁.Carrier := ⟨κ.toEquiv,
    (Transport.contMDiff_omega hκ.1).of_le le_top, (Transport.contMDiff_omega hκ.2).of_le le_top⟩
  have hl (i : Fin P.d) : (markedDiagram (withCircles ha₁ hb₁ hx₁) Z₁).lower i =
      τ ∘ (markedDiagram (withCircles ha hb hx) Z).lower i :=
    funext fun t => (congrArg Z₁.map (congrFun (h i) t)).trans (hm _).symm
  have hu (i : Fin P.d) : (markedDiagram (withCircles ha₁ hb₁ hx₁) Z₁).upper i =
      τ ∘ (markedDiagram (withCircles ha hb hx) Z).upper i :=
    funext fun t => (congrArg Z₁.map (congrFun (k i) t)).trans (hm _).symm
  refine .of_marked (D := withCircles ha hb hx) (D' := withCircles ha₁ hb₁ hx₁) hm
    (hasCarriedSigns_of_eq (τ := τ) hl hu
      (isSmoothFamily_pointed (markedDiagram (withCircles ha hb hx) Z))
      (isSmoothFamily_pointed (markedDiagram (withCircles ha₁ hb₁ hx₁) Z₁)) fun x y φ => ?_)
    fun _ => rfl
  have e := disc_classTwist_cls (carriesCircles_of_eq hl) (carriesCircles_of_eq hu)
    (W := W₁.comp (Z₁.map.symm.toHomeomorph : C(Z₁.Carrier, P.Surface)))
    (A := {(markedDiagram (withCircles ha hb hx) Z).lower})
    (A' := {(markedDiagram (withCircles ha₁ hb₁ hx₁) Z₁).lower}) (iff_of_true rfl rfl)
    (iff_of_false (upper_ne_lower _) (upper_ne_lower _)) φ
  exact e.trans (hδ φ)

end CarrySigns

section ModelSigns

/-- Circles over each other, with other parameters of the last ones. -/
theorem _root_.RefinedNotions.SignedNecks.IsLastChange.comp_map {F F₁ S S₁ : Type*} {d : ℕ}
    {a : Fin (d + 1) → Circle → F} {a₁ : Fin (d + 1) → Circle → F₁} {Φ : F → F₁} {f : F → S}
    {g : F₁ → S₁} {κ : S → S₁} (h : IsLastChange (fun k => Φ ∘ a k) a₁)
    (hm : ∀ p, κ (f p) = g (Φ p)) :
    IsLastChange (fun k => κ ∘ (f ∘ a k)) fun k => g ∘ a₁ k := by
  have e (k) : κ ∘ (f ∘ a k) = g ∘ (Φ ∘ a k) := funext fun t => hm _
  refine ⟨fun k => ?_, ?_⟩
  · rw [e, h.castSucc]
  · rw [e, range_comp, h.range_last, ← range_comp]

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {Φ : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (N.model hc).Surface}
  {a b a₁ b₁ : CircleFamily (N.model hc)} {ha : IsDiagramFamily (N.model hc) a}
  {hb : IsDiagramFamily (N.model hc) b} {hx : Crosses a b} {ha₁ : IsDiagramFamily (N.model hc) a₁}
  {hb₁ : IsDiagramFamily (N.model hc) b₁} {hx₁ : Crosses a₁ b₁}
  {Y Y₁ : MarkedSurface (N.model hc).Surface} {W W₁ : C((N.model hc).Surface, Circle)}
  {κ : Y.Carrier ≃ₜ Y₁.Carrier} {p : Y.Carrier}
  {δ : Gen (markedDiagram (withCircles ha hb hx) Y).lower
    (markedDiagram (withCircles ha hb hx) Y).upper → ℤˣ}

/-- **Signs of circles whose last ones get other parameters.** -/
theorem isCarrySign_of_isLastChange
    (D : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha₁ hb₁ hx₁) Φ)
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Y.map p) = Y₁.map (Φ p)) (h : IsLastChange (d := E.d) (fun k => Φ ∘ a k) a₁)
    (k : IsLastChange (d := E.d) (fun k => Φ ∘ b k) b₁)
    (hp : HasLastPoint (d := E.d) (markedDiagram (withCircles ha hb hx) Y).lower
      (markedDiagram (withCircles ha hb hx) Y).upper p)
    (hδ : ∀ {x y} (φ : Cls (markedDiagram (withCircles ha hb hx) Y).lower
      (markedDiagram (withCircles ha hb hx) Y).upper x y),
      (classTwist ((W₁.comp (Y₁.map.symm.toHomeomorph : C(Y₁.Carrier, (N.model hc).Surface))).comp
        (κ : C(Y.Carrier, Y₁.Carrier))) {(markedDiagram (withCircles ha hb hx) Y).lower}).disc φ =
      δ x * δ y * (classTwist
        (W.comp (Y.map.symm.toHomeomorph : C(Y.Carrier, (N.model hc).Surface)))
          {(markedDiagram (withCircles ha hb hx) Y).lower}).disc φ) :
    IsCarrySign (withCircles ha hb hx) (withCircles ha₁ hb₁ hx₁) Φ Y Y₁ W W₁ fun x =>
      markedSign (withCircles ha hb hx) Y x *
        markedSign (withCircles ha₁ hb₁ hx₁) Y₁ (D.generatorEquiv x) *
          δ (markedGenerator (withCircles ha hb hx) Y x) := by
  let τ : Y.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y₁.Carrier := ⟨κ.toEquiv,
    (Transport.contMDiff_omega hκ.1).of_le le_top, (Transport.contMDiff_omega hκ.2).of_le le_top⟩
  have hl : IsLastChange (d := E.d) (fun k => τ ∘ (markedDiagram (withCircles ha hb hx) Y).lower k)
      (markedDiagram (withCircles ha₁ hb₁ hx₁) Y₁).lower := h.comp_map hm
  have hu : IsLastChange (d := E.d) (fun k => τ ∘ (markedDiagram (withCircles ha hb hx) Y).upper k)
      (markedDiagram (withCircles ha₁ hb₁ hx₁) Y₁).upper := k.comp_map hm
  refine .of_marked (D := withCircles ha hb hx) (D' := withCircles ha₁ hb₁ hx₁) hm
    (hasCarriedSigns_of_isLastChange (d := E.d) (τ := τ) hl hu hp
      (isSmoothFamily_pointed (markedDiagram (withCircles ha hb hx) Y))
      (isSmoothFamily_pointed (markedDiagram (withCircles ha₁ hb₁ hx₁) Y₁)) (δ := δ)
      fun x y φ => ?_) fun x => ?_
  · have e := disc_classTwist_cls (carriesCircles_of_isLastChange hl)
      (carriesCircles_of_isLastChange hu)
      (W := W₁.comp (Y₁.map.symm.toHomeomorph : C(Y₁.Carrier, (N.model hc).Surface)))
      (A := {(markedDiagram (withCircles ha hb hx) Y).lower})
      (A' := {(markedDiagram (withCircles ha₁ hb₁ hx₁) Y₁).lower}) (iff_of_true rfl rfl)
      (iff_of_false (upper_ne_lower (markedDiagram (withCircles ha hb hx) Y))
        (upper_ne_lower (markedDiagram (withCircles ha₁ hb₁ hx₁) Y₁))) φ
    exact e.trans (hδ φ)
  · have hg := (Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 (carries_markedGenerator D hm x)
    rw [markedSign, markedSign, ← hg]
    rfl

end ModelSigns

/-- Two ways to carry a complex. -/
theorem ClassComplex.IsCarriedBy.hom_eq_of_eq {C C' : ClassComplex} {ι ι' : C.basis → C'.basis}
    {ε ε' : C.basis → ℤˣ} (h : C.IsCarriedBy C' ι ε) (h' : C.IsCarriedBy C' ι' ε') (hι : ι = ι')
    (hε : C.IsClassSign (ε * ε')) : ClassComplex.hom _ h.isMap = ClassComplex.hom _ h'.isMap := by
  subst hι
  exact h.hom_eq h' hε

section Carry

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k}
  {u u₁ : C(E.Surface, Circle)} {u' u₁' : C((N.model hc).Surface, Circle)} {X : SurfaceMotion E}
  {X' : SurfaceMotion (N.model hc)} {θ : AngleTorus → AngleTorus} {s : ℂ} {S S₁ : TupleSystem E}
  {S' S₁' : TupleSystem (N.model hc)} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {hx : Crosses a b} {ha₁ : IsDiagramFamily E (X.family a)}
  {hb₁ : IsDiagramFamily E (X.family b)} {hx₁ : Crosses (X.family a) (X.family b)}
  {ha' : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
  {hb' : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
  {hx' : Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
  {ha₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (X.family a) torusLower)}
  {hb₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (X.family b) torusUpper)}
  {hx₁' : Crosses (N.addCircle hc (X.family a) torusLower)
    (N.addCircle hc (X.family b) torusUpper)} {Z Z₁ : MarkedSurface E.Surface}
  {Y Y₁ : MarkedSurface (N.model hc).Surface} {r : CirclePath S ha hb hx Z}
  {r₁ : CirclePath S₁ ha₁ hb₁ hx₁ Z₁} {q : CirclePath (E := N.model hc) S' ha' hb' hx' Y}
  {q₁ : CirclePath (E := N.model hc) S₁' ha₁' hb₁' hx₁' Y₁}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The images of points off the disc are off the disc. -/
theorem map_notMem_source (hθ : IsTorusTurn θ s) (hX : ∀ x ∈ (N.coord.coord 0).source,
      X.map x ∈ (N.coord.coord 0).source ∧ N.coord.coord 0 (X.map x) = s * N.coord.coord 0 x)
    {x : E.Surface} (hx : x ∉ (N.coord.coord 0).source) : X.map x ∉ (N.coord.coord 0).source := by
  intro h
  have hs : s * N.coord.coord 0 (X.map x) ∈ (N.coord.coord 0).target := by
    have hz := (N.coord.coord 0).map_source h
    rw [N.target, mem_ball_zero_iff] at hz ⊢
    rwa [hθ.norm_mul_eq]
  obtain ⟨h₁, h₂⟩ := hX _ ((N.coord.coord 0).map_target hs)
  rw [(N.coord.coord 0).right_inv hs, ← mul_assoc, hθ.mul_self, one_mul] at h₂
  exact hx (X.map.injective ((N.coord.coord 0).injOn h₁ h h₂) ▸ (N.coord.coord 0).map_target hs)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The images of the circles are those with other parameters of the last one. -/
theorem isLastChange_addCircle (hθ : IsTorusTurn θ s)
    (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
    (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (θ y)) (h : N.Misses a)
    {δ : Circle → AngleTorus} (hδ : δ = torusLower ∨ δ = torusUpper) :
    IsLastChange (d := E.d) (fun k => X'.map ∘ N.addCircle hc a δ k)
      (N.addCircle hc (X.family a) δ) := by
  have e := SurfaceMotion.family_addCircle (hc := hc) hXo hXn h (δ := δ) fun t => by
    rcases hδ with rfl | rfl
    exacts [(mk_notMem_torusCoord_source t).1, (mk_notMem_torusCoord_source t).2]
  refine ⟨fun k => ?_, ?_⟩
  · exact (addCircle_castSucc _ _ k).trans ((addCircle_castSucc _ _ k).symm.trans
      (congrFun e k.castSucc).symm)
  · exact ((congrArg range (congrFun e (Fin.last E.d))).trans
      (N.range_addCircle hc _ (hθ.range_comp hδ) _)).symm

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The images of tuples with the crossing of the coordinate circles. -/
theorem carries_gluePoint {x x₁ : SymmetricProductSpace E.Surface E.d}
    {y y₁ : SymmetricProductSpace (N.model hc).Surface (N.model hc).d} (hθ : IsTorusTurn θ s)
    (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
    (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (θ y)) (h₁ : N.Misses a)
    (hx : x ∈ torus (range ∘ a)) (h : Carries X.map x x₁)
    (hy : y = gluePoint (oldMap c) (x, newMap c (AngleTorus.mk 1 1)))
    (hy₁ : y₁ = gluePoint (oldMap c) (x₁, newMap c (AngleTorus.mk 1 1))) : Carries X'.map y y₁ := by
  obtain ⟨q, hq, rfl⟩ := hx
  have e := SurfaceMotion.map_gluePoint (hc := hc) hXo hXn (q := q) (fun i h => by
    obtain ⟨t, ht⟩ : ∃ t, a i t = q i := hq i
    exact h₁ i t (ht.symm ▸ h)) (mk_notMem_torusCoord_source 1).1
  have h0 : θ (AngleTorus.mk 1 1) = AngleTorus.mk 1 1 := by
    rcases hθ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, OneHandle.halfTurn_crossings.1]
  obtain rfl : SymFamily.symmetricHomeomorph X.map (SymmetricProductSpace.mk q) = x₁ :=
    map_eq_of_carries h
  rw [h0] at e
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective y
  refine ⟨p, .refl _, hp, ?_⟩
  have e₁ := SymFamily.symmetricMap_mk X'.map p
  refine e₁.symm.trans (Eq.trans ?_ (e.trans hy₁.symm))
  exact congrArg (SymFamily.symmetricHomeomorph X'.map) (hp.trans hy)

/-- **Carried crossings**: the maps that add the crossing of the coordinate circles commute with the
morphisms of two sewn diffeomorphisms. -/
theorem IsCrossingHom.comp_circleCarry
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hu₁ : ∀ x ∉ (c.coord 0).source, u₁' (oldMap c x) = u₁ x)
    (hu₁' : ∀ y ∉ (torusCoordinates.coord 0).source, u₁' (newMap c y) = 1)
    (hθ : IsTorusTurn θ s)
    (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
      N.coord.coord 0 (X.map x) = s * N.coord.coord 0 x)
    (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
    (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (θ y)) (h₁ : N.Misses a)
    (h₂ : N.Misses b) (hr : IsCarried X.map r r₁)
    (hq : IsCarried (P := N.model hc) (Q := N.model hc) X'.map q q₁) {hκ hκ'} {g g₁}
    (hg : IsCrossingHom m u u' (AngleTorus.mk 1 1) r q g)
    (hg₁ : IsCrossingHom m u₁ u₁' (AngleTorus.mk 1 1) r₁ q₁ g₁) :
    g ≫ circleCarry (P := N.model hc) (Q := N.model hc) (W := u') (W' := u₁') m m hq hκ' =
      circleCarry (W := u) (W' := u₁) m m hr hκ ≫ g₁ := by
  obtain ⟨κ, hκ₁, hm, -⟩ := hr.path
  obtain ⟨κ', hκ₁', hm', -⟩ := hq.path
  have hl (l) (hl : l ∈
      windingSpan (range (range ∘ (markedDiagram (withCircles ha hb hx) Z).lower)) ⊓
        windingSpan (range (range ∘ (markedDiagram (withCircles ha hb hx) Z).upper))) :=
    modEq_of_comp_pullback (κ := κ) (W := u) (W' := u₁) hm (hκ _
      ⟨comp_pullback_mem_of_marked (D := E) hl.1, comp_pullback_mem_of_marked (D := E) hl.2⟩)
  obtain ⟨δ, hδ⟩ := exists_disc_classTwist_eq
    (markedDiagram (withCircles ha hb hx) Z).isCurveFamily_lower
    (markedDiagram (withCircles ha hb hx) Z).isCurveFamily_upper hl (mem_singleton _)
    (upper_ne_lower (markedDiagram (withCircles ha hb hx) Z))
  obtain ⟨δ', hδ'⟩ := exists_disc_classTwist_eq
    (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_lower
    (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_upper (fun l hl =>
      modEq_of_comp_pullback (κ := κ') hm' (hκ' _
        ⟨comp_pullback_mem_of_marked (D := N.model hc) hl.1,
          comp_pullback_mem_of_marked (D := N.model hc) hl.2⟩)) (mem_singleton _)
    (upper_ne_lower (markedDiagram (withCircles ha' hb' hx') Y))
  have e : IsCarrySign (withCircles ha hb hx) (withCircles ha₁ hb₁ hx₁) X.map Z Z₁ u u₁ _ :=
    isCarrySign_of_eq hκ₁ hm (fun _ => rfl) (fun _ => rfl) hδ
  have e' := isCarrySign_of_isLastChange hq.diagram hκ₁' hm' (isLastChange_addCircle hθ hXo hXn h₁
    (.inl rfl)) (isLastChange_addCircle hθ hXo hXn h₂ (.inr rfl)) (hasLastPoint_marked h₁ Y) hδ'
  obtain ⟨-, -, ι, -, hι, k, rfl⟩ := hg
  obtain ⟨-, -, ι₁, -, hι₁, k₁, rfl⟩ := hg₁
  have d := circleCarry_eq (m := m) (m' := m) (h := hr) (hW := hκ) e
  have d' := circleCarry_eq (P := N.model hc) (Q := N.model hc) (m := m) (m' := m) (h := hq)
    (hW := hκ') e'
  have f := k.hom_comp_hom (e'.isCarriedBy hq m m)
  have f' := (e.isCarriedBy hr m m).hom_comp_hom k₁
  refine (congrArg (CategoryStruct.comp _) d').trans (f.trans (Eq.trans ?_ (f'.symm.trans
    (congrArg (CategoryStruct.comp · _) d.symm))))
  have hmem (x) : hq.diagram.generatorEquiv (ι x).1 = (ι₁ (hr.diagram.member hr.mem x)).1 :=
    hq.diagram.carries_iff.1 (carries_gluePoint hθ hXo hXn h₁ x.1.2.1 (hr.diagram.carries_iff.2 rfl)
      (hι x) (hι₁ _))
  refine (k.trans (e'.isCarriedBy hq m m)).hom_eq_of_eq
    ((e.isCarriedBy hr m m).trans k₁) (funext fun x => Subtype.ext (hmem x)) fun x y hxy => ?_
  have alg : ∀ p q s t : ℤˣ, p * (p * q * s) * (t * q) = s * t := by decide
  have hsgn (x : (circleComplex u m r).basis) :
      markedSign (withCircles ha' hb' hx') Y (ι x).1 *
          (markedSign (withCircles ha' hb' hx') Y (ι x).1 *
            markedSign (withCircles ha₁' hb₁' hx₁') Y₁ (hq.diagram.generatorEquiv (ι x).1) *
              δ' (markedGenerator (withCircles ha' hb' hx') Y (ι x).1)) *
        (δ (markedGenerator (withCircles ha hb hx) Z x.1) *
          markedSign (withCircles ha₁' hb₁' hx₁') Y₁ (ι₁ (hr.diagram.member hr.mem x)).1) =
      δ' (markedGenerator (withCircles ha' hb' hx') Y (ι x).1) *
        δ (markedGenerator (withCircles ha hb hx) Z x.1) := by
    rw [hmem]
    exact alg _ _ _ _
  refine (hsgn x).trans (Eq.trans ?_ (hsgn y).symm)
  obtain ⟨φ'⟩ := k.classes_iff.2 hxy
  obtain ⟨φ⟩ := hxy
  have hi (p : (N.model hc).Surface) : Y₁.map.symm (κ' (Y.map p)) = X'.map p :=
    (congrArg Y₁.map.symm (hm' p)).trans (Y₁.map.symm_apply_apply _)
  have hW := isMapOver_addCircle (hc := hc) (Z := Z) (Y := Y) h₁ h₂
    (V := u.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, E.Surface)))
    (V' := u'.comp (Y.map.symm.toHomeomorph : C(Y.Carrier, (N.model hc).Surface)))
    (fun x hx => (congrArg u' (Y.map.symm_apply_apply _)).trans
      ((hu x fun h => hx ((hc.mem_source x).1 h).1).trans
        (congrArg u (Z.map.symm_apply_apply x)).symm))
    fun y hy => (congrArg u' (Y.map.symm_apply_apply _)).trans
      (hu' y (notMem_source_of_mem_range hy))
  have hV := isMapOver_addCircle (hc := hc) (Z := Z) (Y := Y) h₁ h₂
    (V := (u₁.comp (Z₁.map.symm.toHomeomorph : C(Z₁.Carrier, E.Surface))).comp
      (κ : C(Z.Carrier, Z₁.Carrier)))
    (V' := (u₁'.comp (Y₁.map.symm.toHomeomorph : C(Y₁.Carrier, (N.model hc).Surface))).comp
      (κ' : C(Y.Carrier, Y₁.Carrier)))
    (fun x hx => (congrArg u₁' ((hi _).trans (hXo x (hc.mem_oldMap_source fun h => hx h.1)))).trans
      ((hu₁ _ fun h => map_notMem_source hθ hX hx ((hc.mem_source _).1 h).1).trans (congrArg u₁
        ((congrArg Z₁.map.symm (hm x)).trans (Z₁.map.symm_apply_apply _))).symm))
    fun y hy => (congrArg u₁' ((hi _).trans (hXn y (mem_newMap_source
      hc.target (notMem_source_of_mem_range hy))))).trans
        (hu₁' _ (notMem_source_of_mem_range (hy.imp (fun ⟨t, ht⟩ => (hθ.range_comp (.inl rfl)).le
          ⟨t, congrArg θ ht⟩) fun ⟨t, ht⟩ => (hθ.range_comp (.inr rfl)).le ⟨t, congrArg θ ht⟩)))
  have ho {a : CircleFamily E} {δ : Circle → AngleTorus} (k : Fin E.d) (t : Circle) :
      Y.map (N.addCircle hc a δ k.castSucc t) = Y.map (oldMap c (Z.map.symm (Z.map (a k t)))) :=
    (congrArg Y.map (congrFun (addCircle_castSucc a δ k) t)).trans
      (congrArg (fun p => Y.map (oldMap c p)) (Z.map.symm_apply_apply _).symm)
  exact mul_eq_mul_of_isMapOver (markedDiagram (withCircles ha hb hx) Z).isCurveFamily_lower
    (markedDiagram (withCircles ha hb hx) Z).isCurveFamily_upper
    (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_lower
    (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_upper
    (i := fun p => Y.map (oldMap c (Z.map.symm p))) (Fin.castSucc_injective E.d) ho ho
    (exists_isMapOver_addCircle Z Y h₁ h₂) hW hV hl (mem_singleton _)
    (upper_ne_lower (markedDiagram (withCircles ha hb hx) Z)) (mem_singleton _)
    (upper_ne_lower (markedDiagram (withCircles ha' hb' hx') Y)) hδ hδ'
    (mem_points_gluePoint (hι x)) (mem_points_gluePoint (hι y)) φ φ'

end Carry

end RefinedNotions.SignedNaturality
