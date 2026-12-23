/-
Signed numbers of triangles of sided families of circles that are carried to others.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.Proofs.AbsoluteTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.DiscRatios
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder

/-!
# Carried numbers of triangles of sided families

A biholomorphism of surfaces carries three families of circles to others, where the order, the
directions and the parameters of the circles may change.  If two of the three families that follow
each other have the same windings, the signed numbers of triangles are carried with the signs of the
corners, up to one sign for the classes of the corners and up to signs of the odd points of the
second corner.  These appear when the parities of the first corner change.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.exists_parity_eq_add`: the parities of points.
* `RefinedNotions.SignedNaturality.exists_levelCount_triangle_eq`: the numbers of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Cls)
open FloerTheory.BorderedUniqueness (torus_eq_of_perm)
open FurtherProofs.ContactClass (class_eq_of_map_eq points_eq_of_isOver)
open FurtherProofs.FloerNaturality (isTriangleIndex_perm_iff)
open Supplements.TriangleRatio FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

section Order

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c a₁ b₁ c₁ : Fin d → Circle → S} {π ρ ϖ : Equiv.Perm (Fin d)}

/-- A rigid triangle is determined by its map. -/
theorem triangle_ext {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {x : Gen a b} {y : Gen b c} {v : Gen a c} {t t' : Weighted.Triangle a b c K x y v}
    (h : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨⟨ψ, h₀⟩, u, hu⟩ := t
  obtain ⟨⟨ψ', h₀'⟩, u', hu'⟩ := t'
  obtain rfl : u = u' := h
  obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
  rfl

/-- The rigid triangles of the same circles, in another order and with other parameters. -/
theorem exists_equiv_triangle (ha : ∀ k, range (a₁ k) = range (a (π k)))
    (hb : ∀ k, range (b₁ k) = range (b (ρ k))) (hc : ∀ k, range (c₁ k) = range (c (ϖ k)))
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x : Gen a b} {y : Gen b c}
    {v : Gen a c} {x₁ : Gen a₁ b₁} {y₁ : Gen b₁ c₁} {v₁ : Gen a₁ c₁} (hx : x₁.1 = x.1)
    (hy : y₁.1 = y.1) (hv : v₁.1 = v.1) :
    ∃ e : Weighted.Triangle a b c K x y v ≃ Weighted.Triangle a₁ b₁ c₁ K x₁ y₁ v₁, ∀ t,
      (e t).2.1 = t.2.1 ∧ ∀ w n, IsTriangleMultiplicity w (e t).1.1 n ↔
        IsTriangleMultiplicity w t.1.1 n := by
  obtain ⟨x₁, hx₁⟩ := x₁
  obtain ⟨y₁, hy₁⟩ := y₁
  obtain ⟨v₁, hv₁⟩ := v₁
  dsimp only at hx hy hv
  subst hx hy hv
  have hW : ∀ {u}, IsWhitneyTriangle (torus (range ∘ a₁)) (torus (range ∘ b₁)) (torus (range ∘ c₁))
      x.1 y.1 v.1 u ↔ IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        x.1 y.1 v.1 u := fun {u} => by
    rw [torus_eq_of_perm (a := range ∘ a) (a' := range ∘ a₁) ha,
      torus_eq_of_perm (a := range ∘ b) (a' := range ∘ b₁) hb,
      torus_eq_of_perm (a := range ∘ c) (a' := range ∘ c₁) hc]
  have hi := fun {u} (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b))
    (torus (range ∘ c)) x.1 y.1 v.1 u) => isTriangleIndex_perm_iff ha hb hc hu (hW.2 hu)
  let f : Weighted.Triangle a b c K x y v → Weighted.Triangle a₁ b₁ c₁ K ⟨x.1, hx₁⟩ ⟨y.1, hy₁⟩
      ⟨v.1, hv₁⟩ := fun t =>
    have hu := t.2.2.choose
    ⟨⟨Quot.mk _ ⟨t.2.1, hW.2 hu⟩, ((hi hu).1 0).2
      ((congrArg (IsTriangleIndex _ _ _ · 0) t.2.2.choose_spec.1).mpr t.1.2)⟩, t.2.1, hW.2 hu, rfl,
        t.2.2.choose_spec.2⟩
  refine ⟨.ofBijective f ⟨fun t t' h => triangle_ext (congrArg (fun s => s.2.1) h), fun s => ?_⟩,
    fun t => ⟨rfl, fun w n => ?_⟩⟩
  · have hu := hW.1 s.2.2.choose
    exact ⟨⟨⟨Quot.mk _ ⟨s.2.1, hu⟩, ((hi hu).1 0).1
      ((congrArg (IsTriangleIndex _ _ _ · 0) s.2.2.choose_spec.1).mpr s.1.2)⟩, s.2.1, hu, rfl,
        s.2.2.choose_spec.2⟩, triangle_ext rfl⟩
  · have := (hi t.2.2.choose).2 w n
    rwa [t.2.2.choose_spec.1] at this

end Order

section Discs

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b a₁ b₁ : Fin d → Circle → S}

/-- Paths that a biholomorphism of the surfaces carries to each other are tamed together. -/
theorem isTamedPath_of_intertwines_symMap {Ta Tb : Set (SymmetricProductSpace S d)}
    {Ta' Tb' : Set (SymmetricProductSpace S' d)}
    (hα : realDiffeomorph (Transport.symMap (d := d) τ) '' Ta = Ta')
    (hβ : realDiffeomorph (Transport.symMap (d := d) τ) '' Tb = Tb')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (h : Intertwines (realDiffeomorph (Transport.symMap τ)) J J') (hJ : IsTamedPath Ta Tb J) :
    IsTamedPath Ta' Tb' J' := by
  have hm : ∀ {T : Set (SymmetricProductSpace S d)} {T' : Set (SymmetricProductSpace S' d)},
      realDiffeomorph (Transport.symMap (d := d) τ) '' T = T' →
        MapsTo (realDiffeomorph (Transport.symMap τ)).symm T' T := by
    rintro T _ rfl _ ⟨q, hq, rfl⟩
    exact ((realDiffeomorph (Transport.symMap (d := d) τ)).symm_apply_apply q).symm ▸ hq
  exact isTamedPath_of_intertwines
    (Φ := (realDiffeomorph (Transport.symMap τ)).symm.toHomeomorph.toOpenPartialHomeomorph)
    ((Transport.symMap τ).symm.mdifferentiable (by simp)).mdifferentiableOn (hm hα) (hm hβ)
    (fun s p _ v => h.symm s p v) ((isAlmostComplexPath_iff h).2 hJ.1) hJ rfl
    (realDiffeomorph (Transport.symMap τ)).symm.contMDiff.contMDiffOn
    (realDiffeomorph (Transport.symMap τ)).contMDiff.contMDiffOn

/-- What depends on the class of a disc is determined by a representative. -/
theorem eq_of_isOver {X α : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {A B : Set X}
    (f : ∀ x y : ↥(A ∩ B), WhitneyClass A B (x : X) y → α) {x y x' y' : ↥(A ∩ B)}
    {φ : WhitneyClass A B (x : X) y} {φ' : WhitneyClass A B (x' : X) y'} {r : StripRep d X}
    (h : r.IsOver φ) (h' : r.IsOver φ') : f x y φ = f x' y' φ' := by
  obtain ⟨hx, hy⟩ := points_eq_of_isOver h h'
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hy
  rw [class_eq_of_map_eq h h' fun _ _ => rfl]

/-- Circles whose images are the carried ones are the same in another order. -/
theorem HasCarriedSigns.exists_perm {χ : ClassCharacter S d} {χ' : ClassCharacter S' d}
    {ε : Gen a b → ℤˣ} (H : HasCarriedSigns τ a b χ ε (fun k => τ ∘ a₁ k) (fun k => τ ∘ b₁ k) χ') :
    (∃ π : Equiv.Perm (Fin d), ∀ k, range (a₁ k) = range (a (π k))) ∧
      ∃ ρ : Equiv.Perm (Fin d), ∀ k, range (b₁ k) = range (b (ρ k)) := by
  obtain @⟨_, _, _, τ', hτ, -, -, ⟨π, hπ⟩, ⟨ρ, hρ⟩, -⟩ := H
  obtain rfl : τ' = τ := DFunLike.coe_injective hτ
  exact ⟨⟨π, fun k => τ'.injective.image_injective ((range_comp τ' (a₁ k)).symm.trans (hπ k))⟩, ρ,
    fun k => τ'.injective.image_injective ((range_comp τ' (b₁ k)).symm.trans (hρ k))⟩

/-- Signs that are carried to the images of other circles give the signs for these circles. -/
theorem HasCarriedSigns.haveDiscSigns {χ : ClassCharacter S d} {ε : Gen a b → ℤˣ}
    {W : C(S', Circle)} {A : Set (Fin d → Circle → S')} (H : HasCarriedSigns τ a b χ ε
      (fun k => τ ∘ a₁ k) (fun k => τ ∘ b₁ k) (classTwist W A)) (ha : IsSmoothFamily a)
    (hb : IsSmoothFamily b) (hab : Crosses a b) (ha₁ : IsSmoothFamily a₁) (hb₁ : IsSmoothFamily b₁)
    (hab₁ : Crosses a₁ b₁) {p : SymmetricProductSpace S d → ℤˣ} (hp : ∀ x : Gen a b, p x.1 = ε x) :
    HaveDiscSigns ha hb hab ha₁ hb₁ hab₁ χ
      (classTwist (W.comp ⟨τ, τ.continuous⟩) {e | (fun k => τ ∘ e k) ∈ A}) p := by
  obtain @⟨_, _, _, τ', hτ, G, G', hα, hβ, hε⟩ := H
  obtain rfl : τ' = τ := DFunLike.coe_injective hτ
  intro x y φ x' y' φ' J r β hJ hr hr' hf
  have hi := (intertwines_pullbackPath (realDiffeomorph (Transport.symMap (d := d) τ')).symm J).symm
  have hA : torus (range ∘ a) = torus (range ∘ a₁) :=
    (realDiffeomorph (Transport.symMap (d := d) τ')).injective.image_injective
      (hα.image_torus.trans (image_torus_comp τ' a₁).symm)
  have hB : torus (range ∘ b) = torus (range ∘ b₁) :=
    (realDiffeomorph (Transport.symMap (d := d) τ')).injective.image_injective
      (hβ.image_torus.trans (image_torus_comp τ' b₁).symm)
  have hJ' := isTamedPath_of_intertwines_symMap (image_torus_comp τ' a₁) (image_torus_comp τ' b₁) hi
    hJ
  have h₁ := isOver_pushRep hα.image_torus hβ.image_torus rfl rfl hr
  have h₂ := isOver_pushRep (image_torus_comp τ' a₁) (image_torus_comp τ' b₁) rfl rfl hr'
  have e₁ := hε φ (by rwa [hA, hB]) hJ' hi r hr β hf
  have e₂ := sign_discOrientation_comp τ' ha₁ hb₁ hab₁ hJ hJ' hi hr' β
  let p₁ := intersectionImage hα.image_torus hβ.image_torus
  let p₂ := intersectionImage (image_torus_comp τ' a₁) (image_torus_comp τ' b₁)
  have e₃ := eq_of_isOver (x := p₂ x') (y := p₂ y') (x' := p₁ x) (y' := p₁ y)
    (fun x y φ => (discOrientation G'.1 G'.2.1 G'.2.2).sign φ
      (pullbackPath (realDiffeomorph (Transport.symMap τ')).symm J)
      (pushRep (realDiffeomorph (Transport.symMap τ')) r) β) h₂ h₁
  have e₄ := eq_of_isOver (x := p₁ x) (y := p₁ y) (x' := p₂ x') (y' := p₂ y')
    (fun x y φ => (classTwist W A).disc (x := x) (x' := y) φ) h₁ h₂
  have e₅ : (classTwist W A).disc (x := p₂ x') (x' := p₂ y')
      (classImage (image_torus_comp τ' a₁) (image_torus_comp τ' b₁) rfl rfl φ') =
        (classTwist (W.comp ⟨τ', τ'.continuous⟩) {e | (fun k => τ' ∘ e k) ∈ A}).disc φ' := by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ'
    exact disc_classTwist_comp (F := ⟨Transport.symMap τ', (Transport.symMap τ').continuous⟩)
      (productMap_symMap τ' W) Iff.rfl Iff.rfl hu _
  rw [hp, hp, ← e₅, ← e₄, ← e₂]
  exact e₃.trans e₁

end Discs

section Parities

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b a₁ b₁ : Fin d → Circle → S}

/-- The parities of the angles are those of the indices. -/
theorem isIndexParity_crossingFrame (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
    (hab : Crosses a b) {A B : Set (SymmetricProductSpace S d)} (hA : A = torus (range ∘ a))
    (hB : B = torus (range ∘ b))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : IsTamedPath A B J) :
    FloerTheory.TriangleSystems.IsIndexParity A B J fun x =>
      (-1) ^ (endParity (crossingFrame a b x.1).1).val := by
  subst hA hB
  obtain ⟨A⟩ := nonempty_lowerFrame ha hb hab
  obtain ⟨B⟩ := nonempty_upperFrame ha hb hab
  have h := FloerTheory.TriangleSystems.isIndexParity_endParity _
    (A.field.extendsLocally_tori B.field ha hb hab rfl rfl) hJ
  exact h

/-- **The parities for other parametrisations** of the circles change together for points that are
joined by discs. -/
theorem exists_endParity_eq_add (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b)
    (ha₁ : IsSmoothFamily a₁) (hb₁ : IsSmoothFamily b₁) (hab₁ : Crosses a₁ b₁)
    (hA : torus (range ∘ a₁) = torus (range ∘ a)) (hB : torus (range ∘ b₁) = torus (range ∘ b))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) {G : Set (Gen a b)}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (Cls a b x y)) : ∃ δ : ZMod 2, ∀ x ∈ G,
      endParity (crossingFrame a₁ b₁ x.1).1 = endParity (crossingFrame a b x.1).1 + δ := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  refine ⟨endParity (crossingFrame a₁ b₁ x₀.1).1 - endParity (crossingFrame a b x₀.1).1,
    fun x hx => ?_⟩
  obtain ⟨φ⟩ := hG x₀ hx₀ x hx
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  obtain ⟨k, R, r, -, hr, -⟩ :=
    exists_isOver_static (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x₀.2 x.2 φ 0
  obtain ⟨β, hβ⟩ := hJ.exists_framing hF hr
  have e₁ := isIndexParity_crossingFrame ha hb hab rfl rfl hJ φ r β hr hβ
  have e₂ := isIndexParity_crossingFrame ha₁ hb₁ hab₁ hA.symm hB.symm hJ φ r β hr hβ
  have alg : ∀ p q p' q' : ZMod 2, (-1 : ℤˣ) ^ p.val * (-1) ^ q.val =
      (-1) ^ p'.val * (-1) ^ q'.val → q = q' + (p - p') := by decide
  exact alg _ _ _ _ (Units.ext (e₂.trans e₁.symm))

/-- The parity of a carried point of the images of two families. -/
theorem parity_comp_eq {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x : SymmetricProductSpace S d} {x' : Gen (fun k => τ ∘ a k) fun k => τ ∘ b k}
    (h : Carries τ x x'.1) :
    (absoluteRule S' d).parity _ _ x' = endParity (crossingFrame a b x).1 := by
  obtain ⟨z, hz, hze⟩ := exists_symMap_eq τ x'.2
  obtain rfl : x = z := (Transport.symMap (d := d) τ).injective
    (((Conjugation.carries_iff_eq τ.toHomeomorph x x'.1).1 h).trans hze.symm)
  exact congrArg (fun f => endParity f.1) (hze ▸ crossingFrame_comp τ ha hb hz)

/-- **The parities of carried points** change together for points that are joined by discs. -/
theorem HasCarriedSigns.exists_parity_eq_add {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {h : S → S'} {d' : ℕ} {a' b' : Fin d' → Circle → S'}
    {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'} {ε : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ ε a' b' χ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) {G : Set (Gen a b)}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (Cls a b x y)) : ∃ δ : ZMod 2, ∀ x ∈ G, ∀ x' : Gen a' b',
      Carries h x.1 x'.1 → (absoluteRule S' d').parity a' b' x' =
        (absoluteRule S d).parity a b x + δ := by
  obtain @⟨a', b', χ', τ, rfl, ⟨ha, hb, hab⟩, ⟨ha', hb', hab'⟩, hα, hβ, hε⟩ := H
  have he : ∀ a : Fin d → Circle → S', (fun k => τ ∘ τ.symm ∘ a k) = a := fun a =>
    funext fun k => funext fun s => τ.apply_symm_apply _
  have ha₁ := isSmoothFamily_comp τ.symm ha'
  have hb₁ := isSmoothFamily_comp τ.symm hb'
  have hab₁ := crosses_comp τ.symm ha'.1 hb'.1 hab'
  generalize hea : (fun k => τ.symm ∘ a' k) = a₁ at ha₁ hab₁
  generalize heb : (fun k => τ.symm ∘ b' k) = b₁ at hb₁ hab₁
  obtain rfl : (fun k => τ ∘ a₁ k) = a' := hea ▸ he a'
  obtain rfl : (fun k => τ ∘ b₁ k) = b' := heb ▸ he b'
  obtain ⟨⟨π, hπ⟩, ρ, hρ⟩ := HasCarriedSigns.exists_perm ⟨τ, rfl, ⟨ha, hb, hab⟩, ⟨ha', hb', hab'⟩,
    hα, hβ, hε⟩
  obtain ⟨δ, hδ⟩ := exists_endParity_eq_add ha hb hab ha₁ hb₁ hab₁ (torus_eq_of_perm hπ)
    (torus_eq_of_perm hρ) hJ hG
  exact ⟨δ, fun x hx x' hx' => (parity_comp_eq τ ha₁.1 hb₁.1 hx').trans (hδ x hx)⟩

end Parities

section Triangles

variable {n : ℕ} {D : MultiDiagram n} {Δ : MultiAnalyticData D} {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hk : D.k = 1)
  (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
    windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
  (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
  (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

variable {d' : ℕ} {a b c : Fin d' → Circle → S'} {h : D.Surface → S'} {W : C(D.Surface, Circle)}
  {W' : C(S', Circle)} {F : Set (Fin D.d → Circle → D.Surface)} {F' : Set (Fin d' → Circle → S')}
  {p : D.Generator i j → ℤˣ} {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ}

include hij hjl hil hab hbc hac hk hs hA hB hC in
/-- **The numbers of the triangles** of a sided triple are carried with the signs of the corners. -/
theorem exists_levelCount_triangle_eq
    (H₁ : HasCarriedSigns h (D.curve i) (D.curve j) (classTwist W F) p a b (classTwist W' F'))
    (H₂ : HasCarriedSigns h (D.curve j) (D.curve l) (classTwist W F) q b c (classTwist W' F'))
    (H₃ : HasCarriedSigns h (D.curve i) (D.curve l) (classTwist W F) r a c (classTwist W' F'))
    (h₀ : AreCrossing ![D.curve i, D.curve j, D.curve l]) (h₁ : AreCrossing ![a, b, c]) {δ : ZMod 2}
    (hδ : ∀ x ∈ A, ∀ x' : Gen a b, Carries h x.1 x'.1 → (absoluteRule S' d').parity a b x' =
      (absoluteRule D.Surface D.d).parity _ _ x + δ) :
    ∃ κ : ℤˣ,
      ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ⦃x' : Gen a b⦄ ⦃y' : Gen b c⦄ ⦃v' : Gen a c⦄,
        Carries h x.1 x'.1 → Carries h y.1 y'.1 → Carries h v.1 v'.1 →
        ∀ K ∈ families Δ i j l Jab Jbc Jac, ∀ K', IsTamedTriangleFamily (torus (range ∘ a))
          (torus (range ∘ b)) (torus (range ∘ c)) K' →
        (∀ z, IntertwinesPaths h (fun _ => K z) fun _ => K' z) → ∀ w w', h w = w' →
        levelCount (fun t : Weighted.Triangle a b c K' x' y' v' =>
              ((absoluteRule S' d').twist (classTwist W' F')).triangle t)
            (fun t => IsTriangleMultiplicity w' t.1.1) 0 =
          (κ * (p x * q y * r v) *
            ((-1) ^ ((absoluteRule D.Surface D.d).parity _ _ y).val) ^ δ.val : ℤˣ) *
          levelCount (fun t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v =>
            ((absoluteRule D.Surface D.d).twist (classTwist W F)).triangle t)
            (fun t => IsTriangleMultiplicity w t.1.1) 0 := by
  have hc : ∀ {e f : Fin D.d → Circle → D.Surface} {e₁ f₁ : Fin d' → Circle → S'} {χ χ'}
      {ε : Gen e f → ℤˣ}, HasCarriedSigns h e f χ ε e₁ f₁ χ' → d' = D.d ∧
        ∃ τ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S', ⇑τ = h := by
    rintro e f e₁ f₁ χ χ' ε ⟨τ, hτ, -⟩
    exact ⟨rfl, τ, hτ⟩
  obtain ⟨rfl, τ, rfl⟩ := hc H₁
  have he : ∀ a : Fin D.d → Circle → S', ∃ a₁ : Fin D.d → Circle → D.Surface,
      (fun k => τ ∘ a₁ k) = a := fun a =>
    ⟨fun k => τ.symm ∘ a k, funext fun k => funext fun s => τ.apply_symm_apply _⟩
  obtain ⟨a, rfl⟩ := he a
  obtain ⟨b, rfl⟩ := he b
  obtain ⟨c, rfl⟩ := he c
  have hsymm : ∀ a : Fin D.d → Circle → D.Surface, (fun k => τ.symm ∘ τ ∘ a k) = a := fun a =>
    funext fun k => funext fun s => τ.symm_apply_apply _
  have h₂ : AreCrossing ![a, b, c] := by simpa only [hsymm] using h₁.image_three τ.symm
  obtain ⟨⟨π, hπ⟩, ρ, hρ⟩ := H₁.exists_perm
  obtain ⟨-, ϖ, hϖ⟩ := H₂.exists_perm
  have e₁ : torus (range ∘ a) = torus (range ∘ D.curve i) := torus_eq_of_perm hπ
  have e₂ : torus (range ∘ b) = torus (range ∘ D.curve j) := torus_eq_of_perm hρ
  have e₃ : torus (range ∘ c) = torus (range ∘ D.curve l) := torus_eq_of_perm hϖ
  classical
  have hext : ∀ {T : Set (SymmetricProductSpace D.Surface D.d)} (ε : T → ℤˣ),
      ∃ ε' : SymmetricProductSpace D.Surface D.d → ℤˣ, ∀ x : T, ε' x.1 = ε x := fun {T} ε =>
    ⟨fun x => if h : x ∈ T then ε ⟨x, h⟩ else 1, fun x => dif_pos x.2⟩
  obtain ⟨p', hp⟩ := hext p
  obtain ⟨q', hq⟩ := hext q
  obtain ⟨r', hr⟩ := hext r
  obtain ⟨κ, hκ⟩ := exists_absoluteRule_triangle_eq hij hjl hil hab hbc hac hk hs hA hB hC h₀ h₂ e₁
    e₂ e₃ (H₁.haveDiscSigns _ _ _ _ _ _ hp) (H₂.haveDiscSigns _ _ _ _ _ _ hq)
    (H₃.haveDiscSigns _ _ _ _ _ _ hr)
  refine ⟨κ, fun x hx y hy v hv x' y' v' hx' hy' hv' K hK K' hK' hi w w' hw => ?_⟩
  subst hw
  let x₁ : Gen a b := ⟨x.1, by rw [e₁, e₂]; exact x.2⟩
  let y₁ : Gen b c := ⟨y.1, by rw [e₂, e₃]; exact y.2⟩
  let v₁ : Gen a c := ⟨v.1, by rw [e₁, e₃]; exact v.2⟩
  obtain ⟨e, he⟩ := exists_equiv_triangle hπ hρ hϖ (K := K) (x := x) (y := y) (v := v) (x₁ := x₁)
    (y₁ := y₁) (v₁ := v₁) rfl rfl rfl
  refine (levelCount_triangle_comp h₂ (by rw [e₁, e₂, e₃]; exact isTamedTriangleFamily_of_mem Δ hK)
    hK' hi (W := W'.comp ⟨τ, τ.continuous⟩) (A := {e | (fun k => τ ∘ e k) ∈ F'}) (fun _ => rfl)
    Iff.rfl Iff.rfl Iff.rfl (x := x₁) (y := y₁) (v := v₁) hx' hy' hv' w).trans
      (levelCount_eq_mul e _ (fun t _ => ?_) fun t => (he t).2 w 0)
  have key := hκ x hx y hy v hv (x' := x₁) (y' := y₁) (v' := v₁) rfl rfl rfl K hK t (e t) (he t).1
  have e : endParity (crossingFrame a b x.1).1 -
      endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 = δ :=
    sub_eq_of_eq_add' ((parity_comp_eq (a := a) (b := b) τ (h₂.isSmoothFamily 0).1
      (h₂.isSmoothFamily 1).1 hx').symm.trans (hδ x hx x' hx'))
  rw [hp, hq, hr] at key
  exact e ▸ key

end Triangles

end RefinedNotions.SignedNaturality
