/-
The Floer groups over the integers of vertices whose paths are carried to one surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleSystems
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.ImageSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes

/-!
# Vertices whose paths are carried to one surface

The Floer group over the integers of a vertex is the homology of its signed complex, and a
diffeomorphism that carries its path to a path of circles on another surface gives a morphism into
the group of that path.  So a map of the Floer groups of two vertices that is given by a matrix is
the morphism with this matrix between the groups on one surface, up to signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.ownIso_comp_circleCarry`: the morphism of one vertex.
* `RefinedNotions.SignedNaturality.map_comp_ownIso_comp_circleCarry`: maps that are given by a matrix.
* `RefinedNotions.SignedNaturality.hasAbsoluteSigns_image`: the image of a system of orientations with
  the absolute signs has the absolute signs.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open StatementNotions FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex IsCarried
open FarFloer.ContactIndependence
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The map whose coefficients are zero induces zero. -/
theorem inducesOnHomology_levelMap_zero {A B : Type*} {a : A → A → ℤ → ℤ} {b : B → B → ℤ → ℤ}
    {L : Set ℤ} : InducesOnHomology (cG := a) (cG' := b) (levelMap (fun _ _ _ => 0) L) 0 := by
  have h : levelMap (fun (_ : A) (_ : B) _ => (0 : ℤ)) L = 0 := Finsupp.lhom_ext fun p r => by
    simp [levelMap, Finsupp.linearCombination_single]
  rw [h]
  refine ⟨by simp, by simp, fun v _ => ⟨by simp [stableCycles],
    ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm⟩⟩
  simp [Submodule.submoduleOf]

variable {X X' : BasedThreeManifold} {s : X.SpinClass} {s' : X'.SpinClass}
  {n : FloerVertex X .hat s} {n' : FloerVertex X' .hat s'} {o : n.diagram.Orientations}
  {o' : n'.diagram.Orientations} [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1} {W : C(n.diagram.Surface, Circle)}
  {W' : C(n'.diagram.Surface, Circle)} {ε : n.diagram.Generator → ℤˣ}
  {ε' : n'.diagram.Generator → ℤˣ} {P : PointedDiagram} {V : C(P.Surface, Circle)} {m : Fin P.k}
  {S S' : TupleSystem P} {a b a' b' : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {ha' : IsDiagramFamily P a'}
  {hb' : IsDiagramFamily P b'} {hx' : Crosses a' b'}
  {Φ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface}
  {Φ' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface}
  {η : n.diagram.Generator → ℤˣ} {η' : n'.diagram.Generator → ℤˣ}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)

section Maps

variable {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z}
  {q : CirclePath S' ha' hb' hx' Z}
  (hr : IsCarried (P := pointed n.diagram hd) Φ (ownPath n hd) r)
  (hη : IsCarrySign (pointed n.diagram hd) (withCircles ha hb hx) Φ (ownSurface n hd) Z W V η)

/-- **The Floer group of a vertex** in that of a path to which its path is carried. -/
theorem ownIso_comp_circleCarry {hW} :
    (ownIso hd h).hom ≫ circleCarry (P := pointed n.diagram hd) (W := W) (0 : Fin 1) m hr hW =
      (hatIso (officialCount n o)).inv ≫
        ClassComplex.hom _ ((h.isCarriedBy hd).trans (hη.isCarriedBy hr (0 : Fin 1) m)).isMap := by
  rw [circleCarry_eq hη]
  exact (Category.assoc _ _ _).trans (whisker_eq _ ((h.isCarriedBy hd).hom_comp_hom
    (hη.isCarriedBy hr (0 : Fin 1) m)))

include hη in
/-- **Maps of Floer groups that are given by a matrix**, for vertices whose paths are carried to
paths of circles on one surface: the morphism there with this matrix, up to signs. -/
theorem map_comp_ownIso_comp_circleCarry
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s') ε')
    (hq : IsCarried (P := pointed n'.diagram hd') Φ' (ownPath n' hd') q)
    (hη' : IsCarrySign (pointed n'.diagram hd') (withCircles ha' hb' hx') Φ' (ownSurface n' hd') Z
      W' V η') {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s' → ℤ → ℤ}
    {e : integralGroup n o →ₗ[ℤ[X]] integralGroup n' o'}
    (he : InducesOnHomology (levelMap c Flavour.hat.levels) e)
    {f : ((circleComplex V m r).basis →₀ ℤ) →ₗ[ℤ] ((circleComplex V m q).basis →₀ ℤ)}
    (hf : (circleComplex V m r).IsMap (circleComplex V m q) f) (μ : ℤˣ)
    (h₁ : ∀ x y, f (.single (hr.diagram.member hr.mem x) 1) (hq.diagram.member hq.mem y) =
      μ * ((ε x.1 * η x.1 : ℤˣ) * (ε' y.1 * η' y.1 : ℤˣ)) * c x y 0)
    (h₂ : ∀ x v, f (.single (hr.diagram.member hr.mem x) 1) v ≠ 0 →
      ∃ y, hq.diagram.member hq.mem y = v) {hW hW'} :
    SignedGroup.map e.toAddMonoidHom ≫ (ownIso hd' h').hom ≫
        circleCarry (P := pointed n'.diagram hd') (W := W') (0 : Fin 1) m hq hW' =
      (ownIso hd h).hom ≫ circleCarry (P := pointed n.diagram hd) (W := W) (0 : Fin 1) m hr hW ≫
        ClassComplex.hom f hf := by
  have := finite_spinGenerators (n := n') hd'
  exact (whisker_eq _ (ownIso_comp_circleCarry h' hq hη')).trans ((map_comp_hatIso_inv_comp_hom he
    ((h.isCarriedBy hd).trans (hη.isCarriedBy hr (0 : Fin 1) m))
    ((h'.isCarriedBy hd').trans (hη'.isCarriedBy hq (0 : Fin 1) m)) hf μ h₁ h₂).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker (ownIso_comp_circleCarry h hr hη).symm
        _).trans (Category.assoc _ _ _))))

end Maps

section Signs

variable {r : CirclePath S ha hb hx (.refl P.Surface)}
  (hr : IsCarried (P := pointed n.diagram hd) Φ (ownPath n hd) r)
  (hη : IsCarrySign (pointed n.diagram hd) (withCircles ha hb hx) Φ (ownSurface n hd)
    (.refl P.Surface) W V η)
include hη

/-- Joined generators of a vertex are carried to joined points. -/
theorem joinedPoints_generatorEquiv_iff (x y : n.diagram.Generator) :
    joinedPoints a b (hr.diagram.generatorEquiv x) (hr.diagram.generatorEquiv y) ↔
      joinedPoints n.diagram.lower n.diagram.upper x y := by
  obtain ⟨κ, hκ, H⟩ := hη
  obtain rfl : κ = Φ := funext hκ
  exact H.joinedPoints_iff (hr.diagram.carries_iff.2 rfl) (hr.diagram.carries_iff.2 rfl)

include h in
/-- **Images of systems** with the absolute signs, on the generators that are carried. -/
theorem hasAbsoluteSigns_image {ha' : IsSmoothFamily a} {hb' : IsSmoothFamily b}
    {A : AnalyticData (withCircles ha hb hx)}
    {oP : CoherentOrientation {J | A.IsPath J} (torus (range ∘ a)) (torus (range ∘ b))}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {Ψ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin P.d → ℂ)⟯ SymmetricProductSpace P.Surface P.d}
    (hΨ : ∀ x, Carries Φ x (Ψ x)) (hi : IsImageOrientation Ψ n.path J o oP)
    {p : (withCircles ha hb hx).Generator → ℤˣ}
    (hp : ∀ x, p (hr.diagram.generatorEquiv x) = η x * ε x) :
    HasAbsoluteSigns ha' hb' hx oP (classTwist V {a})
      (hr.diagram.generatorEquiv '' n.diagram.spinGenerators s) p := by
  obtain ⟨κ, hκ, H⟩ := id hη
  obtain rfl : κ = Φ := funext hκ
  have hη' : ∀ v : (pointed n.diagram hd).Generator,
      (η ∘ (markedGenerator (pointed n.diagram hd) (ownSurface n hd)).symm) v = η v := fun v =>
    congrArg η ((Equiv.symm_apply_eq _).2 (Subtype.ext (symmetricHomeomorph_refl v.1)).symm)
  refine (H.hasAbsoluteSigns_iff (ha' := ha') (hb' := hb') (hab' := hx) hΨ hi
    (fun _ hJ => n.diagram.isTamedPath hJ) (fun _ h₀ _ h₁ =>
      FloerAnalysis.Orientation.exists_joiningPath n.diagram (Nat.pos_of_ne_zero (by omega)) h₀ h₁)
    (fun J hJ => FarFloer.Signs.isTamedPath_of_isPath (A := A) hJ)
    (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_isPath (A := A) h₀ h₁)
    fun w v hv => ?_).1 h
  obtain rfl := hr.diagram.carries_iff.1 hv
  exact ⟨hr.diagram.generatorEquiv.injective.mem_set_image.symm,
    (hp w).trans (congrArg (· * ε w) (hη' w).symm)⟩

end Signs

end RefinedNotions.SignedNaturality
