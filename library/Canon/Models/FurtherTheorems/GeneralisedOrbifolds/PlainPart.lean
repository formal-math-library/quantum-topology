/-
The part of an orbifold graph theory without punctures and graphs.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PlainFoams
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory
import Canon.Models.FurtherTheorems.GeneralisedOrbifolds.SumPunctures

/-!
# The plain part of an orbifold graph theory

On surfaces without punctures and bordisms without graphs, the orbifold graph theory of a
Reshetikhin–Turaev theory by a special orbifold datum is its closed orbifold: the colimit of the
spaces of the skeleta is the limit of the spaces of the triangulations.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isMonoidalIso_plain`: **the two theories agree**.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory
open Supplements (surfaceWithPunctures)
open BordismB hiding ExtendedSurface
open FurtherTheory.BordismStateSum (nonempty_orderedTriangulation)
open FurtherTheory.GraphRestriction
open DGGPR.DecoratedSurface (ofExtended)
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal} {hL : D.IsCanonicalStructure θ' L}
  {Z : RTTheory k θ r}

/-- The map from the space of a skeleton of a surface without punctures is that of its extended
surface. -/
theorem proj_comp_eqToHom (O : OrbifoldGraphTheory hL Z) {E : BordismB.ExtendedSurface}
    {m : Set (MarkedPoint D.CrossingObject E.surface)} {hf : m.Finite}
    {hi : Set.InjOn MarkedPoint.pt m} (hm : m = ∅) (τ : OrderedTriangulation E.surface)
    (h : (⟨E, m, hf, hi⟩ : DecoratedSurface D.CrossingObject) = ofExtended E) :
    O.proj (plainSkeleton D (S := ⟨E, m, hf, hi⟩) hm τ) ≫ eqToHom (congrArg O.obj h) =
      O.proj (plainSkeleton D (S := ofExtended E) rfl τ) := by
  subst hm
  exact Category.comp_id _

/-- **The plain part of an orbifold graph theory.**  On surfaces without punctures and bordisms
without graphs the orbifold graph theory `O` is the closed orbifold `O'`.  This needs that

* a bordism without graph has the ribbon diagram without strands on each triangulation,
* the maps `Ψ` of the foamified cylinders depend on the skeleta alone and compose. -/
theorem exists_isMonoidalIso_plain (O' : OrbifoldRTTheory D Z) (O : OrbifoldGraphTheory hL Z)
    (hx : ∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W.toBordismB τ τ'),
      IsRibbonDiagram θ' L (plainBordism W) t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t)
        (D.pointLabel t))
    (Ψ : ∀ (S : BordismB.ExtendedSurface) (G G' : Skeleton (D := D) (ofExtended S)),
      Z.obj G.surface ⟶ Z.obj G'.surface)
    (hΨ : ∀ (S : BordismB.ExtendedSurface) (I : DecoratedCobordism (ofExtended S) (ofExtended S)),
      I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → ∀ G G',
        ForFoams θ' L Z.map I G G' (· = Ψ S G G'))
    (hcomp : ∀ S G G' G'', Ψ S G G' ≫ Ψ S G' G'' = Ψ S G G'') :
    ∃ e, OrbifoldRTTheory.IsMonoidalIso O'.map O'.μ O'.unit O.map O.μ O.unit e := by
  let sk {S : BordismB.ExtendedSurface} (τ : OrderedTriangulation S.surface) :
    Skeleton (D := D) (ofExtended S) := plainSkeleton D rfl τ
  let incl (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    O'.obj S ⟶ Z.obj (sk τ).surface := O'.incl S τ
  have hom_ext : ∀ {S : BordismB.ExtendedSurface} {V : ModuleCat.{v} k} {f g : V ⟶ O'.obj S},
      (∀ τ, f ≫ incl S τ = g ≫ incl S τ) → f = g := fun {S V f g} h =>
    (O'.existsUnique_lift S V (fun τ => g ≫ O'.incl S τ) fun τ τ' =>
      let ⟨hfoam, hincl⟩ := O'.incl_transition S τ τ'
      ⟨hfoam, fun t G hG =>
        (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (hincl t G hG))⟩).unique h fun _ => rfl
  have hom_ext' : ∀ {S : DecoratedSurface D.CrossingObject} {V : ModuleCat.{v} k}
      {f g : O.obj S ⟶ V}, (∀ G : Skeleton S, O.proj G ≫ f = O.proj G ≫ g) → f = g :=
    fun {S V f g} h => (O.existsUnique_desc S V (fun G => O.proj G ≫ g)
      fun I hI G G' t Γ hΓ => (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (O.isCocone_proj S I hI G G' t Γ hΓ))).unique h fun _ => rfl
  -- a foam without strands gives both theories the same map
  have foam := fun {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ') G =>
      isFoamification_plain rfl rfl (hx W τ τ' t) (Γ := G)
  have hcyl := fun S : BordismB.ExtendedSurface =>
    isMappingCylinder_plain_cylinder (marks_ofExtended (C := D.CrossingObject) S)
  have cyl : ∀ (S : BordismB.ExtendedSurface) (τ τ' : OrderedTriangulation S.surface),
      OrbifoldRTTheory.ForStateSums Z.map D (S := S) (S' := S) ⟨BordismB.cylinder S.surface, 0⟩ τ τ'
        (· = Ψ S (sk τ) (sk τ')) := fun S τ τ' => ⟨(O'.incl_transition S τ τ').1, fun t G hG =>
    hΨ S _ (hcyl S) (sk τ) (sk τ') t G (foam ⟨BordismB.cylinder S.surface, 0⟩ τ τ' t G hG)⟩
  have incl_Ψ : ∀ (S : BordismB.ExtendedSurface) (τ τ' : OrderedTriangulation S.surface),
      incl S τ ≫ Ψ S (sk τ) (sk τ') = incl S τ' := fun S τ τ' => by
    obtain ⟨⟨t, G, hG⟩, h⟩ := O'.incl_transition S τ τ'
    rw [← (cyl S τ τ').2 t G hG]
    exact h t G hG
  have Ψ_proj : ∀ (S : BordismB.ExtendedSurface) (τ τ' : OrderedTriangulation S.surface),
      Ψ S (sk τ) (sk τ') ≫ O.proj (sk τ') = O.proj (sk τ) := fun S τ τ' => by
    obtain ⟨⟨t, G, hG⟩, h⟩ := cyl S τ τ'
    rw [← h t G hG]
    exact O.isCocone_proj _ _ (hcyl S) (sk τ) (sk τ') t G
      (foam ⟨BordismB.cylinder S.surface, 0⟩ τ τ' t G hG)
  -- the maps `Ψ` factor through the limit, which so becomes a colimit
  choose p hp using fun S G => (O'.existsUnique_lift S _ (fun τ => Ψ S G (sk τ))
    fun τ τ' => ⟨(cyl S τ τ').1, fun t G' hG => by
      rw [(cyl S τ τ').2 t G' hG]
      exact hcomp S G (sk τ) (sk τ')⟩).exists
  replace hp : ∀ S G τ, p S G ≫ incl S τ = Ψ S G (sk τ) := hp
  have incl_p : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
      incl S τ ≫ p S (sk τ) = 𝟙 _ := fun S τ => hom_ext fun τ' => by
    rw [Category.assoc, hp, incl_Ψ, Category.id_comp]
  choose d hd using fun S => (O.existsUnique_desc (ofExtended S) _ (p S)
    fun I hI G G' t Γ hΓ => hom_ext fun τ => by
      rw [Category.assoc, hp, hp, hΨ S I hI G G' t Γ hΓ, hcomp]).exists
  have τ := fun S : BordismB.ExtendedSurface => (nonempty_orderedTriangulation S.surface).some
  have incl_proj : ∀ (S : BordismB.ExtendedSurface) (σ : OrderedTriangulation S.surface),
      incl S (τ S) ≫ O.proj (sk (τ S)) = incl S σ ≫ O.proj (sk σ) := fun S σ => by
    rw [← incl_Ψ S (τ S) σ, Category.assoc, Ψ_proj]
  let e (S : BordismB.ExtendedSurface) : O'.obj S ≅ O.obj (ofExtended S) :=
    { hom := incl S (τ S) ≫ O.proj (sk (τ S))
      inv := d S
      hom_inv_id := by rw [Category.assoc, hd, incl_p]
      inv_hom_id := hom_ext' fun G => by
        obtain ⟨σ, rfl⟩ : ∃ σ, G = sk σ := ⟨_, eq_plainSkeleton rfl G⟩
        rw [reassoc_of% hd, reassoc_of% hp, Ψ_proj, Category.comp_id] }
  refine ⟨e, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · obtain ⟨⟨t, G, hG⟩, h⟩ := O'.map_incl W (τ S) (τ S')
    replace h : O'.map W ≫ incl S' (τ S') = incl S (τ S) ≫ _ := h t G hG
    have h' := O.proj_map (plainBordism W) (sk (τ S)) (sk (τ S')) t G (foam W _ _ t G hG)
    show O'.map W ≫ incl S' (τ S') ≫ _ = (incl S (τ S) ≫ _) ≫ _
    rw [reassoc_of% h, Category.assoc, h']
    rfl
  · let σ : OrderedTriangulation (S.sum S').surface :=
      SumModel.sum (X := S.surface) (Y := S'.surface) (τ S) (τ S')
    have hσ := SumModel.isSum (X := S.surface) (Y := S'.surface) (τ S) (τ S')
    have h := sum_surfaceWithPunctures (C := C) hσ (x := fun _ => D.T) (x' := fun _ => D.T)
      (y := fun _ => D.T) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    have h₀ : (ofExtended S).sum (ofExtended S') =
        (ofExtended (S.sum S') : DecoratedSurface D.CrossingObject) :=
      eq_ofExtended (marks_sum_eq_empty rfl rfl)
    refine ⟨h₀, ?_⟩
    let H : Skeleton (D := D) ((ofExtended S).sum (ofExtended S')) :=
      plainSkeleton D (marks_sum_eq_empty rfl rfl) σ
    have h₁ : (O'.μ S S').hom ≫ incl (S.sum S') σ = (incl S (τ S) ⊗ₘ incl S' (τ S')) ≫
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) := O'.μ_incl S S' _ _ σ ⟨_, _, hσ⟩ h
    have h₂ := O.proj_μ (sk (τ S)) (sk (τ S')) H ⟨_, _, hσ⟩ h
    have h₃ : O.proj H ≫ eqToHom (congrArg O.obj h₀) = O.proj (sk σ) :=
      proj_comp_eqToHom O (E := S.sum S') (marks_sum_eq_empty rfl rfl) σ h₀
    show (O'.μ S S').hom ≫ incl _ (τ (S.sum S')) ≫ O.proj (sk (τ (S.sum S'))) =
      ((incl S (τ S) ≫ O.proj (sk (τ S))) ⊗ₘ (incl S' (τ S') ≫ O.proj (sk (τ S')))) ≫
        (O.μ _ _).hom ≫ eqToHom (congrArg O.obj h₀)
    rw [incl_proj _ σ, ← Category.assoc, h₁, ← tensorHom_comp_tensorHom_assoc, reassoc_of% h₂, h₃]
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  · have hm : (surfaceWithDualPoints D ExtendedSurface.empty (τ _)).marks = ∅ :=
      Set.eq_empty_of_forall_notMem fun q _ => Empty.elim q.pt
    have h : DecoratedSurface.empty =
      surfaceWithDualPoints D ExtendedSurface.empty (τ _) := (eq_ofExtended hm).symm
    have h₁ : O'.unit.hom ≫ incl _ (τ _) = Z.unit.hom ≫ eqToHom (congrArg Z.obj h) :=
      O'.unit_incl _ h
    refine Eq.trans ?_ (O.proj_unit (sk (S := ExtendedSurface.empty) (τ _)) h).symm
    show O'.unit.hom ≫ incl _ (τ _) ≫ O.proj (sk (τ _)) = _
    rw [← Category.assoc, h₁]
    exact Category.assoc _ _ _

end FurtherTheorems.GeneralisedOrbifolds

end
