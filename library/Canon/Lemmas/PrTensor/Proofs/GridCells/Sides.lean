import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneParts
import Canon.Lemmas.PrTensor.Proofs.GridCells.UnitTransformations
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomInverse

/-!
# Transformations to the diagram of a plane with prescribed sides

An equivalence from a diagram to that of a plane can be replaced by an isomorphic one that morphisms
of planes write over the sides, if the sides of the diagram are planes.  If these morphisms are the
sides of an equivalence of planes, then the diagram is equivalent to that of the other plane, by a
transformation that is an identity over the sides.

## Main definitions and results

* `PrTensor.PlaneDiagrams.Writes`: the transformation of a morphism of planes.
* `PrTensor.PlaneDiagrams.exists_writes_step`, `PrTensor.PlaneDiagrams.exists_writes`
* `PrTensor.PlaneDiagrams.exists_isUnitArrow`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams
open Supplements (HasInverse)
open PrTensor.AlgebraPoints (IsUnitArrow hasInverse_of_iso shapeMap)

namespace PrTensor

namespace PlaneDiagrams

variable {k : Type u} [Field k] (W : PlaneDiagrams k) {I I' : Fin 2 → SimplexCategory}
  {A B : PlaneData k (I 0) (I 1)} {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}

/-- A transformation of diagrams is *written* by a morphism of planes if it is the transformation of
this morphism. -/
def Writes (G : PlaneHom A B) (σ : X ⟶ Y) : Prop :=
  ∃ (hX : X = W.obj A) (hY : Y = W.obj B), (W.between hX hY).obj G = σ

variable {W} {G : PlaneHom A B} {σ : X ⟶ Y}

/-- The restriction of a morphism of planes writes the restriction of the transformation. -/
theorem Writes.restrict (h : W.Writes G σ) (f : I' ⟶ I) :
    W.Writes (homOn G f) (restrictMap (shapeMap f) σ) := by
  obtain ⟨hX, hY, rfl⟩ := h
  exact ⟨restrict_eq hX f, restrict_eq hY f, (Functor.congr_obj
    (W.between_comp_restrictFunctor hX hY rfl (restrict_eq hX f) (restrict_eq hY f)) G).symm⟩

/-- Equal morphisms of planes write equal transformations. -/
theorem Writes.of_heq (h : W.Writes G σ) {A' B' : PlaneData k (I 0) (I 1)} (hA : A = A')
    (hB : B = B') {G' : PlaneHom A' B'} (hG : G ≍ G')
    {X' Y' : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : X = X') (hY : Y = Y')
    {σ' : X' ⟶ Y'} (hσ : σ ≍ σ') : W.Writes G' σ' := by
  subst hA hB hX hY
  cases hG
  cases hσ
  exact h

section Part

variable (hX : X = W.obj A) (hY : Y = W.obj B) (hσ : KeepsIndices σ)
  (hσ' : ∀ x, HasInverse (σ.app x)) {τ : Type} {J : τ → Fin 2 → SimplexCategory}
  {r : ∀ t, J t ⟶ I} (hr : AreParts r)

include hσ hσ' hr

/-- An equivalence between the diagrams of two planes is isomorphic to one that a morphism of planes
writes, by an isomorphism that is an identity over the parts where compatible morphisms write it
already. -/
theorem exists_planeHom_iso {A' B' : ∀ t, PlaneData k (J t 0) (J t 1)}
    {e : ∀ t, PlaneHom (A' t) (B' t)} (he : IsCompatible r e) (hA : ∀ t, A' t = planeOn A (r t))
    (hB : ∀ t, B' t = planeOn B (r t))
    (h : ∀ t, W.Writes (e t) (restrictMap (shapeMap (r t)) σ)) :
    ∃ (G : PlaneHom A B) (α : σ ≅ (W.between hX hY).obj G), ∀ t, homOn G (r t) ≍ e t ∧
      ∃ h, (restrictFunctor (shapeMap (r t)) X Y).map α.hom = eqToHom h := by
  obtain rfl := funext hA
  obtain rfl := funext hB
  obtain ⟨G₀, ⟨α₀⟩⟩ : ∃ G₀, Nonempty ((W.between hX hY).obj G₀ ≅ σ) := by
    subst hX hY
    exact W.exists_iso hσ fun s _ => hσ' s
  obtain ⟨G, α, hG⟩ := W.exists_planeHom_of_parts hX hY r α₀ hr he fun t =>
    (h t).elim fun _ ⟨_, h⟩ => h.symm
  refine ⟨G, α.symm, fun t => ⟨heq_of_eq (hG t).1, ?_⟩⟩
  obtain ⟨h, hα⟩ := (hG t).2
  exact ⟨h.symm, by
    rw [← cancel_epi ((restrictFunctor (shapeMap (r t)) X Y).map α.hom), ← Functor.map_comp,
      hα]
    simp⟩

end Part

section Step

variable {τ κ : Type} {I₁ : τ → Fin 2 → SimplexCategory} {I₂ : κ → Fin 2 → SimplexCategory}
  {f : ∀ t, I₁ t ⟶ I} {g : ∀ s, I₂ s ⟶ I} {J : κ → τ → Fin 2 → SimplexCategory}
  {r : ∀ s t, J s t ⟶ I₂ s} {r' : ∀ s t, J s t ⟶ I₁ t}
  (hr : ∀ s t, IsOverlap (g s) (f t) (r s t) (r' s t)) (hr' : ∀ s, AreParts (r s))
  (hg : ∀ s, IsOverlap (g s) (g s) (𝟙 _) (𝟙 _)) (hg' : ∀ s s', s ≠ s' → AreDisjoint (g s) (g s'))

include hr hr' hg hg'

/-- An equivalence from a diagram to that of a plane that compatible morphisms of planes write over
some parts can be replaced by an isomorphic one that morphisms of planes write over further,
disjoint parts, with the given restrictions to the overlaps. -/
theorem exists_writes_step {D : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} {ψ : D ⟶ W.obj B}
    (hψ : KeepsIndices ψ) (hψ' : ∀ x, HasInverse (ψ.app x))
    {C' : ∀ t, PlaneData k (I₁ t 0) (I₁ t 1)} {e : ∀ t, PlaneHom (C' t) (planeOn B (f t))}
    (he : IsCompatible f e) (h : ∀ t, W.Writes (e t) (restrictMap (shapeMap (f t)) ψ))
    {C : ∀ s, PlaneData k (I₂ s 0) (I₂ s 1)}
    (hC : ∀ s, restrictObj (shapeMap (g s)) D = W.obj (C s))
    (hCC' : ∀ s t, planeOn (C s) (r s t) = planeOn (C' t) (r' s t)) :
    ∃ (ψ' : D ⟶ W.obj B) (_ : ψ ≅ ψ') (e' : ∀ s, PlaneHom (C s) (planeOn B (g s))),
      (∀ t, W.Writes (e t) (restrictMap (shapeMap (f t)) ψ')) ∧
        (∀ s, W.Writes (e' s) (restrictMap (shapeMap (g s)) ψ')) ∧
          ∀ s t, homOn (e' s) (r s t) ≍ homOn (e t) (r' s t) := by
  have hm (s t) : shapeMap.{u + 2} (r s t) ≫ shapeMap (g s) =
      shapeMap (r' s t) ≫ shapeMap (f t) := by
    rw [shapeMap_comp, (hr s t).comp_eq, shapeMap_comp]
  have hB (s t) := planeOn_eq_of_comp (k := k) (hr s t).comp_eq B
  have key (s) : ∃ (G : PlaneHom (C s) (planeOn B (g s))) (α : restrictMap (shapeMap (g s)) ψ ≅
      (W.between (hC s) (W.restrictObj_obj (g s) B)).obj G), ∀ t,
        homOn G (r s t) ≍ homOn (e t) (r' s t) ∧
          ∃ h, (restrictFunctor (shapeMap (r s t)) _ _).map α.hom = eqToHom h := by
    refine exists_planeHom_iso (σ := restrictMap (shapeMap (g s)) ψ) (hC s)
      (W.restrictObj_obj (g s) B) (fun x i => hψ _ i) (fun x => hψ' _) (hr' s)
      (e := fun t => homOn (e t) (r' s t)) ?_ (fun t => (hCC' s t).symm) (fun t => (hB s t).symm)
      fun t => ?_
    · intro t t' J' ρ ρ' hρ
      refine (homOn_homOn (e t) (r' s t) ρ).trans
        ((he (ρ ≫ r' s t) (ρ' ≫ r' s t') ?_).trans (homOn_homOn (e t') (r' s t') ρ').symm)
      rw [Category.assoc, Category.assoc, ← (hr s t).comp_eq, ← (hr s t').comp_eq, reassoc_of% hρ]
    · exact ((h t).restrict (r' s t)).of_heq rfl rfl HEq.rfl
        (restrictObj_eq_of_comp (hm s t) D).symm (restrictObj_eq_of_comp (hm s t) (W.obj B)).symm
        (restrictMap_heq_of_comp (hm s t) ψ).symm
  choose e' α he' using key
  obtain ⟨ψ', β, hψ₁, hψ₂⟩ := exists_restrictMap_eq_relative (fun s => shapeMap (g s))
    (fun t => shapeMap (f t)) ψ _ α (fun s s' x y hxy => by
      obtain rfl : s = s' := by
        by_contra hs
        exact (hg' s s' hs).shapeMap_ne x y hxy
      obtain ⟨z, rfl, rfl⟩ := (hg s).exists_shapeMap_eq hxy
      exact ⟨HEq.rfl, HEq.rfl⟩) fun s t x y hxy => by
      obtain ⟨z, rfl, rfl⟩ := (hr s t).exists_shapeMap_eq hxy
      exact isoApp_heq_refl (he' s t).2 z
  exact ⟨ψ', β, e', fun t => (hψ₂ t).symm ▸ h t, fun s => ⟨hC s, W.restrictObj_obj (g s) B,
    (hψ₁ s).symm⟩, fun s t => (he' s t).1⟩

omit hr hr' in
/-- An equivalence from a diagram to that of a plane can be replaced by an isomorphic one that
morphisms of planes write over disjoint parts over which the diagram is that of a plane. -/
theorem exists_writes {D : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} {ψ : D ⟶ W.obj B}
    (hψ : KeepsIndices ψ) (hψ' : ∀ x, HasInverse (ψ.app x))
    {C : ∀ s, PlaneData k (I₂ s 0) (I₂ s 1)}
    (hC : ∀ s, restrictObj (shapeMap (g s)) D = W.obj (C s)) :
    ∃ (ψ' : D ⟶ W.obj B) (_ : ψ ≅ ψ') (e : ∀ s, PlaneHom (C s) (planeOn B (g s))),
      ∀ s, W.Writes (e s) (restrictMap (shapeMap (g s)) ψ') := by
  obtain ⟨ψ', α, e, -, he, -⟩ := exists_writes_step (W := W) (τ := Empty) (I₁ := nofun) (f := nofun)
    (J := fun _ => nofun) (r := fun _ => nofun) (r' := fun _ => nofun) (fun _ => nofun)
    (fun _ => nofun) hg hg' hψ hψ' (C' := nofun) (e := nofun) nofun nofun hC fun _ => nofun
  exact ⟨ψ', α, e, he⟩

end Step

section Equivalence

variable {N : PlaneData k (I 0) (I 1)} {F : PlaneHom N B}
  (hF : ∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence)

include hF

/-- The transformation of a morphism of planes that is an equivalence on every box has an
inverse. -/
theorem exists_inverse_of_equivalence (W : PlaneDiagrams k) : ∃ ψ : W.obj B ⟶ W.obj N,
    KeepsIndices ψ ∧ Nonempty ((W.hom N B).obj F ≫ ψ ≅ 𝟙 _) ∧
      Nonempty (ψ ≫ (W.hom N B).obj F ≅ 𝟙 _) := by
  have key {A B : PlaneData k (I 0) (I 1)} {F : PlaneHom A B} {G : PlaneHom B A}
      (e : F.comp G ≅ PlaneHom.id A) :
      Nonempty ((W.hom A B).obj F ≫ (W.hom B A).obj G ≅ 𝟙 _) := by
    obtain ⟨α⟩ := W.nonempty_comp_iso F G
    obtain ⟨β⟩ := W.nonempty_id_iso A
    exact ⟨α ≪≫ (W.hom A A).mapIso e ≪≫ β⟩
  exact ⟨_, W.keepsIndices F.inverse, key F.compInverse, key F.inverseComp⟩

/-- An equivalence from a diagram to that of a plane that an equivalence of planes writes over some
parts gives an equivalence to the diagram of the other plane that is an identity over these
parts. -/
theorem exists_isUnitArrow {D : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} {ψ : D ⟶ W.obj B}
    (hψ : KeepsIndices ψ) (hψ' : ∀ x, HasInverse (ψ.app x)) {τ : Type}
    {J : τ → Fin 2 → SimplexCategory} {f : ∀ t, J t ⟶ I}
    (h : ∀ t, W.Writes (homOn F (f t)) (restrictMap (shapeMap (f t)) ψ)) :
    ∃ σ : D ⟶ W.obj N, (∀ x, IsUnitArrow (PrOp2.proj k) (σ.app x)) ∧
      ∀ t, ∃ h, restrictMap (shapeMap (f t)) σ = eqToHom h := by
  obtain ⟨ψ', hψ₁, ⟨u⟩, ⟨u'⟩⟩ := exists_inverse_of_equivalence hF W
  have hD (t) : restrictObj (shapeMap (f t)) D = restrictObj (shapeMap (f t)) (W.obj N) :=
    (h t).elim fun h _ => h.trans (W.restrictObj_obj (f t) N).symm
  obtain ⟨σ, α, hσ⟩ := exists_restrictMap_eq_eqToHom (fun t => shapeMap (f t)) ψ u hD fun t => by
    have key {X Y X' Y' : Diagrams (NDelta.over.{u + 2} (J t)) (PrOp2.{u} k)} (hX : X = X')
        (hY : Y = Y') {σ : X ⟶ Y} {σ' : X' ⟶ Y'} {A B : PlaneData k (J t 0) (J t 1)}
        {G : PlaneHom A B} (h : W.Writes G σ) (h' : W.Writes G σ') : σ ≍ σ' := by
      subst hX hY
      obtain ⟨_, _, rfl⟩ := h
      obtain ⟨_, _, rfl⟩ := h'
      rfl
    exact key (hD t) rfl (h t) (Writes.restrict ⟨rfl, rfl, rfl⟩ (f t))
  exact ⟨σ, fun x => isUnitArrow_of_hasInverse (hasInverse_of_iso (isoApp α x)
    ((hψ' x).comp ⟨((W.hom N B).obj F).app x, ⟨isoApp u' x⟩, ⟨isoApp u x⟩⟩))
      (((hψ.comp hψ₁).of_iso α) x), fun t => ⟨hD t, hσ t⟩⟩

end Equivalence

end PlaneDiagrams

end PrTensor
