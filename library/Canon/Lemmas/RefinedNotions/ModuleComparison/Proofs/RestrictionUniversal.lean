import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.RefinedNotions.FamilyRestriction.Proofs.Universal
import Canon.Lemmas.RefinedNotions.ModuleComparison.RestrictionAt

/-!
# Universal arrows for restriction in a family

Restriction to the member over an initial object carries coCartesian edges out of this member to
universal arrows: extension along an edge is left adjoint to restriction.

## Main results

* `RefinedNotions.IsFibreRestriction.isUniversalArrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions.IsFibreRestriction

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X}

/-- **The restriction of a coCartesian edge out of the member over an initial object is a universal
arrow** for restriction on the fibre of its target. -/
theorem isUniversalArrow (h : IsFibreRestriction p s₀ R ρ) (hp : InnerFibration p)
    (hs₀ : IsStronglyInitial s₀) {s : S _⦋0⦌} {n : NFin.{u} _⦋0⦌}
    {G : (fibre p (s, n) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) n}
    (hG : G ≫ (fibre (familyFibreProj p s₀) n).ι = (fibre p (s, n)).ι ≫ R)
    {x : (fibre (familyFibreProj p s₀) n : SSet.{u}) _⦋0⦌} {y : (fibre p (s, n) : SSet.{u}) _⦋0⦌}
    (e : Edge x (G.app _ y)) {a : X _⦋1⦌} (ha : IsCoCartesianEdge p a) (ha₀ : X.δ 0 a = y.1)
    (has : S.δ 1 (p.app _ a).1 = s₀) (han : (p.app _ a).2 = NFin.{u}.σ 0 n)
    (he : e.edge.1 = R.app _ a) : IsUniversalArrow G e := by
  have := quasicategory_tensor_NFin S
  have := quasicategory_of_innerFibration p
  let q := familyAt p n
  have sq := isPullback_familyAt p n
  have : InnerFibration q := ⟨MorphismProperty.of_isPullback sq hp.mem⟩
  have := quasicategory_of_innerFibration q
  have := quasicategory_fibre q s₀
  have := quasicategory_fibre q s
  have := quasicategory_fibre p (s, n)
  obtain ⟨U, H, hU, hH₁, hHc, hH⟩ := h.exists_at n
  obtain ⟨j, hj, hjG⟩ := h.exists_iso_fibre hG hU hH
  let b := fibreFibreIso (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) s₀ n
  have := quasicategory_of_iso b
  let E : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) _⦋1⦌ :=
    ⟨a, mem_fibre_of_app_eq (SimplexCategory.σ 0) han⟩
  let c : (fibre q s₀ : SSet.{u}) _⦋0⦌ := ⟨(fibre (p ≫ snd S NFin.{u}) n : SSet.{u}).δ 1 E,
    (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply q 1 E).trans has)⟩
  let d : (fibre q s : SSet.{u}) _⦋0⦌ := ⟨(fibre (p ≫ snd S NFin.{u}) n : SSet.{u}).δ 0 E,
    (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst ((congrArg (p.app _) ha₀).trans
      ((vertex_mem_fibre_iff _ _ _).1 y.2)))⟩
  let η : Edge ((fibre q s₀).ι.app _ c) ((fibre q s).ι.app _ d) := Edge.mk E rfl rfl
  have hu := isUniversalArrow_map_coreflection hs₀ hU hH₁ hHc (η := η)
    (IsCoCartesianEdge.of_isPullback sq ha)
  have hUR : U ≫ (fibre q s₀).ι ≫ (fibre (p ≫ snd S NFin.{u}) n).ι =
      (fibre (p ≫ snd S NFin.{u}) n).ι ≫ R ≫ (fibre (p ≫ fst S NFin.{u}) s₀).ι := by
    rw [← reassoc_of% hU, hH, ι₀_comp_assoc, h.start]
  have hEe : b.hom.app _ (U.app _ E) = e.edge := Subtype.ext (Subtype.ext
    ((congrArg (fun φ => φ.app _ (U.app _ E)) (fibreFibreIso_hom_ι _ _ s₀ n)).trans
      ((congrArg (fun φ => φ.app _ E) hUR).trans (congrArg Subtype.val he).symm)))
  let e' : Edge (b.hom.app _ (U.app _ c.1)) (G.app _ (j.hom.app _ d)) :=
    Edge.mk (b.hom.app _ (U.app _ E)) ((η.map U).map b.hom).src_eq
      (((η.map U).map b.hom).tgt_eq.trans (congrArg (fun φ => φ.app _ d) hjG).symm)
  exact (hu.of_isos j b hjG e' rfl).of_endpoints_eq
    ((e'.src_eq.symm.trans (congrArg _ hEe)).trans e.src_eq)
    (Subtype.ext ((congrArg (fun φ => φ.app _ d) hj).trans ha₀)) e hEe.symm

end RefinedNotions.IsFibreRestriction
