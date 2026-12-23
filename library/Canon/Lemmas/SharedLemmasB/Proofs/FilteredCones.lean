/-
Filtered infinity-categories by cocones and by extensions over the cone.
-/
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.InfinityCat.CardinalFiltered
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Three forms of filteredness

A diagram `p : K ⟶ C` in a quasi-category extends over the cone `K^▷` exactly when it has a
cocone, a natural transformation from `p` to a constant diagram.  So a quasi-category is
`κ`-filtered in the sense of `SSet.IsCardinalFiltered`, with cocones, exactly when it is in the
sense of `InfinityCat.IsCardinalFiltered`, with extensions over the cone.  The `κ`-filtered
simplicial sets of `SSet.IsCardinalFilteredShape` are those with a categorical equivalence to such
a quasi-category.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace SharedLemmasB

variable {K C : SSet.{u}}

/-- A diagram extends over the cone exactly when it lifts to the slice over some vertex. -/
theorem exists_extension_iff_exists_lift (p : K ⟶ C) :
    (∃ q : InfinityCat.rightCone K ⟶ C, InfinityCat.rightCone.ι K ≫ q = p) ↔
      ∃ (x : C _⦋0⦌) (f : K ⟶ overVertex x), f ≫ overVertex.forget x = p := by
  have hδ : ∀ a : SimplexCategory, overVertex.initialFace a =
      SimplexCategory.δ (n := a.len) (Fin.last (a.len + 1)) := fun a =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      (Fin.succAbove_last_apply i).symm))
  rw [InfinityCat.exists_extension_iff_exists_cone]
  constructor
  · rintro ⟨z, l, h1, h2, h3⟩
    refine ⟨z, { app := fun a => ↾fun σ => ⟨l a.unop.len σ, h2 _ σ⟩
                 naturality := fun a b g => ?_ }, ?_⟩
    · ext σ
      exact Subtype.ext (h3 _ _ g.unop (overVertex.extendLast g.unop)
        (overVertex.extendLast_castSucc g.unop) (overVertex.extendLast_last g.unop) σ)
    · ext a σ
      change C.map (overVertex.initialFace a.unop).op (l a.unop.len σ) = _
      rw [hδ]
      exact h1 _ σ
  · rintro ⟨x, f, rfl⟩
    refine ⟨x, fun n σ => (f.app (op ⦋n⦌) σ).1, fun n σ => ?_, fun n σ => (f.app (op ⦋n⦌) σ).2,
      fun m n θ θ' hθ hl σ => ?_⟩
    · exact congrArg (fun g => C.map (Quiver.Hom.op g) (f.app (op ⦋n⦌) σ).1) (hδ ⦋n⦌).symm
    · have e : θ' = overVertex.extendLast θ := by
        ext i : 3
        induction i using Fin.lastCases with
        | last => exact hl.trans (overVertex.extendLast_last θ).symm
        | cast i => exact (hθ i).trans (overVertex.extendLast_castSucc θ i).symm
      rw [e]
      exact congrArg Subtype.val (congrArg (fun φ => φ σ) (f.naturality θ.op))

/-- **Cones and cocones.**  A diagram in a quasi-category extends over the cone exactly when it has
a cocone. -/
theorem exists_extension_iff_nonempty_coconeSpace [C.Quasicategory] (p : K ⟶ C) :
    (∃ q : InfinityCat.rightCone K ⟶ C, InfinityCat.rightCone.ι K ≫ q = p) ↔
      Nonempty ((coconeSpace p) _⦋0⦌) := by
  rw [exists_extension_iff_exists_lift]
  constructor
  · rintro ⟨x, f, rfl⟩
    obtain ⟨c, -⟩ := exists_coconeCylinder_eq (p := f ≫ overVertex.forget x)
      (f ▷ Δ[1] ≫ (overVertex.toConst x).h) x
      (by rw [ι₀_comp_assoc, (overVertex.toConst x).h₀])
      (by rw [ι₁_comp_assoc, (overVertex.toConst x).h₁, comp_const])
    exact ⟨c⟩
  · rintro ⟨c⟩
    let g : K ⟶ InfinityCat.altSliceOver (yonedaEquiv.symm (coconeApex c)) :=
      InfinityCat.altSliceOver.lift (fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder c) p
        (by rw [ι₀_comp_assoc, ι₀_coconeCylinder])
        (by rw [ι₁_comp_assoc, ι₁_coconeCylinder, comp_const, yonedaEquiv_symm_zero, comp_const])
    obtain ⟨ψ, -, hψ, -⟩ := InfinityCat.altSliceOver.exists_inverse_ofSlim (coconeApex c)
    exact ⟨coconeApex c, g ≫ ψ, by
      rw [Category.assoc, hψ, InfinityCat.altSliceOver.lift_forget]⟩

/-- **The two notions of a `κ`-filtered quasi-category agree.** -/
theorem isCardinalFiltered_iff (κ : Cardinal.{w}) [Fact κ.IsRegular] (C : SSet.{u})
    [C.Quasicategory] : SSet.IsCardinalFiltered κ C ↔ InfinityCat.IsCardinalFiltered κ C := by
  have hN : ∀ A : SSet.{u}, Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, A.nonDegenerate n)) <
      Cardinal.lift.{u} κ ↔ HasCardinalLT A.N κ := fun A =>
    hasCardinalLT_iff_of_equiv
      { toFun := fun s => N.mk s.2.1 s.2.2
        invFun := fun s => ⟨s.dim, s.simplex, s.nonDegenerate⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } κ
  refine ⟨fun h A p hA => (exists_extension_iff_nonempty_coconeSpace p).2 (h.2 A p ((hN A).2 hA)),
    fun h => ⟨inferInstance, fun A p hA =>
      (exists_extension_iff_nonempty_coconeSpace p).1 (h A p ((hN A).1 hA))⟩⟩

/-- The `κ`-filtered simplicial sets are those with a categorical equivalence to a `κ`-filtered
quasi-category. -/
theorem isCardinalFilteredShape_iff (κ : Cardinal.{w}) [Fact κ.IsRegular] (K : SSet.{u}) :
    IsCardinalFilteredShape κ K ↔ ∃ (C : SSet.{u}) (f : K ⟶ C),
      IsWeakCategoricalEquivalence f ∧ SSet.IsCardinalFiltered κ C := by
  constructor
  · rintro ⟨C, _, f, hf, hC⟩
    exact ⟨C, f, hf, (isCardinalFiltered_iff κ C).2 hC⟩
  · rintro ⟨C, f, hf, hC⟩
    have := hC.1
    exact ⟨C, hC.1, f, hf, (isCardinalFiltered_iff κ C).1 hC⟩

end SharedLemmasB
