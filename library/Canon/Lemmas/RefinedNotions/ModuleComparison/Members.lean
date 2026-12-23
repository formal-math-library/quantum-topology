import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.RefinedNotions.ModuleComparison.Underlying

/-!
# Modules given by the objects of one member

## Main results

* `RefinedNotions.IsModuleComparison.exists_member`
* `RefinedNotions.IsModuleComparison.exists_underlying_member`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions.IsModuleComparison

variable {X S C : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}} {U : S ⊗ NFin.{u} ⟶ X} {q : C ⟶ NFin.{u}}
  {R : X ⟶ C} {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})} {Ψ : X ⟶ commutativeModules q}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (h : IsModuleComparison p U q R Φ Ψ Γ)
include h

/-- The comparison keeps the algebras. -/
theorem comp_toAlgebras : Ψ ≫ commutativeModules.toAlgebras q = p ≫ fst _ _ ≫ Φ := by
  have := congrArg (· ≫ fst _ _) h.comp_proj
  simpa only [commutativeModules.proj, Category.assoc, lift_fst, whiskerRight_fst] using this

/-- The objects over `v` give modules over the algebra of its first component. -/
theorem exists_member (v : (S ⊗ NFin.{u} : SSet.{u}) _⦋0⦌) :
    ∃ K : (fibre p v : SSet.{u}) ⟶ fibre (commutativeModulesOver.proj q (Φ.app _ v.1)) v.2,
      K ≫ (fibre _ v.2).ι ≫ (commutativeModulesOver q _).ι = (fibre p v).ι ≫ Ψ := by
  have h₁ : ((fibre p v).ι ≫ Ψ) ≫ commutativeModules.toAlgebras q = SSet.const (Φ.app _ v.1) := by
    rw [Category.assoc, h.comp_toAlgebras, ← Category.assoc, fibre_ι_comp, const_comp]
    rfl
  have h₂ : Subcomplex.lift ((fibre p v).ι ≫ Ψ) (commutativeModulesOver.range_le q _ _ h₁) ≫
      commutativeModulesOver.proj q (Φ.app _ v.1) = SSet.const v.2 := by
    rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      h.comp_toFinPointed, ← Category.assoc, fibre_ι_comp, const_comp]
    rfl
  exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h₂), by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]⟩

/-- The underlying object of the module of a single object `x` is `R x`, naturally. -/
theorem exists_underlying_member (hq : IsCoCartesianFibration q) (hR : R ≫ q = p ≫ snd _ _)
    (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
      IsCoCartesianEdge p e → IsCoCartesianEdge q (R.app _ e)) {s : S _⦋0⦌}
    {K : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶
      (underlying (commutativeModulesOver.proj q (Φ.app _ s)) : SSet.{u})}
    (hK : K ≫ (underlying _).ι ≫ (commutativeModulesOver q _).ι = (fibre p (s, NFin.pt 1)).ι ≫ Ψ)
    {G : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶ (underlying q : SSet.{u})}
    (hG : G ≫ (underlying q).ι = (fibre p (s, NFin.pt 1)).ι ≫ R) :
    ∃ H : (fibre p (s, NFin.pt 1) : SSet.{u}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u}),
      ι₀ ≫ H = G ∧ ι₁ ≫ H = K ≫ moduleForget q (Φ.app _ s) ∧ IsInvertibleTransformation H ∧
        H ≫ (underlying q).ι = (fibre p (s, NFin.pt 1)).ι ▷ Δ[1] ≫ atIdentity Γ ≫ R := by
  let D := fibre p (s, NFin.pt 1)
  have hD : D.ι ≫ p ≫ snd _ _ = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (fibre_ι_comp _ _)).trans
      (const_comp _ _))
  have hH : (D.ι ▷ Δ[1] ≫ atIdentity Γ ≫ R) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hR, reassoc_of% h.atIdentity_comp,
      whiskerRight_fst_assoc, hD, comp_const]
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hH), ?_, ?_, fun x => ?_,
    Subcomplex.lift_ι _ _⟩
  · rw [← cancel_mono (underlying q).ι, Category.assoc, Subcomplex.lift_ι, hG, ι₀_comp_assoc,
      reassoc_of% h.ι₀_atIdentity]
  · have hf : moduleForget q (Φ.app _ s) ≫ (underlying q).ι = (underlying _).ι ≫
      (commutativeModulesOver q _).ι ≫ commutativeModules.forget q := Subcomplex.lift_ι _ _
    rw [← cancel_mono (underlying q).ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
      h.ι₁_atIdentity_comp, Category.assoc, hf, reassoc_of% hK]
  · exact Straightening.isInvertibleEdge_fibre hq _ (h.isCoCartesianEdge_atIdentity_comp hRi x.1)

end RefinedNotions.IsModuleComparison
