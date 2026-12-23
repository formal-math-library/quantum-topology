import Canon.Lemmas.InfinityCat.CommutativeModules.PairFamily
import Canon.Lemmas.RefinedNotions.ModuleComparison.Algebras
import Canon.Lemmas.RefinedNotions.ModuleComparison.Transport

/-!
# A family of symmetric monoidal infinity-categories as modules in one member

## Main results

* `RefinedNotions.IsModuleComparison`: such a comparison.
* `RefinedNotions.exists_isModuleComparison`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace RefinedNotions

variable {X S C : SSet.{u}}

/-- Maps `Φ` to the algebras and `Ψ` to the modules in `q`, given by a map `R` and units `U` of a
family `p`: the value of `Φ` is that of `R` at the units, and the value of the module of `x` at a
semi-inert map that of `R` at the end of an edge of `Γ`, along which `x` is pushed. -/
structure IsModuleComparison (p : X ⟶ S ⊗ NFin.{u}) (U : S ⊗ NFin.{u} ⟶ X) (q : C ⟶ NFin.{u})
    (R : X ⟶ C) (Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (Ψ : X ⟶ commutativeModules q)
    (Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop where
  algebra : Φ ▷ NFin.{u} ≫ algebraEval q = U ≫ R
  comp_proj : Ψ ≫ commutativeModules.proj q = p ≫ Φ ▷ NFin.{u}
  start : ι₀ ≫ Γ = (matchedPairs (p ≫ snd _ _) semiInertArrows.source).ι ≫ fst _ _
  push_comp : Γ ≫ p = along ((matchedPairs (p ≫ snd _ _) semiInertArrows.source).ι ≫ fst _ _ ≫ p ≫
    fst _ _) ((matchedPairs (p ≫ snd _ _) semiInertArrows.source).ι ≫ snd _ _) arrowPath
  isCoCartesianEdge l : IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ Γ))
  value_eq d (x : X.obj d) (s : semiInertArrows.{u}.obj d) hs hx :
    commutativeModules.value (Ψ.app d x) s hs = (ι₁ ≫ Γ ≫ R).app d ⟨(x, s), hx⟩

/-- The comparison keeps the positions. -/
theorem IsModuleComparison.comp_toFinPointed {p : X ⟶ S ⊗ NFin.{u}} {U : S ⊗ NFin.{u} ⟶ X}
    {q : C ⟶ NFin.{u}} {R : X ⟶ C} {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
    {Ψ : X ⟶ commutativeModules q}
    {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : IsModuleComparison p U q R Φ Ψ Γ) :
    Ψ ≫ commutativeModules.toFinPointed q = p ≫ snd _ _ := by
  have := congrArg (· ≫ snd _ _) h.comp_proj
  simpa only [commutativeModules.proj, Category.assoc, lift_snd, whiskerRight_snd] using this

variable [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} (hp : IsCoCartesianFamily p)
  {U : S ⊗ NFin.{u} ⟶ X} (hU : U ≫ p = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))
  {q : C ⟶ NFin.{u}} {R : X ⟶ C} (hR : R ≫ q = p ≫ snd _ _)
  (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
    IsCoCartesianEdge p e → IsCoCartesianEdge q (R.app _ e))
include hp hU hUc hR hRi

/-- **A family as modules in one member.**  A map `R` to one member that keeps inert edges sends the
units of the members to algebras and every object to a module over the one of its member. -/
theorem exists_isModuleComparison : ∃ Φ Ψ Γ, IsModuleComparison p U q R Φ Ψ Γ := by
  have := quasicategory_tensor_NFin S
  obtain ⟨Φ, hΦ⟩ := exists_algebras (U ≫ R) (by rw [Category.assoc, hR, reassoc_of% hU])
    fun s e he => hRi _ s (congrArg (fun φ => (φ.app (op ⦋1⦌) (S.σ 0 s, e)).1) hU)
      ((congrArg (fun φ => NFin.IsInertEdge (φ.app (op ⦋1⦌) (S.σ 0 s, e)).2) hU).mpr he) (hUc _)
  let c : X ⟶ NFin.{u} := p ≫ snd _ _
  let L := matchedPairs c semiInertArrows.source
  obtain ⟨Γ, hΓ₀, hΓp, hΓc, hΓU⟩ := exists_transport hp hU hUc (L.ι ≫ fst _ _) (L.ι ≫ snd _ _)
    (by ext Δ l; exact l.2)
  have := hp.1.1
  obtain ⟨T, hΓ₁⟩ : ∃ T, ι₁ ≫ Γ = T := ⟨_, rfl⟩
  have hT : T ≫ p = lift (L.ι ≫ fst _ _ ≫ p ≫ fst _ _)
      (L.ι ≫ snd _ _ ≫ semiInertArrows.target) := by
    rw [← hΓ₁, Category.assoc, hΓp, ι₁_along, ι₁_arrowPath]
    simp only [Category.assoc]
  obtain ⟨Ψ, hΨc, hΨa, hΨ⟩ := commutativeModules.exists_ofPairs c (p ≫ fst _ _ ≫ Φ)
    (T ≫ R) (by rw [Category.assoc, hR, reassoc_of% hT, lift_snd]) (fun Δ l hl => by
      rw [← hΓ₁]
      refine (congrArg (R.app Δ) (hΓU Δ l hl)).trans ?_
      exact congrArg (fun φ => φ.app Δ ((p.app Δ l.1.1).1, semiInertArrows.target.app Δ l.1.2))
        hΦ.symm) fun x l hx hl => by
    have hTl : p.app _ (T.app _ l) = ((p.app _ l.1.1).1, semiInertArrows.target.app _ l.1.2) :=
      congrArg (fun φ => φ.app (op ⦋1⦌) l) hT
    refine hRi _ (p.app _ x).1 ?_ ((congrArg (fun z => NFin.IsInertEdge z.2) hTl).mpr hl) ?_
    · exact (congrArg Prod.fst hTl).trans ((congrArg (fun z => (p.app _ z).1) hx).trans
        (congrArg Prod.fst (σ_naturality_apply p 0 x)))
    · rw [← hΓ₁]
      refine isCoCartesianEdge_app_end hp.1.1 Γ l ?_ hΓc
      rw [hΓ₀]
      exact (congrArg (IsCoCartesianEdge p) hx).mpr (isCoCartesianEdge_σ hp.1.1 x)
  refine ⟨Φ, Ψ, Γ, hΦ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, hΓ₀, hΓp, hΓc,
    fun d x s hs hx => (hΨ d x s hs hx).trans ?_⟩
  · rw [commutativeModules.proj, Category.assoc, lift_fst, hΨa]
    simp
  · rw [commutativeModules.proj, Category.assoc, lift_snd, hΨc]
    simp [c]
  · rw [← hΓ₁, Category.assoc]

end RefinedNotions
