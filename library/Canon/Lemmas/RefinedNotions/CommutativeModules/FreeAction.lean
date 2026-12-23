import Canon.Lemmas.AdditionalLemmas.GlobalSections.RegularModuleMaps

/-!
# Free actions in a category of operators

An object over `⟨2⟩` has two components `y₀` and `y₁`.  For an action `μ` of the first on the second
an arrow `x ⟶ y₁` has free action if the composite `(y₀, x) ⟶ (y₀, y₁) ⟶ y₁` is universal, so
that `y₁` is the tensor product of `y₀` and `x`.  Maps that keep the first component and arrows with
free action out of one object are invertible.

For a module over a commutative algebra the components are the algebra and the module.

## Main definitions and results

* `RefinedNotions.HasFreeAction`
* `RefinedNotions.HasFreeAction.isIso`: maps between free objects are invertible.
* `RefinedNotions.IsFreeModuleEdge`: an edge that makes a module free.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.LocalizationExistence AdditionalLemmas
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

section

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- An arrow over an identity followed by a coCartesian arrow is coCartesian if this holds for
another coCartesian arrow over the same map. -/
theorem isStronglyCocartesian_comp_of_comp {R S : FinPtd.{w}} {φ : R ⟶ S} {V N y y' : E}
    {v : V ⟶ N} (hv : P.IsHomLift (𝟙 R) v) {b : N ⟶ y} {b' : N ⟶ y'}
    (hb : P.IsStronglyCocartesian φ b) (hb' : P.IsStronglyCocartesian φ b')
    (h : Operators.IsUniversalArrow P (v ≫ b)) : P.IsStronglyCocartesian φ (v ≫ b') := by
  let i := Functor.IsCocartesian.codomainUniqueUpToIso P φ b b'
  have hi : b ≫ i.hom = b' := Functor.IsCocartesian.fac P φ b b'
  refine Operators.IsUniversalArrow.isStronglyCocartesian ?_ inferInstance
  rw [← hi, ← Category.assoc]
  exact h.comp (isUniversalArrow_of_isIso _)

variable (P) in
/-- For an object `N` with components `y₀` and `y₁` and an action `μ` on the second, the action on
an arrow `e : x ⟶ y₁` is free: `(y₀, x) ⟶ N ⟶ y₁` is universal. -/
def HasFreeAction {N y₀ y₁ x : E} (p₀ : N ⟶ y₀) (p₁ μ : N ⟶ y₁) (e : x ⟶ y₁) : Prop :=
  ∃ (V : E) (v : V ⟶ N) (a : V ⟶ x), P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) (v ≫ p₀) ∧
    P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) a ∧ v ≫ p₁ = a ≫ e ∧
    Operators.IsUniversalArrow P (v ≫ μ)

variable (hP : IsOperatorCategory P)

include hP in
/-- Two arrows to a pair agree up to a universal arrow if their second components factor through one
arrow and both first ones are coCartesian. -/
theorem exists_universalArrow_comp_eq {V V' N x y₀ y₁ : E} {p₀ : N ⟶ y₀} {p₁ : N ⟶ y₁}
    (h₀ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) p₀)
    (h₁ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) p₁) {v : V ⟶ N} {v' : V' ⟶ N} {a : V ⟶ x}
    {a' : V' ⟶ x} {s : x ⟶ y₁} (ha : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) a)
    (ha' : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) a')
    (hv : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) (v ≫ p₀))
    (hv' : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) (v' ≫ p₀))
    (e : v ≫ p₁ = a ≫ s) (e' : v' ≫ p₁ = a' ≫ s) :
    ∃ θ : V' ⟶ V, Operators.IsUniversalArrow P θ ∧ θ ≫ v = v' := by
  have hN : P.obj N = FinPtd.of 2 := IsHomLift.domain_eq P (FinPtd.rho.{w} 2 0) p₀
  have hV : P.obj V = FinPtd.of 2 := IsHomLift.domain_eq P (FinPtd.rho.{w} 2 1) a
  have hV' : P.obj V' = FinPtd.of 2 := IsHomLift.domain_eq P (FinPtd.rho.{w} 2 1) a'
  let y : Fin 2 → E := Fin.cases y₀ fun _ => x
  let z : Fin 2 → E := Fin.cases y₀ fun _ => y₁
  let π : ∀ i, V ⟶ y i := Fin.cases (v ≫ p₀) (Fin.cases a fun i => i.elim0)
  let π' : ∀ i, V' ⟶ y i := Fin.cases (v' ≫ p₀) (Fin.cases a' fun i => i.elim0)
  let τ : ∀ i, N ⟶ z i := Fin.cases p₀ (Fin.cases p₁ fun i => i.elim0)
  have hπ : IsOperatorTuple P π := Fin.cases hv (Fin.cases ha fun i => i.elim0)
  have hπ' : IsOperatorTuple P π' := Fin.cases hv' (Fin.cases ha' fun i => i.elim0)
  have hτ : IsOperatorTuple P τ := Fin.cases h₀ (Fin.cases h₁ fun i => i.elim0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := hP.existsUnique_components π hV hπ V' (eqToHom hV') π' fun i => by
    have := (hπ' i).toIsHomLift
    infer_instance
  refine ⟨θ, hπ.isUniversalArrow_of_components hP hV θ fun i => ?_, hτ.hom_ext hP hN
    (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))⟩
  · rw [hθ]
    exact hπ'.isUniversalArrow i
  · exact (Category.assoc _ _ _).trans (hθ 0)
  · exact (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (hθ 1)).trans e'.symm)))

include hP in
/-- **Arrows with free action out of one object differ by an invertible map.** -/
theorem HasFreeAction.isIso {N N' y₀ y₀' y₁ y₁' x : E} {p₀ : N ⟶ y₀} {p₁ μ : N ⟶ y₁}
    {p₀' : N' ⟶ y₀'} {p₁' μ' : N' ⟶ y₁'} {e : x ⟶ y₁} (he : HasFreeAction P p₀ p₁ μ e)
    (h₀ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) p₀')
    (h₁ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) p₁') {t : N ⟶ N'} {t₀ : y₀ ⟶ y₀'}
    {t₁ : y₁ ⟶ y₁'} (ht₀ : IsIso t₀) (l₀ : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) t₀)
    (l₁ : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) t₁) (e₀ : p₀ ≫ t₀ = t ≫ p₀')
    (e₁ : p₁ ≫ t₁ = t ≫ p₁') (eμ : μ ≫ t₁ = t ≫ μ')
    (he' : HasFreeAction P p₀' p₁' μ' (e ≫ t₁)) : IsIso t₁ := by
  obtain ⟨V, v, a, hv, ha, hva, hμ⟩ := he
  obtain ⟨V', v', a', hv', ha', hva', hμ'⟩ := he'
  obtain ⟨θ, hθ, hθv⟩ := exists_universalArrow_comp_eq hP h₀ h₁ (v := v') (v' := v ≫ t) ha' ha hv'
    (by
      rw [Category.assoc, ← e₀, ← Category.assoc, ← Category.comp_id (FinPtd.rho.{w} 2 0)]
      infer_instance) hva' (by rw [Category.assoc, ← e₁, ← Category.assoc, hva, Category.assoc])
  have h : Operators.IsUniversalArrow P ((v ≫ μ) ≫ t₁) := by
    rw [Category.assoc, eμ, ← Category.assoc, ← hθv, Category.assoc]
    exact hθ.comp hμ'
  have := hμ.isStronglyCocartesian (IsHomLift.map P (v ≫ μ))
  have : P.IsStronglyCocartesian (P.map (v ≫ μ) ≫ P.map t₁) ((v ≫ μ) ≫ t₁) :=
    h.isStronglyCocartesian inferInstance
  have := (isUniversalArrow_of_isStronglyCocartesian (Functor.IsStronglyCocartesian.of_comp P
    (f := P.map (v ≫ μ)) (φ := v ≫ μ) (g := P.map t₁) (ψ := t₁))).isStronglyCocartesian l₁
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (FinPtd.of.{w} 1)) t₁

end

/-- The map of `{*, 1}` onto the second point of `{*, 1, 2}`. -/
abbrev secondArrow : SemiInertFrom.{u} 1 :=
  .mk (T := FinPtd.of.{u} 2) (fun _ => some (1 : Fin 2))
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The projection to the algebra. -/
abbrev algebraArrow : secondArrow.{u} ⟶ nullArrow :=
  SemiInertFrom.homMk (FinPtd.rho.{u} 2 0) (finOne_hom_ext.{u} rfl)

/-- The projection to the module. -/
abbrev moduleArrow : secondArrow.{u} ⟶ oneArrow :=
  SemiInertFrom.homMk (FinPtd.rho.{u} 2 1) (finOne_hom_ext.{u} rfl)

/-- The action of the algebra on the module. -/
abbrev actionArrow : secondArrow.{u} ⟶ oneArrow :=
  SemiInertFrom.homMk (FinPtd.fold.{u} 2) (finOne_hom_ext.{u} rfl)

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- An edge `e` to the underlying object of a module `N` makes `N` a free module: the action of the
algebra on `e` is free. -/
def IsFreeModuleEdge (N : (allModules C : SSet.{u}) _⦋0⦌) (e : C.total _⦋1⦌) : Prop :=
  ∃ (x : C.total _⦋0⦌) (e' : Edge x ((moduleValues C).app _ (nerveEquiv.symm oneArrow, N))),
    e'.edge = e ∧ HasFreeAction (homotopyIndex C.proj) (moduleMap algebraArrow N)
      (moduleMap moduleArrow N) (moduleMap actionArrow N) (HomotopyCategory.homMk e'.toTruncated)

/-- The components of a map of modules lie over identities. -/
theorem isHomLift_moduleComponent {M N : (allModules C : SSet.{u}) _⦋0⦌} (b : SemiInertFrom.{u} 1)
    (g : Edge M N) :
    (homotopyIndex C.proj).IsHomLift (𝟙 b.obj.right) (moduleComponent b g) := by
  refine isHomLift_homMk (projNerve C) _ _ ?_
  refine (congrArg (fun φ : nerve (SemiInertFrom.{u} 1) ⊗ (allModules C : SSet.{u}) ⟶ NFin.{u} =>
    φ.app (op ⦋1⦌) ((Edge.id (nerveEquiv.symm b)).edge, g.edge))
      (SemiInertFrom.familyOf_comp (allModules C).ι (fibre_ι_comp _ _))).trans ?_
  exact ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (𝟙 b.obj.right)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end RefinedNotions
