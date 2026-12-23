import Canon.Lemmas.InfinityCat.CommutativeModules.TrivialLift
import Canon.Lemmas.RefinedNotions.ModuleComparison.Units

/-!
# Transport along semi-inert maps

In a coCartesian family of symmetric monoidal infinity-categories an object over a pointed set is
pushed along the semi-inert maps out of this set.  The push can be chosen for all objects at once,
and equal to the units of the family at the null maps.

## Main definitions and results

* `RefinedNotions.along s n h`: the homotopy of the base that stays at `s` and runs along `h`.
* `RefinedNotions.exists_transport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.commutativeModulesOver

namespace RefinedNotions

section Along

variable {L M N S : SSet.{u}} (s : L ⟶ S) (n : L ⟶ M)

/-- The homotopy of a product that stays at `s` in one factor and runs along `h` in the other. -/
def along (h : M ⊗ Δ[1] ⟶ N) : L ⊗ Δ[1] ⟶ S ⊗ N :=
  lift (fst _ _ ≫ s) (n ▷ Δ[1] ≫ h)

theorem ι₀_along (h : M ⊗ Δ[1] ⟶ N) : ι₀ ≫ along s n h = lift s (n ≫ ι₀ ≫ h) := by
  rw [along, comp_lift, ι₀_fst_assoc, ι₀_comp_assoc]

theorem ι₁_along (h : M ⊗ Δ[1] ⟶ N) : ι₁ ≫ along s n h = lift s (n ≫ ι₁ ≫ h) := by
  rw [along, comp_lift, ι₁_fst_assoc, ι₁_comp_assoc]

theorem whiskerLeft_δ_along (π : M ⊗ Δ[2] ⟶ N) (i : Fin 3) :
    L ◁ stdSimplex.δ i ≫ lift (fst _ _ ≫ s) (n ▷ Δ[2] ≫ π) =
      along s n (M ◁ stdSimplex.δ i ≫ π) := by
  rw [along, comp_lift, whiskerLeft_fst_assoc, whisker_exchange_assoc]

theorem whiskerRight_along {K : SSet.{u}} (j : K ⟶ L) (h : M ⊗ Δ[1] ⟶ N) :
    j ▷ Δ[1] ≫ along s n h = along (j ≫ s) (j ≫ n) h := by
  rw [along, along, comp_lift, whiskerRight_fst_assoc, comp_whiskerRight_assoc]

end Along

/-- The homotopy from the sources of the semi-inert maps to their targets. -/
def arrowPath : semiInertArrows.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
  nerveHomotopy arrowHom

theorem ι₀_arrowPath : ι₀ ≫ arrowPath.{u} = semiInertArrows.source :=
  ι₀_nerveHomotopy arrowHom

theorem ι₁_arrowPath : ι₁ ≫ arrowPath.{u} = semiInertArrows.target :=
  ι₁_nerveHomotopy arrowHom

variable {X S L : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} (hp : IsCoCartesianFamily p)
  {U : S ⊗ NFin.{u} ⟶ X} (hU : U ≫ p = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))
include hp hU hUc

/-- Along null maps all objects are pushed to the units. -/
theorem exists_null_transport (g : L ⟶ X) (n : L ⟶ nerve NullArrow.{u})
    (h : g ≫ p ≫ snd _ _ = n ≫ nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.source) :
    ∃ Γ : L ⊗ Δ[1] ⟶ X, ι₀ ≫ Γ = g ∧
      ι₁ ≫ Γ = lift (g ≫ p ≫ fst _ _)
        (n ≫ nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.target) ≫ U ∧
      Γ ≫ p = along (g ≫ p ≫ fst _ _) n
        (nerveHomotopy (Functor.whiskerLeft (ObjectProperty.ι _) arrowHom) :
          nerve NullArrow.{u} ⊗ Δ[1] ⟶ NFin.{u}) ∧
      ∀ k : L _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Γ)) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  let s : L ⟶ S := g ≫ p ≫ fst _ _
  let t₀ : nerve NullArrow.{u} ⊗ Δ[1] ⟶ NFin.{u} := nerveHomotopy toZero
  let t₁ : nerve NullArrow.{u} ⊗ Δ[1] ⟶ NFin.{u} := nerveHomotopy fromZero
  have h₀₀ : ι₀ ≫ t₀ = nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.source :=
    ι₀_nerveHomotopy toZero
  have h₀₁ : ι₁ ≫ t₀ = SSet.const (NFin.pt 0) :=
    (ι₁_nerveHomotopy toZero).trans (nerveMap_const (FinPtd.of 0))
  have h₁₀ : ι₀ ≫ t₁ = SSet.const (NFin.pt 0) :=
    (ι₀_nerveHomotopy fromZero).trans (nerveMap_const (FinPtd.of 0))
  have h₁₁ : ι₁ ≫ t₁ = nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.target :=
    ι₁_nerveHomotopy fromZero
  let z : L ⟶ S ⊗ NFin.{u} := lift s (SSet.const (NFin.pt 0))
  have hz : (z ≫ U) ≫ p = z := by rw [Category.assoc, hU, Category.comp_id]
  have hzl (l : L _⦋0⦌) : p.app _ ((z ≫ U).app _ l) = (s.app _ l, NFin.pt 0) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) l) hz).trans
      (Prod.ext rfl (InitialVertex.const_app_zero (X := L) (NFin.pt.{u} 0) l))
  obtain ⟨P, -, hP₀, hP₁, hPp⟩ := IsFinalOver.exists_cylinder_lift (π := p)
    (⊥ : L.Subcomplex) (fst _ _ ≫ Subcomplex.isInitialBot.to X) (g₀ := g) (g₁ := z ≫ U)
    (by ext _ y; exact y.2.elim) (by ext _ y; exact y.2.elim) (along s n t₀)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun y => y.1.2.elim)
    (by
      rw [ι₀_along, h₀₀, ← h]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp))
    (by rw [ι₁_along, h₀₁, hz, comp_const])
    fun k c _ => hp.isFinalOver_zero _ _ (hzl _)
  have hPc (k : L _⦋0⦌) : IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ P)) :=
    isCoCartesianEdge_of_snd_eq_zero hp _ (by rw [δ_zero_component, hP₁, hzl])
  have ht₁ : (along s n t₁ ≫ U) ≫ p = along s n t₁ := by
    rw [Category.assoc, hU, Category.comp_id]
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over (q := p) P (along s n t₁ ≫ U)
    (by rw [hP₁, ← Category.assoc, ι₀_along, h₁₀, comp_const])
    (lift (fst _ _ ≫ s) (n ▷ Δ[2] ≫ (nervePrism toZero fromZero :
      nerve NullArrow.{u} ⊗ Δ[2] ⟶ NFin.{u})))
    ((whiskerLeft_δ_along s n _ 2).trans ((congrArg (along s n)
      (δ_two_nervePrism toZero fromZero)).trans hPp.symm))
    ((whiskerLeft_δ_along s n _ 0).trans ((congrArg (along s n)
      (δ_zero_nervePrism toZero fromZero)).trans ht₁.symm))
  refine ⟨_ ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, hσ₂, hP₀]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₀, ← Category.assoc, ι₁_along,
      h₁₁]
  · exact (Category.assoc _ _ _).trans ((congrArg (L ◁ stdSimplex.δ 1 ≫ ·) hσp).trans
      ((whiskerLeft_δ_along s n _ 1).trans (congrArg (along s n)
        ((δ_one_nervePrism toZero fromZero).trans
          (congrArg nerveHomotopy toZero_comp_fromZero)))))
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, X.δ i t =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have h := IsCoCartesianEdge.long_of_triangle hp.1.1 t
      (by rw [face, hσ₂]; exact hPc k) (by
        rw [face, hσ₀]
        exact (congrArg (IsCoCartesianEdge p) (SSet.yonedaEquiv_comp
          (lift (SSet.const k) (𝟙 Δ[1]) ≫ along s n t₁) U)).mpr (hUc _))
    rwa [face] at h

/-- **Objects are pushed along semi-inert maps**, all at once and to the units along null maps. -/
theorem exists_transport (g : L ⟶ X) (n : L ⟶ semiInertArrows.{u})
    (h : g ≫ p ≫ snd _ _ = n ≫ semiInertArrows.source) :
    ∃ Γ : L ⊗ Δ[1] ⟶ X, ι₀ ≫ Γ = g ∧
      Γ ≫ p = along (g ≫ p ≫ fst _ _) n arrowPath ∧
      (∀ k : L _⦋0⦌, IsCoCartesianEdge p
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Γ))) ∧
      ∀ Δ (l : L.obj Δ), n.app Δ l ∈ semiInertArrows.null.obj Δ → (ι₁ ≫ Γ).app Δ l =
        U.app Δ ((g ≫ p ≫ fst _ _).app Δ l, semiInertArrows.target.app Δ (n.app Δ l)) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  let s : L ⟶ S := g ≫ p ≫ fst _ _
  let N : L.Subcomplex := semiInertArrows.null.preimage n
  let r₀ : (semiInertArrows.null.{u} : SSet.{u}) ⟶ nerve NullArrow.{u} :=
    { app := fun Δ => ↾fun x => ObjectProperty.lift _
        (x.1 : ComposableArrows FinPtd.SemiInertArrow.{u} Δ.unop.len) x.2
      naturality := fun _ _ _ => rfl }
  let r : (N : SSet.{u}) ⟶ nerve NullArrow.{u} :=
    Subcomplex.lift (N.ι ≫ n) (by rintro Δ _ ⟨x, rfl⟩; exact x.2) ≫ r₀
  obtain ⟨G, hG₀, hG₁, hGp, hGc⟩ := exists_null_transport hp hU hUc (N.ι ≫ g) r (by
    rw [Category.assoc, h]
    rfl)
  have hg : g ≫ p = ι₀ ≫ along s n arrowPath := by
    rw [ι₀_along, ι₀_arrowPath, ← h]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp)
  obtain ⟨Γ, hΓN, hΓ₀, hΓp, hΓc⟩ := exists_coCartesian_homotopy_extension (p := p) N G g
    (along s n arrowPath) hG₀ (by
      rw [hGp, whiskerRight_along]
      exact congrArg (lift (fst _ _ ≫ N.ι ≫ s)) (congrArg (r ▷ Δ[1] ≫ ·)
        (whiskerRight_nerveMap_comp_nerveHomotopy _ arrowHom).symm)) hg hGc fun b _ =>
      hp.1.2 _ _ ((δ_one_component (along s n arrowPath) b).trans
        (congrArg (fun φ : L ⟶ S ⊗ NFin.{u} => φ.app _ b) hg.symm))
  refine ⟨Γ, hΓ₀, hΓp, hΓc, fun Δ l hl => ?_⟩
  have e := (ι₁_comp_assoc N.ι Γ).symm.trans ((congrArg (ι₁ ≫ ·) hΓN).trans hG₁)
  exact congrArg (fun φ => φ.app Δ ⟨l, hl⟩) e

end RefinedNotions
