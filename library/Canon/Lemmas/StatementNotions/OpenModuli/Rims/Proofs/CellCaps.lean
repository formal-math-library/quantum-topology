/-
Caps in terms of lists of discs and edges.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Caps
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Cells

/-!
# Caps and lists

The chains of lists with given rims are quasi-isomorphic to the chains of filling systems of
surfaces with these rims. So a cap may be given in terms of lists.

## Main results

* `StatementNotions.OpenModuli.isCellCap_of_isHomologyIso`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open DGSymmetricMonoidalCategory FurtherNotions.CircleCap

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily (orientationTheory)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {β : OpenBoundary L}

variable (K d β) in
/-- The values of the system of discs at the morphisms to an object without circles. -/
def discValues : ContravariantFunctor.Hom
    (homFunctor (openInclusion K d L) ((openInclusion K d L).obj (openObj K d β)))
    (precomp (Universal.contraction L K d).discSystem.functor
      (homFunctor (.id K _) ((Universal.contraction L K d).discSystem.functor.obj
        (openObj K d β)))) where
  app a := mapLinear (Universal.contraction L K d).discSystem.functor a (openObj K d β) ∘ₗ
    (fullHom _ a (openObj K d β)).symm.toLinearMap
  app_mem h := (Universal.contraction L K d).discSystem.functor.map_mem h
  d_app _ := (Universal.contraction L K d).discSystem.functor.map_d _
  app_act φ _ := (Universal.contraction L K d).discSystem.functor.map_comp φ _

theorem discValues_app {a : Open K d L}
    (x : (openInclusion K d L).obj a ⟶ (openInclusion K d L).obj (openObj K d β)) :
    (discValues K d β).app a x = (Universal.contraction L K d).discSystem.functor.map
      (ObjectProperty.homMk x : a ⟶ openObj K d β) := rfl

/-- The values respect rims. -/
theorem discValues_proj (J : Set (Fin β.1.numOpen)) (a : Open K d L)
    (x : (openInclusion K d L).obj a ⟶ (openInclusion K d L).obj (openObj K d β)) :
    (discValues K d β).app a ((rimsSummand (K := K) (d := d) J).proj a x) =
      ((fillingRims (orientationTheory L) J).summand (.id K _)).proj _
        ((discValues K d β).app a x) := by
  have h1 := functor_map_rimsProj J (ObjectProperty.homMk x : a ⟶ openObj K d β)
  have h2 := discValues_app (β := β) (a := a) ((rimsSummand (K := K) (d := d) J).proj a x)
  have h3 : ((fillingRims (orientationTheory L) J).summand (.id K _)).proj _
      ((discValues K d β).app a x) = _ := h1.symm
  exact h2.trans h3.symm

/-- The values are a quasi-isomorphism. -/
theorem isHomologyIso_discValues (a : Open K d L) : IsHomologyIso
    (ChainDGCategory.d ((openInclusion K d L).obj a) ((openInclusion K d L).obj (openObj K d β)))
    (ChainDGCategory.d ((Universal.contraction L K d).discSystem.functor.obj a)
      ((Universal.contraction L K d).discSystem.functor.obj (openObj K d β)))
    ((discValues K d β).app a) :=
  .comp (.of_bijective (f := (fullHom _ a (openObj K d β)).symm.toLinearMap)
    (LinearMap.ext fun _ => rfl) (fullHom _ a (openObj K d β)).symm.bijective)
      (isQuasiFullyFaithful_discSystem a (openObj K d β))

/-- **Caps in terms of lists**: composition with `ε` identifies the morphisms into `e` with the
chains of lists that have the rims `J`. -/
theorem isCellCap_of_isHomologyIso {e : OpenClosed K d L} {J : Set (Fin β.1.numOpen)}
    {k : ℤ} {ε : e ⟶ (openInclusion K d L).obj (openObj K d β)}
    (hε : ε ∈ ChainDGCategory.homDeg _ _ (-k)) (hd : ChainDGCategory.d _ _ ε = 0)
    (h : ∀ a : Open K d L, ∃ r : ((openInclusion K d L).obj a ⟶ e) →ₗ[K]
      (rimsSummand (K := K) (d := d) J).functor.obj a, (∀ x, (r x).1 = x ≫ ε) ∧
        IsHomologyIso (ChainDGCategory.d ((openInclusion K d L).obj a) e)
          ((shiftFunctor (rimsSummand J).functor k).d a) r) : IsCellCap J k ε where
  mem := hε
  d_eq_zero := hd
  exists_isHomologyIso a := by
    obtain ⟨r, hr, hr'⟩ := h a
    have h2 := Summand.isHomologyIso_map (rimsSummand (K := K) (d := d) J)
      ((fillingRims (orientationTheory L) J).summand (.id K _)) (r := discValues K d β)
      (discValues_proj J) (isHomologyIso_discValues a)
    refine ⟨_, fun x y hxy => ?_, hr'.comp (isHomologyIso_smul h2 k)⟩
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (congrArg ((discValues K d β).app a) ((hr x).trans hxy.symm)).trans (discValues_app _)

end StatementNotions.OpenModuli
