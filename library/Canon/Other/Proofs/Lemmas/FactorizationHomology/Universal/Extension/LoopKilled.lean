import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.LoopReflection
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Marked
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations
import Canon.Other.Proofs.FactorizationHomology.MomentMap

/-!
# Functors which kill the loops

When the loops of a looped action are those of the marked disc at values, a cocontinuous linear
functor makes the cocone off the puncture one with trivial loops exactly when it sends all loops to
identities, since transformations of such functors are determined at values. Such a functor inverts
the projections to the largest reduced quotients.

## Main results

* `Canon.LoopedAction.map_loop_of_loopsTrivial`, `Canon.LoopedAction.loopsTrivial_postcomp`.
* `Canon.LoopedAction.isIso_map_toReducedQuotient`.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uD uS

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LoopedAction

section Values

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {D E : PresentableLinearCategory.{w, v, uD} k}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {act : A ⥤ D.carrier ⥤ D.carrier} [act.Monoidal] (L : LoopedAction act)
  (T : MarkedInterval.JoinCoconeIso d.punctureInterval σ act)
  (Φ : D.carrier ⥤ E.carrier) [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]

/-- A functor which sends the loops to identities gives a cocone with trivial loops. -/
theorem loopsTrivial_postcomp
    (hL : ∀ {r : ℕ} (e : DiscEmbeddings
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
        (X : Fin r → A), (L.loop a).hom.app (σ.value.obj e X) = (T.loopIso e a X).hom)
    (h : ∀ (a : A) (P : D.carrier), Φ.map ((L.loop a).hom.app P) = 𝟙 _) :
    (σ.postcomp Φ).LoopsTrivial := fun {r} e => by
  ext Y
  obtain ⟨a, X, rfl⟩ : ∃ a X, Fin.cons a X = Y := ⟨_, _, Fin.cons_self_tail Y⟩
  have h' := congrArg Φ.map (hL e a X)
  rw [h] at h'
  simp only [MarkedInterval.JoinCoconeIso.loopIso, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp] at h'
  exact (cancel_epi (Φ.map (T.comparisonAt e a X).hom)).1
    ((cancel_mono (Φ.map (T.comparisonAt e a X).inv)).1
      ((Category.assoc _ _ _).trans (h'.symm.trans
        ((Φ.map_id _).symm.trans ((congrArg Φ.map (T.comparisonAt e a X).hom_inv_id).symm.trans
          ((Φ.map_comp _ _).trans
            (congrArg (· ≫ _) (Category.comp_id _).symm)))))))

/-- When the cocone is universal, a functor which gives a cocone with trivial loops sends all loops
to identities. -/
theorem map_loop_of_loopsTrivial (hσ : σ.IsUniversal)
    (hact : IsCocontinuousBilinear k act)
    (hL : ∀ {r : ℕ} (e : DiscEmbeddings
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
        (X : Fin r → A), (L.loop a).hom.app (σ.value.obj e X) = (T.loopIso e a X).hom)
    (h : (σ.postcomp Φ).LoopsTrivial) (a : A) (P : D.carrier) :
    Φ.map ((L.loop a).hom.app P) = 𝟙 _ := by
  have := hσ E
  have := (hact.cocontinuousLinear_left a).additive
  have := (hact.cocontinuousLinear_left a).linear
  have := (hact.cocontinuousLinear_left a).preservesColimits
  have hP : ∃ _ : (act.obj a ⋙ Φ).Additive, (act.obj a ⋙ Φ).Linear k ∧
      PreservesColimitsOfSize.{v, v} (act.obj a ⋙ Φ) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have heq := (σ.postcompTransformations E).map_injective (X := ⟨_, hP⟩) (Y := ⟨_, hP⟩)
    (a₁ := ⟨Functor.whiskerRight (L.loop a).hom Φ⟩) (a₂ := ⟨𝟙 _⟩)
    (DiscCocone.Transformation.ext (funext fun r => by
      ext x X
      change Φ.map ((L.loop a).hom.app (σ.value.obj x.as X)) = 𝟙 _
      have hcase : ∀ {n : ℕ} (e : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) n)
          (Z : Fin n → A), Φ.map ((L.loop a).hom.app (σ.value.obj e Z)) = 𝟙 _ := fun {n} e Z => by
        have hloop : Φ.map (σ.value.transport (d.punctureLoop e) (Fin.cons a Z)).hom = 𝟙 _ :=
          congr_app (h e) (Fin.cons a Z)
        rw [hL e a Z, MarkedInterval.JoinCoconeIso.loopIso, Iso.trans_hom, Iso.trans_hom,
          Iso.symm_hom, Functor.map_comp, Functor.map_comp, hloop, Category.id_comp,
          ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      exact hcase x.as X))
  exact congrArg (fun t => t.hom.app P) heq

end Values

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type*} [Category.{v} E] [Abelian E] [HasColimitsOfSize.{v, v} E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act) (S : RightDualFamily A)
  {D : Type*} [Category.{v} D] [Preadditive D] (Φ : E ⥤ D) [Φ.Additive]
  [PreservesColimitsOfSize.{v, v} Φ]

/-- A functor which sends the loops to identities inverts the projections to the largest reduced
quotients. -/
theorem isIso_map_toReducedQuotient (h : ∀ (a : A) (P : E), Φ.map ((L.loop a).hom.app P) = 𝟙 _)
    (P : E) : IsIso (Φ.map (L.toReducedQuotient S P)) := by
  have := preservesSmallestColimits_of_preservesColimits Φ
  have hz : Φ.map (L.reducingMap S P) = 0 := by
    refine (isColimitOfPreserves Φ (coproductIsCoproduct
      (fun i => (act.obj ((S.obj i)ᘁ ⊗ S.obj i)).obj P))).hom_ext fun i => ?_
    rw [comp_zero]
    change Φ.map (Sigma.ι _ i.as) ≫ Φ.map (L.reducingMap S P) = 0
    rw [← Φ.map_comp, reducingMap, Sigma.ι_desc, Φ.map_sub, contraction, pairEval, Φ.map_comp,
      Φ.map_comp, h]
    erw [Category.id_comp]
    rw [← Φ.map_comp, δ_μ_app_assoc, sub_self]
  let hc := isColimitCoforkMapOfIsColimit' Φ (cokernel.condition (L.reducingMap S P))
    (cokernelIsCokernel (L.reducingMap S P))
  obtain ⟨g, hg⟩ : ∃ g, Φ.map (L.toReducedQuotient S P) ≫ g = 𝟙 _ :=
    ⟨_, hc.fac (CokernelCofork.ofπ (𝟙 _) (by rw [hz, zero_comp])) WalkingParallelPair.one⟩
  refine ⟨g, hg, Cofork.IsColimit.hom_ext hc ?_⟩
  exact (reassoc_of% hg) _ |>.trans (Category.comp_id _).symm

end LoopedAction

end Canon

end
