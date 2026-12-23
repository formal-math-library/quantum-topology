import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Action
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The action at the marked interval is linear and preserves colimits in each variable

On a universal cocone, transformations of colimit preserving linear functors are invertible when
they are so at the values. So the action preserves colimits also in the acting object, as it does at
the values.

## Main results

* `Canon.MarkedInterval.shiftAct_colinear`: the action is cocontinuous and linear in each variable.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uM uD uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {D : PresentableLinearCategory.{w, v, uD} k}

namespace DiscCocone

variable {C : PresentableLinearCategory.{w, v, uD} k} {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} {σ : DiscCocone k A D o}

/-- Out of a universal cocone a transformation of colimit preserving linear functors which is
invertible at the values is invertible. -/
theorem isIso_of_values (hσ : σ.IsUniversal) {F G : D.carrier ⥤ C.carrier}
    (hF : ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F)
    (hG : ∃ _ : G.Additive, G.Linear k ∧ PreservesColimitsOfSize.{v, v} G) (η : F ⟶ G)
    [h : ∀ (r : ℕ) (e : DiscEmbeddings o r) (X : Fin r → A), IsIso (η.app (σ.value.obj e X))] :
    IsIso η := by
  have := hσ C
  have sq : ∀ {Y Y' : D.carrier} (φ : Y ⟶ Y') [IsIso (η.app Y)] [IsIso (η.app Y')],
      G.map φ ≫ inv (η.app Y') = inv (η.app Y) ≫ F.map φ := fun φ _ _ => by simp
  let g : ((σ.postcompTransformations C).obj ⟨G, hG⟩).cocone.Transformation
      ((σ.postcompTransformations C).obj ⟨F, hF⟩).cocone :=
    { app := fun r =>
        { app := fun e =>
            { app := fun X => @inv _ _ _ _ (η.app (σ.value.obj e.as X)) (h r e.as X)
              naturality := fun X Y f => @sq _ _ _ (h r e.as X) (h r e.as Y) }
          naturality := fun e e' p => by
            ext X
            exact @sq _ _ _ (h r e.as X) (h r e'.as X) }
      relabel_comm := fun {r} τ => by
        ext e X
        exact @sq _ _ _ (h r ((DiscConfiguration.relabel τ).precomp e.as) (X ∘ τ)) (h r e.as X)
      fuse_comm := fun r => by
        ext e X
        exact @sq _ _ _ (h (r + 2) ((DiscConfiguration.pair r).precomp e.as) X)
          (h (r + 1) e.as ((DiscTuple.merge A r).obj X))
      unit_comm := fun r => by
        ext e X
        exact @sq _ _ _ (h r ((DiscConfiguration.drop r).precomp e.as) X)
          (h (r + 1) e.as ((DiscTuple.addUnit A r).obj X)) }
  let θ := (σ.postcompTransformations C).preimage (X := ⟨G, hG⟩) (Y := ⟨F, hF⟩) g
  have hθ : ∀ r e X, θ.hom.app (σ.value.obj e X) = @inv _ _ _ _ (η.app _) (h r e X) := fun r e X =>
    congrArg (fun t => ((Transformation.app t r).app ⟨e⟩).app X)
      ((σ.postcompTransformations C).map_preimage (X := ⟨G, hG⟩) (Y := ⟨F, hF⟩) g)
  exact ⟨θ.hom, natTrans_ext_values hσ hF hF fun r e X => by simp [hθ],
    natTrans_ext_values hσ hG hG fun r e X => by simp [hθ]⟩

end DiscCocone

namespace MarkedInterval

variable {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  (I : MarkedInterval o) {σ : DiscCocone k A D o} (hσ : σ.IsUniversal)

/-- At a value the action is the value beside the marked disc, as functors of the acting object. -/
def flipValueIso {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    (shiftAct I hσ).flip.obj (σ.value.obj e X) ≅
      (DiscTuple.prepend A r).flip.obj X ⋙ (σ.value (r + 1)).obj ⟨I.join r e⟩ :=
  NatIso.ofComponents (fun a => (shiftInsertion I hσ).comparisonAt e a X) fun f =>
    congrArg (fun t => (t.app ⟨e⟩).app X) (((shiftInsertion I hσ).comparison r).hom.naturality f)

theorem shiftAct_additive : (shiftAct I hσ).Additive where
  map_add {a b f g} := by
    refine DiscCocone.natTrans_ext_values hσ (shiftAct_property I hσ a) (shiftAct_property I hσ b)
      fun r e X => ?_
    have := DiscJoining.join_additive I.toJoining σ e X
    have := Functor.additive_of_iso (flipValueIso I hσ e X).symm
    exact ((shiftAct I hσ).flip.obj (σ.value.obj e X)).map_add

theorem shiftAct_linear :
    haveI := shiftAct_additive I hσ
    (shiftAct I hσ).Linear k :=
  haveI := shiftAct_additive I hσ
  { map_smul := fun {a b} f s => by
      have := (shiftAct_property I hσ b).1
      refine DiscCocone.natTrans_ext_values hσ (shiftAct_property I hσ a) (shiftAct_property I hσ b)
        fun r e X => ?_
      have := DiscJoining.join_additive I.toJoining σ e X
      have := DiscJoining.join_linear I.toJoining σ e X
      have := Functor.additive_of_iso (flipValueIso I hσ e X).symm
      have := Functor.linear_of_iso k (flipValueIso I hσ e X).symm
      exact ((shiftAct I hσ).flip.obj (σ.value.obj e X)).map_smul s f }

section Colimit

/-- A presentable linear category has small colimits. -/
local instance : HasColimitsOfSize.{v, v} D.carrier := by
  obtain ⟨κ, _, _⟩ := D.isLocallyPresentable.exists_cardinal
  infer_instance

variable {J : Type v} [SmallCategory J] (K : J ⥤ A)

/-- The pointwise colimit of the functors by which the objects of a diagram act. -/
def colimitAct : D.carrier ⥤ D.carrier :=
  (K ⋙ shiftAct I hσ).flip ⋙ colim

theorem colimitAct_property :
    ∃ _ : (colimitAct I hσ K).Additive, (colimitAct I hσ K).Linear k ∧
      PreservesColimitsOfSize.{v, v} (colimitAct I hσ K) := by
  have hadd : (colimitAct I hσ K).Additive :=
    ⟨fun {Y Y' f g} => colimit.hom_ext fun j => by
      have := (shiftAct_property I hσ (K.obj j)).1
      simp [colimitAct, colim]
      erw [Preadditive.comp_add, ι_colimMap, ι_colimMap]
      rfl⟩
  refine ⟨hadd, ⟨fun {Y Y'} f s => colimit.hom_ext fun j => ?_⟩, ?_⟩
  · obtain ⟨_, _, _⟩ := shiftAct_property I hσ (K.obj j)
    simp [colimitAct, colim]
    erw [Linear.comp_smul, ι_colimMap]
    rfl
  · have : PreservesColimitsOfSize.{v, v} (K ⋙ shiftAct I hσ).flip :=
      preservesColimits_of_evaluation _ fun j => (shiftAct_property I hσ (K.obj j)).2.2
    exact comp_preservesColimits _ _

/-- The pointwise colimit maps to the functor by which a colimit acts. -/
def colimitActDesc (c : Cocone K) : colimitAct I hσ K ⟶ (shiftAct I hσ).obj c.pt where
  app Y := colimit.desc _ (((shiftAct I hσ).flip.obj Y).mapCocone c)
  naturality Y Y' f := colimit.hom_ext fun j => by
    simp [colimitAct, colim]
    erw [colimit.ι_desc, colimit.ι_desc_assoc]
    exact ((shiftAct I hσ).map (c.ι.app j)).naturality f

theorem isColimit_act (c : Cocone K) (hc : IsColimit c) (Y : D.carrier) :
    Nonempty (IsColimit (((shiftAct I hσ).flip.obj Y).mapCocone c)) := by
  have (r : ℕ) (e : DiscEmbeddings o r) (X : Fin r → A) :
      IsIso ((colimitActDesc I hσ K c).app (σ.value.obj e X)) := by
    have := DiscJoining.join_preservesColimits I.toJoining σ e X
    have : PreservesColimitsOfSize.{v, v} ((shiftAct I hσ).flip.obj (σ.value.obj e X)) :=
      preservesColimits_of_natIso (flipValueIso I hσ e X).symm
    exact (IsColimit.nonempty_isColimit_iff_isIso_desc (colimit.isColimit _)).1
      ⟨isColimitOfPreserves _ hc⟩
  have : IsIso (colimitActDesc I hσ K c) := DiscCocone.isIso_of_values hσ
    (colimitAct_property I hσ K) (shiftAct_property I hσ c.pt) _
  have : IsIso ((colimitActDesc I hσ K c).app Y) := inferInstance
  exact (IsColimit.nonempty_isColimit_iff_isIso_desc (colimit.isColimit _)).2 this

end Colimit

/-- The action is linear and preserves colimits in each variable. -/
theorem shiftAct_colinear : IsCocontinuousBilinear k (shiftAct I hσ) where
  cocontinuousLinear_left a :=
    let ⟨h₁, h₂, h₃⟩ := shiftAct_property I hσ a
    ⟨h₁, h₂, h₃⟩
  cocontinuousLinear_right Y :=
    haveI := shiftAct_additive I hσ
    haveI := shiftAct_linear I hσ
    ⟨⟨fun {_ _ f g} => congrArg (fun t => t.app Y) ((shiftAct I hσ).map_add (f := f) (g := g))⟩,
      ⟨fun f s => congrArg (fun t => t.app Y) ((shiftAct I hσ).map_smul s f)⟩,
      ⟨⟨fun {K} => ⟨fun {c} hc => isColimit_act I hσ K c hc Y⟩⟩⟩⟩

end MarkedInterval

end Canon

end
