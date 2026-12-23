import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Interchange
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# Relabelling between the levels of a stack

Surfaces relabelled alike on their common end stack as before, and putting the empty diagram
beside a surface changes only names.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_stack_relabel`,
  `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_sideBySide_empty`,
  `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_insertPicture_stack`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan Sum ComponentData

variable {S T U S' T' U' M : DisorientedSmoothing}

/-- Surfaces relabelled alike on their common end stack as before. -/
theorem isHomeomorphic_relabel_stack_relabel (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) (α : Relabelling S S') (β : Relabelling T T')
    (γ : Relabelling U U') :
    ((f.relabel α β).stack (g.relabel β γ)).IsHomeomorphic ((f.stack g).relabel α γ) := by
  classical
  let e : (f.relabel α β).StackedSeam (g.relabel β γ) ≃ f.StackedSeam g :=
    Quot.congr (Equiv.refl _) fun a b =>
      ⟨fun ⟨m, ha, hb⟩ => ⟨β.mark.symm m, ha, hb⟩, fun ⟨m, ha, hb⟩ => ⟨β.mark m,
        ha.trans (congrArg (fun w => inl (f.seamOf (inr w))) (β.mark.symm_apply_apply m).symm),
        hb.trans (congrArg (fun w => inr (g.seamOf (inl w))) (β.mark.symm_apply_apply m).symm)⟩⟩
  refine ⟨e, by rintro (m | m) <;> rfl, ?_⟩
  let Ψ : f.StackAtom g → (f.relabel α β).StackAtom (g.relabel β γ) :=
    Sum.map α.circle (Sum.map β.circle (Sum.map γ.circle (Prod.map e.symm id)))
  have hΨ : Function.Injective Ψ := α.circle.injective.sumMap (β.circle.injective.sumMap
    (γ.circle.injective.sumMap (e.symm.injective.prodMap Function.injective_id)))
  have hp : stackPieces (f.relabel α β) (g.relabel β γ) =
      (stackPieces f g).map (ComponentData.map Ψ) := by
    show (f.regions.map _).map _ + (g.regions.map _).map _ =
      (_ + _ : Multiset (ComponentData _)).map _
    refine Eq.trans ?_ (Multiset.map_add _ _ _).symm
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm <;>
      refine map_map_eq ?_ <;> rintro (x | x | ⟨x, i⟩) <;> rfl
  have key : ∀ Q : ComponentData (f.StackAtom g),
      ((Q.map Ψ).comap (outerAtom (f.relabel α β) (g.relabel β γ))).map (renameSeams e) =
        (Q.comap (outerAtom f g)).map (Sum.map α.circle (Sum.map γ.circle id)) := by
    intro Q
    ext1
    · ext a
      simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
        rcases x with x | x | ⟨z, i⟩ <;> rcases y with y | y | y | ⟨y, j⟩ <;>
          simp [outerAtom, Ψ] at hxy
        · exact ⟨inl y, hy, by subst hxy; rfl⟩
        · exact ⟨inr (inl y), hy, by subst hxy; rfl⟩
        · exact ⟨inr (inr (y, j)), hy, by
            obtain ⟨rfl, rfl⟩ := hxy; simp [renameSeams]⟩
      · rintro ⟨x, hx, rfl⟩
        rcases x with x | x | ⟨z, i⟩
        · exact ⟨inl (α.circle x), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inl (γ.circle x)), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inr (e.symm z, i)), ⟨_, hx, rfl⟩, by simp [renameSeams]⟩
    all_goals rfl
  show (stackedRegions _ _).map _ = (stackedRegions f g).map _
  simp only [stackedRegions, hp, amalgamate_map hΨ]
  exact (congrArg (Multiset.map _) (map_map_congr fun Q => rfl)).trans
    ((map_map_congr fun Q => key Q).trans (map_map_congr fun Q => rfl).symm)

/-- The empty diagram beside a surface changes only names. -/
theorem isHomeomorphic_sideBySide_empty (g : DisorientedSurface T U) :
    ((g.sideBySide (DisorientedSurface.refl DisorientedSmoothing.empty)).relabel
      (Relabelling.sumEmpty T) (Relabelling.sumEmpty U)).IsHomeomorphic g := by
  classical
  refine ⟨Equiv.sumEmpty g.Seam Empty, by rintro (m | m) <;> rfl, ?_⟩
  show ((g.regions.map _ + (DisorientedSurface.refl DisorientedSmoothing.empty).regions.map
    _).map _).map _ = g.regions
  have h0 : (DisorientedSurface.refl DisorientedSmoothing.empty).regions = 0 := by
    simp [DisorientedSurface.refl, productRegions]
    rfl
  refine (congrArg (Multiset.map _) (congrArg (Multiset.map _)
    ((congrArg₂ (· + ·) rfl (congrArg (Multiset.map _) h0)).trans (add_zero _)))).trans ?_
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
    ((Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)))
  exact ((ComponentData.map_map _ _ _).trans (ComponentData.map_map _ _ _)).trans
    ((congrArg (fun k => ComponentData.map k p) (funext fun x => by
      rcases x with x | x | x <;> rfl)).trans (ComponentData.map_id p))

/-- A picture glued above a surface moves below it. -/
theorem isHomeomorphic_insertPicture_stack (g : DisorientedSurface T U)
    (Q : DisorientedSurface M DisorientedSmoothing.empty) :
    ((insertPicture T Q).stack g).IsHomeomorphic
      ((g.sideBySide (DisorientedSurface.refl M)).stack (insertPicture U Q)) :=
  (((isHomeomorphic_refl _).stack (isHomeomorphic_sideBySide_empty g).symm).trans
    ((isHomeomorphic_relabel_stack_relabel _ _ _ _ _).trans
      (((isHomeomorphic_sideBySide_stack _ _ _ _).trans
        ((isHomeomorphic_refl_stack g).sideBySide
            (isHomeomorphic_stack_refl Q))).relabel _ _))).trans
    ((isHomeomorphic_stack_relabel _ _ _).trans
      (((isHomeomorphic_sideBySide_stack _ _ _ _).trans
        ((isHomeomorphic_stack_refl g).sideBySide (isHomeomorphic_refl_stack Q))).relabel _ _)).symm

end Canon.ClarkMorrisonWalker.DisorientedSurface

end
