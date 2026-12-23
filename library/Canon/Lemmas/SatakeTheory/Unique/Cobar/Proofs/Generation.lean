import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.AbsoluteLimits
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Comparison

/-!
# Cobar diagrams with a limit

Let a pointed exact endofunctor of a stable infinity-category be given, and an exact functor out of
it.  The objects whose values are the limits of the diagrams of their powers form a thick
subcategory, so all objects are of this kind if those with a retraction of the unit generate.

## Main result

* `SatakeTheory.isFinalCone_powerCone_of_generation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Pretriangulated
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open Words

variable {C E : SSet.{u}} {u : C ⊗ Δ[1] ⟶ C} (hu : ι₀ ≫ u = 𝟙 C)

/-- The powers of a right exact endofunctor are right exact. -/
theorem isRightExact_act [Quasicategory C] (hM : SSet.IsRightExact (ι₁ ≫ u))
    (w : Words.{u} _⦋0⦌) : SSet.IsRightExact (lift (SSet.const w) (𝟙 C) ≫ act u hu) := by
  obtain ⟨l, hl⟩ := w
  induction l with
  | nil =>
    have e : lift (SSet.const (⟨[], hl⟩ : Words _⦋0⦌)) (𝟙 C) ≫ act u hu = 𝟙 C := by
      ext d x
      rfl
    rw [e]
    exact (isEquivalence_of_isIso (𝟙 C)).isRightExact
  | cons t l ih =>
    obtain rfl := eq_one fun h => hl (h ▸ List.mem_cons_self)
    have hl' := fun h => hl (List.mem_cons_of_mem _ h)
    have e : lift (SSet.const (⟨_, hl⟩ : Words _⦋0⦌)) (𝟙 C) ≫ act u hu =
        (lift (SSet.const (⟨l, hl'⟩ : Words _⦋0⦌)) (𝟙 C) ≫ act u hu) ≫ ι₁ ≫ u := by
      ext d x
      refine (fold_dropZeros hu _ _).trans ?_
      exact congrArg₂ (fun y t => u.app d (y, t)) (fold_dropZeros hu _ _).symm (map_endSimplex _ 1)
    rw [e]
    exact isRightExact_comp (ih hl') hM

/-- **Generation of the objects with a limit cobar diagram.** -/
theorem isFinalCone_powerCone_of_generation (hC : IsStableCategory C) (hE : IsStableCategory E)
    (hM : SSet.IsRightExact (ι₁ ≫ u)) {G : C ⟶ E} (hG : SSet.IsRightExact G)
    (𝒢 : ObjectProperty (StableHomotopy hC))
    (h𝒢 : ∀ x, 𝒢 x → ∀ n : ℤ,
      IsSplitMono ((StableHomotopy.natTrans (hC := hC) (hD := hC) u hu rfl).app (x⟦n⟧)))
    (hgen : ∀ Q : ObjectProperty (StableHomotopy hC), Q.IsTriangulated →
      Q.IsStableUnderRetracts → 𝒢 ≤ Q → ∀ x, Q x) (y : C _⦋0⦌) :
    IsFinalCone (powerCone u hu y ≫ G) (G.app _ y) := by
  have := hC.quasicategory
  have := hE.quasicategory
  let H : (nonempty.{u} : SSet.{u}) ⊗ (C ⊗ Δ[1]) ⟶ E :=
    lift (lift (fst _ _ ≫ nonempty.ι) (snd _ _ ≫ snd _ _) ≫ cap) (snd _ _ ≫ fst _ _) ≫ act u hu ≫ G
  have hH : ∀ z, (nonempty.{u} : SSet.{u}) ◁ lift (SSet.const z) (𝟙 Δ[1]) ≫ H =
      powerCone u hu z ≫ G := fun z => rfl
  rw [← hH]
  refine isFinalCone_of_generation hC hE hG H ?_ (fun w => ?_) 𝒢 (fun x hx n z hz D _ T => ?_) hgen y
  · ext d ⟨w, z⟩
    exact congrArg (fun f : Words.{u} ⟶ Words => G.app d (fold u (f.app d w.1).1 z)) ι₀_cap
  · have e : lift (SSet.const w) (𝟙 C) ≫ (nonempty.{u} : SSet.{u}) ◁ ι₁ ≫ H =
        (lift (SSet.const w.1) (𝟙 C) ≫ act u hu) ≫ G := by
      ext d z
      refine (congrArg (fun f : Words.{u} ⟶ Words => G.app d (fold u (f.app d
        ((SSet.const w : C ⟶ _).app d z).1).1 z)) ι₁_cap).trans ?_
      rfl
    rw [e]
    exact isRightExact_comp (isRightExact_act hu hM w.1) hG
  · obtain ⟨⟨r, hr⟩⟩ := (congrArg (fun X => IsSplitMono ((StableHomotopy.natTrans (hC := hC)
      (hD := hC) u hu rfl).app X)) hz).mpr (h𝒢 x hx n)
    obtain ⟨ρ, rfl⟩ := TwoCells.exists_homMk_eq r
    obtain ⟨S⟩ := (TwoCells.nonempty_compStruct_iff (MapEdge.component u hu rfl z) ρ
      (Edge.id _)).2 (hr.trans (HomotopyCategory.homMk_id _).symm)
    rw [hH, Category.assoc]
    refine isFinalCone_of_retraction hu (G ≫ T) z (SSet.yonedaEquiv.symm S.simplex) ?_ ?_
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, S.d₂]
      exact SSet.yonedaEquiv.symm_apply_apply _
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, S.d₁]
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
        (SSet.const_app_edge z (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)

end SatakeTheory

end
