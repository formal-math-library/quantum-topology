import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Representations

/-!
# Characters of the grading group

A character is a representation on the trivial endomorphism of the unit.  When it is not trivial
its half-braiding is not the one that moves steps, so the endomorphisms of the unit of graded
2-vector spaces are not all the central endomorphisms.

## Main definitions

* `ShortProofs.GradedPaths.characterAction`: the representation of a character.

## Main results

* `ShortProofs.GradedPaths.not_isEquivalence_lift_unitCentral`: with a non-trivial character
  the endomorphisms of the unit are not all the central ones.
* `ShortProofs.GradedPaths.not_full_forget`: nor is the forgetful functor of representations full.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k G : Type} [Field k] [Group G] (χ : G →* kˣ)

/-- A character, as a representation on the trivial endomorphism of the unit. -/
def characterAction : Action (UnitEnd k G) G where
  V := MonoidalCategoryStruct.tensorUnit (UnitEnd k G)
  ρ :=
    { toFun := fun g => (χ g : k) • 𝟙 _
      map_one' := by simp
      map_mul' := fun g h => by
        change _ = ((χ h : k) • 𝟙 _) ≫ ((χ g : k) • 𝟙 _)
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
        simp }

omit χ in
theorem mat_id_nil :
    mat (𝟙 (𝟙 (unitSpace k G))) (([], []) : Path G) ([], []) = 1 :=
  (mat_id _ _ _).trans (if_pos ⟨rfl, mem_id.2 ⟨mem_unit_pts.2 rfl, rfl⟩⟩)

/-- With a non-trivial character the endomorphisms of the unit, passing by moving steps, are not
all central endomorphisms. -/
theorem not_isEquivalence_lift_unitCentral (hχ : χ ≠ 1) :
    ¬ (unitCentral k G).lift.IsEquivalence := fun _ => hχ <| by
  obtain ⟨e, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := (unitCentral k G).lift)
    ((repCentral k G).lift.obj (characterAction χ))
  let z : unitSpace k G ⟶ unitSpace k G := e
  let α : 𝟙 (unitSpace k G) ⟶ z := i.inv.app 0
  let β : z ⟶ 𝟙 (unitSpace k G) := i.hom.app 0
  have hαβ : α ≫ β = 𝟙 _ :=
    congrArg (fun t => LinearGrayCat.CentralEnd.Hom.app t 0) i.inv_hom_id
  obtain ⟨v, hv⟩ : ∃ v, mat α ([], []) v ≠ 0 := by
    by_contra! h
    have h1 := congrArg (fun t => mat t (([], []) : Path G) ([], [])) hαβ
    simp only [mat_comp, h, zero_mul, Finset.sum_const_zero] at h1
    exact zero_ne_one (h1.trans mat_id_nil)
  obtain ⟨hq, hr, -, -⟩ := mat_supp α hv
  refine MonoidHom.ext fun g => Units.ext ?_
  let P : Space k G := pointSpace g⁻¹
  have hp := mem_pointSpace (k := k) g⁻¹
  have hcomm : (LinearTwoCat.castEnd (B := twoCat k G) (unit_tensor P)).map
        ((rightSpread P).cell α) ≫ degreePass (fun _ => 𝟙 z) P =
      degreePass (repValue (characterAction χ)) P ≫
        (LinearTwoCat.castEnd (B := twoCat k G) (tensor_unit P)).map ((leftSpread P).cell α) := by
    refine Eq.trans ?_ (LinearGrayCat.CentralEnd.Hom.comm i.inv (i := 0) (j := 0) P)
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) degreeCell_id).trans (Category.comp_id _))
  have hpass := ((map_comp_degreePass α (fun _ => 𝟙 z) P).symm.trans hcomm).trans
    (degreePass_comp_map (repValue (characterAction χ)) α P)
  have h := ((mat_degreePass _ hp hp hq hr).trans (if_pos rfl)).symm.trans
    ((congrArg (fun t => mat t (pushR (point₁ g⁻¹) ([], [])) (pushL (point₁ g⁻¹) v)) hpass).trans
      ((mat_degreePass _ hp hp hq hr).trans (if_pos rfl)))
  rw [Category.comp_id, deg_point₁] at h
  have hs : repValue (characterAction χ) g⁻¹ ≫ α = (χ g : k) • α :=
    (congrArg (fun a => ((χ a : k) • 𝟙 (𝟙 (unitSpace k G))) ≫ α) (inv_inv g)).trans
      ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp α)))
  have h2 : mat α ([], []) v = (χ g : k) * mat α ([], []) v :=
    h.trans ((congrArg (fun t => mat t ([], []) v) hs).trans (mat_smul _ α _ _))
  exact mul_right_cancel₀ hv (h2.symm.trans (one_mul _).symm)

/-- With a non-trivial character the forgetful functor of representations is not full. -/
theorem not_full_forget (hχ : χ ≠ 1) : ¬ (Action.forget (UnitEnd k G) G).Full := fun _ => hχ <| by
  obtain ⟨f, hf⟩ := (Action.forget (UnitEnd k G) G).map_surjective
    (X := characterAction χ) (Y := ⟨(characterAction χ).V, 1⟩) (𝟙 _)
  refine MonoidHom.ext fun g => Units.ext ?_
  have h : ((χ g : k) • 𝟙 (characterAction χ).V) ≫ f.hom = f.hom ≫ 𝟙 _ := f.comm g
  rw [show f.hom = 𝟙 (characterAction χ).V from hf, Category.comp_id, Category.comp_id] at h
  have h' := congrArg (fun t => mat (X := unitSpace k G) (Y := unitSpace k G) t
    (([], []) : Path G) ([], [])) h
  change (χ g : k) * _ = _ at h'
  have h1 : mat (X := unitSpace k G) (Y := unitSpace k G) (𝟙 (characterAction χ).V)
      (([], []) : Path G) ([], []) = 1 := mat_id_nil
  rw [h1, mul_one] at h'
  exact h'

end ShortProofs.GradedPaths

end
