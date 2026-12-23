import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.SatakeTheory.PowerFamily.Sections

/-!
# Objects and edges of sections of a family of functors

Functors from `L` to the sections of `p` are the objects, and their natural transformations the
edges, of the sections of the family of functors.

## Main results

* `SatakeTheory.exists_functorAt_eq`, `SatakeTheory.functorAt_ext`
* `SatakeTheory.exists_edge_functorAt`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory

variable {X S Z K L T : SSet.{u}} {p : X ⟶ S} {g : K ⊗ Z ⟶ S}

/-- A map out of the product with the point. -/
theorem whiskerLeft_yonedaEquiv_symm_comp (Φ : L ⊗ T ⟶ X) (y : T _⦋0⦌) :
    L ◁ SSet.yonedaEquiv.symm y ≫ Φ = fst L Δ[0] ≫ lift (𝟙 L) (SSet.const y) ≫ Φ := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

variable [Quasicategory S] (hp : IsCoCartesianFibration p)

/-- The functor from `L` of an object of the sections of the family of functors. -/
abbrev functorAt (y : (coCartesianSections (powerProj p L) g : SSet.{u}) _⦋0⦌) :
    L ⟶ coCartesianSections p g :=
  lift (𝟙 L) (SSet.const y) ≫ evalSections L g hp

/-- Its value at an object. -/
theorem functorAt_app (y : (coCartesianSections (powerProj p L) g : SSet.{u}) _⦋0⦌) (l : L _⦋0⦌) :
    (functorAt hp y).app _ l = (sectionsAtObject g hp l).app _ y := by
  have h₁ := const_app_zero y l
  have h₂ := const_app_zero l y
  exact congrArg ((evalSections L g hp).app _) (Prod.ext h₂.symm h₁)

/-- Objects are determined by their functors. -/
theorem functorAt_ext {y y' : (coCartesianSections (powerProj p L) g : SSet.{u}) _⦋0⦌}
    (h : functorAt hp y = functorAt hp y')
    (h' : (coCartesianSectionsProj (powerProj p L) g).app _ y =
      (coCartesianSectionsProj (powerProj p L) g).app _ y') : y = y' := by
  refine SSet.yonedaEquiv.symm.injective (evalSections_hom_ext hp ?_ ?_)
  · rw [whiskerLeft_yonedaEquiv_symm_comp, whiskerLeft_yonedaEquiv_symm_comp]
    exact congrArg (fst L Δ[0] ≫ ·) h
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h']

/-- **Functors from `L` to the sections** over one parameter are objects. -/
theorem exists_functorAt_eq (F : L ⟶ coCartesianSections p g) (m : Z _⦋0⦌)
    (hF : F ≫ coCartesianSectionsProj p g = SSet.const m) :
    ∃ y, functorAt hp y = F ∧ (coCartesianSectionsProj (powerProj p L) g).app _ y = m := by
  obtain ⟨h, hh, hc⟩ := exists_evalSections_eq hp (fst L Δ[0] ≫ F) (SSet.yonedaEquiv.symm m) (by
    rw [Category.assoc, hF, SSet.comp_const, SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  refine ⟨SSet.yonedaEquiv h, ?_, ?_⟩
  · rw [← Equiv.symm_apply_apply SSet.yonedaEquiv h, whiskerLeft_yonedaEquiv_symm_comp] at hh
    simpa using lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L) ≫= hh
  · rw [← SSet.yonedaEquiv_comp, hc, Equiv.apply_symm_apply]

/-- **Natural transformations of functors from `L`** to the sections over an edge of parameters are
edges. -/
theorem exists_edge_functorAt {y z : (coCartesianSections (powerProj p L) g : SSet.{u}) _⦋0⦌}
    (H : L ⊗ Δ[1] ⟶ coCartesianSections p g) (c : Δ[1] ⟶ Z)
    (hH : H ≫ coCartesianSectionsProj p g = snd _ _ ≫ c) (h₀ : ι₀ ≫ H = functorAt hp y)
    (h₁ : ι₁ ≫ H = functorAt hp z)
    (c₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (coCartesianSectionsProj (powerProj p L) g).app _ y)
    (c₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) =
      (coCartesianSectionsProj (powerProj p L) g).app _ z) :
    ∃ e : Edge y z,
      (coCartesianSectionsProj (powerProj p L) g).app _ e.edge = SSet.yonedaEquiv c ∧
      ∀ l : L _⦋0⦌, (sectionsAtObject g hp l).app _ e.edge =
        SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ H) := by
  obtain ⟨h, hh, hc⟩ := exists_evalSections_eq hp H c hH
  have hend : ∀ (i : Fin 2) x, c.app _ (stdSimplex.obj₀Equiv.symm i) =
      (coCartesianSectionsProj (powerProj p L) g).app _ x →
      lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = functorAt hp x →
      h.app _ (stdSimplex.obj₀Equiv.symm i) = x := by
    intro i x hx hx'
    refine functorAt_ext hp ?_ (Eq.trans ?_ hx)
    · rw [← hx', ← hh, functorAt, ← SSet.const_comp, lift_whiskerLeft_assoc]
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc _) _
  refine ⟨Edge.mk (SSet.yonedaEquiv h)
    ((yonedaEquiv_symm_app_zero _).symm.trans ((congrArg (fun k : Δ[1] ⟶ _ => k.app _ _)
      (Equiv.symm_apply_apply _ h)).trans (hend 0 y c₀ h₀)))
    ((yonedaEquiv_symm_app_one _).symm.trans ((congrArg (fun k : Δ[1] ⟶ _ => k.app _ _)
      (Equiv.symm_apply_apply _ h)).trans (hend 1 z c₁ h₁))), ?_, fun l => ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hc)
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← hh, sectionsAtObject, lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const,
      Category.id_comp, Category.comp_id]

end SatakeTheory

end
