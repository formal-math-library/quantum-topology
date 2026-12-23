import Canon.Lemmas.StableMappingClass.RationalLoop.Cone
import Canon.Lemmas.StableMappingClass.RationalLoop.RankBound
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reduced path objects and chains of degree zero

The reduced path object of a simplicial rational vector space has no homology, also after
tensoring with any other; a chain of degree zero with zero class is a boundary.

## Main definitions

* `StableMappingClass.RationalLoop.zeroClass`: the class of a chain of degree zero.

## Main results

* `StableMappingClass.RationalLoop.homol_redPath_tensor_eq_zero`: the vanishing.
* `StableMappingClass.RationalLoop.exists_eq_boundary`: zero class means boundary.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable (M : SMod)

/-- Successive operators act by their composite. -/
theorem map_hom_map (M : SMod) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : M.obj (op c)) : (M.map f.op).hom ((M.map g.op).hom x) = (M.map (f ≫ g).op).hom x :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_comp g.op f.op)) x).symm

/-- An operator of the simplex category that is the identity acts as the identity. -/
theorem map_hom_eq_self (M : SMod) {a : SimplexCategory} {f : a ⟶ a} (h : f = 𝟙 a)
    (x : M.obj (op a)) : (M.map f.op).hom x = x := by
  subst h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_id _)) x

/-- A face of a cone and the collapse of its first edge, evaluated at an old vertex. -/
theorem cone_succAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 2)) :
    Fin.predAbove 0 (i.succ.succAbove j).succ =
      Fin.cases 0 (fun t => (i.succAbove t).succ) (Fin.predAbove 0 j.succ) := by
  rw [Fin.predAbove_zero_succ, Fin.predAbove_zero_succ]
  induction j using Fin.cases <;> simp

/-- A degeneracy of a cone and the collapse of its first edge, evaluated at an old vertex. -/
theorem cone_predAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 3)) :
    Fin.predAbove 0 (i.succ.predAbove j).succ =
      Fin.cases 0 (fun t => (i.predAbove t).succ) (Fin.predAbove 0 j.succ) := by
  rw [Fin.predAbove_zero_succ, Fin.predAbove_zero_succ]
  induction j using Fin.cases <;> simp

/-- The reduced path object is contractible. -/
def redPathHomotopy : SimplicialObject.Homotopy (0 : redPath M ⟶ redPath M) (𝟙 (redPath M)) := by
  let A : SimplicialObject.Augmented (ModuleCat.{0} ℚ) :=
    { left := redPath M
      right := ModuleCat.of ℚ PUnit
      hom := 0 }
  have hpt : ∀ (T : ModuleCat.{0} ℚ) (u v : T ⟶ A.right), u = v := fun T u v => by
    ext x
  let ed : SimplicialObject.Augmented.ExtraDegeneracy A :=
    { s' := 0
      s := fun n => ModuleCat.ofHom ((M.σ 0).hom.restrict (p :=
          LinearMap.ker ((pathStart M).app (op ⦋n⦌)).hom)
        (q := LinearMap.ker ((pathStart M).app (op ⦋n + 1⦌)).hom) fun x hx => by
          simp only at hx ⊢
          refine Eq.trans ?_ hx
          have h : (SimplexCategory.σ 0).op ≫ (coneVertex.app ⦋n + 1⦌).op =
              (coneVertex.app ⦋n⦌).op := by
            apply Quiver.Hom.unop_inj
            ext i : 3
            rfl
          exact LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom ((M.map_comp _ _).symm.trans (congrArg M.map h))) x)
      s'_comp_ε := hpt _ _ _
      s₀_comp_δ₁ := by
        show _ = (0 : _ ⟶ A.right) ≫ 0
        rw [Limits.comp_zero]
        ext x
        refine Subtype.ext ?_
        show (M.map (coneShift.map (SimplexCategory.δ 1)).op).hom
          ((M.map (SimplexCategory.σ 0).op).hom x.1) = 0
        have hx : (M.map (coneVertex.app ⦋0⦌).op).hom x.1 = 0 := x.2
        have h : coneShift.map (SimplexCategory.δ (1 : Fin 2)) ≫ SimplexCategory.σ 0 =
            SimplexCategory.σ 0 ≫ coneVertex.app ⦋0⦌ := by
          ext i : 3
          fin_cases i <;> rfl
        refine (map_hom_map M _ _ x.1).trans ?_
        refine Eq.trans (congrArg (fun t => (M.map t.op).hom x.1) h) ?_
        refine (map_hom_map M _ _ x.1).symm.trans ?_
        rw [hx, map_zero]
      s_comp_δ₀ := fun n => by
        ext x
        refine Subtype.ext ?_
        show (M.map (coneShift.map (SimplexCategory.δ 0)).op).hom
          ((M.map (SimplexCategory.σ 0).op).hom x.1) = x.1
        refine (map_hom_map M _ _ x.1).trans (map_hom_eq_self M ?_ x.1)
        ext i : 3
        induction i using Fin.cases <;> rfl
      s_comp_δ := fun n i => by
        ext x
        refine Subtype.ext ?_
        show (M.map (coneShift.map (SimplexCategory.δ i.succ)).op).hom
          ((M.map (SimplexCategory.σ 0).op).hom x.1) =
          (M.map (SimplexCategory.σ 0).op).hom
            ((M.map (coneShift.map (SimplexCategory.δ i)).op).hom x.1)
        refine (map_hom_map M _ _ x.1).trans (Eq.trans ?_ (map_hom_map M _ _ x.1).symm)
        congr 4
        ext j : 3
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          exact cone_succAbove i j
      s_comp_σ := fun n i => by
        ext x
        refine Subtype.ext ?_
        show (M.map (coneShift.map (SimplexCategory.σ i.succ)).op).hom
          ((M.map (SimplexCategory.σ 0).op).hom x.1) =
          (M.map (SimplexCategory.σ 0).op).hom
            ((M.map (coneShift.map (SimplexCategory.σ i)).op).hom x.1)
        refine (map_hom_map M _ _ x.1).trans (Eq.trans ?_ (map_hom_map M _ _ x.1).symm)
        congr 4
        ext j : 3
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          exact cone_predAbove i j }
  have e : A.hom ≫ ed.section_ = 0 := Limits.zero_comp
  exact e ▸ ed.homotopy

/-- A tensor product with the reduced path object has no homology. -/
theorem homol_redPath_tensor_eq_zero (T : SMod) (n : ℕ) (x : homol (redPath M ⊗ T) n) : x = 0 := by
  have h := LinearMap.congr_fun
    (homolMap_eq_of_homotopy (homotopyTensor (redPathHomotopy M) (𝟙 T)) n) x
  have h0 : ((0 : redPath M ⟶ redPath M) ⊗ₘ 𝟙 T) = 0 := by
    refine NatTrans.ext (funext fun k => ?_)
    exact (tensorHom_id _ _).trans MonoidalPreadditive.zero_whiskerRight
  rw [h0, homolMap_zero, id_tensorHom_id, homolMap_id] at h
  exact h.symm

/-- The reduced path object has no homology. -/
theorem homol_redPath_eq_zero (n : ℕ) (x : homol (redPath M) n) : x = 0 := by
  simpa [homolMap_id, homolMap_zero] using
    (LinearMap.congr_fun (homolMap_eq_of_homotopy (redPathHomotopy M) n) x).symm

variable {M}

/-- The homology class of a chain in degree zero. -/
def zeroClass : M.obj (op ⦋0⦌) →ₗ[ℚ] homol M 0 :=
  ((chains M).homologyπ 0).hom ∘ₗ ((chains M).liftCycles (𝟙 ((chains M).X 0)) 0
    (by simp) (by simp)).hom

/-- A chain of degree zero with zero class is a boundary. -/
theorem exists_eq_boundary (v : M.obj (op ⦋0⦌)) (h : zeroClass v = 0) :
    ∃ w, ((chains M).d 1 0).hom w = v := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ ((chains M).toCycles_comp_homologyπ 1 0))
      ((chains M).homologyIsCokernel 1 0 (by simp))) _ h
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, ?_⟩
  have := congrArg ((chains M).iCycles 0).hom hw
  simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.toCycles_i] at this
  refine this.trans ?_
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chains M).liftCycles_i (𝟙 ((chains M).X 0)) 0 (by simp) (by simp))) v
  exact e

end StableMappingClass.RationalLoop
