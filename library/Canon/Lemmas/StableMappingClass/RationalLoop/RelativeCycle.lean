import Canon.Lemmas.StableMappingClass.RationalLoop.CocycleEval
import Mathlib.AlgebraicTopology.DoldKan.PInfty

/-!
# Relative cycles of simplicial vector spaces

A simplex with vanishing faces of a simplicial vector space without homology in its degree is the
zeroth face of a simplex whose other faces vanish. In the model of degree `n` such a simplex of
dimension `n` is determined by its value on the identity.

## Main results

* `StableMappingClass.RationalLoop.exists_cone_of_homol_eq_zero`: the filling.
* `StableMappingClass.RationalLoop.eq_of_boundary_eq_zero`: the value on the identity.
-/

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

variable {M : SMod}

/-- Without homology in degree zero every vertex is the zeroth face of an edge whose other end is
zero. -/
theorem exists_edge_eq (h : ∀ x : homol M 0, x = 0) (y : M.obj (op ⦋0⦌)) :
    ∃ w : M.obj (op ⦋1⦌), (M.δ 1).hom w = 0 ∧ (M.δ 0).hom w = y := by
  obtain ⟨z, hz⟩ := exists_eq_boundary y (h _)
  rw [d_one_zero] at hz
  let z₁ : M.obj (op ⦋1⦌) := z
  have hz' : (M.δ 0).hom z₁ - (M.δ 1).hom z₁ = y := hz
  let t : M.obj (op ⦋1⦌) := (M.σ 0).hom ((M.δ 1).hom z₁)
  have h₀ : (M.δ 0).hom t = (M.δ 1).hom z₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (M.δ_comp_σ_self' (i := (0 : Fin 1)) (j := 0) rfl)) _
  have h₁ : (M.δ 1).hom t = (M.δ 1).hom z₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (M.δ_comp_σ_succ' (i := (0 : Fin 1)) (j := 1) rfl)) _
  exact ⟨z₁ - t, by rw [map_sub, h₁, sub_self], by rw [map_sub, h₀, hz']⟩

/-- An element with vanishing faces is a cycle and, without homology, is the zeroth face of an
element whose other faces vanish. -/
theorem exists_faces_eq {n : ℕ} (h : ∀ x : homol M (n + 1), x = 0) (y : M.obj (op ⦋n + 1⦌))
    (hy : ∀ i, (M.δ i).hom y = 0) :
    ∃ w : M.obj (op ⦋n + 2⦌), (∀ i : Fin (n + 2), (M.δ i.succ).hom w = 0) ∧
      (M.δ 0).hom w = y := by
  let φ : ModuleCat.of ℚ ℚ ⟶ M.obj (op ⦋n + 1⦌) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ y)
  let P : chains M ⟶ chains M := PInfty
  have hfix : (P.f (n + 1)).hom y = y := by
    have hv : HigherFacesVanish (n + 1) φ := fun j _ => by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      show (M.δ j.succ).hom ((1 : ℚ) • y) = 0
      rw [one_smul, hy]
    have := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℚ)) hv.comp_P_eq_self
    simpa [P, φ, PInfty_f, LinearMap.toSpanSingleton_apply] using! this
  have hcyc : boundaryMap M n y = 0 := by
    rw [boundaryMap_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hy i, smul_zero]
  obtain ⟨z, hz⟩ := (classOf_eq_zero_iff ⟨y, hcyc⟩).1 (h _)
  let w : M.obj (op ⦋n + 2⦌) := (P.f (n + 2)).hom z
  have hw : ∀ i : Fin (n + 2), (M.δ i.succ).hom w = 0 := fun i => by
    have := congrArg (fun f => ModuleCat.Hom.hom f z)
      (HigherFacesVanish.of_P (X := M) (n + 2) (n + 1) i (by omega))
    simpa [P, w, PInfty_f] using! this
  refine ⟨w, hw, ?_⟩
  have hd : boundaryMap M (n + 1) w = y := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (P.comm (n + 2) (n + 1))) z).trans ((congrArg (P.f (n + 1)).hom hz).trans hfix)
  rw [boundaryMap_apply, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by rw [hw i, smul_zero], Fin.val_zero, pow_zero, one_smul,
    add_zero] at hd
  exact hd

variable {V : SMod} {n : ℕ}

/-- Without homology in its degree a simplex of a simplicial vector space with zero boundary is
the zeroth face of a simplex with vanishing positive faces. -/
theorem exists_cone_of_homol_eq_zero (h : ∀ x : homol V n, x = 0) (y : Δ[n] ⟶ underlying V)
    (hy : (∂Δ[n]).ι ≫ y = 0) : ∃ w : Δ[n + 1] ⟶ underlying V,
      (∀ i : Fin (n + 1), SSet.stdSimplex.δ i.succ ≫ w = 0) ∧ SSet.stdSimplex.δ 0 ≫ w = y := by
  have hface : ∀ {m : ℕ} (w : V.obj (op ⦋m + 1⦌)) (i : Fin (m + 2)),
      SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ (SSet.yonedaEquiv.symm w : _ ⟶ underlying V)) =
        (V.δ i).hom w := fun w i =>
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ i).trans
      (congrArg ((underlying V).δ i) (Equiv.apply_symm_apply _ _))
  obtain ⟨w, hw, hw₀⟩ : ∃ w : V.obj (op ⦋n + 1⦌), (∀ i : Fin (n + 1), (V.δ i.succ).hom w = 0) ∧
      (V.δ 0).hom w = SSet.yonedaEquiv y := by
    cases n with
    | zero =>
      obtain ⟨w, hw, hw₀⟩ := exists_edge_eq h (SSet.yonedaEquiv y)
      exact ⟨w, Fin.forall_fin_one.2 hw, hw₀⟩
    | succ n =>
      refine exists_faces_eq h _ fun i => ?_
      refine (SSet.stdSimplex.yonedaEquiv_δ_comp y i).symm.trans ?_
      rw [← SSet.boundary.ι_ι, Category.assoc, hy, comp_zero']
      rfl
  exact ⟨SSet.yonedaEquiv.symm w, fun i => SSet.yonedaEquiv.injective ((hface w _).trans (hw i)),
    SSet.yonedaEquiv.injective ((hface w _).trans hw₀)⟩

/-- Simplices of dimension `n` of the model of degree `n` with zero boundary are determined by
their values on the identity. -/
theorem eq_of_boundary_eq_zero {y y' : Δ[n] ⟶ underlying (cocycleMod n)}
    (hy : (∂Δ[n]).ι ≫ y = 0) (hy' : (∂Δ[n]).ι ≫ y' = 0)
    (h : modelCochain y (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
      modelCochain y' (SSet.stdSimplex.objEquiv.symm (𝟙 _))) : y = y' := by
  refine modelCochain_injective (funext fun s => ?_)
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  by_cases hφ : Epi φ
  · rwa [SimplexCategory.eq_id_of_epi φ]
  · have hs : SSet.stdSimplex.objEquiv.symm φ ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ :=
      fun hsurj => hφ (SimplexCategory.epi_iff_surjective.2 hsurj)
    have e : ∀ z : Δ[n] ⟶ underlying (cocycleMod n), (∂Δ[n]).ι ≫ z = 0 →
        modelCochain z (SSet.stdSimplex.objEquiv.symm φ) = 0 := fun z hz => by
      have := congrFun (congrArg modelCochain hz) ⟨_, hs⟩
      rwa [modelCochain_comp, modelCochain_zero] at this
    rw [e y hy, e y' hy']

end StableMappingClass.RationalLoop
