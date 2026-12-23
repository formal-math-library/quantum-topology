import Canon.Lemmas.PDG.Derived.ModCategory
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Kernels of morphisms of p-DG modules

The kernel of a morphism of p-DG modules is a p-DG module (`PDG.Mod.ker`), as a morphism of
degree zero kills a vector exactly when it kills its components. For an idempotent `e` the kernel
of `1 - e` is the image of `e`, a direct summand (`PDG.Mod.imageProj`).
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N L : Mod A}

/-- A vector of the kernel of a morphism is a sum of homogeneous vectors of the kernel. -/
theorem mem_iSup_grading_inf_ker (f : M ⟶ N) {x : M.carrier} (hx : f.toLinearMap x = 0) :
    x ∈ ⨆ i, M.grading i ⊓ LinearMap.ker (Hom.base f) := by
  classical
  have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  have hN := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M.grading x).1
    (hM.2 ▸ Submodule.mem_top)
  refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem i ⟨hv i, ?_⟩
  rw [Finsupp.sum, map_sum] at hx
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hN.1 v.support
    (fun j => f.toLinearMap (v j)) (fun j _ => f.map_mem j _ (hv j)) hx i hi

/-- The kernel of a morphism. -/
def ker (f : M ⟶ N) : Mod A where
  carrier := LinearMap.ker f.toLinearMap
  grading i := (M.grading i).comap ((LinearMap.ker f.toLinearMap).subtype.restrictScalars k)
  d :=
    { toFun := fun x => ⟨M.d x, by rw [LinearMap.mem_ker, f.map_d, x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add M.d _ _)
      map_smul' := fun c x => Subtype.ext (map_smul M.d c _) }
  isInternal := by
    classical
    have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    let ι := (LinearMap.ker f.toLinearMap).subtype.restrictScalars k
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun i => Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext ?_)
      (Submodule.eq_top_iff'.2 fun x => ?_)
    · refine Submodule.disjoint_def.1 (hM.1 i) _ hx ?_
      have hle : (⨆ (j) (_ : j ≠ i), (M.grading j).comap ι) ≤
          (⨆ (j) (_ : j ≠ i), M.grading j).comap ι :=
        iSup₂_le fun j hj y hy => le_iSup₂ (f := fun j (_ : j ≠ i) => M.grading j) j hj hy
      exact hle hx'
    · obtain ⟨v, hv, hsum⟩ :=
        (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_grading_inf_ker f x.2)
      have hx : x = ∑ i ∈ v.support, (⟨v i, (hv i).2⟩ : LinearMap.ker f.toLinearMap) := by
        ext
        simpa [Finsupp.sum] using hsum.symm
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hv i).1
  smul_mem i j a m ha hm := M.smul_mem ha hm
  map_mem i m hm := M.map_mem i _ hm
  leibniz a m := Subtype.ext (M.leibniz a m)
  pow_eq_zero := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h : ∀ (n : ℕ) (g : Module.End k (LinearMap.ker f.toLinearMap)),
        (∀ y, (g y : M.carrier) = M.d y) → ∀ y, ((g ^ n) y : M.carrier) = (M.d ^ n) y := by
      intro n g hg
      induction n with
      | zero => intro y; rfl
      | succ n ih => intro y; rw [pow_succ', pow_succ', Module.End.mul_apply, hg, ih]; rfl
    rw [h p _ fun y => rfl, M.pow_eq_zero]
    rfl

/-- The inclusion of the kernel. -/
def kerι (f : M ⟶ N) : ker f ⟶ M where
  toLinearMap := (LinearMap.ker f.toLinearMap).subtype
  map_mem _ _ hm := hm
  map_d _ := rfl

/-- The inclusion of the kernel is injective. -/
theorem kerι_injective (f : M ⟶ N) : Function.Injective (kerι f).toLinearMap :=
  Subtype.val_injective

/-- The image of the inclusion of the kernel is the kernel. -/
theorem exists_kerι_eq_iff (f : M ⟶ N) (m : M.carrier) :
    (∃ x, (kerι f).toLinearMap x = m) ↔ f.toLinearMap m = 0 :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨m, h⟩, rfl⟩⟩

/-- A morphism killed by `f` factors through the kernel of `f`. -/
def kerLift (f : M ⟶ N) (g : L ⟶ M) (h : g ≫ f = 0) : L ⟶ ker f where
  toLinearMap := g.toLinearMap.codRestrict (LinearMap.ker f.toLinearMap) fun l =>
    congrArg (fun q : L ⟶ N => q.toLinearMap l) h
  map_mem i l hl := g.map_mem i l hl
  map_d l := Subtype.ext (g.map_d l)

/-- The factorisation through the kernel followed by the inclusion. -/
@[simp]
theorem kerLift_ι (f : M ⟶ N) (g : L ⟶ M) (h : g ≫ f = 0) : kerLift f g h ≫ kerι f = g :=
  rfl

variable (e : M ⟶ M) (he : e ≫ e = e)

/-- The projection onto the image of an idempotent, as the kernel of its complement. -/
def imageProj : M ⟶ ker (𝟙 M - e) :=
  kerLift _ e (by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self])

/-- The projection onto the image of an idempotent followed by the inclusion. -/
@[simp]
theorem imageProj_ι : imageProj e he ≫ kerι (𝟙 M - e) = e :=
  rfl

/-- The inclusion of the image of an idempotent followed by the projection. -/
@[simp]
theorem ι_imageProj : kerι (𝟙 M - e) ≫ imageProj e he = 𝟙 _ := by
  refine hom_ext fun x => Subtype.ext ?_
  exact (sub_eq_zero.1 x.2).symm

end Mod

end PDG
