/-
The homology of the product of a space with a circle, over a field.
-/
import Canon.Lemmas.SingularHomology.CircleProductBound

/-!
# The Betti numbers of a product with a circle

Over a field the Mayer–Vietoris sequence of the product of a space `X` with two arcs covering the
circle splits: the dimension of the homology of `X × (ℝ / ℤ)` in degree `n + 1` is the sum of those
of `X` in the degrees `n + 1` and `n`.

## Main results

* `SingularHomology.finrank_homology_union_eq`: the count for a cover of this kind.
* `SingularHomology.finrank_homology_prod_circle`: the count for a product with the circle.
-/

open CategoryTheory AlgebraicTopology Module Set

noncomputable section

namespace SingularHomology

variable {k : Type} [Field k] (K : ModuleCat.{0} k)

/-- **The count from a split Mayer–Vietoris sequence.**  Let a space be the union of two open
sets `U` and `V` meeting in the disjoint union of two open sets `A` and `B`.  Let the inclusions
of `A` into `U` and `V` be bijective on homology, let classes of `A` and `B` that agree in `U`
agree in `V`, and let the inclusion of `A` into the space be injective on homology.  Then the
dimension of the homology of the space in degree `n + 1` is the sum of that of `A` in degree
`n + 1` and that of `B` in degree `n`. -/
theorem finrank_homology_union_eq {Y : Type} [TopologicalSpace Y]
    {U V A B Q : Set Y} (hC : IsCoverSquare Q U V univ) (hD : IsCoverSquare (∅ : Set Y) A B Q)
    (hAU : ∀ n, Function.Bijective (subspaceHomologyIncl K (hD.left_subset.trans hC.subset_left) n))
    (hAV : ∀ n,
      Function.Bijective (subspaceHomologyIncl K (hD.left_subset.trans hC.subset_right) n))
    (hUV : ∀ n a b, subspaceHomologyIncl K (hD.left_subset.trans hC.subset_left) n a =
        subspaceHomologyIncl K (hD.right_subset.trans hC.subset_left) n b →
      subspaceHomologyIncl K (hD.left_subset.trans hC.subset_right) n a =
        subspaceHomologyIncl K (hD.right_subset.trans hC.subset_right) n b)
    (n : ℕ)
    (hinj : Function.Injective (subspaceHomologyIncl K
      ((hD.left_subset.trans hC.subset_left).trans hC.left_subset) (n + 1)))
    [Module.Finite k (subspaceHomology K A (n + 1))] [Module.Finite k (subspaceHomology K B n)] :
    finrank k (subspaceHomology K (univ : Set Y) (n + 1)) =
      finrank k (subspaceHomology K A (n + 1)) + finrank k (subspaceHomology K B n) := by
  obtain ⟨hfin, hle⟩ := finite_homology_union_and_finrank_le K hC hD hAU hAV n
  refine le_antisymm hle ?_
  let iA := subspaceHomologyIncl K
    ((hD.left_subset.trans hC.subset_left).trans hC.left_subset) (n + 1)
  let iB := subspaceHomologyIncl K (hD.right_subset.trans hC.subset_left) n
  let g : subspaceHomology K B n →ₗ[k] subspaceHomology K Q n :=
    (subspaceHomologyIncl K hD.left_subset n).comp
        ((LinearEquiv.ofBijective _ (hAU n)).symm.toLinearMap.comp iB) -
      subspaceHomologyIncl K hD.right_subset n
  let f := hC.bd K n
  have hker : LinearMap.range iA ≤ LinearMap.ker f := by
    rintro _ ⟨a, rfl⟩
    refine LinearMap.mem_ker.2 ((hC.bd_eq_zero_iff K n _).2
      ⟨subspaceHomologyIncl K (hD.left_subset.trans hC.subset_left) (n + 1) a, 0, ?_⟩)
    rw [map_zero, sub_zero, subspaceHomologyIncl_incl]
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      sub_eq_zero] at hb
    obtain ⟨q, -, rfl⟩ := (hD.incl_eq_incl_iff K n _ b).1 hb
    have hq := subsingleton_subspaceHomology_empty K (Y := Y) n
    rw [Subsingleton.elim q 0, map_zero]
  have hrange : LinearMap.range g ≤ LinearMap.range f := by
    rintro _ ⟨b, rfl⟩
    have ha : subspaceHomologyIncl K (hD.left_subset.trans hC.subset_left) n
        ((LinearEquiv.ofBijective _ (hAU n)).symm (iB b)) = iB b := by
      conv_rhs => rw [← (LinearEquiv.ofBijective _ (hAU n)).apply_symm_apply (iB b)]
      rfl
    refine (hC.exists_bd_eq_iff K n _).2 ⟨?_, ?_⟩ <;>
      simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
        subspaceHomologyIncl_incl, sub_eq_zero]
    · exact ha
    · exact hUV n _ b ha
  have h1 := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono hker)
  have h2 := (LinearMap.finrank_range_of_inj hg).symm.trans_le (Submodule.finrank_mono hrange)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  omega

variable (X : Type) [TopologicalSpace X]

/-- **The Betti numbers of a product with the circle.**  The dimension of the homology of
`X × (ℝ / ℤ)` in degree `n + 1` is the sum of those of `X` in the degrees `n + 1` and `n`. -/
theorem finrank_homology_prod_circle (n : ℕ)
    [Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj (TopCat.of X))]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj K).obj (TopCat.of X))] :
    finrank k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj
          (TopCat.of (X × UnitAddCircle))) =
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj
            (TopCat.of X)) +
          finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj K).obj
            (TopCat.of X)) := by
  let c : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  let W : Set ℝ → Set (X × UnitAddCircle) := fun s => (univ : Set X) ×ˢ (c '' s)
  obtain ⟨hC, hD⟩ : _ ∧ _ := isCoverSquare_arcs X
  have i₀ := contractibleSpace_image_Ioo (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)
  have i₁ := contractibleSpace_image_Ioo (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)
  have i₂ := contractibleSpace_image_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2) (by norm_num)
    (by norm_num)
  have i₃ := contractibleSpace_image_Ioo (a := (-(1 / 2) : ℝ)) (b := 0) (by norm_num) (by norm_num)
  let p : ∀ (s : Set (X × UnitAddCircle)) (m : ℕ), subspaceHomology K s m →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{0} k) m).obj K).obj (TopCat.of X) := fun s m =>
    (((singularHomologyFunctor (ModuleCat.{0} k) m).obj K).map (TopCat.ofHom
      (⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(s, X)))).hom
  have hp : ∀ {s t : Set (X × UnitAddCircle)} (h : s ⊆ t) (m : ℕ) (z : subspaceHomology K s m),
      p t m (subspaceHomologyIncl K h m z) = p s m z := fun {s t} h m z => by
    have e : subspaceInclusion h ≫ TopCat.ofHom
        (⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(t, X)) =
        TopCat.ofHom (⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(s, X)) :=
      rfl
    have h1 := congrArg (fun φ => (((singularHomologyFunctor (ModuleCat.{0} k) m).obj K).map φ).hom
      z) e
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1
  let eA := LinearEquiv.ofBijective _
    (bijective_map_fst_of_contractibleSpace K X (c '' Ioo (0 : ℝ) (1 / 2)) (n + 1))
  let eB := LinearEquiv.ofBijective _
    (bijective_map_fst_of_contractibleSpace K X (c '' Ioo (-(1 / 2) : ℝ) 0) n)
  have : Module.Finite k (subspaceHomology K (W (Ioo 0 (1 / 2))) (n + 1)) :=
    Module.Finite.equiv eA.symm
  have : Module.Finite k (subspaceHomology K (W (Ioo (-(1 / 2)) 0)) n) :=
    Module.Finite.equiv eB.symm
  have heq := finrank_homology_union_eq K hC hD
    (fun m => bijective_subspaceHomologyIncl_univ_prod K X
      (J := c '' Ioo (0 : ℝ) (1 / 2)) (I := c '' Ioo (0 : ℝ) 1)
      (image_mono (Ioo_subset_Ioo le_rfl (by norm_num))) m)
    (fun m => bijective_subspaceHomologyIncl_univ_prod K X
      (J := c '' Ioo (0 : ℝ) (1 / 2)) (I := c '' Ioo (-(1 / 2) : ℝ) (1 / 2))
      (image_mono (Ioo_subset_Ioo (by norm_num) le_rfl)) m)
    (fun m a b h => (bijective_map_fst_of_contractibleSpace K X
        (c '' Ioo (-(1 / 2) : ℝ) (1 / 2)) m).1 <| by
      have h' := congrArg (p (W (Ioo 0 1)) m) h
      rw [hp, hp] at h'
      exact (hp _ m a).trans (h'.trans (hp _ m b).symm)) n
    (fun z z' h => (bijective_map_fst_of_contractibleSpace K X
        (c '' Ioo (0 : ℝ) (1 / 2)) (n + 1)).1 <|
      (hp _ (n + 1) z).symm.trans ((congrArg (p univ (n + 1)) h).trans (hp _ (n + 1) z')))
  rw [← (univHomologyEquiv K (n + 1)).finrank_eq]
  exact heq.trans (congrArg₂ (· + ·) eA.finrank_eq eB.finrank_eq)

end SingularHomology
