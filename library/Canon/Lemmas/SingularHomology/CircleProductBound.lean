/-
An upper bound for the homology of the product of a space with a circle.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The homology of a product with a circle is bounded by that of the space

Let `X × (ℝ / ℤ)` be covered by the products of `X` with two arcs, whose intersection is the
product of `X` with two disjoint arcs.  The Mayer–Vietoris sequence of this cover bounds the
dimension of the homology of degree `n + 1` of the product, over a field, by the sum of the
dimensions of the homology of `X` in the degrees `n + 1` and `n`.

## Main results

* `SingularHomology.finite_homology_union_and_finrank_le`: the bound for a cover by two open
  sets whose intersection is a disjoint union of two pieces, each carrying the homology of the
  two sets.
* `SingularHomology.finite_homology_prod_circle_and_finrank_le`: the bound for a product with
  the circle.
-/

open CategoryTheory AlgebraicTopology Module Set

noncomputable section

namespace SingularHomology

section Ring

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The empty set has no homology. -/
theorem subsingleton_subspaceHomology_empty {Y : Type} [TopologicalSpace Y] (n : ℕ) :
    Subsingleton (subspaceHomology M (∅ : Set Y) n) := by
  have : IsEmpty ((∅ : Set Y) : Type) := isEmpty_coe_sort.2 rfl
  rcases n with _ | m
  · exact (singularHomologyZeroLinearEquivOfTotallyDisconnected M _).toEquiv.subsingleton
  · exact subsingleton_singularHomology_of_totallyDisconnectedSpace M (Nat.succ_ne_zero m) _

/-- A class of a union of two disjoint open sets is a difference of classes of the two sets. -/
theorem exists_incl_sub_incl_eq_of_disjoint {Y : Type} [TopologicalSpace Y] {A B Q : Set Y}
    (hD : IsCoverSquare (∅ : Set Y) A B Q) (n : ℕ) (z : subspaceHomology M Q n) :
    ∃ (a : subspaceHomology M A n) (b : subspaceHomology M B n),
      subspaceHomologyIncl M hD.left_subset n a - subspaceHomologyIncl M hD.right_subset n b =
        z := by
  cases n with
  | zero => exact hD.exists_incl_sub_incl_eq M z
  | succ m =>
    have := subsingleton_subspaceHomology_empty M (Y := Y) m
    exact (hD.bd_eq_zero_iff M m z).1 (Subsingleton.elim _ _)

/-- The products of a space with the arcs `(0, 1)` and `(-1/2, 1/2)` of the circle cover its product
with the circle and meet in the two disjoint products with `(0, 1/2)` and `(-1/2, 0)`. -/
theorem isCoverSquare_arcs (X : Type) [TopologicalSpace X] :
    let W : Set ℝ → Set (X × UnitAddCircle) :=
      fun s => (univ : Set X) ×ˢ ((fun t : ℝ => (t : UnitAddCircle)) '' s)
    IsCoverSquare (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 1))
        (W (Ioo (-(1 / 2)) (1 / 2))) univ ∧
      IsCoverSquare (∅ : Set (X × UnitAddCircle)) (W (Ioo 0 (1 / 2)))
        (W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) := by
  let c : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  intro W
  have hW : ∀ a b : ℝ, IsOpen (W (Ioo a b)) := fun a b =>
    isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hc : ∀ {s t : ℝ}, c s = c t ↔ ∃ m : ℤ, (m : ℝ) = s - t := by
    intro s t
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul, eq_comm]
  have hcap : W (Ioo 0 1) ∩ W (Ioo (-(1 / 2)) (1 / 2)) =
      W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0) := by
    ext ⟨x, q⟩
    simp only [W, mem_inter_iff, mem_union, mem_prod, mem_univ, true_and, mem_image, mem_Ioo]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact Or.inr ⟨t, ⟨ht.1, h⟩, hts⟩
      · obtain ⟨m, hm⟩ := hc.1 hts
        subst h
        have h1 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
        have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
        omega
      · exact Or.inl ⟨t, ⟨h, ht.2⟩, hts⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨⟨t, ⟨ht.1, by linarith⟩, rfl⟩, t, ⟨by linarith, ht.2⟩, rfl⟩
      · exact ⟨⟨t + 1, ⟨by linarith, by linarith⟩, hc.2 ⟨1, by simp⟩⟩,
          t, ⟨ht.1, by linarith⟩, rfl⟩
  have hcup : W (Ioo 0 1) ∪ W (Ioo (-(1 / 2)) (1 / 2)) = univ := by
    refine eq_univ_iff_forall.2 fun ⟨x, q⟩ => ?_
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, c t = q := by
      obtain ⟨⟨t, ht⟩, rfl⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective q
      exact ⟨t, by simpa using ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inr ⟨mem_univ _, t, ⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inl ⟨mem_univ _, t, ⟨h, ht.2⟩, rfl⟩
  have hdisj : W (Ioo 0 (1 / 2)) ∩ W (Ioo (-(1 / 2)) 0) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨x, q⟩ ⟨⟨-, s, hs, rfl⟩, -, t, ht, hts⟩
    obtain ⟨m, hm⟩ := hc.1 hts
    have h1 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith [ht.2, hs.1])
    have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [ht.1, hs.2])
    omega
  exact ⟨⟨hW _ _, hW _ _, hcap, hcup⟩, hW _ _, hW _ _, hdisj, rfl⟩

/-- An arc of the circle of length at most one is contractible. -/
theorem contractibleSpace_image_Ioo {a b : ℝ} (hab : a < b) (hb : b ≤ a + 1) :
    ContractibleSpace ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo a b) := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  exact ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).homeomorphOfImageSubsetSource
    (Ioo_subset_Ioo le_rfl hb) rfl).symm.contractibleSpace

variable (X : Type) [TopologicalSpace X]

/-- The homology of the product of a space with a contractible subset of a space is that of the
space, through the projection. -/
theorem bijective_map_fst_of_contractibleSpace {Z : Type} [TopologicalSpace Z] (J : Set Z)
    [ContractibleSpace J] (n : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom (⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩ :
        C(((univ : Set X) ×ˢ J : Set (X × Z)), X)))).hom := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit J
  let h : ContinuousMap.HomotopyEquiv (((univ : Set X) ×ˢ J : Set (X × Z))) X :=
    ((Homeomorph.Set.prod (univ : Set X) J).toHomotopyEquiv.trans
      ((Homeomorph.Set.univ X).toHomotopyEquiv.prodCongr e)).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  have := (singularHomologyLinearEquivOfHomotopyEquiv M n h).bijective
  exact this

/-- The inclusion of the product of a space with a contractible set into the product with a
larger one is bijective on homology. -/
theorem bijective_subspaceHomologyIncl_univ_prod {Z : Type} [TopologicalSpace Z] {J I : Set Z}
    [ContractibleSpace J] [ContractibleSpace I] (h : J ⊆ I) (n : ℕ) :
    Function.Bijective (subspaceHomologyIncl M (prod_mono (subset_refl (univ : Set X)) h) n) := by
  have hI := bijective_map_fst_of_contractibleSpace M X I n
  have hJ := bijective_map_fst_of_contractibleSpace M X J n
  let pI : C(((univ : Set X) ×ˢ I : Set (X × Z)), X) :=
    ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let pJ : C(((univ : Set X) ×ˢ J : Set (X × Z)), X) :=
    ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  refine (Function.Bijective.of_comp_iff' hI _).1 ?_
  have e : subspaceInclusion (prod_mono (subset_refl (univ : Set X)) h) ≫ TopCat.ofHom pI =
      TopCat.ofHom pJ := rfl
  have := congrArg (fun φ => ⇑(((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map φ).hom) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp] at this
  erw [this]
  exact hJ

end Ring

variable {k : Type} [Field k] (K : ModuleCat.{0} k)

/-- **A bound from the Mayer–Vietoris sequence.**  Let a space be the union of two open sets
`U` and `V` with intersection the union of two disjoint open sets `A` and `B`, and let the
inclusions of `A` into `U` and into `V` be bijective on homology.  Then the dimension of the
homology of the space in degree `n + 1` is at most the sum of those of `A` in degree `n + 1` and
of `B` in degree `n`. -/
theorem finite_homology_union_and_finrank_le {Y : Type} [TopologicalSpace Y]
    {U V A B Q : Set Y} (hC : IsCoverSquare Q U V univ) (hD : IsCoverSquare (∅ : Set Y) A B Q)
    (hAU : ∀ n, Function.Bijective (subspaceHomologyIncl K (hD.left_subset.trans hC.subset_left) n))
    (hAV : ∀ n,
      Function.Bijective (subspaceHomologyIncl K (hD.left_subset.trans hC.subset_right) n))
    (n : ℕ) [Module.Finite k (subspaceHomology K A (n + 1))]
    [Module.Finite k (subspaceHomology K B n)] :
    Module.Finite k (subspaceHomology K (univ : Set Y) (n + 1)) ∧
      finrank k (subspaceHomology K (univ : Set Y) (n + 1)) ≤
        finrank k (subspaceHomology K A (n + 1)) + finrank k (subspaceHomology K B n) := by
  let iA := subspaceHomologyIncl K
    ((hD.left_subset.trans hC.subset_left).trans hC.left_subset) (n + 1)
  let iB := subspaceHomologyIncl K (hD.right_subset.trans hC.subset_left) n
  let g : subspaceHomology K B n →ₗ[k] subspaceHomology K Q n :=
    (subspaceHomologyIncl K hD.left_subset n).comp
        ((LinearEquiv.ofBijective _ (hAU n)).symm.toLinearMap.comp iB) -
      subspaceHomologyIncl K hD.right_subset n
  let f := hC.bd K n
  have hker : LinearMap.ker f ≤ LinearMap.range iA := by
    intro x hx
    obtain ⟨u, v, rfl⟩ := (hC.bd_eq_zero_iff K n x).1 hx
    obtain ⟨a, rfl⟩ := (hAU (n + 1)).2 u
    obtain ⟨a', rfl⟩ := (hAV (n + 1)).2 v
    refine ⟨a - a', ?_⟩
    rw [map_sub, subspaceHomologyIncl_incl, subspaceHomologyIncl_incl]
  have hrange : LinearMap.range f ≤ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_incl_sub_incl_eq_of_disjoint K hD n (f x)
    have h0 := hC.incl_left_bd K n x
    rw [← hab, map_sub, subspaceHomologyIncl_incl, subspaceHomologyIncl_incl, sub_eq_zero] at h0
    refine ⟨b, ?_⟩
    have ha : (LinearEquiv.ofBijective _ (hAU n)).symm (iB b) = a := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
      exact h0.symm
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ha]
    exact hab
  have : Module.Finite k (LinearMap.ker f) := Submodule.finiteDimensional_of_le hker
  have : Module.Finite k (LinearMap.range f) := Submodule.finiteDimensional_of_le hrange
  have : Module.Finite k (subspaceHomology K (univ : Set Y) (n + 1) ⧸ LinearMap.ker f) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  have hfin : Module.Finite k (subspaceHomology K (univ : Set Y) (n + 1)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨hfin, ?_⟩
  rw [← LinearMap.finrank_range_add_finrank_ker f]
  have h1 := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le iA)
  have h2 := (Submodule.finrank_mono hrange).trans (LinearMap.finrank_range_le g)
  omega

variable (X : Type) [TopologicalSpace X]

/-- **The bound for a product with the circle.**  The dimension of the homology of `X × (ℝ / ℤ)`
in degree `n + 1` is at most the sum of those of `X` in the degrees `n + 1` and `n`. -/
theorem finite_homology_prod_circle_and_finrank_le (n : ℕ)
    [Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj (TopCat.of X))]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj K).obj (TopCat.of X))] :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj
        (TopCat.of (X × UnitAddCircle))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj K).obj
          (TopCat.of (X × UnitAddCircle))) ≤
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
  let eA := LinearEquiv.ofBijective _
    (bijective_map_fst_of_contractibleSpace K X (c '' Ioo (0 : ℝ) (1 / 2)) (n + 1))
  let eB := LinearEquiv.ofBijective _
    (bijective_map_fst_of_contractibleSpace K X (c '' Ioo (-(1 / 2) : ℝ) 0) n)
  have : Module.Finite k (subspaceHomology K (W (Ioo 0 (1 / 2))) (n + 1)) :=
    Module.Finite.equiv eA.symm
  have : Module.Finite k (subspaceHomology K (W (Ioo (-(1 / 2)) 0)) n) :=
    Module.Finite.equiv eB.symm
  obtain ⟨hfin, hle⟩ := finite_homology_union_and_finrank_le K hC hD
    (fun m => bijective_subspaceHomologyIncl_univ_prod K X
      (J := c '' Ioo (0 : ℝ) (1 / 2)) (I := c '' Ioo (0 : ℝ) 1)
      (image_mono (Ioo_subset_Ioo le_rfl (by norm_num))) m)
    (fun m => bijective_subspaceHomologyIncl_univ_prod K X
      (J := c '' Ioo (0 : ℝ) (1 / 2)) (I := c '' Ioo (-(1 / 2) : ℝ) (1 / 2))
      (image_mono (Ioo_subset_Ioo (by norm_num) le_rfl)) m) n
  refine ⟨Module.Finite.equiv (univHomologyEquiv K (n + 1)), ?_⟩
  rw [← (univHomologyEquiv K (n + 1)).finrank_eq]
  exact hle.trans_eq (congrArg₂ (· + ·) eA.finrank_eq eB.finrank_eq)

end SingularHomology
