/-
The homology of a space and of the complement of a closed flat plane in it.
-/
import Canon.Lemmas.CassonGordon.SliceCover.PlaneComplement
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric

/-!
# Removing a flat plane

Let `f` be a closed embedding of the plane in a space `X` with flat charts along its image `Z`,
for example the interior of a slice disc in the interior of a four-manifold.  Putting back one
tube gives `X` up to homology, so one Mayer–Vietoris square compares `X ∖ Z` with `X`: in degree
one the kernel is spanned by a meridian, and the meridian has infinite order if and only if
nothing changes from degree two on.  No tubular neighbourhood and no Alexander duality is used.

## Main results

* `FarTopology.CG.exists_meridian_sequence`: the sequence, on elements.
* `FarTopology.CG.bijective_of_surjective_degree`: if `H₁ X = 0` and a degree maps onto `ℤ`.
* `FarTopology.CG.exists_bijective_degree`: the degree, if classes off the plane span `H₂ X`.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology
open CassonGordon

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X}

/-- A class of a subspace seen in the whole space. -/
theorem univHomologyEquiv_incl {R : Type} [CommRing R] (M : ModuleCat.{0} R) (A : Set X) (k : ℕ)
    (x : subspaceHomology M A k) :
    univHomologyEquiv M k (subspaceHomologyIncl M (subset_univ A) k x) =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))).hom x := by
  have e : TopCat.ofHom (restrictPair (ContinuousMap.id X) (mapsTo_univ (ContinuousMap.id X) A)) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).hom =
      TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) := rfl
  have h := congrArg (fun φ => ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map φ) x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- The inclusion of the complement of the plane. -/
def complIncl (f : ℝ × ℝ → X) : C(↥(range f)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **The sequence of the complement of a flat plane.**  There is a meridian class `m` spanning
the kernel of `H₁(X ∖ Z) → H₁(X)`, which is onto; from degree two on `X ∖ Z → X` is injective on
homology, and surjective from degree three on, in degree two if and only if `m` has infinite
order; a homomorphism to `ℤ` detects the cokernel in degree two. -/
theorem exists_meridian_sequence (hf : IsClosedEmbedding f)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q)) :
    ∃ m : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range f)ᶜ),
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (complIncl f))).hom m = 0 ∧
      (∃ φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X) →+ ℤ, ∀ x, φ x = 0 ↔ ∃ u, (((singularHomologyFunctor (ModuleCat.{0} ℤ)
            2).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom u = x) ∧
      (∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (complIncl f))).hom x = 0 → ∃ n : ℤ, x = n • m) ∧
      Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom ∧
      (∀ k, 2 ≤ k → Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom) ∧
      (∀ k, 3 ≤ k → Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom) ∧
      ((∀ n : ℤ, n • m = 0 → n = 0) ↔ Function.Surjective
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom)) := by
  obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat (0 : ℝ × ℝ)
  have : ContractibleSpace ↥(ball (0 : ℝ × ℝ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  obtain ⟨hpc, ⟨e₁⟩, h₂⟩ := FoxMilnor.punctured_product_homology ↥(ball (0 : ℝ × ℝ) r) hr
  set S := ball (0 : ℝ × ℝ) r with hS
  set B := e '' (S ×ˢ ball 0 r) with hB
  let M := ModuleCat.of ℤ ℤ
  have hBZ : B ∩ range f = f '' S := image_planeTube_inter_range he hsub (mem_ball_self hr)
  have : ContractibleSpace ↥(S ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    ((convex_ball _ _).prod (convex_ball _ _)).contractibleSpace
      ((nonempty_ball.2 hr).prod (nonempty_ball.2 hr))
  have : ContractibleSpace ↥B := (e.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
  have hBa : IsAcyclic M B := isAcyclic_of_contractibleSpace M B
  have hB0 : ∀ k, k ≠ 0 → Subsingleton (subspaceHomology M B k) := fun k hk =>
    ModuleCat.subsingleton_of_isZero (hBa.2 k hk)
  have sq : IsCoverSquare (B \ range f) (range f)ᶜ B (planeAdjoin f S) := by
    refine ⟨hf.isClosed_range.isOpen_compl,
      e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hsub, inter_comm _ _, ?_⟩
    ext x
    by_cases hx : x ∈ range f
    · constructor
      · rintro (h | h)
        · exact absurd hx h
        · exact Or.inr (hBZ ▸ ⟨h, hx⟩)
      · rintro (h | h)
        · exact absurd hx h
        · exact Or.inr ((hBZ.symm ▸ h : x ∈ B ∩ range f)).1
    · exact iff_of_true (Or.inl hx) (Or.inl hx)
  -- the punctured tube
  have : PathConnectedSpace ↥(B \ range f) :=
    (puncturedTubeHomeomorph he hsub).surjective.pathConnectedSpace
      (puncturedTubeHomeomorph he hsub).continuous
  let t : subspaceHomology M (B \ range f) 1 ≃+ ℤ :=
    ((singularHomologyLinearEquivOfHomeomorph M 1
      (puncturedTubeHomeomorph he hsub)).symm.toAddEquiv).trans e₁
  have hT2 : ∀ k, 2 ≤ k → Subsingleton (subspaceHomology M (B \ range f) k) := fun k hk => by
    have := h₂ k hk
    exact (singularHomologyLinearEquivOfHomeomorph M k
      (puncturedTubeHomeomorph he hsub)).symm.toEquiv.subsingleton
  -- the part put back is the space, on homology
  have hball : openRect (-r) r (-r) r = S := by
    ext ⟨a, b⟩
    simp [hS, openRect, Prod.norm_def, abs_lt]
  let ι (k : ℕ) := subspaceHomologyIncl M (subset_univ (planeAdjoin f S)) k
  have hι : ∀ k, Function.Bijective (ι k) := by
    intro k
    have h := bijective_incl_planeAdjoin_univ M hf hflat (show -r < r by linarith)
      (show -r < r by linarith) k
    revert h
    simp only [ι]
    generalize hR : openRect (-r) r (-r) r = R
    obtain rfl : R = S := hR.symm.trans hball
    exact id
  have hcomp : ∀ (k : ℕ) (x : subspaceHomology M (range f)ᶜ k),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map
        (TopCat.ofHom (complIncl f))).hom x =
        univHomologyEquiv M k (ι k (subspaceHomologyIncl M sq.left_subset k x)) := fun k x => by
    rw [subspaceHomologyIncl_incl]
    exact (univHomologyEquiv_incl M (range f)ᶜ k x).symm
  have hbij : ∀ k, Function.Bijective (univHomologyEquiv M k ∘ ι k) := fun k =>
    (univHomologyEquiv M k).bijective.comp (hι k)
  have hzero : ∀ (k : ℕ) (x : subspaceHomology M (range f)ᶜ k),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map
        (TopCat.ofHom (complIncl f))).hom x = 0 ↔
        subspaceHomologyIncl M sq.left_subset k x = 0 := fun k x => by
    rw [hcomp, LinearEquiv.map_eq_zero_iff, map_eq_zero_iff (ι k) (hι k).1]
  have hsurj : ∀ k, Function.Injective (subspaceHomologyIncl M sq.subset_left k) →
      Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj M).map
        (TopCat.ofHom (complIncl f))).hom := by
    intro k hk y
    obtain ⟨x, rfl⟩ := (hbij (k + 1)).2 y
    have hx : sq.bd M k x = 0 := hk (by rw [sq.incl_left_bd M k x, map_zero])
    obtain ⟨u, v, rfl⟩ := (sq.bd_eq_zero_iff M k x).1 hx
    have := hB0 (k + 1) k.succ_ne_zero
    exact ⟨u, by rw [hcomp, Subsingleton.elim v 0, map_zero, sub_zero]; rfl⟩
  let j : subspaceHomology M (planeAdjoin f S) 2 ≃+ ((singularHomologyFunctor (ModuleCat.{0} ℤ)
      2).obj M).obj (TopCat.of X) :=
    AddEquiv.ofBijective ((univHomologyEquiv M 2).toLinearMap.comp (ι 2)).toAddMonoidHom (hbij 2)
  refine ⟨subspaceHomologyIncl M sq.subset_left 1 (t.symm 1), ?_,
    ⟨t.toAddMonoidHom.comp ((sq.bd M 1).toAddMonoidHom.comp j.symm.toAddMonoidHom), fun x => ?_⟩,
    fun x hx => ?_, ?_,
    fun k hk => ?_, fun k hk => ?_, fun hm => ?_, fun hs n hn => ?_⟩
  · rw [hzero, sq.incl_eq_incl_iff M 1 _ 0 |>.2 ⟨_, rfl, (hB0 1 one_ne_zero).elim _ _⟩, map_zero]
  · obtain ⟨y, rfl⟩ := j.surjective x
    show t (sq.bd M 1 (j.symm (j y))) = 0 ↔ _
    rw [j.symm_apply_apply, t.map_eq_zero_iff, sq.bd_eq_zero_iff]
    have := hB0 2 two_ne_zero
    exact ⟨fun ⟨u, v, h⟩ => ⟨u, by rw [hcomp, ← h, Subsingleton.elim v 0, map_zero, sub_zero]; rfl⟩,
      fun ⟨u, h⟩ => ⟨u, 0, by
        rw [hcomp] at h
        rw [map_zero, sub_zero]
        exact j.injective h⟩⟩
  · obtain ⟨z, hz, -⟩ := (sq.incl_eq_incl_iff M 1 x 0).1 (by
      rw [(hzero 1 x).1 hx, map_zero])
    refine ⟨t z, ?_⟩
    rw [← hz, ← map_zsmul, ← map_zsmul, zsmul_one, Int.cast_id, AddEquiv.symm_apply_apply]
  · refine hsurj 0 (injective_map_zero_of_pathConnectedSpace _ _)
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, hz, -⟩ := (sq.incl_eq_incl_iff M k x 0).1 (by
      rw [(hzero k x).1 hx, map_zero])
    have := hT2 k hk
    rw [← hz, Subsingleton.elim z 0, map_zero]
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := hT2 k (by omega)
    exact hsurj k fun _ _ _ => Subsingleton.elim _ _
  · refine hsurj 1 ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    have h1 : z = t z • t.symm 1 := by
      rw [← map_zsmul, zsmul_one, Int.cast_id, AddEquiv.symm_apply_apply]
    have h2 : t z = 0 := hm _ (by rw [← map_zsmul, ← h1, hz])
    rw [h1, h2, zero_smul]
  · obtain ⟨x, hx⟩ := (sq.exists_bd_eq_iff M 1 (t.symm n)).2
      ⟨by rw [show t.symm n = n • t.symm 1 by rw [← map_zsmul, zsmul_one, Int.cast_id],
        map_zsmul, hn],
        (hB0 1 one_ne_zero).elim _ _⟩
    obtain ⟨u, hu⟩ := hs ((univHomologyEquiv M 2) (ι 2 x))
    rw [hcomp, EmbeddingLike.apply_eq_iff_eq] at hu
    have h := (sq.bd_eq_zero_iff M 1 x).2 ⟨u, 0, by rw [map_zero, sub_zero]; exact (hι 2).1 hu⟩
    rw [h] at hx
    exact (t.symm.map_eq_zero_iff.1 hx.symm)

/-- **A degree on the complement.**  If `H₁ X = 0` and a homomorphism maps `H₁(X ∖ Z)` onto `ℤ`,
it is bijective and `H₂(X ∖ Z) → H₂(X)` is bijective. -/
theorem bijective_of_surjective_degree (hf : IsClosedEmbedding f)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range f)ᶜ) →+ ℤ) (hd : Function.Surjective d) :
    Function.Bijective d ∧ Function.Bijective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom := by
  obtain ⟨m, -, -, hker, -, hinj, -, hsurj⟩ := exists_meridian_sequence hf hflat
  have hgen : ∀ x, ∃ n : ℤ, x = n • m := fun x => hker x (Subsingleton.elim _ _)
  have hm : d m ≠ 0 := fun h => by
    obtain ⟨x, hx⟩ := hd 1
    obtain ⟨n, rfl⟩ := hgen x
    rw [map_zsmul, h, smul_zero] at hx
    exact zero_ne_one hx
  refine ⟨⟨(injective_iff_map_eq_zero d).2 fun x hx => ?_, hd⟩, hinj 2 le_rfl,
    hsurj.1 fun n hn => ?_⟩
  · obtain ⟨n, rfl⟩ := hgen x
    rw [map_zsmul, smul_eq_zero] at hx
    rw [hx.resolve_right hm, zero_smul]
  · have h := congrArg d hn
    rw [map_zsmul, map_zero, smul_eq_zero] at h
    exact h.resolve_right hm

/-- **The degree exists.**  If `H₁ X = 0` and `H₂(X ∖ Z) → H₂(X)` is onto, as it is when classes
away from the plane span `H₂(X)`, then `H₁(X ∖ Z)` is infinite cyclic. -/
theorem exists_bijective_degree (hf : IsClosedEmbedding f)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    (h₂ : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complIncl f))).hom) :
    ∃ d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range f)ᶜ) →+ ℤ, Function.Bijective d := by
  obtain ⟨m, -, -, hker, -, -, -, hiff⟩ := exists_meridian_sequence hf hflat
  have hb : Function.Bijective (zmultiplesHom _ m) :=
    ⟨(injective_iff_map_eq_zero _).2 fun n hn => hiff.2 h₂ n hn, fun x => by
      obtain ⟨n, rfl⟩ := hker x (Subsingleton.elim _ _)
      exact ⟨n, rfl⟩⟩
  exact ⟨(AddEquiv.ofBijective _ hb).symm.toAddMonoidHom,
    (AddEquiv.ofBijective _ hb).symm.bijective⟩

end FarTopology.CG

end
