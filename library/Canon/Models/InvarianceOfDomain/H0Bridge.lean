import Canon.Models.InvarianceOfDomain.Header
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero

open CategoryTheory Limits Set LocalHomologyPairs

namespace SSet

variable {C : Type*} [Category C] [HasCoproducts C] [Preadditive C] [CategoryWithHomology C]

/-- The augmentation `ε : H_0(X) → R` of a simplicial set is natural in `X`. -/
theorem homologyMap_homology₀ε {X Y : SSet} (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  rw [← cancel_epi (X.homology₀Iso R).inv]
  refine Sigma.hom_ext _ _ fun j => ?_
  obtain ⟨x, rfl⟩ := π₀.mk_surjective j
  have h : Sigma.ι (fun _ : π₀ X => R) (π₀.mk x) ≫ (X.homology₀Iso R).inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0
        (by simp only [ChainComplex.next_nat_zero])
        (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true,
          HomologicalComplex.shape, comp_zero]) ≫
        (X.chainComplex R).homologyπ 0 := by
    rw [← X.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc R x, Iso.hom_inv_id,
      Category.comp_id]
  have hY := Y.liftCycles_ιChainComplex_homologyπ_homology₀ε R (f.app _ x)
  have hX := X.liftCycles_ιChainComplex_homologyπ_homology₀ε R x
  simp only [← Category.assoc, h]
  simp only [Category.assoc, SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc]
  rw [← Category.assoc ((X.chainComplex R).liftCycles _ _ _ _),
    HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [ι_chainComplexMap_f]
  rw [hY, hX]

end SSet

namespace InvarianceOfDomain

open PuncturedEuclidean MayerVietorisExact

/-- The augmentation `ε : H_0(X; R) → R` of singular homology is natural in `X`. -/
theorem singularHomology₀ε_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (R : Type) [CommRing R] :
    (FR R 0).map f ≫ TopCat.singularHomology₀ε Y (ModuleCat.of R R) =
      TopCat.singularHomology₀ε X (ModuleCat.of R R) :=
  SSet.homologyMap_homology₀ε (TopCat.toSSet.map f) _

/-- Direction 2 of `H0Bridge`: if `E ∖ K` is path-connected, `LH_1(K) = H_1(E, E ∖ K; ℤ)` is `0`. -/
theorem lh_one_eq_zero_of_isPathConnected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (h : IsPathConnected Kᶜ) (α : LH ℤ E K 1) : α = 0 := by
  have : PathConnectedSpace (Kᶜ : Set E) := isPathConnected_iff_pathConnectedSpace.1 h
  have hK : Subsingleton (PuncturedEuclidean.K ℤ (Kᶜ : Set E) 0) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have hz : ∀ c : PuncturedEuclidean.K ℤ (Kᶜ : Set E) 0, (c : H ℤ 0 (Kᶜ : Set E)) = 0 := by
      intro c
      have hc : (toSpace ℤ 0 (Kᶜ : Set E)).hom c.1 = 0 := c.2
      have hε := congrArg (fun φ => ModuleCat.Hom.hom φ c.1)
        (singularHomology₀ε_natural (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) ℤ)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hε
      have h0 :
          (TopCat.singularHomology₀ε (TopCat.of (Kᶜ : Set E)) (ModuleCat.of ℤ ℤ)).hom c.1 = 0 := by
        rw [← hε]
        exact (congrArg _ hc).trans (map_zero _)
      have hinj := (ModuleCat.mono_iff_injective
        (TopCat.singularHomology₀ε (TopCat.of (Kᶜ : Set E)) (ModuleCat.of ℤ ℤ))).1 inferInstance
      exact hinj (h0.trans (map_zero _).symm)
    rw [hz a, hz b]
  have e := relEquivKer ℤ (Kᶜ : Set E) 0
  exact e.toEquiv.injective (Subsingleton.elim _ _)

/-- The class of the point `x` in `H_0(T; ℤ)`. -/
noncomputable abbrev pt {T : Type} [TopologicalSpace T] (x : T) : H ℤ 0 T :=
  ((FR ℤ 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{1} x))).hom ((pointEquiv ℤ).symm 1)

/-- The augmentation sends the class of a point to `1`. -/
theorem ε_pt {T : Type} [TopologicalSpace T] (x : T) :
    (TopCat.singularHomology₀ε (TopCat.of T) (ModuleCat.of ℤ ℤ)).hom (pt x) = 1 := by
  have hε := congrArg (fun φ => ModuleCat.Hom.hom φ ((pointEquiv ℤ).symm 1))
    (singularHomology₀ε_natural (TopCat.ofHom (ContinuousMap.const PUnit.{1} x)) ℤ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hε
  rw [pt, hε]
  exact (pointEquiv ℤ).apply_symm_apply 1

/-- Direction 1 of `H0Bridge`: for `K` closed, `LH_1(K) = 0` and `K ≠ E` force `E ∖ K`
path-connected. Mayer–Vietoris on `E ∖ K = U ⊔ V`, `U` the (open) path component of `p`. -/
theorem isPathConnected_of_lh_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsClosed K) (h0 : ∀ α : LH ℤ E K 1, α = 0) (hne : Kᶜ.Nonempty) :
    IsPathConnected Kᶜ := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hp, fun {q} hq => ?_⟩
  by_contra hpq
  let S := (Kᶜ : Set E)
  have : LocallyPathConnectedSpace S := hK.isOpen_compl.locallyPathConnectedSpace
  let p' : S := ⟨p, hp⟩
  let q' : S := ⟨q, hq⟩
  let U : Set S := pathComponent p'
  have hqU : q' ∉ U := fun h => hpq ((joinedIn_iff_joined hp hq).2 (mem_pathComponent_iff.1 h))
  have hU : IsOpen U := IsOpen.pathComponent p'
  have hV : IsOpen Uᶜ := (IsClosed.pathComponent p').isOpen_compl
  have hcov : interior U ∪ interior Uᶜ = univ := by
    rw [hU.interior_eq, hV.interior_eq, union_compl_self]
  set d : H ℤ 0 S := pt p' - pt q'
  have hd : (toSpace ℤ 0 S).hom d = 0 := by
    have hinj := (ModuleCat.mono_iff_injective
      (TopCat.singularHomology₀ε (TopCat.of E) (ModuleCat.of ℤ ℤ))).1 inferInstance
    have e1 : (toSpace ℤ 0 S).hom (pt p') = pt p := point_toSpace_apply ℤ p' 0 _
    have e2 : (toSpace ℤ 0 S).hom (pt q') = pt q := point_toSpace_apply ℤ q' 0 _
    rw [map_sub, e1, e2, sub_eq_zero]
    exact hinj ((ε_pt p).trans (ε_pt q).symm)
  have hd0 : d = 0 := by
    have e := relEquivKer ℤ S 0
    have : (⟨d, hd⟩ : PuncturedEuclidean.K ℤ S 0) = 0 := by
      rw [← e.apply_symm_apply ⟨d, hd⟩, h0 (e.symm ⟨d, hd⟩), map_zero]
    exact congrArg Subtype.val this
  let pU : U := ⟨p', mem_pathComponent_self p'⟩
  let qV : (Uᶜ : Set S) := ⟨q', hqU⟩
  have hs : mvSum ℤ U Uᶜ 0 (pt pU, -pt qV) = d := by
    rw [mvSum, LinearMap.coprod_apply, map_neg, point_toSpace_apply, point_toSpace_apply,
      ← sub_eq_add_neg]
  obtain ⟨c, hc⟩ := ((mv_exact_mid ℤ U Uᶜ hcov 0) (pt pU, -pt qV)).1 (hs.trans hd0)
  have : IsEmpty ↥(U ∩ Uᶜ) := ⟨fun x => x.2.2 x.2.1⟩
  have hc0 : c = 0 := (subsingleton_of_isEmpty ℤ (X := ↥(U ∩ Uᶜ)) 0).elim _ _
  rw [hc0, map_zero] at hc
  have h1 : pt pU = 0 := (congrArg Prod.fst hc).symm
  have := ε_pt pU
  rw [h1, map_zero] at this
  exact zero_ne_one this

/-- **`H0Bridge`** (Hatcher 2.7 in local homology): for `K` closed, `LH_1(K) = 0` exactly when
`E ∖ K` is path-connected (or empty). That an empty complement gives vanishing is not stated
apart. -/
theorem h0Bridge : H0Bridge := fun _ _ _ K =>
  ⟨fun hK h0 hne => isPathConnected_of_lh_one K hK h0 hne,
    fun h α => lh_one_eq_zero_of_isPathConnected K h α⟩

end InvarianceOfDomain
