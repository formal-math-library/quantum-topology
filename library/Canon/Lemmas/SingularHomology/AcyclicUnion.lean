import Canon.Lemmas.SingularHomology.CellComplement
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Mayer-Vietoris criteria for pieces of an acyclic space and for an acyclic union

Two consequences of the Mayer-Vietoris sequence, for singular homology with coefficients in a
module.

* Let the interiors of `A` and `B` cover a space without homology in degree `n + 1`, and let the
  inclusion of `B` be bijective on homology in degree `n`, as happens in all degrees when the
  space and `B` are acyclic.  Then the inclusion of `A ∩ B` into `A` is bijective on homology in
  degree `n`.
* Let a space `S` with vanishing first and second homology be the union of two open subsets `U`
  and `V` whose first homology modules are free of rank one over the commutative ring of
  coefficients, such as a homology 3-sphere covered by the complement of a knot and an open solid
  torus.  Let `V'` be an open subset of `V` without first homology, such as a slab of the solid
  torus, and suppose that `U ∩ V` retracts, in a weak sense, onto a space `C` with first
  homology free of rank one that maps into `U ∩ V'`.  Then the classes of `U ∩ V'` generate the
  first homology of `U`, and, when `V'` is acyclic and `U ∩ V'` has the homology of `C`, the
  union `U ∪ V'` has no homology in positive degrees.

## Main results

* `ModuleCat.biprod_ext_apply`, `ModuleCat.exists_biprod_apply`, `ModuleCat.biprod_desc_apply`:
  elements of a binary biproduct of modules are the pairs of their components.
* `SingularHomology.bijective_map_subspaceInclusion_of_bijective`: the inclusion of `A ∩ B` into
  `A` is bijective on homology in degree `n`.
* `SingularHomology.surjective_map_subspaceInclusion_of_isZero`: the inclusion of `U ∩ V'` into
  `U` is surjective on first homology.
* `SingularHomology.isZero_union_of_surjective_map_subspaceInclusion`: if the inclusion of
  `U ∩ V'` into `U` is surjective on first homology, the union `U ∪ V'` has no homology in
  positive degrees.
-/

universe w v

open CategoryTheory Limits AlgebraicTopology

namespace ModuleCat

variable {R : Type v} [Ring R] {A B : ModuleCat.{w} R}

/-- An element of a binary biproduct of modules is determined by its two components. -/
theorem biprod_ext_apply {z z' : ↑(A ⊞ B)}
    (h₁ : (biprod.fst : A ⊞ B ⟶ A).hom z = (biprod.fst : A ⊞ B ⟶ A).hom z')
    (h₂ : (biprod.snd : A ⊞ B ⟶ B).hom z = (biprod.snd : A ⊞ B ⟶ B).hom z') : z = z' := by
  have hz : ∀ y : ↑(A ⊞ B), y = (biprod.inl : A ⟶ A ⊞ B).hom ((biprod.fst : A ⊞ B ⟶ A).hom y)
      + (biprod.inr : B ⟶ A ⊞ B).hom ((biprod.snd : A ⊞ B ⟶ B).hom y) := fun y => by
    have h : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : A ⊞ B ⟶ A ⊞ B).hom y = y := by
      rw [biprod.total]
      rfl
    exact h.symm
  rw [hz z, hz z', h₁, h₂]

/-- A binary biproduct of modules has an element with given components. -/
theorem exists_biprod_apply (x : A) (y : B) :
    ∃ z : ↑(A ⊞ B), (biprod.fst : A ⊞ B ⟶ A).hom z = x ∧ (biprod.snd : A ⊞ B ⟶ B).hom z = y := by
  refine ⟨(biprod.inl : A ⟶ A ⊞ B).hom x + (biprod.inr : B ⟶ A ⊞ B).hom y, ?_, ?_⟩
  · rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod.inl_fst, biprod.inr_fst]
    simp
  · rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod.inl_snd, biprod.inr_snd]
    simp

/-- The morphism out of a binary biproduct of modules given by two morphisms sends an element to
the sum of the images of its components. -/
theorem biprod_desc_apply {Z : ModuleCat.{w} R} (f : A ⟶ Z) (g : B ⟶ Z) (z : ↑(A ⊞ B)) :
    (biprod.desc f g).hom z = f.hom ((biprod.fst : A ⊞ B ⟶ A).hom z)
      + g.hom ((biprod.snd : A ⊞ B ⟶ B).hom z) := by
  rw [biprod.desc_eq]
  rfl

end ModuleCat

namespace SingularHomology

section Overlap

variable {R : Type v} [Ring R] (G : ModuleCat.{max w v} R)
variable {S : Type w} [TopologicalSpace S]

/-- Let the interiors of two subsets `A` and `B` cover a space without homology in degree
`n + 1`, and suppose that the inclusion of `B` induces a bijection on homology in degree `n`.
Then so does the inclusion of `A ∩ B` into `A`. -/
theorem bijective_map_subspaceInclusion_of_bijective {A B : Set S}
    (hAB : interior A ∪ interior B = Set.univ) (n : ℕ)
    (hS : IsZero
      (((singularHomologyFunctor (ModuleCat.{max w v} R) (n + 1)).obj G).obj (TopCat.of S)))
    (hB : Function.Bijective
      (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).map (subspaceι B)).hom) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).map
      (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A))).hom := by
  let F : TopCat.{w} ⥤ ModuleCat.{max w v} R :=
    (singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G
  let S₁ := ShortComplex.mk _ _ (mayerVietorisδ_comp_lift G A B hAB n)
  let S₂ := ShortComplex.mk _ _ (lift_comp_desc_subspaceι G A B n)
  have hm : Mono S₁.g := (mayerVietoris_exact₁ G A B hAB n).mono_g (hS.eq_of_src _ _)
  have hex : ∀ z : S₂.X₂, S₂.g.hom z = 0 → ∃ w : S₂.X₁, S₂.f.hom w = z :=
    (ShortComplex.moduleCat_exact_iff S₂).1 (mayerVietoris_exact₂ G A B hAB n)
  let iA := F.map (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A))
  let iB := F.map (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B))
  let jA := F.map (subspaceι A)
  let jB := F.map (subspaceι B)
  have hfst : ∀ w, (biprod.fst : F.obj (TopCat.of ↥A) ⊞ F.obj (TopCat.of ↥B) ⟶ _).hom
      (S₁.g.hom w) = iA.hom w := fun w => by
    show (S₁.g ≫ biprod.fst).hom w = _
    rw [show S₁.g ≫ biprod.fst = iA from biprod.lift_fst _ _]
  have hsnd : ∀ w, (biprod.snd : F.obj (TopCat.of ↥A) ⊞ F.obj (TopCat.of ↥B) ⟶ _).hom
      (S₁.g.hom w) = iB.hom w := fun w => by
    show (S₁.g ≫ biprod.snd).hom w = _
    rw [show S₁.g ≫ biprod.snd = iB from biprod.lift_snd _ _]
  have hdesc : ∀ z : S₂.X₂, S₂.g.hom z = jA.hom ((biprod.fst : S₂.X₂ ⟶ _).hom z)
      - jB.hom ((biprod.snd : S₂.X₂ ⟶ _).hom z) := fun z => by
    show (biprod.desc jA (-jB)).hom z = _
    rw [ModuleCat.biprod_desc_apply, sub_eq_add_neg]
    rfl
  -- the two ways from `A ∩ B` to the space agree
  have hcomm : ∀ w, jA.hom (iA.hom w) = jB.hom (iB.hom w) := fun w => by
    have e : iA ≫ jA = iB ≫ jB := by
      rw [← F.map_comp, ← F.map_comp]
      rfl
    exact congrArg (fun f : F.obj (TopCat.of ↥(A ∩ B)) ⟶ F.obj (TopCat.of S) => f.hom w) e
  constructor
  · intro w w' h
    refine (ModuleCat.mono_iff_injective S₁.g).1 hm (ModuleCat.biprod_ext_apply ?_ ?_)
    · rw [hfst, hfst]
      exact h
    · rw [hsnd, hsnd]
      apply hB.1
      show jB.hom (iB.hom w) = jB.hom (iB.hom w')
      rw [← hcomm, ← hcomm]
      exact congrArg jA.hom h
  · intro a
    obtain ⟨b, hb⟩ := hB.2 (jA.hom a)
    obtain ⟨z, hz₁, hz₂⟩ := ModuleCat.exists_biprod_apply a b
    obtain ⟨w, hw⟩ := hex z (by rw [hdesc, hz₁, hz₂]; exact sub_eq_zero.2 hb.symm)
    exact ⟨w, (hfst w).symm.trans ((congrArg _ hw).trans hz₁)⟩

end Overlap

section Union

variable {R : Type v} [CommRing R] (G : ModuleCat.{max w v} R)
variable {S : Type w} [TopologicalSpace S]

/-- Let a space with vanishing first and second homology be the union of two open subsets `U` and
`V` whose first homology modules are free of rank one, and let `V'` be a subset of `V` without
first homology.  Suppose that there are a space `C` with first homology free of rank one and
continuous maps `s : C → U ∩ V'` and `r : U ∩ V → C` with `r (s c) = c`.  Then the inclusion of
`U ∩ V'` into `U` is surjective on first homology.

By the Mayer-Vietoris sequence the first homology of `U ∩ V` is the sum of those of `U` and of
`V`; the map to the homology of `V` and `C` is surjective, hence injective, and so the classes
that die in `V` are those that come from `C`. -/
theorem surjective_map_subspaceInclusion_of_isZero {U V V' : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hV' : V' ⊆ V)
    (hS₁ : IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of S)))
    (hS₂ : IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) 2).obj G).obj (TopCat.of S)))
    (hV'₁ : IsZero
      (((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of ↥V')))
    (eU : ((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of ↥U) ≃ₗ[R] R)
    (eV : ((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of ↥V) ≃ₗ[R] R)
    {C : Type w} [TopologicalSpace C]
    (eC : ((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of C) ≃ₗ[R] R)
    (s : C(C, ↥(U ∩ V'))) (r : C(↥(U ∩ V), C))
    (hrs : ∀ c, r ⟨(s c : S), (s c).2.1, hV' (s c).2.2⟩ = c) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).map
      (subspaceInclusion (Set.inter_subset_left : U ∩ V' ⊆ U))).hom := by
  have hcov : interior U ∪ interior V = Set.univ := by rw [hU.interior_eq, hV.interior_eq, hUV]
  let F : TopCat.{w} ⥤ ModuleCat.{max w v} R :=
    (singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G
  -- the Mayer-Vietoris isomorphism of the cover of the space
  let S₁ := ShortComplex.mk _ _ (mayerVietorisδ_comp_lift G U V hcov 1)
  have hm : Mono S₁.g := (mayerVietoris_exact₁ G U V hcov 1).mono_g (hS₂.eq_of_src _ _)
  have he : Epi S₁.g := (mayerVietoris_exact₂ G U V hcov 1).epi_f (hS₁.eq_of_tgt _ _)
  let iU := F.map (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U))
  let iV := F.map (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V))
  have hfst : ∀ w, (biprod.fst : F.obj (TopCat.of ↥U) ⊞ F.obj (TopCat.of ↥V) ⟶ _).hom
      (S₁.g.hom w) = iU.hom w := fun w => by
    show (S₁.g ≫ biprod.fst).hom w = _
    rw [show S₁.g ≫ biprod.fst = iU from biprod.lift_fst _ _]
  have hsnd : ∀ w, (biprod.snd : F.obj (TopCat.of ↥U) ⊞ F.obj (TopCat.of ↥V) ⟶ _).hom
      (S₁.g.hom w) = iV.hom w := fun w => by
    show (S₁.g ≫ biprod.snd).hom w = _
    rw [show S₁.g ≫ biprod.snd = iV from biprod.lift_snd _ _]
  have hinj : ∀ w w' : F.obj (TopCat.of ↥(U ∩ V)), iU.hom w = iU.hom w' → iV.hom w = iV.hom w' →
      w = w' := fun w w' h₁ h₂ =>
    (ModuleCat.mono_iff_injective S₁.g).1 hm
      (ModuleCat.biprod_ext_apply (by rw [hfst, hfst, h₁]) (by rw [hsnd, hsnd, h₂]))
  have hsurj : ∀ (x : F.obj (TopCat.of ↥U)) (v : F.obj (TopCat.of ↥V)),
      ∃ w : F.obj (TopCat.of ↥(U ∩ V)), iU.hom w = x ∧ iV.hom w = v := fun x v => by
    obtain ⟨z, hz₁, hz₂⟩ := ModuleCat.exists_biprod_apply x v
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective S₁.g).1 he z
    exact ⟨w, (hfst w).symm.trans hz₁, (hsnd w).symm.trans hz₂⟩
  -- the classes coming from the part `U ∩ V'` of the intersection
  let a := F.map (subspaceInclusion (Set.inter_subset_inter_right U hV' : U ∩ V' ⊆ U ∩ V))
  let ρ := F.map (TopCat.ofHom r)
  let σ := F.map (TopCat.ofHom s)
  have h1 : ∀ y, iV.hom (a.hom y) = 0 := fun y => by
    have e : a ≫ iV = F.map (subspaceInclusion (Set.inter_subset_right : U ∩ V' ⊆ V'))
        ≫ F.map (subspaceInclusion hV') := by
      rw [← F.map_comp, ← F.map_comp]
      rfl
    show (a ≫ iV).hom y = 0
    rw [e, hV'₁.eq_of_tgt (F.map (subspaceInclusion (Set.inter_subset_right : U ∩ V' ⊆ V'))) 0,
      zero_comp]
    rfl
  have h2 : ∀ c, ρ.hom (a.hom (σ.hom c)) = c := fun c => by
    have e : σ ≫ a ≫ ρ = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_id]
      congr 1
      ext c
      exact hrs c
    show (σ ≫ a ≫ ρ).hom c = c
    rw [e]
    rfl
  let Ψ : F.obj (TopCat.of ↥(U ∩ V)) →ₗ[R] F.obj (TopCat.of ↥V) × F.obj (TopCat.of C) :=
    LinearMap.prod iV.hom ρ.hom
  have hΨs : Function.Surjective Ψ := by
    rintro ⟨v, c⟩
    obtain ⟨w, -, hw⟩ := hsurj 0 v
    refine ⟨w + a.hom (σ.hom (c - ρ.hom w)), Prod.ext ?_ ?_⟩
    · show iV.hom (w + _) = v
      rw [map_add, h1, add_zero, hw]
    · show ρ.hom (w + _) = c
      rw [map_add, h2]
      abel
  have : IsIso S₁.g := isIso_of_mono_of_epi _
  let A : F.obj (TopCat.of ↥(U ∩ V)) ≃ₗ[R] R × R :=
    ((asIso S₁.g ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans (LinearEquiv.prodCongr eU eV)
  let B : (F.obj (TopCat.of ↥V) × F.obj (TopCat.of C)) ≃ₗ[R] R × R := LinearEquiv.prodCongr eV eC
  have hΨi : Function.Injective Ψ := by
    have hinj' : Function.Injective (B.toLinearMap ∘ₗ Ψ ∘ₗ A.symm.toLinearMap) :=
      OrzechProperty.injective_of_surjective_endomorphism _
        (B.surjective.comp (hΨs.comp A.symm.surjective))
    intro x y hxy
    apply A.injective
    apply hinj'
    change B (Ψ (A.symm (A x))) = B (Ψ (A.symm (A y)))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hxy]
  intro x
  obtain ⟨w, hw₁, hw₂⟩ := hsurj x 0
  have hw : w = a.hom (σ.hom (ρ.hom w)) := by
    refine hΨi (Prod.ext ?_ ?_)
    · show iV.hom w = iV.hom _
      rw [hw₂, h1]
    · show ρ.hom w = ρ.hom _
      rw [h2]
  refine ⟨σ.hom (ρ.hom w), ?_⟩
  have e : F.map (subspaceInclusion (Set.inter_subset_left : U ∩ V' ⊆ U)) = a ≫ iU := by
    rw [← F.map_comp]
    rfl
  show (F.map (subspaceInclusion (Set.inter_subset_left : U ∩ V' ⊆ U))).hom (σ.hom (ρ.hom w)) = x
  rw [e]
  show iU.hom (a.hom _) = x
  rw [← hw, hw₁]

/-- Let `U` and `V'` be open subsets of a space with path-connected intersection, such that `U`
and `U ∩ V'` have first homology free of rank one and no homology in degrees at least two, and
`V'` has no homology in positive degrees.  If the inclusion of `U ∩ V'` into `U` is surjective
on first homology, then `U ∪ V'` has no homology in positive degrees. -/
theorem isZero_union_of_surjective_map_subspaceInclusion {U V' : Set S} (hU : IsOpen U)
    (hV' : IsOpen V') [PathConnectedSpace ↥(U ∩ V')]
    (zU : ∀ n, 2 ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).obj (TopCat.of ↥U)))
    (zV' : ∀ n, 1 ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).obj (TopCat.of ↥V')))
    (zW : ∀ n, 2 ≤ n → IsZero
      (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).obj (TopCat.of ↥(U ∩ V'))))
    (eU : ((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of ↥U) ≃ₗ[R] R)
    (eW : ((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).obj (TopCat.of ↥(U ∩ V'))
      ≃ₗ[R] R)
    (hφ : Function.Surjective (((singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G).map
      (subspaceInclusion (Set.inter_subset_left : U ∩ V' ⊆ U))).hom) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) (n + 1)).obj G).obj
      (TopCat.of ↥(U ∪ V'))) := by
  let F : TopCat.{w} ⥤ ModuleCat.{max w v} R :=
    (singularHomologyFunctor (ModuleCat.{max w v} R) 1).obj G
  let φ := F.map (subspaceInclusion (Set.inter_subset_left : U ∩ V' ⊆ U))
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · -- degree one: the classes of `U` die in the union, and so does everything
    have hφe : Epi φ := (ModuleCat.epi_iff_surjective _).2 hφ
    have hjU : F.map (subspaceInclusion (Set.subset_union_left : U ⊆ U ∪ V')) = 0 := by
      rw [← cancel_epi φ, comp_zero]
      have e : φ ≫ F.map (subspaceInclusion (Set.subset_union_left : U ⊆ U ∪ V'))
          = F.map (subspaceInclusion (Set.inter_subset_right : U ∩ V' ⊆ V'))
            ≫ F.map (subspaceInclusion (Set.subset_union_right : V' ⊆ U ∪ V')) := by
        rw [← F.map_comp, ← F.map_comp]
        rfl
      rw [e, (zV' 1 le_rfl).eq_of_tgt
        (F.map (subspaceInclusion (Set.inter_subset_right : U ∩ V' ⊆ V'))) 0, zero_comp]
    have hdesc : biprod.desc (F.map (subspaceInclusion (Set.subset_union_left : U ⊆ U ∪ V')))
        (-F.map (subspaceInclusion (Set.subset_union_right : V' ⊆ U ∪ V'))) = 0 := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc, comp_zero, hjU]
      · rw [biprod.inr_desc, comp_zero]
        exact (zV' 1 le_rfl).eq_of_src _ _
    have hδm : Mono (unionMayerVietorisδ G U V' hU hV' 0) :=
      (unionMayerVietoris_exact₃ G U V' hU hV' 0).mono_g hdesc
    have hδ0 : unionMayerVietorisδ G U V' hU hV' 0 = 0 := by
      rw [← cancel_mono ((TopCat.of ↥(U ∩ V')).singularHomology₀ε G), zero_comp]
      exact unionMayerVietorisδ_comp_singularHomology₀ε G U V' hU hV'
    exact IsZero.of_mono_eq_zero _ hδ0
  · -- degree two: the connecting morphism is injective and dies in `U`
    have hδm : Mono (unionMayerVietorisδ G U V' hU hV' 1) :=
      mono_unionMayerVietorisδ G U V' hU hV' 1 (zU 2 le_rfl) (zV' 2 (by norm_num))
    have hφi : Function.Injective φ.hom := by
      have hinj' : Function.Injective (eU.toLinearMap ∘ₗ φ.hom ∘ₗ eW.symm.toLinearMap) :=
        OrzechProperty.injective_of_surjective_endomorphism _
          (eU.surjective.comp (hφ.comp eW.symm.surjective))
      intro x y hxy
      apply eW.injective
      apply hinj'
      change eU (φ.hom (eW.symm (eW x))) = eU (φ.hom (eW.symm (eW y)))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hxy]
    have hφm : Mono φ := (ModuleCat.mono_iff_injective _).2 hφi
    have hδ0 : unionMayerVietorisδ G U V' hU hV' 1 = 0 := by
      rw [← cancel_mono φ, zero_comp]
      have h := congrArg (fun f => f ≫ biprod.fst) (unionMayerVietorisδ_comp_lift G U V' hU hV' 1)
      simpa only [Category.assoc, biprod.lift_fst, zero_comp] using h
    exact IsZero.of_mono_eq_zero _ hδ0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := mono_unionMayerVietorisδ G U V' hU hV' (m + 1) (zU _ (by omega)) (zV' _ (by omega))
    exact (zW (m + 1) (by omega)).of_mono (unionMayerVietorisδ G U V' hU hV' (m + 1))

end Union

end SingularHomology
