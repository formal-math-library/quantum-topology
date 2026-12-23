import Canon.Geometry.Manifold.StructuredManifold.FamilySite

/-!
# Products of families of structured manifolds with cartesian spaces

The product of two structured cartesian spaces is one, and the product of a submersion with
`d`-dimensional fibres with the identity of a structured cartesian space is a submersion with
`d`-dimensional fibres. A fiberwise open embedding can be paired with a map out of the base.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

open SmallSmoothManifoldCat.Sanity

variable {S : StructuredSite}

/-- The product of two structured cartesian spaces is a structured cartesian space. -/
theorem cartesian_prod {U L : S.Obj} (hU : S.cartesian U) (hL : S.cartesian L) :
    S.cartesian (U ⨯ L) := by
  obtain ⟨n, ⟨e⟩⟩ := (S.cartesian_iff U).1 hU
  obtain ⟨m, ⟨e'⟩⟩ := (S.cartesian_iff L).1 hL
  let i := PreservesLimitPair.iso S.reduction U L ≪≫
    (prodIsProd (S.reduction.obj U) (S.reduction.obj L)).conePointUniqueUpToIso
      (prodFanIsLimit (S.reduction.obj U) (S.reduction.obj L))
  let Φ : Diffeomorph (𝓡 (S.reduction.obj (U ⨯ L)).dim)
      (𝓡 ((S.reduction.obj U).dim + (S.reduction.obj L).dim)) (S.reduction.obj (U ⨯ L))
      (prodObj (S.reduction.obj U) (S.reduction.obj L)) ∞ :=
    { toFun := i.hom
      invFun := i.inv
      left_inv := fun x => DFunLike.congr_fun i.hom_inv_id x
      right_inv := fun y => DFunLike.congr_fun i.inv_hom_id y
      contMDiff_toFun := i.hom.contMDiff
      contMDiff_invFun := i.inv.contMDiff }
  let ψ : Diffeomorph ((𝓡 (S.reduction.obj U).dim).prod (𝓡 (S.reduction.obj L).dim))
      ((𝓡 n).prod (𝓡 m)) (S.reduction.obj U × S.reduction.obj L)
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ∞ :=
    { toEquiv := e.toEquiv.prodCongr e'.toEquiv
      contMDiff_toFun := (e.contMDiff.comp contMDiff_fst).prodMk (e'.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (e.symm.contMDiff.comp contMDiff_fst).prodMk
        (e'.symm.contMDiff.comp contMDiff_snd) }
  refine (S.cartesian_iff _).2 ⟨n + m, ⟨(Φ.trans (prodDiffeo _ _)).trans (ψ.trans ?_)⟩⟩
  exact
    { toEquiv := (prodModelEquiv n m).toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (prodModelEquiv n m).contDiff.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (prodModelEquiv n m).symm.contDiff.contMDiff }

/-- The product of a submersion with `d`-dimensional fibres with the identity of a structured
cartesian space is a submersion with `d`-dimensional fibres. -/
theorem IsSubmersion.prodMap_id {d : ℕ} {M U : S.Obj} {p : M ⟶ U} (hp : S.IsSubmersion d p)
    {L : S.Obj} (hL : S.cartesian L) : S.IsSubmersion d (prod.map p (𝟙 L)) := by
  intro z
  obtain ⟨V, a, W, b, D, e, ha, hz, hb, hD, hW, hfac⟩ := hp (S.reduction.map prod.fst z)
  refine ⟨V ⨯ L, prod.map a (𝟙 L), W ⨯ L, prod.map b (𝟙 L), D,
    prod.mapIso e (Iso.refl L) ≪≫ prod.associator _ _ _, openEmbedding_prod_map_id ha L, ?_,
    openEmbedding_prod_map_id hb L, hD, cartesian_prod hW hL, ?_⟩
  · rw [range_of_isPullback (isPullback_prod_map_id a L) ha]
    exact hz
  · apply prod.hom_ext
    · simp [prod.lift_snd_assoc, hfac]
      erw [prod.lift_fst]
    · simp [prod.lift_snd_assoc]
      erw [prod.lift_snd]

/-- A fiberwise open embedding paired with a map `h` that factors through the base by `k` is a
fiberwise open embedding into the product of the target with the identity. -/
theorem IsFiberwiseOpenEmbedding.lift {M U N V L : S.Obj} {p : M ⟶ U} {q : N ⟶ V} {f : M ⟶ N}
    {g : U ⟶ V} (hf : S.IsFiberwiseOpenEmbedding p q f g) {h : M ⟶ L} {k : U ⟶ L}
    (hk : p ≫ k = h) :
    S.IsFiberwiseOpenEmbedding p (prod.map q (𝟙 L)) (prod.lift f h) (prod.lift g k) := by
  refine ⟨?_, fun T t s hts => ?_⟩
  · apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, Category.assoc, prod.lift_fst, hf.1]
    · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, Category.assoc,
        prod.lift_snd, hk]
  have h₁ := congrArg (fun c => CategoryStruct.comp c prod.fst) hts
  have h₂ := congrArg (fun c => CategoryStruct.comp c prod.snd) hts
  simp only [Category.assoc, prod.map_fst, prod.map_snd, prod.lift_fst, prod.lift_snd,
    Category.comp_id] at h₁ h₂
  obtain ⟨P, a, b, ha, hat, has, huniv⟩ :=
    hf.2 t (s ≫ prod.fst) (by rw [Category.assoc]; exact h₁)
  refine ⟨P, a, b, ha, hat, prod.hom_ext ?_ ?_, fun Z z w hzt hzs => huniv z w hzt ?_⟩
  · rw [Category.assoc, Category.assoc, prod.lift_fst, has]
  · rw [Category.assoc, Category.assoc, prod.lift_snd, h₂, ← Category.assoc, hat, Category.assoc,
      hk]
  · rw [← Category.assoc, hzs, Category.assoc, prod.lift_fst]

end StructuredSite

end Manifold

end
