/-
Laws of the operations on the chains on moduli spaces of open surfaces.
-/
import Canon.StatementNotions.OpenModuli.ChainOperations

/-!
# Laws of the operations on the chains on moduli spaces of open surfaces

All laws follow from those of the chains on classes of families.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceChains

open OrientedFamily TwistedSimplex

variable {L : Type u} {K : Type u} [CommRing K] {d : ℤ} {α α' α'' β β' β'' γ γ' δ : OpenBoundary L}
  {m n : ℤ} {k : ℕ}

theorem negOnePow_smul (k : ℤ) (x : SurfaceChains (det K d α β)) :
    k.negOnePow • x = ((k.negOnePow : ℤ) : K) • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

theorem equiv_comp (g : SurfaceChains (det K d β γ)) (f : SurfaceChains (det K d α β)) :
    equiv K d α γ (comp K d α β γ g f) =
      ((surfaceCategory L).comp α β γ).cross K d (equiv K d β γ g) (equiv K d α β f) :=
  (isCompatible_isComposite α β γ).isProductMap_iff.1
    (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 g f

theorem equiv_union (f : SurfaceChains (det K d α α')) (g : SurfaceChains (det K d β β')) :
    equiv K d (α.union β) (α'.union β') (union K d α α' β β' f g) =
      ((surfaceCategory L).union α α' β β').cross K d (equiv K d α α' f) (equiv K d β β' g) :=
  (isCompatible_isUnion α α' β β').isProductMap_iff.1
    (existsUnique_isProductMap_isUnion K d α α' β β').choose_spec.1 f g

theorem equiv_strips (e : BoundaryIso α.1 β.1) :
    equiv K d α β (strips K d e) = (surfaceCategory L).stripChain K d e := by
  obtain ⟨x, hx, h⟩ := (existsUnique_isStrip K d e).choose_spec.1
  exact (congrArg _ h.symm).trans ((equiv_surfaceChain x).trans hx.toChain_eq)

theorem toChain_mem (x : TwistedSimplex (det K d α β) k m) :
    x.toChain ∈ ((surfaceCategory L).hom α β).ofDegree K d (k + m) := by
  obtain ⟨o, r, h⟩ := x.exists_line_eq
  rw [toChain_eq h]
  by_cases he : m = d * x.1.degree
  · have h' := OrientedSimplicialSet.chain_mem (K := K) (d := d) (cls ⟨x.1, o⟩)
    rw [degree_cls] at h'
    exact Submodule.smul_mem _ r ((congrArg (fun j : ℤ => OrientedSimplicialSet.chain K d _ ∈
      ((surfaceCategory L).hom α β).ofDegree K d (k + j)) he).mpr h')
  · rw [eq_zero_of_ne h he, zero_smul]
    exact zero_mem _

theorem ofDegree_eq_comap (α β : OpenBoundary L) (m : ℤ) : ofDegree (det K d α β) m =
    (((surfaceCategory L).hom α β).ofDegree K d m).comap (equiv K d α β).toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨n, e, x, rfl, rfl⟩
    exact (congrArg (· ∈ ((surfaceCategory L).hom α β).ofDegree K d _) (equiv_surfaceChain x)).mpr
      (toChain_mem x)
  · have h := OrientedSimplicialSet.mem_of_mem_ofDegree (equiv K d α β).symm.toLinearMap
      (ofDegree (det K d α β) m) (fun n σ hσ => ?_) hx
    · simpa using h
    · obtain ⟨x, rfl⟩ := cls_surjective σ
      rw [degree_cls] at hσ
      exact Submodule.subset_span ⟨n, _, ofOriented x, hσ, ofClassChains_chain x⟩

theorem mem_ofDegree_iff {x : SurfaceChains (det K d α β)} : x ∈ ofDegree (det K d α β) m ↔
    equiv K d α β x ∈ ((surfaceCategory L).hom α β).ofDegree K d m := by
  rw [ofDegree_eq_comap]
  rfl

theorem comp_mem {g : SurfaceChains (det K d β γ)} {f : SurfaceChains (det K d α β)}
    (hg : g ∈ ofDegree (det K d β γ) m) (hf : f ∈ ofDegree (det K d α β) n) :
    comp K d α β γ g f ∈ ofDegree (det K d α γ) (m + n) := by
  rw [mem_ofDegree_iff, equiv_comp]
  exact OrientedPairing.cross_mem _ (mem_ofDegree_iff.1 hg) (mem_ofDegree_iff.1 hf)

theorem boundary_comp {g : SurfaceChains (det K d β γ)} (hg : g ∈ ofDegree (det K d β γ) m)
    (f : SurfaceChains (det K d α β)) : boundary (det K d α γ) (comp K d α β γ g f) =
      comp K d α β γ (boundary (det K d β γ) g) f +
        m.negOnePow • comp K d α β γ g (boundary (det K d α β) f) :=
  (equiv K d α γ).injective (by
    rw [negOnePow_smul]
    simp only [equiv_boundary, equiv_comp, map_add, map_smul]
    exact OrientedPairing.boundary_cross _ (mem_ofDegree_iff.1 hg) _)

theorem union_mem {f : SurfaceChains (det K d α α')} {g : SurfaceChains (det K d β β')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg : g ∈ ofDegree (det K d β β') n) :
    union K d α α' β β' f g ∈ ofDegree (det K d (α.union β) (α'.union β')) (m + n) := by
  rw [mem_ofDegree_iff, equiv_union]
  exact OrientedPairing.cross_mem _ (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg)

theorem boundary_union {f : SurfaceChains (det K d α α')} (hf : f ∈ ofDegree (det K d α α') m)
    (g : SurfaceChains (det K d β β')) :
    boundary (det K d (α.union β) (α'.union β')) (union K d α α' β β' f g) =
      union K d α α' β β' (boundary (det K d α α') f) g +
        m.negOnePow • union K d α α' β β' f (boundary (det K d β β') g) :=
  (equiv K d (α.union β) (α'.union β')).injective (by
    rw [negOnePow_smul, equiv_boundary, equiv_union, map_add, map_smul, equiv_union, equiv_union,
      equiv_boundary, equiv_boundary]
    exact OrientedPairing.boundary_cross _ (mem_ofDegree_iff.1 hf) _)

theorem strips_mem (e : BoundaryIso α.1 β.1) : strips K d e ∈ ofDegree (det K d α β) 0 := by
  rw [mem_ofDegree_iff, equiv_strips]
  exact (surfaceCategory L).stripChain_mem e

theorem boundary_strips (e : BoundaryIso α.1 β.1) : boundary (det K d α β) (strips K d e) = 0 :=
  (equiv K d α β).injective (by
    rw [equiv_boundary, equiv_strips, (surfaceCategory L).boundary_stripChain, map_zero])

theorem comp_strips_refl (f : SurfaceChains (det K d α β)) :
    comp K d α α β f (strips K d (.refl α.1)) = f :=
  (equiv K d α β).injective (by
    rw [equiv_comp, equiv_strips]
    exact Category.id_comp (obj := OrientedCategory.ChainCategory (surfaceCategory L) K d)
      (X := ⟨α⟩) (Y := ⟨β⟩) _)

theorem strips_refl_comp (f : SurfaceChains (det K d α β)) :
    comp K d α β β (strips K d (.refl β.1)) f = f :=
  (equiv K d α β).injective (by
    rw [equiv_comp, equiv_strips]
    exact Category.comp_id (obj := OrientedCategory.ChainCategory (surfaceCategory L) K d)
      (X := ⟨α⟩) (Y := ⟨β⟩) _)

theorem comp_assoc (h : SurfaceChains (det K d γ δ)) (g : SurfaceChains (det K d β γ))
    (f : SurfaceChains (det K d α β)) :
    comp K d α β δ (comp K d β γ δ h g) f = comp K d α γ δ h (comp K d α β γ g f) :=
  (equiv K d α δ).injective (by
    simp only [equiv_comp]
    exact (surfaceCategory L).comp_cross_assoc _ _ _)

theorem strips_comp_strips (e : BoundaryIso α.1 β.1) (f : BoundaryIso β.1 γ.1) :
    comp K d α β γ (strips K d f) (strips K d e) = strips K d (e.trans f) :=
  (equiv K d α γ).injective (by
    rw [equiv_comp, equiv_strips, equiv_strips, equiv_strips]
    exact (surfaceCategory L).comp_stripChain_stripChain e f)

theorem union_strips (e : BoundaryIso α.1 γ.1) (f : BoundaryIso β.1 δ.1) :
    union K d α γ β δ (strips K d e) (strips K d f) =
      strips (α := α.union β) (β := γ.union δ) K d (e.union f) :=
  (equiv K d (α.union β) (γ.union δ)).injective (by
    rw [equiv_union, equiv_strips, equiv_strips, equiv_strips]
    exact (surfaceCategory L).union_stripChain e f)

variable (K d) in
theorem union_strips_refl (α β : OpenBoundary L) :
    union K d α α β β (strips K d (.refl α.1)) (strips K d (.refl β.1)) =
      strips (α := α.union β) (β := α.union β) K d (.refl _) := by
  rw [union_strips, BoundaryIso.union_refl_refl]

theorem comp_strips_symm (e : BoundaryIso α.1 β.1) :
    comp K d α β α (strips K d e.symm) (strips K d e) = strips K d (.refl α.1) := by
  rw [strips_comp_strips, BoundaryIso.self_trans_symm]

variable (K d) in
theorem comp_strips_swap (α β : OpenBoundary L) :
    comp K d (α.union β) (β.union α) (α.union β) (strips K d (.swap β.1 α.1))
      (strips K d (.swap α.1 β.1)) = strips K d (.refl _) := by
  rw [strips_comp_strips, BoundaryIso.swap_trans_swap]

variable (K d) in
theorem comp_strips_assoc (α β γ δ : OpenBoundary L) :
    comp K d (((α.union β).union γ).union δ) ((α.union (β.union γ)).union δ)
        (α.union (β.union (γ.union δ)))
        (comp K d ((α.union (β.union γ)).union δ) (α.union ((β.union γ).union δ))
          (α.union (β.union (γ.union δ)))
          (union K d α α ((β.union γ).union δ) (β.union (γ.union δ)) (strips K d (.refl α.1))
            (strips K d (.assoc β.1 γ.1 δ.1))) (strips K d (.assoc α.1 (β.union γ).1 δ.1)))
        (union K d ((α.union β).union γ) (α.union (β.union γ)) δ δ (strips K d (.assoc α.1 β.1 γ.1))
          (strips K d (.refl δ.1))) =
      comp K d (((α.union β).union γ).union δ) ((α.union β).union (γ.union δ))
        (α.union (β.union (γ.union δ))) (strips K d (.assoc α.1 β.1 (γ.union δ).1))
        (strips K d (.assoc (α.union β).1 γ.1 δ.1)) := by
  rw [union_strips, union_strips, strips_comp_strips, strips_comp_strips, strips_comp_strips]
  exact congrArg _ ((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.assoc_pentagon)

variable (K d) in
theorem comp_strips_assoc_swap (α β γ : OpenBoundary L) :
    comp K d ((α.union β).union γ) (α.union (β.union γ)) (β.union (γ.union α))
        (comp K d (α.union (β.union γ)) ((β.union γ).union α) (β.union (γ.union α))
          (strips K d (.assoc β.1 γ.1 α.1)) (strips K d (.swap α.1 (β.union γ).1)))
        (strips K d (.assoc α.1 β.1 γ.1)) =
      comp K d ((α.union β).union γ) ((β.union α).union γ) (β.union (γ.union α))
        (comp K d ((β.union α).union γ) (β.union (α.union γ)) (β.union (γ.union α))
          (union K d β β (α.union γ) (γ.union α) (strips K d (.refl β.1))
            (strips K d (.swap α.1 γ.1))) (strips K d (.assoc β.1 α.1 γ.1)))
        (union K d (α.union β) (β.union α) γ γ (strips K d (.swap α.1 β.1))
          (strips K d (.refl γ.1))) := by
  rw [union_strips, union_strips, strips_comp_strips, strips_comp_strips, strips_comp_strips,
    strips_comp_strips]
  exact congrArg _ (((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.swap_hexagon).trans
    (BoundaryIso.trans_assoc _ _ _))

theorem comp_union {f : SurfaceChains (det K d α α')} (f' : SurfaceChains (det K d α' α''))
    (g : SurfaceChains (det K d β β')) {g' : SurfaceChains (det K d β' β'')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg' : g' ∈ ofDegree (det K d β' β'') n) :
    comp K d (α.union β) (α'.union β') (α''.union β'') (union K d α' α'' β' β'' f' g')
      (union K d α α' β β' f g) = (m * n).negOnePow •
        union K d α α'' β β'' (comp K d α α' α'' f' f) (comp K d β β' β'' g' g) :=
  (equiv K d (α.union β) (α''.union β'')).injective (by
    rw [negOnePow_smul, equiv_comp, equiv_union, equiv_union, map_smul, equiv_union, equiv_comp,
      equiv_comp]
    exact (surfaceCategory L).comp_union _ _ (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg'))

theorem comp_union_assoc (f : SurfaceChains (det K d α α')) (g : SurfaceChains (det K d β β'))
    (h : SurfaceChains (det K d γ γ')) :
    comp K d ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))
        (strips K d (.assoc α'.1 β'.1 γ'.1))
        (union K d (α.union β) (α'.union β') γ γ' (union K d α α' β β' f g) h) =
      comp K d ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))
        (union K d α α' (β.union γ) (β'.union γ') f (union K d β β' γ γ' g h))
        (strips K d (.assoc α.1 β.1 γ.1)) :=
  (equiv K d ((α.union β).union γ) (α'.union (β'.union γ'))).injective (by
    rw [equiv_comp, equiv_union, equiv_union, equiv_strips, equiv_comp, equiv_union, equiv_union,
      equiv_strips]
    exact (surfaceCategory L).comp_union_assoc _ _ _)

theorem comp_union_swap {f : SurfaceChains (det K d α α')} {g : SurfaceChains (det K d β β')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg : g ∈ ofDegree (det K d β β') n) :
    comp K d (α.union β) (α'.union β') (β'.union α') (strips K d (.swap α'.1 β'.1))
        (union K d α α' β β' f g) = (m * n).negOnePow •
      comp K d (α.union β) (β.union α) (β'.union α') (union K d β β' α α' g f)
        (strips K d (.swap α.1 β.1)) :=
  (equiv K d (α.union β) (β'.union α')).injective (by
    rw [negOnePow_smul, equiv_comp, equiv_union, equiv_strips, map_smul, equiv_comp, equiv_union,
      equiv_strips]
    exact (surfaceCategory L).comp_union_swap (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg))

theorem comp_union_empty (f : SurfaceChains (det K d α β)) :
    comp K d ((OpenBoundary.empty L).union α) ((OpenBoundary.empty L).union β) β
        (strips K d β.emptyUnion) (union K d (.empty L) (.empty L) α β (strips K d (.refl _)) f) =
      comp K d ((OpenBoundary.empty L).union α) α β f (strips K d α.emptyUnion) :=
  (equiv K d ((OpenBoundary.empty L).union α) β).injective (by
    rw [equiv_comp, equiv_union, equiv_strips, equiv_strips, equiv_comp, equiv_strips]
    exact (surfaceCategory L).comp_union_empty _)

end StatementNotions.OpenModuli.SurfaceChains
