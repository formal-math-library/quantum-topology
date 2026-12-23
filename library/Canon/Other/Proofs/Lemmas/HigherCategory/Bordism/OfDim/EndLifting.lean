import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.LastEnd
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.ProductSubspace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalMapPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EndLifting

/-!
# Moving the last end of bordisms in one direction

Trimming, normalising and shrinking is a deformation of each space of bordisms in one direction
after which the last end of an edge moves along every path from a given start with the first end
kept. As only times move, it preserves the subspaces of products with the box.

## Main definitions

* `Canon.Bordism.lastHomotopy`: the deformation.
* `Canon.Bordism.lastEndLifting`: the lifting of paths of the last end.

## Main results

* `Canon.Bordism.preserves_lastEndLifting`: the subspaces of products are preserved.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon.Bordism

variable {D m : ℕ} {K K' : MultiSimplex 1}

/-- The deformation of a space of bordisms in one direction by trimming, normalising and
shrinking at the last interval. -/
noncomputable def lastHomotopy (D m : ℕ) (K : MultiSimplex 1) :
    (PBordOfDim D 1).obj (SegalGamma.mk m, op K) ⊗ Δ[1] ⟶
      (PBordOfDim D 1).obj (SegalGamma.mk m, op K) :=
  homotopyOfParam (fun L x u ↦ BordismFamilyOfDim.lastPath
      (x : BordismFamilyOfDim D 1 m (fun i ↦ (K i).len) L.unop.len) u)
    fun L L' f x u ↦ BordismFamilyOfDim.lastPath_reindex (a := L'.unop) (b := L.unop) x u
      (fun _ ↦ OrderHom.id) f.unop fun _ _ ↦ Iff.rfl

/-- The deformation starts at the identity. -/
theorem ι₀_lastHomotopy : SSet.ι₀ ≫ lastHomotopy D m K = 𝟙 _ :=
  ι₀_homotopyOfParam _ fun L x _ hu ↦ BordismFamilyOfDim.lastPath_eq_self
    (x : BordismFamilyOfDim D 1 m (fun i ↦ (K i).len) L.unop.len) _ hu

/-- The end of the deformation. -/
theorem ι₁_lastHomotopy_app {L : SimplexCategoryᵒᵖ}
    (x : BordismFamilyOfDim D 1 m (fun i ↦ (K i).len) L.unop.len) :
    (SSet.ι₁ ≫ lastHomotopy D m K).app L x = (x.lastPath (.const _ 1) :) :=
  congrArg x.lastPath (ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁
    (X := (PBordOfDim D 1).obj (SegalGamma.mk m, op K)) x s))

/-- The deformations commute with restrictions reflecting the last interval. -/
theorem lastHomotopy_map (u : K' ⟶ K)
    (hu : ∀ i j, (u i).toOrderHom j = Fin.last _ ↔ j = Fin.last _) :
    ((PBordOfDim D 1).levels.obj (SegalGamma.mk m)).map u.op ▷ _ ≫ lastHomotopy D m K' =
      lastHomotopy D m K ≫ ((PBordOfDim D 1).levels.obj (SegalGamma.mk m)).map u.op := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let y : BordismFamilyOfDim D 1 m (fun i ↦ (K i).len) L.unop.len := x.1
  have h := BordismFamilyOfDim.lastPath_reindex (a := L.unop) (b := L.unop) y (edgeParam x.2)
    (fun i ↦ (u i).toOrderHom) (𝟙 _) hu
  rw [TopologicalSimplex.map_id, ContinuousMap.comp_id] at h
  exact h

attribute [local instance] kanComplex_pBordOfDim

/-- The index of the spaces of `a`-strings in one direction. -/
noncomputable abbrev stringIndex : SimplexCategory ⥤ MultiSimplex 1 :=
  MultiSimplicialSpace.directionFunctor 0 fun _ ↦ ⦋0⦌

/-- The last vertex of an edge of strings goes to the last index. -/
theorem stringIndex_last (i : Fin 1) (j : Fin ((stringIndex.obj ⦋0⦌ i).len + 1)) :
    ((stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) i).toOrderHom j = Fin.last _ := by
  obtain rfl := Subsingleton.elim i 0
  rfl

/-- The first vertex of an edge of strings does not go to the last index. -/
theorem stringIndex_zero (i : Fin 1) (j : Fin ((stringIndex.obj ⦋0⦌ i).len + 1)) :
    ((stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) i).toOrderHom j ≠ Fin.last _ := by
  obtain rfl := Subsingleton.elim i 0
  exact (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)

/-- A string of one object has only one index. -/
theorem stringIndex_unique (i : Fin 1) (j : Fin ((stringIndex.obj ⦋0⦌ i).len + 1)) :
    j = Fin.last _ := by
  obtain rfl := Subsingleton.elim i 0
  exact Subsingleton.elim (α := Fin 1) j _

/-- Moving the last end of bordisms in one direction, the first being kept. -/
noncomputable def lastEndLifting (d : ℕ) :
    SimplicialSpace.EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 1 0 where
  edgeHomotopy := lastHomotopy (d + 1) 1 (stringIndex.obj ⦋1⦌)
  objHomotopy := lastHomotopy (d + 1) 1 (stringIndex.obj ⦋0⦌)
  ι₀_edgeHomotopy := ι₀_lastHomotopy
  ι₀_objHomotopy := ι₀_lastHomotopy
  comm := lastHomotopy_map (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) fun i j ↦
    iff_of_true (stringIndex_last i j) (stringIndex_unique i j)
  exists_lift l x γ h₀ := by
    let K₀ := stringIndex.obj ⦋0⦌
    let K := stringIndex.obj ⦋1⦌
    obtain ⟨w, hw⟩ := exists_prism_extension
      (X := (PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, op K₀)) γ
    let x₀ : BordismFamilyOfDim (d + 1) 1 1 (fun i ↦ (K i).len) (⦋l⦌ : SimplexCategory).len :=
      SSet.yonedaEquiv x
    let w' : BordismFamilyOfDim (d + 1) 1 1 (fun i ↦ (K₀ i).len)
      (⦋2 * l + 1⦌ : SimplexCategory).len := w
    have hxw : x₀.reindex some
          (fun i ↦ (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i).toOrderHom) (𝟙 _) =
        w'.reindex some (fun _ ↦ OrderHom.id)
          (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋l⦌))).symm.trans (hw _ _)
    obtain ⟨M', h₁, h₂⟩ := BordismFamilyOfDim.exists_lift_lastEnd (k' := fun i ↦ (K₀ i).len) rfl
      (fun i ↦ (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i).toOrderHom) stringIndex_last
      x₀ w' hxw
    refine ⟨prismInclusion l ≫ SSet.yonedaEquiv.symm M', ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      exact h₁.trans (ι₁_lastHomotopy_app (K := K) (L := op ⦋l⦌) x₀).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      obtain ⟨θ, e⟩ := z
      have hz := hw (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)
      simp only [Equiv.symm_apply_apply] at hz
      have e' := ι₁_lastHomotopy_app (K := K₀) (L := L) (w'.reindex some (fun _ ↦ OrderHom.id)
        (prismJoin (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)))
      exact (h₂ (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)).1.trans
        (e'.symm.trans (congrArg _ hz.symm))
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      obtain ⟨θ, e⟩ := z
      have e' := ι₁_lastHomotopy_app (K := K) (L := L) (x₀.reindex some (fun _ ↦ OrderHom.id)
        (SSet.stdSimplex.objEquiv θ))
      have hx : x.app L θ = (x₀.reindex some (fun _ ↦ OrderHom.id)
          (SSet.stdSimplex.objEquiv θ) :) := by
        conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply x]
        rfl
      refine ((h₂ (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)).2
        (fun i ↦ (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i).toOrderHom)
          stringIndex_zero).trans ?_
      exact congrArg (fun y : BordismFamilyOfDim (d + 1) 1 1 (fun i ↦ (K i).len) L.unop.len ↦
        y.reindex some (fun i ↦ (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i).toOrderHom)
          (𝟙 L.unop)) (e'.symm.trans (congrArg _ hx.symm))

/-- The deformation moves only times, so it preserves products with the box at both ends. -/
theorem preserves_lastEndLifting (d : ℕ) (R₀ R₁ : Fin 1 → Set (ℕ → ℝ)) :
    (lastEndLifting d).Preserves
      ![productSubcomplex (d + 1) (SegalGamma.mk 1, op (stringIndex.obj ⦋0⦌)) R₀,
        productSubcomplex (d + 1) (SegalGamma.mk 1, op (stringIndex.obj ⦋0⦌)) R₁] where
  obj_mem {L} z t hz β := by
    let y : BordismFamilyOfDim (d + 1) 1 1 (fun i ↦ (stringIndex.obj ⦋0⦌ i).len) L.unop.len := z
    have h := BordismFamilyOfDim.part_lastPath_reindex_eq_product (a := L.unop) y (edgeParam t)
      (fun _ ↦ OrderHom.id) (β := β) (S := R₁ β) (by rw [y.reindex_id]; exact hz β)
    rw [BordismFamilyOfDim.reindex_id] at h
    exact h
  edge_mem {L} z t hz β := by
    let y : BordismFamilyOfDim (d + 1) 1 1 (fun i ↦ (stringIndex.obj ⦋1⦌ i).len) L.unop.len := z
    exact BordismFamilyOfDim.part_lastPath_reindex_eq_product (a := L.unop) y (edgeParam t)
      (fun i ↦ (stringIndex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i).toOrderHom) (β := β)
      (S := R₀ β) (hz β)

end Canon.Bordism
