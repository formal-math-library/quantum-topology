import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.ProductSubspace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EndLifting

/-!
# Classes of bordisms between thickenings

The paths of objects inside the products with the range of one embedding are the canonical paths
of thickenings. Hence, once the ends of elements can be moved, every class between thickenings
is, up to the canonical isomorphisms, the class of an element whose ends are thickenings by the
same embeddings, and two such elements of one class are joined by paths of elements whose ends
stay such thickenings, only the intervals moving.

## Main definitions

* `Canon.Bordism.endThickenings`: the subspaces of the thickenings by two given embeddings.

## Main results

* `Canon.Bordism.pathsIn_thickeningHom`, `Canon.Bordism.eq_thickeningHom_of_pathsIn`
* `Canon.Bordism.exists_edgeClass_thickening`
* `Canon.Bordism.eqvGen_isEdgeIn_of_thickeningObjIso_comm`
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

open PathGroupoid

attribute [local instance] kanComplex_pBordOfDim

variable {d : ℕ} {M N : ClosedManifold d}

section Paths

variable {A : MultiSimplex 1} {e : M.carrier → ℕ → ℝ}
  {v w : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, op A)) _⦋0⦌}

/-- A path inside the products with the range of an embedding is the thickening of the constant
family of this embedding. -/
theorem isThickeningPath_of_mem_productSubcomplex (hv : IsThickening v M e) {γ : SSet.Edge v w}
    (h : γ.edge ∈ (productSubcomplex (d + 1) (SegalGamma.mk 1, op A) fun _ ↦ range e).obj _) :
    IsThickeningPath e e γ :=
  ⟨γ.edge.intervals, fun _ ↦ e, IsEmbeddingFamily.of_isSmoothEmbedding hv.1,
    BordismFamilyOfDim.ext rfl (funext fun β ↦ h β), rfl, rfl⟩

/-- The canonical class between thickenings by one embedding runs inside the products with its
range. -/
theorem pathsIn_thickeningHom (hv : IsThickening v M e) (hw : IsThickening w M e) :
    pathsIn (productSubcomplex (d + 1) (SegalGamma.mk 1, op A) fun _ ↦ range e)
      (thickeningHom hv hw) := by
  let u := simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1
  let π : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ 0
  obtain ⟨γ, hγ, hγe⟩ := exists_isThickeningPath_of_family hv hw
    (I := (IntervalGrid.reindex (b := ⦋0⦌) v.intervals (fun _ ↦ OrderHom.id) π).combine
      (IntervalGrid.reindex (b := ⦋0⦌) w.intervals (fun _ ↦ OrderHom.id) π) u)
    (IsEmbeddingFamily.of_isSmoothEmbedding (l := 1) hv.1) rfl rfl
    (by rw [IntervalGrid.reindex_combine, IntervalGrid.combine_of_zero _ _ fun s ↦ by
      simp [u, simplexCoord, map_const_eq_vertex, stdSimplex.vertex]]
        exact IntervalGrid.reindex_to_point v.intervals _ π)
    (by rw [IntervalGrid.reindex_combine, IntervalGrid.combine_of_one _ _ fun s ↦ by
      simp [u, simplexCoord, map_const_eq_vertex, stdSimplex.vertex]]
        exact IntervalGrid.reindex_to_point w.intervals _ π)
  rw [← hγ.cls_eq_thickeningHom hv hw]
  refine pathsIn_cls ?_
  rw [hγe]
  exact fun _ ↦ rfl

/-- A class of paths inside the products with the range of an embedding is the canonical one. -/
theorem eq_thickeningHom_of_pathsIn (hv : IsThickening v M e) (hw : IsThickening w M e)
    {f : vertex v ⟶ vertex w}
    (h : pathsIn (productSubcomplex (d + 1) (SegalGamma.mk 1, op A) fun _ ↦ range e) f) :
    f = thickeningHom hv hw := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact (isThickeningPath_of_mem_productSubcomplex hv hγ).cls_eq_thickeningHom hv hw

end Paths

open SimplicialSpace (HomotopyCategory EndLifting IsEdgeIn)
open SimplicialSpace.HomotopyCategory (edgeClass)

/-- The subspaces of the objects of the bordisms in one direction whose members are products of
the range of `e₀`, respectively of `e₁`, with the box. -/
def endThickenings (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) :
    Fin 2 → (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌).Subcomplex :=
  ![productSubcomplex (d + 1) _ fun _ ↦ range e₀, productSubcomplex (d + 1) _ fun _ ↦ range e₁]

instance (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) (i : Fin 2) :
    SSet.KanComplex (endThickenings e₀ e₁ i).toSSet :=
  Fin.forall_fin_two (p := fun i ↦ SSet.KanComplex (endThickenings e₀ e₁ i).toSSet).2
    ⟨kanComplex_productSubcomplex _ _, kanComplex_productSubcomplex _ _⟩ i

variable {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ}
  {hX : ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).IsSegalSpace}
  [∀ a, SSet.KanComplex (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).obj a)]
  {L₁ : EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 1 0}
  (hL₁ : L₁.Preserves (endThickenings e₀ e₁))
  {L₀ : EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 0 1}
  (hL₀ : L₀.Preserves (endThickenings e₀ e₁))

include hL₁ hL₀ in
/-- Every class between thickenings is, up to the canonical isomorphisms, the class of an element
whose ends are thickenings by the same embeddings. -/
theorem exists_edgeClass_thickening
    {x y : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    (hx : IsThickening x M e₀) (hy : IsThickening y N e₁)
    (c : (⟨x⟩ : HomotopyCategory _ hX) ⟶ ⟨y⟩) :
    let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
    ∃ (σ : (P _⦋1⦌) _⦋0⦌)
      (h₀ : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M e₀)
      (h₁ : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N e₁),
      c ≫ (thickeningObjIso (hX := hX) hy h₁).hom =
        (thickeningObjIso (hX := hX) hx h₀).hom ≫ edgeClass hX σ := by
  intro P
  obtain ⟨σ, g₀, g₁, hg₀, hg₁, h⟩ := SimplicialSpace.exists_edgeClass_conj_pathsIn hX hL₁ hL₀
    (x := x) (y := y) hx.mem_productSubcomplex hy.mem_productSubcomplex c
  have h₀ : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M e₀ :=
    isThickening_of_mem_productSubcomplex hx.1 hg₀.mem.2
  have h₁ : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N e₁ :=
    isThickening_of_mem_productSubcomplex hy.1 hg₁.mem.2
  refine ⟨σ, h₀, h₁, ?_⟩
  rw [eq_thickeningHom_of_pathsIn hx h₀ hg₀, eq_thickeningHom_of_pathsIn hy h₁ hg₁] at h
  exact h

include hL₁ hL₀ in
/-- Two elements with thickenings by the same embeddings as ends, whose classes agree up to the
canonical isomorphisms, are joined by paths of elements whose ends stay such thickenings. -/
theorem eqvGen_isEdgeIn_of_thickeningObjIso_comm
    {σ τ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌} :
    let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
    ∀ (h₀ : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ) M e₀)
      (h₁ : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ) N e₁)
      (h₀' : IsThickening ((P.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ) M e₀)
      (h₁' : IsThickening ((P.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ) N e₁),
      edgeClass hX σ ≫ (thickeningObjIso (hX := hX) h₁ h₁').hom =
          (thickeningObjIso (hX := hX) h₀ h₀').hom ≫ edgeClass hX τ →
        Relation.EqvGen (IsEdgeIn (endThickenings e₀ e₁)) σ τ := by
  intro P h₀ h₁ h₀' h₁' h
  let g : ∀ k : Fin 2, vertex ((P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) σ) ⟶
      vertex ((P.vertexMap ⦋1⦌ k).app (op ⦋0⦌) τ) :=
    Fin.cons (thickeningHom h₀ h₀') (Fin.cons (thickeningHom h₁ h₁') finZeroElim)
  exact SimplicialSpace.eqvGen_isEdgeIn_of_edgeClass_comm hX hL₁ hL₀ g
    (Fin.forall_fin_two.2 ⟨pathsIn_thickeningHom h₀ h₀', pathsIn_thickeningHom h₁ h₁'⟩) h

end Canon.Bordism
