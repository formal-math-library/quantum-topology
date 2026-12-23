/-
The families of vector spaces on the vertices of a graph as a finite semisimple category.
-/
import Canon.Lemmas.Ostrik.Existence.GraphTrace
import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.DiscreteFamily

/-!
# The simple families on the vertices of a graph

The families with a line at one vertex form a Schur family of the category of families of
finite-dimensional vector spaces, and the endofunctor of a graph takes the one at `i` to an object
with one copy of the one at each neighbour of `i`.

* `TensorCat.Ostrik.GraphModule.homOrthogonal_vertexObj`,
  `TensorCat.Ostrik.GraphModule.exists_smul_id_vertexObj`,
  `TensorCat.Ostrik.GraphModule.id_vertexObj_ne_zero`,
  `TensorCat.Ostrik.GraphModule.nonempty_decomposition_vertexObj`: the Schur family.
* `TensorCat.Ostrik.GraphModule.isFiniteAbelian_fam`, `TensorCat.Ostrik.GraphModule.isSemisimple_fam`:
  the category is finite and semisimple.
* `TensorCat.Ostrik.GraphModule.finrank_graphFunctor_vertexObj`: the table of the endofunctor.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

namespace TensorCat.Ostrik.GraphModule

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The dimensions of the families with a line at one vertex. -/
theorem finrank_vertexObj (i w : I) :
    Module.finrank ℂ ((vertexObj i).obj ⟨w⟩) = if w = i then 1 else 0 := by
  change Module.finrank ℂ ({_u : Unit // w = i} → ℂ) = _
  rw [Module.finrank_pi]
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨(), h⟩, fun _ => rfl⟩
  · have : IsEmpty {_u : Unit // w = i} := ⟨fun a => h a.2⟩
    exact Fintype.card_eq_zero

omit [DecidableEq I] in
/-- The dimension of a space of morphisms of families. -/
theorem finrank_fam_hom (x y : Fam I) :
    Module.finrank ℂ (x ⟶ y) =
      ∑ w, Module.finrank ℂ (x.obj ⟨w⟩) * Module.finrank ℂ (y.obj ⟨w⟩) := by
  rw [((discreteHomLinearEquiv (k := ℂ) x y).trans
    (LinearEquiv.piCongrRight fun w => fgHomLinearEquiv ℂ (x.obj ⟨w⟩) (y.obj ⟨w⟩))).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun w _ => Module.finrank_linearMap ℂ ℂ _ _

omit [DecidableEq I] in
/-- The spaces of morphisms of families are finite-dimensional. -/
theorem finite_fam_hom (x y : Fam I) : Module.Finite ℂ (x ⟶ y) :=
  Module.Finite.equiv ((discreteHomLinearEquiv (k := ℂ) x y).trans
    (LinearEquiv.piCongrRight fun w => fgHomLinearEquiv ℂ (x.obj ⟨w⟩) (y.obj ⟨w⟩))).symm

/-- The morphisms between two families with lines at vertices. -/
theorem finrank_hom_vertexObj (i j : I) :
    Module.finrank ℂ (vertexObj i ⟶ vertexObj j) = if i = j then 1 else 0 := by
  rw [finrank_fam_hom, Finset.sum_eq_single i]
  · rw [finrank_vertexObj, finrank_vertexObj, if_pos rfl, one_mul]
  · intro w _ hw
    rw [finrank_vertexObj, if_neg hw, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Different vertices give Hom-orthogonal families. -/
theorem homOrthogonal_vertexObj : HomOrthogonal (vertexObj (I := I)) := fun i j hij => by
  have := finite_fam_hom (vertexObj i) (vertexObj j)
  exact Module.finrank_zero_iff.1 ((finrank_hom_vertexObj i j).trans (if_neg hij))

/-- The identity of a family with a line at a vertex is not zero. -/
theorem id_vertexObj_ne_zero (i : I) : 𝟙 (vertexObj i) ≠ 0 := by
  intro h
  have hall : ∀ f : vertexObj i ⟶ vertexObj i, f = 0 := fun f => by
    rw [← Category.comp_id f, h, comp_zero]
  have : Subsingleton (vertexObj i ⟶ vertexObj i) := ⟨fun f g => by rw [hall f, hall g]⟩
  have h1 := finrank_hom_vertexObj i i
  rw [Module.finrank_zero_of_subsingleton, if_pos rfl] at h1
  exact zero_ne_one h1

/-- The endomorphisms of a family with a line at a vertex are scalars. -/
theorem exists_smul_id_vertexObj (i : I) (f : vertexObj i ⟶ vertexObj i) :
    ∃ r : ℂ, f = r • 𝟙 (vertexObj i) := by
  have h1 := (finrank_hom_vertexObj i i).trans (if_pos rfl)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one h1 (id_vertexObj_ne_zero i) f
  exact ⟨r, hr.symm⟩

/-- A morphism between families with lines at vertices is zero or an isomorphism. -/
theorem eq_zero_or_isIso_vertexObj (i j : I) (f : vertexObj i ⟶ vertexObj j) :
    f = 0 ∨ IsIso f := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨r, rfl⟩ := exists_smul_id_vertexObj i f
    rcases eq_or_ne r 0 with rfl | hr
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr ⟨r⁻¹ • 𝟙 _, by simp [smul_smul, inv_mul_cancel₀ hr],
        by simp [smul_smul, mul_inv_cancel₀ hr]⟩
  · exact Or.inl ((homOrthogonal_vertexObj hij).elim f 0)

/-- Every family is a finite direct sum of families with lines at vertices. -/
theorem exists_bicone_vertexObj (x : Fam I) :
    ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => vertexObj (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (x ≅ b.pt) := by
  obtain ⟨n, c, hc⟩ := exists_fin_map_card_fiber fun w => Module.finrank ℂ (x.obj ⟨w⟩)
  obtain ⟨b, hb, ⟨e⟩⟩ := fgModuleCat_discrete_exists_bicone ℂ (fun a => vertexObj (c a)) x
    fun q => by
      simp only [finrank_vertexObj, ← hc q, eq_comm (a := q)]
  exact ⟨n, c, b, hb, ⟨e.symm⟩⟩

/-- Every family has a decomposition into families with lines at vertices. -/
theorem nonempty_decomposition_vertexObj (x : Fam I) :
    Nonempty (Decomposition vertexObj x) := by
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_vertexObj x
  exact ⟨{ n := n
           idx := c
           ι := fun j => b.ι j ≫ e.inv
           π := fun j => e.hom ≫ b.π j
           ι_π := fun j => by simp
           ι_π_ne := fun j j' h => by simp [bicone_ι_π_ne b h]
           total := by
             have h := congrArg (fun f => e.hom ≫ f ≫ e.inv) (Limits.IsBilimit.total hb)
             simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h }⟩

/-- The families on finitely many vertices form a semisimple category. -/
theorem isSemisimple_fam : IsSemisimple (Fam I) :=
  SemisimpleAbelian.isSemisimple_of_family vertexObj eq_zero_or_isIso_vertexObj
    exists_bicone_vertexObj

/-- The families on finitely many vertices form a finite abelian category. -/
theorem isFiniteAbelian_fam : IsFiniteAbelian ℂ (Fam I) := by
  have := fgModuleCat_hasFiniteBiproducts ℂ
  have := discrete_functor_hasFiniteBiproducts I (FGModuleCat.{0} ℂ)
  let e := Fintype.equivFin I
  refine SemisimpleAbelian.isFiniteAbelian_of_schur ℂ (· ∈ Set.range vertexObj)
    (SemisimpleAbelian.schur_range_of_family vertexObj eq_zero_or_isIso_vertexObj)
    (fun S T _ _ => finite_fam_hom S T)
    (SemisimpleAbelian.forall_bicone_range_of_family vertexObj exists_bicone_vertexObj)
    (fun a => vertexObj (e.symm a)) fun A hA => ?_
  obtain ⟨i, rfl⟩ := hA
  exact Or.inr ⟨e i, ⟨eqToIso (by rw [e.symm_apply_apply])⟩⟩

variable (Gr : SimpleGraph I) [DecidableRel Gr.Adj]

/-- The table of the endofunctor of a graph: the adjacency matrix. -/
theorem finrank_graphFunctor_vertexObj (i j : I) :
    Module.finrank ℂ ((graphFunctor Gr).obj (vertexObj i) ⟶ vertexObj j) =
      if Gr.Adj i j then 1 else 0 := by
  rw [finrank_fam_hom, Finset.sum_eq_single j]
  · rw [finrank_vertexObj, if_pos rfl, mul_one]
    change Module.finrank ℂ (∀ v : {v // Gr.Adj v j}, (vertexObj i).obj ⟨v.1⟩) = _
    rw [Module.finrank_pi_fintype]
    simp only [finrank_vertexObj]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i, h⟩ : {v // Gr.Adj v j})]
      · rw [if_pos rfl]
      · exact fun v _ hv => if_neg fun h' => hv (Subtype.ext h')
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · exact Finset.sum_eq_zero fun v _ => if_neg fun h' : (v : I) = i => h (h' ▸ v.2)
  · intro w _ hw
    rw [finrank_vertexObj, if_neg hw, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end TensorCat.Ostrik.GraphModule
