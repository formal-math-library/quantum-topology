/-
The product of the standard edge and the standard triangle as a chain of three-dimensional space.
-/
import Canon.Lemmas.SingularHomology.ChainIndex
import Canon.Lemmas.SingularHomology.ChainProduct

/-!
# The prism over the standard triangle as a chain of `ℝ³`

The product of the edge `[0, 1]` and the triangle on `0`, `e₀`, `e₁` is a chain of `ℝ × ℝ²`, read
in `ℝ³` with the parameter of the edge first.  Its boundary misses the open prism and it
represents the standard orientation of `ℝ³` at each point of it.

## Main definitions

* `AlgebraicTopology.openPrism`: the open prism.
* `AlgebraicTopology.prismProduct`: the product chain.

## Main results

* `AlgebraicTopology.boundary_prismProduct_mem`: its boundary misses the open prism.
* `AlgebraicTopology.isLocalCycleAt_prismProduct`: it represents the standard orientation there.
-/

open CategoryTheory Simplicial Opposite Set Module SingularSubdivision TupleComplex
open scoped Manifold

noncomputable section

namespace AlgebraicTopology

/-- The open prism over the standard triangle, the coordinate of the edge first. -/
def openPrism : Set (Fin 3 → ℝ) :=
  {v | 0 < v 0 ∧ v 0 < 1 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 1 + v 2 < 1}

/-- The open prism is open. -/
theorem isOpen_openPrism : IsOpen openPrism :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter
          (isOpen_lt ((continuous_apply 1).add (continuous_apply 2)) continuous_const))))

/-- The open prism is connected. -/
theorem isPreconnected_openPrism : _root_.IsPreconnected openPrism := by
  refine Convex.isPreconnected fun u hu v hv a b ha hb hab => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  obtain ⟨g1, g2, g3, g4, g5⟩ := hv
  have key : ∀ s t : ℝ, 0 < s → 0 < t → 0 < a * s + b * t := fun s t hs ht => by
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, ht]
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · exact key _ _ h1 g1
  · nlinarith [key (1 - u 0) (1 - v 0) (by linarith) (by linarith)]
  · exact key _ _ h3 g3
  · exact key _ _ h4 g4
  · nlinarith [key (1 - (u 1 + u 2)) (1 - (v 1 + v 2)) (by linarith) (by linarith)]

/-- The vertices of the standard edge in the line. -/
def edgePoints : Fin 2 → ℝ :=
  ![0, 1]

/-- The vertices of the standard triangle in the plane. -/
def trianglePoints : Fin 3 → Fin 2 → ℝ :=
  ![0, Pi.single 0 1, Pi.single 1 1]

/-- A point of the edge in the line. -/
theorem affine_edgePoints (t : stdSimplex ℝ (Fin 2)) :
    SingularSimplex.affine edgePoints t = t 1 := by
  rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
  simp [edgePoints]

/-- A point of the triangle in the plane. -/
theorem affine_trianglePoints (t : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.affine trianglePoints t = ![t 1, t 2] := by
  rw [SingularSimplex.affine_apply, Fin.sum_univ_three]
  funext j
  fin_cases j <;> simp [trianglePoints]

/-- A number and a point of the plane as a point of space. -/
def prismCoord : C(ℝ × (Fin 2 → ℝ), Fin 3 → ℝ) :=
  ⟨fun z => Matrix.vecCons z.1 z.2, by fun_prop⟩

/-- The product of the edge and the triangle, read in space. -/
def prismProduct : singularChain (Fin 3 → ℝ) 3 :=
  singularChainPush 3 prismCoord (edgeTriangle (affineChain (ContinuousMap.id ℝ) edgePoints)
    (affineChain (ContinuousMap.id (Fin 2 → ℝ)) trianglePoints))

/-- The boundary of the product misses the open prism. -/
theorem boundary_prismProduct_mem :
    singularChainBoundary (Fin 3 → ℝ) 3 prismProduct ∈
      singularChainsIn (Fin 3 → ℝ) openPrismᶜ (3 - 1) := by
  rw [prismProduct, singularChainBoundary_singularChainPush, singularChainBoundary_edgeTriangle]
  have h1 : singularChainBoundary ℝ 1 (affineChain (ContinuousMap.id ℝ) edgePoints) ∈
      singularChainsIn ℝ {0, 1} (1 - 1) :=
    singularChainBoundary_single_affineSimplexOn_mem (g := id) continuousOn_id edgePoints
      (fun t => mem_univ _) 1 fun t ⟨k, hk⟩ => by
        have hs : t 0 + t 1 = 1 := by rw [← Fin.sum_univ_two]; exact t.2.2
        rw [id, affine_edgePoints]
        fin_cases k
        · exact Or.inr (by simp only [Fin.zero_eta] at hk; show t 1 = 1; linarith)
        · exact Or.inl hk
  have h2 : singularChainBoundary (Fin 2 → ℝ) 2
      (affineChain (ContinuousMap.id (Fin 2 → ℝ)) trianglePoints) ∈
        singularChainsIn (Fin 2 → ℝ) {w | w 0 = 0 ∨ w 1 = 0 ∨ w 0 + w 1 = 1} (2 - 1) :=
    singularChainBoundary_single_affineSimplexOn_mem (g := id) continuousOn_id
      trianglePoints (fun t => mem_univ _) 1 fun t ⟨k, hk⟩ => by
        have hs : t 0 + t 1 + t 2 = 1 := by rw [← Fin.sum_univ_three]; exact t.2.2
        rw [id, affine_trianglePoints]
        show t 1 = 0 ∨ t 2 = 0 ∨ t 1 + t 2 = 1
        fin_cases k
        · exact Or.inr (Or.inr (by simp only [Fin.zero_eta] at hk; linarith))
        · exact Or.inl hk
        · exact Or.inr (Or.inl hk)
  rw [map_sub]
  refine Submodule.sub_mem _ ?_ ?_
  · refine singularChainPush_mem_singularChainsIn _ prismCoord (S := prismCoord ⁻¹' openPrismᶜ)
      (fun _ hz => hz) (chainProduct_mem _ fun σ hσ τ _ x y hxy => ?_)
    rcases (mem_singularChainsIn_iff _).1 h1 σ hσ x with h | h
    · exact hxy.1.ne' h
    · exact hxy.2.1.ne h
  · refine singularChainPush_mem_singularChainsIn _ prismCoord (S := prismCoord ⁻¹' openPrismᶜ)
      (fun _ hz => hz) (chainProduct_mem _ fun σ _ τ hτ x y hxy => ?_)
    rcases (mem_singularChainsIn_iff _).1 h2 τ hτ y with h | h | h
    · exact hxy.2.2.1.ne' h
    · exact hxy.2.2.2.1.ne' h
    · exact hxy.2.2.2.2.ne h

/-- The corner in space of a pair of points of the edge and the triangle. -/
def prismCorner (u : Splx 1 × Splx 2) : Fin 3 → ℝ :=
  ![u.1 1, u.2 1, u.2 2]

/-- A simplex of the staircase, read in space. -/
theorem push_prodReal_single (w : Fin 4 → Splx 1 × Splx 2) :
    singularChainPush 3 prismCoord (prodReal
        (SingularSimplex.affineSimplex (ContinuousMap.id ℝ) edgePoints)
        (SingularSimplex.affineSimplex (ContinuousMap.id (Fin 2 → ℝ)) trianglePoints) 3
        (Finsupp.single w 1)) =
      affineChain (ContinuousMap.id (Fin 3 → ℝ)) (prismCorner ∘ w) := by
  rw [prodReal_single, singularChainPush_single]
  refine congrArg (fun s => Finsupp.single s 1) (SingularSimplex.ext_toMap fun t => ?_)
  simp only [toMap_singularSimplexMap, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  show Matrix.vecCons (SingularSimplex.affine edgePoints (affine (Prod.fst ∘ w) t))
    (SingularSimplex.affine trianglePoints (affine (Prod.snd ∘ w) t)) = _
  rw [affine_edgePoints, affine_trianglePoints]
  show _ = SingularSimplex.affine (prismCorner ∘ w) t
  rw [SingularSimplex.affine_apply]
  funext j
  rw [Finset.sum_apply]
  fin_cases j <;> simp [prismCorner, SingularSubdivision.affine_apply, Function.comp_def]

/-- The product as three simplices. -/
theorem prismProduct_eq : prismProduct =
    affineChain (ContinuousMap.id _) ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] -
      affineChain (ContinuousMap.id _) ![![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 1]] +
      affineChain (ContinuousMap.id _) ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1]] := by
  rw [prismProduct, edgeTriangle, affineChain, affineChain, chainProduct_single, one_mul, one_smul,
    prodEdgeTriangle, map_add, map_sub, map_add, map_sub, push_prodReal_single,
    push_prodReal_single, push_prodReal_single]
  have e : ∀ p₀ p₁ p₂ p₃, prismCorner ∘ ![p₀, p₁, p₂, p₃] =
      ![prismCorner p₀, prismCorner p₁, prismCorner p₂, prismCorner p₃] := fun p₀ p₁ p₂ p₃ => by
    funext i
    fin_cases i <;> rfl
  simp only [e]
  simp [prismCorner, vertices, affineChain]

/-- The product represents the standard orientation at one point. -/
theorem isLocalCycleAt_prismProduct_point :
    Manifold.IsLocalCycleAt stdOrientation prismProduct ![3 / 4, 1 / 4, 1 / 4] := by
  have hco : ∀ (a : Fin 4 → Fin 3 → ℝ) (t : stdSimplex ℝ (Fin 4)) (j : Fin 3),
      SingularSimplex.affine a t j = t 0 * a 0 j + t 1 * a 1 j + t 2 * a 2 j + t 3 * a 3 j :=
    fun a t j => by
      rw [SingularSimplex.affine_apply, Finset.sum_apply, Fin.sum_univ_four]
      rfl
  set a : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] with ha
  set q : Fin 3 → ℝ := ![3 / 4, 1 / 4, 1 / 4] with hq
  let t₀ : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
  have h₀ : SingularSimplex.affine a t₀ = q := by
    funext j
    rw [hco]
    show (1 / 4 : ℝ) * a 0 j + 1 / 4 * a 1 j + 1 / 4 * a 2 j + 1 / 4 * a 3 j = q j
    fin_cases j <;> norm_num [ha, hq, Matrix.cons_val_two, Matrix.cons_val_three]
  let v : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]
  have hdet : (Pi.basisFun ℝ (Fin 3)).det v = 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, v]
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det (Pi.basisFun ℝ (Fin 3))).2 (hdet ▸ isUnit_one)
  let bv : Basis (Fin 3) ℝ (Fin 3 → ℝ) := Basis.mk hli hsp.ge
  let b := bv.reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
  have hb : ∀ (i : Fin (finrank ℝ (Fin 3 → ℝ))) (k : Fin 4), (k : ℕ) = i + 1 →
      b i = a k - a 0 := fun i k hk => by
    obtain rfl : k = (finCongr (Module.finrank_fin_fun ℝ) i).succ := Fin.ext (by simpa using hk)
    rw [Module.Basis.reindex_apply, Basis.mk_apply]
    show v (finCongr (Module.finrank_fin_fun ℝ) i) = _
    generalize finCongr (Module.finrank_fin_fun ℝ) i = l
    fin_cases l <;> funext j <;> fin_cases j <;> simp [v, ha]
  have hor : b.orientation = stdOrientation.toFun q := by
    show (bv.reindex _).orientation = ((Pi.basisFun ℝ (Fin 3)).reindex _).orientation
    rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex]
    refine congrArg _ (((Pi.basisFun ℝ (Fin 3)).orientation_eq_iff_det_pos bv).2 ?_).symm
    rw [Basis.coe_mk, hdet]
    exact one_pos
  have h1 : Manifold.IsLocalCycleAt stdOrientation
      (affineChain (ContinuousMap.id (Fin 3 → ℝ)) a) q :=
    Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := stdOrientation) (g := id)
      (Module.finrank_fin_fun ℝ) continuousOn_id Filter.univ_mem rfl
      BoundarylessManifold.isInteriorPoint (fun _ _ h => h) (ContinuousLinearEquiv.refl ℝ _)
      (by rw [extChartAt_model_space_eq_id]; exact hasFDerivAt_id q) a (fun t => mem_univ _)
      t₀ (fun _ => by show (0 : ℝ) < 1 / 4; norm_num) h₀ b hb 1 (Or.inl ⟨hor, rfl⟩)
  have hmiss : ∀ a' : Fin 4 → Fin 3 → ℝ,
      (∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a' t ≠ q) →
        affineChain (ContinuousMap.id (Fin 3 → ℝ)) a' ∈ singularChainsIn (Fin 3 → ℝ) {q}ᶜ 3 :=
    fun a' h => single_mem_singularChainsIn_of_forall_mem _ (fun t => by
      rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      exact h t) 1
  refine h1.of_homologousRel ?_
  rw [prismProduct_eq, ← ha]
  refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
  rw [show ∀ x y z : singularChain (Fin 3 → ℝ) 3, x - y + z - x = z - y from fun x y z => by abel]
  refine Submodule.sub_mem _ (hmiss _ fun t ht => ?_) (hmiss _ fun t ht => ?_)
  all_goals
    have e0 := congrFun ht 0
    have e1 := congrFun ht 1
    have e2 := congrFun ht 2
    rw [hco] at e0 e1 e2
    simp [hq] at e0 e1 e2
    have n : ∀ k, 0 ≤ t k := t.2.1
    linarith [n 1, n 2]

/-- The product represents the standard orientation at every point of the open prism. -/
theorem isLocalCycleAt_prismProduct {q : Fin 3 → ℝ} (hq : q ∈ openPrism) :
    Manifold.IsLocalCycleAt stdOrientation prismProduct q :=
  isLocalCycleAt_prismProduct_point.of_isPreconnected (Module.finrank_fin_fun ℝ) isOpen_openPrism
    isPreconnected_openPrism (fun _ _ => BoundarylessManifold.isInteriorPoint)
    boundary_prismProduct_mem (by norm_num [openPrism, Matrix.cons_val_two]) hq

end AlgebraicTopology
