import Canon.Lemmas.Skein.SLnWeb.CurveClass
import Canon.Lemmas.Skein.SLnWeb.NetworkSum
import Canon.Lemmas.Skein.Stacking

/-!
# The value of a graph in a space at a representation

A graph in a space, a choice of a path from the base point to every point, and a representation of
the fundamental group in `SL_n` give a number: the product of the traces of the loops times the
network sum of the matrices of the edges. It does not depend on the graph up to isomorphism or on
the map up to homotopy; as a function of the representation it is polynomial
in the matrix entries and invariant under conjugation.

## Main results

* `Skein.SLnWeb.evalClasses_gauge`: the invariance under a change of frames.
* `Skein.SLnWeb.evalMap_comp_realize`: invariance under isomorphisms.
* `Skein.SLnWeb.evalMap_eq_of_homotopic`: invariance under homotopy.
-/

universe u v w

open unitInterval
open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

open SikoraGraph Matrix

section Classes

variable {K : Type v} [CommRing K] {n : ℕ} {G : Type w} [Group G] (D : SikoraGraph)

/-- The value of a graph with a group element on every edge and on every loop: the product of the
traces of the loops times the network sum of the matrices of the edges. -/
def evalClasses (gE : D.E → G) (gL : D.L → G) (ρ : G →* SL(n, K)) : K :=
  (∏ᶠ l, (ρ (gL l) : Matrix (Fin n) (Fin n) K).trace) *
    networkSum D fun e => (ρ (gE e) : Matrix (Fin n) (Fin n) K)

/-- **Change of frames**: group elements at the vertices, and one on every loop, act on the group
elements of the edges and loops without changing the value. -/
theorem evalClasses_gauge (hD : D.IsGn n) {gE gE' : D.E → G} {gL gL' : D.L → G} (h : D.V → G)
    (k : D.L → G) (hE : ∀ e, gE' e = h (D.src e) * gE e * (h (D.tgt e))⁻¹)
    (hL : ∀ l, gL' l = k l * gL l * (k l)⁻¹) (ρ : G →* SL(n, K)) :
    evalClasses D gE' gL' ρ = evalClasses D gE gL ρ := by
  refine congrArg₂ (· * ·) (finprod_congr fun l => ?_) ?_
  · rw [hL, map_mul, map_mul, SpecialLinearGroup.coe_mul, trace_mul_comm,
      ← SpecialLinearGroup.coe_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · have hM : (fun e => (ρ (gE' e) : Matrix (Fin n) (Fin n) K)) = fun e =>
        (ρ (h (D.src e)) : Matrix (Fin n) (Fin n) K) * (ρ (gE e) : Matrix (Fin n) (Fin n) K) *
          (ρ (h (D.tgt e))⁻¹ : Matrix (Fin n) (Fin n) K) := by
      funext e
      rw [hE, map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    rw [hM]
    exact networkSum_gauge D hD (fun v => (ρ (h v) : Matrix (Fin n) (Fin n) K))
      (fun v => (ρ (h v)⁻¹ : Matrix (Fin n) (Fin n) K))
      (fun v => SpecialLinearGroup.det_coe _) (fun v => SpecialLinearGroup.det_coe _) _

/-- The value is invariant under conjugation of the representation. -/
theorem evalClasses_conj (hD : D.IsGn n) (gE : D.E → G) (gL : D.L → G) (A : SL(n, K))
    (ρ : G →* SL(n, K)) :
    evalClasses D gE gL ((MulAut.conj A).toMonoidHom.comp ρ) = evalClasses D gE gL ρ := by
  refine congrArg₂ (· * ·) (finprod_congr fun l => ?_) ?_
  · simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulAut.conj_apply, SpecialLinearGroup.coe_mul]
    rw [trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mul]
  · exact networkSum_gauge D hD (fun _ => (A : Matrix (Fin n) (Fin n) K))
      (fun _ => (A⁻¹ : SL(n, K)).1) (fun _ => SpecialLinearGroup.det_coe _)
      (fun _ => SpecialLinearGroup.det_coe _) fun e => (ρ (gE e) : Matrix (Fin n) (Fin n) K)

/-- A function of the representation that is the value of a graph lies in every subalgebra of
functions that contains the matrix entries. -/
theorem evalClasses_mem (S : Subalgebra K ((G →* SL(n, K)) → K))
    (hS : ∀ g i j, (fun ρ : G →* SL(n, K) => (ρ g : Matrix (Fin n) (Fin n) K) i j) ∈ S)
    (gE : D.E → G) (gL : D.L → G) :
    (fun ρ : G →* SL(n, K) => evalClasses D gE gL ρ) ∈ S := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite D.L
  have h : (fun ρ : G →* SL(n, K) => evalClasses D gE gL ρ) =
      (∏ l, ∑ i, fun ρ : G →* SL(n, K) => (ρ (gL l) : Matrix (Fin n) (Fin n) K) i i) *
        ∑ f : D.E × Bool → Fin n, (∏ e, fun ρ : G →* SL(n, K) =>
          (ρ (gE e) : Matrix (Fin n) (Fin n) K) (f (e, false)) (f (e, true))) *
            algebraMap K ((G →* SL(n, K)) → K) (∏ v, D.vertexTensor K n v f) := by
    funext ρ
    rw [evalClasses, networkSum_eq, finprod_eq_prod_of_fintype]
    simp [Matrix.trace, Finset.prod_apply, Finset.sum_apply]
  rw [h]
  exact mul_mem (prod_mem fun l _ => sum_mem fun i _ => hS _ _ _)
    (sum_mem fun f _ => mul_mem (prod_mem fun e _ => hS _ _ _) (algebraMap_mem S _))

end Classes

section Iso

variable {K : Type v} [CommRing K] {n : ℕ} {D D' : SikoraGraph} (φ : Iso D D')

/-- An isomorphism carries the tensor at a vertex to that at its image. -/
theorem vertexTensor_iso (hD : D.IsGn n) (hD' : D'.IsGn n) (u : D.V)
    (f : D'.E × Bool → Fin n) :
    D'.vertexTensor K n (φ.V u) f = D.vertexTensor K n u fun h => f (φ.E h.1, h.2) := by
  rw [vertexTensor_eq D' hD', vertexTensor_eq D hD]
  refine congrArg sgnTensor (funext fun k => congrArg f (endEquiv_eq D' hD' ?_ ?_))
  · have hu := vertexOf_endEquiv D hD u k
    rcases hη : endEquiv D hD (u, k) with ⟨e, b⟩
    rw [hη] at hu
    cases b
    · exact (φ.src_comm e).trans (congrArg φ.V hu)
    · exact (φ.tgt_comm e).trans (congrArg φ.V hu)
  · exact (φ.index_comm _).trans (incidenceIndex_endEquiv D hD u k)

/-- An isomorphism carries the network sum of matrices to the same sum. -/
theorem networkSum_iso (hD : D.IsGn n) (hD' : D'.IsGn n)
    (M : D'.E → Matrix (Fin n) (Fin n) K) :
    networkSum D (M ∘ φ.E) = networkSum D' M := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite D'.E
  have := Fintype.ofFinite D'.V
  rw [networkSum_eq, networkSum_eq]
  let Φ : (D'.E × Bool → Fin n) ≃ (D.E × Bool → Fin n) :=
    Equiv.arrowCongr (Equiv.prodCongr φ.E.symm (Equiv.refl Bool)) (Equiv.refl _)
  rw [← Φ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => congrArg₂ (· * ·) ?_ ?_
  · rw [← φ.E.prod_comp]
    exact Finset.prod_congr rfl fun e _ => rfl
  · rw [← φ.V.prod_comp fun v => D'.vertexTensor K n v f]
    exact Finset.prod_congr rfl fun u _ => (vertexTensor_iso φ hD hD' u f).symm

end Iso

section Map

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The curve of a map of a graph along an edge or a loop. -/
def cell {D : SikoraGraph} (m : C(D.Realization, X)) (a : D.E ⊕ D.L) : C(I, X) :=
  m.comp ⟨D.cellPoint a, continuous_cellPoint a⟩

/-- The value of a map of a graph to `X` at a representation, for chosen paths to all points. -/
def evalMap (D : SikoraGraph) (m : C(D.Realization, X))
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) : K :=
  evalClasses D (fun e => curveClass c (cell m (.inl e)))
    (fun l => curveClass c (cell m (.inr l))) ρ

/-- Changing the paths at the two ends of a path multiplies its element on both sides. -/
theorem op_trans_trans_symm {a b : X} (p : Path.Homotopic.Quotient x₀ a)
    (p' : Path.Homotopic.Quotient x₀ b) (q : Path.Homotopic.Quotient a b) :
    MulOpposite.op (FundamentalGroup.fromPath ((p.trans q).trans p'.symm)) =
      (MulOpposite.op (FundamentalGroup.fromPath (p.trans (c a).symm)) :
        FundamentalGroup.Concat X x₀) * pathClass c q *
        (MulOpposite.op (FundamentalGroup.fromPath (p'.trans (c b).symm)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine MulOpposite.unop_injective ?_
  simp only [pathClass, MulOpposite.unop_mul, MulOpposite.unop_op, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (c a).symm (c a),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc p'.symm p',
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable {D : SikoraGraph}

/-- The point of the realization at the beginning of an edge is its source. -/
theorem cellPoint_zero (e : D.E) : D.cellPoint (.inl e) 0 = D.vertex (D.src e) :=
  Quot.sound (Glue.src e)

/-- The point of the realization at the end of an edge is its target. -/
theorem cellPoint_one (e : D.E) : D.cellPoint (.inl e) 1 = D.vertex (D.tgt e) :=
  Quot.sound (Glue.tgt e)

/-- A loop of the realization is closed. -/
theorem cellPoint_loop (l : D.L) : D.cellPoint (.inr l) 0 = D.cellPoint (.inr l) 1 :=
  Quot.sound (Glue.loop l)

/-- The value of a graph is invariant under isomorphisms. -/
theorem evalMap_comp_realize {D' : SikoraGraph} (φ : Iso D D') (hD : D.IsGn n) (hD' : D'.IsGn n)
    (m : C(D'.Realization, X)) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c D (m.comp φ.realize) ρ = evalMap c D' m ρ := by
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (finprod_comp φ.L φ.L.bijective (g := fun l =>
      (ρ (curveClass c (cell m (.inr l))) : Matrix (Fin n) (Fin n) K).trace))
  · exact networkSum_iso φ hD hD' fun e =>
      (ρ (curveClass c (cell m (.inl e))) : Matrix (Fin n) (Fin n) K)

/-- The value of a graph is invariant under homotopy of its map. -/
theorem evalMap_eq_of_homotopic (hD : D.IsGn n) {m m' : C(D.Realization, X)}
    (hm : m.Homotopic m') (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c D m ρ = evalMap c D m' ρ := by
  obtain ⟨H⟩ := hm
  let track : D.Realization → FundamentalGroup.Concat X x₀ := fun p =>
    curveClass c (H.toContinuousMap.comp ((ContinuousMap.id I).prodMk (.const I p)))
  have key : ∀ a : D.E ⊕ D.L, curveClass c (cell m a) =
      track (D.cellPoint a 0) * curveClass c (cell m' a) * (track (D.cellPoint a 1))⁻¹ := by
    intro a
    let S : C(I × I, X) := H.toContinuousMap.comp
      ((ContinuousMap.id I).prodMap ⟨D.cellPoint a, continuous_cellPoint a⟩)
    have h0 : S.comp (.prodMk (.const I 0) (.id I)) = cell m a :=
      ContinuousMap.ext fun t => H.apply_zero (D.cellPoint a t)
    have h1 : S.comp (.prodMk (.const I 1) (.id I)) = cell m' a :=
      ContinuousMap.ext fun t => H.apply_one (D.cellPoint a t)
    have hs := curveClass_square c S
    rw [h0, h1] at hs
    rw [eq_mul_inv_iff_mul_eq]
    exact hs
  refine evalClasses_gauge D hD (fun v => track (D.vertex v))
    (fun l => track (D.cellPoint (.inr l) 0)) (fun e => ?_) (fun l => ?_) ρ
  · rw [key, cellPoint_zero, cellPoint_one]
  · rw [key, ← cellPoint_loop]

end Map

end Skein.SLnWeb
