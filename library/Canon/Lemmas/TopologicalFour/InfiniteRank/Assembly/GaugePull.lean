/-
Twisted cochains pulled back along a map deformed from the identity.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Nondegenerate

/-!
# Pulling twisted cochains along a deformation

Let `H` deform the identity of `X` to a map `ρ`.  The values of the coefficient system along the
tracks of the points carry a twisted cochain, pulled back along `ρ`, to one of the same system, and
this commutes with the coboundary on the nose.  Where the deformation does not move anything the
cochain is not changed.

## Main results

* `TopologicalFour.InfiniteRank.equivariantCoboundary_gaugePull`: it is a cochain map.
* `TopologicalFour.InfiniteRank.gaugePull_of_fixed`: it changes nothing where `H` is constant.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}
  {H : C(ℝ × X, X)}

/-- The map at the end of a deformation. -/
def deformationEnd (H : C(ℝ × X, X)) : C(X, X) := H.comp ⟨fun x => (1, x), by fun_prop⟩

/-- The value of the system along the track of a point. -/
def trackValue (a : singularCochain X Γ 1) (H : C(ℝ × X, X)) (x : X) : Γ :=
  a (seg (H.comp ⟨fun t : ℝ => (t, x), by fun_prop⟩) 0 1)

/-- A twisted cochain pulled back along the end of a deformation and carried back along the track
of the vertex `0`. -/
def gaugePull (a : singularCochain X Γ 1) (H : C(ℝ × X, X))
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) : singularCochain X (MonoidAlgebra ℂ Γ) n :=
  fun σ => MonoidAlgebra.single (trackValue a H (toMap σ (stdSimplex.vertex 0))) 1 *
    pullCochain (deformationEnd H) φ σ

/-- The cochain relation on a triangle read through a map of the plane. -/
theorem apply_seg_mul_seg (ha : IsGroupCocycle a) (G : C(ℝ × ℝ, X)) (P Q R : ℝ × ℝ) :
    a (seg G P Q) * a (seg G Q R) = a (seg G P R) := by
  have h := isCocycle_of_isGroupCocycle ha (tri G P Q R)
  rwa [δ_two_tri, δ_zero_tri, δ_one_tri] at h

/-- The value on a constant edge is one. -/
theorem apply_seg_const (ha : IsGroupCocycle a) (x : X) (P Q : ℝ) :
    a (seg (ContinuousMap.const ℝ x) P Q) = 1 := by
  have h := isCocycle_of_isGroupCocycle ha (tri (ContinuousMap.const ℝ x) P Q Q)
  rw [δ_two_tri, δ_zero_tri, δ_one_tri] at h
  have e : seg (ContinuousMap.const ℝ x) Q Q = seg (ContinuousMap.const ℝ x) P Q :=
    ext_toMap fun z => by simp [seg, affineSimplex]
  rw [e] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- **The square of an edge.** The track of the source followed by the image of the edge has the
value of the edge followed by the track of the target. -/
theorem trackValue_mul (ha : IsGroupCocycle a) (h0 : ∀ x, H (0, x) = x)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    trackValue a H (toMap e (stdSimplex.vertex 0)) * pullCochain (deformationEnd H) a e =
      a e * trackValue a H (toMap e (stdSimplex.vertex 1)) := by
  let γ := edgePath e
  let G : C(ℝ × ℝ, X) := ⟨fun p => H (p.2, γ.extend p.1), by fun_prop⟩
  have hγ : ∀ s : stdSimplex ℝ (Fin 2), γ.extend (s 1) = toMap e s := fun s => by
    rw [Path.extend_apply γ (coord_one_mem s)]
    conv_rhs => rw [← ofPath_edgePath e, toMap_ofPath]
  have hl : ∀ x, seg (H.comp ⟨fun t : ℝ => (t, γ.extend x), by fun_prop⟩) 0 1 =
      seg G (x, 0) (x, 1) := fun x => ext_toMap fun s => by
    simp [seg, affineSimplex, G, affine_pair, ← add_mul]
  have hb : e = seg G (0, 0) (1, 0) := ext_toMap fun s => by
    simp [seg, affineSimplex, G, affine_pair, h0, hγ]
  have ht : (TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋1⦌) e =
      seg G (0, 1) (1, 1) := ext_toMap fun s => by
    show H (1, toMap e s) = _
    rw [← hγ s]
    simp [seg, affineSimplex, G, affine_pair]
  have h₁ : trackValue a H (toMap e (stdSimplex.vertex 0)) = a (seg G (0, 0) (0, 1)) := by
    rw [← hl 0, γ.extend_zero]; rfl
  have h₂ : trackValue a H (toMap e (stdSimplex.vertex 1)) = a (seg G (1, 0) (1, 1)) := by
    rw [← hl 1, γ.extend_one]; rfl
  rw [h₁, h₂, pullCochain, ht]
  conv_rhs => rw [show a e = a (seg G (0, 0) (1, 0)) from congrArg a hb]
  rw [apply_seg_mul_seg ha, apply_seg_mul_seg ha]

/-- **The pull back is a cochain map.** -/
theorem equivariantCoboundary_gaugePull (ha : IsGroupCocycle a) (h0 : ∀ x, H (0, x) = x)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary a (gaugePull a H φ) = gaugePull a H (equivariantCoboundary a φ) := by
  funext σ
  have hpush : ∀ i, (TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ i
        ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n + 1⦌) σ) :=
    fun i => rfl
  have hv : ∀ i : Fin (n + 2), toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
      (stdSimplex.vertex 0) = toMap σ (stdSimplex.vertex (i.succAbove 0)) := fun i => by
    rw [SimplicialObject.δ_def, toMap_map_op_apply, stdSimplex.map_vertex]
    rfl
  simp only [gaugePull, equivariantCoboundary, pullCochain, hpush, hv]
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one]
  congr 1
  · have h := trackValue_mul ha h0
      ((TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op σ)
    rw [toMap_map_op_apply, toMap_map_op_apply, stdSimplex.map_vertex, stdSimplex.map_vertex] at h
    rw [Fin.succAbove_zero, Fin.succ_zero_eq_one]
    exact congrArg (fun g => MonoidAlgebra.single g (1 : ℂ) * _) h.symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.succ_succAbove_zero, mul_smul_comm]

/-- Where the deformation is constant the pull back changes nothing. -/
theorem gaugePull_of_fixed (ha : IsGroupCocycle a) {S : Set X}
    (hS : ∀ x ∈ S, ∀ t, H (t, x) = x) (φ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ s, toMap σ s ∈ S) :
    gaugePull a H φ σ = φ σ := by
  have hx : trackValue a H (toMap σ (stdSimplex.vertex 0)) = 1 := by
    rw [trackValue, show H.comp ⟨fun t : ℝ => (t, toMap σ (stdSimplex.vertex 0)), by fun_prop⟩ =
      ContinuousMap.const ℝ (toMap σ (stdSimplex.vertex 0)) from
        ContinuousMap.ext fun t => hS _ (hσ _) t, apply_seg_const ha]
  have hρ : (TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n⦌) σ = σ :=
    ext_toMap fun s => hS _ (hσ s) 1
  rw [gaugePull, hx, pullCochain, hρ, ← MonoidAlgebra.one_def, one_mul]

end TopologicalFour.InfiniteRank

end
