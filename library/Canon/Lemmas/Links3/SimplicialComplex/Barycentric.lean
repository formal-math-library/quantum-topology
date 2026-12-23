/-
Barycentric coordinates of the points of the realisation of a simplicial complex.
-/
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Barycentric coordinates

A point of the realisation `|K|` has a coordinate at every vertex of `K`.  The coordinates are
continuous and tell the points apart, so the realisation is a Hausdorff space.
-/

namespace Published3.Barycentric

variable {V : Type*} {K : AbstractSimplicialComplex V}

open Classical in
/-- The coordinate of a point of the realisation at a vertex. -/
noncomputable def coordinate (v : V) : K.realization → ℝ :=
  Quot.lift (fun a => if h : v ∈ a.1.1 then a.2.1 ⟨v, h⟩ else 0) fun a b hab => by
    split_ifs with h₁ h₂ h₂
    · exact ((hab.2 ⟨v, h₂⟩).1 h₁).symm
    · exact absurd (hab.1 h₁) h₂
    · exact ((hab.2 ⟨v, h₂⟩).2 h₁).symm
    · rfl

theorem coordinate_mk_of_mem (a : K.SimplexSum) {v : V} (h : v ∈ a.1.1) :
    coordinate v (Quot.mk K.FaceRel a) = a.2.1 ⟨v, h⟩ :=
  dif_pos h

theorem coordinate_mk_of_notMem (a : K.SimplexSum) {v : V} (h : v ∉ a.1.1) :
    coordinate v (Quot.mk K.FaceRel a) = 0 :=
  dif_neg h

theorem continuous_coordinate (v : V) : Continuous (coordinate (K := K) v) := by
  refine continuous_quot_lift _ (continuous_sigma fun σ => ?_)
  by_cases h : v ∈ σ.1
  · simp only [dif_pos h]
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [dif_neg h]
    exact continuous_const

/-- A point lies in the simplex spanned by the vertices with positive coordinates. -/
theorem exists_faceRel_of_coordinate_eq (a : K.SimplexSum) :
    ∃ c : K.SimplexSum, ∀ b : K.SimplexSum, (∀ v, coordinate v (Quot.mk K.FaceRel b) =
      coordinate v (Quot.mk K.FaceRel a)) → K.FaceRel c b := by
  classical
  let s : Finset V := a.1.1.filter fun v => coordinate v (Quot.mk K.FaceRel a) ≠ 0
  have hs : ∀ v, v ∈ s ↔ coordinate v (Quot.mk K.FaceRel a) ≠ 0 := fun v =>
    Finset.mem_filter.trans (and_iff_right_of_imp fun h => by_contra fun hv =>
      h (coordinate_mk_of_notMem a hv))
  have hsum : ∑ v ∈ s, coordinate v (Quot.mk K.FaceRel a) = 1 := by
    rw [Finset.sum_filter_ne_zero, ← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun v _ => coordinate_mk_of_mem a v.2).trans a.2.2.2
  have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  refine ⟨⟨⟨s, (K.isRelLowerSet_faces a.1.2).2 (Finset.filter_subset _ _) hne⟩,
    fun v => coordinate (K := K) v (Quot.mk K.FaceRel a), fun v => ?_,
      (Finset.sum_coe_sort s _).trans hsum⟩, fun b hb =>
    ⟨fun v hv => by_contra fun h => (hs v).1 hv ?_, fun w => ⟨fun _ => ?_, fun hw => ?_⟩⟩⟩
  · exact (a.2.2.1 _).trans_eq (coordinate_mk_of_mem a (Finset.mem_filter.1 v.2).1).symm
  · rw [← hb, coordinate_mk_of_notMem b h]
  · exact (coordinate_mk_of_mem b w.2).symm.trans (hb w)
  · exact ((coordinate_mk_of_mem b w.2).symm.trans (hb w)).trans
      (not_not.1 fun h => hw ((hs _).2 h))

/-- Points with the same coordinates are equal. -/
theorem ext {x y : K.realization} (h : ∀ v, coordinate v x = coordinate v y) : x = y := by
  induction x using Quot.ind with | _ a
  induction y using Quot.ind with | _ b
  obtain ⟨c, hc⟩ := exists_faceRel_of_coordinate_eq a
  exact (Quot.sound (hc a fun _ => rfl)).symm.trans (Quot.sound (hc b fun v => (h v).symm))

/-- The realisation of a simplicial complex is a Hausdorff space. -/
instance : T2Space K.realization :=
  T2Space.of_injective_continuous (f := fun x v => coordinate v x)
    (fun _ _ h => ext (congrFun h)) (continuous_pi continuous_coordinate)

/-- The edge of the complex of all simplices on two vertices. -/
def edge : (⊤ : AbstractSimplicialComplex (Fin 2)).faces :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

/-- The point of the edge with the coordinates `1 / 3` and `2 / 3`. -/
noncomputable def thirds : stdSimplex ℝ edge.1 :=
  ⟨fun v => ![1 / 3, 2 / 3] (v : Fin 2), fun v => by
    obtain ⟨v, hv⟩ := v
    fin_cases v <;> norm_num, by
    rw [Finset.sum_coe_sort edge.1 (![1 / 3, 2 / 3] : Fin 2 → ℝ)]
    exact (Fin.sum_univ_two _).trans (by norm_num)⟩

end Published3.Barycentric
