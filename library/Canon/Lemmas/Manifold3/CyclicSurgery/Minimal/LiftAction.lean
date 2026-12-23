/-
The action on the tree of a lift of an ideal point of the quotient by central involutions.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.StarFixed

/-!
# The action of a group on the tree of a lift of an ideal point

Let `π : G → Γ` be onto with kernel of exponent two, for instance the projection to `PSL₂(ℂ)` of
the preimage in `SL₂(ℂ)` of a Kleinian group.  At a lift of an ideal point of a curve of
characters of `G`, the kernel fixes every vertex of the tree, so `Γ` acts, without inversions and
without fixed vertex.

## Main results

* `Manifold3.CyclicSurgery.exists_action_of_isLift`: the action.
* `Manifold3.CyclicSurgery.trace_mem_iff`: integrality of traces at a lift.
-/

open Matrix

namespace BruhatTitsB

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsFractionRing R K] in
/-- An element of square one of `SL₂` over a field of characteristic other than two is plus or
minus the identity. -/
theorem coe_eq_one_or_eq_neg_one_of_sq_eq_one (h2 : (2 : K) ≠ 0)
    (A : SpecialLinearGroup (Fin 2) K) (hA : A ^ 2 = 1) : A.1 = 1 ∨ A.1 = -1 := by
  have hm : A.1 * A.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, ← sq, hA, SpecialLinearGroup.coe_one]
  have h00 := congrFun (congrFun hm 0) 0
  have h01 := congrFun (congrFun hm 0) 1
  have h10 := congrFun (congrFun hm 1) 0
  have h11 := congrFun (congrFun hm 1) 1
  have hd := A.2
  rw [det_fin_two] at hd
  simp [mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have ht : A.1 0 0 + A.1 1 1 ≠ 0 := fun h => h2 (by
    linear_combination A.1 0 0 * h - h00 - hd)
  have hb : A.1 0 1 = 0 :=
    (mul_eq_zero.1 (show A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 by linear_combination h01)).resolve_right
      ht
  have hc : A.1 1 0 = 0 :=
    (mul_eq_zero.1 (show A.1 1 0 * (A.1 0 0 + A.1 1 1) = 0 by linear_combination h10)).resolve_right
      ht
  have he : A.1 1 1 = A.1 0 0 := sub_eq_zero.1 ((mul_eq_zero.1
    (show (A.1 1 1 - A.1 0 0) * (A.1 0 0 + A.1 1 1) = 0 by
      linear_combination h11 - h00)).resolve_right ht)
  refine (mul_self_eq_one_iff.1 (show A.1 0 0 * A.1 0 0 = 1 by
    linear_combination h00 - A.1 1 0 * hb)).imp (fun e => ?_) fun e => ?_ <;>
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hb, hc, he, e]

/-- An element of `SL₂(K)` of square one fixes every vertex, as it is plus or minus the
identity. -/
theorem smul_vertex_eq_self_of_sq_eq_one (h2 : (2 : K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K)
    (hA : A ^ 2 = 1) (v : Vertex R K) : A • v = v := by
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq v
  rw [Vertex.smul_mk_eq_mk_iff]
  ext w
  rw [mem_mapMat]
  rcases coe_eq_one_or_eq_neg_one_of_sq_eq_one h2 A hA with e | e
  · simp [e]
  · exact ⟨fun ⟨x, h, hw⟩ => hw ▸ by simpa [e, neg_mulVec] using h,
      fun h => ⟨-w, L.1.neg_mem h, by simp [e, neg_mulVec]⟩⟩

/-- A representation in `SL₂(K)` induces an action on the tree of every quotient by a kernel of
exponent two: adjacency is kept, no vertex is moved to a neighbour, and no vertex is fixed if some
trace is not integral. -/
theorem exists_action_of_ker_sq_eq_one {G Γ : Type*} [Group G] [Group Γ] (h2 : (2 : K) ≠ 0)
    (ρ : G →* SpecialLinearGroup (Fin 2) K) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1)
    (hpole : ∃ g, (ρ g).1.trace ∉ Set.range (algebraMap R K)) :
    ∃ act : Γ →* Equiv.Perm (Vertex R K),
      (∀ g v, act (π g) v = ρ g • v) ∧
      (∀ (γ : Γ) u w, (tree R K).Adj u w → (tree R K).Adj (act γ u) (act γ w)) ∧
      (∀ (γ : Γ) u, ¬(tree R K).Adj u (act γ u)) ∧
      ∀ v, ∃ γ, act γ v ≠ v := by
  let σ : G →* Equiv.Perm (Vertex R K) := (MulAction.toPermHom _ _).comp ρ
  have hσ : π.ker ≤ σ.ker := fun z hz => MonoidHom.mem_ker.2 (Equiv.ext fun v =>
    smul_vertex_eq_self_of_sq_eq_one h2 _ (by rw [← map_pow, hker z hz, map_one]) v)
  let act := π.liftOfSurjective hπ ⟨σ, hσ⟩
  have hact : ∀ g v, act (π g) v = ρ g • v := fun g v => by
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    rfl
  refine ⟨act, hact, fun γ u w huw => ?_, fun γ u huw => ?_, fun v => ?_⟩
  · obtain ⟨g, rfl⟩ := hπ γ
    rw [hact, hact]
    exact (smul_adj_iff _).2 huw
  · obtain ⟨g, rfl⟩ := hπ γ
    rw [hact] at huw
    exact not_adj_smul _ u huw.symm
  · obtain ⟨g, hg⟩ := hpole
    refine ⟨π g, fun hv => hg ((Vertex.exists_smul_eq_iff _).1 ⟨v, ?_⟩)⟩
    rwa [hact] at hv

/-- The range of the inclusion of a valuation subring is the subring. -/
theorem mem_of_mem_range_algebraMap {F : Type*} [Field F] (O : ValuationSubring F) {z : F}
    (hz : z ∈ Set.range (algebraMap O F)) : z ∈ O := by
  obtain ⟨w, rfl⟩ := hz
  exact w.2

end BruhatTitsB

namespace Manifold3.CyclicSurgery

open AlgebraicSet CharacterVariety

variable {G Γ : Type*} [Group G] [Group Γ] {C : Curve (characterCoordinateRing G)}
  {x : Place ℂ C.functionField} {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}

/-- Some trace function has a pole at an ideal point. -/
theorem exists_curveTrace_notMem (hx : C.IsIdealPoint x) : ∃ g, curveTrace C g ∉ x.ring := by
  by_contra! hall
  obtain ⟨f, hf⟩ := hx
  have key : ∀ (u : characterSet G → ℂ) (hu : u ∈ characterCoordinateRing G),
      C.restrict ⟨u, hu⟩ ∈ x.ring := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨g, rfl⟩ := hu
      exact hall g
    | algebraMap z =>
      have := x.algebraMap_mem z
      rwa [IsScalarTower.algebraMap_apply ℂ (characterCoordinateRing G) C.functionField] at this
    | add u w hu hw ihu ihw =>
      have := add_mem ihu ihw
      rwa [← map_add] at this
    | mul u w hu hw ihu ihw =>
      have := mul_mem ihu ihw
      rwa [← map_mul] at this
  exact hf (key f.1 f.2)

/-- The trace of the tautological representation of a lift is regular exactly when the trace
function is. -/
theorem trace_mem_iff (h : IsLift D y C x) (g : G) :
    (curveTautologicalRep D g).1.trace ∈ y.ring ↔ curveTrace C g ∈ x.ring := by
  obtain ⟨-, -, hcl, hy⟩ := h
  set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
  replace hy : x.ring = y.ring.comap φ := hy
  rw [hy, ValuationSubring.mem_comap, map_curveTrace D C hcl φ hφdef g]

/-- **The action at a lift of an ideal point.** The quotient of `G` by a kernel of exponent two
acts on the tree of a lift of an ideal point: adjacency is kept, no vertex is moved to a
neighbour and none is fixed by the whole group. -/
theorem exists_action_of_isLift (h : IsLift D y C x) (π : G →* Γ) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) :
    ∃ act : Γ →* Equiv.Perm (BruhatTitsB.Vertex y.ring D.functionField),
      (∀ g v, act (π g) v = curveTautologicalRep D g • v) ∧
      (∀ (γ : Γ) u w, (BruhatTitsB.tree y.ring D.functionField).Adj u w →
        (BruhatTitsB.tree y.ring D.functionField).Adj (act γ u) (act γ w)) ∧
      (∀ (γ : Γ) u, ¬(BruhatTitsB.tree y.ring D.functionField).Adj u (act γ u)) ∧
      ∀ v, ∃ γ, act γ v ≠ v := by
  have hchar : CharZero D.functionField :=
    charZero_of_injective_algebraMap (algebraMap ℂ D.functionField).injective
  have hx : C.IsIdealPoint x := h.1
  have hex : ∃ g, curveTrace C g ∉ x.ring := exists_curveTrace_notMem hx
  refine Exists.elim hex fun g hg => ?_
  have h2 : (2 : D.functionField) ≠ 0 := two_ne_zero
  have hnot : (curveTautologicalRep D g).1.trace ∉ y.ring := fun he =>
    hg ((trace_mem_iff h g).1 he)
  exact BruhatTitsB.exists_action_of_ker_sq_eq_one (R := y.ring) (K := D.functionField) h2
    (curveTautologicalRep D) π hπ hker
    ⟨g, fun hr => hnot (BruhatTitsB.mem_of_mem_range_algebraMap _ hr)⟩

end Manifold3.CyclicSurgery
