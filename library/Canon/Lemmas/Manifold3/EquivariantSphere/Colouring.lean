/-
A simply connected complex of tetrahedra is colourable.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone
import Canon.Lemmas.Topology.ConstantCocycle
import Mathlib.Algebra.CharP.Two
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Colouring the vertices of a simply connected complex

The open stars of the vertices cover the polyhedron and two of them meet only at an edge.  So a
function mod 2 on the edges which is even on every triangle is a cocycle of this cover.  On a
simply connected, locally path connected polyhedron it is a difference of functions which are
locally constant on the stars, and as the stars are connected, of values at the vertices.

## Main results

* `EquivariantSphere.isColourable_of_simplyConnected`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {s : Finset V}

/-- A vertex as a point of a simplex at it. -/
theorem single_mem_cell [DecidableEq V] {a : V} (ha : a ∈ s) :
    (Pi.single a 1 : V → ℝ) ∈ cell s := by
  refine ⟨fun v hv => Pi.single_eq_of_ne (fun h => hv (by subst h; exact ha)) _, fun v => ?_, ?_⟩
  · rcases eq_or_ne v a with rfl | h
    · simp
    · simp [h]
  · simp [Finset.sum_pi_single', ha]

/-- A segment in a simplex stays in it. -/
theorem lineMap_mem_cell {p q : V → ℝ} (hp : p ∈ cell s) (hq : q ∈ cell s) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : (1 - r) • p + r • q ∈ cell s := by
  refine ⟨fun v hv => by simp [hp.1 v hv, hq.1 v hv], fun v => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (hp.2.1 v)) (mul_nonneg hr.1 (hq.2.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2.2, hq.2.2]
    ring

/-- A function which is locally constant on the star of a vertex has one value there. -/
theorem eq_of_eventually_eq_star [DecidableEq V] {G : Type*} {a : V}
    {h : polyhedron T → G} (hh : ∀ q : polyhedron T, 0 < q.1 a → ∀ᶠ y in 𝓝 q, h y = h q)
    {q o : polyhedron T} (hq : 0 < q.1 a) (ho : o.1 = Pi.single a 1) : h q = h o := by
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 q.2
  have has : a ∈ s := by
    by_contra has
    exact hq.ne' (hqs.1 a has)
  let γ : Icc (0 : ℝ) 1 → polyhedron T := fun r => ⟨(1 - r.1) • q.1 + r.1 • Pi.single a 1,
    mem_iUnion₂.2 ⟨s, hs, lineMap_mem_cell hqs (single_mem_cell has) r.2⟩⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hpos : ∀ r, 0 < (γ r).1 a := fun r => by
    rcases eq_or_lt_of_le r.2.1 with h0 | h0
    · simpa [γ, ← h0] using hq
    · have : 0 ≤ (1 - r.1) * q.1 a := mul_nonneg (sub_nonneg.2 r.2.2) hq.le
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith
  have hloc : IsLocallyConstant (h ∘ γ) :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun r =>
      hγ.continuousAt.eventually (hh (γ r) (hpos r))
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h01 := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  have e0 : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = q := Subtype.ext (by simp [γ])
  have e1 : γ ⟨1, right_mem_Icc.2 zero_le_one⟩ = o := Subtype.ext (by simp [γ, ho])
  rwa [Function.comp_apply, Function.comp_apply, e0, e1] at h01

/-- **A simply connected complex is colourable.** -/
theorem isColourable_of_simplyConnected [DecidableEq V] [SimplyConnectedSpace (polyhedron T)]
    [LocallyPathConnectedSpace (polyhedron T)] : IsColourable T := by
  classical
  intro n hn
  let U : V → Set (polyhedron T) := fun v => {q | 0 < q.1 v}
  have hU : ∀ v, IsOpen (U v) := fun v =>
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hcov : ∀ q, ∃ v, q ∈ U v := fun q => by
    obtain ⟨s, -, hq⟩ := mem_iUnion₂.1 q.2
    obtain ⟨v, -, hv⟩ : ∃ v ∈ s, q.1 v ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hq.2.2]; exact one_ne_zero)
    exact ⟨v, (hq.2.1 v).lt_of_ne hv.symm⟩
  let c : V → V → ZMod 2 := fun i j => if i = j then 0 else n {i, j}
  obtain ⟨h, hloc, hdiff⟩ := exists_locallyConstant_sub_eq_of_cocycle U hU hcov c
    (fun i j k q hq => by
      obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 q.2
      have hmem : ∀ v, q ∈ U v → v ∈ s := fun v hv => by
        by_contra hvs
        exact (show 0 < q.1 v from hv).ne' (hqs.1 v hvs)
      have hsub : ({i, j, k} : Finset V) ⊆ s := by
        simp [Finset.insert_subset_iff, hmem i hq.1.1, hmem j hq.1.2, hmem k hq.2]
      simp only [c]
      rcases eq_or_ne i j with rfl | hij
      · simp
      rcases eq_or_ne j k with rfl | hjk
      · simp
      rw [if_neg hij, if_neg hjk]
      rcases eq_or_ne i k with rfl | hik
      · rw [Finset.pair_comm j i, CharTwo.add_self_eq_zero, if_pos rfl]
      rw [if_neg hik]
      have := hn i j k hij hik hjk ⟨s, hs, hsub⟩
      rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this)
  refine ⟨fun v => if hv : ∃ s ∈ T, v ∈ s then
    h v ⟨Pi.single v 1, mem_iUnion₂.2 ⟨hv.choose, hv.choose_spec.1,
      single_mem_cell hv.choose_spec.2⟩⟩ else 0, fun a b hab ⟨s, hs, hsub⟩ => ?_⟩
  have has : a ∈ s := hsub (by simp)
  have hbs : b ∈ s := hsub (by simp)
  let m : polyhedron T := ⟨(1 - (2⁻¹ : ℝ)) • Pi.single a 1 + (2⁻¹ : ℝ) • Pi.single b 1,
    mem_iUnion₂.2 ⟨s, hs, lineMap_mem_cell (single_mem_cell has) (single_mem_cell hbs)
      ⟨by norm_num, by norm_num⟩⟩⟩
  have hma : 0 < m.1 a := by simp [m, hab]; norm_num
  have hmb : 0 < m.1 b := by simp [m, hab.symm]
  have e := hdiff a b m ⟨hma, hmb⟩
  simp only [c, if_neg hab] at e
  simp only
  rw [dif_pos ⟨s, hs, has⟩, dif_pos ⟨s, hs, hbs⟩,
    ← eq_of_eventually_eq_star (hloc a) hma rfl, ← eq_of_eventually_eq_star (hloc b) hmb rfl, ← e,
    ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end EquivariantSphere
