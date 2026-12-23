/-
The state sum of the 3D index under a 2–3 move, for abstract incidence data.
-/
import Canon.Lemmas.KnotResurgence.IndexConvergence
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Pentagon
import Canon.Lemmas.ThreeDIndex.Moves.Lattice

/-!
# The 2–3 move on incidence data

The edges of the new triangulation are those of the old one and one more, `none`, whose weight
enters only the middle argument of each of the three new tetrahedra.  If the rows of the old edges
and the turning numbers satisfy the six relations of the bipyramid, the sum over the weight of
`none` turns the new summand into the old one, by the pentagon identity.
-/

noncomputable section

open Finset HahnSeries

namespace ThreeDIndex.Moves

open Convergence

/-- The six linear relations between the numbers at the two old and the three new tetrahedra of a
bipyramid, each with its three coordinates in the order used by the pentagon identity. -/
structure BipyramidRelation (old : Fin 2 → Fin 3 → ℤ) (new : Fin 3 → Fin 3 → ℤ) : Prop where
  total : new 0 2 + new 1 2 + new 2 2 = new 0 0 + new 1 0 + new 2 0
  north : old 0 1 - old 0 2 =
    (new 0 2 - new 0 0) - (new 1 1 - new 1 2) - (new 2 0 - new 2 1)
  north' : old 0 0 - old 0 1 = (new 0 1 - new 0 2) + (new 2 0 - new 2 1)
  south : old 1 2 - old 1 0 =
    (new 1 2 - new 1 0) - (new 0 1 - new 0 2) - (new 2 0 - new 2 1)
  south' : old 1 1 - old 1 2 = (new 1 1 - new 1 2) + (new 2 0 - new 2 1)
  power : new 0 2 + new 1 2 + new 2 0 - 2 * (new 2 0 - new 2 1) = old 0 1 + old 1 2

/-- The relations are linear. -/
theorem BipyramidRelation.linearCombination {ι : Type*} (s : Finset ι) (k : ι → ℤ)
    {old : ι → Fin 2 → Fin 3 → ℤ} {new : ι → Fin 3 → Fin 3 → ℤ}
    {ωold : Fin 2 → Fin 3 → ℤ} {ωnew : Fin 3 → Fin 3 → ℤ}
    (h0 : BipyramidRelation ωold ωnew) (h : ∀ e ∈ s, BipyramidRelation (old e) (new e)) :
    BipyramidRelation (fun i j => ωold i j + ∑ e ∈ s, k e * old e i j)
      (fun i j => ωnew i j + ∑ e ∈ s, k e * new e i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert e s he ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h e (mem_insert_self e s)
    constructor <;> simp only [sum_insert he]
    · linear_combination a1 + k e * b1
    · linear_combination a2 + k e * b2
    · linear_combination a3 + k e * b3
    · linear_combination a4 + k e * b4
    · linear_combination a5 + k e * b5
    · linear_combination a6 + k e * b6

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  (A : ι → τ ⊕ Fin 2 → Fin 3 → ℤ) (A' : Option ι → τ ⊕ Fin 3 → Fin 3 → ℤ)
  (ω : τ ⊕ Fin 2 → Fin 3 → ℤ) (ω' : τ ⊕ Fin 3 → Fin 3 → ℤ)

/-- The data of the two sides of a 2–3 move, with the turning numbers of corresponding curves. -/
structure IsTwoThreeData : Prop where
  old_row : ∀ e t j, A' (some e) (Sum.inl t) j = A e (Sum.inl t) j
  new_row : ∀ t j, A' none (Sum.inl t) j = 0
  new_row_bipyramid : ∀ i j, A' none (Sum.inr i) j = if j = 1 then 1 else 0
  turning : ∀ t j, ω' (Sum.inl t) j = ω (Sum.inl t) j
  turning_bipyramid : BipyramidRelation (fun i => ω (Sum.inr i)) fun i => ω' (Sum.inr i)
  row_bipyramid : ∀ e, BipyramidRelation (fun i => A e (Sum.inr i)) fun i => A' (some e) (Sum.inr i)

variable {A A' ω ω'}

/-- The sum over the weight of the new edge is the old summand. -/
theorem IsTwoThreeData.exists_fibre (h : IsTwoThreeData A A' ω ω') (k : ι → ℤ) :
    ∃ u : SummableFamily ℤ ℤ ℤ,
      (∀ z, u z = summand A' (fun _ => 2) 0 ω' (extendWeight k z)) ∧
        u.hsum = summand A (fun _ => 2) 0 ω k := by
  have hrow : ∀ z t j, argument A' ω' (extendWeight k z) (Sum.inl t) j =
      argument A ω k (Sum.inl t) j := fun z t j => by
    simp [argument, linearRow, Fintype.sum_option, extendWeight, h.old_row, h.new_row, h.turning]
  have hmid : ∀ z i j, argument A' ω' (extendWeight k z) (Sum.inr i) j =
      (ω' (Sum.inr i) j + ∑ e, k e * A' (some e) (Sum.inr i) j) + if j = 1 then z else 0 :=
    fun z i j => by
    simp only [argument, linearRow, Fintype.sum_option, extendWeight_none, extendWeight_some,
      h.new_row_bipyramid, Int.cast_id]
    split_ifs <;> ring
  have hk := BipyramidRelation.linearCombination univ k h.turning_bipyramid
    fun e _ => h.row_bipyramid e
  obtain ⟨t, ht, hsum⟩ := exists_family_symmetricIndex_pentagon hk.total hk.north hk.north'
    hk.south hk.south' hk.power
  refine ⟨(negVarPow (∑ e, 2 * k e) * ∏ x : τ, symmetricIndex (argument A ω k (Sum.inl x) 0)
    (argument A ω k (Sum.inl x) 1) (argument A ω k (Sum.inl x) 2)) • t, fun z => ?_, ?_⟩
  · rw [SummableFamily.smul_apply, ht]
    show (_ * _ : LaurentSeries ℤ) = _
    simp only [summand, Fintype.prod_sum_type, Fin.prod_univ_three, hrow, hmid, zero_add,
      Fintype.sum_option, extendWeight_none, extendWeight_some, negVarPow_add,
      show ((0 : Fin 3) = 1) = False by simp, show ((2 : Fin 3) = 1) = False by simp,
      if_false, if_true, add_zero]
    ring
  · rw [SummableFamily.hsum_smul, hsum]
    simp only [summand, argument, linearRow, Fintype.prod_sum_type, Fin.prod_univ_two, Int.cast_id,
      zero_add]
    ring

/-- Over lattices that correspond under forgetting the new weight, the two state sums agree. -/
theorem IsTwoThreeData.hsum_eq (h : IsTwoThreeData A A' ω ω')
    {L' : AddSubgroup (Option ι → ℤ)} {L : AddSubgroup (ι → ℤ)}
    (hres : ∀ w ∈ L', (fun e => w (some e)) ∈ L)
    (hext : ∀ w ∈ L, ∃! z, extendWeight w z ∈ L')
    (s' : SummableFamily ℤ ℤ ((Option ι → ℤ) ⧸ L')) (s : SummableFamily ℤ ℤ ((ι → ℤ) ⧸ L))
    (hs' : ∀ k, s' (QuotientAddGroup.mk k) = summand A' (fun _ => 2) 0 ω' k)
    (hs : ∀ k, s (QuotientAddGroup.mk k) = summand A (fun _ => 2) 0 ω k) :
    s'.hsum = s.hsum := by
  obtain ⟨t, hsum, ht⟩ := exists_projection hres hext s'
  rw [← hsum]
  refine congrArg SummableFamily.hsum (SummableFamily.ext fun q => ?_)
  obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨u, hu, hq⟩ := ht k
  obtain ⟨v, hv, hvsum⟩ := h.exists_fibre k
  have huv : u = v := SummableFamily.ext fun z => by rw [hu, hs', hv]
  rw [hq, hs, ← hvsum, huv]

end ThreeDIndex.Moves

end
