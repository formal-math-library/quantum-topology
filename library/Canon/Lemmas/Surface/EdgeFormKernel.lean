/-
The kernel of the edge form of a pattern without boundary sides modulo an odd number.
-/
import Canon.Lemmas.Surface.CentralLattice
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The kernel of the edge form modulo an odd number

Let finitely many triangles have their sides labelled by edges through `side : F → Fin 3 → E`,
every label being carried by exactly two sides.  The corners are grouped into vertices, the
classes of `Surface.CornerGlued side`.  The vertex weight of a vertex `v` gives to an edge the
number of its ends at `v`; here it is any family `K` of weights whose value on the edge of a side
is the number of the two ends of that side which lie at `v`.

For an odd number `N` the number `2` is invertible modulo `N`, so every weight has corner numbers
modulo `N`.  The edge form of a weight against all weights is a multiple of `N` exactly when
these corner numbers are constant on every vertex, that is, when the weight is a combination of
vertex weights modulo `N`; the coefficients are unique modulo `N`.  This gives the kernel of the
edge form modulo `N` (Bonahon–Liu, Lemma 9) and its index, with no use of homology.

## Main results

* `Surface.sum_vertexWeight`: the vertex weights add up to the weight `2` on every edge.
* `Surface.edgeForm_vertexWeight_eq_zero`: the vertex weights pair to zero with all weights.
* `Surface.forall_dvd_edgeForm_iff_exists_vertex`: the kernel of the edge form modulo `N`.
* `Surface.forall_dvd_edgeForm_iff_exists_const_add`: the same kernel in terms of the constant
  weight `1` and the vertex weights of all but one vertex.
* `Surface.index_eq_pow_card_sub_card`: the index of the kernel.
-/

namespace Surface

open IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}
  {K : Quot (CornerGlued side) → E → ℤ}

open scoped Classical

variable (hK : ∀ v f j, K v (side f j) =
  (if Quot.mk (CornerGlued side) (f, j) = v then 1 else 0) +
    if Quot.mk (CornerGlued side) (f, j + 1) = v then 1 else 0)

include hK

/-- A combination of vertex weights on the edge of a side: the sum of the two coefficients at
the ends of the side. -/
theorem sum_mul_vertexWeight_side [Fintype (Quot (CornerGlued side))]
    (r : Quot (CornerGlued side) → ℤ) (f : F) (j : Fin 3) :
    ∑ v, r v * K v (side f j) = r (Quot.mk _ (f, j)) + r (Quot.mk _ (f, j + 1)) := by
  simp [hK, mul_add, Finset.sum_add_distrib]

/-- Every edge has two ends, so that the vertex weights add up to the weight `2` on every
edge. -/
theorem sum_vertexWeight [Fintype (Quot (CornerGlued side))]
    (hsur : ∀ e : E, ∃ f j, side f j = e) (e : E) : ∑ v, K v e = 2 := by
  obtain ⟨f, j, rfl⟩ := hsur e
  simpa using sum_mul_vertexWeight_side hK (fun _ => 1) f j

variable [Fintype F]

/-- The vertex weights are in the kernel of the edge form. -/
theorem edgeForm_vertexWeight_eq_zero (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (v : Quot (CornerGlued side)) (l : E → ℤ) :
    edgeForm side (K v) l = 0 := by
  rw [edgeForm_eq_sum_sideJump hs hb
    (x := fun f j => if Quot.mk (CornerGlued side) (f, j) = v then 1 else 0) (hK v)]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [sideJump_comp_mk hs hb (fun w => if w = v then 1 else 0) p, mul_zero]

/-- A combination of vertex weights is in the kernel of the edge form. -/
theorem edgeForm_sum_vertexWeight_eq_zero [Fintype (Quot (CornerGlued side))]
    (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (r : Quot (CornerGlued side) → ℤ) (l : E → ℤ) :
    edgeForm side (fun e => ∑ v, r v * K v e) l = 0 := by
  have h : (fun e => ∑ v, r v * K v e) = ∑ v, r v • K v := by
    funext e
    simp [Finset.sum_apply]
  rw [h, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_zsmul, AddMonoidHom.zsmul_apply, edgeForm_vertexWeight_eq_zero hK hs hb v l,
    smul_zero]

/-- **The kernel of the edge form modulo an odd number.**  For a pattern without boundary sides
and an odd number `N`, the edge form of a weight against every weight is a multiple of `N`
exactly when the weight is, modulo `N`, a combination of vertex weights. -/
theorem forall_dvd_edgeForm_iff_exists_vertex [Fintype (Quot (CornerGlued side))]
    (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (hsur : ∀ e : E, ∃ f j, side f j = e) {N : ℕ} (hN : Odd N) (k : E → ℤ) :
    (∀ l, (N : ℤ) ∣ edgeForm side k l) ↔
      ∃ r : Quot (CornerGlued side) → ℤ, ∀ e, (N : ℤ) ∣ k e - ∑ v, r v * K v e := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hN
    set x : F → Fin 3 → ℤ := fun f j =>
      ((c : ℤ) + 1) * (k (side f j) + k (side f (j + 2)) - k (side f (j + 1))) with hxdef
    set k' : E → ℤ := ((N : ℤ) + 1) • k with hk'
    have hx : ∀ f j, k' (side f j) = x f j + x f (j + 1) := by
      intro f j
      have h3 : j + 1 + 2 = j := by
        fin_cases j <;> rfl
      have h4 : j + 1 + 1 = j + 2 := by
        fin_cases j <;> rfl
      simp only [hk', hxdef, Pi.smul_apply, smul_eq_mul, h3, h4, hc]
      push_cast
      ring
    have hjump : ∀ p, (N : ℤ) ∣ sideJump side x p := by
      intro p
      have h1 : (N : ℤ) ∣ edgeForm side k' (Pi.single (side p.1 p.2) 1) := by
        rw [hk', map_zsmul, AddMonoidHom.zsmul_apply]
        exact Dvd.dvd.mul_left (h _) _
      rw [edgeForm_single hs hb hx, mul_one] at h1
      have h2 : sideJump side x p =
          ((c : ℤ) + 1) * (2 * sideJump side x p) - (N : ℤ) * sideJump side x p := by
        rw [hc]
        push_cast
        ring
      rw [h2]
      exact dvd_sub (Dvd.dvd.mul_left h1 _) (dvd_mul_right _ _)
    obtain ⟨r, y, k₁, -, hxy, hk₁⟩ :=
      exists_cornerNumbers_of_dvd_sideJump hs hb (m := N) (by omega) hx hjump
    refine ⟨r, fun e => ?_⟩
    obtain ⟨f, j, rfl⟩ := hsur e
    rw [sum_mul_vertexWeight_side hK]
    have h1 := hx f j
    rw [hxy f j, hxy f (j + 1), hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact ⟨k₁ (side f j) - k (side f j), by rw [hk₁]; linear_combination h1⟩
  · rintro ⟨r, hr⟩ l
    choose u hu using hr
    have h : k = (N : ℤ) • u + fun e => ∑ v, r v * K v e := by
      funext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hu e]
    rw [h, map_add, AddMonoidHom.add_apply, edgeForm_sum_vertexWeight_eq_zero hK hs hb,
      add_zero, map_zsmul, AddMonoidHom.zsmul_apply]
    exact dvd_mul_right _ _

omit [Fintype F] in
/-- The coefficients of the vertex weights are unique modulo an odd number: a combination that
vanishes modulo `N` has all coefficients divisible by `N`. -/
theorem dvd_of_forall_dvd_sum_vertexWeight [Fintype (Quot (CornerGlued side))] {N : ℕ}
    (hN : Odd N) {r : Quot (CornerGlued side) → ℤ}
    (h : ∀ e, (N : ℤ) ∣ ∑ v, r v * K v e) (v : Quot (CornerGlued side)) : (N : ℤ) ∣ r v := by
  obtain ⟨⟨f, j⟩, rfl⟩ := Quot.exists_rep v
  obtain ⟨c, hc⟩ := hN
  set R : Fin 3 → ℤ := fun i => r (Quot.mk _ (f, i)) with hR
  have e : ∀ i : Fin 3, (N : ℤ) ∣ R i + R (i + 1) := fun i => by
    have h1 := h (side f i)
    rwa [sum_mul_vertexWeight_side hK] at h1
  have h3 : j + 2 + 1 = j := by
    fin_cases j <;> rfl
  have h4 : j + 1 + 1 = j + 2 := by
    fin_cases j <;> rfl
  have e0 := e j
  have e1 := e (j + 1)
  have e2 := e (j + 2)
  rw [h4] at e1
  rw [h3] at e2
  have h5 : (N : ℤ) ∣ 2 * R j := by
    have h6 : 2 * R j = (R j + R (j + 1)) + (R (j + 2) + R j) - (R (j + 1) + R (j + 2)) := by ring
    rw [h6]
    exact dvd_sub (dvd_add e0 e2) e1
  have h7 : R j = ((c : ℤ) + 1) * (2 * R j) - (N : ℤ) * R j := by
    rw [hc]
    push_cast
    ring
  change (N : ℤ) ∣ R j
  rw [h7]
  exact dvd_sub (Dvd.dvd.mul_left h5 _) (dvd_mul_right _ _)

/-- **Generators of the kernel modulo an odd number.**  The edge form of a weight against every
weight is a multiple of `N` exactly when, modulo `N`, the weight is a multiple of the constant
weight `1` plus a combination of the vertex weights of the vertices other than a given one. -/
theorem forall_dvd_edgeForm_iff_exists_const_add [Fintype (Quot (CornerGlued side))]
    (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (hsur : ∀ e : E, ∃ f j, side f j = e) {N : ℕ} (hN : Odd N) (v₀ : Quot (CornerGlued side))
    (k : E → ℤ) :
    (∀ l, (N : ℤ) ∣ edgeForm side k l) ↔
      ∃ (c : ℤ) (r : Quot (CornerGlued side) → ℤ), r v₀ = 0 ∧
        ∀ e, (N : ℤ) ∣ k e - (c + ∑ v, r v * K v e) := by
  rw [forall_dvd_edgeForm_iff_exists_vertex hK hs hb hsur hN]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨2 * r v₀, fun v => r v - r v₀, sub_self _, fun e => ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vertexWeight hK hsur]
    rw [mul_comm 2 (r v₀), add_sub_cancel]
    exact hr e
  · rintro ⟨c, r, -, hr⟩
    obtain ⟨m, hm⟩ := hN
    refine ⟨fun v => r v + c * (m + 1), fun e => ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vertexWeight hK hsur]
    have h1 : k e - (∑ v, r v * K v e + c * (m + 1) * 2) =
        k e - (c + ∑ v, r v * K v e) - (N : ℤ) * c := by
      rw [hm]
      push_cast
      ring
    rw [h1]
    exact dvd_sub (hr e) (dvd_mul_right _ _)

omit [Fintype F] in
/-- The coefficients of the constant weight `1` and of the vertex weights of the vertices other
than a given one are unique modulo an odd number. -/
theorem dvd_of_forall_dvd_const_add [Fintype (Quot (CornerGlued side))]
    (hsur : ∀ e : E, ∃ f j, side f j = e) {N : ℕ} (hN : Odd N) {v₀ : Quot (CornerGlued side)}
    {c : ℤ} {r : Quot (CornerGlued side) → ℤ} (hr₀ : r v₀ = 0)
    (h : ∀ e, (N : ℤ) ∣ c + ∑ v, r v * K v e) :
    (N : ℤ) ∣ c ∧ ∀ v, (N : ℤ) ∣ r v := by
  obtain ⟨m, hm⟩ := id hN
  have h1 := dvd_of_forall_dvd_sum_vertexWeight hK hN (r := fun v => r v + c * (m + 1))
    fun e => by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vertexWeight hK hsur]
      have h2 : ∑ v, r v * K v e + c * (m + 1) * 2 =
          c + ∑ v, r v * K v e + (N : ℤ) * c := by
        rw [hm]
        push_cast
        ring
      rw [h2]
      exact dvd_add (h e) (dvd_mul_right _ _)
  have h3 : (N : ℤ) ∣ c := by
    have h4 := h1 v₀
    simp only [hr₀, zero_add] at h4
    have h5 : c = 2 * (c * (m + 1)) - (N : ℤ) * c := by
      rw [hm]
      push_cast
      ring
    rw [h5]
    exact dvd_sub (Dvd.dvd.mul_left h4 _) (dvd_mul_right _ _)
  exact ⟨h3, fun v => (dvd_add_left (h3.mul_right _)).1 (h1 v)⟩

/-- **The index of the kernel modulo an odd number.**  For a pattern without boundary sides with
`V` vertices there are at least `V` edges, and the weights whose edge form against all weights is
a multiple of the odd number `N` form a subgroup of index `N ^ (#E - V)`. -/
theorem index_eq_pow_card_sub_card [Fintype E] [Fintype (Quot (CornerGlued side))]
    (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (hsur : ∀ e : E, ∃ f j, side f j = e) {N : ℕ} (hN : Odd N) (G : AddSubgroup (E → ℤ))
    (hG : ∀ k, k ∈ G ↔ ∀ l, (N : ℤ) ∣ edgeForm side k l) :
    G.index * N ^ Fintype.card (Quot (CornerGlued side)) = N ^ Fintype.card E := by
  have : NeZero N := ⟨by obtain ⟨m, hm⟩ := hN; omega⟩
  let φ : (E → ℤ) →+ (E → ZMod N) :=
    AddMonoidHom.compLeft (Int.castAddHom (ZMod N)) E
  let ψ : (Quot (CornerGlued side) → ZMod N) →+ (E → ZMod N) :=
    AddMonoidHom.mk' (fun r e => ∑ v, r v * (K v e : ZMod N)) fun a b => by
      funext e
      simp [add_mul, Finset.sum_add_distrib]
  have hφ : Function.Surjective φ := fun w =>
    ⟨fun e => ((w e).val : ℤ), funext fun e => by simp [φ]⟩
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    funext v
    have h1 := dvd_of_forall_dvd_sum_vertexWeight hK hN (r := fun w => ((r w).val : ℤ))
      (fun e => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ψ] using congrFun hr e) v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    simpa using h1
  have hcomap : G = ψ.range.comap φ := by
    ext k
    rw [hG, forall_dvd_edgeForm_iff_exists_vertex hK hs hb hsur hN, AddSubgroup.mem_comap,
      AddMonoidHom.mem_range]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨fun v => (r v : ZMod N), funext fun e => ?_⟩
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 (hr e)
      rw [Int.cast_sub, sub_eq_zero] at h1
      simp [φ, ψ, h1]
    · rintro ⟨r, hr⟩
      refine ⟨fun v => ((r v).val : ℤ), fun e => ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      simpa [φ, ψ] using (congrFun hr e).symm
  rw [hcomap, AddSubgroup.index_comap_of_surjective _ hφ]
  have h2 : Nat.card ψ.range = N ^ Fintype.card (Quot (CornerGlued side)) := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective hψ).toEquiv]
    simp
  rw [← h2, AddSubgroup.index_mul_card]
  simp

end Surface
