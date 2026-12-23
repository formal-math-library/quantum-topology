import Canon.Lemmas.Subfactor.ADE.FlatCount

/-!
# The flat fields at the branch height

Let the height from `o` be injective below `k`, with two vertices `x`, `y` at height `k`, and
let a cap-free eigenfunction of the rotation take opposite non-zero values on the two closed
walks at `o` that climb to `x` and to `y` and come back. Then the flat fields into the `j`-th
power of `α ᾱ` form, for every `j ≤ k`, a space of dimension the number of closed walks of
length `2 j` at `o` (`Subfactor.StringGraph.EpsilonData.finrank_flat_power_of_capFree`).
-/

namespace Subfactor

namespace StringGraph

/-- The closed walk which climbs along `u` to `z` and comes back. -/
def climb {K : StringGraph} (k : ℕ) (u : ℕ → K.V) (z : K.V) (i : ZMod (2 * k)) : K.V :=
  if i.val = k then z else u (min i.val (2 * k - i.val))

namespace EpsilonData

variable {K : StringGraph} (d : EpsilonData K)

/-- A closed walk at `o` has height at most the numbers of steps from both ends, and these if it
reaches `k` in the middle. -/
theorem ht_vertices {o : K.V} {k j : ℕ} (D : HeightData K o k) (p : d.EdgeAt j o)
    (i : Fin (2 * j + 1)) : D.ht (d.vertices j p.1 i) ≤ min i.val (2 * j - i.val) ∧
      (j ≤ D.ht (d.vertices j p.1 ⟨j, by omega⟩) →
        D.ht (d.vertices j p.1 i) = min i.val (2 * j - i.val)) := by
  have h0 : D.ht o = 0 := (D.eq_zero_iff o).mpr rfl
  have hw := d.adj_vertices j p.1
  have h1 := (ht_sub_le D hw 0 i.val (by rw [Fin.val_zero]; omega)).1
  have h2 := (ht_sub_le D hw i (2 * j - i.val) (by omega)).2
  simp only [show (⟨(0 : Fin (2 * j + 1)).val + i.val, by rw [Fin.val_zero]; omega⟩ :
    Fin (2 * j + 1)) = i from Fin.ext (Nat.zero_add _), (d.vertices_zero j p.1).trans p.2.1,
    h0] at h1
  simp only [show (⟨i.val + (2 * j - i.val), by omega⟩ : Fin (2 * j + 1)) = Fin.last (2 * j)
    from Fin.ext (by simp; omega), (d.vertices_last j p.1).trans p.2.2, h0] at h2
  refine ⟨by omega, fun hj => ?_⟩
  rcases le_total i.val j with hle | hle
  · have := (ht_sub_le D hw i (j - i.val) (by omega)).1
    simp only [show (⟨i.val + (j - i.val), by omega⟩ : Fin (2 * j + 1)) = ⟨j, by omega⟩ from
      Fin.ext (by simp; omega)] at this
    omega
  · have := (ht_sub_le D hw ⟨j, by omega⟩ (i.val - j) (by simp; omega)).2
    simp only [show (⟨j + (i.val - j), by omega⟩ : Fin (2 * j + 1)) = i from
      Fin.ext (by simp; omega)] at this
    omega

/-- **The flat fields at the branch height.** -/
theorem finrank_flat_power_of_capFree (hK : K.IsConnected) {o : K.V} {k : ℕ} [NeZero (2 * k)]
    (D : HeightData K o k) {u : ℕ → K.V} (hu : ∀ i < k, D.ht (u i) = i) {x y : K.V}
    (htips : ∀ v, D.ht v = k → v = x ∨ v = y) {g : (ZMod (2 * k) → K.V) → ℂ} {η : ℂ}
    (hg : CupInsertion.IsCapFree K.adj g η) (hηn : η ^ (2 * k) = 1)
    (hη : η * d.ε ^ (2 * k + 2) = -1) (hx : g (climb k u x) ≠ 0)
    (hy : g (climb k u y) = -g (climb k u x)) {j : ℕ} (hj : j ≤ k) :
    Module.finrank ℂ (Connection.Flat (Connection.one K) (d.power j)) =
      (K.adjMatrix ^ (2 * j)) o o := by
  refine d.finrank_flat_power hK D hj fun p q hpq hprof => ?_
  have hprof' : (fun i => D.ht (d.vertices j p.1 i)) = fun i => D.ht (d.vertices j q.1 i) :=
    List.ofFn_injective (by simpa [profile, List.map_ofFn, Function.comp_def] using hprof)
  have hfun : ∀ i, D.ht (d.vertices j q.1 i) = D.ht (d.vertices j p.1 i) := fun i =>
    (congrFun hprof' i).symm
  obtain ⟨m, hm⟩ : ∃ m, d.vertices j q.1 m ≠ d.vertices j p.1 m := by
    by_contra hcon
    push Not at hcon
    exact hpq (Subtype.ext (d.vertices_injective j (funext fun i => (hcon i).symm)))
  have hmk : k ≤ D.ht (d.vertices j p.1 m) := by
    by_contra hlt
    exact hm (D.inj (hfun m) (by rw [hfun m]; omega))
  have hmle := (d.ht_vertices D p m).1
  obtain rfl : j = k := by omega
  -- the middle of a walk with this profile is a tip, the other vertices are those of `u`
  have hmid : j ≤ D.ht (d.vertices j p.1 ⟨j, by omega⟩) := by
    rwa [show (⟨j, by omega⟩ : Fin (2 * j + 1)) = m from Fin.ext (by simp; omega)]
  have hclimb : ∀ z : d.EdgeAt j o,
      (∀ i, D.ht (d.vertices j z.1 i) = D.ht (d.vertices j p.1 i)) →
      ∀ i : Fin (2 * j + 1), i.val ≠ j →
        d.vertices j z.1 i = u (min i.val (2 * j - i.val)) := fun z hz i hi =>
    D.inj (by rw [hz, (d.ht_vertices D p i).2 hmid, hu _ (by omega)])
      (by rw [hz, (d.ht_vertices D p i).2 hmid]; omega)
  have hloop : ∀ z : d.EdgeAt j o,
      (∀ i, D.ht (d.vertices j z.1 i) = D.ht (d.vertices j p.1 i)) →
      d.loop j z.1 = climb j u (d.vertices j z.1 ⟨j, by omega⟩) := fun z hz => funext fun i => by
    rw [loop, climb]
    split_ifs with hi
    · simp only [hi]
    · exact hclimb z hz _ hi
  have htip : ∀ z : d.EdgeAt j o,
      (∀ i, D.ht (d.vertices j z.1 i) = D.ht (d.vertices j p.1 i)) →
      d.vertices j z.1 ⟨j, by omega⟩ = x ∨ d.vertices j z.1 ⟨j, by omega⟩ = y := fun z hz =>
    htips _ (by rw [hz, (d.ht_vertices D p _).2 hmid]; simp only; omega)
  have hext : ∀ z z' : d.EdgeAt j o,
      (∀ i, D.ht (d.vertices j z.1 i) = D.ht (d.vertices j p.1 i)) →
      (∀ i, D.ht (d.vertices j z'.1 i) = D.ht (d.vertices j p.1 i)) →
      d.vertices j z.1 ⟨j, by omega⟩ = d.vertices j z'.1 ⟨j, by omega⟩ → z = z' := by
    intro z z' hz hz' h
    refine Subtype.ext (d.vertices_injective j (funext fun i => ?_))
    by_cases hi : i.val = j
    · rwa [show i = ⟨j, by omega⟩ from Fin.ext hi]
    · rw [hclimb z hz i hi, hclimb z' hz' i hi]
  refine ⟨fun z hz => ?_, d.field j g, d.field_mem_flat hg hηn hη, ?_⟩
  · have hz0 : (fun i => D.ht (d.vertices j z.1 i)) = fun i => D.ht (d.vertices j p.1 i) :=
      List.ofFn_injective (by simpa [profile, List.map_ofFn, Function.comp_def] using hz)
    have hz' : ∀ i, D.ht (d.vertices j z.1 i) = D.ht (d.vertices j p.1 i) := congrFun hz0
    have hne : d.vertices j p.1 ⟨j, by omega⟩ ≠ d.vertices j q.1 ⟨j, by omega⟩ := fun h =>
      hpq (hext p q (fun _ => rfl) hfun h)
    have hzmid : d.vertices j z.1 ⟨j, by omega⟩ = d.vertices j p.1 ⟨j, by omega⟩ ∨
        d.vertices j z.1 ⟨j, by omega⟩ = d.vertices j q.1 ⟨j, by omega⟩ := by
      rcases htip z hz' with h | h <;> rcases htip p (fun _ => rfl) with h' | h' <;>
        rcases htip q hfun with h'' | h'' <;>
        first
          | exact Or.inl (h.trans h'.symm)
          | exact Or.inr (h.trans h''.symm)
          | exact absurd (h'.trans h''.symm) hne
    exact hzmid.imp (hext z p hz' fun _ => rfl) (hext z q hz' hfun)
  · have hends : ∀ z : d.EdgeAt j o, d.vertices j z.1 0 = o ∧
        d.vertices j z.1 (Fin.last (2 * j)) = o := fun z =>
      ⟨(d.vertices_zero j z.1).trans z.2.1, (d.vertices_last j z.1).trans z.2.2⟩
    set w : d.EdgeAt j o → ℝ := fun z =>
      (K.μ o * ∏ i : Fin (2 * j), Real.sqrt (K.μ (d.vertices j z.1 i.castSucc)))⁻¹ with hw
    have hpos : ∀ z, 0 < w z := fun z => inv_pos.mpr
      (mul_pos (K.μ_pos _) (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (K.μ_pos _)))
    have hval : ∀ z : d.EdgeAt j o, d.field j g z.1 o = (w z : ℂ) * g (d.loop j z.1) := by
      intro z
      rw [field, Matrix.of_apply, if_pos (hends z), hw, Complex.ofReal_inv]
      ring
    simp only [hval, hloop p (fun _ => rfl), hloop q hfun]
    rcases htip p (fun _ => rfl) with hpx | hpy <;> rcases htip q hfun with hqx | hqy
    · exact absurd (hext p q (fun _ => rfl) hfun (hpx.trans hqx.symm)) hpq
    · exact ⟨w p, w q, g (climb j u x), hpos p, hpos q, hx, by rw [hpx],
        by rw [hqy, hy, mul_neg]⟩
    · exact ⟨w p, w q, -g (climb j u x), hpos p, hpos q, neg_ne_zero.mpr hx, by rw [hpy, hy],
        by rw [hqx, mul_neg, neg_neg]⟩
    · exact absurd (hext p q (fun _ => rfl) hfun (hpy.trans hqy.symm)) hpq

end EpsilonData

end StringGraph

end Subfactor
