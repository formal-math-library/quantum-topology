/-
The chain of wall weights from the highest root of `E₈` to its fourth fundamental weight, at
level `30`.
-/
import Canon.Lemmas.RootSystem.E8Top
import Canon.Lemmas.RootSystem.Walls.Defs

/-!
# The walls of `E₈` at level `30` between the fundamental weights `ϖ₈, ϖ₇, …, ϖ₄`

Let `C` be the Cartan datum of the simple Lie algebra of type `E₈`: its Cartan matrix is that of
`E₈` along a bijection `e` of its index type with `Fin 8` (Bourbaki's labels, starting at `0`, as
in `CartanMatrix.E₈`).  At `ℓ = 30`, the Coxeter number, the walls of the linkage relation are
the hyperplanes `⟨v, β^∨⟩ = 30 m` of the positive roots
(`CartanDatum.isWallAt_thirty_iff_of_cartan_eq_E₈`), and no weight lies on the upper wall of the
alcove `{0}`, so that the alcove of the highest root `θ = ϖ₈` cannot be entered from the alcove
of `0` through a weight on their common wall.  The alcoves of the fundamental weights
`ϖ₈, ϖ₇, ϖ₆, ϖ₅, ϖ₄` are entered one from the other instead:

* these five weights are regular (`CartanDatum.isRegularAt_single_of_cartan_eq_E₈`);
* between `ϖ₈` and `ϖ₇` lies `ϖ₁`, between `ϖ₇` and `ϖ₆` lies `ϖ₂`, between `ϖ₆` and `ϖ₅` lies
  `ϖ₃`, between `ϖ₅` and `ϖ₄` lies `ϖ₃ + ϖ₈`: a dominant weight `x` with `x + ρ` on exactly one
  wall, at level `30`, not separated by a wall from either neighbour, the second neighbour
  lying above the wall of `x` (`CartanDatum.exists_wall_weight_between_of_cartan_eq_E₈`);
* `ϖ₁, ϖ₂, ϖ₃` lie on walls (`CartanDatum.exists_isWallAt_single_of_cartan_eq_E₈`).

The pairing of a weight with the coroot of a root `β` of `E₈` is `∑ i, β i * x i`.  A positive
root of height at most `23` pairs with `x + ρ` to a number between `1` and `29` for each of the
nine weights `x` of the chain, as `β` is below the highest root; the six positive roots of height
at least `24` are checked one by one.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {e : I ≃ Fin 8}

omit [DecidableEq I] in
/-- The hyperplane `⟨v, β^∨⟩ = n` is a wall of `E₈` at `ℓ = 30` exactly when `β` is a positive
root and `30` divides `n`. -/
theorem isWallAt_thirty_iff_of_cartan_eq_E₈ (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ} {n : ℤ} :
    C.IsWallAt 30 β n ↔ β ∈ C.positiveRoots ∧ (30 : ℤ) ∣ n := by
  obtain ⟨i₀, hi₀⟩ := hC.2.2
  refine and_congr_right fun hβ => ?_
  rw [rootNorm_of_cartan_apply_eq_E₈ he β i₀,
    sum_mul_toWeight_of_mem_roots_of_cartan_apply_eq_E₈ he hβ.1, hi₀]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by push_cast at hc; omega⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by push_cast; omega⟩

section Aux

omit [DecidableEq I] in
/-- The pairing of a weight of `E₈`, shifted by `ρ`, with the coroot of a root, in Bourbaki's
labels. -/
private theorem corootPairing_comp_add_rho
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ} (hβ : β ∈ C.roots)
    (t : Fin 8 → ℤ) :
    C.corootPairing β ((fun i => t (e i)) + C.rho) = ∑ k, β (e.symm k) * (t k + 1) := by
  rw [corootPairing_of_cartan_apply_eq_E₈ he hβ, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [rho]

/-- An element of the root lattice of `E₈` with nonnegative coordinates `t` and
`∑ k, t k * ⟨t, α_k^∨⟩ = 2` is a positive root. -/
private theorem comp_mem_positiveRoots
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {t : Fin 8 → ℤ} (ht : ∀ k, 0 ≤ t k)
    (hn : ∑ k, t k * (CartanMatrix.E₈.mulVec t) k = 2) :
    (fun i => t (e i)) ∈ C.positiveRoots := by
  rw [mem_positiveRoots_iff_of_cartan_apply_eq_E₈ he, toWeight_comp_of_cartan_apply_eq_E₈ he]
  exact ⟨fun i => ht (e i), (e.sum_comp fun k => t k * (CartanMatrix.E₈.mulVec t) k).trans hn⟩

/-- The coordinates of the six positive roots of `E₈` of height at least `24`. -/
private def tops : List (Fin 8 → ℤ) :=
  [![2, 3, 4, 6, 5, 4, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 1], ![2, 3, 4, 6, 5, 4, 2, 1],
    ![2, 3, 4, 6, 5, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1], ![2, 3, 4, 5, 4, 3, 2, 1]]

/-- A positive root of `E₈` is one of the six highest, or pairs with `t + ρ` to a number
strictly between `0` and `30`, for every weight with nonnegative coordinates `t` whose pairing
with the coroot of the highest root is at most `6`. -/
private theorem mem_tops_or_pairing_lt
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {β : I → ℤ}
    (hβ : β ∈ C.positiveRoots) :
    (∃ u ∈ tops, β = fun i => u (e i)) ∨
      ∀ t : Fin 8 → ℤ, (∀ k, 0 ≤ t k) →
        ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t k ≤ 6 →
        0 < C.corootPairing β ((fun i => t (e i)) + C.rho) ∧
          C.corootPairing β ((fun i => t (e i)) + C.rho) < 30 := by
  by_cases hht : 24 ≤ ∑ i, β i
  · left
    rcases eq_of_mem_positiveRoots_of_le_sum_of_cartan_apply_eq_E₈ he hβ hht with
      h | h | h | h | h | h <;> exact ⟨_, by simp [tops], h⟩
  · right
    intro t ht hlow
    have hθ := isGreatest_roots_of_cartan_apply_eq_E₈ he
    have hb0 : ∀ k, 0 ≤ β (e.symm k) := fun k => hβ.2 (e.symm k)
    have hbθ : ∀ k, β (e.symm k) ≤ (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k := fun k => by
      simpa only [Equiv.apply_symm_apply] using hθ.2 hβ.1 (e.symm k)
    have hsum : ∑ k, β (e.symm k) = ∑ i, β i := e.symm.sum_comp β
    have hpos : 0 < ∑ i, β i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_zero_of_mem_roots hβ.1)
      exact Finset.sum_pos' (fun j _ => hβ.2 j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hβ.2 i) (Ne.symm hi)⟩
    have hp : ∑ k, β (e.symm k) * (t k + 1) = ∑ k, β (e.symm k) * t k + ∑ i, β i := by
      rw [← hsum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hx0 : 0 ≤ ∑ k, β (e.symm k) * t k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hb0 k) (ht k)
    have hx6 : ∑ k, β (e.symm k) * t k ≤ 6 :=
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hbθ k) (ht k)).trans hlow
    rw [corootPairing_comp_add_rho he hβ.1, hp]
    omega

/-- The pairing of `t + ρ` with the coroot of the root of `E₈` with coordinates `u`. -/
private def pair (u t : Fin 8 → ℤ) : ℤ :=
  ∑ k, u k * (t k + 1)

omit [DecidableEq I] in
/-- For a Cartan datum whose Cartan matrix is that of `E₈` along the numbering `e`, the coroot of
the root with the coordinates `u` pairs with the weight with the coordinates `t`, shifted by `ρ`, to
`pair u t`. -/
private theorem corootPairing_comp_comp_add_rho
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {u : Fin 8 → ℤ}
    (hu : (fun i => u (e i)) ∈ C.roots) (t : Fin 8 → ℤ) :
    C.corootPairing (fun i => u (e i)) ((fun i => t (e i)) + C.rho) = pair u t := by
  rw [corootPairing_comp_add_rho he hu]
  simp only [Equiv.apply_symm_apply, pair]

/-- A weight of `E₈` with nonnegative coordinates `t`, small against the highest root, that
pairs with none of the six highest roots to `30` is regular at `30`. -/
private theorem isRegularAt_comp (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (t : Fin 8 → ℤ)
    (ht : ∀ k, 0 ≤ t k) (hlow : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t k ≤ 6)
    (htop : ∀ u ∈ tops, 0 < pair u t ∧ pair u t < 60 ∧ pair u t ≠ 30) :
    C.IsRegularAt 30 fun i => t (e i) := by
  intro β n hw
  rw [isWallAt_thirty_iff_of_cartan_eq_E₈ hC he] at hw
  obtain ⟨hβ, m, rfl⟩ := hw
  rcases mem_tops_or_pairing_lt he hβ with ⟨u, hu, rfl⟩ | h
  · rw [corootPairing_comp_comp_add_rho he hβ.1]
    have := htop u hu
    omega
  · have := h t ht hlow
    omega

/-- Two weights of `E₈` with nonnegative coordinates, small against the highest root, whose
pairings with each of the six highest roots lie in one of the closed intervals `[0, 30]`,
`[30, 60]` are not separated by a wall at `30`. -/
private theorem notSeparatedAt_comp (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (t t' : Fin 8 → ℤ)
    (ht : ∀ k, 0 ≤ t k) (hlow : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t k ≤ 6)
    (ht' : ∀ k, 0 ≤ t' k)
    (hlow' : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t' k ≤ 6)
    (htop : ∀ u ∈ tops, 0 < pair u t ∧ pair u t < 60 ∧ 0 < pair u t' ∧ pair u t' < 60 ∧
      ((pair u t ≤ 30 ∧ pair u t' ≤ 30) ∨ (30 ≤ pair u t ∧ 30 ≤ pair u t'))) :
    C.NotSeparatedAt 30 (fun i => t (e i)) fun i => t' (e i) := by
  intro β n hw
  rw [isWallAt_thirty_iff_of_cartan_eq_E₈ hC he] at hw
  obtain ⟨hβ, m, rfl⟩ := hw
  rcases mem_tops_or_pairing_lt he hβ with ⟨u, hu, rfl⟩ | h
  · rw [corootPairing_comp_comp_add_rho he hβ.1, corootPairing_comp_comp_add_rho he hβ.1]
    have := htop u hu
    constructor <;> omega
  · have h1 := h t ht hlow
    have h2 := h t' ht' hlow'
    constructor <;> omega

/-- A weight of `E₈` with nonnegative coordinates `t`, small against the highest root, that
pairs to `30` with exactly one of the six highest roots, the root `u₀`, lies on the wall of `u₀`
at `30` and on no other wall at `30`. -/
private theorem eq_comp_of_isWallAt (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (t u₀ : Fin 8 → ℤ)
    (ht : ∀ k, 0 ≤ t k) (hlow : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t k ≤ 6)
    (htop : ∀ u ∈ tops, 0 < pair u t ∧ pair u t < 60 ∧ (pair u t = 30 → u = u₀))
    {β : I → ℤ} {n : ℤ} (hw : C.IsWallAt 30 β n)
    (h : C.corootPairing β ((fun i => t (e i)) + C.rho) = n) :
    β = (fun i => u₀ (e i)) ∧ n = 30 := by
  rw [isWallAt_thirty_iff_of_cartan_eq_E₈ hC he] at hw
  obtain ⟨hβ, m, rfl⟩ := hw
  rcases mem_tops_or_pairing_lt he hβ with ⟨u, hu, rfl⟩ | h'
  · rw [corootPairing_comp_comp_add_rho he hβ.1] at h
    obtain ⟨h1, h2, h3⟩ := htop u hu
    have h30 : pair u t = 30 := by omega
    exact ⟨by rw [h3 h30], by omega⟩
  · have := h' t ht hlow
    omega

/-- The wall weight with coordinates `t` between the weights with coordinates `p` and `q`: the
data of the chain from the arithmetic of the pairings with the six highest roots. -/
private theorem exists_wall_weight_between_aux (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (p t q u₀ : Fin 8 → ℤ)
    (hp : ∀ k, 0 ≤ p k) (hlowp : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * p k ≤ 6)
    (ht : ∀ k, 0 ≤ t k) (hlow : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * t k ≤ 6)
    (hq : ∀ k, 0 ≤ q k) (hlowq : ∑ k, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) k * q k ≤ 6)
    (hu₀ : ∀ k, 0 ≤ u₀ k) (hn₀ : ∑ k, u₀ k * (CartanMatrix.E₈.mulVec u₀) k = 2)
    (h₀ : pair u₀ t = 30) (h₀q : 30 ≤ pair u₀ q)
    (htop : ∀ u ∈ tops, 0 < pair u t ∧ pair u t < 60 ∧ (pair u t = 30 → u = u₀) ∧
      0 < pair u p ∧ pair u p < 60 ∧ 0 < pair u q ∧ pair u q < 60 ∧
      ((pair u p ≤ 30 ∧ pair u t ≤ 30) ∨ (30 ≤ pair u p ∧ 30 ≤ pair u t)) ∧
      ((pair u t ≤ 30 ∧ pair u q ≤ 30) ∨ (30 ≤ pair u t ∧ 30 ≤ pair u q))) :
    ∃ x β₀ : I → ℤ, C.IsDominant x ∧ C.IsWallAt 30 β₀ 30 ∧
      C.corootPairing β₀ (x + C.rho) = 30 ∧
      (∀ β n β' n', C.IsWallAt 30 β n → C.IsWallAt 30 β' n' →
        C.corootPairing β (x + C.rho) = n → C.corootPairing β' (x + C.rho) = n' → β = β') ∧
      C.NotSeparatedAt 30 (fun i => p (e i)) x ∧ C.NotSeparatedAt 30 x (fun i => q (e i)) ∧
      ∀ β n, C.IsWallAt 30 β n → C.corootPairing β (x + C.rho) = n →
        n ≤ C.corootPairing β ((fun i => q (e i)) + C.rho) := by
  have h0 := comp_mem_positiveRoots he hu₀ hn₀
  have hone : ∀ {β : I → ℤ} {n : ℤ}, C.IsWallAt 30 β n →
      C.corootPairing β ((fun i => t (e i)) + C.rho) = n →
      β = (fun i => u₀ (e i)) ∧ n = 30 := fun hw h =>
    eq_comp_of_isWallAt hC he t u₀ ht hlow (fun u hu => ⟨(htop u hu).1, (htop u hu).2.1,
      (htop u hu).2.2.1⟩) hw h
  refine ⟨fun i => t (e i), fun i => u₀ (e i), fun i => ht (e i),
    (isWallAt_thirty_iff_of_cartan_eq_E₈ hC he).2 ⟨h0, dvd_refl _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [corootPairing_comp_comp_add_rho he h0.1, h₀]
  · intro β n β' n' hw hw' h h'
    rw [(hone hw h).1, (hone hw' h').1]
  · refine notSeparatedAt_comp hC he p t hp hlowp ht hlow fun u hu => ?_
    obtain ⟨h1, h2, -, h4, h5, -, -, h8, -⟩ := htop u hu
    exact ⟨h4, h5, h1, h2, h8⟩
  · refine notSeparatedAt_comp hC he t q ht hlow hq hlowq fun u hu => ?_
    obtain ⟨h1, h2, -, -, -, h6, h7, -, h9⟩ := htop u hu
    exact ⟨h1, h2, h6, h7, h9⟩
  · intro β n hw h
    obtain ⟨rfl, rfl⟩ := hone hw h
    rw [corootPairing_comp_comp_add_rho he h0.1]
    exact h₀q

omit [Fintype I] in
/-- A fundamental weight in the coordinates of `Fin 8`. -/
private theorem single_symm_eq (a : Fin 8) :
    (Pi.single (e.symm a) 1 : I → ℤ) = fun i => (Pi.single a 1 : Fin 8 → ℤ) (e i) := by
  funext i
  simp only [Pi.single_apply, Equiv.eq_symm_apply]

end Aux

/-- The fundamental weights `ϖ₄, …, ϖ₈` of `E₈` are regular at `ℓ = 30`. -/
theorem isRegularAt_single_of_cartan_eq_E₈ (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {a : Fin 8} (ha : 3 ≤ a.val) :
    C.IsRegularAt 30 (Pi.single (e.symm a) 1) := by
  have ha' : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
    revert ha
    revert a
    decide
  rw [single_symm_eq]
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    exact isRegularAt_comp hC he _ (by decide) (by decide) (by decide)

/-- The fundamental weights `ϖ₁, ϖ₂, ϖ₃` of `E₈` lie on walls at `ℓ = 30`: those of the roots
`θ - α₈`, `θ - α₈ - α₇`, `θ - α₈ - α₇ - α₆` at level `30`. -/
theorem exists_isWallAt_single_of_cartan_eq_E₈ (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {a : Fin 8} (ha : a.val < 3) :
    ∃ β, C.IsWallAt 30 β 30 ∧ C.corootPairing β (Pi.single (e.symm a) 1 + C.rho) = 30 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by
    revert ha
    revert a
    decide
  have key : ∀ (a : Fin 8) (u : Fin 8 → ℤ), (∀ k, 0 ≤ u k) →
      ∑ k, u k * (CartanMatrix.E₈.mulVec u) k = 2 → pair u (Pi.single a 1) = 30 →
      ∃ β, C.IsWallAt 30 β 30 ∧ C.corootPairing β (Pi.single (e.symm a) 1 + C.rho) = 30 := by
    intro a u hu hn h
    have h0 := comp_mem_positiveRoots (C := C) he hu hn
    refine ⟨fun i => u (e i), (isWallAt_thirty_iff_of_cartan_eq_E₈ hC he).2 ⟨h0, dvd_refl _⟩, ?_⟩
    rw [single_symm_eq, corootPairing_comp_comp_add_rho he h0.1, h]
  rcases ha' with rfl | rfl | rfl
  · exact key 0 ![2, 3, 4, 6, 5, 4, 3, 1] (by decide) (by decide) (by decide)
  · exact key 1 ![2, 3, 4, 6, 5, 4, 2, 1] (by decide) (by decide) (by decide)
  · exact key 2 ![2, 3, 4, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide)

/-- **The chain of wall weights of `E₈` at `ℓ = 30`.**  For each of the fundamental weights
`y = ϖ₄, ϖ₅, ϖ₆, ϖ₇` there is a dominant weight `x` between the next fundamental weight
`y' = ϖ₅, ϖ₆, ϖ₇, ϖ₈` and `y` (in Bourbaki's labels `x = ϖ₃ + ϖ₈, ϖ₃, ϖ₂, ϖ₁`): the point
`x + ρ` lies on exactly one wall, that of a positive root `β₀` at level `30`; no wall separates
`y' + ρ` from `x + ρ`, nor `x + ρ` from `y + ρ`; and `y + ρ` is not below the wall of
`x + ρ`. -/
theorem exists_wall_weight_between_of_cartan_eq_E₈ (hC : C.IsSimple)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {a : Fin 8} (ha3 : 3 ≤ a.val)
    (ha7 : a.val < 7) :
    ∃ x β₀ : I → ℤ, C.IsDominant x ∧ C.IsWallAt 30 β₀ 30 ∧
      C.corootPairing β₀ (x + C.rho) = 30 ∧
      (∀ β n β' n', C.IsWallAt 30 β n → C.IsWallAt 30 β' n' →
        C.corootPairing β (x + C.rho) = n → C.corootPairing β' (x + C.rho) = n' → β = β') ∧
      C.NotSeparatedAt 30 (Pi.single (e.symm (a + 1)) 1) x ∧
      C.NotSeparatedAt 30 x (Pi.single (e.symm a) 1) ∧
      ∀ β n, C.IsWallAt 30 β n → C.corootPairing β (x + C.rho) = n →
        n ≤ C.corootPairing β (Pi.single (e.symm a) 1 + C.rho) := by
  have ha : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
    revert ha3 ha7
    revert a
    decide
  rw [single_symm_eq, single_symm_eq]
  rcases ha with rfl | rfl | rfl | rfl
  · exact exists_wall_weight_between_aux hC he (Pi.single 4 1) ![0, 0, 1, 0, 0, 0, 0, 1]
      (Pi.single 3 1) ![2, 3, 4, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_wall_weight_between_aux hC he (Pi.single 5 1) ![0, 0, 1, 0, 0, 0, 0, 0]
      (Pi.single 4 1) ![2, 3, 4, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_wall_weight_between_aux hC he (Pi.single 6 1) ![0, 1, 0, 0, 0, 0, 0, 0]
      (Pi.single 5 1) ![2, 3, 4, 6, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_wall_weight_between_aux hC he (Pi.single 7 1) ![1, 0, 0, 0, 0, 0, 0, 0]
      (Pi.single 6 1) ![2, 3, 4, 6, 5, 4, 3, 1] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end CartanDatum

end QuantumGroup
