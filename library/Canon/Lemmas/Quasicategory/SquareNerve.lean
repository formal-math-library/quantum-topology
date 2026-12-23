import Canon.AlgebraicTopology.Quasicategory.Square
import Canon.Lemmas.Quasicategory.NerveMaps

/-!
# Cartesian squares in nerves of monoids and of preorders

The Cartesian squares of the nerve of a monoid `M` and of the nerve of a preorder `P`, in the
elementary terms of `M` and `P`.  The lifting problems `∂Δ^{k+1} ⋆ Λ²₂ ⊆ Δ^{k+1} ⋆ Λ²₂` that
define them are solved by hand: a map from a subcomplex of a simplex to `N(M)` is a cocycle on its
edges, and a map to `N(P)` is a monotone function on its vertices (`SSet.NerveMaps`).  The problem
with `k = 0` asks every cone over the cospan to factor through the square, the one with `k = 1`
asks two factorisations of a cone to be equal, and the problems with `k ≥ 2` have a solution in
every nerve of a category.

## Main results

* `SSet.SquareNerve.isCartesian_square_iff`: the square of `N(M)` with sides `u`, `f'`, `f`, `v`
  is Cartesian if and only if every pair `(p, q)` with `f * p = v * q` is `(u * n, f' * n)` for
  exactly one `n`.
* `SSet.SquareNerve.isCartesian_nerve_iff`: a square of `N(P)` is Cartesian if and only if its
  first corner is a greatest lower bound of the two corners next to it.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

namespace SquareNerve

open NerveMaps

variable {k : ℕ}

/-- The vertices of a simplex of the join of a simplex with a cospan: no two of them are the two
feet of the cospan. -/
lemma not_feet_of_mem {X : SimplexCategoryᵒᵖ} {s : (Δ[k + 4] : SSet.{u}).obj X}
    (hs : s ∈ (joinCospanShape.{u} k).obj X) (a b : Fin (X.unop.len + 1)) :
    ¬ ((stdSimplex.asOrderHom s a).val = k + 2 ∧ (stdSimplex.asOrderHom s b).val = k + 3) := by
  rintro ⟨ha, hb⟩
  rcases hs with h | h
  · exact h ⟨a, Fin.ext ha⟩
  · exact h ⟨b, Fin.ext hb⟩

/-- A simplex of the boundary of the join misses a vertex of the simplex part. -/
lemma exists_missed_of_mem {X : SimplexCategoryᵒᵖ} {s : (Δ[k + 4] : SSet.{u}).obj X}
    (hs : s ∈ (boundaryJoinCospanShape.{u} k).obj X) :
    ∃ m : ℕ, m ≤ k + 1 ∧ ∀ a : Fin (X.unop.len + 1), (stdSimplex.asOrderHom s a).val ≠ m := by
  obtain ⟨-, i, hi, hi'⟩ := hs
  exact ⟨i.val, hi, fun a ha ↦ hi' ⟨a, Fin.ext ha⟩⟩

/-- The edges of the join of a simplex with a cospan. -/
lemma edge_mem_join_iff {i j : Fin (k + 4 + 1)} (hij : i ≤ j) :
    stdSimplex.edge (k + 4) i j hij ∈ (joinCospanShape.{u} k).obj (op ⦋1⦌) ↔
      ¬ (i.val = k + 2 ∧ j.val = k + 3) := by
  have hij' := Fin.le_iff_val_le_val.1 hij
  change _ ∉ Set.range _ ∨ _ ∉ Set.range _ ↔ _
  rw [range_asOrderHom_edge]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- The edges of the boundary of the join. -/
lemma edge_mem_boundary_iff {i j : Fin (k + 4 + 1)} (hij : i ≤ j) :
    stdSimplex.edge (k + 4) i j hij ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋1⦌) ↔
      ¬ (i.val = k + 2 ∧ j.val = k + 3) ∧ ∃ m : ℕ, m ≤ k + 1 ∧ m ≠ i.val ∧ m ≠ j.val := by
  change (_ ∧ ∃ m : Fin (k + 4 + 1), m.val ≤ k + 1 ∧ m ∉ Set.range _) ↔ _
  rw [edge_mem_join_iff, range_asOrderHom_edge]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨m, hm, hm'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or] at hm'
    exact ⟨m.val, hm, hm'.1, hm'.2⟩
  · rintro ⟨m, hm, h1, h2⟩
    refine ⟨⟨m, by omega⟩, hm, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or]
    exact ⟨h1, h2⟩

/-- The triangles of the boundary of the join. -/
lemma triangle_mem_boundary {i j l : Fin (k + 4 + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (h₁ : ¬ (i.val = k + 2 ∧ j.val = k + 3)) (h₂ : ¬ (j.val = k + 2 ∧ l.val = k + 3))
    (h₃ : ¬ (i.val = k + 2 ∧ l.val = k + 3))
    (hm : ∃ m : ℕ, m ≤ k + 1 ∧ m ≠ i.val ∧ m ≠ j.val ∧ m ≠ l.val) :
    stdSimplex.triangle i j l hij hjl ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋2⦌) := by
  have hij' := Fin.le_iff_val_le_val.1 hij
  have hjl' := Fin.le_iff_val_le_val.1 hjl
  obtain ⟨m, hm, h1, h2, h3⟩ := hm
  change (_ ∉ Set.range _ ∨ _ ∉ Set.range _) ∧ ∃ m : Fin (k + 4 + 1), m.val ≤ k + 1 ∧
    m ∉ Set.range _
  rw [range_asOrderHom_triangle]
  refine ⟨?_, ⟨m, by omega⟩, hm, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or]
    exact ⟨h1, h2, h3⟩

/-- The boundary of the join has all the vertices. -/
lemma vertex_mem_boundary (i : Fin (k + 4 + 1)) :
    stdSimplex.obj₀Equiv.symm i ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋0⦌) := by
  change (_ ∉ Set.range _ ∨ _ ∉ Set.range _) ∧ ∃ m : Fin (k + 4 + 1), m.val ≤ k + 1 ∧
    m ∉ Set.range _
  rw [range_asOrderHom_vertex]
  simp only [Set.mem_singleton_iff, Fin.ext_iff]
  refine ⟨by omega, ?_⟩
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, by simp, by simp [h]⟩
  · exact ⟨⟨0, by omega⟩, by simp, by simpa using Ne.symm h⟩

/-- The subcomplex `boundaryJoinCospanShape k` is contained in the subcomplex `joinCospanShape k`.
-/
lemma boundary_le_join : boundaryJoinCospanShape.{u} k ≤ joinCospanShape.{u} k :=
  fun _ _ h ↦ h.1

section Monoid

variable {M : Type u} [Monoid M]

/-- A map on the boundary of the join extends to the join as soon as its cocycle extends to a
cocycle on the join. -/
lemma exists_filler (a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ nerve (SingleObj M))
    (β : Fin (k + 4 + 1) → Fin (k + 4 + 1) → M) (hβ₁ : ∀ i, β i i = 1)
    (hβ : ∀ (i j : Fin (k + 4 + 1)) (hij : i ≤ j),
      stdSimplex.edge (k + 4) i j hij ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋1⦌) →
        β i j = cocycleOf (boundaryJoinCospanShape.{u} k) a i j)
    (hβ₂ : ∀ i j l : Fin (k + 4 + 1), i ≤ j → j ≤ l → ¬ (i.val = k + 2 ∧ j.val = k + 3) →
      ¬ (j.val = k + 2 ∧ l.val = k + 3) → ¬ (i.val = k + 2 ∧ l.val = k + 3) →
        β j l * β i j = β i l) :
    ∃ b : (joinCospanShape.{u} k : SSet.{u}) ⟶ nerve (SingleObj M),
      Subcomplex.homOfLE boundary_le_join ≫ b = a := by
  refine ⟨ofCocycle (joinCospanShape.{u} k) β hβ₁ fun X s x y z hxy hyz ↦
    hβ₂ _ _ _ ((stdSimplex.asOrderHom s.1).monotone hxy) ((stdSimplex.asOrderHom s.1).monotone hyz)
      (not_feet_of_mem s.2 x y) (not_feet_of_mem s.2 y z) (not_feet_of_mem s.2 x z), ?_⟩
  refine hom_ext_cocycleOf _ fun i j hij h ↦ ?_
  rw [cocycleOf_homOfLE_comp _ boundary_le_join _ hij h,
    cocycleOf_ofCocycle _ _ _ _ hij (boundary_le_join _ h), hβ i j hij h]

variable (u f' f v : M) (h : f * u = v * f')

/-- The cocycle of a map on the boundary of the join, on the vertices of the square. -/
lemma cocycleOf_square (a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ nerve (SingleObj M))
    (ha : squareToJoin k ≫ a = square u f' f v h) (x y : Fin 2 × Fin 2) (hxy : x ≤ y) :
    cocycleOf (boundaryJoinCospanShape.{u} k) a
      ⟨k + 1 + x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩
      ⟨k + 1 + y.1.val + 2 * y.2.val, by have := y.1.isLt; have := y.2.isLt; omega⟩ =
        squareArrow u f' f v x y := by
  let s : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
    (stdSimplex.edge 1 x.1 y.1 hxy.1, stdSimplex.edge 1 x.2 y.2 hxy.2)
  have e₁ := arrow_app (boundaryJoinCospanShape.{u} k) a ((squareToJoin k).app _ s)
    (a := (0 : Fin 2)) (b := (1 : Fin 2)) (Fin.zero_le _)
  have e₂ : arrow (X := op ⦋1⦌) ((squareToJoin k ≫ a).app _ s) (a := (0 : Fin 2))
      (b := (1 : Fin 2)) (Fin.zero_le _) = squareArrow u f' f v x y := by
    rw [ha]
    rfl
  exact e₁.symm.trans e₂

/-- A square of `N(M)` through which every cone factors uniquely is Cartesian. -/
theorem isCartesian_square_of_existsUnique
    (H : ∀ p q : M, f * p = v * q → ∃! n, u * n = p ∧ f' * n = q) :
    CommSquare.IsCartesian (square u f' f v h) := by
  intro k a ha
  obtain ⟨α, hα⟩ : ∃ α, α = cocycleOf (boundaryJoinCospanShape.{u} k) a := ⟨_, rfl⟩
  have F0 : ∀ i, α i i = 1 := fun i ↦ hα ▸ cocycleOf_self _ a i
  have F1 : ∀ (i j l : Fin (k + 4 + 1)) (m : ℕ), i.val ≤ j.val ∧ j.val ≤ l.val ∧
      ¬ (i.val = k + 2 ∧ j.val = k + 3) ∧ ¬ (j.val = k + 2 ∧ l.val = k + 3) ∧
      ¬ (i.val = k + 2 ∧ l.val = k + 3) ∧ m ≤ k + 1 ∧ m ≠ i.val ∧ m ≠ j.val ∧ m ≠ l.val →
        α j l * α i j = α i l := by
    rintro i j l m ⟨hij, hjl, h₁, h₂, h₃, hm⟩
    rw [hα]
    exact cocycleOf_mul _ a (Fin.le_iff_val_le_val.2 hij) (Fin.le_iff_val_le_val.2 hjl)
      (triangle_mem_boundary _ _ h₁ h₂ h₃ ⟨m, hm⟩)
  have F2 : ∀ (x y : Fin 2 × Fin 2) (i j : Fin (k + 4 + 1)), x ≤ y →
      i.val = k + 1 + x.1.val + 2 * x.2.val → j.val = k + 1 + y.1.val + 2 * y.2.val →
        α i j = squareArrow u f' f v x y := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩ hxy rfl rfl
    rw [hα]
    exact cocycleOf_square u f' f v h a ha x y hxy
  have hU : ∀ i j : Fin (k + 4 + 1), i.val = k + 1 → j.val = k + 2 → α i j = u :=
    fun i j hi hj ↦ (F2 (0, 0) (1, 0) i j (by decide) (by simpa using hi)
      (by simpa using hj)).trans (by simp [squareArrow])
  have hF' : ∀ i j : Fin (k + 4 + 1), i.val = k + 1 → j.val = k + 3 → α i j = f' :=
    fun i j hi hj ↦ (F2 (0, 0) (0, 1) i j (by decide) (by simpa using hi)
      (by simpa using hj)).trans (by simp [squareArrow])
  have hF : ∀ i j : Fin (k + 4 + 1), i.val = k + 2 → j.val = k + 4 → α i j = f :=
    fun i j hi hj ↦ (F2 (1, 0) (1, 1) i j (by decide) (by simpa using hi)
      (by simpa using hj)).trans (by simp [squareArrow])
  have hV : ∀ i j : Fin (k + 4 + 1), i.val = k + 3 → j.val = k + 4 → α i j = v :=
    fun i j hi hj ↦ (F2 (0, 1) (1, 1) i j (by decide) (by simpa using hi)
      (by simpa using hj)).trans (by simp [squareArrow])
  have hD : ∀ i j : Fin (k + 4 + 1), i.val = k + 1 → j.val = k + 4 → α i j = f * u :=
    fun i j hi hj ↦ (F2 (0, 0) (1, 1) i j (by decide) (by simpa using hi)
      (by simpa using hj)).trans (by simp [squareArrow])
  obtain ⟨x₁, hx₁⟩ : ∃ x : Fin (k + 4 + 1), x.val = k + 2 := ⟨⟨k + 2, by omega⟩, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x : Fin (k + 4 + 1), x.val = k + 3 := ⟨⟨k + 3, by omega⟩, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x : Fin (k + 4 + 1), x.val = k + 4 := ⟨⟨k + 4, by omega⟩, rfl⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · obtain ⟨z, hz⟩ : ∃ x : Fin (k + 4 + 1), x.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have hpq : f * α z x₁ = v * α z x₂ := by
      rw [← hF x₁ x₃ hx₁ hx₃, ← hV x₂ x₃ hx₂ hx₃, F1 z x₁ x₃ 1 (by omega),
        F1 z x₂ x₃ 1 (by omega)]
    obtain ⟨n₀, ⟨hn₁, hn₂⟩, -⟩ := H _ _ hpq
    obtain ⟨β, hβ⟩ : ∃ β : Fin (k + 4 + 1) → Fin (k + 4 + 1) → M,
        β = fun i j ↦ if i.val = 0 ∧ j.val = 1 then n₀ else α i j := ⟨_, rfl⟩
    have hpos : ∀ i j : Fin (k + 4 + 1), i.val = 0 → j.val = 1 → β i j = n₀ :=
      fun i j hi hj ↦ by rw [hβ]; exact if_pos ⟨hi, hj⟩
    have hneg : ∀ i j : Fin (k + 4 + 1), ¬ (i.val = 0 ∧ j.val = 1) → β i j = α i j :=
      fun i j hij ↦ by rw [hβ]; exact if_neg hij
    refine exists_filler a β (fun i ↦ ?_) (fun i j hij hmem ↦ ?_)
      (fun i j l hij hjl h₁ h₂ h₃ ↦ ?_)
    · rw [hneg i i (by omega), F0]
    · obtain ⟨m, hm⟩ := ((edge_mem_boundary_iff hij).1 hmem).2
      rw [hneg i j (by omega), hα]
    · have hij' := Fin.le_iff_val_le_val.1 hij
      have hjl' := Fin.le_iff_val_le_val.1 hjl
      by_cases hm : ∃ m : ℕ, m ≤ k + 1 ∧ m ≠ i.val ∧ m ≠ j.val ∧ m ≠ l.val
      · obtain ⟨m, hm⟩ := hm
        rw [hneg j l (by omega), hneg i j (by omega), hneg i l (by omega)]
        exact F1 i j l m ⟨hij', hjl', h₁, h₂, h₃, hm⟩
      · have h0 := not_exists.1 hm 0
        have h1 := not_exists.1 hm 1
        have hi : i.val = 0 := by omega
        rcases Nat.lt_or_ge j.val 1 with hj | hj
        · have hij0 : i = j := Fin.ext (by omega)
          rw [hpos j l (by omega) (by omega), hneg i j (by omega), hpos i l hi (by omega),
            hij0, F0, mul_one]
        · have hj1 : j.val = 1 := by omega
          rw [hpos i j hi hj1]
          rcases Nat.lt_or_ge l.val 2 with hl | hl
          · have hjl0 : j = l := Fin.ext (by omega)
            rw [hneg j l (by omega), hpos i l hi (by omega), hjl0, F0, one_mul]
          · rw [hneg j l (by omega), hneg i l (by omega)]
            have hiz : i = z := Fin.ext (by omega)
            have hl' : l.val = k + 2 ∨ l.val = k + 3 ∨ l.val = k + 4 := by omega
            rcases hl' with hl' | hl' | hl'
            · rw [hU j l (by omega) hl', hn₁, hiz, show l = x₁ from Fin.ext (by omega)]
            · rw [hF' j l (by omega) hl', hn₂, hiz, show l = x₂ from Fin.ext (by omega)]
            · rw [hD j l (by omega) hl', mul_assoc, hn₁, ← hF x₁ l hx₁ hl', hiz]
              exact F1 z x₁ l 1 (by omega)
  · refine exists_filler a α F0 (fun i j hij hmem ↦ by rw [hα])
      (fun i j l hij hjl h₁ h₂ h₃ ↦ ?_)
    have hij' := Fin.le_iff_val_le_val.1 hij
    have hjl' := Fin.le_iff_val_le_val.1 hjl
    by_cases hm : ∃ m : ℕ, m ≤ k + 1 ∧ m ≠ i.val ∧ m ≠ j.val ∧ m ≠ l.val
    · obtain ⟨m, hm⟩ := hm
      exact F1 i j l m ⟨hij', hjl', h₁, h₂, h₃, hm⟩
    · have h0 := not_exists.1 hm 0
      have h1 := not_exists.1 hm 1
      have h2 := not_exists.1 hm 2
      have h3 := not_exists.1 hm 3
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      have hl : l.val = 2 := by omega
      have hk1 : k = 1 := by omega
      have e₁ : u * α i l = α i x₁ := by
        rw [← hU l x₁ (by omega) hx₁]
        exact F1 i l x₁ 1 (by omega)
      have e₂ : u * (α j l * α i j) = α i x₁ := by
        rw [← mul_assoc, ← hU l x₁ (by omega) hx₁, F1 j l x₁ 0 (by omega),
          F1 i j x₁ 2 (by omega)]
      have e₃ : f' * α i l = α i x₂ := by
        rw [← hF' l x₂ (by omega) hx₂]
        exact F1 i l x₂ 1 (by omega)
      have e₄ : f' * (α j l * α i j) = α i x₂ := by
        rw [← mul_assoc, ← hF' l x₂ (by omega) hx₂, F1 j l x₂ 0 (by omega),
          F1 i j x₂ 2 (by omega)]
      have hpq : f * α i x₁ = v * α i x₂ := by
        rw [← hF x₁ x₃ hx₁ hx₃, ← hV x₂ x₃ hx₂ hx₃, F1 i x₁ x₃ 1 (by omega),
          F1 i x₂ x₃ 1 (by omega)]
      exact (H _ _ hpq).unique ⟨e₂, e₄⟩ ⟨e₁, e₃⟩

/-- The triangles of the join of a simplex with a cospan. -/
lemma triangle_mem_join {i j l : Fin (k + 4 + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (h₁ : ¬ (i.val = k + 2 ∧ j.val = k + 3)) (h₂ : ¬ (j.val = k + 2 ∧ l.val = k + 3))
    (h₃ : ¬ (i.val = k + 2 ∧ l.val = k + 3)) :
    stdSimplex.triangle i j l hij hjl ∈ (joinCospanShape.{u} k).obj (op ⦋2⦌) := by
  have hij' := Fin.le_iff_val_le_val.1 hij
  have hjl' := Fin.le_iff_val_le_val.1 hjl
  change _ ∉ Set.range _ ∨ _ ∉ Set.range _
  rw [range_asOrderHom_triangle]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- The cocycle of a filler, on the edges of the boundary. -/
lemma cocycleOf_filler {a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ nerve (SingleObj M)}
    {b : (joinCospanShape.{u} k : SSet.{u}) ⟶ nerve (SingleObj M)}
    (hb : Subcomplex.homOfLE boundary_le_join ≫ b = a) {i j : Fin (k + 4 + 1)} (hij : i ≤ j)
    (hmem : stdSimplex.edge (k + 4) i j hij ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋1⦌)) :
    cocycleOf (joinCospanShape.{u} k) b i j = cocycleOf (boundaryJoinCospanShape.{u} k) a i j := by
  rw [← hb, cocycleOf_homOfLE_comp _ boundary_le_join _ hij hmem]

/-- The vertex of the square that a vertex of the join with index at least `k + 1` is. -/
def corner (k : ℕ) (i : Fin (k + 4 + 1)) : Fin 2 × Fin 2 :=
  (if i.val = k + 2 ∨ i.val = k + 4 then 1 else 0, if i.val = k + 3 ∨ i.val = k + 4 then 1 else 0)

/-- The cocycle on the boundary of `Δ[0] ⋆ cospan` of a cone `(p, q)` over the cospan together
with the square. -/
def coneCocycle (p q : M) (i j : Fin (0 + 4 + 1)) : M :=
  if i = j then 1 else if i.val = 0 then
    (if j.val = 2 then p else if j.val = 3 then q else if j.val = 4 then f * p else 1)
  else squareArrow u f' f v (corner 0 i) (corner 0 j)

/-- For a commutative square `f * u = v * f'` and a cone `(p, q)` with `f * p = v * q`, the cone
cocycle `c` satisfies `c j l * c i j = c i l` for vertices `i ≤ j ≤ l` no two of which are the pair
`2`, `3` and which all differ from `0` or all differ from `1`. -/
lemma coneCocycle_mul (hsq : f * u = v * f') (p q : M) (hpq : f * p = v * q)
    (i j l : Fin (0 + 4 + 1)) (hij : i ≤ j)
    (hjl : j ≤ l) (h₁ : ¬ (i.val = 2 ∧ j.val = 3)) (h₂ : ¬ (j.val = 2 ∧ l.val = 3))
    (h₃ : ¬ (i.val = 2 ∧ l.val = 3))
    (hm : (i.val ≠ 0 ∧ j.val ≠ 0 ∧ l.val ≠ 0) ∨ (i.val ≠ 1 ∧ j.val ≠ 1 ∧ l.val ≠ 1)) :
    coneCocycle u f' f v p q j l * coneCocycle u f' f v p q i j =
      coneCocycle u f' f v p q i l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [coneCocycle, corner, squareArrow] at hij hjl h₁ h₂ h₃ hm ⊢
  all_goals first
    | exact hpq.symm
    | exact hsq.symm

/-- The cone cocycle of a vertex with itself is `1`. -/
lemma coneCocycle_self (p q : M) (i : Fin (0 + 4 + 1)) : coneCocycle u f' f v p q i i = 1 :=
  if_pos rfl

/-- On the vertices `1 + x₁ + 2 x₂` that belong to the square, the cone cocycle is the arrow of the
commutative square between the corresponding corners. -/
lemma coneCocycle_square (p q : M) (x y : Fin 2 × Fin 2) :
    coneCocycle u f' f v p q
      ⟨0 + 1 + x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩
      ⟨0 + 1 + y.1.val + 2 * y.2.val, by have := y.1.isLt; have := y.2.isLt; omega⟩ =
        squareArrow u f' f v x y := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp [coneCocycle, corner, squareArrow]

/-- The cocycle on the boundary of `Δ[1] ⋆ cospan` of two factorisations `n₁`, `n₂` of the same
cone through the square. -/
def pairCocycle (n₁ n₂ : M) (i j : Fin (1 + 4 + 1)) : M :=
  if i = j then 1 else if i.val = 0 then
    (if j.val = 1 then 1 else squareArrow u f' f v (0, 0) (corner 1 j) * n₁)
  else if i.val = 1 then squareArrow u f' f v (0, 0) (corner 1 j) * n₂
  else squareArrow u f' f v (corner 1 i) (corner 1 j)

/-- For a commutative square `f * u = v * f'` and elements `n₁`, `n₂` with `u * n₁ = u * n₂` and `f'
* n₁ = f' * n₂`, the pair cocycle `c` satisfies `c j l * c i j = c i l` for vertices `i ≤ j ≤ l` no
two of which are the pair `3`, `4` and which all differ from `0`, all differ from `1` or all differ
from `2`. -/
lemma pairCocycle_mul (hsq : f * u = v * f') (n₁ n₂ : M) (hu : u * n₁ = u * n₂)
    (hf' : f' * n₁ = f' * n₂) (i j l : Fin (1 + 4 + 1)) (hij : i ≤ j) (hjl : j ≤ l)
    (h₁ : ¬ (i.val = 3 ∧ j.val = 4)) (h₂ : ¬ (j.val = 3 ∧ l.val = 4))
    (h₃ : ¬ (i.val = 3 ∧ l.val = 4))
    (hm : (i.val ≠ 0 ∧ j.val ≠ 0 ∧ l.val ≠ 0) ∨ (i.val ≠ 1 ∧ j.val ≠ 1 ∧ l.val ≠ 1) ∨
      (i.val ≠ 2 ∧ j.val ≠ 2 ∧ l.val ≠ 2)) :
    pairCocycle u f' f v n₁ n₂ j l * pairCocycle u f' f v n₁ n₂ i j =
      pairCocycle u f' f v n₁ n₂ i l := by
  have hsq' : ∀ x : M, f * (u * x) = v * (f' * x) := fun x ↦ by
    rw [← mul_assoc, hsq, mul_assoc]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [pairCocycle, corner, squareArrow] at hij hjl h₁ h₂ h₃ hm ⊢
  all_goals first
    | exact hsq.symm
    | simp only [mul_assoc, hu, hf', hsq']

/-- The pair cocycle of a vertex with itself is `1`. -/
lemma pairCocycle_self (n₁ n₂ : M) (i : Fin (1 + 4 + 1)) :
    pairCocycle u f' f v n₁ n₂ i i = 1 :=
  if_pos rfl

/-- On the vertices `2 + x₁ + 2 x₂` that belong to the square, the pair cocycle is the arrow of the
commutative square between the corresponding corners. -/
lemma pairCocycle_square (n₁ n₂ : M) (x y : Fin 2 × Fin 2) :
    pairCocycle u f' f v n₁ n₂
      ⟨1 + 1 + x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩
      ⟨1 + 1 + y.1.val + 2 * y.2.val, by have := y.1.isLt; have := y.2.isLt; omega⟩ =
        squareArrow u f' f v x y := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp [pairCocycle, corner, squareArrow]

/-- A simplex of the boundary of `Δ[0] ⋆ cospan` misses the vertex `0` or the vertex `1`. -/
lemma missed_zero {X : SimplexCategoryᵒᵖ} {s : (Δ[0 + 4] : SSet.{u}).obj X}
    (hs : s ∈ (boundaryJoinCospanShape.{u} 0).obj X) (x y z : Fin (X.unop.len + 1)) :
    ((stdSimplex.asOrderHom s x).val ≠ 0 ∧ (stdSimplex.asOrderHom s y).val ≠ 0 ∧
      (stdSimplex.asOrderHom s z).val ≠ 0) ∨
    ((stdSimplex.asOrderHom s x).val ≠ 1 ∧ (stdSimplex.asOrderHom s y).val ≠ 1 ∧
      (stdSimplex.asOrderHom s z).val ≠ 1) := by
  obtain ⟨m, hm, hm'⟩ := exists_missed_of_mem hs
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact Or.inl ⟨hm' x, hm' y, hm' z⟩
  · exact Or.inr ⟨hm' x, hm' y, hm' z⟩

/-- A simplex of the boundary of `Δ[1] ⋆ cospan` misses one of the vertices `0`, `1`, `2`. -/
lemma missed_one {X : SimplexCategoryᵒᵖ} {s : (Δ[1 + 4] : SSet.{u}).obj X}
    (hs : s ∈ (boundaryJoinCospanShape.{u} 1).obj X) (x y z : Fin (X.unop.len + 1)) :
    ((stdSimplex.asOrderHom s x).val ≠ 0 ∧ (stdSimplex.asOrderHom s y).val ≠ 0 ∧
      (stdSimplex.asOrderHom s z).val ≠ 0) ∨
    ((stdSimplex.asOrderHom s x).val ≠ 1 ∧ (stdSimplex.asOrderHom s y).val ≠ 1 ∧
      (stdSimplex.asOrderHom s z).val ≠ 1) ∨
    ((stdSimplex.asOrderHom s x).val ≠ 2 ∧ (stdSimplex.asOrderHom s y).val ≠ 2 ∧
      (stdSimplex.asOrderHom s z).val ≠ 2) := by
  obtain ⟨m, hm, hm'⟩ := exists_missed_of_mem hs
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · exact Or.inl ⟨hm' x, hm' y, hm' z⟩
  · exact Or.inr (Or.inl ⟨hm' x, hm' y, hm' z⟩)
  · exact Or.inr (Or.inr ⟨hm' x, hm' y, hm' z⟩)

/-- The map on the boundary of `Δ[0] ⋆ cospan` given by a cone `(p, q)` over the cospan together
with the square. -/
def coneMap (p q : M) (hpq : f * p = v * q) :
    (boundaryJoinCospanShape.{u} 0 : SSet.{u}) ⟶ nerve (SingleObj M) :=
  ofCocycle _ (coneCocycle u f' f v p q) (coneCocycle_self u f' f v p q) fun _ s x y z hxy hyz ↦
    coneCocycle_mul u f' f v h p q hpq _ _ _ ((stdSimplex.asOrderHom s.1).monotone hxy)
      ((stdSimplex.asOrderHom s.1).monotone hyz) (not_feet_of_mem (boundary_le_join _ s.2) x y)
      (not_feet_of_mem (boundary_le_join _ s.2) y z) (not_feet_of_mem (boundary_le_join _ s.2) x z)
      (missed_zero s.2 x y z)

/-- The inclusion of the square followed by the cone map is the commutative square with sides `u`,
`f'`, `f` and `v`. -/
lemma squareToJoin_coneMap (p q : M) (hpq : f * p = v * q) :
    squareToJoin 0 ≫ coneMap u f' f v h p q hpq = square u f' f v h :=
  NerveMaps.hom_ext fun _ s x y _ ↦ coneCocycle_square u f' f v p q
    (stdSimplex.asOrderHom s.1 x, stdSimplex.asOrderHom s.2 x)
    (stdSimplex.asOrderHom s.1 y, stdSimplex.asOrderHom s.2 y)

/-- The map on the boundary of `Δ[1] ⋆ cospan` given by two factorisations of the same cone
through the square. -/
def pairMap (n₁ n₂ : M) (hu : u * n₁ = u * n₂) (hf' : f' * n₁ = f' * n₂) :
    (boundaryJoinCospanShape.{u} 1 : SSet.{u}) ⟶ nerve (SingleObj M) :=
  ofCocycle _ (pairCocycle u f' f v n₁ n₂) (pairCocycle_self u f' f v n₁ n₂)
    fun _ s x y z hxy hyz ↦
      pairCocycle_mul u f' f v h n₁ n₂ hu hf' _ _ _ ((stdSimplex.asOrderHom s.1).monotone hxy)
        ((stdSimplex.asOrderHom s.1).monotone hyz) (not_feet_of_mem (boundary_le_join _ s.2) x y)
        (not_feet_of_mem (boundary_le_join _ s.2) y z)
        (not_feet_of_mem (boundary_le_join _ s.2) x z) (missed_one s.2 x y z)

/-- The inclusion of the square followed by the pair map is the commutative square with sides `u`,
`f'`, `f` and `v`. -/
lemma squareToJoin_pairMap (n₁ n₂ : M) (hu : u * n₁ = u * n₂) (hf' : f' * n₁ = f' * n₂) :
    squareToJoin 1 ≫ pairMap u f' f v h n₁ n₂ hu hf' = square u f' f v h :=
  NerveMaps.hom_ext fun _ s x y _ ↦ pairCocycle_square u f' f v n₁ n₂
    (stdSimplex.asOrderHom s.1 x, stdSimplex.asOrderHom s.2 x)
    (stdSimplex.asOrderHom s.1 y, stdSimplex.asOrderHom s.2 y)

/-- Through a Cartesian square of `N(M)` every cone factors. -/
theorem exists_of_isCartesian_square (hc : CommSquare.IsCartesian (square u f' f v h)) (p q : M)
    (hpq : f * p = v * q) : ∃ n, u * n = p ∧ f' * n = q := by
  obtain ⟨b, hb⟩ := hc 0 (coneMap u f' f v h p q hpq) (squareToJoin_coneMap u f' f v h p q hpq)
  have key : ∀ (i j : Fin (0 + 4 + 1)) (hij : i ≤ j),
      stdSimplex.edge (0 + 4) i j hij ∈ (boundaryJoinCospanShape.{u} 0).obj (op ⦋1⦌) →
        cocycleOf (joinCospanShape.{u} 0) b i j = coneCocycle u f' f v p q i j :=
    fun i j hij hmem ↦ (cocycleOf_filler hb hij hmem).trans (cocycleOf_ofCocycle _ _ _ _ hij hmem)
  have t₁ := cocycleOf_mul (joinCospanShape.{u} 0) b (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (triangle_mem_join _ _ (by decide) (by decide) (by decide))
  have t₂ := cocycleOf_mul (joinCospanShape.{u} 0) b (i := 0) (j := 1) (l := 3) (by decide)
    (by decide) (triangle_mem_join _ _ (by decide) (by decide) (by decide))
  rw [key 1 2 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 0, by decide⟩),
    key 0 2 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 1, by decide⟩)] at t₁
  rw [key 1 3 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 0, by decide⟩),
    key 0 3 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 1, by decide⟩)] at t₂
  exact ⟨cocycleOf (joinCospanShape.{u} 0) b 0 1,
    by simpa [coneCocycle, corner, squareArrow] using t₁,
    by simpa [coneCocycle, corner, squareArrow] using t₂⟩

/-- Through a Cartesian square of `N(M)` a cone factors in one way only. -/
theorem eq_of_isCartesian_square (hc : CommSquare.IsCartesian (square u f' f v h)) (n₁ n₂ : M)
    (hu : u * n₁ = u * n₂) (hf' : f' * n₁ = f' * n₂) : n₁ = n₂ := by
  obtain ⟨b, hb⟩ := hc 1 (pairMap u f' f v h n₁ n₂ hu hf')
    (squareToJoin_pairMap u f' f v h n₁ n₂ hu hf')
  have key : ∀ (i j : Fin (1 + 4 + 1)) (hij : i ≤ j),
      stdSimplex.edge (1 + 4) i j hij ∈ (boundaryJoinCospanShape.{u} 1).obj (op ⦋1⦌) →
        cocycleOf (joinCospanShape.{u} 1) b i j = pairCocycle u f' f v n₁ n₂ i j :=
    fun i j hij hmem ↦ (cocycleOf_filler hb hij hmem).trans (cocycleOf_ofCocycle _ _ _ _ hij hmem)
  have t := cocycleOf_mul (joinCospanShape.{u} 1) b (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (triangle_mem_join _ _ (by decide) (by decide) (by decide))
  rw [key 1 2 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 0, by decide⟩),
    key 0 1 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 2, by decide⟩),
    key 0 2 (by decide) ((edge_mem_boundary_iff _).2 ⟨by decide, 1, by decide⟩)] at t
  simpa [pairCocycle, corner, squareArrow] using t.symm

/-- **Pullbacks in the nerve of a monoid.**  The square of `N(M)` with sides `u` then `f`, and `f'`
then `v`, is Cartesian exactly when every pair `(p, q)` with `f * p = v * q` factors through it
in exactly one way. -/
theorem isCartesian_square_iff :
    CommSquare.IsCartesian (square u f' f v h) ↔
      ∀ p q : M, f * p = v * q → ∃! n, u * n = p ∧ f' * n = q :=
  ⟨fun hc p q hpq ↦ by
    obtain ⟨n, hn⟩ := exists_of_isCartesian_square u f' f v h hc p q hpq
    exact ⟨n, hn, fun n' hn' ↦ eq_of_isCartesian_square u f' f v h hc n' n
      (hn'.1.trans hn.1.symm) (hn'.2.trans hn.2.symm)⟩,
    isCartesian_square_of_existsUnique u f' f v h⟩

end Monoid

section Preorder

variable {P : Type u} [Preorder P]

/-- Every vertex of `Δ[k + 4]` lies in the subcomplex `joinCospanShape k`. -/
lemma vertex_mem_join (i : Fin (k + 4 + 1)) :
    stdSimplex.obj₀Equiv.symm i ∈ (joinCospanShape.{u} k).obj (op ⦋0⦌) :=
  boundary_le_join _ (vertex_mem_boundary i)

/-- The values of a map on the boundary of the join, at the vertices of the square. -/
lemma valueOf_square (σ : CommSquare (nerve P))
    (a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ nerve P) (ha : squareToJoin k ≫ a = σ)
    (x : Fin 2 × Fin 2) :
    valueOf (boundaryJoinCospanShape.{u} k) vertex_mem_boundary a
      ⟨k + 1 + x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩ =
        prodValueOf σ x := by
  let s : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋0⦌) :=
    (stdSimplex.obj₀Equiv.symm x.1, stdSimplex.obj₀Equiv.symm x.2)
  have e₁ := value_app_eq_valueOf (boundaryJoinCospanShape.{u} k) vertex_mem_boundary a
    ((squareToJoin k).app _ s) (0 : Fin 1)
  have e₂ : value (P := P) (X := op ⦋0⦌) ((squareToJoin k ≫ a).app _ s) (0 : Fin 1) =
      prodValueOf σ x := by
    rw [ha]
    rfl
  exact e₁.symm.trans e₂

/-- For vertices `i ≤ j` of `Δ[4]` with `i ≠ 0` that are not the pair `2`, `3`, the corner of `i` is
at most the corner of `j`. -/
lemma corner_mono {i j : Fin (0 + 4 + 1)} (hij : i ≤ j) (hi : i.val ≠ 0)
    (h : ¬ (i.val = 2 ∧ j.val = 3)) : corner 0 i ≤ corner 0 j := by
  fin_cases i <;> fin_cases j <;> simp [corner] at hij hi h ⊢

/-- The corner of the vertex `1 + x₁ + 2 x₂` of `Δ[4]` is the vertex `(x₁, x₂)` of the square. -/
lemma corner_square (x : Fin 2 × Fin 2) :
    corner 0 ⟨0 + 1 + x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩ = x := by
  obtain ⟨x₁, x₂⟩ := x
  fin_cases x₁ <;> fin_cases x₂ <;> simp [corner]

/-- **Pullbacks in the nerve of a preorder.**  A square of `N(P)` is Cartesian exactly when its
first corner is a greatest lower bound of the two corners next to it. -/
theorem isCartesian_nerve_iff (σ : CommSquare (nerve P)) :
    σ.IsCartesian ↔
      IsGLB {prodValueOf σ (1, 0), prodValueOf σ (0, 1)} (prodValueOf σ (0, 0)) := by
  constructor
  · intro hc
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ (rfl | rfl)
      · exact prodValueOf_mono σ (by decide)
      · exact prodValueOf_mono σ (by decide)
    · obtain ⟨y, hy⟩ : ∃ y : Fin (0 + 4 + 1) → P,
          y = fun i ↦ if i.val = 0 then w else prodValueOf σ (corner 0 i) := ⟨_, rfl⟩
      have hmono : ∀ i j : Fin (0 + 4 + 1), i ≤ j → ¬ (i.val = 2 ∧ j.val = 3) →
          ((i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 1 ∧ j.val ≠ 1)) → y i ≤ y j := by
        intro i j hij h hm
        rw [hy]
        by_cases hi : i.val = 0
        · by_cases hj : j.val = 0
          · simp only [hi, hj, if_true, le_refl]
          · simp only [hi, hj, if_true, if_false]
            have hj' : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
            rcases hj' with hj' | hj' | hj'
            · have : corner 0 j = (1, 0) := by simp [corner, hj']
              rw [this]
              exact hw (Or.inl rfl)
            · have : corner 0 j = (0, 1) := by simp [corner, hj']
              rw [this]
              exact hw (Or.inr rfl)
            · have : corner 0 j = (1, 1) := by simp [corner, hj']
              rw [this]
              exact (hw (Or.inl rfl)).trans (prodValueOf_mono σ (by decide))
        · have hj : j.val ≠ 0 := by
            have := Fin.le_iff_val_le_val.1 hij
            omega
          simp only [hi, hj, if_false]
          exact prodValueOf_mono σ (corner_mono hij hi h)
      obtain ⟨b, hb⟩ := hc 0 (ofVertices (boundaryJoinCospanShape.{u} 0) y fun X s x x' hx ↦
          hmono _ _ ((stdSimplex.asOrderHom s.1).monotone hx)
            (not_feet_of_mem (boundary_le_join _ s.2) x x') (by
              rcases missed_zero s.2 x x' x' with hm | hm
              · exact Or.inl ⟨hm.1, hm.2.1⟩
              · exact Or.inr ⟨hm.1, hm.2.1⟩)) (by
        refine hom_ext_prodValueOf fun x ↦ ?_
        change y ⟨0 + 1 + x.1.val + 2 * x.2.val, _⟩ = _
        rw [hy]
        simp only [corner_square]
        rw [if_neg (by omega)])
      have hval : ∀ i, valueOf (joinCospanShape.{u} 0) vertex_mem_join b i = y i := fun i ↦ by
        rw [← valueOf_homOfLE_comp (boundaryJoinCospanShape.{u} 0) vertex_mem_boundary
          boundary_le_join b i, hb]
        rfl
      have hle := valueOf_mono (joinCospanShape.{u} 0) vertex_mem_join b (i := 0) (j := 1)
        (by decide) ((edge_mem_join_iff _).2 (by decide))
      rw [hval, hval, hy] at hle
      simpa [corner] using hle
  · intro hg k a ha
    obtain ⟨y, hy⟩ : ∃ y, y = valueOf (boundaryJoinCospanShape.{u} k) vertex_mem_boundary a :=
      ⟨_, rfl⟩
    have V1 : ∀ (i j : Fin (k + 4 + 1)) (hij : i ≤ j),
        stdSimplex.edge (k + 4) i j hij ∈ (boundaryJoinCospanShape.{u} k).obj (op ⦋1⦌) →
          y i ≤ y j := fun i j hij hmem ↦ by
      rw [hy]
      exact valueOf_mono _ _ a hij hmem
    have V2 : ∀ (x : Fin 2 × Fin 2) (i : Fin (k + 4 + 1)),
        i.val = k + 1 + x.1.val + 2 * x.2.val → y i = prodValueOf σ x := by
      rintro x ⟨i, hi⟩ rfl
      rw [hy]
      exact valueOf_square σ a ha x
    have hmono : ∀ (X : SimplexCategoryᵒᵖ) (s : (joinCospanShape.{u} k : SSet.{u}).obj X)
        (x x' : Fin (X.unop.len + 1)), x ≤ x' →
          y (stdSimplex.asOrderHom s.1 x) ≤ y (stdSimplex.asOrderHom s.1 x') := by
      intro X s x x' hx
      have hij := (stdSimplex.asOrderHom s.1).monotone hx
      have hij' := Fin.le_iff_val_le_val.1 hij
      by_cases hmem : stdSimplex.edge (k + 4) _ _ hij ∈
          (boundaryJoinCospanShape.{u} k).obj (op ⦋1⦌)
      · exact V1 _ _ hij hmem
      · rw [edge_mem_boundary_iff, not_and] at hmem
        have hm := hmem (not_feet_of_mem s.2 x x')
        have h0 := not_exists.1 hm 0
        have h1 := not_exists.1 hm 1
        have h2 := not_exists.1 hm 2
        have hk : k = 0 := by omega
        obtain ⟨x₁, hx₁⟩ : ∃ z : Fin (k + 4 + 1), z.val = k + 2 := ⟨⟨k + 2, by omega⟩, rfl⟩
        obtain ⟨x₂, hx₂⟩ : ∃ z : Fin (k + 4 + 1), z.val = k + 3 := ⟨⟨k + 3, by omega⟩, rfl⟩
        have hi : (stdSimplex.asOrderHom s.1 x).val = 0 := by omega
        have hj : (stdSimplex.asOrderHom s.1 x').val = 1 := by omega
        rw [V2 (0, 0) (stdSimplex.asOrderHom s.1 x') (by simpa using (by omega))]
        refine hg.2 ?_
        rintro _ (rfl | rfl)
        · rw [← V2 (1, 0) x₁ (by simpa using hx₁)]
          exact V1 _ _ (Fin.le_iff_val_le_val.2 (by omega))
            ((edge_mem_boundary_iff _).2 ⟨by omega, 1, by omega⟩)
        · rw [← V2 (0, 1) x₂ (by simpa using hx₂)]
          exact V1 _ _ (Fin.le_iff_val_le_val.2 (by omega))
            ((edge_mem_boundary_iff _).2 ⟨by omega, 1, by omega⟩)
    refine ⟨ofVertices (joinCospanShape.{u} k) y hmono, ?_⟩
    exact hom_ext_valueOf _ vertex_mem_boundary fun i ↦ congrFun hy i

end Preorder

end SquareNerve

end SSet
