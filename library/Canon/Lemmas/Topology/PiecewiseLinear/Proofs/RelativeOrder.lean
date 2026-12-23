/-
The cup square of a relative cocycle does not depend on the order of the vertices.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.OrderAverage
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Alternating
import Mathlib.Order.WellFounded
import Mathlib.Tactic.LinearCombination

/-!
# The relative cup square and the order of the vertices

The cup square of a cocycle on a chain of oriented 4-simplices is the same for all orders of the
vertices, if the cocycle vanishes on the boundary of the chain.  On an ordered 4-simplex three times
the cup square differs by a coboundary from the square of the cocycle at the first vertex, which
changes by the sign of a reordering.

## Main statements

* `SimplicialCochain.sum_mul_coboundary_eq_zero`: the chain is a cycle relative to its boundary.
* `SimplicialCochain.sum_cupSquare_eq`: the cup square is the same for all orders.
-/

open Equiv
open Published2.Links.Triangulation (existsUnique_strictMono)

noncomputable section

namespace SimplicialCochain

variable {V : Type*} {n k : ℕ}

/-- The sum of a symmetric function over the increasing tuples is the same for all numberings. -/
theorem sum_strictMono_eq {F : (Fin k → V) → ℝ} (hF : ∀ g (π : Perm (Fin k)), F (g ∘ π) = F g)
    (e e' : Fin n ≃ V) :
    ∑ f : {f : Fin k → Fin n // StrictMono f}, F (e ∘ f.1) =
      ∑ f : {f : Fin k → Fin n // StrictMono f}, F (e' ∘ f.1) := by
  choose π hπ using fun f : {f : Fin k → Fin n // StrictMono f} =>
    (existsUnique_strictMono ((e.trans e'.symm).injective.comp f.2.injective)).exists
  refine Fintype.sum_bijective (fun f => (⟨_, hπ f⟩ : {f : Fin k → Fin n // StrictMono f}))
    (Function.Injective.bijective_of_finite fun f f' h => Subtype.ext
      ((StrictMono.range_inj f.2 f'.2).1 ?_)) _ _ fun f => ?_
  · have h := congrArg Set.range (congrArg Subtype.val h)
    simp only [(π _).surjective.range_comp, Set.range_comp] at h
    exact (e.trans e'.symm).injective.image_injective h
  · rw [← hF (e ∘ f.1) (π f)]
    exact congrArg F (funext fun i => (e'.apply_symm_apply _).symm)

/-- A tuple consists of one of its entries and the others. -/
theorem range_eq_insert {X : Type*} (f : Fin (k + 1) → X) (j : Fin (k + 1)) :
    Set.range f = insert (f j) (Set.range (f ∘ j.succAbove)) := by
  rw [Set.range_comp, Fin.range_succAbove, ← Set.image_insert_eq, Set.insert_eq,
    Set.union_compl_self, Set.image_univ]

/-- **The chain is a cycle relative to its boundary**: the coboundary of a function that vanishes on
the boundary has the sum zero over the simplices, each listed in the order of a numbering. -/
theorem sum_mul_coboundary_eq_zero [Fintype V] {ε : (Fin (k + 2) → V) → ℝ} (hε : IsAlternating ε)
    {G : (Fin (k + 1) → V) → ℝ} (hG : ∀ h, ∑ v, ε (Fin.cons v h) ≠ 0 → G h = 0) (e : Fin n ≃ V) :
    ∑ f : {f : Fin (k + 2) → Fin n // StrictMono f}, ε (e ∘ f.1) * coboundary V k G (e ∘ f.1) =
      0 := by
  simp only [coboundary_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective
    (fun x : {f : Fin (k + 2) → Fin n // StrictMono f} × Fin (k + 2) =>
      ((⟨x.1.1 ∘ x.2.succAbove, x.1.2.comp x.2.strictMono_succAbove⟩, x.1.1 x.2) :
        {f : Fin (k + 1) → Fin n // StrictMono f} × Fin n)) ?_ _
    (fun y => ε (Fin.cons (e y.2) (e ∘ y.1.1)) * G (e ∘ y.1.1)) ?_ ?_).trans ?_
  · rintro ⟨f, j⟩ ⟨f', j'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : f = f' := Subtype.ext ((StrictMono.range_inj f.2 f'.2).1 (by
      rw [range_eq_insert f.1 j, range_eq_insert f'.1 j']
      exact congrArg₂ (fun a b => insert a (Set.range b)) h2 (congrArg Subtype.val h1)))
    exact congrArg _ (f.2.injective h2)
  · rintro ⟨h, v⟩ hv
    refine mul_eq_zero_of_left (hε.eq_zero fun hi => hv ?_) _
    have hc : (Fin.cons (e v) (e ∘ h.1) : Fin (k + 2) → V) = e ∘ (Fin.cons v h.1) :=
      funext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have hi : Function.Injective (Fin.cons v h.1 : Fin (k + 2) → Fin n) :=
      Function.Injective.of_comp (hc ▸ hi)
    obtain ⟨π, hπ, -⟩ := existsUnique_strictMono hi
    refine ⟨⟨⟨_, hπ⟩, π.symm 0⟩, Prod.ext (Subtype.ext ((StrictMono.range_inj
      (hπ.comp (π.symm 0).strictMono_succAbove) h.2).1 ?_)) (by simp)⟩
    obtain ⟨ρ, hρ, -⟩ := exists_perm_succAbove π (π.symm 0)
    rw [Function.comp_assoc, hρ, ← Function.comp_assoc, ρ.surjective.range_comp]
    exact congrArg Set.range (funext fun i => by simp)
  · rintro ⟨f, j⟩
    have h := hε.apply_cons_succAbove ((e ∘ f.1) j) (e ∘ f.1) j
    rw [Function.update_eq_self] at h
    have hj : (-1 : ℝ) ^ (j : ℕ) * (-1) ^ (j : ℕ) = 1 := by rw [← mul_pow]; simp
    show ε (e ∘ f.1) * ((-1) ^ (j : ℕ) * G ((e ∘ f.1) ∘ j.succAbove)) =
      ε (Fin.cons ((e ∘ f.1) j) ((e ∘ f.1) ∘ j.succAbove)) * G ((e ∘ f.1) ∘ j.succAbove)
    rw [← h]
    linear_combination ε (Fin.cons ((e ∘ f.1) j) ((e ∘ f.1) ∘ j.succAbove)) *
      G ((e ∘ f.1) ∘ j.succAbove) * hj
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [← Finset.sum_mul]
    rw [e.sum_comp fun v => ε (Fin.cons v (e ∘ h.1))]
    by_cases h0 : ∑ v, ε (Fin.cons v (e ∘ h.1)) = 0
    · rw [h0, zero_mul]
    · rw [hG _ h0, mul_zero]

/-- The cup square of a function of triangles on an ordered 4-simplex. -/
def cupSquare (Z : (Fin 3 → V) → ℝ) (g : Fin 5 → V) : ℝ :=
  Z ![g 0, g 1, g 2] * Z ![g 2, g 3, g 4]

/-- The square of a function of triangles at the first vertex of a 4-simplex: the products of the
values on two triangles that share only this vertex, with signs. -/
def vertexSquare (Z : (Fin 3 → V) → ℝ) (g : Fin 5 → V) : ℝ :=
  Z ![g 0, g 1, g 2] * Z ![g 0, g 3, g 4] - Z ![g 0, g 1, g 3] * Z ![g 0, g 2, g 4] +
    Z ![g 0, g 1, g 4] * Z ![g 0, g 2, g 3]

variable {Z : (Fin 3 → V) → ℝ}

/-- The values of a cocycle on the triangles of a tetrahedron. -/
theorem eq_of_coboundary_eq_zero {h : Fin 4 → V} (hh : coboundary V 2 Z h = 0) :
    Z ![h 1, h 2, h 3] = Z ![h 0, h 2, h 3] - Z ![h 0, h 1, h 3] + Z ![h 0, h 1, h 2] := by
  have e (j : Fin 4) :
      h ∘ j.succAbove = ![h (j.succAbove 0), h (j.succAbove 1), h (j.succAbove 2)] :=
    funext fun i => by fin_cases i <;> rfl
  have h4 := (Fin.sum_univ_four fun j : Fin 4 => (-1 : ℝ) ^ (j : ℕ) * Z (h ∘ j.succAbove)).symm
  rw [e, e, e, e] at h4
  have h5 : (-1 : ℝ) ^ 0 * Z ![h 1, h 2, h 3] + (-1) ^ 1 * Z ![h 0, h 2, h 3] +
    (-1) ^ 2 * Z ![h 0, h 1, h 3] + (-1) ^ 3 * Z ![h 0, h 1, h 2] = 0 := h4.trans hh
  linear_combination h5

variable {g : Fin 5 → V} (hδ : ∀ j : Fin 5, coboundary V 2 Z (g ∘ j.succAbove) = 0)

include hδ in
/-- The values of a cocycle on the triangles of a 4-simplex are those on the triangles at the first
vertex. -/
theorem eq_of_forall_coboundary_eq_zero :
    Z ![g 2, g 3, g 4] = Z ![g 0, g 3, g 4] - Z ![g 0, g 2, g 4] + Z ![g 0, g 2, g 3] ∧
    Z ![g 1, g 3, g 4] = Z ![g 0, g 3, g 4] - Z ![g 0, g 1, g 4] + Z ![g 0, g 1, g 3] ∧
    Z ![g 1, g 2, g 4] = Z ![g 0, g 2, g 4] - Z ![g 0, g 1, g 4] + Z ![g 0, g 1, g 2] ∧
    Z ![g 1, g 2, g 3] = Z ![g 0, g 2, g 3] - Z ![g 0, g 1, g 3] + Z ![g 0, g 1, g 2] :=
  ⟨eq_of_coboundary_eq_zero (hδ 1), eq_of_coboundary_eq_zero (hδ 2),
    eq_of_coboundary_eq_zero (hδ 3), eq_of_coboundary_eq_zero (hδ 4)⟩

include hδ in
/-- Three times the cup square of a cocycle is its square at the first vertex and a coboundary. -/
theorem three_mul_cupSquare : 3 * cupSquare Z g = vertexSquare Z g + coboundary V 3
    (fun h => Z ![h 0, h 1, h 2] * (Z ![h 1, h 2, h 3] + Z ![h 0, h 2, h 3])) g := by
  obtain ⟨h1, h2, h3, h4⟩ := eq_of_forall_coboundary_eq_zero hδ
  rw [coboundary_apply]
  refine Eq.trans ?_ (congrArg (vertexSquare Z g + ·) (Fin.sum_univ_five _).symm)
  show 3 * (Z ![g 0, g 1, g 2] * Z ![g 2, g 3, g 4]) = vertexSquare Z g +
    ((-1 : ℝ) ^ 0 * (Z ![g 1, g 2, g 3] * (Z ![g 2, g 3, g 4] + Z ![g 1, g 3, g 4])) +
      (-1) ^ 1 * (Z ![g 0, g 2, g 3] * (Z ![g 2, g 3, g 4] + Z ![g 0, g 3, g 4])) +
      (-1) ^ 2 * (Z ![g 0, g 1, g 3] * (Z ![g 1, g 3, g 4] + Z ![g 0, g 3, g 4])) +
      (-1) ^ 3 * (Z ![g 0, g 1, g 2] * (Z ![g 1, g 2, g 4] + Z ![g 0, g 2, g 4])) +
      (-1) ^ 4 * (Z ![g 0, g 1, g 2] * (Z ![g 1, g 2, g 3] + Z ![g 0, g 2, g 3])))
  rw [vertexSquare, h1, h2, h3, h4]
  ring

include hδ in
/-- The square of a cocycle at the first vertex changes by the sign of a reordering. -/
theorem vertexSquare_comp_swap (hZ : IsAlternating Z) (i : Fin 4) :
    vertexSquare Z (g ∘ swap i.castSucc i.succ) = -vertexSquare Z g := by
  obtain ⟨-, h2, h3, h4⟩ := eq_of_forall_coboundary_eq_zero hδ
  have h01 (a b c : V) : Z ![b, a, c] = -Z ![a, b, c] := by
    have h := hZ ![a, b, c] (swap 0 1)
    rw [Perm.sign_swap (by decide)] at h
    refine (congrArg Z (funext fun i => ?_)).trans (h.trans (by simp))
    fin_cases i <;> rfl
  have h12 (a b c : V) : Z ![a, c, b] = -Z ![a, b, c] := by
    have h := hZ ![a, b, c] (swap 1 2)
    rw [Perm.sign_swap (by decide)] at h
    refine (congrArg Z (funext fun i => ?_)).trans (h.trans (by simp))
    fin_cases i <;> rfl
  fin_cases i
  · show Z ![g 1, g 0, g 2] * Z ![g 1, g 3, g 4] - Z ![g 1, g 0, g 3] * Z ![g 1, g 2, g 4] +
      Z ![g 1, g 0, g 4] * Z ![g 1, g 2, g 3] = _
    rw [h01 (g 0), h01 (g 0), h01 (g 0), h2, h3, h4, vertexSquare]
    ring
  · show Z ![g 0, g 2, g 1] * Z ![g 0, g 3, g 4] - Z ![g 0, g 2, g 3] * Z ![g 0, g 1, g 4] +
      Z ![g 0, g 2, g 4] * Z ![g 0, g 1, g 3] = _
    rw [h12 _ (g 1) (g 2), vertexSquare]
    ring
  · show Z ![g 0, g 1, g 3] * Z ![g 0, g 2, g 4] - Z ![g 0, g 1, g 2] * Z ![g 0, g 3, g 4] +
      Z ![g 0, g 1, g 4] * Z ![g 0, g 3, g 2] = _
    rw [h12 _ (g 2) (g 3), vertexSquare]
    ring
  · show Z ![g 0, g 1, g 2] * Z ![g 0, g 4, g 3] - Z ![g 0, g 1, g 4] * Z ![g 0, g 2, g 3] +
      Z ![g 0, g 1, g 3] * Z ![g 0, g 2, g 4] = _
    rw [h12 _ (g 3) (g 4), vertexSquare]
    ring

omit hδ in
/-- **The relative cup square is the same for all orders of the vertices**: here the cocycle `Z`
vanishes on the boundary of the chain `ε` of oriented 4-simplices. -/
theorem sum_cupSquare_eq [Fintype V] {ε : (Fin 5 → V) → ℝ} (hε : IsAlternating ε)
    (hZ : IsAlternating Z)
    (hδ : ∀ g, ε g ≠ 0 → ∀ j : Fin 5, coboundary V 2 Z (g ∘ j.succAbove) = 0)
    (hb : ∀ h : Fin 4 → V, ∑ v, ε (Fin.cons v h) ≠ 0 → ∀ q : Fin 3 → Fin 4, Z (h ∘ q) = 0)
    (e e' : Fin n ≃ V) :
    ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e ∘ f.1) * cupSquare Z (e ∘ f.1) =
      ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e' ∘ f.1) * cupSquare Z (e' ∘ f.1) := by
  have hP (g) (π : Perm (Fin 5)) : ε (g ∘ π) * vertexSquare Z (g ∘ π) = ε g * vertexSquare Z g := by
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin 4 => swap i.castSucc i.succ) :=
      Perm.mclosure_swap_castSucc_succ 4 ▸ Submonoid.mem_top π
    induction hπ using Submonoid.closure_induction generalizing g with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases h0 : ε g = 0
      · rw [hε, h0, mul_zero, zero_mul, zero_mul]
      · rw [hε, vertexSquare_comp_swap (hδ g h0) hZ, Perm.sign_swap i.castSucc_lt_succ.ne]
        simp
    | one => simp
    | mul x y _ _ hx hy => rw [Perm.coe_mul, ← Function.comp_assoc, hy, hx]
  have key (e : Fin n ≃ V) :
      3 * ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e ∘ f.1) * cupSquare Z (e ∘ f.1) =
        ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e ∘ f.1) * vertexSquare Z (e ∘ f.1) := by
    have h := sum_mul_coboundary_eq_zero hε
      (G := fun h => Z ![h 0, h 1, h 2] * (Z ![h 1, h 2, h 3] + Z ![h 0, h 2, h 3]))
      (fun h hh => mul_eq_zero_of_left ((congrArg Z (funext fun i => by fin_cases i <;> rfl)).trans
        (hb h hh ![0, 1, 2])) _) e
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun f _ => ?_).trans (Finset.sum_add_distrib.trans
      ((congrArg (_ + ·) h).trans (add_zero _)))
    by_cases h0 : ε (e ∘ f.1) = 0
    · simp [h0]
    · linear_combination ε (e ∘ f.1) * three_mul_cupSquare (hδ _ h0)
  have h := (key e).trans ((sum_strictMono_eq (F := fun g => ε g * vertexSquare Z g) hP e e').trans
    (key e').symm)
  linarith

end SimplicialCochain
