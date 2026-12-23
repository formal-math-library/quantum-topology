import Canon.LieSuper.Semisimple
import Canon.LieSuper.Basic.Sanity
import Canon.LieSuper.DirectSum.Sanity
import Canon.Lemmas.LieSuper.KacSemidirect
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Solvable

/-!
# Tests for semisimple Lie superalgebras

A simple Lie superalgebra is semisimple, so `osp(1|2)` is; `gl(1|1)` is solvable, its derived
series being the matrices of supertrace zero, the scalar matrices and zero, so it is not
semisimple, and neither is a nonzero Lie superalgebra with zero bracket.  A semisimple Lie
superalgebra has no homogeneous central element other than zero.  A product of semisimple Lie
superalgebras is semisimple, so a direct sum of simple ones is.  The converse fails: the Lie
superalgebra `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩`, with `s` the cross product on `ℚ³`, is semisimple, but it is
neither simple nor a direct sum of simple Lie superalgebras, and it has a solvable subalgebra that
is not an ideal.  For a Lie algebra, seen as a Lie superalgebra with zero odd part, the derived
series of an ideal is that of Mathlib, and the algebra is semisimple exactly when its radical is
zero.  In general a Lie superalgebra is semisimple exactly when the sum of its solvable graded
ideals is zero, and in the Noetherian case that sum is the largest solvable graded ideal.
-/

namespace LieSuperalgebraB.SemisimpleSanity

open LieSuperalgebraB.Sanity LieSuperalgebraB.DirectSumSanity

/-! ### The derived series -/

section Series

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The derived series starts with the submodule itself. -/
theorem derivedSeries_zero (g : LieSuperalgebraB R L) (a : Submodule R L) :
    g.derivedSeries a 0 = a :=
  rfl

/-- The bracket of two elements of a term of the derived series lies in the next term. -/
theorem bracket_mem_derivedSeries_succ (g : LieSuperalgebraB R L) (a : Submodule R L) (j : ℕ)
    {x y : L} (hx : x ∈ g.derivedSeries a j) (hy : y ∈ g.derivedSeries a j) :
    g.bracket x y ∈ g.derivedSeries a (j + 1) :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- A term of the derived series lies in a submodule `b` as soon as `b` contains the brackets of
the elements of the term before it. -/
theorem derivedSeries_succ_le (g : LieSuperalgebraB R L) (a b : Submodule R L) (j : ℕ)
    (h : ∀ x ∈ g.derivedSeries a j, ∀ y ∈ g.derivedSeries a j, g.bracket x y ∈ b) :
    g.derivedSeries a (j + 1) ≤ b :=
  Submodule.span_le.2 fun _ ⟨x, hx, y, hy, hz⟩ => hz ▸ h x hx y hy

/-- The derived series grows with the submodule. -/
theorem derivedSeries_mono (g : LieSuperalgebraB R L) {a b : Submodule R L} (h : a ≤ b) (j : ℕ) :
    g.derivedSeries a j ≤ g.derivedSeries b j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact derivedSeries_succ_le g a _ j fun x hx y hy =>
      bracket_mem_derivedSeries_succ g b j (ih hx) (ih hy)

/-- The derived series of an ideal stays inside the ideal. -/
theorem IsIdeal.derivedSeries_le (g : LieSuperalgebraB R L) {a : Submodule R L}
    (ha : g.IsIdeal a) (j : ℕ) : g.derivedSeries a j ≤ a := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact derivedSeries_succ_le g a a j fun x _ y hy => ha.2 x y (ih hy)

/-- The derived series of an ideal decreases. -/
theorem IsIdeal.derivedSeries_succ_le (g : LieSuperalgebraB R L) {a : Submodule R L}
    (ha : g.IsIdeal a) (j : ℕ) : g.derivedSeries a (j + 1) ≤ g.derivedSeries a j := by
  induction j with
  | zero => exact IsIdeal.derivedSeries_le g ha 1
  | succ j ih =>
    exact SemisimpleSanity.derivedSeries_succ_le g a _ (j + 1) fun x hx y hy =>
      bracket_mem_derivedSeries_succ g a j (ih hx) (ih hy)

/-- The zero submodule is solvable. -/
theorem isSolvable_bot (g : LieSuperalgebraB R L) : g.IsSolvable ⊥ :=
  ⟨0, rfl⟩

/-- A submodule of a solvable submodule is solvable. -/
theorem IsSolvable.mono (g : LieSuperalgebraB R L) {a b : Submodule R L} (h : a ≤ b)
    (hb : g.IsSolvable b) : g.IsSolvable a := by
  obtain ⟨j, hj⟩ := hb
  exact ⟨j, le_bot_iff.1 (hj ▸ derivedSeries_mono g h j)⟩

/-- A submodule on which the bracket vanishes is solvable. -/
theorem isSolvable_of_bracket_eq_zero (g : LieSuperalgebraB R L) (a : Submodule R L)
    (h : ∀ x ∈ a, ∀ y ∈ a, g.bracket x y = 0) : g.IsSolvable a :=
  ⟨1, le_bot_iff.1 (derivedSeries_succ_le g a ⊥ 0 fun x hx y hy => by
    rw [h x hx y hy]; exact Submodule.zero_mem _)⟩

end Series

/-! ### Simple Lie superalgebras are semisimple -/

section Simple

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Every term of the derived series of a simple Lie superalgebra is the whole algebra. -/
theorem IsSimple.derivedSeries_top (g : LieSuperalgebraB R L) (h : g.IsSimple) (j : ℕ) :
    g.derivedSeries ⊤ j = ⊤ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine le_antisymm le_top fun z _ => ?_
    have hz : z ∈ Submodule.span R {z | ∃ x y : L, g.bracket x y = z} := by
      rw [IsSimple.span_bracket_eq_top g h]
      exact Submodule.mem_top
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨x, y, rfl⟩
    have hmem : ∀ w : L, w ∈ g.derivedSeries ⊤ j := fun w => by
      rw [ih]
      exact Submodule.mem_top
    exact ⟨x, hmem x, y, hmem y, rfl⟩

/-- A simple Lie superalgebra is not solvable. -/
theorem IsSimple.not_isSolvable_top (g : LieSuperalgebraB R L) (h : g.IsSimple) :
    ¬g.IsSolvable ⊤ := by
  rintro ⟨j, hj⟩
  rw [IsSimple.derivedSeries_top g h j] at hj
  have := IsSimple.nontrivial g h
  exact top_ne_bot hj

/-- A simple Lie superalgebra is semisimple. -/
theorem IsSimple.isSemisimple (g : LieSuperalgebraB R L) (h : g.IsSimple) : g.IsSemisimple := by
  intro a ha hsol
  rcases h.2 a ha with h0 | h1
  · exact h0
  · exact absurd (h1 ▸ hsol) (IsSimple.not_isSolvable_top g h)

/-- `osp(1|2)` is semisimple. -/
theorem osp12_isSemisimple : osp12.IsSemisimple :=
  IsSimple.isSemisimple osp12 osp12_isSimple

/-- `osp(1|2)` is not solvable. -/
theorem osp12_not_isSolvable_top : ¬osp12.IsSolvable ⊤ :=
  IsSimple.not_isSolvable_top osp12 osp12_isSimple

end Simple

/-! ### `gl(1|1)` is solvable -/

section Gl11

open Matrix

/-- The first derived term of `gl(1|1)` consists of the matrices whose two diagonal entries agree,
that is, of the matrices of supertrace zero. -/
theorem gl11_mem_derivedSeries_top_one (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gl11.derivedSeries ⊤ 1 ↔ x 0 0 = x 1 1 := by
  constructor
  · intro hx
    let S : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
      LinearMap.ker (Matrix.entryLinearMap ℚ ℚ 0 0 - Matrix.entryLinearMap ℚ ℚ 1 1)
    have hS : gl11.derivedSeries ⊤ 1 ≤ S :=
      derivedSeries_succ_le gl11 ⊤ S 0 fun u _ v _ => by
        simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.entryLinearMap_apply,
          gl11_bracket_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    have h := hS hx
    simpa [S, sub_eq_zero] using h
  · intro hx
    have hH : H ∈ gl11.derivedSeries ⊤ 1 := by
      rw [← gl11_bracket_Qp_Qm]
      exact bracket_mem_derivedSeries_succ gl11 ⊤ 0 Submodule.mem_top Submodule.mem_top
    have hQp : Qp ∈ gl11.derivedSeries ⊤ 1 := by
      rw [← gl11_bracket_G_Qp]
      exact bracket_mem_derivedSeries_succ gl11 ⊤ 0 Submodule.mem_top Submodule.mem_top
    have hQm : Qm ∈ gl11.derivedSeries ⊤ 1 := by
      have h : -Qm ∈ gl11.derivedSeries ⊤ 1 := by
        rw [← gl11_bracket_G_Qm]
        exact bracket_mem_derivedSeries_succ gl11 ⊤ 0 Submodule.mem_top Submodule.mem_top
      simpa using Submodule.neg_mem _ h
    have hx' : x = x 0 0 • H + x 0 1 • Qm + x 1 0 • Qp := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [H, Qm, Qp, hx]
    rw [hx']
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hH)
      (Submodule.smul_mem _ _ hQm)) (Submodule.smul_mem _ _ hQp)

/-- The second derived term of `gl(1|1)` is the line of scalar matrices. -/
theorem gl11_derivedSeries_top_two : gl11.derivedSeries ⊤ 2 = Submodule.span ℚ {H} := by
  apply le_antisymm
  · refine derivedSeries_succ_le gl11 ⊤ _ 1 fun u hu v hv => ?_
    rw [gl11_mem_derivedSeries_top_one] at hu hv
    refine Submodule.mem_span_singleton.2 ⟨u 0 1 * v 1 0 + v 0 1 * u 1 0, ?_⟩
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H, hu, hv] <;> ring
  · rw [Submodule.span_singleton_le_iff_mem, ← gl11_bracket_Qp_Qm]
    refine bracket_mem_derivedSeries_succ gl11 ⊤ 1 ?_ ?_
    · rw [gl11_mem_derivedSeries_top_one]
      simp [Qp]
    · rw [gl11_mem_derivedSeries_top_one]
      simp [Qm]

/-- The third derived term of `gl(1|1)` is zero. -/
theorem gl11_derivedSeries_top_three : gl11.derivedSeries ⊤ 3 = ⊥ := by
  refine le_bot_iff.1 (derivedSeries_succ_le gl11 ⊤ ⊥ 2 fun u hu v _ => ?_)
  rw [gl11_derivedSeries_top_two] at hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have h := gl11_bracket_H v
  have hskew : gl11.bracket H v = -gl11.bracket v H := bracket_anticomm_of_even gl11 H_mem_even v
  rw [map_smul, LinearMap.smul_apply, hskew, h, neg_zero, smul_zero]
  exact Submodule.zero_mem _

/-- `gl(1|1)` is solvable. -/
theorem gl11_isSolvable_top : gl11.IsSolvable ⊤ :=
  ⟨3, gl11_derivedSeries_top_three⟩

/-- `gl(1|1)` is not semisimple: it is a nonzero solvable graded ideal of itself. -/
theorem gl11_not_isSemisimple : ¬gl11.IsSemisimple := by
  intro h
  have htop := h ⊤ (isIdeal_top gl11) gl11_isSolvable_top
  have hH : H ∈ (⊥ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := htop ▸ Submodule.mem_top
  have hH0 : H = 0 := (Submodule.mem_bot ℚ).1 hH
  have h00 := congrFun (congrFun hH0 0) 0
  simp [H] at h00

/-- The line of scalar matrices is a solvable graded ideal of `gl(1|1)`. -/
theorem gl11_isSolvable_span_H : gl11.IsSolvable (Submodule.span ℚ {H}) :=
  IsSolvable.mono gl11 le_top gl11_isSolvable_top

end Gl11

/-! ### Centre and zero bracket -/

section Centre

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- In a semisimple Lie superalgebra a homogeneous element that brackets to zero with everything
is zero. -/
theorem IsSemisimple.eq_zero_of_bracket_eq_zero (g : LieSuperalgebraB R L) (h : g.IsSemisimple)
    (z : L) (hz : ∀ x : L, g.bracket x z = 0) (hhom : z ∈ g.part 0 ∨ z ∈ g.part 1) : z = 0 := by
  have hI : g.IsIdeal (Submodule.span R {z}) := by
    constructor
    · intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rcases hhom with h0 | h1
      · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hw, Submodule.smul_mem _ _ h0⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hw, Submodule.smul_mem _ _ h1⟩)
    · intro x y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hz, smul_zero]
      exact Submodule.zero_mem _
  have hsol : g.IsSolvable (Submodule.span R {z}) :=
    isSolvable_of_bracket_eq_zero g _ fun x _ y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hz, smul_zero]
  exact Submodule.span_singleton_eq_bot.1 (h _ hI hsol)

/-- A nonzero Lie superalgebra with zero bracket is not semisimple. -/
theorem not_isSemisimple_of_bracket_eq_zero [Nontrivial L] (g : LieSuperalgebraB R L)
    (h : g.bracket = 0) : ¬g.IsSemisimple := by
  intro hs
  have hsol : g.IsSolvable ⊤ :=
    isSolvable_of_bracket_eq_zero g ⊤ fun x _ y _ => by rw [h]; rfl
  exact top_ne_bot (hs ⊤ (isIdeal_top g) hsol)

/-- The abelian Lie superalgebra of dimension `1 + 1` is not semisimple. -/
theorem abelian11_not_isSemisimple : ¬abelian11.IsSemisimple :=
  not_isSemisimple_of_bracket_eq_zero abelian11 rfl

/-- The zero Lie superalgebra is semisimple. -/
theorem isSemisimple_of_subsingleton [Subsingleton L] (g : LieSuperalgebraB R L) :
    g.IsSemisimple :=
  fun _ _ _ => Subsingleton.elim _ _

end Centre

/-! ### Homomorphisms, isomorphisms and products -/

section Map

variable {R : Type*} {L : Type*} {L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L']

/-- A linear map that preserves brackets carries the derived series of a submodule onto the
derived series of its image. -/
theorem derivedSeries_map (g : LieSuperalgebraB R L) (g' : LieSuperalgebraB R L') (f : L →ₗ[R] L')
    (hf : ∀ x y : L, f (g.bracket x y) = g'.bracket (f x) (f y)) (a : Submodule R L) (j : ℕ) :
    (g.derivedSeries a j).map f = g'.derivedSeries (a.map f) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply le_antisymm
    · refine Submodule.map_le_iff_le_comap.2 (derivedSeries_succ_le g a _ j fun x hx y hy => ?_)
      rw [Submodule.mem_comap, hf]
      exact bracket_mem_derivedSeries_succ g' _ j (ih ▸ Submodule.mem_map_of_mem hx)
        (ih ▸ Submodule.mem_map_of_mem hy)
    · refine derivedSeries_succ_le g' _ _ j fun x hx y hy => ?_
      rw [← ih] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← hf]
      exact Submodule.mem_map_of_mem (bracket_mem_derivedSeries_succ g a j hu hv)

/-- The image of a solvable submodule under a linear map that preserves brackets is solvable. -/
theorem IsSolvable.map (g : LieSuperalgebraB R L) (g' : LieSuperalgebraB R L') (f : L →ₗ[R] L')
    (hf : ∀ x y : L, f (g.bracket x y) = g'.bracket (f x) (f y)) {a : Submodule R L}
    (ha : g.IsSolvable a) : g'.IsSolvable (a.map f) := by
  obtain ⟨j, hj⟩ := ha
  exact ⟨j, by rw [← derivedSeries_map g g' f hf a j, hj, Submodule.map_bot]⟩

/-- Semisimplicity is invariant under isomorphism. -/
theorem IsIsomorphic.isSemisimple {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    (h : g.IsIsomorphic g') (hg : g'.IsSemisimple) : g.IsSemisimple := by
  obtain ⟨e, he, hb⟩ := h
  intro a ha hsol
  have h0 := hg _ (IsIsomorphic.isIdeal_map e he hb ha)
    (IsSolvable.map g g' (e : L →ₗ[R] L') hb hsol)
  simpa using h0

end Map

section Pi

variable {R : Type*} [CommRing R] {ι : Type*} {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)]

/-- The projection of a graded ideal of a product of Lie superalgebras to a factor is a graded
ideal of that factor. -/
theorem isIdeal_map_proj (s : ∀ k, LieSuperalgebraB R (V k)) {a : Submodule R (∀ k, V k)}
    (ha : (pi s).IsIdeal a) (k : ι) : (s k).IsIdeal (a.map (LinearMap.proj k)) := by
  classical
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hua, hu, v, hva, hv, rfl⟩ := IsIdeal.exists_even_add_odd (pi s) ha hy
    have h1 : u k ∈ a.map (LinearMap.proj k) ⊓ (s k).part 0 :=
      Submodule.mem_inf.2 ⟨⟨u, hua, rfl⟩, (mem_pi_part s 0 u).1 hu k⟩
    have h2 : v k ∈ a.map (LinearMap.proj k) ⊓ (s k).part 1 :=
      Submodule.mem_inf.2 ⟨⟨v, hva, rfl⟩, (mem_pi_part s 1 v).1 hv k⟩
    simpa using Submodule.add_mem_sup h1 h2
  · rintro x _ ⟨y, hy, rfl⟩
    refine ⟨(pi s).bracket (Pi.single k x) y, ha.2 _ _ hy, ?_⟩
    simp [pi_bracket_apply]

/-- A product of semisimple Lie superalgebras is semisimple. -/
theorem isSemisimple_pi (s : ∀ k, LieSuperalgebraB R (V k)) (h : ∀ k, (s k).IsSemisimple) :
    (pi s).IsSemisimple := by
  intro a ha hsol
  refine le_bot_iff.1 fun y hy => ?_
  rw [Submodule.mem_bot]
  funext k
  have hk := h k _ (isIdeal_map_proj s ha k)
    (IsSolvable.map (pi s) (s k) (LinearMap.proj k) (fun x y => pi_bracket_apply s x y k) hsol)
  have hyk : y k ∈ a.map (LinearMap.proj k) := ⟨y, hy, rfl⟩
  rw [hk] at hyk
  exact (Submodule.mem_bot R).1 hyk

/-- `osp(1|2) ⊕ osp(1|2)` is semisimple, although it is not simple. -/
theorem pi_osp12_isSemisimple : (pi fun _ : Fin 2 => osp12).IsSemisimple :=
  isSemisimple_pi _ fun _ => osp12_isSemisimple

end Pi

section DirectSum

universe u v

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- A direct sum of simple Lie superalgebras is semisimple. -/
theorem IsDirectSumOfSimple.isSemisimple (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) : g.IsSemisimple := by
  obtain ⟨n, V, _, _, s, hs, hiso⟩ := h
  exact IsIsomorphic.isSemisimple hiso
    (isSemisimple_pi s fun k => IsSimple.isSemisimple (s k) (hs k))

end DirectSum

/-! ### A semisimple Lie superalgebra that is not a direct sum of simple ones -/

section Kac

open LieSuperalgebraB.Witness

/-- The Lie superalgebra `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` over `ℚ`, of dimension `3 | 4`: here `s` is `ℚ³`
with the cross product, `ξ` is an odd variable with `ξ² = 0`, and the coordinates are taken in
the basis `e₀, e₁, e₂` (even), `e₀ξ, e₁ξ, e₂ξ, ∂/∂ξ` (odd). -/
def kac : LieSuperalgebraB ℚ (Fin 7 → ℚ) where
  part := kacPart
  isCompl := isCompl_kacPart
  bracket := kacBracket
  bracket_mem := kacBracket_mem
  bracket_skew := kacBracket_skew
  jacobi := kacBracket_jacobi

/-- `s ⊕ sξ` is a graded ideal of `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩`. -/
theorem kac_isIdeal_kacCore : kac.IsIdeal kacCore := by
  constructor
  · intro v hv
    rw [mem_kacCore] at hv
    have hsum : v = ![v 0, v 1, v 2, 0, 0, 0, 0] + ![0, 0, 0, v 3, v 4, v 5, 0] := by
      ext k
      fin_cases k <;> simp [hv]
    rw [hsum]
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨?_, ?_⟩) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
    · simp [mem_kacCore]
    · change _ ∈ kacPart (F := ℚ) 0
      simp [mem_kacPart_zero]
    · simp [mem_kacCore]
    · change _ ∈ kacPart (F := ℚ) 1
      simp [mem_kacPart_one]
  · intro x y _
    change kacBracket x y ∈ kacCore
    simp [mem_kacCore, kacBracket_apply, kacBr]

/-- The derived algebra of `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` is `s ⊕ sξ`. -/
theorem kac_derivedSeries_top_one : kac.derivedSeries ⊤ 1 = kacCore := by
  apply le_antisymm
  · refine derivedSeries_succ_le kac ⊤ _ 0 fun x _ y _ => ?_
    change kacBracket x y ∈ kacCore
    simp [mem_kacCore, kacBracket_apply, kacBr]
  · refine kacCore_le_span_bracket.trans (Submodule.span_mono ?_)
    rintro _ ⟨x, _, y, _, rfl⟩
    exact ⟨x, Submodule.mem_top, y, Submodule.mem_top, rfl⟩

/-- The derived series of a submodule that contains `s ⊕ sξ` never drops below `s ⊕ sξ`. -/
theorem kacCore_le_derivedSeries {a : Submodule ℚ (Fin 7 → ℚ)} (h : kacCore ≤ a) (j : ℕ) :
    kacCore ≤ kac.derivedSeries a j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    refine kacCore_le_span_bracket.trans (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, ih hx, y, ih hy, rfl⟩

/-- `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` is semisimple: every nonzero graded ideal contains the perfect ideal
`s ⊕ sξ`. -/
theorem kac_isSemisimple : kac.IsSemisimple := by
  intro a ha hsol
  by_contra hne
  obtain ⟨j, hj⟩ := hsol
  have hle : kacCore ≤ kac.derivedSeries a j :=
    kacCore_le_derivedSeries (kacCore_le_of_stable a ha.1 ha.2 hne) j
  rw [hj] at hle
  have h0 : kacE (F := ℚ) 0 ∈ kacCore (F := ℚ) := by
    simp [mem_kacCore, kacE]
  have h1 := congrFun ((Submodule.mem_bot ℚ).1 (hle h0)) 0
  simp [kacE] at h1

/-- `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` is not simple: `s ⊕ sξ` is a proper nonzero graded ideal. -/
theorem kac_not_isSimple : ¬kac.IsSimple := by
  intro h
  rcases h.2 kacCore kac_isIdeal_kacCore with h0 | h1
  · have hmem : kacE (F := ℚ) 0 ∈ kacCore (F := ℚ) := by
      simp [mem_kacCore, kacE]
    rw [h0] at hmem
    have := congrFun ((Submodule.mem_bot ℚ).1 hmem) 0
    simp [kacE] at this
  · have hmem : kacE (F := ℚ) 6 ∈ kacCore (F := ℚ) := h1 ▸ Submodule.mem_top
    rw [mem_kacCore] at hmem
    simp [kacE] at hmem

/-- The derived algebra of the subalgebra spanned by `e₀, e₁ξ, e₂ξ` is spanned by
`e₁ξ, e₂ξ`. -/
theorem kac_derivedSeries_kacBorel_one : kac.derivedSeries kacBorel 1 = kacBorelDerived := by
  apply le_antisymm
  · exact derivedSeries_succ_le kac kacBorel _ 0 fun x hx y hy =>
      kacBracket_mem_kacBorelDerived hx hy
  · refine kacBorelDerived_le_span_bracket.trans (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, kacBorelDerived_le_kacBorel hx, y, hy, rfl⟩

/-- The second derived algebra of the subalgebra spanned by `e₀, e₁ξ, e₂ξ` is zero. -/
theorem kac_derivedSeries_kacBorel_two : kac.derivedSeries kacBorel 2 = ⊥ := by
  refine le_bot_iff.1 (derivedSeries_succ_le kac kacBorel ⊥ 1 fun x hx y hy => ?_)
  rw [kac_derivedSeries_kacBorel_one] at hx hy
  rw [Submodule.mem_bot]
  exact kacBracket_eq_zero_of_mem_kacBorelDerived hx hy

/-- The subalgebra spanned by `e₀, e₁ξ, e₂ξ` is solvable; it is not nilpotent, since
`[e₀, e₁ξ] = e₂ξ` and `[e₀, e₂ξ] = -e₁ξ`. -/
theorem kac_isSolvable_kacBorel : kac.IsSolvable kacBorel :=
  ⟨2, kac_derivedSeries_kacBorel_two⟩

/-- The solvable subalgebra spanned by `e₀, e₁ξ, e₂ξ` is not an ideal, as it must be in a
semisimple Lie superalgebra. -/
theorem kac_not_isIdeal_kacBorel : ¬kac.IsIdeal kacBorel := fun h =>
  kacBracket_kacE_one_kacE_zero_notMem_kacBorel
    (h.2 (kacE 1) (kacE 0) (by simp [mem_kacBorel, kacE]))

/-- Semisimplicity asks nothing of the subalgebras that are not ideals:
`(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` is semisimple although the subalgebra spanned by `e₀, e₁ξ, e₂ξ` is
solvable and not zero. -/
theorem kac_isSemisimple_and_isSolvable_kacBorel :
    kac.IsSemisimple ∧ kac.IsSolvable kacBorel ∧ kacBorel (F := ℚ) ≠ ⊥ := by
  refine ⟨kac_isSemisimple, kac_isSolvable_kacBorel, fun h => ?_⟩
  have hmem : kacE (F := ℚ) 0 ∈ kacBorel (F := ℚ) := by simp [mem_kacBorel, kacE]
  rw [h] at hmem
  have := congrFun ((Submodule.mem_bot ℚ).1 hmem) 0
  simp [kacE] at this

end Kac

section Perfect

universe u v

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- A direct sum of simple Lie superalgebras is perfect: it is spanned by its brackets. -/
theorem IsDirectSumOfSimple.derivedSeries_top_one (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) : g.derivedSeries ⊤ 1 = ⊤ := by
  classical
  obtain ⟨n, V, _, _, s, hs, e, -, hb⟩ := h
  have hpi : (pi s).derivedSeries ⊤ 1 = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : x k ∈ (s k).derivedSeries ⊤ 1 := by
      rw [IsSimple.derivedSeries_top (s k) (hs k) 1]
      exact Submodule.mem_top
    have hle : (s k).derivedSeries ⊤ 1 ≤
        ((pi s).derivedSeries ⊤ 1).comap (LinearMap.single R V k) := by
      refine derivedSeries_succ_le (s k) ⊤ _ 0 fun a _ b _ => ?_
      rw [Submodule.mem_comap]
      have e1 : LinearMap.single R V k ((s k).bracket a b) =
          (pi s).bracket (Pi.single k a) (Pi.single k b) := by
        funext l
        rw [pi_bracket_apply]
        by_cases hl : l = k
        · subst hl
          simp
        · simp [Pi.single_eq_of_ne hl]
      rw [e1]
      exact bracket_mem_derivedSeries_succ (pi s) ⊤ 0 Submodule.mem_top Submodule.mem_top
    exact hle hk
  have hmap := derivedSeries_map g (pi s) (e : L →ₗ[R] ∀ k, V k) hb ⊤ 1
  rw [Submodule.map_top, LinearMap.range_eq_top.2 e.surjective, hpi] at hmap
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (e : L →ₗ[R] ∀ k, V k) x ∈ (g.derivedSeries ⊤ 1).map (e : L →ₗ[R] ∀ k, V k) :=
    hmap ▸ Submodule.mem_top
  obtain ⟨y, hy, hyx⟩ := hx
  exact e.injective hyx ▸ hy

/-- `(s ⊗ Λ(ξ)) ⋊ ⟨∂/∂ξ⟩` is semisimple but not a direct sum of simple Lie superalgebras: its
derived algebra `s ⊕ sξ` is proper. -/
theorem kac_not_isDirectSumOfSimple : ¬kac.IsDirectSumOfSimple := by
  intro h
  have h1 := IsDirectSumOfSimple.derivedSeries_top_one kac h
  rw [kac_derivedSeries_top_one] at h1
  have hmem : Witness.kacE (F := ℚ) 6 ∈ Witness.kacCore (F := ℚ) := h1 ▸ Submodule.mem_top
  rw [Witness.mem_kacCore] at hmem
  simp [Witness.kacE] at hmem

end Perfect

/-! ### Lie algebras -/

section Lie

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For a Lie algebra the derived series of an ideal is the derived series of Mathlib. -/
theorem ofLie_derivedSeries (I : LieIdeal R L) (j : ℕ) :
    (ofLie R L).derivedSeries I.toSubmodule j =
      (LieAlgebra.derivedSeriesOfIdeal R L j I).toSubmodule := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    change Submodule.span R {z | ∃ x ∈ (ofLie R L).derivedSeries I.toSubmodule j,
      ∃ y ∈ (ofLie R L).derivedSeries I.toSubmodule j, (ofLie R L).bracket x y = z} = _
    rw [ih]
    rfl

/-- An ideal of a Lie algebra is solvable as a submodule of the Lie superalgebra exactly when it
is a solvable Lie algebra. -/
theorem ofLie_isSolvable_iff (I : LieIdeal R L) :
    (ofLie R L).IsSolvable I.toSubmodule ↔ LieAlgebra.IsSolvable I := by
  rw [LieAlgebra.isSolvable_iff R I]
  simp only [LieIdeal.derivedSeries_eq_bot_iff, IsSolvable, ofLie_derivedSeries,
    LieSubmodule.toSubmodule_eq_bot]

/-- A Lie algebra is semisimple as a Lie superalgebra exactly when its radical is zero. -/
theorem ofLie_isSemisimple_iff : (ofLie R L).IsSemisimple ↔ LieAlgebra.HasTrivialRadical R L := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_solvable_ideals]
  constructor
  · intro h I hI
    have hid : (ofLie R L).IsIdeal I.toSubmodule := by
      refine ⟨fun z hz => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hz, ?_⟩),
        fun x y hy => ?_⟩
      · simp [ofLie]
      · rw [ofLie_bracket]
        exact I.lie_mem hy
    exact (LieSubmodule.toSubmodule_eq_bot I).1 (h _ hid ((ofLie_isSolvable_iff R L I).2 hI))
  · intro h a ha hsol
    let J : LieIdeal R L := { a with lie_mem := fun {x m} hm => ha.2 x m hm }
    have hJ : J.toSubmodule = a := rfl
    have h0 := h J ((ofLie_isSolvable_iff R L J).1 (hJ ▸ hsol))
    rw [← hJ, h0]
    rfl

/-- A semisimple Lie algebra of Mathlib is semisimple as a Lie superalgebra. -/
theorem ofLie_isSemisimple [LieAlgebra.IsSemisimple R L] : (ofLie R L).IsSemisimple :=
  (ofLie_isSemisimple_iff R L).2 inferInstance

/-- An abelian Lie algebra that is not zero is not semisimple as a Lie superalgebra. -/
theorem ofLie_not_isSemisimple_of_isLieAbelian [Nontrivial L] [IsLieAbelian L] :
    ¬(ofLie R L).IsSemisimple :=
  not_isSemisimple_of_bracket_eq_zero _ (by
    ext x y
    rw [ofLie_bracket]
    exact trivial_lie_zero L L x y)

end Lie

/-! ### The radical -/

section Radical

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The radical of a Lie superalgebra: the sum of its solvable graded ideals. -/
def radical (g : LieSuperalgebraB R L) : Submodule R L :=
  sSup {a | g.IsIdeal a ∧ g.IsSolvable a}

/-- A Lie superalgebra is semisimple exactly when its radical is zero. -/
theorem isSemisimple_iff_radical_eq_bot (g : LieSuperalgebraB R L) :
    g.IsSemisimple ↔ radical g = ⊥ := by
  rw [radical, sSup_eq_bot]
  exact ⟨fun h a ha => h a ha.1 ha.2, fun h a ha hs => h a ⟨ha, hs⟩⟩

/-- The sum of two graded ideals is a graded ideal. -/
theorem IsIdeal.sup (g : LieSuperalgebraB R L) {a b : Submodule R L} (ha : g.IsIdeal a)
    (hb : g.IsIdeal b) : g.IsIdeal (a ⊔ b) := by
  constructor
  · refine sup_le (ha.1.trans ?_) (hb.1.trans ?_)
    · exact sup_le_sup (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_left)
    · exact sup_le_sup (inf_le_inf_right _ le_sup_right) (inf_le_inf_right _ le_sup_right)
  · intro x y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    exact Submodule.add_mem_sup (ha.2 x u hu) (hb.2 x v hv)

/-- Iterating the derived series: the term `m + n` of `a` is the term `n` of the term `m`. -/
theorem derivedSeries_add (g : LieSuperalgebraB R L) (a : Submodule R L) (m n : ℕ) :
    g.derivedSeries a (m + n) = g.derivedSeries (g.derivedSeries a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Submodule.span R {z | ∃ x ∈ g.derivedSeries a (m + n),
      ∃ y ∈ g.derivedSeries a (m + n), g.bracket x y = z} = _
    rw [ih]
    rfl

/-- Modulo an ideal `b`, the derived series of `a ⊔ b` is that of `a`. -/
theorem derivedSeries_sup_le (g : LieSuperalgebraB R L) (a : Submodule R L) {b : Submodule R L}
    (hb : g.IsIdeal b) (j : ℕ) : g.derivedSeries (a ⊔ b) j ≤ g.derivedSeries a j ⊔ b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine derivedSeries_succ_le g _ _ j fun x hx y hy => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (ih hx)
    obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.1 (ih hy)
    have h : g.bracket (u + v) (u' + v') =
        g.bracket u u' + (g.bracket u v' + g.bracket v u' + g.bracket v v') := by
      simp only [map_add, LinearMap.add_apply]
      abel
    rw [h]
    exact Submodule.add_mem_sup (bracket_mem_derivedSeries_succ g a j hu hu')
      (Submodule.add_mem _ (Submodule.add_mem _ (hb.2 u v' hv')
        (IsIdeal.bracket_mem_left g hb hv u')) (hb.2 v v' hv'))

/-- The sum of two solvable graded ideals is solvable. -/
theorem IsSolvable.sup (g : LieSuperalgebraB R L) {a b : Submodule R L} (hb : g.IsIdeal b)
    (hsa : g.IsSolvable a) (hsb : g.IsSolvable b) : g.IsSolvable (a ⊔ b) := by
  obtain ⟨m, hm⟩ := hsa
  obtain ⟨n, hn⟩ := hsb
  refine ⟨m + n, le_bot_iff.1 ?_⟩
  rw [derivedSeries_add, ← hn]
  refine derivedSeries_mono g ?_ n
  have h := derivedSeries_sup_le g a hb m
  rwa [hm, bot_sup_eq] at h

/-- In a Noetherian Lie superalgebra, in particular in a finite-dimensional one over a field, the
radical is a solvable graded ideal, hence the largest one. -/
theorem isIdeal_radical_and_isSolvable_radical [IsNoetherian R L] (g : LieSuperalgebraB R L) :
    g.IsIdeal (radical g) ∧ g.IsSolvable (radical g) := by
  have hwf : WellFoundedGT (Submodule R L) := inferInstance
  obtain ⟨M, hM, hmax⟩ := hwf.wf.has_min
    {a | g.IsIdeal a ∧ g.IsSolvable a} ⟨⊥, isIdeal_bot g, isSolvable_bot g⟩
  have hle : ∀ a, g.IsIdeal a → g.IsSolvable a → a ≤ M := by
    intro a ha hsa
    have hmem : g.IsIdeal (M ⊔ a) ∧ g.IsSolvable (M ⊔ a) :=
      ⟨IsIdeal.sup g hM.1 ha, IsSolvable.sup g ha hM.2 hsa⟩
    have hnot := hmax (M ⊔ a) hmem
    have heq : M ⊔ a = M := by
      by_contra hne
      exact hnot (lt_of_le_of_ne le_sup_left (Ne.symm hne))
    exact heq ▸ le_sup_right
  have hrad : radical g = M :=
    le_antisymm (sSup_le fun a ha => hle a ha.1 ha.2) (le_sSup hM)
  rw [hrad]
  exact hM

/-- Every solvable graded ideal lies in the radical. -/
theorem le_radical (g : LieSuperalgebraB R L) {a : Submodule R L} (ha : g.IsIdeal a)
    (hs : g.IsSolvable a) : a ≤ radical g :=
  le_sSup ⟨ha, hs⟩

/-- The radical of `gl(1|1)` is the whole algebra. -/
theorem gl11_radical : radical gl11 = ⊤ :=
  top_le_iff.1 (le_radical gl11 (isIdeal_top gl11) gl11_isSolvable_top)

/-- The radical of `osp(1|2)` is zero. -/
theorem osp12_radical : radical osp12 = ⊥ :=
  (isSemisimple_iff_radical_eq_bot osp12).1 osp12_isSemisimple

end Radical

end LieSuperalgebraB.SemisimpleSanity
