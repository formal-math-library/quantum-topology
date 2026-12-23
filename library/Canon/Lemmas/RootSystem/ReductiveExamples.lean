/-
Root data of reductive groups of small rank: `SL₂`, `PGL₂`, a torus, `GL₂` and `PGL₃`, each with
a base and its positive roots.
-/
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Root data of some reductive groups, with their bases

The root datum of a reductive group with a maximal torus consists of the lattice of characters
and the lattice of cocharacters of the torus, with the roots and the coroots.  The examples are

* `rankOne a c h`, on `ℤ` paired with itself by the product, with the roots `± a` and the coroots
  `± c`, where `a c = 2`, and its base `rankOneBase a c h` with the simple root `a`; in
  particular `sl2` (`a = 2`, `c = 1`) and `pgl2` (`a = 1`, `c = 2`), with the bases `sl2Base` and
  `pgl2Base`;
* `torus`, on `ℤ` paired with itself, with no roots, and its empty base `torusBase`;
* `gl2`, on `ℤ²` and its dual, with the roots `± (e₁ - e₂)`, and its base `gl2Base` with the
  simple root `e₁ - e₂`; the element `c` of `ℤ²` gives the cocharacter `dual c`;
* `pgl3`, on the root lattice `ℤα₁ + ℤα₂` and its dual, with the six roots of type `A₂`, and its
  base `pgl3Base` with the simple roots `α₁`, `α₂`; the positive roots are `α₁`, `α₂` and
  `α₁ + α₂`, with the sum `2α₁ + 2α₂` (`sum_isPos_pgl3`).

Each of them is reduced.
-/

noncomputable section

namespace IntegralRootDatum

open RootPairing

/-! ### Rank one: `SL₂` and `PGL₂` -/

/-- The embedding of `Bool` in `ℤ` with values `a` and `-a`. -/
def pmEmb (a : ℤ) (ha : a ≠ 0) : Bool ↪ ℤ :=
  ⟨fun b => bif b then a else -a, by
    intro x y hxy
    cases x <;> cases y <;> first | rfl | (simp only [cond_true, cond_false] at hxy; omega)⟩

/-- The embedding `pmEmb a ha` takes the value `a` at `true` and `-a` at `false`. -/
theorem pmEmb_apply (a : ℤ) (ha : a ≠ 0) (b : Bool) : pmEmb a ha b = bif b then a else -a := rfl

/-- The root datum of rank one on `ℤ` with roots `±a` and coroots `±c`, where `a c = 2`, the
pairing of a character `x` and a cocharacter `y` being `x y`. -/
def rankOne (a c : ℤ) (h : a * c = 2) : RootPairing Bool ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _
    ⟨fun x y hxy => by simpa using LinearMap.congr_fun hxy 1, fun f => ⟨f 1, by ext; simp⟩⟩
  root := pmEmb a (by rintro rfl; simp at h)
  coroot := pmEmb c (by rintro rfl; simp at h)
  root_coroot_two i := by
    cases i <;> simp only [pmEmb_apply, cond_true, cond_false, LinearMap.mul_apply',
      neg_mul_neg, h]
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> simp only [pmEmb_apply, cond_true, cond_false,
      LinearMap.mul_apply', smul_eq_mul, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination a * h | linear_combination (-a) * h
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> simp only [pmEmb_apply, cond_true, cond_false,
      LinearMap.mul_apply', smul_eq_mul, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination c * h | linear_combination (-c) * h

/-- The roots of `rankOne a c h` are `a` at `true` and `-a` at `false`. -/
theorem rankOne_root (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).root b = bif b then a else -a := rfl

/-- The coroots of `rankOne a c h` are `c` at `true` and `-c` at `false`. -/
theorem rankOne_coroot (a c : ℤ) (h : a * c = 2) (b : Bool) :
    (rankOne a c h).coroot b = bif b then c else -c := rfl

/-- The pairing of `rankOne a c h` is the product of integers. -/
theorem rankOne_pairing (a c : ℤ) (h : a * c = 2) (x y : ℤ) :
    (rankOne a c h).toLinearMap x y = x * y := rfl

/-- The base of `rankOne a c h` whose simple root is `a`. -/
def rankOneBase (a c : ℤ) (h : a * c = 2) : (rankOne a c h).Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton ((rankOne a c h).ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton ((rankOne a c h).ne_zero' true)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right
      rw [rankOne_root, rankOne_root, cond_false, cond_true, neg_neg]
      exact AddSubmonoid.subset_closure rfl
    · left
      exact AddSubmonoid.subset_closure rfl
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right
      rw [rankOne_coroot, rankOne_coroot, cond_false, cond_true, neg_neg]
      exact AddSubmonoid.subset_closure rfl
    · left
      exact AddSubmonoid.subset_closure rfl

/-- Of the two roots of `rankOne a c h`, the root `a` is positive and the root `-a` is not. -/
theorem rankOneBase_isPos (a c : ℤ) (h : a * c = 2) :
    (rankOneBase a c h).IsPos true ∧ ¬ (rankOneBase a c h).IsPos false := by
  refine ⟨Base.isPos_of_mem_support (Finset.mem_singleton_self _), ?_⟩
  have hk : (rankOne a c h).root false =
      (rankOne a c h).root true + (-2 : ℤ) • (rankOne a c h).root true := by
    rw [rankOne_root, rankOne_root, cond_false, cond_true, smul_eq_mul]
    ring
  rw [Base.isPos_iff, Base.height_add_zsmul _ hk,
    Base.height_one_of_mem_support (Finset.mem_singleton_self _)]
  decide

instance (a c : ℤ) (h : a * c = 2) : (rankOne a c h).IsReduced :=
  ⟨fun i j _ => by cases i <;> cases j <;> simp [rankOne_root]⟩

/-- The root datum of `SL₂`: roots `±2`, coroots `±1`. -/
abbrev sl2 : RootDatum Bool ℤ ℤ := rankOne 2 1 (by norm_num)

/-- The root datum of `PGL₂`: roots `±1`, coroots `±2`. -/
abbrev pgl2 : RootDatum Bool ℤ ℤ := rankOne 1 2 (by norm_num)

/-- The base of the root datum of `SL₂`. -/
abbrev sl2Base : sl2.Base := rankOneBase 2 1 (by norm_num)

/-- The base of the root datum of `PGL₂`. -/
abbrev pgl2Base : pgl2.Base := rankOneBase 1 2 (by norm_num)

/-! ### A torus -/

/-- The root datum of a torus of rank one: no roots. -/
def torus : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _
    ⟨fun x y hxy => by simpa using LinearMap.congr_fun hxy 1, fun f => ⟨f 1, by ext; simp⟩⟩
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the root datum of a torus. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by
    rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _
  linearIndepOn_coroot := by
    rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

instance : torus.IsReduced := ⟨fun i => i.elim⟩

/-! ### `GL₂` -/

/-- The lattice `ℤ²`. -/
abbrev ZSq := Fin 2 → ℤ

/-- The element `c` of `ℤ²` as the linear form `v ↦ v₀ c₀ + v₁ c₁` on `ℤ²`. -/
def dual : ZSq →ₗ[ℤ] Module.Dual ℤ ZSq :=
  LinearMap.mk₂ ℤ (fun c v => v 0 * c 0 + v 1 * c 1)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The linear form `dual c` takes the value `v 0 * c 0 + v 1 * c 1` at `v`. -/
theorem dual_apply (c v : ZSq) : dual c v = v 0 * c 0 + v 1 * c 1 := rfl

/-- The map `dual` from `ℤ²` to its dual is injective. -/
theorem dual_injective : Function.Injective dual := by
  intro c c' h
  have h0 := LinearMap.congr_fun h ![1, 0]
  have h1 := LinearMap.congr_fun h ![0, 1]
  simp only [dual_apply, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, zero_mul, add_zero,
    zero_add] at h0 h1
  funext k
  revert k
  rw [Fin.forall_fin_two]
  exact ⟨h0, h1⟩

/-- The two roots `e₁ - e₂` and `e₂ - e₁` of `GL₂`, as elements of `ℤ²`. -/
def vecGL2 : Bool → ZSq := fun b => bif b then ![1, -1] else ![-1, 1]

/-- The two roots `vecGL2` of `GL₂` are different. -/
theorem vecGL2_injective : Function.Injective vecGL2 := by
  intro x y h
  have := congrFun h 0
  cases x <;> cases y <;> first | rfl | (simp [vecGL2] at this)

/-- The root datum of `GL₂`: characters `ℤ²`, cocharacters the linear forms on `ℤ²`, roots
`±(e₁ - e₂)` and coroots the forms of `±(e₁ - e₂)`. -/
def gl2 : RootDatum Bool ZSq (Module.Dual ℤ ZSq) where
  toLinearMap := Module.Dual.eval ℤ ZSq
  root := ⟨vecGL2, vecGL2_injective⟩
  coroot := ⟨fun b => dual (vecGL2 b), dual_injective.comp vecGL2_injective⟩
  root_coroot_two i := by
    change dual (vecGL2 i) (vecGL2 i) = 2
    cases i <;> decide
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    change vecGL2 j - dual (vecGL2 i) (vecGL2 j) • vecGL2 i = vecGL2 (Equiv.swap true false j)
    cases i <;> cases j <;> decide
  reflectionPerm_coroot i j := by
    change dual (vecGL2 j) - dual (vecGL2 j) (vecGL2 i) • dual (vecGL2 i) =
      dual (vecGL2 (Equiv.swap true false j))
    rw [← map_smul, ← map_sub]
    congr 1
    cases i <;> cases j <;> decide

/-- The roots of `gl2` are the vectors `vecGL2`. -/
theorem gl2_root (b : Bool) : gl2.root b = vecGL2 b := rfl

/-- The coroots of `gl2` are the linear forms of the vectors `vecGL2`. -/
theorem gl2_coroot (b : Bool) : gl2.coroot b = dual (vecGL2 b) := rfl

instance : gl2.IsReduced :=
  ⟨fun i j _ => by
    cases i <;> cases j <;> first | exact Or.inl rfl | exact Or.inr (by decide)⟩

/-- The base of the root datum of `GL₂` whose simple root is `e₁ - e₂`. -/
def gl2Base : gl2.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (gl2.ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (gl2.ne_zero' true)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right
      rw [show -gl2.root false = gl2.root true by decide]
      exact AddSubmonoid.subset_closure rfl
    · left
      exact AddSubmonoid.subset_closure rfl
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    cases i
    · right
      rw [show -gl2.coroot false = gl2.coroot true by
        rw [gl2_coroot, gl2_coroot, ← map_neg]
        congr 1
        decide]
      exact AddSubmonoid.subset_closure rfl
    · left
      exact AddSubmonoid.subset_closure rfl

/-- For the base `gl2Base` the root `e₁ - e₂` is positive and the root `e₂ - e₁` is not. -/
theorem gl2Base_isPos : gl2Base.IsPos true ∧ ¬ gl2Base.IsPos false := by
  refine ⟨Base.isPos_of_mem_support (Finset.mem_singleton_self _), ?_⟩
  have hk : gl2.root false = gl2.root true + (-2 : ℤ) • gl2.root true := by decide
  rw [Base.isPos_iff, Base.height_add_zsmul _ hk,
    Base.height_one_of_mem_support (Finset.mem_singleton_self _)]
  decide

/-! ### `PGL₃` -/

/-- The roots `α₁, α₂, α₁ + α₂` of `PGL₃` and their negatives, in the basis `α₁, α₂` of the
root lattice. -/
def rootA2 : Fin 6 → ZSq := ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]]

/-- The coroots of `PGL₃`, as the vectors of their values on `α₁` and `α₂`. -/
def corootA2 : Fin 6 → ZSq := ![![2, -1], ![-1, 2], ![1, 1], ![-2, 1], ![1, -2], ![-1, -1]]

/-- The table of the reflections of `PGL₃`: `reflA2 i j` is the index of `s_{α_i} (α_j)`. -/
def reflA2 : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2], ![3, 2, 1, 0, 5, 4],
    ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]]

/-- The root datum of `PGL₃`, the adjoint group of type `A₂`: the characters are the root
lattice `ℤα₁ + ℤα₂`, and the cocharacters are the linear forms on it. -/
def pgl3 : RootDatum (Fin 6) ZSq (Module.Dual ℤ ZSq) where
  toLinearMap := Module.Dual.eval ℤ ZSq
  root := ⟨rootA2, by decide⟩
  coroot := ⟨fun i => dual (corootA2 i), dual_injective.comp (by decide)⟩
  root_coroot_two i := by
    change dual (corootA2 i) (rootA2 i) = 2
    revert i
    decide
  reflectionPerm i := Function.Involutive.toPerm (reflA2 i) (by
    have h : ∀ i x, reflA2 i (reflA2 i x) = x := by decide
    exact h i)
  reflectionPerm_root i j := by
    change rootA2 j - dual (corootA2 i) (rootA2 j) • rootA2 i = rootA2 (reflA2 i j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (corootA2 j) - dual (corootA2 j) (rootA2 i) • dual (corootA2 i) =
      dual (corootA2 (reflA2 i j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

/-- The roots of `pgl3` are the vectors `rootA2`. -/
theorem pgl3_root (i : Fin 6) : pgl3.root i = rootA2 i := rfl

/-- The coroots of `pgl3` are the linear forms of the vectors `corootA2`. -/
theorem pgl3_coroot (i : Fin 6) : pgl3.coroot i = dual (corootA2 i) := rfl

/-- Two vectors of `ℤ²` with a nonzero determinant are linearly independent. -/
theorem linearIndependent_of_det_ne_zero (x y : ZSq) (h : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    LinearIndependent ℤ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hs : s * (x 0 * y 1 - x 1 * y 0) = 0 := by linear_combination y 1 * h0 - y 0 * h1
  have ht : t * (x 0 * y 1 - x 1 * y 0) = 0 := by linear_combination x 0 * h1 - x 1 * h0
  exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩

instance : pgl3.IsReduced := by
  refine ⟨fun i j h => ?_⟩
  have key : ∀ i j : Fin 6, rootA2 i 0 * rootA2 j 1 - rootA2 i 1 * rootA2 j 0 ≠ 0 ∨
      rootA2 i = rootA2 j ∨ rootA2 i = -rootA2 j := by decide
  rcases key i j with hd | he
  · exact absurd (linearIndependent_of_det_ne_zero _ _ hd) h
  · exact he

/-- The base `{α₁, α₂}` of the root datum of `PGL₃`. -/
def pgl3Base : pgl3.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [pgl3_root, rootA2] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp [pgl3_coroot, corootA2, dual_apply] at h0 h1
    exact ⟨by omega, by omega⟩
  root_mem_or_neg_mem i := by
    have key (v : ZSq) (n m : ℕ) (h : v = n • rootA2 0 + m • rootA2 1) :
        v ∈ AddSubmonoid.closure (pgl3.root '' {0, 1}) := by
      have h0 : rootA2 0 ∈ AddSubmonoid.closure (pgl3.root '' {0, 1}) :=
        AddSubmonoid.subset_closure ⟨0, Set.mem_insert _ _, rfl⟩
      have h1 : rootA2 1 ∈ AddSubmonoid.closure (pgl3.root '' {0, 1}) :=
        AddSubmonoid.subset_closure ⟨1, Set.mem_insert_of_mem _ rfl, rfl⟩
      rw [h]
      exact add_mem (nsmul_mem h0 _) (nsmul_mem h1 _)
    rw [Finset.coe_insert, Finset.coe_singleton, pgl3_root]
    fin_cases i
    · exact Or.inl (key _ 1 0 (by decide))
    · exact Or.inl (key _ 0 1 (by decide))
    · exact Or.inl (key _ 1 1 (by decide))
    · exact Or.inr (key _ 1 0 (by decide))
    · exact Or.inr (key _ 0 1 (by decide))
    · exact Or.inr (key _ 1 1 (by decide))
  coroot_mem_or_neg_mem i := by
    have key (c : ZSq) (n m : ℕ) (h : c = n • corootA2 0 + m • corootA2 1) :
        dual c ∈ AddSubmonoid.closure (pgl3.coroot '' {0, 1}) := by
      have h0 : dual (corootA2 0) ∈ AddSubmonoid.closure (pgl3.coroot '' {0, 1}) :=
        AddSubmonoid.subset_closure ⟨0, Set.mem_insert _ _, rfl⟩
      have h1 : dual (corootA2 1) ∈ AddSubmonoid.closure (pgl3.coroot '' {0, 1}) :=
        AddSubmonoid.subset_closure ⟨1, Set.mem_insert_of_mem _ rfl, rfl⟩
      rw [h, map_add, map_nsmul, map_nsmul]
      exact add_mem (nsmul_mem h0 _) (nsmul_mem h1 _)
    rw [Finset.coe_insert, Finset.coe_singleton, pgl3_coroot, ← map_neg]
    fin_cases i
    · exact Or.inl (key _ 1 0 (by decide))
    · exact Or.inl (key _ 0 1 (by decide))
    · exact Or.inl (key _ 1 1 (by decide))
    · exact Or.inr (key _ 1 0 (by decide))
    · exact Or.inr (key _ 0 1 (by decide))
    · exact Or.inr (key _ 1 1 (by decide))

/-- The height of a root of `PGL₃` is the sum of its coefficients on `α₁` and `α₂`. -/
theorem height_pgl3Base (i : Fin 6) : pgl3Base.height i = rootA2 i 0 + rootA2 i 1 := by
  have hs : pgl3Base.support = {0, 1} := rfl
  rw [Base.height_eq_sum (f := ![rootA2 i 0, rootA2 i 1, 0, 0, 0, 0]) (by
    rw [hs, Finset.sum_pair (by decide), pgl3_root, pgl3_root, pgl3_root]
    revert i
    decide), hs, Finset.sum_pair (by decide)]
  rfl

/-- The positive roots of `PGL₃` are `α₁`, `α₂` and `α₁ + α₂`. -/
theorem pgl3Base_isPos (i : Fin 6) : pgl3Base.IsPos i ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  rw [Base.isPos_iff, height_pgl3Base]
  revert i
  decide

/-- For `PGL₃`, the sum of the positive roots is `2ρ = 2α₁ + 2α₂`. -/
theorem sum_isPos_pgl3 [DecidablePred pgl3Base.IsPos] :
    ∑ i with pgl3Base.IsPos i, pgl3.root i = (2 : ℤ) • ![1, 1] := by
  have hf : (Finset.univ.filter pgl3Base.IsPos) = {0, 1, 2} := by
    ext i
    rw [Finset.mem_filter, pgl3Base_isPos]
    simp
  rw [hf]
  decide

end IntegralRootDatum
