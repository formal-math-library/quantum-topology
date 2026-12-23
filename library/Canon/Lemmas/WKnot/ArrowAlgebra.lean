import Canon.WKnot.ArrowAlgebra
import Mathlib.Algebra.Algebra.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# The graded algebra of arrow diagrams and its completion

The juxtaposition product of the space of arrow diagrams on diagrams, the homogeneous parts
of an element, the compatibility of the product with the grading, and the laws of the
product of the graded completion, obtained by reading an element of the completion as a
formal power series with coefficients in the space of arrow diagrams, and the continuity of
the operations of the graded completion.
-/

namespace WKnot

namespace ArrowSpace

open ArrowDiagram

/-- The space of arrow diagrams is a ring under the juxtaposition product, with the class of
the empty diagram as unit. -/
noncomputable instance : Ring ArrowSpace where
  __ := (inferInstance : AddCommGroup ArrowSpace)
  mul x y := mul x y
  one := of ⟨[], by decide⟩
  left_distrib x := map_add (mul x)
  right_distrib := mul.map_add₂
  zero_mul := mul.map_zero₂
  mul_zero x := map_zero (mul x)
  mul_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact congrArg Submodule.Quotient.mk (freeMul_assoc x y z)
  one_mul := by
    rintro ⟨x⟩
    exact congrArg Submodule.Quotient.mk (single_nil_freeMul _ x)
  mul_one := by
    rintro ⟨x⟩
    exact congrArg Submodule.Quotient.mk (freeMul_single_nil _ x)

noncomputable instance : Algebra ℚ ArrowSpace :=
  Algebra.ofModule (fun c x y => mul.map_smul₂ c x y) fun c x y => map_smul (mul x) c y

theorem proj_mul_proj (x y : ArrowDiagram →₀ ℚ) : proj x * proj y = proj (freeMul x y) :=
  rfl

/-- The product of the classes of two diagrams is the class of their juxtaposition. -/
theorem of_mul_of (D E : ArrowDiagram) : of D * of E = of (D.juxtapose E) := by
  have h := proj_mul_proj (Finsupp.single D 1) (Finsupp.single E 1)
  rwa [freeMul_single_single, proj_single, proj_single, proj_single, mul_one, one_smul,
    one_smul, one_smul] at h

theorem mul_apply (x y : ArrowSpace) : mul x y = x * y :=
  rfl

theorem one_eq_of (h : IsArrowWord []) : (1 : ArrowSpace) = of ⟨[], h⟩ :=
  rfl

/-- A property of the elements of the space of arrow diagrams that holds for the classes of
the diagrams and is kept by sums and scalar multiples holds for all elements. -/
theorem induction_on {P : ArrowSpace → Prop} (x : ArrowSpace) (of : ∀ D, P (of D))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : ℚ) x, P x → P (c • x)) :
    P x := by
  have hx : x ∈ Submodule.span ℚ (Set.range ArrowSpace.of) := by
    rw [span_range_of]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨D, rfl⟩ := hx; exact of D
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

/-- The augmentation is multiplicative. -/
theorem augmentation_mul (x y : ArrowSpace) :
    augmentation (x * y) = augmentation x * augmentation y := by
  induction x using induction_on with
  | of D =>
    induction y using induction_on with
    | of E => rw [of_mul_of, augmentation_of, augmentation_of, augmentation_of, mul_one]
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y hy => rw [mul_smul_comm, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  | zero => simp
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | smul c x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
      mul_assoc]

theorem augmentation_one : augmentation (1 : ArrowSpace) = 1 :=
  augmentation_of _

/-- The homogeneous part of degree `m` of the class of a diagram. -/
theorem coe_component_of (m : ℕ) (D : ArrowDiagram) :
    ((component m (of D) : degreePart m) : ArrowSpace) = if D.degree = m then of D else 0 := by
  have h := coe_freeComponent_single m D 1
  rw [one_smul] at h
  exact h

/-- An element of degree `m` is its own homogeneous part of degree `m`. -/
theorem coe_component_of_mem {m : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart m) :
    ((component m x : degreePart m) : ArrowSpace) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [coe_component_of, if_pos hD]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Submodule.coe_add, hx, hy]
  | smul c x _ hx => rw [map_smul, Submodule.coe_smul, hx]

theorem component_coe {m : ℕ} (x : degreePart m) : component m (x : ArrowSpace) = x :=
  Subtype.ext (coe_component_of_mem x.2)

/-- The homogeneous part of degree `m` of an element of another degree vanishes. -/
theorem component_eq_zero_of_mem {m n : ℕ} (h : n ≠ m) {x : ArrowSpace}
    (hx : x ∈ degreePart n) : component m x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    apply Subtype.ext
    rw [coe_component_of, if_neg (by omega)]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The product of elements of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_degreePart {i j : ℕ} {x y : ArrowSpace} (hx : x ∈ degreePart i)
    (hy : y ∈ degreePart j) : x * y ∈ degreePart (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      rw [of_mul_of, ← hD, ← hE, ← degree_juxtapose]
      exact of_mem_degreePart _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem one_mem_degreePart : (1 : ArrowSpace) ∈ degreePart 0 :=
  of_mem_degreePart ⟨[], by decide⟩

/-- The homogeneous parts of an element vanish in all large degrees. -/
theorem exists_component_eq_zero (x : ArrowSpace) : ∃ N, ∀ m, N ≤ m → component m x = 0 := by
  induction x using induction_on with
  | of D =>
    refine ⟨D.degree + 1, fun m hm => ?_⟩
    apply Subtype.ext
    rw [coe_component_of, if_neg (by omega)]
    rfl
  | zero => exact ⟨0, fun m _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun m hm => ?_⟩
    rw [map_add, hN m (le_trans (le_max_left _ _) hm), hN' m (le_trans (le_max_right _ _) hm),
      add_zero]
  | smul c x hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun m hm => by rw [map_smul, hN m hm, smul_zero]⟩

theorem exists_sum_component (x : ArrowSpace) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      ∑ m ∈ Finset.range N, ((component m x : degreePart m) : ArrowSpace) = x := by
  induction x using induction_on with
  | of D =>
    refine ⟨D.degree + 1, fun N hN => ?_⟩
    simp only [coe_component_of]
    rw [Finset.sum_ite_eq (Finset.range N) D.degree fun _ => of D,
      if_pos (Finset.mem_range.2 (by omega))]
  | zero => exact ⟨0, fun N _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib]
    rw [h₁ N (le_trans (le_max_left _ _) hN), h₂ N (le_trans (le_max_right _ _) hN)]
  | smul c x hx =>
    obtain ⟨N₁, h₁⟩ := hx
    refine ⟨N₁, fun N hN => ?_⟩
    simp only [map_smul, Submodule.coe_smul, ← Finset.smul_sum]
    rw [h₁ N hN]

/-- Every element is the sum of its homogeneous parts. -/
theorem sum_component (x : ArrowSpace) {N : ℕ} (hN : ∀ m, N ≤ m → component m x = 0) :
    ∑ m ∈ Finset.range N, ((component m x : degreePart m) : ArrowSpace) = x := by
  obtain ⟨N₀, h₀⟩ := exists_sum_component x
  refine (Finset.sum_subset (fun m hm => ?_) fun m _ hm => ?_).trans
    (h₀ (max N N₀) (le_max_right _ _))
  · exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hm) (le_max_left _ _))
  · rw [hN m (not_lt.1 fun h => hm (Finset.mem_range.2 h))]
    rfl

/-- An element all of whose homogeneous parts vanish is zero. -/
theorem eq_zero_of_component_eq_zero {x : ArrowSpace} (h : ∀ m, component m x = 0) : x = 0 := by
  have h0 := sum_component x (N := 0) fun m _ => h m
  rw [← h0]
  rfl

namespace Completion

/-- An element of the graded completion read as a formal power series with coefficients in
the space of arrow diagrams: the coefficient of index `m` is the term of degree `m`. -/
noncomputable def toPowerSeries (a : Completion) : PowerSeries ArrowSpace :=
  PowerSeries.mk fun m => (a m : ArrowSpace)

@[simp]
theorem coeff_toPowerSeries (a : Completion) (m : ℕ) :
    PowerSeries.coeff m (toPowerSeries a) = (a m : ArrowSpace) :=
  PowerSeries.coeff_mk _ _

theorem toPowerSeries_injective : Function.Injective toPowerSeries := by
  intro a b h
  funext m
  apply Subtype.ext
  rw [← coeff_toPowerSeries, ← coeff_toPowerSeries, h]

theorem toPowerSeries_add (a b : Completion) :
    toPowerSeries (a + b) = toPowerSeries a + toPowerSeries b := by
  ext m
  simp only [coeff_toPowerSeries, map_add]
  rfl

theorem toPowerSeries_zero : toPowerSeries 0 = 0 := by
  ext m
  simp only [coeff_toPowerSeries, map_zero]
  rfl

theorem toPowerSeries_smul (c : ℚ) (a : Completion) :
    toPowerSeries (c • a) = c • toPowerSeries a := by
  ext m
  rw [PowerSeries.coeff_smul, coeff_toPowerSeries, coeff_toPowerSeries]
  rfl

theorem coe_mul_apply (a b : Completion) (m : ℕ) :
    ((mul a b m : degreePart m) : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m, (a p.1 : ArrowSpace) * (b p.2 : ArrowSpace) := by
  unfold mul
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := mul_mem_degreePart (a p.1).2 (b p.2).2
  rw [Finset.mem_antidiagonal.1 hp] at h
  exact coe_component_of_mem h

theorem toPowerSeries_mul (a b : Completion) :
    toPowerSeries (mul a b) = toPowerSeries a * toPowerSeries b := by
  ext m
  rw [coeff_toPowerSeries, coe_mul_apply, PowerSeries.coeff_mul]
  simp only [coeff_toPowerSeries]

theorem coe_of_apply_of_mem {n : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart n) (m : ℕ) :
    ((of x m : degreePart m) : ArrowSpace) = if m = n then x else 0 := by
  unfold of
  split_ifs with h
  · subst h
    exact coe_component_of_mem hx
  · rw [component_eq_zero_of_mem (fun e => h e.symm) hx]
    rfl

theorem toPowerSeries_of_one : toPowerSeries (of 1) = 1 := by
  ext m
  rw [coeff_toPowerSeries, coe_of_apply_of_mem one_mem_degreePart, PowerSeries.coeff_one]

protected theorem mul_assoc (a b c : Completion) : mul (mul a b) c = mul a (mul b c) :=
  toPowerSeries_injective (by simp only [toPowerSeries_mul, mul_assoc])

protected theorem one_mul (a : Completion) : mul (of 1) a = a :=
  toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_of_one, one_mul])

protected theorem mul_one (a : Completion) : mul a (of 1) = a :=
  toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_of_one, mul_one])

protected theorem mul_add (a b c : Completion) : mul a (b + c) = mul a b + mul a c :=
  toPowerSeries_injective (by simp only [toPowerSeries_mul, toPowerSeries_add, mul_add])

protected theorem add_mul (a b c : Completion) : mul (a + b) c = mul a c + mul b c :=
  toPowerSeries_injective (by simp only [toPowerSeries_mul, toPowerSeries_add, add_mul])

protected theorem zero_mul (a : Completion) : mul 0 a = 0 :=
  toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_zero, zero_mul])

protected theorem mul_zero (a : Completion) : mul a 0 = 0 :=
  toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_zero, mul_zero])

protected theorem smul_mul (c : ℚ) (a b : Completion) : mul (c • a) b = c • mul a b :=
  toPowerSeries_injective (by
    simp only [toPowerSeries_mul, toPowerSeries_smul, smul_mul_assoc])

protected theorem mul_smul (c : ℚ) (a b : Completion) : mul a (c • b) = c • mul a b :=
  toPowerSeries_injective (by
    simp only [toPowerSeries_mul, toPowerSeries_smul, mul_smul_comm])

/-! ### The inclusion of the space of arrow diagrams -/

theorem of_zero : of 0 = 0 :=
  funext fun m => map_zero (component m)

theorem of_add (x y : ArrowSpace) : of (x + y) = of x + of y :=
  funext fun m => map_add (component m) x y

theorem of_sub (x y : ArrowSpace) : of (x - y) = of x - of y :=
  funext fun m => map_sub (component m) x y

theorem of_neg (x : ArrowSpace) : of (-x) = -of x :=
  funext fun m => map_neg (component m) x

theorem of_smul (c : ℚ) (x : ArrowSpace) : of (c • x) = c • of x :=
  funext fun m => map_smul (component m) c x

theorem of_sum {ι : Type*} (s : Finset ι) (f : ι → ArrowSpace) :
    of (∑ i ∈ s, f i) = ∑ i ∈ s, of (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [of_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, of_add, ih]

/-- The inclusion of the space of arrow diagrams into its graded completion is injective. -/
theorem of_injective : Function.Injective of := by
  intro x y h
  rw [← sub_eq_zero]
  refine eq_zero_of_component_eq_zero fun m => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun h m

/-- The inclusion of the space of arrow diagrams into its graded completion is
multiplicative. -/
theorem of_mul (x y : ArrowSpace) : of (x * y) = mul (of x) (of y) := by
  induction x using induction_on with
  | of D =>
    induction y using induction_on with
    | of E =>
      refine funext fun m => Subtype.ext ?_
      rw [coe_mul_apply, of_mul_of]
      have hD := of_mem_degreePart D
      have hE := of_mem_degreePart E
      simp only [coe_of_apply_of_mem hD, coe_of_apply_of_mem hE,
        coe_of_apply_of_mem (of_mem_degreePart (D.juxtapose E)), degree_juxtapose]
      by_cases hm : m = D.degree + E.degree
      · rw [if_pos hm, Finset.sum_eq_single (D.degree, E.degree)]
        · rw [if_pos rfl, if_pos rfl, of_mul_of]
        · intro p _ hp
          by_cases h1 : p.1 = D.degree
          · rw [if_pos h1, if_neg, mul_zero]
            exact fun h2 => hp (Prod.ext h1 h2)
          · rw [if_neg h1, zero_mul]
        · intro hp
          exact absurd (Finset.mem_antidiagonal.2 hm.symm) hp
      · rw [if_neg hm]
        refine (Finset.sum_eq_zero fun p hp => ?_).symm
        by_cases h1 : p.1 = D.degree
        · rw [if_pos h1, if_neg, mul_zero]
          intro h2
          exact hm (by rw [← Finset.mem_antidiagonal.1 hp, h1, h2])
        · rw [if_neg h1, zero_mul]
    | zero => rw [mul_zero, of_zero, Completion.mul_zero]
    | add y z hy hz => rw [mul_add, of_add, of_add, Completion.mul_add, hy, hz]
    | smul c y hy => rw [mul_smul_comm, of_smul, of_smul, Completion.mul_smul, hy]
  | zero => rw [zero_mul, of_zero, Completion.zero_mul]
  | add x z hx hz => rw [add_mul, of_add, of_add, Completion.add_mul, hx, hz]
  | smul c x hx => rw [smul_mul_assoc, of_smul, of_smul, Completion.smul_mul, hx]

/-! ### The topology of the graded completion -/

/-- The term of degree `m` is a locally constant function on the graded completion. -/
theorem isLocallyConstant_apply (m : ℕ) : IsLocallyConstant fun a : Completion => a m := by
  let _ : ∀ m, TopologicalSpace (degreePart m) := fun _ => ⊥
  have : ∀ m, DiscreteTopology (degreePart m) := fun _ => ⟨rfl⟩
  have h : Continuous fun a : (m : ℕ) → degreePart m => a m := continuous_apply m
  exact (IsLocallyConstant.iff_continuous _).2 h

/-- A map into the graded completion is continuous as soon as its terms in each degree are
locally constant. -/
theorem continuous_of_isLocallyConstant {X : Type*} [TopologicalSpace X] {f : X → Completion}
    (h : ∀ m, IsLocallyConstant fun x => f x m) : Continuous f := by
  let _ : ∀ m, TopologicalSpace (degreePart m) := fun _ => ⊥
  exact continuous_pi fun m => (h m).continuous

/-- The elements of the graded completion that agree with a given one in all degrees below
`N` form an open set. -/
theorem isOpen_setOf_eq (a₀ : Completion) (N : ℕ) :
    IsOpen {a : Completion | ∀ i < N, a i = a₀ i} := by
  have e : {a : Completion | ∀ i < N, a i = a₀ i} =
      ⋂ i ∈ Finset.range N, (fun a : Completion => a i) ⁻¹' {a₀ i} := by
    ext a
    simp
  rw [e]
  exact isOpen_biInter_finset fun i _ => (isLocallyConstant_apply i).isOpen_fiber _

theorem continuous_add : Continuous fun p : Completion × Completion => p.1 + p.2 :=
  continuous_of_isLocallyConstant fun m =>
    ((isLocallyConstant_apply m).comp_continuous continuous_fst).add
      ((isLocallyConstant_apply m).comp_continuous continuous_snd)

theorem continuous_neg : Continuous fun a : Completion => -a :=
  continuous_of_isLocallyConstant fun m => (isLocallyConstant_apply m).neg

theorem continuous_mul : Continuous fun p : Completion × Completion => mul p.1 p.2 := by
  refine continuous_of_isLocallyConstant fun m => ?_
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨a₀, b₀⟩
  refine ⟨{a | ∀ i < m + 1, a i = a₀ i} ×ˢ {b | ∀ i < m + 1, b i = b₀ i},
    (isOpen_setOf_eq a₀ _).prod (isOpen_setOf_eq b₀ _), ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.1 hp
  rw [ha p.1 (by omega), hb p.2 (by omega)]

instance : T2Space Completion := by
  let _ : ∀ m, TopologicalSpace (degreePart m) := fun _ => ⊥
  have : ∀ m, DiscreteTopology (degreePart m) := fun _ => ⟨rfl⟩
  exact (inferInstance : T2Space ((m : ℕ) → degreePart m))

/-- A family of elements of the graded completion whose terms in each degree vanish for all
but finitely many indices has a sum, which is computed degree by degree. -/
theorem hasSum_of_forall_finset {ι : Type*} {f : ι → Completion} {s : Completion}
    (h : ∀ m, ∃ t : Finset ι, (∀ i ∉ t, f i m = 0) ∧ ∑ i ∈ t, f i m = s m) : HasSum f s := by
  let _ : ∀ m, TopologicalSpace (degreePart m) := fun _ => ⊥
  refine Pi.hasSum.2 fun m => ?_
  obtain ⟨t, ht, hs⟩ := h m
  rw [← hs]
  exact hasSum_sum_of_ne_finset_zero ht

end Completion

end ArrowSpace

end WKnot
