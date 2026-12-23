import Canon.Lemmas.Topology.BarEdge
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sign of a loop in the classifying space of a monoid

A point `|x, t|` of the classifying space of the group `{1, -1}` of units of `ℤ` is a step
function on the unit interval up to sign: the chain `x = (ε₁, …, εₙ)` and the point
`t = (t₀, …, tₙ)` of the simplex cut the interval into consecutive pieces of lengths `tᵢ`, and
the function has the value `ε₁ ⋯ εᵢ` on the `i`-th piece. Its primitive `u ↦ ∫₀ᵘ` is a non-zero
real function, well defined up to sign, and this gives a continuous map from the classifying
space to the quotient of the non-zero real functions on the line by the sign, whose quotient
map is a covering with two sheets. Along the loop of `-1` the primitive moves from a function
to its negative, so this loop is not null-homotopic; more generally, a continuous homomorphism
`χ` from a topological monoid to `{1, -1}` has `χ m = 1` for every `m` whose loop is freely
null-homotopic.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial unitInterval

namespace Monoid

namespace classifyingSpace

open BarSimplex

/-! ### Sums over the pieces of a partition of an interval -/

/-- Telescoping over a lower set: if the positions `a` of a lower set `D` carry the weights
`w a`, the increments of a function `h` over the consecutive pieces add up to `h` of the total
weight minus `h 0`. -/
theorem sum_lowerSet_telescope {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (w : ι → ℝ) (h : ℝ → ℝ) (D : Finset ι) (hD : IsLowerSet (D : Set ι)) :
    ∑ a ∈ D, (h (∑ b ∈ Finset.Iio a, w b + w a) - h (∑ b ∈ Finset.Iio a, w b)) =
      h (∑ a ∈ D, w a) - h 0 := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have has : a ∉ s := fun ha => lt_irrefl a (hmax a ha)
    have hs : IsLowerSet (s : Set ι) := fun x y hyx hx => by
      have hy : y ∈ insert a s := hD hyx (Finset.mem_insert_of_mem hx)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd (hmax x hx) (not_lt.2 hyx)
      · exact hy
    have hIio : Finset.Iio a = s := by
      ext b
      rw [Finset.mem_Iio]
      refine ⟨fun hb => ?_, hmax b⟩
      have hb' : b ∈ insert a s := hD hb.le (Finset.mem_insert_self a s)
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact absurd hb (lt_irrefl _)
      · exact hb'
    rw [Finset.sum_insert has, Finset.sum_insert has, ih hs, hIio, add_comm (w a)]
    ring

/-- Telescoping over a fibre of a monotone map. -/
theorem sum_fiber_telescope {k n : ℕ} (θ : Fin (k + 1) →o Fin (n + 1)) (w : Fin (k + 1) → ℝ)
    (h : ℝ → ℝ) (j : Fin (n + 1)) :
    ∑ a with θ a = j, (h (∑ b ∈ Finset.Iio a, w b + w a) - h (∑ b ∈ Finset.Iio a, w b)) =
      h (∑ a with θ a ≤ j, w a) - h (∑ a with θ a < j, w a) := by
  have hsub : (Finset.univ.filter fun a => θ a < j) ⊆ Finset.univ.filter fun a => θ a ≤ j :=
    fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a, (Finset.mem_filter.1 ha).2.le⟩
  have hsd : (Finset.univ.filter fun a => θ a ≤ j) \ (Finset.univ.filter fun a => θ a < j) =
      Finset.univ.filter fun a => θ a = j := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
  have hle : IsLowerSet ((Finset.univ.filter fun a => θ a ≤ j : Finset (Fin (k + 1))) :
      Set (Fin (k + 1))) := fun x y hyx hx =>
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (θ.monotone hyx).trans (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2⟩)
  have hlt : IsLowerSet ((Finset.univ.filter fun a => θ a < j : Finset (Fin (k + 1))) :
      Set (Fin (k + 1))) := fun x y hyx hx =>
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (θ.monotone hyx).trans_lt (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2⟩)
  rw [← hsd, Finset.sum_sdiff_eq_sub hsub, sum_lowerSet_telescope w h _ hle,
    sum_lowerSet_telescope w h _ hlt]
  ring

/-! ### The step function of a point of the classifying space of `{1, -1}` -/

/-- The total of the coordinates of a point of the simplex before the position `i`. -/
def before {n : ℕ} (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) (i : Fin (n + 1)) : ℝ :=
  ∑ l ∈ Finset.Iio i, coord t l

/-- The length of the part below `u` of the `i`-th piece of the partition of the unit interval
into consecutive pieces of the lengths `t₀, …, tₙ`. -/
def stepCoeff (u : ℝ) {n : ℕ} (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) (i : Fin (n + 1)) : ℝ :=
  min u (before t i + coord t i) - min u (before t i)

/-- For the image of a point `t` under the map of simplices of `θ`, the total of the coordinates
before the position `j` is the sum of the coordinates of `t` at the positions `a` with `θ a < j`. -/
theorem before_map {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : SimplexCategory.toTop.{0}.obj ⦋k⦌)
    (j : Fin (n + 1)) :
    before ((SimplexCategory.toTop.{0}.map θ).hom t) j =
      ∑ a with θ.toOrderHom a < j, coord t a := by
  unfold before
  simp only [coord_map]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun a => θ.toOrderHom a < j)
    (t := Finset.Iio j) (g := fun a => θ.toOrderHom a) (f := fun a => coord t a)
    (fun a ha => Finset.mem_Iio.2 (Finset.mem_filter.1 ha).2)]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ Finset.mem_Iio.1 hl, h⟩, fun h => h.2⟩

/-- The pieces of the partition of `θ_* t` are the unions of the pieces of the partition of
`t` over the fibres of `θ`. -/
theorem stepCoeff_map (u : ℝ) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (t : SimplexCategory.toTop.{0}.obj ⦋k⦌) (j : Fin (n + 1)) :
    stepCoeff u ((SimplexCategory.toTop.{0}.map θ).hom t) j =
      ∑ a with θ.toOrderHom a = j, stepCoeff u t a := by
  have h := sum_fiber_telescope θ.toOrderHom (fun a => coord t a) (fun s => min u s) j
  have hle : ∑ a with θ.toOrderHom a ≤ j, coord t a =
      ∑ a with θ.toOrderHom a < j, coord t a + ∑ a with θ.toOrderHom a = j, coord t a := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun a _ h1 h2 => absurd h2 h1.ne)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq
  unfold stepCoeff
  rw [before_map, coord_map, ← hle, ← h]
  rfl

/-- A sum against the pieces of `θ_* t` is the sum against the pieces of `t` of the function
pulled back along `θ`. -/
theorem sum_stepCoeff_map (u : ℝ) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (t : SimplexCategory.toTop.{0}.obj ⦋k⦌) (A : Fin (n + 1) → ℝ) :
    ∑ j, A j * stepCoeff u ((SimplexCategory.toTop.{0}.map θ).hom t) j =
      ∑ a, A (θ.toOrderHom a) * stepCoeff u t a := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun a => θ.toOrderHom a)
    (f := fun a => A (θ.toOrderHom a) * stepCoeff u t a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stepCoeff_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]


/-- The coordinates of a point of the simplex are nonnegative. -/
theorem coord_nonneg {n : ℕ} (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) (i : Fin (n + 1)) :
    0 ≤ coord t i :=
  (show stdSimplex ℝ (Fin (n + 1)) from t.down).2.1 i

/-- For `i < j`, the total of the coordinates before `i` plus the coordinate at `i` is at most the
total of the coordinates before `j`. -/
theorem before_add_coord_le {n : ℕ} (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) {i j : Fin (n + 1)}
    (h : i < j) : before t i + coord t i ≤ before t j := by
  have hi : i ∉ Finset.Iio i := fun hi => lt_irrefl i (Finset.mem_Iio.1 hi)
  unfold before
  rw [add_comm, ← Finset.sum_insert hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => coord_nonneg t a
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact Finset.mem_Iio.2 h
  · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 ha).trans h)

/-- Between the two ends of the `i`-th piece, only the `i`-th piece grows. -/
theorem stepCoeff_sub {n : ℕ} (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) (i j : Fin (n + 1)) :
    stepCoeff (before t i + coord t i) t j - stepCoeff (before t i) t j =
      if j = i then coord t i else 0 := by
  have hi := coord_nonneg t i
  have hj := coord_nonneg t j
  unfold stepCoeff
  rcases lt_trichotomy j i with h | rfl | h
  · have h' := before_add_coord_le t h
    rw [if_neg h.ne, min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h',
      min_eq_right (by linarith)]
    ring
  · rw [if_pos rfl, min_self, min_eq_right (by linarith), min_eq_left (by linarith), min_self]
    ring
  · have h' := before_add_coord_le t h
    rw [if_neg h.ne', min_eq_left (by linarith), min_eq_left h', min_eq_left (by linarith),
      min_eq_left (by linarith)]
    ring

/-- The sign `ε₁ ⋯ εᵢ` of the `i`-th piece for the chain `x = (ε₁, …, εₙ)`, as a real number. -/
def sgn {n : ℕ} (x : BarSimplex ℤˣ n) (i : Fin (n + 1)) : ℝ :=
  ((x.entry 0 i : ℤˣ) : ℤ)

/-- The square of the sign `sgn x i` is `1`. -/
theorem sgn_mul_self {n : ℕ} (x : BarSimplex ℤˣ n) (i : Fin (n + 1)) : sgn x i * sgn x i = 1 := by
  unfold sgn
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The sign of the piece `a` for the chain `pull θ x` is the product of the signs for `x` of the
pieces `θ 0` and `θ a`. -/
theorem sgn_pull {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex ℤˣ n) (a : Fin (k + 1)) :
    sgn (pull θ x) a = sgn x (θ.toOrderHom 0) * sgn x (θ.toOrderHom a) := by
  have h2 := entry_mul_entry x (Fin.zero_le (θ.toOrderHom 0))
    (θ.toOrderHom.monotone (Fin.zero_le a))
  unfold sgn
  rw [entry_pull, ← h2, ← Int.cast_mul, ← Units.val_mul, ← mul_assoc, Int.units_mul_self,
    one_mul]

/-- Each sign `sgn x i` is a continuous function of the chain `x`. -/
theorem continuous_sgn {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun x : BarSimplex ℤˣ n => sgn x i :=
  (continuous_of_discreteTopology (f := fun ε : ℤˣ => (((ε : ℤˣ) : ℤ) : ℝ))).comp
    (continuous_entry 0 i)

/-- The coefficient `stepCoeff u t i` is a continuous function of the point `t` of the simplex. -/
theorem continuous_stepCoeff (u : ℝ) {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun t : SimplexCategory.toTop.{0}.obj ⦋n⦌ => stepCoeff u t i :=
  have hb : Continuous fun t : SimplexCategory.toTop.{0}.obj ⦋n⦌ => before t i :=
    continuous_finsetSum _ fun l _ => continuous_coord l
  (continuous_const.min (hb.add (continuous_coord i))).sub (continuous_const.min hb)

/-- The primitive of the step function of a pair `(x, t)`: at `u`, the sum over the pieces of
the sign of the piece times the length of its part below `u`. -/
def stepFun {n : ℕ} (x : BarSimplex ℤˣ n) (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) (u : ℝ) : ℝ :=
  ∑ i, sgn x i * stepCoeff u t i

/-- The gluing rule holds for the primitive up to the sign of the first piece. -/
theorem stepFun_pull {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex ℤˣ n)
    (t : SimplexCategory.toTop.{0}.obj ⦋k⦌) (u : ℝ) :
    stepFun (pull θ x) t u =
      sgn x (θ.toOrderHom 0) * stepFun x ((SimplexCategory.toTop.{0}.map θ).hom t) u := by
  unfold stepFun
  rw [sum_stepCoeff_map u θ t (sgn x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [sgn_pull, mul_assoc]

/-- The value `stepFun x t u` is continuous in the pair `(x, t)`. -/
theorem continuous_stepFun (u : ℝ) {n : ℕ} :
    Continuous fun p : BarSimplex ℤˣ n × SimplexCategory.toTop.{0}.obj ⦋n⦌ =>
      stepFun p.1 p.2 u :=
  continuous_finsetSum _ fun i _ => ((continuous_sgn i).comp continuous_fst).mul
    ((continuous_stepCoeff u i).comp continuous_snd)

/-- The primitive grows by the signed length of the `i`-th piece between its two ends. -/
theorem stepFun_sub {n : ℕ} (x : BarSimplex ℤˣ n) (t : SimplexCategory.toTop.{0}.obj ⦋n⦌)
    (i : Fin (n + 1)) :
    stepFun x t (before t i + coord t i) - stepFun x t (before t i) = sgn x i * coord t i := by
  unfold stepFun
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, stepCoeff_sub, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The primitive of the step function of a pair is not the zero function. -/
theorem stepFun_ne_zero {n : ℕ} (x : BarSimplex ℤˣ n) (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) :
    stepFun x t ≠ 0 := fun h => by
  have h0 : ∀ i, coord t i = 0 := fun i => by
    have hs := stepFun_sub x t i
    rw [h, Pi.zero_apply, Pi.zero_apply, sub_zero] at hs
    have := congrArg (fun r => sgn x i * r) hs
    simp only [mul_zero] at this
    rw [← mul_assoc, sgn_mul_self, one_mul] at this
    exact this.symm
  have h1 := sum_coord t
  simp only [h0, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-! ### The covering with two sheets -/

/-- The non-zero real functions on the line, with the topology of pointwise convergence. -/
def StepSpace : Type :=
  {v : ℝ → ℝ // v ≠ 0}

/-- The space `StepSpace` carries the topology of pointwise convergence. -/
instance : TopologicalSpace StepSpace :=
  instTopologicalSpaceSubtype

/-- The group `{1, -1}` acts on the non-zero functions by the sign. -/
instance : MulAction ℤˣ StepSpace where
  smul ε v := ⟨fun u => ((ε : ℤ) : ℝ) * v.1 u, fun h => v.2 (funext fun u =>
    (mul_eq_zero.1 (congrFun h u)).resolve_left (Int.cast_ne_zero.2 ε.ne_zero))⟩
  one_smul v := Subtype.ext (funext fun u => by
    show (((1 : ℤˣ) : ℤ) : ℝ) * v.1 u = v.1 u
    rw [Units.val_one, Int.cast_one, one_mul])
  mul_smul ε ε' v := Subtype.ext (funext fun u => by
    show (((ε * ε' : ℤˣ) : ℤ) : ℝ) * v.1 u = ((ε : ℤ) : ℝ) * (((ε' : ℤ) : ℝ) * v.1 u)
    rw [Units.val_mul, Int.cast_mul, mul_assoc])

/-- Evaluation at a point `u` is continuous on `StepSpace`. -/
theorem StepSpace.continuous_apply (u : ℝ) : Continuous fun v : StepSpace => v.1 u :=
  (_root_.continuous_apply u).comp continuous_subtype_val

/-- The quotient of the non-zero real functions on the line by the sign. -/
abbrev StepQuot : Type :=
  MulAction.orbitRel.Quotient ℤˣ StepSpace

/-- The quotient map from the non-zero functions to the functions up to sign is a covering. -/
theorem isCoveringMap_stepQuot :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ StepSpace)) := by
  suffices h : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ StepSpace)) ℤˣ from
    h.isCoveringMap
  refine
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := fun ε => Continuous.subtype_mk (continuous_pi fun u =>
        continuous_const.mul (StepSpace.continuous_apply u)) _
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun v => ?_ }
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 v.2
  refine ⟨Set.ofPred fun w : StepSpace => 0 < w.1 u₀ * v.1 u₀, (isOpen_lt continuous_const
    ((StepSpace.continuous_apply u₀).mul continuous_const)).mem_nhds
    (mul_self_pos.2 hu₀), fun ε hε => ?_⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := hε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · have h1 : 0 < w.1 u₀ * v.1 u₀ := hw
    have h2 : 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * w.1 u₀ * v.1 u₀ := hw'
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
    linarith

/-- Lifts of a free homotopy of loops to a constant loop are closed: if `K (s, -)` is a loop
for every `s`, the loop `K (1, -)` is constant and `Γ` lifts the loop `K (0, -)` through a
covering map, then `Γ` is a loop. -/
theorem _root_.IsCoveringMap.apply_zero_eq_apply_one_of_homotopy_const {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (K : C(I × I, X)) (hK : ∀ s, K (s, 0) = K (s, 1)) (h1 : ∀ r, K (1, r) = K (1, 0))
    (Γ : C(I, E)) (hΓ : ∀ r, K (0, r) = p (Γ r)) : Γ 0 = Γ 1 := by
  have hL : ∀ q, p (hp.liftHomotopy K Γ hΓ q) = K q :=
    fun q => congrFun (hp.liftHomotopy_lifts K Γ hΓ) q
  have hc := (hp.liftHomotopy K Γ hΓ).continuous
  have e1 : (fun r : I => hp.liftHomotopy K Γ hΓ (1, r)) = fun _ => hp.liftHomotopy K Γ hΓ (1, 0) :=
    hp.eq_of_comp_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
      (funext fun r => by
        show p (hp.liftHomotopy K Γ hΓ (1, r)) = p (hp.liftHomotopy K Γ hΓ (1, 0))
        rw [hL, hL, h1]) 0 rfl
  have e2 : (fun s : I => hp.liftHomotopy K Γ hΓ (s, 0)) = fun s => hp.liftHomotopy K Γ hΓ (s, 1) :=
    hp.eq_of_comp_eq (hc.comp (continuous_id.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))
      (funext fun s => by
        show p (hp.liftHomotopy K Γ hΓ (s, 0)) = p (hp.liftHomotopy K Γ hΓ (s, 1))
        rw [hL, hL, hK]) 1 (congrFun e1 1).symm
  have h := congrFun e2 0
  simp only [hp.liftHomotopy_zero K Γ hΓ] at h
  exact h


/-! ### The map from the classifying space of `{1, -1}` to the functions up to sign -/

/-- The primitive of the step function of a pair, as a non-zero function. -/
def stepPoint {n : ℕ} (x : BarSimplex ℤˣ n) (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) :
    StepSpace :=
  ⟨stepFun x t, stepFun_ne_zero x t⟩

/-- The point `stepPoint x t` of `StepSpace` is continuous in the pair `(x, t)`. -/
theorem continuous_stepPoint {n : ℕ} :
    Continuous fun p : BarSimplex ℤˣ n × SimplexCategory.toTop.{0}.obj ⦋n⦌ =>
      stepPoint p.1 p.2 :=
  Continuous.subtype_mk (continuous_pi fun u => continuous_stepFun u) _

/-- The primitive up to sign on the pairs `(x, t)` of one dimension. -/
def stepHom (n : SimplexCategory) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar ℤˣ)).obj (op n)).obj n ⟶
      TopCat.of StepQuot :=
  TopCat.ofHom ⟨fun p => Quotient.mk _ (stepPoint (n := n.len) p.1 p.2),
    continuous_quotient_mk'.comp continuous_stepPoint⟩

/-- The maps `stepHom` are compatible with the maps of the coend that defines the realisation of the
bar construction of `ℤˣ`. -/
theorem stepHom_condition ⦃i j : SimplexCategory⦄ (g : i ⟶ j) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar ℤˣ)).map g.op).app i ≫
        stepHom i =
      (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar ℤˣ)).obj (op j)).map g ≫
        stepHom j := by
  ext ⟨x, t⟩
  exact Quotient.sound ⟨BarSimplex.entry (n := j.len) x 0 (g.toOrderHom 0),
    Subtype.ext (funext fun u => (stepFun_pull (k := i.len) (n := j.len) g x t u).symm)⟩

/-- The continuous map from the classifying space of `{1, -1}` to the non-zero real functions
up to sign: `|x, t|` goes to the primitive of the step function of `(x, t)`. -/
def stepClass : C(classifyingSpace ℤˣ, StepQuot) :=
  (coend.desc stepHom stepHom_condition).hom

/-- The map `stepClass` sends the point `cell x t` to the class of `stepPoint x t`. -/
theorem stepClass_cell {n : ℕ} (x : BarSimplex ℤˣ n) (t : SimplexCategory.toTop.{0}.obj ⦋n⦌) :
    stepClass (cell x t) = Quotient.mk _ (stepPoint x t) :=
  congrArg (fun ψ => ψ.hom ((x, t) : _ × _)) (coend.ι_desc stepHom stepHom_condition ⦋n⦌)

/-- The primitive along the edge of `ε`: `+1` on the piece `[0, 1 - r]` and `ε` on the rest. -/
theorem stepFun_single (ε : ℤˣ) (r : I) (u : ℝ) :
    stepFun (single ε) (edgePoint r) u =
      (min u (1 - r) - min u 0) + ((ε : ℤ) : ℝ) * (min u 1 - min u (1 - r)) := by
  have hb0 : before (edgePoint r) 0 = 0 := by
    unfold before
    rw [show Finset.Iio (0 : Fin 2) = ∅ from by decide, Finset.sum_empty]
  have hb1 : before (edgePoint r) 1 = 1 - r := by
    unfold before
    rw [show Finset.Iio (1 : Fin 2) = {0} from by decide, Finset.sum_singleton]
    rfl
  have hs0 : sgn (single ε) 0 = 1 := by
    unfold sgn
    rw [entry_self, Units.val_one, Int.cast_one]
  have hs1 : sgn (single ε) 1 = ((ε : ℤ) : ℝ) := rfl
  unfold stepFun
  rw [Fin.sum_univ_two, hs0, hs1]
  unfold stepCoeff
  rw [hb0, hb1, coord_edgePoint_zero, coord_edgePoint_one, zero_add, one_mul, sub_add_cancel]

/-- The lift of the loop of `ε` to the non-zero functions. -/
def edgeLift (ε : ℤˣ) : C(I, StepSpace) where
  toFun r := stepPoint (single ε) (edgePoint r)
  continuous_toFun :=
    Continuous.comp
      (f := fun r : I => ((single ε, edgePoint r) :
        BarSimplex ℤˣ 1 × SimplexCategory.toTop.{0}.obj ⦋1⦌))
      (continuous_stepPoint (n := 1)) (Continuous.prodMk continuous_const continuous_edgePoint)

/-- The map `stepClass` sends the point of the loop of `ε` at the time `r` to the class of the lift
`edgeLift ε r`. -/
theorem stepClass_edge (ε : ℤˣ) (r : I) :
    stepClass (edge ε r) = Quotient.mk _ (edgeLift ε r) :=
  stepClass_cell _ _

/-- The lift of the loop of `ε` is closed only for `ε = 1`. -/
theorem eq_one_of_edgeLift (ε : ℤˣ) (h : edgeLift ε 0 = edgeLift ε 1) : ε = 1 := by
  have h1 : stepFun (single ε) (edgePoint 0) 1 = stepFun (single ε) (edgePoint 1) 1 :=
    congrFun (congrArg Subtype.val h) 1
  rw [stepFun_single, stepFun_single] at h1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · norm_num at h1

/-- A continuous homomorphism `χ` from a topological monoid to `{1, -1}` has the value `1` on
every element `m` whose loop in the classifying space is freely null-homotopic: if `K (s, -)`
is a loop for every `s`, the loop `K (0, -)` is the loop of `m` and the loop `K (1, -)` is
constant, then `χ m = 1`. -/
theorem sign_eq_one_of_homotopy_const {M : Type} [Monoid M] [TopologicalSpace M] (χ : M →* ℤˣ)
    (hχ : Continuous χ) (m : M) (K : C(I × I, classifyingSpace M))
    (h0 : ∀ r, K (0, r) = edge m r) (hK : ∀ s, K (s, 0) = K (s, 1))
    (h1 : ∀ r, K (1, r) = K (1, 0)) : χ m = 1 := by
  refine eq_one_of_edgeLift _ (isCoveringMap_stepQuot.apply_zero_eq_apply_one_of_homotopy_const
    (stepClass.comp ((classifyingSpaceMap χ hχ).hom.comp K)) (fun s => ?_) (fun r => ?_)
    (edgeLift (χ m)) fun r => ?_)
  · exact congrArg (fun q => stepClass ((classifyingSpaceMap χ hχ).hom q)) (hK s)
  · exact congrArg (fun q => stepClass ((classifyingSpaceMap χ hχ).hom q)) (h1 r)
  · show stepClass ((classifyingSpaceMap χ hχ).hom (K (0, r))) = _
    rw [h0, classifyingSpaceMap_edge, stepClass_edge]

/-- A continuous homomorphism to `{1, -1}` has the value `1` on every element whose loop in
the classifying space is null-homotopic. -/
theorem sign_eq_one_of_edge_homotopic_refl {M : Type} [Monoid M] [TopologicalSpace M]
    (χ : M →* ℤˣ) (hχ : Continuous χ) (m : M) (h : (edge m).Homotopic (Path.refl base)) :
    χ m = 1 := by
  obtain ⟨F⟩ := h
  refine sign_eq_one_of_homotopy_const χ hχ m F.toContinuousMap (fun r => F.apply_zero r)
    (fun s => (F.source s).trans (F.target s).symm) fun r => ?_
  exact (F.apply_one r).trans (F.apply_one 0).symm

/-- A map of classifying spaces that sends the loop of `n` to the loop of an element `m` on
which a continuous homomorphism to `{1, -1}` has the value `-1` is not homotopic to a constant
map. -/
theorem not_homotopic_const_of_sign {N M : Type} [Monoid N] [Monoid M] [TopologicalSpace N]
    [TopologicalSpace M] (χ : M →* ℤˣ) (hχ : Continuous χ)
    (a : C(classifyingSpace N, classifyingSpace M)) (n : N) (m : M)
    (ha : ∀ r, a (edge n r) = edge m r) (hm : χ m = -1) (c : classifyingSpace M) :
    ¬ ContinuousMap.Homotopic a (ContinuousMap.const _ c) := by
  rintro ⟨H⟩
  have h := sign_eq_one_of_homotopy_const χ hχ m
    (H.toContinuousMap.comp (ContinuousMap.fst.prodMk
      ((edge n).toContinuousMap.comp ContinuousMap.snd)))
    (fun r => (H.apply_zero _).trans (ha r))
    (fun s => by
      show H (s, edge n 0) = H (s, edge n 1)
      rw [(edge n).source, (edge n).target])
    (fun r => by
      show H (1, edge n r) = H (1, edge n 0)
      rw [H.apply_one, H.apply_one]
      rfl)
  rw [hm] at h
  exact absurd h (by decide)

end classifyingSpace

end Monoid

end
