/-
Linear maps of graded completions given on the homogeneous elements.
-/
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Linear maps of graded completions given on the homogeneous elements

A continuous linear map of graded completions is determined by its values on the homogeneous
elements, and a map that multiplies the first term of each series by a unit is bijective.
-/

noncomputable section

namespace GradedCompletion

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

theorem component_sub' (N : ℕ) (x y : GradedCompletion 𝒜) :
    component 𝒜 N (x - y) = component 𝒜 N x - component 𝒜 N y :=
  LinearMap.map_sub _ x y

/-- A series without its terms of degree below `M`. -/
theorem sub_sum_mem_degreeGE (x : GradedCompletion 𝒜) (M : ℕ) :
    x - ∑ d ∈ Finset.range M, ofHomogeneous 𝒜 d ⟨component 𝒜 d x, component_mem d x⟩ ∈
      degreeGE 𝒜 M := by
  refine mem_degreeGE.mpr fun e he => ?_
  rw [component_sub', map_sum, Finset.sum_eq_single e (fun d _ hd => by
      rw [component_ofHomogeneous, if_neg hd.symm])
    (fun h => absurd (Finset.mem_range.mpr he) h), component_ofHomogeneous_self, sub_self]

/-- **A continuous linear map is determined by the homogeneous elements.** -/
theorem linearMap_ext {Φ Φ' : GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ}
    (hΦ : ∀ N, ∃ M, ∀ x ∈ degreeGE 𝒜 M, Φ x ∈ degreeGE ℬ N)
    (hΦ' : ∀ N, ∃ M, ∀ x ∈ degreeGE 𝒜 M, Φ' x ∈ degreeGE ℬ N)
    (h : ∀ d a, Φ (ofHomogeneous 𝒜 d a) = Φ' (ofHomogeneous 𝒜 d a)) : Φ = Φ' := by
  refine LinearMap.ext fun x => ext fun N => ?_
  obtain ⟨M, hM⟩ := hΦ (N + 1)
  obtain ⟨M', hM'⟩ := hΦ' (N + 1)
  have hx := sub_sum_mem_degreeGE x (max M M')
  have e1 := mem_degreeGE.mp (hM _ (degreeGE_antitone 𝒜 (le_max_left M M') hx)) N N.lt_succ_self
  have e2 := mem_degreeGE.mp (hM' _ (degreeGE_antitone 𝒜 (le_max_right M M') hx)) N N.lt_succ_self
  rw [map_sub, component_sub', sub_eq_zero] at e1 e2
  rw [e1, e2]
  simp only [map_sum, h]

/-- The linear map of graded completions with the parts `T N` of its values on homogeneous elements,
all of degree at least that of the element. -/
def ofParts (T : ∀ N, A →ₗ[R] ℬ N) : GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ where
  toFun x := mk ℬ fun N => ∑ d ∈ Finset.range (N + 1), T N (component 𝒜 d x)
  map_add' x y := ext fun N => by
    simp only [map_add, component_mk, Finset.sum_add_distrib, Submodule.coe_add]
  map_smul' r x := ext fun N => by
    simp only [map_smul, component_mk, ← Finset.smul_sum, Submodule.coe_smul, RingHom.id_apply]

theorem component_ofParts (T : ∀ N, A →ₗ[R] ℬ N) (N : ℕ) (x : GradedCompletion 𝒜) :
    component ℬ N (ofParts T x) = ∑ d ∈ Finset.range (N + 1), (T N (component 𝒜 d x) : B) := by
  refine (component_mk _ N).trans ?_
  exact map_sum (ℬ N).subtype _ _

/-- Such a map keeps the filtration. -/
theorem ofParts_mem_degreeGE (T : ∀ N, A →ₗ[R] ℬ N) {N : ℕ} {x : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 N) : ofParts T x ∈ degreeGE ℬ N := by
  refine mem_degreeGE.mpr fun e he => ?_
  rw [component_ofParts]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [mem_degreeGE.mp hx d (by rw [Finset.mem_range] at hd; omega), map_zero]
  rfl

/-- The first term of the image of a series. -/
theorem component_ofParts_of_mem_degreeGE (T : ∀ N, A →ₗ[R] ℬ N) {N : ℕ} {x : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 N) : component ℬ N (ofParts T x) = T N (component 𝒜 N x) := by
  rw [component_ofParts, Finset.sum_eq_single N (fun d hd hne => ?_)
    fun h => absurd (Finset.mem_range.mpr N.lt_succ_self) h]
  rw [mem_degreeGE.mp hx d (by rw [Finset.mem_range] at hd; omega), map_zero]
  rfl

/-- The parts of the image of a homogeneous element. -/
theorem component_ofParts_ofHomogeneous (T : ∀ N, A →ₗ[R] ℬ N) {d : ℕ} (a : 𝒜 d)
    (hT : ∀ N < d, T N a = 0) (N : ℕ) :
    component ℬ N (ofParts T (ofHomogeneous 𝒜 d a)) = T N a := by
  rw [component_ofParts]
  by_cases hN : d ≤ N
  · rw [Finset.sum_eq_single d (fun e _ he => by
        rw [component_ofHomogeneous, if_neg he, map_zero]; rfl)
      fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hN)) h,
      component_ofHomogeneous_self]
  · rw [hT N (not_le.mp hN)]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [component_ofHomogeneous, if_neg (by rw [Finset.mem_range] at he; omega), map_zero]
    rfl

/-- The sum over a triangle of terms that vanish outside a rectangle. -/
theorem sum_range_antidiagonal {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : ℕ → ℕ → M)
    (ha : ∀ i j, a < i → F i j = 0) (hb : ∀ i j, b < j → F i j = 0) :
    ∑ d ∈ Finset.range (a + b + 1), ∑ y ∈ Finset.antidiagonal d, F y.1 y.2 =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), F i j := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (a + b + 1)) (g := fun y : ℕ × ℕ => y.1 + y.2) fun y hy => by
      simp only [Finset.mem_product, Finset.mem_range] at hy ⊢
      omega]
  refine Finset.sum_congr rfl fun d _ =>
    (Finset.sum_subset (fun y hy => ?_) fun y hy hy' => ?_).symm
  · exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hy).2
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and,
      Finset.mem_antidiagonal] at hy hy'
    rcases Nat.lt_or_ge a y.1 with h | h
    · exact ha _ _ h
    · exact hb _ _ (by_contra fun h' => hy' ⟨by omega, by omega⟩ hy)

/-- Such a map is multiplicative when its parts are. -/
theorem ofParts_mul (T : ∀ N, A →ₗ[R] ℬ N) (hT : ∀ d, ∀ a ∈ 𝒜 d, ∀ N < d, T N a = 0)
    (h : ∀ N a b, (T N (a * b) : B) = ∑ x ∈ Finset.antidiagonal N, (T x.1 a : B) * T x.2 b)
    (x y : GradedCompletion 𝒜) : ofParts T (x * y) = ofParts T x * ofParts T y := by
  refine ext fun N => ?_
  rw [component_mul, component_ofParts]
  have e : ∀ d, (T N (component 𝒜 d (x * y)) : B) = ∑ z ∈ Finset.antidiagonal N,
      ∑ w ∈ Finset.antidiagonal d, (T z.1 (component 𝒜 w.1 x) : B) * T z.2 (component 𝒜 w.2 y) :=
    fun d => by
      rw [component_mul, Finset.sum_comm, map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun w _ => h N _ _
  rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [component_ofParts, component_ofParts, Finset.sum_mul_sum, ← Finset.mem_antidiagonal.mp hz]
  refine sum_range_antidiagonal z.1 z.2 (fun i j =>
    (T z.1 (component 𝒜 i x) : B) * T z.2 (component 𝒜 j y)) (fun i j hi => ?_) fun i j hj => ?_
  · rw [hT i _ (component_mem i x) _ hi, Submodule.coe_zero, zero_mul]
  · rw [hT j _ (component_mem j y) _ hj, Submodule.coe_zero, mul_zero]

/-- **A linear map that multiplies the first term of each series by a unit is bijective.** -/
theorem bijective_of_component (Φ : GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜) (u : ℕ → Rˣ)
    (hΦ : ∀ N, ∀ x ∈ degreeGE 𝒜 N, Φ x ∈ degreeGE 𝒜 N)
    (hu : ∀ N, ∀ x ∈ degreeGE 𝒜 N, component 𝒜 N (Φ x) = u N • component 𝒜 N x) :
    Function.Bijective Φ := by
  constructor
  · refine (injective_iff_map_eq_zero Φ).mpr fun x hx => ext fun d => ?_
    rw [map_zero]
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have e := hu d x (mem_degreeGE.mpr ih)
      rw [hx, map_zero] at e
      exact (smul_eq_zero_iff_eq (u d)).mp e.symm
  · intro y
    let step : GradedCompletion 𝒜 → ℕ → GradedCompletion 𝒜 := fun x d =>
      x + ofHomogeneous 𝒜 d
        (((u d)⁻¹ : Rˣ) • ⟨component 𝒜 d (y - Φ x), component_mem d _⟩)
    let seq : ℕ → GradedCompletion 𝒜 := fun d => Nat.rec 0 (fun d x => step x d) d
    have hseq : ∀ d, y - Φ (seq d) ∈ degreeGE 𝒜 d := by
      intro d
      induction d with
      | zero => rw [degreeGE_zero]; exact Submodule.mem_top
      | succ d ih =>
        refine mem_degreeGE.mpr fun e he => ?_
        change component 𝒜 e (y - Φ (step (seq d) d)) = 0
        rw [map_add, sub_add_eq_sub_sub, component_sub']
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · rw [mem_degreeGE.mp ih e he,
            mem_degreeGE.mp (hΦ _ _ (ofHomogeneous_mem_degreeGE d _)) e he, sub_zero]
        · rw [hu _ _ (ofHomogeneous_mem_degreeGE e _), component_ofHomogeneous_self]
          exact sub_eq_zero.mpr (smul_inv_smul (u e) _).symm
    let x : GradedCompletion 𝒜 :=
      mk 𝒜 fun d => ⟨component 𝒜 d (seq (d + 1)), component_mem d _⟩
    have hstab : ∀ d e, d + 1 ≤ e → component 𝒜 d (seq e) = component 𝒜 d (seq (d + 1)) := by
      intro d e he
      induction e, he using Nat.le_induction with
      | base => rfl
      | succ e he ih =>
        change component 𝒜 d (step (seq e) e) = _
        rw [map_add, component_ofHomogeneous, if_neg (by omega), add_zero, ih]
    refine ⟨x, ext fun N => ?_⟩
    have hxs : x - seq (N + 1) ∈ degreeGE 𝒜 (N + 1) :=
      mem_degreeGE.mpr fun d hd => by
        rw [component_sub', component_mk, hstab d (N + 1) (by omega), sub_self]
    have e1 := mem_degreeGE.mp (hΦ _ _ hxs) N N.lt_succ_self
    have e2 := mem_degreeGE.mp (hseq (N + 1)) N N.lt_succ_self
    rw [map_sub, component_sub', sub_eq_zero] at e1
    rw [component_sub', sub_eq_zero] at e2
    rw [e1, e2]

end GradedCompletion

end
