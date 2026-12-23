import Canon.Lemmas.WFoam.Structure.Comul
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Primitive and group-like arrow diagrams on strands

A primitive element of positive degree of `𝒜ˢʷ(↑ₙ)` is a combination of connected classes: the
multiplication after the coproduct multiplies a product of `r` connected classes by `2 ^ r`
modulo shorter products, while it multiplies a primitive element by `2`. So the group-like
series are the exponentials of the series of connected classes.

## Main results

* `WFoamB.StrandWords.mem_connected_iff_comul`: primitive elements and connected classes.
* `WFoamB.StrandWords.IsGroupLike`, `isGroupLike_iff_exists_exp`: group-like series are the
  exponentials of series of connected classes.
-/

namespace WFoamB

open scoped TensorProduct

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Connected classes and the degree -/

theorem connected_le_connected {R : Finset (Fin n)} {μ μ' : Fin n → ℕ}
    (h : ∀ i ∈ R, μ i = μ' i) (d : ℕ) : connected K R μ d ≤ connected K R μ' d :=
  Submodule.span_mono fun y ⟨S, x, hS, hx, e⟩ => ⟨S, x, hS, by
    rcases hx with ⟨c, j, X, ⟨hX, hμ⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, hμ⟩, rfl⟩
    · exact Or.inl ⟨c, j, X, ⟨hX, fun r hr => (hμ r hr).trans (h r hr)⟩, rfl⟩
    · exact Or.inr ⟨c, a, X, ha, ⟨hX, fun r hr => (hμ r hr).trans (h r hr)⟩, rfl⟩, e⟩

theorem cls_mem_degreePart {S : Finset ℕ} {x : WordAlg K n}
    (hx : x ∈ withLetters K (endsOf S)) : cls K x ∈ ArrowAlgebra.degreePart K n S.card := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hc := complete_of_letters_eq hw
    rw [cls_single, one_smul, wordClass, if_pos hc]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have h := congrArg Multiset.card hw
    simp only [Multiset.coe_card, endsOf, Multiset.card_add, Multiset.card_map,
      ← Finset.card_def] at h
    rw [StrandDiagram.degree, StrandDiagram.ofWord_val (isValid_number hc), ArrowWord.degree,
      letters_rename, List.length_map]
    change (letters w).length / 2 = S.card
    omega

theorem connected_le_degreePart (R : Finset (Fin n)) (μ : Fin n → ℕ) (d : ℕ) :
    connected K R μ d ≤ ArrowAlgebra.degreePart K n d :=
  Submodule.span_le.2 fun _ ⟨_, _, hS, hx, e⟩ =>
    e ▸ hS ▸ cls_mem_degreePart (mem_withLetters_of_mem_connectedReps hx)

theorem connected_zero (R : Finset (Fin n)) (μ : Fin n → ℕ) : connected K R μ 0 = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨S, x, hS, hx, rfl⟩
  obtain rfl := Finset.card_eq_zero.1 hS
  rcases hx with ⟨c, j, X, ⟨hX, -⟩, rfl⟩ | ⟨c, a, X, ha, -, rfl⟩
  · simp [treeRep, hX.eq_zero_of_empty rfl]
  · exact absurd ha (Finset.notMem_empty a)

/-! ### Multiplication after the coproduct -/

/-- The multiplication after the coproduct. -/
noncomputable def mulComul (K : Type*) [Field K] (n : ℕ) :
    ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n :=
  LinearMap.mul' K (ArrowAlgebra K n) ∘ₗ (comul K n).toLinearMap

theorem mulComul_apply (x : ArrowAlgebra K n) :
    mulComul K n x = LinearMap.mul' K (ArrowAlgebra K n) (comul K n x) := rfl

variable [CharZero K]

/-- Modulo shorter products, a product of connected classes is multiplied by a power of `2`. -/
theorem mul'_tmul_comul_sub_mem {d : ℕ} (t l₁ l₂ : List (Factor K n))
    (h : IsFactors ∅ 0 d (l₁ ++ l₂ ++ t)) :
    LinearMap.mul' K (ArrowAlgebra K n)
        ((factorProd l₁ ⊗ₜ[K] factorProd l₂) * comul K n (factorProd t)) -
        (2 ^ t.length : K) • factorProd (l₁ ++ l₂ ++ t) ∈
      products K ∅ 0 d ((l₁ ++ l₂ ++ t).length - 1) := by
  induction t generalizing l₁ l₂ with
  | nil =>
    rw [factorProd_nil, map_one, mul_one, LinearMap.mul'_apply, List.append_nil,
      List.length_nil, pow_zero, one_smul, factorProd_append, sub_self]
    exact Submodule.zero_mem _
  | cons f t ih =>
    have hf : f.2.2 ∈ connected K ∅ f.1 f.2.1 :=
      h.1 f (List.mem_append_right _ (List.mem_cons_self ..))
    have hp₁ : (l₁ ++ l₂ ++ f :: t).Perm ((l₁ ++ [f]) ++ l₂ ++ t) := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left l₁ ?_
      exact List.perm_middle
    have hp₂ : (l₁ ++ l₂ ++ f :: t) = l₁ ++ (l₂ ++ [f]) ++ t := by simp
    have e₁ := ih (l₁ ++ [f]) l₂ (h.perm hp₁)
    have e₂ := ih l₁ (l₂ ++ [f]) (hp₂ ▸ h)
    rw [← hp₁.length_eq] at e₁
    rw [← hp₂] at e₂
    have e₃ := prod_sub_prod_mem_products (r := (l₁ ++ l₂ ++ f :: t).length - 1) hp₁ h
      (fun i hi => absurd hi (Finset.notMem_empty i)) (by omega)
    have key : LinearMap.mul' K (ArrowAlgebra K n)
          ((factorProd l₁ ⊗ₜ[K] factorProd l₂) * comul K n (factorProd (f :: t))) -
          (2 ^ (f :: t).length : K) • factorProd (l₁ ++ l₂ ++ f :: t) =
        (LinearMap.mul' K (ArrowAlgebra K n)
            ((factorProd (l₁ ++ [f]) ⊗ₜ[K] factorProd l₂) * comul K n (factorProd t)) -
            (2 ^ t.length : K) • factorProd (l₁ ++ [f] ++ l₂ ++ t)) +
          (LinearMap.mul' K (ArrowAlgebra K n)
            ((factorProd l₁ ⊗ₜ[K] factorProd (l₂ ++ [f])) * comul K n (factorProd t)) -
            (2 ^ t.length : K) • factorProd (l₁ ++ l₂ ++ f :: t)) -
          (2 ^ t.length : K) •
            (factorProd (l₁ ++ l₂ ++ f :: t) - factorProd (l₁ ++ [f] ++ l₂ ++ t)) := by
      rw [factorProd_cons, map_mul (comul K n), comul_of_mem_connected hf, ← mul_assoc,
        mul_add, add_mul,
        map_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_one, factorProd_append l₁ [f], factorProd_append l₂ [f], factorProd_cons,
        factorProd_nil, mul_one, List.length_cons, pow_succ, mul_two, add_smul]
      simp only [smul_sub]
      abel
    rw [key]
    exact Submodule.sub_mem _ (Submodule.add_mem _ e₁ e₂) (Submodule.smul_mem _ _ e₃)

theorem mulComul_sub_mem {d r : ℕ} {y : ArrowAlgebra K n}
    (hy : y ∈ products K ∅ 0 d (r + 1)) :
    mulComul K n y - (2 ^ (r + 1) : K) • y ∈ products K ∅ 0 d r := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h h' =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ h h'
  | smul c y _ h =>
    rw [map_smul, smul_comm _ c y, ← smul_sub]
    exact Submodule.smul_mem _ c h
  | mem y hy =>
    obtain ⟨l, hl, hlen, rfl⟩ := hy
    have e := mul'_tmul_comul_sub_mem l [] [] (by simpa using hl)
    rw [factorProd_nil, ← Algebra.TensorProduct.one_def, one_mul, List.nil_append,
      List.nil_append, ← mulComul_apply] at e
    have h1 := products_mono (show l.length - 1 ≤ r by omega) e
    rcases Nat.lt_or_ge l.length (r + 1) with hlt | hge
    · have h2 : factorProd l ∈ products K ∅ 0 d r := factorProd_mem_products hl (by omega)
      have h3 := Submodule.sub_mem _
        (Submodule.add_mem _ h1 (Submodule.smul_mem _ (2 ^ l.length : K) h2))
        (Submodule.smul_mem _ (2 ^ (r + 1) : K) h2)
      simpa [mul_comm] using h3
    · rwa [show r + 1 = l.length by omega]

theorem two_pow_ne_two {r : ℕ} (hr : 2 ≤ r) : (2 : K) ^ r - 2 ≠ 0 := by
  rw [sub_ne_zero]
  have h : (2 : ℕ) ^ r ≠ 2 := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hr
    omega
  exact_mod_cast h

/-- An element of positive degree that is doubled by the multiplication after the coproduct is
connected. -/
theorem mem_connected_of_mulComul {d : ℕ} (hd : d ≠ 0) {y : ArrowAlgebra K n}
    (hy : y ∈ ArrowAlgebra.degreePart K n d) (h : mulComul K n y = (2 : K) • y) :
    y ∈ connected K ∅ 0 d := by
  have key : ∀ r, y ∈ products K (∅ : Finset (Fin n)) 0 d r →
      y ∈ products K (∅ : Finset (Fin n)) 0 d 1 := by
    intro r
    induction r with
    | zero => exact fun h0 => products_mono (Nat.zero_le 1) h0
    | succ r ih =>
      intro hr
      obtain rfl | hr0 := Nat.eq_zero_or_pos r
      · exact hr
      have e := mulComul_sub_mem hr
      rw [h, ← sub_smul, ← neg_sub ((2 : K) ^ (r + 1)) 2, neg_smul] at e
      exact ih ((Submodule.smul_mem_iff _ (two_pow_ne_two (show 2 ≤ r + 1 by omega))).1
        (neg_mem_iff.1 e))
  have h1 := key d (degreePart_le_products K d hy)
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨l, hl, hlen, rfl⟩
  rcases l with _ | ⟨f, _ | ⟨g, l⟩⟩
  · exact absurd hl.2.2.symm hd
  · have e : f.2.1 = d := by simpa using hl.2.2
    rw [factorProd_cons, factorProd_nil, mul_one, ← e]
    exact connected_le_connected (fun i hi => absurd hi (Finset.notMem_empty i)) _
      (hl.1 f (List.mem_singleton_self f))
  · simp at hlen

theorem eq_zero_of_comul {y : ArrowAlgebra K n} (hy : y ∈ ArrowAlgebra.degreePart K n 0)
    (h : comul K n y = y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y) : y = 0 := by
  have hm : mulComul K n y = (2 : K) • y := by
    rw [mulComul_apply, h, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul,
      two_smul]
  have h0 := degreePart_le_products K 0 hy
  have e : ∀ z ∈ products K (∅ : Finset (Fin n)) 0 0 0, ∃ c : K, z = c • 1 := fun z hz => by
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, (zero_smul K _).symm⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨c, rfl⟩ := hz
      obtain ⟨c', rfl⟩ := hz'
      exact ⟨c + c', (add_smul c c' _).symm⟩
    | smul c z _ hz =>
      obtain ⟨c', rfl⟩ := hz
      exact ⟨c * c', smul_smul c c' _⟩
    | mem z hz =>
      obtain ⟨l, -, hl, rfl⟩ := hz
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      exact ⟨1, by rw [factorProd_nil, one_smul]⟩
  obtain ⟨c, rfl⟩ := e y h0
  rw [map_smul, mulComul_apply, map_one, Algebra.TensorProduct.one_def, LinearMap.mul'_apply,
    mul_one, two_smul] at hm
  exact left_eq_add.1 hm

/-- The primitive elements of a degree are the connected classes of that degree. -/
theorem mem_connected_iff_comul {d : ℕ} {y : ArrowAlgebra K n} :
    y ∈ connected K ∅ 0 d ↔
      y ∈ ArrowAlgebra.degreePart K n d ∧ comul K n y = y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y := by
  refine ⟨fun h => ⟨connected_le_degreePart _ _ _ h, comul_of_mem_connected h⟩, fun ⟨hy, h⟩ => ?_⟩
  obtain rfl | hd := eq_or_ne d 0
  · rw [eq_zero_of_comul hy h]
    exact Submodule.zero_mem _
  · refine mem_connected_of_mulComul hd hy ?_
    rw [mulComul_apply, h, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul,
      two_smul]

/-! ### Group-like series -/

/-- The series `X` is group-like: the coproduct of its term of degree `d` is the sum of the
tensor products of its terms of degrees adding up to `d`. -/
def IsGroupLike (X : GradedCompletion (ArrowAlgebra.degreePart K n)) : Prop :=
  ∀ d, comul K n (GradedCompletion.component _ d X) =
    ∑ p ∈ Finset.antidiagonal d,
      GradedCompletion.component _ p.1 X ⊗ₜ[K] GradedCompletion.component _ p.2 X

/-- The pieces that contain the terms of the series in the tensor square. -/
noncomputable abbrev squarePiece (K : Type*) [Field K] (n : ℕ) :
    ℕ → Submodule K (ArrowAlgebra K n ⊗[K] ArrowAlgebra K n) :=
  fun _ => ⊤

instance : SetLike.GradedMonoid (squarePiece K n) where
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top

/-- The coproduct on series. -/
noncomputable def comulSeries (K : Type*) [Field K] (n : ℕ) :
    GradedCompletion (ArrowAlgebra.degreePart K n) →ₐ[K] GradedCompletion (squarePiece K n) :=
  GradedCompletion.map (comul K n) fun _ _ _ => Submodule.mem_top

/-- The inclusion of the series in the first factor. -/
noncomputable def leftSeries (K : Type*) [Field K] (n : ℕ) :
    GradedCompletion (ArrowAlgebra.degreePart K n) →ₐ[K] GradedCompletion (squarePiece K n) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft fun _ _ _ => Submodule.mem_top

/-- The inclusion of the series in the second factor. -/
noncomputable def rightSeries (K : Type*) [Field K] (n : ℕ) :
    GradedCompletion (ArrowAlgebra.degreePart K n) →ₐ[K] GradedCompletion (squarePiece K n) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight fun _ _ _ => Submodule.mem_top

omit [CharZero K] in
theorem component_leftSeries_mul_rightSeries (d : ℕ)
    (X Y : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    GradedCompletion.component (squarePiece K n) d (leftSeries K n X * rightSeries K n Y) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component _ p.1 X ⊗ₜ[K] GradedCompletion.component _ p.2 Y := by
  rw [GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [leftSeries, rightSeries, GradedCompletion.component_map, GradedCompletion.component_map,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit [CharZero K] in
theorem commute_leftSeries_rightSeries (X Y : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    Commute (leftSeries K n X) (rightSeries K n Y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_leftSeries_mul_rightSeries, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [leftSeries, rightSeries, GradedCompletion.component_map, GradedCompletion.component_map,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

omit [CharZero K] in
theorem isGroupLike_iff {X : GradedCompletion (ArrowAlgebra.degreePart K n)} :
    IsGroupLike X ↔ comulSeries K n X = leftSeries K n X * rightSeries K n X := by
  constructor
  · intro h
    refine GradedCompletion.ext fun d => ?_
    rw [component_leftSeries_mul_rightSeries, comulSeries, GradedCompletion.component_map, h d]
  · intro h d
    have := congrArg (GradedCompletion.component (squarePiece K n) d) h
    rwa [component_leftSeries_mul_rightSeries, comulSeries, GradedCompletion.component_map] at this

omit [CharZero K] in
theorem IsGroupLike.mul {X Y : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (hX : IsGroupLike X) (hY : IsGroupLike Y) : IsGroupLike (X * Y) := by
  rw [isGroupLike_iff] at hX hY ⊢
  rw [map_mul, map_mul, map_mul, hX, hY, mul_assoc, mul_assoc,
    ← mul_assoc (rightSeries K n X), ← (commute_leftSeries_rightSeries Y X).eq, mul_assoc]

omit [CharZero K] in
theorem isGroupLike_one :
    IsGroupLike (1 : GradedCompletion (ArrowAlgebra.degreePart K n)) := by
  rw [isGroupLike_iff, map_one, map_one, map_one, one_mul]

/-- The exponential of a series of connected classes is group-like. -/
theorem isGroupLike_exp {ℓ : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (h : ∀ d, GradedCompletion.component _ d ℓ ∈ connected K ∅ 0 d) :
    IsGroupLike (GradedCompletion.exp ℓ) := by
  have h0 : GradedCompletion.component (ArrowAlgebra.degreePart K n) 0 ℓ = 0 := by
    have := h 0
    rwa [connected_zero, Submodule.mem_bot] at this
  have hl : GradedCompletion.component (squarePiece K n) 0 (leftSeries K n ℓ) = 0 := by
    rw [leftSeries, GradedCompletion.component_map, h0, map_zero]
  have hr : GradedCompletion.component (squarePiece K n) 0 (rightSeries K n ℓ) = 0 := by
    rw [rightSeries, GradedCompletion.component_map, h0, map_zero]
  have hsum : comulSeries K n ℓ = leftSeries K n ℓ + rightSeries K n ℓ := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_add, comulSeries, leftSeries, rightSeries, GradedCompletion.component_map,
      GradedCompletion.component_map, GradedCompletion.component_map,
      comul_of_mem_connected (h d)]
    rfl
  rw [isGroupLike_iff, comulSeries, leftSeries, rightSeries, GradedCompletion.map_exp,
    GradedCompletion.map_exp, GradedCompletion.map_exp, ← comulSeries, ← leftSeries,
    ← rightSeries, hsum,
    GradedCompletion.exp_add hl hr (commute_leftSeries_rightSeries ℓ ℓ)]

/-- The logarithm of a group-like series with constant term `1` has connected terms. -/
theorem component_log_mem_connected {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (hX : IsGroupLike X) (h1 : GradedCompletion.component _ 0 X = 1) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log X) ∈ connected K ∅ 0 d := by
  rw [isGroupLike_iff] at hX
  have hl : GradedCompletion.component (squarePiece K n) 0 (leftSeries K n X) = 1 := by
    rw [leftSeries, GradedCompletion.component_map, h1, map_one]
  have hr : GradedCompletion.component (squarePiece K n) 0 (rightSeries K n X) = 1 := by
    rw [rightSeries, GradedCompletion.component_map, h1, map_one]
  have hsum : comulSeries K n (GradedCompletion.log X) =
      leftSeries K n (GradedCompletion.log X) + rightSeries K n (GradedCompletion.log X) := by
    rw [comulSeries, leftSeries, rightSeries, GradedCompletion.map_log, GradedCompletion.map_log,
      GradedCompletion.map_log, ← comulSeries, ← leftSeries, ← rightSeries, hX,
      GradedCompletion.log_mul hl hr (commute_leftSeries_rightSeries X X)]
  have hd := congrArg (GradedCompletion.component (squarePiece K n) d) hsum
  rw [map_add, comulSeries, leftSeries, rightSeries, GradedCompletion.component_map,
    GradedCompletion.component_map, GradedCompletion.component_map] at hd
  exact mem_connected_iff_comul.2 ⟨GradedCompletion.component_mem d _, hd⟩

/-- The group-like series with constant term `1` are the exponentials of the series of connected
classes. -/
theorem isGroupLike_iff_exists_exp {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (h1 : GradedCompletion.component _ 0 X = 1) :
    IsGroupLike X ↔ ∃ ℓ : GradedCompletion (ArrowAlgebra.degreePart K n),
      (∀ d, GradedCompletion.component _ d ℓ ∈ connected K ∅ 0 d) ∧
        X = GradedCompletion.exp ℓ :=
  ⟨fun h => ⟨_, component_log_mem_connected h h1, (GradedCompletion.exp_log h1).symm⟩,
    fun ⟨_, hℓ, e⟩ => e ▸ isGroupLike_exp hℓ⟩

end StrandWords

end WFoamB
