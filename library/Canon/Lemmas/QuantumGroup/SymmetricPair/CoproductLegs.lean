/-
Coordinates of the right legs of coproducts.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.WordBasis
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coproduct

/-!
# Coordinates of the right legs of coproducts

For a functional `f` the map `Uq.legMap f` is `x ↦ (id ⊗ f) (Δ x)`.  Let `(E_I K_μ F_J)` be a
basis by words and `f` the coordinate of `(I₀, μ₀, J₀)`.

* `Uq.legMap_coord_eq_zero`: `legMap f` kills `E_I K_μ F_J` when `μ - |J| ≠ μ₀ - |J₀|`, and when
  `J` is shorter than `J₀`.
* `Uq.legMap_coord_nil`: for `I₀` empty and `J` as long as `J₀` it gives the coordinate of
  `K_μ F_J` times `E_I K_μ`.
* `Uq.legMap_coord_singleton`: for `I₀ = (l)` and `J₀` empty it sends `E_I K_μ₀` to
  `derR l (E_I) K_(α_l + μ₀)`.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

open Finsupp

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}


/-- The map `a ⊗ v ↦ f v • a`. -/
noncomputable def rightEval (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] k) : (Uq k q
    (RootDatum.rootLattice C)) ⊗[k] (Uq k q (RootDatum.rootLattice C)) →ₗ[k] (Uq k q
    (RootDatum.rootLattice C)) :=
  (TensorProduct.rid k (Uq k q (RootDatum.rootLattice C))).toLinearMap ∘ₗ TensorProduct.map
      LinearMap.id f

/-- The map `x ↦ (id ⊗ f) (comulOp k q (RootDatum.rootLattice C) x)`. -/
noncomputable def legMap (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] k) : (Uq k q
    (RootDatum.rootLattice C)) →ₗ[k] (Uq k q (RootDatum.rootLattice C)) :=
  rightEval f ∘ₗ (comulOp k q (RootDatum.rootLattice C)).toLinearMap

@[simp]
theorem rightEval_tmul (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] k) (a v : (Uq k q
    (RootDatum.rootLattice C))) : rightEval f (a ⊗ₜ[k] v) = f v • a := by
  simp [rightEval]

theorem legMap_apply (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] k) (x : (Uq k q
    (RootDatum.rootLattice C))) : legMap f x = rightEval f (comulOp k q (RootDatum.rootLattice C)
    x) :=
  rfl

theorem rightEval_mul_tmul_one (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] k) (z : (Uq k q
    (RootDatum.rootLattice C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))) (c : (Uq k q
    (RootDatum.rootLattice C))) :
    rightEval f (z * c ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) = rightEval f z * c := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

variable (q C) in
/-- The right legs of `comulOp k q (RootDatum.rootLattice C) F_J` other than `1 ⊗ F_J`. -/
noncomputable def negLeg (n : ℕ) (β : I →₀ ℤ) : Submodule k ((Uq k q (RootDatum.rootLattice C))
    ⊗[k] (Uq k q (RootDatum.rootLattice C))) :=
  Submodule.span k {z | ∃ (a : (Uq k q (RootDatum.rootLattice C))) (ν : I →₀ ℤ) (J : List I),
      J.length < n ∧
    ν - wordRootSum J = -β ∧ z = a ⊗ₜ[k] (K k q (RootDatum.rootLattice C) ν * (negWord k q C J))}

theorem comulOp_negWord_sub_mem (J : List I) :
    comulOp k q (RootDatum.rootLattice C) (negWord k q C J) - (1 : (Uq k q (RootDatum.rootLattice
        C))) ⊗ₜ[k] (negWord k q C J) ∈ negLeg q C J.length (wordRootSum J) := by
  induction J with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons l J ih =>
    have hl : ∀ z ∈ negLeg q C J.length (wordRootSum J),
        comulOp k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) l) * z ∈ negLeg q C
            (l :: J).length (wordRootSum (l :: J)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ν, J', hlen, hν, rfl⟩ := hx
        rw [comulOp_F, LatticeDatum.rootLattice_root, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, K_mul_K, one_mul]
        refine add_mem (Submodule.subset_span ⟨_, _, J', ?_, ?_, rfl⟩) ?_
        · simp only [List.length_cons]; omega
        · rw [wordRootSum_cons, add_sub_assoc, hν, neg_add]
        · have hKF : F k q (RootDatum.rootLattice C) l * (K k q (RootDatum.rootLattice C) ν *
            (negWord k q C J')) =
              ((q ^ (RootDatum.rootLattice C).pairing l ν : kˣ) : k) • (K k q
                  (RootDatum.rootLattice C) ν * (negWord k q C (l :: J'))) := by
            rw [negWord_cons, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, K_mul_F, smul_smul,
              ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
          rw [hKF, TensorProduct.tmul_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, l :: J', ?_, ?_, rfl⟩)
          · simp only [List.length_cons]; omega
          · rw [wordRootSum_cons, wordRootSum_cons, neg_add, ← hν]; abel
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    have key : comulOp k q (RootDatum.rootLattice C) (negWord k q C (l :: J)) - (1 : (Uq k q
        (RootDatum.rootLattice C))) ⊗ₜ[k] (negWord k q C (l :: J)) =
        comulOp k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) l) * (comulOp k q
            (RootDatum.rootLattice C) (negWord k q C J) - (1 : (Uq k q (RootDatum.rootLattice C)))
            ⊗ₜ[k] (negWord k q C J)) +
          F k q (RootDatum.rootLattice C) l ⊗ₜ[k] (K k q (RootDatum.rootLattice C)
              (-(RootDatum.rootLattice C).root l) * (negWord k q C J)) := by
      simp only [negWord_cons, map_mul, mul_sub, comulOp_F, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      abel
    rw [key]
    refine add_mem (hl _ ih) (Submodule.subset_span ⟨_, _, J, ?_, ?_, rfl⟩)
    · simp
    · rw [LatticeDatum.rootLattice_root, wordRootSum_cons, neg_add, sub_eq_add_neg]

theorem comulOp_posWord_sub_mem (L : List I) :
    comulOp k q (RootDatum.rootLattice C) (List.map (E k q (RootDatum.rootLattice C)) L).prod -
        (List.map (E k q (RootDatum.rootLattice C)) L).prod ⊗ₜ[k] (1 : (Uq k q
        (RootDatum.rootLattice C))) ∈ rightLeg q C Set.univ :=
  (comulOp_prod_E_parabolic (q := q) (C := C) (X := Set.univ) fun _ _ => trivial).2

section coord

variable {T : Set (List I)}
  {b : Module.Basis (T × (I →₀ ℤ) × T) k (Uq k q (RootDatum.rootLattice C))}
  (hb : ∀ p, b p = ((p.1 : List I).map (E k q (RootDatum.rootLattice C))).prod *
    K k q (RootDatum.rootLattice C) p.2.1 * negWord k q C (p.2.2 : List I))
  (hw : ∀ J, negWord k q C J ∈ Submodule.span k
    (negWord k q C '' {J' | J' ∈ T ∧ wordRootSum J' = wordRootSum J}))

include hb hw in
/-- Only the term `comulOp k q (RootDatum.rootLattice C) (E_I) (K_μ ⊗ K_μ F_J)` contributes to
    `legMap` of the coordinate of `p₀`. -/
theorem legMap_coord_eq (p₀ : T × (I →₀ ℤ) × T) (L J : List I) (μ : I →₀ ℤ)
    (h : μ - wordRootSum J ≠ p₀.2.1 - wordRootSum (p₀.2.2 : List I) ∨
      J.length ≤ (p₀.2.2 : List I).length) :
    legMap (b.coord p₀) ((List.map (E k q (RootDatum.rootLattice C)) L).prod * K k q
        (RootDatum.rootLattice C) μ * (negWord k q C J)) =
      rightEval (b.coord p₀) (comulOp k q (RootDatum.rootLattice C) (List.map (E k q
          (RootDatum.rootLattice C)) L).prod * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] (K k q
          (RootDatum.rootLattice C) μ * (negWord k q C J))) := by
  have hzero : ∀ z ∈ negLeg q C J.length (wordRootSum J), ∀ a₀ : (Uq k q (RootDatum.rootLattice C)),
      ∀ J₁ : List I,
      rightEval (b.coord p₀) (a₀ ⊗ₜ[k] (List.map (E k q (RootDatum.rootLattice C)) J₁).prod * K k q
          (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q (RootDatum.rootLattice C) μ * z) = 0 := by
    intro z hz a₀ J₁
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ν, J', hlen, hν, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul,
        mul_assoc (List.map (E k q (RootDatum.rootLattice C)) J₁).prod, ← mul_assoc (K k q
            (RootDatum.rootLattice C) μ) (K k q (RootDatum.rootLattice C) ν), K_mul_K, ← mul_assoc,
        Module.Basis.coord_apply]
      rw [show b.repr ((List.map (E k q (RootDatum.rootLattice C)) J₁).prod * K k q
          (RootDatum.rootLattice C) (μ + ν) * (negWord k q C J')) p₀ = 0 from ?_, zero_smul]
      by_contra hne
      obtain ⟨h1, -, h3⟩ := repr_posWord_mul_K_mul_negWord_ne_zero hb hw hne
      rcases h with h | h
      · refine h ?_
        rw [h1, h3, add_sub_assoc, hν, sub_eq_add_neg]
      · rw [length_eq_of_wordRootSum_eq h3] at h
        omega
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  have hE : ∀ z ∈ rightLeg q C Set.univ, ∀ m ∈ negLeg q C J.length (wordRootSum J),
      rightEval (b.coord p₀) (z * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q
          (RootDatum.rootLattice C) μ * m) = 0 := by
    intro z hz m hm
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a₀, J₁, -, -, rfl⟩ := hx
      exact hzero m hm a₀ J₁
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, add_mul, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_mul_assoc, smul_mul_assoc, map_smul, hx, smul_zero]
  have hF := comulOp_negWord_sub_mem (q := q) (C := C) J
  have hEL := comulOp_posWord_sub_mem (q := q) (C := C) L
  have h0 := hzero _ hF (List.map (E k q (RootDatum.rootLattice C)) L).prod []
  rw [List.map_nil, List.prod_nil] at h0
  have key : comulOp k q (RootDatum.rootLattice C) ((List.map (E k q (RootDatum.rootLattice C))
      L).prod * K k q (RootDatum.rootLattice C) μ * (negWord k q C J)) =
      comulOp k q (RootDatum.rootLattice C) (List.map (E k q (RootDatum.rootLattice C)) L).prod * K
          k q (RootDatum.rootLattice C) μ ⊗ₜ[k] (K k q (RootDatum.rootLattice C) μ * (negWord k q C
          J)) +
        (List.map (E k q (RootDatum.rootLattice C)) L).prod ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C))) * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q
            (RootDatum.rootLattice C) μ *
          (comulOp k q (RootDatum.rootLattice C) (negWord k q C J) - (1 : (Uq k q
              (RootDatum.rootLattice C))) ⊗ₜ[k] (negWord k q C J)) +
        (comulOp k q (RootDatum.rootLattice C) (List.map (E k q (RootDatum.rootLattice C)) L).prod
            - (List.map (E k q (RootDatum.rootLattice C)) L).prod ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C)))) * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q
            (RootDatum.rootLattice C) μ *
          (comulOp k q (RootDatum.rootLattice C) (negWord k q C J) - (1 : (Uq k q
              (RootDatum.rootLattice C))) ⊗ₜ[k] (negWord k q C J)) := by
    simp only [map_mul, comulOp_K, sub_mul, mul_sub, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    abel
  rw [legMap_apply, key, map_add, map_add, h0, hE _ hEL _ hF, add_zero, add_zero]

include hb hw in
theorem coord_posWord_mul_K_mul_negWord_eq_zero (p₀ : T × (I →₀ ℤ) × T) (L J : List I)
    (μ : I →₀ ℤ) (h : μ ≠ p₀.2.1 ∨ wordRootSum L ≠ wordRootSum (p₀.1 : List I) ∨
      wordRootSum J ≠ wordRootSum (p₀.2.2 : List I)) :
    b.coord p₀ ((List.map (E k q (RootDatum.rootLattice C)) L).prod * K k q (RootDatum.rootLattice
        C) μ * (negWord k q C J)) = 0 := by
  rw [Module.Basis.coord_apply]
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := repr_posWord_mul_K_mul_negWord_ne_zero hb hw hne
  rcases h with h | h | h
  exacts [h h1.symm, h h2.symm, h h3.symm]

include hb hw in
/-- `legMap` of a coordinate kills the products outside its slice, the shorter ones and, in the
slice, those of another torus exponent. -/
theorem legMap_coord_eq_zero (p₀ : T × (I →₀ ℤ) × T) (L J : List I) (μ : I →₀ ℤ)
    (h : μ - wordRootSum J ≠ p₀.2.1 - wordRootSum (p₀.2.2 : List I) ∨
      J.length < (p₀.2.2 : List I).length ∨
      (J.length = (p₀.2.2 : List I).length ∧ μ ≠ p₀.2.1)) :
    legMap (b.coord p₀) ((List.map (E k q (RootDatum.rootLattice C)) L).prod * K k q
        (RootDatum.rootLattice C) μ * (negWord k q C J)) = 0 := by
  rw [legMap_coord_eq hb hw p₀ L J μ (h.imp_right (by omega))]
  have hval : ∀ J₁ : List I, b.coord p₀ ((List.map (E k q (RootDatum.rootLattice C)) J₁).prod * K k
      q (RootDatum.rootLattice C) μ * (negWord k q C J)) = 0 := fun J₁ => by
    refine coord_posWord_mul_K_mul_negWord_eq_zero hb hw p₀ J₁ J μ ?_
    by_cases hμ : μ = p₀.2.1
    · refine Or.inr (Or.inr fun hJ => ?_)
      rcases h with h | h | h
      · exact h (by rw [hμ, hJ])
      · exact h.ne (length_eq_of_wordRootSum_eq hJ)
      · exact h.2 hμ
    · exact Or.inl hμ
  have hEL := comulOp_posWord_sub_mem (q := q) (C := C) L
  have hR : ∀ z ∈ rightLeg q C Set.univ,
      rightEval (b.coord p₀) (z * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] (K k q
          (RootDatum.rootLattice C) μ * (negWord k q C J))) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a₀, J₁, -, -, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul, ← mul_assoc, hval, zero_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have h1 := hR _ hEL
  rw [sub_mul, map_sub, sub_eq_zero] at h1
  have h0 := hval []
  rw [List.map_nil, List.prod_nil, one_mul] at h0
  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul, one_mul, h0, zero_smul]

include hb hw in
/-- For a coordinate without `E`s, `legMap` extracts the part `E_I K_μ`. -/
theorem legMap_coord_nil {p₀ : T × (I →₀ ℤ) × T} (hp : (p₀.1 : List I) = []) (L J : List I)
    (μ : I →₀ ℤ) (h : J.length ≤ (p₀.2.2 : List I).length) :
    legMap (b.coord p₀) ((List.map (E k q (RootDatum.rootLattice C)) L).prod * K k q
        (RootDatum.rootLattice C) μ * (negWord k q C J)) =
      b.coord p₀ (K k q (RootDatum.rootLattice C) μ * (negWord k q C J)) • ((List.map (E k q
          (RootDatum.rootLattice C)) L).prod * K k q (RootDatum.rootLattice C) μ) := by
  rw [legMap_coord_eq hb hw p₀ L J μ (Or.inr h)]
  have hR : ∀ z ∈ rightLeg q C Set.univ,
      rightEval (b.coord p₀) (z * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] (K k q
          (RootDatum.rootLattice C) μ * (negWord k q C J))) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a₀, J₁, -, hne, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul, ← mul_assoc,
        coord_posWord_mul_K_mul_negWord_eq_zero hb hw p₀ J₁ J μ
          (Or.inr (Or.inl fun h => hne (eq_nil_of_wordRootSum_eq_zero (by rw [h, hp]; rfl)))),
        zero_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have h1 := hR _ (comulOp_posWord_sub_mem L)
  rw [sub_mul, map_sub, sub_eq_zero] at h1
  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul, one_mul]

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)

include hb hw hq hrad in
/-- For the coordinate of `E_l K_μ₀`, `legMap` is the skew derivation `derR l`. -/
theorem legMap_coord_singleton (hnil : [] ∈ T) {l : I} (hl : [l] ∈ T) (μ : I →₀ ℤ) (L : List I) :
    legMap (b.coord (⟨[l], hl⟩, μ, ⟨[], hnil⟩)) ((List.map (E k q (RootDatum.rootLattice C))
        L).prod * K k q (RootDatum.rootLattice C) μ) =
      derRU q (RootDatum.rootLattice C) l (List.map (E k q (RootDatum.rootLattice C)) L).prod * K k
          q (RootDatum.rootLattice C) (single l 1 + μ) := by
  have hker := eval_E_eq_zero_iff hq hrad
  set f := b.coord (⟨[l], hl⟩, μ, ⟨[], hnil⟩)
  set φ := b.coord (⟨[], hnil⟩, 0, ⟨[], hnil⟩)
  -- the two functionals agree on the right legs
  have hwd : ∀ J₁ : List I, f ((List.map (E k q (RootDatum.rootLattice C)) J₁).prod * K k q
      (RootDatum.rootLattice C) μ) = φ (derRU q (RootDatum.rootLattice C) l (List.map (E k q
      (RootDatum.rootLattice C)) J₁).prod) := by
    intro J₁
    by_cases hJ : wordRootSum J₁ = single l 1
    · have hlen := length_eq_of_wordRootSum_eq (J' := [l]) (by simpa using hJ)
      obtain ⟨m, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hm : m = l := by
        have := (wordRootSum_apply [m] l).symm.trans (DFunLike.congr_fun hJ l)
        by_contra hne
        simp [hne] at this
      subst hm
      have e1 : (List.map (E k q (RootDatum.rootLattice C)) ([m])).prod * K k q
          (RootDatum.rootLattice C) μ = b (⟨[m], hl⟩, μ, ⟨[], hnil⟩) := by simp [hb]
      have e2 : derRU q (RootDatum.rootLattice C) m (List.map (E k q (RootDatum.rootLattice C))
          ([m])).prod = b (⟨[], hnil⟩, 0, ⟨[], hnil⟩) := by
        have h := derRU_E_mul hq hker m m (one_mem_posSub (q := q) (R := (RootDatum.rootLattice C)))
        rw [if_pos rfl, derRU_one_eq_zero hq hker, map_one, mul_zero, add_zero, mul_one] at h
        simp [hb, h]
      rw [e1, e2]
      simp [f, φ]
    · have h1 : f ((List.map (E k q (RootDatum.rootLattice C)) J₁).prod * K k q
        (RootDatum.rootLattice C) μ) = 0 := by
        have := coord_posWord_mul_K_mul_negWord_eq_zero hb hw
          (⟨[l], hl⟩, μ, ⟨[], hnil⟩) J₁ [] μ (Or.inr (Or.inl (by simpa using hJ)))
        simpa [f] using this
      rw [h1]
      by_contra hne
      have hmem := derRU_mem_gradedPart hq hrad l (prod_E_mem_posSub J₁)
        (posWord_mem_gradedPart J₁)
      have h2 := repr_ne_zero_of_mem_gradedPart hb hmem (Ne.symm hne)
      simp only [LatticeDatum.rootLattice_root, wordRootSum_nil, sub_zero] at h2
      exact hJ (sub_eq_zero.mp h2.symm)
  have h1 : ∀ z ∈ rightLeg q C Set.univ, rightEval f (z * K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K
      k q (RootDatum.rootLattice C) μ) =
      rightEval φ (TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) l) z) * K k q
          (RootDatum.rootLattice C) μ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a₀, J₁, -, -, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightEval_tmul, TensorProduct.map_tmul,
        rightEval_tmul, hwd, LinearMap.id_apply, smul_mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | smul r x _ hx => simp only [smul_mul_assoc, map_smul, hx]
  have h2 := h1 _ (comulOp_posWord_sub_mem L)
  have hf0 : f (K k q (RootDatum.rootLattice C) μ) = 0 := by
    have := coord_posWord_mul_K_mul_negWord_eq_zero hb hw
      (⟨[l], hl⟩, μ, ⟨[], hnil⟩) [] [] μ
      (Or.inr (Or.inl (by
        simpa using Ne.symm (Finsupp.single_ne_zero.mpr (one_ne_zero' ℤ)))))
    simpa [f] using this
  rw [sub_mul, map_sub, map_sub, map_sub, TensorProduct.map_tmul, derRU_one_eq_zero hq hker,
    TensorProduct.tmul_zero, map_zero, sub_zero, Algebra.TensorProduct.tmul_mul_tmul,
    rightEval_tmul, one_mul, hf0, zero_smul, sub_zero,
    map_derRU_comulOp hq hker l (prod_E_mem_posSub L), rightEval_mul_tmul_one] at h2
  have h3 : ∀ u ∈ posSub q (RootDatum.rootLattice C), legMap φ u = u := by
    rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single J₁ r =>
      have e : K k q (RootDatum.rootLattice C) 0 * (negWord k q C ([] : List I)) = b (⟨[], hnil⟩,
          0, ⟨[], hnil⟩) := by simp [hb]
      have := legMap_coord_nil hb hw (p₀ := (⟨[], hnil⟩, 0, ⟨[], hnil⟩)) rfl J₁ [] 0 le_rfl
      rw [e, Module.Basis.coord_apply, Module.Basis.repr_self, single_eq_same, one_smul,
          negWord_nil,
        mul_one, K_zero, mul_one] at this
      rw [Words.eval_single, map_smul, this]
  rw [legMap_apply, map_mul, comulOp_K, h2, ← legMap_apply, h3 _ (derRU_mem_posSub l _),
    mul_assoc, K_mul_K, LatticeDatum.rootLattice_root]

end coord

end QuantumGroup.Uq
