/-
The left legs of the coproduct of an element of the positive part of degree in `α_i + ℕX`.
-/
import Canon.QuantumGroup.CoOpposite
import Canon.Lemmas.QuantumGroup.PBW.Graded
import Canon.Lemmas.QuantumGroup.PBW.BraidOp

/-!
# Coproducts of elements killed by the skew derivations of a set of letters

Let `Δ E_l = E_l ⊗ 1 + K_l ⊗ E_l`, let `X` be a set of indices and `i` an index outside `X`.  If
`u` in `U⁺` has degree `μ` in `α_i + ℕX` and is killed by the skew derivations `derR j`, `j ∈ X`,
then `Δ u - u ⊗ 1` lies in `P ⊗ U`, where `P` is spanned by the `E_J K_(μ - |J|)` for the words
`J` in the letters of `X` (`Uq.comulOp_sub_mem_parabolicLeg`).

A term of `Δ u` whose left leg is outside `P` has its right leg in the span `R` of the nonempty
words in the letters of `X`.  The skew derivations of `U⁺` are read off the coproduct
(`Uq.map_derRU_comulOp`) and have no common zero in `R` (`Uq.eval_eq_zero_of_forall_derRU_eq_zero`), so
there is no such term.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}


section legs

variable (q C)

/-- The span of the `a ⊗ v` with `v` in the positive part. -/
noncomputable def posLeg : Submodule k ((Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q
    (RootDatum.rootLattice C))) :=
  Submodule.span k {z | ∃ a : (Uq k q (RootDatum.rootLattice C)), ∃ v ∈ posSub q
      (RootDatum.rootLattice C), z = a ⊗ₜ[k] v}

/-- The span of the `E_J K_(μ - |J|)` for the words `J` in the letters of `X`. -/
noncomputable def parabolicPart (X : Set I) (μ : I →₀ ℤ) : Submodule k (Uq k q
    (RootDatum.rootLattice C)) :=
  Submodule.span k {y | ∃ J : List I, (∀ l ∈ J, l ∈ X) ∧
    y = (List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) * K k q (RootDatum.rootLattice
        C) (μ - (J.map (RootDatum.rootLattice C).root).sum)}

/-- The span of the `a ⊗ v` with `a` in `Uq.parabolicPart`. -/
noncomputable def parabolicLeg (X : Set I) (μ : I →₀ ℤ) : Submodule k ((Uq k q
    (RootDatum.rootLattice C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))) :=
  Submodule.span k {z | ∃ a ∈ parabolicPart q C X μ, ∃ v : (Uq k q (RootDatum.rootLattice C)), z =
      a ⊗ₜ[k] v}

/-- The span of the `a ⊗ E_J` for the nonempty words `J` in the letters of `X`. -/
noncomputable def rightLeg (X : Set I) : Submodule k ((Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k
    q (RootDatum.rootLattice C))) :=
  Submodule.span k {z | ∃ a : (Uq k q (RootDatum.rootLattice C)), ∃ J : List I, (∀ l ∈ J, l ∈ X) ∧
      J ≠ [] ∧
    z = a ⊗ₜ[k] (List.prod (List.map (E k q (RootDatum.rootLattice C)) J))}

variable {q C}

theorem prod_E_mem_posSub (J : List I) : (List.prod (List.map (E k q (RootDatum.rootLattice C)) J))
    ∈ posSub q (RootDatum.rootLattice C) :=
  ⟨Finsupp.single J 1, by rw [Words.eval_single, one_smul]⟩

theorem mul_tmul_one_mem_posLeg {z : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q
    (RootDatum.rootLattice C))} (hz : z ∈ posLeg q C) (b : (Uq k q (RootDatum.rootLattice C))) :
    z * b ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) ∈ posLeg q C := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, v, hv, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact Submodule.subset_span ⟨_, v, hv, rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem mul_tmul_E_mem_posLeg {z : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q
    (RootDatum.rootLattice C))} (hz : z ∈ posLeg q C) (b : (Uq k q (RootDatum.rootLattice C))) (l :
    I) :
    z * b ⊗ₜ[k] E k q (RootDatum.rootLattice C) l ∈ posLeg q C := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, v, hv, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
    obtain ⟨y, rfl⟩ := hv
    exact ⟨Words.snocR l y, Words.eval_snocR _ l y⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem comulOp_prod_E_snoc (J : List I) (l : I) :
    (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice C))
        (J ++ [l]))) =
      (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
          C)) J)) * (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice
          C)))) +
        (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
            C)) J)) * (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k
            q (RootDatum.rootLattice C) l) := by
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, map_mul,
    comulOp_E, mul_add]

/-- The right legs of the coproduct of an element of `U⁺` lie in `U⁺`. -/
theorem comulOp_prod_E_mem_posLeg (J : List I) : (comulOp k q (RootDatum.rootLattice C)) (List.prod
    (List.map (E k q (RootDatum.rootLattice C)) J)) ∈ posLeg q C := by
  induction J using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.prod_nil, map_one, Algebra.TensorProduct.one_def]
    exact Submodule.subset_span ⟨1, 1, by simpa using prod_E_mem_posSub (q := q) (C := C) [], rfl⟩
  | append_singleton J l ih =>
    rw [comulOp_prod_E_snoc]
    exact add_mem (mul_tmul_one_mem_posLeg ih _) (mul_tmul_E_mem_posLeg ih _ l)

theorem mem_rightLeg_mul_tmul_one {X : Set I} {z : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q
    (RootDatum.rootLattice C))} (hz : z ∈ rightLeg q C X) (b : (Uq k q (RootDatum.rootLattice C))) :
    z * b ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) ∈ rightLeg q C X := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, J, hJ, hne, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact Submodule.subset_span ⟨_, J, hJ, hne, rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem mem_rightLeg_mul_tmul_E {X : Set I} {z : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q
    (RootDatum.rootLattice C))} (hz : z ∈ rightLeg q C X) (b : (Uq k q (RootDatum.rootLattice C)))
    {l : I} (hl : l ∈ X) : z * b ⊗ₜ[k] E k q (RootDatum.rootLattice C) l ∈ rightLeg q C X := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, J, hJ, -, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.subset_span ⟨a * b, J ++ [l], ?_, by simp, by simp⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact hJ m h
    · rwa [List.mem_singleton.mp h]
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- A group-like element moves past `E_l` at the cost of a power of `q`. -/
theorem K_mul_E_eq (μ : I →₀ ℤ) (l : I) :
    K k q (RootDatum.rootLattice C) μ * E k q (RootDatum.rootLattice C) l =
      ((q ^ (RootDatum.rootLattice C).pairing l μ : kˣ) : k) • (E k q (RootDatum.rootLattice C) l *
          K k q (RootDatum.rootLattice C) μ) := by
  have := conjK_E (q := q) (R := (RootDatum.rootLattice C)) μ l
  rw [K_mul_eq_conjK_mul, this, smul_mul_assoc]

theorem mem_parabolicLeg_mul_tmul_E {X : Set I} {μ : I →₀ ℤ} {z : (Uq k q (RootDatum.rootLattice
    C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))}
    (hz : z ∈ parabolicLeg q C X μ) (l : I) :
    z * K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q
        (RootDatum.rootLattice C) l ∈ parabolicLeg q C X (μ + (RootDatum.rootLattice C).root l) :=
        by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, v, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.subset_span ⟨_, ?_, _, rfl⟩
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, hJ, rfl⟩ := hy
      rw [mul_assoc, K_mul_K]
      exact Submodule.subset_span ⟨J, hJ, by rw [sub_add_eq_add_sub]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem mem_parabolicLeg_mul_tmul_one {X : Set I} {μ : I →₀ ℤ} {z : (Uq k q (RootDatum.rootLattice
    C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))}
    (hz : z ∈ parabolicLeg q C X μ) {l : I} (hl : l ∈ X) :
    z * E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) ∈
        parabolicLeg q C X (μ + (RootDatum.rootLattice C).root l) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, v, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.subset_span ⟨_, ?_, _, rfl⟩
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, hJ, rfl⟩ := hy
      rw [mul_assoc, K_mul_E_eq, mul_smul_comm, ← mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨J ++ [l], ?_, ?_⟩)
      · intro m hm
        rcases List.mem_append.mp hm with h | h
        · exact hJ m h
        · rwa [List.mem_singleton.mp h]
      · simp
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- For a word in the letters of `X` all left legs of the coproduct lie in the parabolic part,
and the right legs other than `1` are words in these letters. -/
theorem comulOp_prod_E_parabolic {X : Set I} {J : List I} (hJ : ∀ l ∈ J, l ∈ X) :
    (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice C))
        J)) ∈ parabolicLeg q C X (J.map (RootDatum.rootLattice C).root).sum ∧
      (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
          C)) J)) - (List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) ⊗ₜ[k] (1 : (Uq k q
          (RootDatum.rootLattice C))) ∈ rightLeg q C X := by
  induction J using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, Algebra.TensorProduct.one_def,
      sub_self]
    refine ⟨Submodule.subset_span ⟨1, Submodule.subset_span ⟨[], by simp, ?_⟩, 1, rfl⟩,
      zero_mem _⟩
    simp [K_zero]
  | append_singleton J l ih =>
    obtain ⟨h1, h2⟩ := ih fun m hm => hJ m (List.mem_append_left _ hm)
    have hl : l ∈ X := hJ l (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hJ' : ∀ m ∈ J, m ∈ X := fun m hm => hJ m (List.mem_append_left _ hm)
    rw [comulOp_prod_E_snoc, List.map_append (f := (RootDatum.rootLattice C).root),
        List.map_singleton,
      List.sum_append, List.sum_singleton]
    refine ⟨add_mem (mem_parabolicLeg_mul_tmul_one h1 hl) (mem_parabolicLeg_mul_tmul_E h1 l), ?_⟩
    have key : (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
        (RootDatum.rootLattice C)) J)) * (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q
        (RootDatum.rootLattice C)))) +
          (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
              (RootDatum.rootLattice C)) J)) * (K k q (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q (RootDatum.rootLattice C) l) -
          (List.prod (List.map (E k q (RootDatum.rootLattice C)) (J ++ [l]))) ⊗ₜ[k] (1 : (Uq k q
              (RootDatum.rootLattice C))) =
        ((comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
            C)) J)) - (List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C)))) * (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C)))) +
          ((comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
              (RootDatum.rootLattice C)) J)) - (List.prod (List.map (E k q (RootDatum.rootLattice
              C)) J)) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) *
            (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q
                (RootDatum.rootLattice C) l) +
          ((List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) * K k q
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l)) ⊗ₜ[k] (List.prod
              (List.map (E k q (RootDatum.rootLattice C)) [l])) := by
      simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, one_mul]
      abel
    rw [key]
    exact add_mem (add_mem (mem_rightLeg_mul_tmul_one h2 _) (mem_rightLeg_mul_tmul_E h2 _ hl))
      (Submodule.subset_span ⟨_, [l], fun m hm => by rwa [List.mem_singleton.mp hm], by simp, rfl⟩)

/-- The coproduct of a word with one letter `i` outside `X`: a left leg that is outside the
parabolic part has a right leg made of letters of `X`. -/
theorem comulOp_prod_E_sub_mem {X : Set I} (i : I) {J₁ J₂ : List I} (h₁ : ∀ l ∈ J₁, l ∈ X)
    (h₂ : ∀ l ∈ J₂, l ∈ X) :
    (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice C))
        (J₁ ++ i :: J₂))) - (List.prod (List.map (E k q (RootDatum.rootLattice C)) (J₁ ++ i ::
        J₂))) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) ∈
      parabolicLeg q C X ((J₁ ++ i :: J₂).map (RootDatum.rootLattice C).root).sum ⊔ rightLeg q C X
          := by
  induction J₂ using List.reverseRecOn with
  | nil =>
    obtain ⟨hP, hR⟩ := comulOp_prod_E_parabolic (q := q) (C := C) h₁
    have key : (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
        (RootDatum.rootLattice C)) (J₁ ++ [i]))) - (List.prod (List.map (E k q
        (RootDatum.rootLattice C)) (J₁ ++ [i]))) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) =
        (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
            C)) J₁)) * (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E
            k q (RootDatum.rootLattice C) i) +
          ((comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
              (RootDatum.rootLattice C)) J₁)) - (List.prod (List.map (E k q (RootDatum.rootLattice
              C)) J₁)) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) * (E k q
              (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) := by
      rw [comulOp_prod_E_snoc]
      simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, one_mul]
      abel
    rw [key]
    refine Submodule.add_mem_sup ?_ (mem_rightLeg_mul_tmul_one hR _)
    have := mem_parabolicLeg_mul_tmul_E hP i
    simpa using this
  | append_singleton J₂ l ih =>
    have hl : l ∈ X := h₂ l (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    specialize ih fun m hm => h₂ m (List.mem_append_left _ hm)
    rw [← List.cons_append, ← List.append_assoc]
    set J := J₁ ++ i :: J₂
    have key : (comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
        (RootDatum.rootLattice C)) (J ++ [l]))) - (List.prod (List.map (E k q
        (RootDatum.rootLattice C)) (J ++ [l]))) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) =
        ((comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q (RootDatum.rootLattice
            C)) J)) - (List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C)))) * (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q
            (RootDatum.rootLattice C)))) +
          ((comulOp k q (RootDatum.rootLattice C)) (List.prod (List.map (E k q
              (RootDatum.rootLattice C)) J)) - (List.prod (List.map (E k q (RootDatum.rootLattice
              C)) J)) ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) *
            (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q
                (RootDatum.rootLattice C) l) +
          ((List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) * K k q
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l)) ⊗ₜ[k] (List.prod
              (List.map (E k q (RootDatum.rootLattice C)) [l])) := by
      rw [comulOp_prod_E_snoc]
      simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, one_mul]
      abel
    rw [key, List.map_append (f := (RootDatum.rootLattice C).root), List.map_singleton,
        List.sum_append,
      List.sum_singleton]
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Submodule.mem_sup.mp ih
    rw [← hz, add_mul, add_mul]
    refine add_mem (add_mem (Submodule.add_mem_sup ?_ ?_) (Submodule.add_mem_sup ?_ ?_))
      (Submodule.mem_sup_right
        (Submodule.subset_span
          ⟨_, [l], fun m hm => by rwa [List.mem_singleton.mp hm], by simp, rfl⟩))
    · exact mem_parabolicLeg_mul_tmul_one hz₁ hl
    · exact mem_rightLeg_mul_tmul_one hz₂ _
    · exact mem_parabolicLeg_mul_tmul_E hz₁ l
    · exact mem_rightLeg_mul_tmul_E hz₂ _ hl

end legs

section der

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C)
include hq hker

theorem derRU_one_eq_zero (j : I) : derRU q (RootDatum.rootLattice C) j (1 : (Uq k q
    (RootDatum.rootLattice C))) = 0 := by
  have h : Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (Finsupp.single [] 1) = (1 : (Uq k
      q (RootDatum.rootLattice C))) := by
    rw [Words.eval_single, one_smul, List.map_nil, List.prod_nil]
  rw [← h, derRU_eval hq hker, Words.derR_single]
  simp [Words.derRWord]

/-- The skew derivation `derR j` is the part of the coproduct with right leg `E_j`. -/
theorem map_derRU_comulOp (j : I) {u : (Uq k q (RootDatum.rootLattice C))} (hu : u ∈ posSub q
    (RootDatum.rootLattice C)) :
    TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) ((comulOp k q
        (RootDatum.rootLattice C)) u) =
      (comulOp k q (RootDatum.rootLattice C)) (derRU q (RootDatum.rootLattice C) j u) * (K k q
          (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ⊗ₜ[k] (1 : (Uq k q
          (RootDatum.rootLattice C)))) := by
  have hone : ∀ (b : (Uq k q (RootDatum.rootLattice C))) (z : (Uq k q (RootDatum.rootLattice C))
      ⊗[k] (Uq k q (RootDatum.rootLattice C))),
      TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) (z * b ⊗ₜ[k] (1 : (Uq k
          q (RootDatum.rootLattice C)))) =
        TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) z * b ⊗ₜ[k] (1 : (Uq k
            q (RootDatum.rootLattice C))) := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  have hE : ∀ (b : (Uq k q (RootDatum.rootLattice C))) (l : I) (z : (Uq k q (RootDatum.rootLattice
      C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))), z ∈ posLeg q C →
      TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) (z * b ⊗ₜ[k] E k q
          (RootDatum.rootLattice C) l) =
        (if l = j then z * b ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) else 0) +
          ((q ^ C.pairing j l : kˣ) : k) •
            (TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) z * b ⊗ₜ[k] E k q
                (RootDatum.rootLattice C) l) := by
    intro b l z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, v, hv, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        derRU_mul_E hq hker j l hv, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        mul_one]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [add_mul, map_add, hx, hy, smul_add]
      split_ifs <;> abel
    | smul r x _ hx =>
      rw [smul_mul_assoc, map_smul, hx, map_smul, smul_add, smul_mul_assoc,
        smul_comm r _ (_ * _), smul_mul_assoc, smul_ite, smul_zero]
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | single J r =>
    rw [Words.eval_single, map_smul, map_smul, map_smul, map_smul, smul_mul_assoc]
    congr 1
    induction J using List.reverseRecOn with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, Algebra.TensorProduct.one_def,
        TensorProduct.map_tmul, derRU_one_eq_zero hq hker, TensorProduct.tmul_zero, map_zero,
        zero_mul]
    | append_singleton J l ih =>
      have hJ := prod_E_mem_posSub (q := q) (C := C) J
      rw [comulOp_prod_E_snoc, map_add, hone, hE _ _ _ (comulOp_prod_E_mem_posLeg J), ih,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        derRU_mul_E hq hker j l hJ, map_add, map_smul, map_mul, comulOp_E, add_mul]
      have hpair : (RootDatum.rootLattice C).pairing l ((RootDatum.rootLattice C).root j) =
          C.pairing j l := by
        rw [(RootDatum.rootLattice C).pairing_root]; rfl
      have e1 : (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ⊗ₜ[k] (1 : (Uq
          k q (RootDatum.rootLattice C)))) * (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q
          (RootDatum.rootLattice C)))) =
          ((q ^ C.pairing j l : kˣ) : k) •
            ((E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) *
                (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ⊗ₜ[k] (1 : (Uq
                k q (RootDatum.rootLattice C))))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          K_mul_E_eq, hpair, TensorProduct.smul_tmul']
      have e2 : (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ⊗ₜ[k] (1 : (Uq
          k q (RootDatum.rootLattice C)))) *
            (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q
                (RootDatum.rootLattice C) l) =
          (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k q
              (RootDatum.rootLattice C) l) *
            (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) ⊗ₜ[k] (1 : (Uq k q
                (RootDatum.rootLattice C)))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_K,
          K_mul_K, add_comm, one_mul, mul_one]
      rw [mul_assoc _ _ (E k q (RootDatum.rootLattice C) l ⊗ₜ[k] (1 : (Uq k q
          (RootDatum.rootLattice C)))), e1,
        mul_assoc _ _ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root l) ⊗ₜ[k] E k
            q (RootDatum.rootLattice C) l), e2]
      split_ifs with h
      · subst h
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add, ← mul_assoc]
        abel
      · simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add, ← mul_assoc,
          map_zero, zero_mul, zero_add]

/-- An element of `U⁺` without constant term that is killed by every `derR j` vanishes. -/
theorem eval_eq_zero_of_forall_derRU_eq_zero {x : List I →₀ k} (h0 : x [] = 0)
    (h : ∀ j, derRU q (RootDatum.rootLattice C) j (Words.eval (k := k) (E k q
        (RootDatum.rootLattice C)) x) = 0) :
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 := by
  rw [hker, Words.mem_radical]
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single J r =>
    rcases List.eq_nil_or_concat J with rfl | ⟨J', l, rfl⟩
    · rw [Words.form_apply_nil, h0, mul_zero]
    · rw [List.concat_eq_append, ← Words.snocR_single, Words.form_apply_snocR]
      have hl := h l
      rw [derRU_eval hq hker, hker, Words.mem_radical] at hl
      rw [hl, mul_zero]

/-- If `u` in `U⁺` has degree `μ ∈ α_i + ℕX`, `i ∉ X`, and is killed by the `derR j`, `j ∈ X`,
then all left legs of `Δ u - u ⊗ 1` lie in the parabolic part. -/
theorem comulOp_sub_mem_parabolicLeg {X : Set I} {i : I} (hi : i ∉ X) {u : (Uq k q
    (RootDatum.rootLattice C))}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ} (hμ : u ∈ gradedPart k q
        (RootDatum.rootLattice C) μ) (hμi : μ i = 1)
    (hμo : ∀ l ∉ X, l ≠ i → μ l = 0) (hder : ∀ j ∈ X, derRU q (RootDatum.rootLattice C) j u = 0) :
    (comulOp k q (RootDatum.rootLattice C)) u - u ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C))) ∈
        parabolicLeg q C X μ := by
  classical
  by_cases hu0 : u = 0
  · simp [hu0]
  obtain ⟨ν, x, hx, hxu, hν⟩ := exists_wt_lift hu hμ hu0
  have hmem : (comulOp k q (RootDatum.rootLattice C)) u - u ⊗ₜ[k] (1 : (Uq k q
      (RootDatum.rootLattice C))) ∈ parabolicLeg q C X μ ⊔ rightLeg q C X := by
    rw [← hxu]
    clear hxu hu hμ hder hu0
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, hJ, rfl⟩ := hy
      simp only [Set.mem_ofPred_eq] at hJ
      rw [Words.eval_single, one_smul]
      have hsum : (J.map (RootDatum.rootLattice C).root).sum = μ := by rw [← hν, ← hJ]; rfl
      have happ : ∀ (l : I) (L : List I),
          (L.map (RootDatum.rootLattice C).root).sum l = (L.count l : ℤ) := by
        intro l L
        induction L with
        | nil => simp
        | cons m L ih =>
          rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons]
          by_cases hml : m = l
          · subst hml; simp [LatticeDatum.rootLattice_root, add_comm]
          · simp [LatticeDatum.rootLattice_root, hml]
      have hcount : J.count i = 1 := by
        have := happ i J
        rw [hsum, hμi] at this
        exact_mod_cast this.symm
      have hcount0 : ∀ l ∉ X, l ≠ i → J.count l = 0 := by
        intro l hl hli
        have := happ l J
        rw [hsum, hμo l hl hli] at this
        exact_mod_cast this.symm
      obtain ⟨J₁, J₂, rfl⟩ := List.append_of_mem
        (List.count_pos_iff.mp (by rw [hcount]; exact Nat.one_pos))
      rw [List.count_append, List.count_cons_self] at hcount
      have hX : ∀ l, l ∈ J₁ ∨ l ∈ J₂ → l ∈ X := by
        intro l hl
        by_contra hlX
        by_cases hli : l = i
        · subst hli
          rcases hl with h | h <;>
            have := List.count_pos_iff.mpr h <;> omega
        · have h0 := hcount0 l hlX hli
          rw [List.count_eq_zero] at h0
          exact h0 (List.mem_append.mpr (hl.imp_right (List.mem_cons_of_mem _)))
      rw [← hsum]
      exact comulOp_prod_E_sub_mem i (fun l hl => hX l (Or.inl hl)) fun l hl => hX l (Or.inr hl)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add, TensorProduct.add_tmul, add_sub_add_comm]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [map_smul, map_smul, ← TensorProduct.smul_tmul', ← smul_sub]
      exact Submodule.smul_mem _ _ ha
  obtain ⟨zP, hzP, zR, hzR, hz⟩ := Submodule.mem_sup.mp hmem
  set P := parabolicPart q C X μ
  set π : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q (RootDatum.rootLattice C)) →ₗ[k] ((Uq k q
      (RootDatum.rootLattice C)) ⧸ P) ⊗[k] (Uq k q (RootDatum.rootLattice C)) := LinearMap.rTensor
      (Uq k q (RootDatum.rootLattice C)) P.mkQ
  have hπP : ∀ (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] (Uq k q (RootDatum.rootLattice C))), ∀
      z ∈ parabolicLeg q C X μ,
      π (TensorProduct.map LinearMap.id f z) = 0 := by
    intro f z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, v, rfl⟩ := hy
      have h0 : P.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ha
      simp [π, h0]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  -- the right legs outside `X` and in `X` are killed
  have hD : ∀ j, π (TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) zR) = 0 :=
      by
    intro j
    by_cases hj : j ∈ X
    · have hzR' : zR = ((comulOp k q (RootDatum.rootLattice C)) u - u ⊗ₜ[k] (1 : (Uq k q
        (RootDatum.rootLattice C)))) - zP := by rw [← hz]; abel
      simp [hzR', map_derRU_comulOp hq hker j hu, hder j hj, derRU_one_eq_zero hq hker,
        hπP _ _ hzP]
    · suffices TensorProduct.map LinearMap.id (derRU q (RootDatum.rootLattice C) j) zR = 0 by rw
        [this, map_zero]
      clear hz
      induction hzR using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, J, hJ, -, rfl⟩ := hy
        have h1 : (List.prod (List.map (E k q (RootDatum.rootLattice C)) J)) = Words.eval (k := k)
            (E k q (RootDatum.rootLattice C)) (Finsupp.single J 1) := by
          rw [Words.eval_single, one_smul]
        rw [TensorProduct.map_tmul, h1, derRU_eval hq hker, Words.derR_single,
          Words.derRWord_eq_zero q C fun h => hj (hJ j h)]
        simp
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => simp [ha]
  -- a functional on the left leg sends `zR` to a word combination without constant term
  have hπR : π zR = 0 := by
    let b := Module.Free.chooseBasis k ((Uq k q (RootDatum.rootLattice C)) ⧸ P)
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    ext m
    have hcomm : ∀ (f : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] (Uq k q (RootDatum.rootLattice
        C))) (z : (Uq k q (RootDatum.rootLattice C)) ⊗[k] (Uq k q (RootDatum.rootLattice C))),
        TensorProduct.equivFinsuppOfBasisLeft b (π (TensorProduct.map LinearMap.id f z)) m =
          f (TensorProduct.equivFinsuppOfBasisLeft b (π z) m) := by
      intro f z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [π]
      | add a c ha hc => simp [ha, hc]
    obtain ⟨y, hy0, hy⟩ : ∃ y : List I →₀ k, y [] = 0 ∧
        Words.eval (k := k) (E k q (RootDatum.rootLattice C)) y =
          TensorProduct.equivFinsuppOfBasisLeft b (π zR) m := by
      clear hD hz
      induction hzR using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, J, -, hne, rfl⟩ := hz
        refine ⟨Finsupp.single J (b.repr (P.mkQ a) m), by simp [hne], ?_⟩
        rw [Words.eval_single]
        simp [π]
      | zero => exact ⟨0, rfl, by simp⟩
      | add a c _ _ ha hc =>
        obtain ⟨ya, hya0, hya⟩ := ha
        obtain ⟨yc, hyc0, hyc⟩ := hc
        exact ⟨ya + yc, by simp [hya0, hyc0], by simp [hya, hyc]⟩
      | smul r a _ ha =>
        obtain ⟨ya, hya0, hya⟩ := ha
        exact ⟨r • ya, by simp [hya0], by simp [hya]⟩
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← hy]
    refine eval_eq_zero_of_forall_derRU_eq_zero hq hker hy0 fun j => ?_
    rw [hy, ← hcomm, hD, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hrange : zR ∈ LinearMap.range (LinearMap.rTensor (Uq k q (RootDatum.rootLattice C))
      P.subtype) :=
    (rTensor_exact (Uq k q (RootDatum.rootLattice C)) (LinearMap.exact_subtype_mkQ P)
        P.mkQ_surjective zR).mp hπR
  rw [← hz]
  refine add_mem hzP ?_
  obtain ⟨t, rfl⟩ := hrange
  clear hzR hz hD hπR
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    exact Submodule.subset_span ⟨a, a.2, v, by simp⟩
  | add a c ha hc => rw [map_add]; exact add_mem ha hc

end der

end QuantumGroup.Uq
