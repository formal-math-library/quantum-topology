/-
Elements of the positive part with prescribed skew derivatives.
-/
import Canon.Lemmas.QuantumGroup.PBW.Graded
import Canon.Lemmas.QuantumGroup.PBW.PosForm
import Canon.Lemmas.QuantumGroup.SerrePresentation

/-!
# Elements with prescribed skew derivatives

Let `U` be the quantum group of a root lattice, with `q` no root of unity and the radical of the
form on words killed in `U⁺`.  Given a degree `μ ≠ 0` and elements `A i`, `A' i` of `U⁺` of degree
`μ - α_i`, there is exactly one `x` in `U⁺` of degree `μ` with `derR i x = A i` and
`derL i x = A' i` as soon as `derR i (A' j) = derL j (A i)` and a Serre condition holds
(Balagović and Kolb's criterion for the quasi-K-matrix).

The element is found through the functional `z θ_i ↦ c_i (z⁺, A i)` on words: it equals
`θ_i z ↦ c_i (z⁺, A' i)`, so it kills every proper multiple of a Serre element, and the Serre
condition is that it kills the Serre elements themselves, which matters only in their degree.

## Main definitions

* `Words.serreWords`: the Serre element in the space of words.
* `Uq.skewFunctional`: the functional `z θ_i ↦ c_i (z⁺, A i)`.

## Main results

* `Uq.existsUnique_skewSystem`: existence and uniqueness.
* `Uq.skewFunctional_consL`: the functional is `θ_i z ↦ c_i (z⁺, A' i)` as well.
* `Uq.eq_zero_of_mem_gradedPart_of_derRU_eq_zero`: an element of nonzero degree killed by every
  `derR i` vanishes.
-/

namespace QuantumGroup

namespace Words

open Finsupp

variable {I : Type*} {k : Type*} [Field k]

/-- The quantum Serre element of `i` and `j` as a combination of words. -/
noncomputable def serreWords (q : kˣ) (C : CartanDatum I) (i j : I) : List I →₀ k :=
  ∑ l ∈ Finset.range (C.serreExp i j + 1),
    single (List.replicate (C.serreExp i j - l) i ++ j :: List.replicate l i)
      ((-1 : k) ^ l * qBinomial (q ^ C.d i) (C.serreExp i j) l)

/-- The Serre element evaluates to the quantum Serre expression. -/
theorem eval_serreWords {A : Type*} [Ring A] [Algebra k A] (q : kˣ) (C : CartanDatum I)
    (a : I → A) (i j : I) :
    eval (k := k) a (serreWords q C i j) =
      qSerre k (q ^ C.d i) (C.serreExp i j) (a i) (a j) := by
  rw [serreWords, map_sum, qSerre]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_single, List.map_append, List.map_cons, List.map_replicate, List.map_replicate,
    List.prod_append, List.prod_cons, List.prod_replicate, List.prod_replicate, ← mul_assoc]

/-- Evaluation of a sum of words as a noncommutative polynomial. -/
theorem lift_eval_ι {A : Type*} [Ring A] [Algebra k A] (a : I → A) (x : List I →₀ k) :
    FreeAlgebra.lift k a (eval (k := k) (FreeAlgebra.ι k) x) = eval (k := k) a x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single w c =>
    rw [eval_single, eval_single, map_smul, map_list_prod, List.map_map]
    congr 3
    funext i
    simp

/-- Evaluation of a sum of words between two given words. -/
theorem eval_lmapDomain {A : Type*} [Ring A] [Algebra k A] (a : I → A) (u v : List I)
    (x : List I →₀ k) :
    eval (k := k) a (lmapDomain k k (fun w => u ++ w ++ v) x) =
      (u.map a).prod * eval (k := k) a x * (v.map a).prod := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add, add_mul]
  | single w c =>
    rw [lmapDomain_apply, mapDomain_single, eval_single, eval_single, List.map_append,
      List.map_append, List.prod_append, List.prod_append, mul_smul_comm, smul_mul_assoc]

/-- A functional on words that kills the multiples of the Serre elements kills whatever vanishes
at the generators `E i`. -/
theorem apply_eq_zero_of_eval_E_eq_zero {Λ : Type*} [AddCommGroup Λ] {q : kˣ} {C : CartanDatum I}
    (R : LatticeDatum C Λ) (f : (List I →₀ k) →ₗ[k] k)
    (hf : ∀ i j, i ≠ j → ∀ u v : List I,
      f (lmapDomain k k (fun w => u ++ w ++ v) (serreWords q C i j)) = 0)
    {x : List I →₀ k} (hx : eval (k := k) (Uq.E k q R) x = 0) : f x = 0 := by
  classical
  -- words act on functionals by translation from the right
  let ρ : I → Module.End k ((List I →₀ k) →ₗ[k] k) := fun i => LinearMap.lcomp k k (snocR i)
  have hρ : ∀ (w : List I) (g : (List I →₀ k) →ₗ[k] k) (y : List I →₀ k),
      (w.map ρ).prod g y = g (lmapDomain k k (fun z => [] ++ z ++ w) y) := by
    intro w
    induction w with
    | nil =>
      intro g y
      rw [List.map_nil, List.prod_nil, Module.End.one_apply, lmapDomain_apply]
      simp only [List.nil_append, List.append_nil]
      exact congrArg g mapDomain_id.symm
    | cons i w ih =>
      intro g y
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      show (w.map ρ).prod g (snocR i y) = _
      rw [ih, snocR, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]
      congr 2
      funext z
      simp
  have hev : ∀ (s : List I →₀ k) (g : (List I →₀ k) →ₗ[k] k) (u : List I),
      eval (k := k) ρ s g (single u 1) = g (lmapDomain k k (fun z => u ++ z ++ []) s) := by
    intro s g u
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht, map_add, map_add]
    | single w c =>
      rw [eval_single, LinearMap.smul_apply, LinearMap.smul_apply, hρ, lmapDomain_apply,
        lmapDomain_apply, mapDomain_single, mapDomain_single, ← map_smul, smul_single,
        smul_eq_mul, mul_one]
      simp
  -- the functionals killed by the Serre elements after every translation
  let V : Submodule k ((List I →₀ k) →ₗ[k] k) :=
    ⨅ (v : List I) (i : I) (j : I) (_ : i ≠ j),
      LinearMap.ker (eval (k := k) ρ (serreWords q C i j) * (v.map ρ).prod)
  have hV : ∀ g, g ∈ V ↔ ∀ (v : List I) (i j : I), i ≠ j →
      eval (k := k) ρ (serreWords q C i j) ((v.map ρ).prod g) = 0 := fun g => by
    simp [V, Submodule.mem_iInf, Module.End.mul_apply]
  have hinv : ∀ i, ∀ g ∈ V, ρ i g ∈ V := by
    intro l g hg
    rw [hV] at hg ⊢
    intro v i j hij
    have h := hg (v ++ [l]) i j hij
    rwa [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Module.End.mul_apply] at h
  let ρV : I → Module.End k V := fun i => (ρ i).restrict (hinv i)
  have hres : ∀ (p : FreeAlgebra k I) (g : V),
      ((FreeAlgebra.lift k ρV p g : V) : (List I →₀ k) →ₗ[k] k) =
        FreeAlgebra.lift k ρ p (g : (List I →₀ k) →ₗ[k] k) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => intro g; simp [Module.algebraMap_end_apply]
    | grade1 i => intro g; simp [ρV]
    | mul a b ha hb => intro g; rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        ha, hb]
    | add a b ha hb => intro g; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        Submodule.coe_add, ha, hb]
  have hserre : ∀ ⦃a b : FreeAlgebra k I⦄, Uq.SerreRel k q C a b →
      FreeAlgebra.lift k ρV a = FreeAlgebra.lift k ρV b := by
    rintro a b ⟨i, j, hij, rfl, rfl⟩
    rw [map_zero]
    refine LinearMap.ext fun g => Subtype.ext ?_
    rw [hres, map_qSerre (B := Module.End k ((List I →₀ k) →ₗ[k] k)), FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply, ← eval_serreWords]
    simpa using (hV _).1 g.2 [] i j hij
  have hfV : f ∈ V := by
    rw [hV]
    intro v i j hij
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    show eval (k := k) ρ (serreWords q C i j) ((v.map ρ).prod f) (single u 1) = 0
    rw [hev, hρ, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp, ← lmapDomain_apply k k]
    convert hf i j hij u v using 3
    refine congrArg (lmapDomain k k) (funext fun z => ?_)
    simp
  -- the element as a noncommutative polynomial acts by zero on `f`
  have hmk : RingQuot.mkAlgHom k (Uq.SerreRel k q C) (eval (k := k) (FreeAlgebra.ι k) x) = 0 := by
    rw [← Uq.lift_E_eq_zero_iff k q R, lift_eval_ι, hx]
  have hzero := congrArg (RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ρV, hserre⟩) hmk
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at hzero
  have h := hres (eval (k := k) (FreeAlgebra.ι k) x) ⟨f, hfV⟩
  rw [hzero, lift_eval_ι (A := Module.End k ((List I →₀ k) →ₗ[k] k))] at h
  have h' : eval (k := k) ρ x f (single [] 1) = 0 := by
    rw [← h]
    simp
  rw [hev, lmapDomain_apply] at h'
  rwa [show (fun z : List I => [] ++ z ++ []) = id by funext z; simp, mapDomain_id] at h'

end Words

namespace Uq

open Words

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The functional on words `z θ_i ↦ c_i (z⁺, A i)`, zero on the empty word. -/
noncomputable def skewFunctional (A : I → Uq k q (RootDatum.rootLattice C)) :
    (List I →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun w =>
    if h : w = [] then 0 else Words.cst q C (w.getLast h) *
      posForm q (RootDatum.rootLattice C)
        (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (Finsupp.single w.dropLast 1))
        (A (w.getLast h))

variable {A A' : I → Uq k q (RootDatum.rootLattice C)} {μ : I →₀ ℤ}

/-- The value of the functional on a right multiple of a letter. -/
theorem skewFunctional_snocR (i : I) (x : List I →₀ k) :
    skewFunctional A (Words.snocR i x) = Words.cst q C i *
      posForm q (RootDatum.rootLattice C)
        (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x) (A i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, LinearMap.add_apply, mul_add]
  | single w c =>
    rw [Words.snocR_single, skewFunctional, Finsupp.linearCombination_single,
      dif_neg (by simp), List.getLast_append_singleton, List.dropLast_concat,
      show Finsupp.single w c = c • Finsupp.single w 1 by simp, map_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hq hrad

/-- Words of another degree are orthogonal to a homogeneous element of the positive part. -/
theorem posForm_eval_single_eq_zero {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) {w : List I}
    (hw : (w.map (RootDatum.rootLattice C).root).sum ≠ μ) (c : k) :
    posForm q (RootDatum.rootLattice C)
      (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (Finsupp.single w c)) u = 0 := by
  by_cases h0 : u = 0
  · rw [h0, map_zero]
  obtain ⟨ν, x, hx, rfl, rfl⟩ := exists_wt_lift hu hμ h0
  rw [posForm_eval (eval_E_eq_zero_iff hq hrad)]
  refine Words.form_eq_zero_of_wt_ne q C (Words.single_mem_wt w c) hx fun h => hw ?_
  rw [← h, Multiset.map_coe, Multiset.sum_coe]

/-- An element of the positive part orthogonal to the positive part is zero. -/
theorem eq_zero_of_forall_posForm {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (h : ∀ w : List I, posForm q (RootDatum.rootLattice C)
      (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (Finsupp.single w 1)) u = 0) :
    u = 0 := by
  obtain ⟨z, rfl⟩ := hu
  refine hrad z ((Words.mem_radical q C).2 fun y => ?_)
  rw [Words.form_symm]
  have hz : (Words.form q C).flip z = 0 := Finsupp.lhom_ext' fun w => LinearMap.ext_ring <| by
    have h' := h w
    rw [posForm_eval (eval_E_eq_zero_iff hq hrad)] at h'
    simpa using h'
  exact LinearMap.congr_fun hz y

/-- An element of the positive part of nonzero degree killed by every `derR i` vanishes. -/
theorem eq_zero_of_mem_gradedPart_of_derRU_eq_zero {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (hμ : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) (hμ0 : μ ≠ 0)
    (h : ∀ i, derRU q (RootDatum.rootLattice C) i u = 0) : u = 0 := by
  refine eq_zero_of_forall_posForm hq hrad hu fun w => ?_
  rcases w.eq_nil_or_concat' with rfl | ⟨z, i, rfl⟩
  · exact posForm_eval_single_eq_zero hq hrad hu hμ (by simpa using hμ0.symm) 1
  · rw [← Words.snocR_single, Words.eval_snocR,
      posForm_mul_E (eval_E_eq_zero_iff hq hrad) hq i (LinearMap.mem_range_self _ _) hu, h,
      map_zero, mul_zero]

section system

variable (hA : ∀ i, A i ∈ posSub q (RootDatum.rootLattice C) ∧
    A i ∈ gradedPart k q (RootDatum.rootLattice C) (μ - Finsupp.single i 1))
include hA

/-- The functional vanishes on the words of degree other than `μ`. -/
theorem skewFunctional_single_eq_zero {w : List I}
    (hw : (w.map (RootDatum.rootLattice C).root).sum ≠ μ) (c : k) :
    skewFunctional A (Finsupp.single w c) = 0 := by
  rcases w.eq_nil_or_concat' with rfl | ⟨z, i, rfl⟩
  · simp [skewFunctional]
  · rw [← Words.snocR_single, skewFunctional_snocR,
      posForm_eval_single_eq_zero hq hrad (hA i).1 (hA i).2 (fun h => hw ?_), mul_zero]
    rw [List.map_append, List.sum_append, h]
    simp [LatticeDatum.rootLattice_root]

variable (hA' : ∀ i, A' i ∈ posSub q (RootDatum.rootLattice C) ∧
    A' i ∈ gradedPart k q (RootDatum.rootLattice C) (μ - Finsupp.single i 1))
  (hdiag : ∀ i, μ = Finsupp.single i 1 → A i = A' i)
  (hcompat : ∀ i j, derRU q (RootDatum.rootLattice C) i (A' j) =
    derLU q (RootDatum.rootLattice C) j (A i))
include hA' hdiag hcompat

/-- The value of the functional on a left multiple of a letter. -/
theorem skewFunctional_consL (i : I) (x : List I →₀ k) :
    skewFunctional A (Words.consL i x) = Words.cst q C i *
      posForm q (RootDatum.rootLattice C)
        (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x) (A' i) := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, LinearMap.add_apply, mul_add]
  | single w c =>
    rcases w.eq_nil_or_concat' with rfl | ⟨z, j, rfl⟩
    · have h : skewFunctional A (Words.consL i (Finsupp.single [] c)) = Words.cst q C i *
          posForm q (RootDatum.rootLattice C)
            (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) (Finsupp.single [] c))
            (A i) := by
        rw [Words.consL_single, ← skewFunctional_snocR, Words.snocR_single, List.nil_append]
      rw [h]
      by_cases hμ : μ = Finsupp.single i 1
      · rw [hdiag i hμ]
      · have h0 : ((([] : List I).map (RootDatum.rootLattice C).root).sum) ≠
            μ - Finsupp.single i 1 := fun h => hμ (sub_eq_zero.1 (by simpa using h.symm))
        rw [posForm_eval_single_eq_zero hq hrad (hA i).1 (hA i).2 h0,
          posForm_eval_single_eq_zero hq hrad (hA' i).1 (hA' i).2 h0]
    · rw [← Words.snocR_single, Words.consL_snocR, skewFunctional_snocR, Words.eval_consL,
        Words.eval_snocR, posForm_E_mul hker hq i (LinearMap.mem_range_self _ _) (hA j).1,
        posForm_mul_E hker hq j (LinearMap.mem_range_self _ _) (hA' i).1, hcompat j i]
      ring

/-- If the functional kills the Serre elements of degree `μ`, it kills whatever vanishes in
`U⁺`. -/
theorem skewFunctional_eq_zero_of_eval_eq_zero
    (hserre : ∀ i j, i ≠ j → C.serreExp i j • Finsupp.single i 1 + Finsupp.single j 1 = μ →
      skewFunctional A (Words.serreWords q C i j) = 0)
    {x : List I →₀ k} (hx : Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0) :
    skewFunctional A x = 0 := by
  refine Words.apply_eq_zero_of_eval_E_eq_zero (RootDatum.rootLattice C) _
    (fun i j hij u v => ?_) hx
  have hS : ∀ u v : List I, Words.eval (k := k) (E k q (RootDatum.rootLattice C))
      (Finsupp.lmapDomain k k (fun w => u ++ w ++ v) (Words.serreWords q C i j)) = 0 :=
    fun u v => by
    rw [Words.eval_lmapDomain, Words.eval_serreWords, qSerre_E hij, mul_zero, zero_mul]
  rcases v.eq_nil_or_concat' with rfl | ⟨v', l, rfl⟩
  · rcases u with _ | ⟨l, u⟩
    · rw [show (fun w : List I => [] ++ w ++ []) = id by funext w; simp,
        Finsupp.lmapDomain_id, LinearMap.id_apply]
      by_cases hμ : C.serreExp i j • Finsupp.single i 1 + Finsupp.single j 1 = μ
      · exact hserre i j hij hμ
      · rw [Words.serreWords, map_sum]
        refine Finset.sum_eq_zero fun m hm => skewFunctional_single_eq_zero hq hrad hA ?_ _
        rw [List.map_append, List.map_cons, List.map_replicate, List.map_replicate,
          List.sum_append, List.sum_cons, List.sum_replicate, List.sum_replicate,
          LatticeDatum.rootLattice_root, LatticeDatum.rootLattice_root, add_left_comm, ← add_nsmul,
          Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)), add_comm]
        exact hμ
    · have h : Finsupp.lmapDomain k k (fun w => l :: u ++ w ++ []) (Words.serreWords q C i j) =
          Words.consL l
            (Finsupp.lmapDomain k k (fun w => u ++ w ++ []) (Words.serreWords q C i j)) := by
        rw [Words.consL, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        rfl
      rw [h, skewFunctional_consL hq hrad hA hA' hdiag hcompat, hS, map_zero, LinearMap.zero_apply,
        mul_zero]
  · have h : Finsupp.lmapDomain k k (fun w => u ++ w ++ (v' ++ [l])) (Words.serreWords q C i j) =
        Words.snocR l
          (Finsupp.lmapDomain k k (fun w => u ++ w ++ v') (Words.serreWords q C i j)) := by
      rw [Words.snocR, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
      congr 1
      funext w
      simp
    rw [h, skewFunctional_snocR, hS, map_zero, LinearMap.zero_apply, mul_zero]

/-- There is exactly one element of `U⁺` of degree `μ ≠ 0` with prescribed compatible skew
derivatives that satisfy the Serre condition. -/
theorem existsUnique_skewSystem (hμ0 : μ ≠ 0)
    (hserre : ∀ i j, i ≠ j → C.serreExp i j • Finsupp.single i 1 + Finsupp.single j 1 = μ →
      skewFunctional A (Words.serreWords q C i j) = 0) :
    ∃! x : Uq k q (RootDatum.rootLattice C), x ∈ posSub q (RootDatum.rootLattice C) ∧
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ ∧
      (∀ i, derRU q (RootDatum.rootLattice C) i x = A i) ∧
      ∀ i, derLU q (RootDatum.rootLattice C) i x = A' i := by
  have hker := eval_E_eq_zero_iff hq hrad
  -- the functional is the form against an element of degree `μ`
  obtain ⟨x₀, hx₀g, hx₀⟩ : ∃ x₀ : List I →₀ k,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x₀ ∈
          gradedPart k q (RootDatum.rootLattice C) μ ∧
        ∀ w : List I, Words.form q C (Finsupp.single w 1) x₀ =
          skewFunctional A (Finsupp.single w 1) := by
    by_cases hν : ∃ ν : Multiset I, (ν.map (RootDatum.rootLattice C).root).sum = μ
    · obtain ⟨ν, hν⟩ := hν
      obtain ⟨n, b, b', hb, hb', -, hcong⟩ := Words.exists_dual_families q C ν
      have hmem : ∑ s, skewFunctional A (b' s) • b s ∈ Words.wt k ν :=
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hb s)
      refine ⟨∑ s, skewFunctional A (b' s) • b s, hν ▸ eval_E_mem_gradedPart q _ hmem, fun w => ?_⟩
      by_cases hwν : (w : Multiset I) = ν
      · have h := skewFunctional_eq_zero_of_eval_eq_zero hq hrad hA hA' hdiag hcompat hserre
          (hrad _ (hcong _ (hwν ▸ Words.single_mem_wt w 1)))
        rw [map_sub, sub_eq_zero, map_sum] at h
        rw [h, Words.form_symm, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      · rw [Words.form_eq_zero_of_wt_ne q C (Words.single_mem_wt w 1) hmem hwν,
          skewFunctional_single_eq_zero hq hrad hA (fun h => hwν (sum_map_root_injective C ?_))]
        simp only [Multiset.map_coe, Multiset.sum_coe, h, hν]
    · refine ⟨0, by simp, fun w => ?_⟩
      rw [map_zero, skewFunctional_single_eq_zero hq hrad hA
        (fun h => hν ⟨(w : Multiset I), by rw [Multiset.map_coe, Multiset.sum_coe, h]⟩)]
  set x : Uq k q (RootDatum.rootLattice C) :=
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x₀
  have hxp : x ∈ posSub q (RootDatum.rootLattice C) := LinearMap.mem_range_self _ _
  have hxf : ∀ y, posForm q (RootDatum.rootLattice C)
      (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) y) x = skewFunctional A y := by
    intro y
    rw [posForm_eval hker]
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, LinearMap.add_apply, hy, hz]
    | single w c =>
      rw [show Finsupp.single w c = c • Finsupp.single w 1 by simp, map_smul, map_smul,
        LinearMap.smul_apply, hx₀]
  have hderR : ∀ i, derRU q (RootDatum.rootLattice C) i x = A i := fun i => by
    refine sub_eq_zero.1 (eq_zero_of_forall_posForm hq hrad
      (Submodule.sub_mem _ (derRU_mem_posSub i x) (hA i).1) fun w => ?_)
    rw [map_sub, sub_eq_zero]
    refine mul_left_cancel₀ (Words.cst_ne_zero (C := C) hq i) ?_
    rw [← posForm_mul_E hker hq i (LinearMap.mem_range_self _ _) hxp, ← Words.eval_snocR, hxf,
      skewFunctional_snocR]
  have hderL : ∀ i, derLU q (RootDatum.rootLattice C) i x = A' i := fun i => by
    refine sub_eq_zero.1 (eq_zero_of_forall_posForm hq hrad
      (Submodule.sub_mem _ (derLU_mem_posSub i x) (hA' i).1) fun w => ?_)
    rw [map_sub, sub_eq_zero]
    refine mul_left_cancel₀ (Words.cst_ne_zero (C := C) hq i) ?_
    rw [← posForm_E_mul hker hq i (LinearMap.mem_range_self _ _) hxp, ← Words.eval_consL, hxf,
      skewFunctional_consL hq hrad hA hA' hdiag hcompat]
  refine ⟨x, ⟨hxp, hx₀g, hderR, hderL⟩, ?_⟩
  rintro y ⟨hyp, hyg, hy, -⟩
  exact sub_eq_zero.1 (eq_zero_of_mem_gradedPart_of_derRU_eq_zero hq hrad
    (Submodule.sub_mem _ hyp hxp)
    (Submodule.sub_mem _ hyg hx₀g) hμ0 fun i => by rw [map_sub, hy, hderR, sub_self])

end system

end Uq

end QuantumGroup
