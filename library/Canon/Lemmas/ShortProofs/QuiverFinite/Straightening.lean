/-
Spans of sorted monomials with bounded exponents.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

/-!
# Straightening

Let finitely many elements `x_u` with weights `g u` exchange up to terms that are shorter, or as
long and heavier, and let `x_u ^ ℓ` be such a combination.  Then the algebra they generate is
spanned by their sorted monomials with exponents below `ℓ`.  A list of such blocks, exchanged
linearly, gives the products of these monomials.

* `ShortProofs.QuiverFinite.higher`: the combinations of shorter or heavier words.
* `ShortProofs.QuiverFinite.adjoin_le_sortedSpan`: one block.
* `ShortProofs.QuiverFinite.adjoin_union_le_mul`: two blocks.
-/

noncomputable section

namespace ShortProofs.QuiverFinite

variable (C : Type*) [CommRing C] {A : Type*} [Ring A] [Algebra C A] {ι : Type*}
  (x : ι → A) (g : ι → ℕ)

/-- The span of the products of words shorter than `n`, or of length `n` and weight above `W`. -/
def higher (n W : ℕ) : Submodule C A :=
  Submodule.span C {a | ∃ w : List ι, (w.length < n ∨ w.length = n ∧ W < (w.map g).sum) ∧
    (w.map x).prod = a}

variable {C x g}

theorem prod_mem_higher {n W : ℕ} {w : List ι}
    (h : w.length < n ∨ w.length = n ∧ W < (w.map g).sum) :
    (w.map x).prod ∈ higher C x g n W :=
  Submodule.subset_span ⟨w, h, rfl⟩

/-- A product of two letters in the higher part of another. -/
theorem mul_mem_higher {u v : ι} {W : ℕ} (h : W < g u + g v) :
    x u * x v ∈ higher C x g 2 W := by
  simpa using prod_mem_higher (C := C) (x := x) (w := [u, v]) (.inr ⟨rfl, by simpa using h⟩)

/-- Scalars are shorter than any word. -/
theorem algebraMap_mem_higher {n W : ℕ} (hn : 0 < n) (c : C) :
    algebraMap C A c ∈ higher C x g n W := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using prod_mem_higher (C := C) (x := x) (g := g) (n := n) (W := W) (w := []) (.inl hn)

/-- Words multiply the higher parts. -/
theorem prod_mul_higher_mul_prod (a b : List ι) {n W : ℕ} {z : A} (hz : z ∈ higher C x g n W) :
    (a.map x).prod * z * (b.map x).prod ∈ higher C x g (a.length + n + b.length)
      ((a.map g).sum + W + (b.map g).sum) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
    refine prod_mem_higher ?_
    simp only [List.length_append, List.map_append, List.sum_append]
    omega
  | zero => simp
  | add y z _ _ hy hz => simpa [mul_add, add_mul] using add_mem hy hz
  | smul r z _ hz => simpa [mul_smul_comm, smul_mul_assoc] using Submodule.smul_mem _ r hz

/-- Words with the same letters agree up to a scalar and higher terms. -/
theorem perm_prod (hex : ∀ u v, ∃ c : C, x u * x v - c • (x v * x u) ∈ higher C x g 2 (g u + g v))
    {l l' : List ι} (h : l.Perm l') :
    ∃ c : C, (l.map x).prod - c • (l'.map x).prod ∈ higher C x g l.length (l.map g).sum := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons u _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c, ?_⟩
    simpa [mul_sub, mul_smul_comm, add_comm] using prod_mul_higher_mul_prod [u] [] hc
  | swap u v w =>
    obtain ⟨c, hc⟩ := hex v u
    refine ⟨c, ?_⟩
    simpa [sub_mul, smul_mul_assoc, mul_assoc, add_comm, add_left_comm, add_assoc] using
      prod_mul_higher_mul_prod [] w hc
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨c', hc'⟩ := ih₂
    refine ⟨c * c', ?_⟩
    rw [h₁.length_eq, (h₁.map g).sum_eq] at hc ⊢
    rw [mul_smul, ← sub_add_sub_cancel _ (c • _), ← smul_sub]
    exact add_mem hc (Submodule.smul_mem _ c hc')

/-- The sorted word with given multiplicities. -/
def sortedWord [Fintype ι] (m : ι → ℕ) : List ι :=
  Finset.univ.toList.flatMap fun u => List.replicate (m u) u

variable (C x) in
/-- The span of the sorted monomials with exponents below `ℓ`. -/
def sortedSpan [Fintype ι] (ℓ : ℕ) : Submodule C A :=
  Submodule.span C (Set.range fun m : ι → Fin ℓ => ((sortedWord fun u => (m u : ℕ)).map x).prod)

variable [Fintype ι]

theorem count_sortedWord [DecidableEq ι] (m : ι → ℕ) (u : ι) :
    (sortedWord m).count u = m u := by
  rw [sortedWord, List.count_flatMap, List.sum_map_eq_nsmul_single u]
  · simp [List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.2 (Finset.mem_univ u))]
  · intro v hv _
    simp [List.count_replicate, hv]

variable {ℓ : ℕ}

/-- Every word is a combination of sorted monomials with exponents below `ℓ`. -/
theorem prod_mem_sortedSpan
    (hex : ∀ u v, ∃ c : C, x u * x v - c • (x v * x u) ∈ higher C x g 2 (g u + g v))
    (hpow : ∀ u, x u ^ ℓ ∈ higher C x g ℓ (ℓ * g u)) (w : List ι) :
    (w.map x).prod ∈ sortedSpan C x ℓ := by
  classical
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ihn =>
    let G := Finset.univ.sup g
    have hG : ∀ w : List ι, (w.map g).sum ≤ w.length * G := fun w => by
      simpa using List.sum_le_card_nsmul (w.map g) G (fun a ha => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
        exact Finset.le_sup (Finset.mem_univ u))
    generalize hd : n * G - (w.map g).sum = d
    induction d using Nat.strong_induction_on generalizing w with
    | _ d ihd =>
      have hhigh : higher C x g n (w.map g).sum ≤ sortedSpan C x ℓ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨w', hw', rfl⟩
        rcases hw' with hlt | ⟨heq, hlt⟩
        · exact ihn _ hlt w' rfl
        · refine ihd _ ?_ w' heq rfl
          have := heq ▸ hG w'
          omega
      by_cases hbig : ∃ u, ℓ ≤ w.count u
      · obtain ⟨u, hu⟩ := hbig
        have hsub : (List.replicate ℓ u).Subperm w := List.subperm_ext_iff.2 fun v hv => by
          obtain rfl := List.eq_of_mem_replicate hv
          rwa [List.count_replicate_self]
        obtain ⟨rest, hrest⟩ : ∃ rest, w.Perm (List.replicate ℓ u ++ rest) := by
          obtain ⟨l, hl, hsl⟩ := hsub
          obtain ⟨rest, hr⟩ := hsl.exists_perm_append
          exact ⟨rest, hr.trans (hl.append_right rest)⟩
        obtain ⟨c, hc⟩ := perm_prod hex hrest
        rw [← sub_add_cancel (w.map x).prod (c • ((List.replicate ℓ u ++ rest).map x).prod)]
        refine add_mem (hhigh (hn ▸ hc)) (Submodule.smul_mem _ _ (hhigh ?_))
        have h := prod_mul_higher_mul_prod [] rest (hpow u)
        simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, List.sum_nil,
          zero_add] at h
        rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          ← hn, hrest.length_eq, (hrest.map g).sum_eq]
        simpa [List.map_replicate, List.sum_replicate] using h
      · rw [not_exists] at hbig
        let m : ι → Fin ℓ := fun u => ⟨w.count u, not_le.1 (hbig u)⟩
        have hperm : w.Perm (sortedWord fun u => (m u : ℕ)) :=
          List.perm_iff_count.2 fun u => by rw [count_sortedWord]
        obtain ⟨c, hc⟩ := perm_prod hex hperm
        rw [← sub_add_cancel (w.map x).prod (c • ((sortedWord fun u => (m u : ℕ)).map x).prod)]
        exact add_mem (hhigh (hn ▸ hc)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))

/-- **Straightening of one block.** -/
theorem adjoin_le_sortedSpan
    (hex : ∀ u v, ∃ c : C, x u * x v - c • (x v * x u) ∈ higher C x g 2 (g u + g v))
    (hpow : ∀ u, x u ^ ℓ ∈ higher C x g ℓ (ℓ * g u)) :
    Subalgebra.toSubmodule (Algebra.adjoin C (Set.range x)) ≤ sortedSpan C x ℓ := by
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro a ha
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure ha
  obtain ⟨w, rfl⟩ : ∃ w : List ι, w.map x = l := by
    clear ha
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons b l ih =>
      obtain ⟨u, hu⟩ := hl b List.mem_cons_self
      obtain ⟨w, hw⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      exact ⟨u :: w, by rw [List.map_cons, hu, hw]⟩
  exact prod_mem_sortedSpan hex hpow w

omit [Fintype ι] in
/-- **Two blocks**: if the generators of the second move linearly past those of the first, the two
generate the products of their algebras. -/
theorem adjoin_union_le_mul {S T : Set A}
    (h : ∀ y ∈ T, ∀ a ∈ S, y * a ∈ Submodule.span C (insert 1 S) * Submodule.span C (insert 1 T)) :
    Subalgebra.toSubmodule (Algebra.adjoin C (S ∪ T)) ≤
      Subalgebra.toSubmodule (Algebra.adjoin C S) *
        Subalgebra.toSubmodule (Algebra.adjoin C T) := by
  set P := Subalgebra.toSubmodule (Algebra.adjoin C S)
  set R := Subalgebra.toSubmodule (Algebra.adjoin C T)
  set V := Submodule.span C (insert 1 T)
  have hS : Submodule.span C (insert 1 S) ≤ P := Submodule.span_le.2
    (Set.insert_subset (Algebra.adjoin C S).one_mem Algebra.subset_adjoin)
  have hV : V ≤ R := Submodule.span_le.2
    (Set.insert_subset (Algebra.adjoin C T).one_mem Algebra.subset_adjoin)
  have hPP : P * P ≤ P := Submodule.mul_le.2 fun _ ha _ hb => (Algebra.adjoin C S).mul_mem ha hb
  have hRR : R * R ≤ R := Submodule.mul_le.2 fun _ ha _ hb => (Algebra.adjoin C T).mul_mem ha hb
  have h1P : (1 : A) ∈ P := (Algebra.adjoin C S).one_mem
  have h1R : (1 : A) ∈ R := (Algebra.adjoin C T).one_mem
  have hVP : ∀ v ∈ V, ∀ p ∈ P, v * p ∈ P * V := by
    intro v hv p hp
    revert v
    induction hp using Algebra.adjoin_induction with
    | mem a ha =>
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        rcases hv with rfl | hv
        · simpa using Submodule.mul_mem_mul (Algebra.subset_adjoin ha)
            (Submodule.subset_span (Set.mem_insert (1 : A) T) : (1 : A) ∈ V)
        · exact mul_le_mul' hS le_rfl (h v hv a ha)
      | zero => simp
      | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
      | smul r z _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hz
    | algebraMap r =>
      intro v hv
      rw [← Algebra.commutes, ← Algebra.smul_def, ← one_mul v]
      exact Submodule.smul_mem _ r (Submodule.mul_mem_mul h1P hv)
    | add y z _ _ hy hz => intro v hv; rw [mul_add]; exact add_mem (hy v hv) (hz v hv)
    | mul y z _ _ hy hz =>
      intro v hv
      have hyz : P * V * Submodule.span C {z} ≤ P * V := by
        rw [mul_assoc]
        refine (mul_le_mul' le_rfl (Submodule.mul_le.2 fun v hv w hw => ?_)).trans
          ((mul_assoc P P V).symm.le.trans (mul_le_mul' hPP le_rfl))
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r (hz v hv)
      rw [← mul_assoc]
      exact hyz (Submodule.mul_mem_mul (hy v hv) (Submodule.mem_span_singleton_self z))
  have hRP : ∀ r ∈ R, ∀ p ∈ P, r * p ∈ P * R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem b hb =>
      exact fun p hp => (mul_le_mul' le_rfl hV : P * V ≤ P * R)
        (hVP b (Submodule.subset_span (Set.mem_insert_of_mem _ hb)) p hp)
    | algebraMap c =>
      exact fun p hp => by
        rw [← Algebra.smul_def, ← mul_one p]
        exact Submodule.smul_mem _ c (Submodule.mul_mem_mul hp h1R)
    | add y z _ _ hy hz => exact fun p hp => by rw [add_mul]; exact add_mem (hy p hp) (hz p hp)
    | mul y z _ _ hy hz =>
      intro p hp
      have hyz : Submodule.span C {y} * (P * R) ≤ P * R := by
        rw [← mul_assoc]
        refine (mul_le_mul' (Submodule.mul_le.2 fun w hw p hp => ?_) le_rfl).trans
          ((mul_assoc P R R).le.trans (mul_le_mul' le_rfl hRR))
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c (hy p hp)
      rw [mul_assoc]
      exact hyz (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self y) (hz p hp))
  have hmul : P * R * (P * R) ≤ P * R := by
    calc P * R * (P * R) = P * (R * P) * R := by simp only [mul_assoc]
      _ ≤ P * (P * R) * R :=
        mul_le_mul' (mul_le_mul' le_rfl (Submodule.mul_le.2 hRP)) le_rfl
      _ = P * P * (R * R) := by simp only [mul_assoc]
      _ ≤ P * R := mul_le_mul' hPP hRR
  let B : Subalgebra C A := (P * R).toSubalgebra
    (by simpa using Submodule.mul_mem_mul h1P h1R)
    fun a b ha hb => hmul (Submodule.mul_mem_mul ha hb)
  have hB : Algebra.adjoin C (S ∪ T) ≤ B := Algebra.adjoin_le (Set.union_subset
    (fun a ha => show a ∈ P * R by
      simpa using Submodule.mul_mem_mul (Algebra.subset_adjoin ha : a ∈ P) h1R)
    fun b hb => show b ∈ P * R by
      simpa using Submodule.mul_mem_mul h1P (Algebra.subset_adjoin hb : b ∈ R))
  exact fun a ha => hB ha

end ShortProofs.QuiverFinite

end
