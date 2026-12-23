/-
Acyclicity of joins of simplicial complexes.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Chains
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Module

/-!
# Joins

The join of two complexes on complementary sets of vertices, cut out by a predicate `p`, is
acyclic to the sum of their lengths: a join of an `a`-acyclic and a `b`-acyclic complex is
`(a + b + 2)`-acyclic.
-/

namespace StableMappingClass.Acyclic

variable {V : Type*}

/-- The grading sign: `(-1)` to the length of each list. -/
noncomputable def eps : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun l => Finsupp.single l ((-1) ^ l.length)

/-- The sign on a single list. -/
theorem eps_single (l : List V) :
    eps (Finsupp.single l 1) = (-1 : ℤ) ^ l.length • Finsupp.single l 1 := by
  simp [eps, Finsupp.linearCombination_single, Finsupp.smul_single]

/-- The sign anticommutes with cones. -/
theorem eps_cone (a : V) (x : List V →₀ ℤ) : eps (cone a x) = - cone a (eps x) :=
  LinearMap.congr_fun (hom_ext (f := eps ∘ₗ cone a) (g := -(cone a ∘ₗ eps)) fun l => by
    simp [eps_single, pow_succ]) x

/-- Concatenation of chains, as a bilinear map. -/
noncomputable def app : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun l => Finsupp.lmapDomain ℤ ℤ (l ++ ·)

/-- Concatenation of two single lists. -/
@[simp] theorem app_single_single (l t : List V) :
    app (Finsupp.single l 1) (Finsupp.single t 1) = Finsupp.single (l ++ t) 1 := by
  simp [app, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply]

/-- Concatenating with the empty list in front changes nothing. -/
@[simp] theorem app_nil (x : List V →₀ ℤ) : app (Finsupp.single [] 1) x = x := by
  simp only [app, Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply,
    List.nil_append]
  exact Finsupp.mapDomain_id

/-- Concatenation commutes with the cone on the first factor. -/
theorem app_cone (a : V) (x y : List V →₀ ℤ) : app (cone a x) y = cone a (app x y) :=
  LinearMap.congr_fun (hom_ext (f := app.flip y ∘ₗ cone a) (g := cone a ∘ₗ app.flip y)
    fun l => LinearMap.congr_fun (hom_ext (f := app (cone a (Finsupp.single l 1)))
      (g := cone a ∘ₗ app (Finsupp.single l 1)) fun t => by simp) y) x

/-- The Leibniz rule for the boundary of a concatenation. -/
theorem bd_app (x y : List V →₀ ℤ) : bd (app x y) = app (bd x) y + app (eps x) (bd y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]; abel
  | single l r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, LinearMap.smul_apply]
    rw [← smul_add]
    congr 1
    induction l with
    | nil => simp [eps_single]
    | cons a l ih =>
      rw [← cone_single a l 1, eps_cone, app_cone, bd_cone, bd_cone, ih]
      simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, app_cone]
      abel

variable [DecidableEq V]

/-- An acyclic complex has a contracting homotopy in the lengths of its acyclicity. -/
theorem exists_contraction {K : Set (Finset V)} (hK : IsLowerSet K) {m : ℕ}
    (h : Acyclic K m) :
    ∃ s : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ),
      (∀ k, ∀ x ∈ chainsOn K k, s x ∈ chainsOn K (k + 1)) ∧
      ∀ k < m, ∀ x ∈ chainsOn K k, bd (s x) + s (bd x) = x := by
  classical
  let step : ((List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ)) → List V → (List V →₀ ℤ) := fun G l =>
    if hy : ∃ y ∈ chainsOn K (l.length + 1),
        bd y = Finsupp.single l 1 - G (bd (Finsupp.single l 1)) then hy.choose else 0
  let Sn : ℕ → (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := fun n =>
    Nat.rec (Finsupp.linearCombination ℤ (step 0))
      (fun _ G => Finsupp.linearCombination ℤ (step G)) n
  let s : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun l => Sn l.length (Finsupp.single l 1)
  have hs : ∀ l, s (Finsupp.single l 1) = Sn l.length (Finsupp.single l 1) := fun l =>
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have hstep : ∀ n l, Sn n (Finsupp.single l 1) ∈ chainsOn K (l.length + 1) := by
    intro n l
    have : ∀ G, step G l ∈ chainsOn K (l.length + 1) := fun G => by
      by_cases hy : ∃ y ∈ chainsOn K (l.length + 1),
          bd y = Finsupp.single l 1 - G (bd (Finsupp.single l 1))
      · simp only [step, dif_pos hy]; exact hy.choose_spec.1
      · simp only [step, dif_neg hy]; exact zero_mem _
    cases n with
    | zero => simpa [Sn, Finsupp.linearCombination_single] using this 0
    | succ n =>
      change Finsupp.linearCombination ℤ (step (Sn n)) _ ∈ _
      simpa [Finsupp.linearCombination_single] using this (Sn n)
  have hmem : ∀ k, ∀ x ∈ chainsOn K k, s x ∈ chainsOn K (k + 1) := fun k x hx =>
    map_mem s (fun l hl => by rw [hs, ← hl.1]; exact hstep _ l) hx
  refine ⟨s, hmem, ?_⟩
  intro k
  induction k with
  | zero =>
    intro hk x hx
    refine map_congr (f := bd ∘ₗ s + s ∘ₗ bd) (g := LinearMap.id) (fun l hl => ?_) hx
    obtain rfl := List.length_eq_zero_iff.1 hl.1
    have hy := h 0 hk (Finsupp.single [] 1) (single_mem_chainsOn 1 rfl hl.2) (by simp)
    have e : s (Finsupp.single [] 1) = step 0 [] := by
      simp [hs, Sn, Finsupp.linearCombination_single]
    have hy' : ∃ y ∈ chainsOn K (([] : List V).length + 1),
        bd y = Finsupp.single [] 1 -
          (0 : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ)) (bd (Finsupp.single [] 1)) := by simpa using hy
    simp only [LinearMap.add_apply, LinearMap.comp_apply, e, step, dif_pos hy']
    simpa using hy'.choose_spec.2
  | succ n ih =>
    intro hk x hx
    refine map_congr (f := bd ∘ₗ s + s ∘ₗ bd) (g := LinearMap.id) (fun l hl => ?_) hx
    have hl' : Finsupp.single l 1 ∈ chainsOn K (n + 1) := single_mem_chainsOn 1 hl.1 hl.2
    have hb := bd_mem hK hl'
    have hn : Sn n (bd (Finsupp.single l 1)) = s (bd (Finsupp.single l 1)) :=
      map_congr (fun t ht => by rw [hs, ht.1]) hb
    have hcyc : bd (Finsupp.single l 1 - s (bd (Finsupp.single l 1))) = 0 := by
      have := ih (by omega) _ hb
      rw [bd_bd, map_zero, add_zero] at this
      rw [map_sub, this, sub_self]
    have hy := h (n + 1) hk _ (sub_mem hl' (hmem n _ hb)) hcyc
    rw [← hn] at hy
    have e : s (Finsupp.single l 1) = step (Sn n) l := by
      rw [hs, hl.1]
      change Finsupp.linearCombination ℤ (step (Sn n)) _ = _
      simp [Finsupp.linearCombination_single]
    rw [← hl.1] at hy
    simp only [LinearMap.add_apply, LinearMap.comp_apply, e, step, dif_pos hy]
    rw [hy.choose_spec.2, hn]
    simp

variable (p : V → Prop) [DecidablePred p]

/-- The join of the complex `A` on vertices where `p` holds with the complex `B` on the others. -/
def joinFaces (A B : Set (Finset V)) : Set (Finset V) :=
  {s | s.filter p ∈ A ∧ s.filter (fun v => ¬ p v) ∈ B}

omit [DecidableEq V] in
/-- A join of complexes is a complex. -/
theorem isLowerSet_joinFaces {A B : Set (Finset V)} (hA : IsLowerSet A) (hB : IsLowerSet B) :
    IsLowerSet (joinFaces p A B) :=
  fun _ _ hts hs =>
    ⟨hA (Finset.filter_subset_filter _ hts) hs.1, hB (Finset.filter_subset_filter _ hts) hs.2⟩

/-- Insert a vertex in a list sorted so that the vertices where `p` holds come first, moving it
past those where it does not hold, with a sign for each move. -/
noncomputable def insertSplit (a : V) : List V → (List V →₀ ℤ)
  | [] => Finsupp.single [a] 1
  | b :: l => if p a ∨ ¬ p b then Finsupp.single (a :: b :: l) 1 else - cone b (insertSplit a l)

/-- The sorting of a list into the vertices where `p` holds followed by the others. -/
noncomputable def splitList : List V → (List V →₀ ℤ)
  | [] => Finsupp.single [] 1
  | a :: l => Finsupp.linearCombination ℤ (insertSplit p a) (splitList l)

/-- The property of being sorted by `p`. -/
def IsSplit (l : List V) : Prop := l.Pairwise fun a b => p b → p a

omit [DecidableEq V] in
/-- Inserting a vertex in a sorted list gives a sorted list with the same vertices and one
more. -/
theorem insertSplit_mem (a : V) {l : List V} (hl : IsSplit p l) :
    insertSplit p a l ∈ Finsupp.supported ℤ ℤ
      {t | IsSplit p t ∧ t.length = l.length + 1 ∧ ∀ v, v ∈ t ↔ v = a ∨ v ∈ l} := by
  induction l with
  | nil =>
    refine Finsupp.single_mem_supported ℤ 1 ?_
    exact ⟨List.pairwise_singleton _ _, rfl, by simp⟩
  | cons b l ih =>
    rw [insertSplit]
    have hl' := List.pairwise_cons.1 hl
    split_ifs with h
    · refine Finsupp.single_mem_supported ℤ 1 ?_
      refine ⟨List.pairwise_cons.2 ⟨fun c hc hpc => ?_, hl⟩, rfl, by simp⟩
      rcases h with h | h
      · exact h
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hpc h
        · exact absurd (hl'.1 c hc hpc) h
    · push Not at h
      refine neg_mem (cone_mem (fun t ht => ?_) (ih hl'.2))
      refine ⟨List.pairwise_cons.2 ⟨fun c hc _ => h.2, ht.1⟩, by simp [ht.2.1], fun v => ?_⟩
      simp only [List.mem_cons, ht.2.2 v]
      tauto

omit [DecidableEq V] in
/-- Sorting a list gives sorted lists with the same vertices and length. -/
theorem splitList_mem (l : List V) :
    splitList p l ∈ Finsupp.supported ℤ ℤ
      {t | IsSplit p t ∧ t.length = l.length ∧ ∀ v, v ∈ t ↔ v ∈ l} := by
  induction l with
  | nil =>
    refine Finsupp.single_mem_supported ℤ 1 ?_
    exact ⟨List.Pairwise.nil, rfl, fun _ => Iff.rfl⟩
  | cons a l ih =>
    refine map_mem (Finsupp.linearCombination ℤ (insertSplit p a)) (fun t ht => ?_) ih
    rw [Finsupp.linearCombination_single, one_smul]
    refine Finsupp.supported_mono ?_ (insertSplit_mem p a ht.1)
    rintro u ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, by simp [h₂, ht.2.1], fun v => by simp [h₃, ht.2.2]⟩

omit [DecidableEq V] in
/-- Inserting a vertex in a sorted list is a cone, up to the order. -/
theorem bd_insertSplit (a : V) {l : List V} (hl : IsSplit p l) :
    bd (insertSplit p a l) = Finsupp.single l 1 -
      Finsupp.linearCombination ℤ (insertSplit p a) (bdList l) := by
  induction l with
  | nil => simp [insertSplit, bd_single, bdList]
  | cons b l ih =>
    have hl' := List.pairwise_cons.1 hl
    by_cases h : p a ∨ ¬ p b
    · have hfront : ∀ t : List V, t ⊆ b :: l →
          insertSplit p a t = Finsupp.single (a :: t) 1 := by
        intro t ht
        cases t with
        | nil => rfl
        | cons c t =>
          rw [insertSplit, if_pos]
          rcases h with h | h
          · exact Or.inl h
          · refine Or.inr fun hpc => h ?_
            rcases List.mem_cons.1 (ht List.mem_cons_self) with rfl | hc
            · exact hpc
            · exact hl'.1 c hc hpc
      rw [insertSplit, if_pos h, bd_single, one_smul, bdList]
      congr 1
      refine map_congr (fun t ht => ?_) (bdList_mem (b :: l))
      rw [cone_single, Finsupp.linearCombination_single, one_smul, hfront t ht.2.subset]
    · rw [insertSplit, if_neg h, map_neg, bd_cone, ih hl'.2, bdList,
        map_sub (cone b), map_sub (Finsupp.linearCombination ℤ (insertSplit p a)),
        Finsupp.linearCombination_single, one_smul]
      have : Finsupp.linearCombination ℤ (insertSplit p a) (cone b (bdList l)) =
          - cone b (Finsupp.linearCombination ℤ (insertSplit p a) (bdList l)) :=
        LinearMap.congr_fun (hom_ext (f := Finsupp.linearCombination ℤ (insertSplit p a) ∘ₗ cone b)
          (g := -(cone b ∘ₗ Finsupp.linearCombination ℤ (insertSplit p a))) fun t => by
            simp only [LinearMap.comp_apply, LinearMap.neg_apply, cone_single,
              Finsupp.linearCombination_single, one_smul, insertSplit, if_neg h]) _
      rw [this, cone_single]
      abel

omit [DecidableEq V] in
/-- Sorting is a chain map. -/
theorem bd_splitList (x : List V →₀ ℤ) :
    bd (Finsupp.linearCombination ℤ (splitList p) x) =
      Finsupp.linearCombination ℤ (splitList p) (bd x) := by
  refine LinearMap.congr_fun (hom_ext
    (f := bd ∘ₗ Finsupp.linearCombination ℤ (splitList p))
    (g := Finsupp.linearCombination ℤ (splitList p) ∘ₗ bd) fun l => ?_) x
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, bd_single]
  induction l with
  | nil => simp [splitList, bdList, bd_single]
  | cons a l ih =>
    rw [splitList, bdList, map_sub, Finsupp.linearCombination_single, one_smul]
    have h1 := map_congr
      (f := bd ∘ₗ Finsupp.linearCombination ℤ (insertSplit p a))
      (g := LinearMap.id - Finsupp.linearCombination ℤ (insertSplit p a) ∘ₗ bd)
      (fun t ht => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          Finsupp.linearCombination_single, one_smul, bd_single]
        exact bd_insertSplit p a ht.1)
      (splitList_mem p l)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1
    rw [h1, ih]
    congr 1
    exact LinearMap.congr_fun (hom_ext
      (f := Finsupp.linearCombination ℤ (insertSplit p a) ∘ₗ
        Finsupp.linearCombination ℤ (splitList p))
      (g := Finsupp.linearCombination ℤ (splitList p) ∘ₗ cone a)
      fun t => by simp [Finsupp.linearCombination_single, splitList]) _

/-- The join of an `m`-acyclic and an `n`-acyclic complex on complementary vertex sets is
`(m + n)`-acyclic. -/
theorem join {A B : Set (Finset V)} {m n : ℕ} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hAp : ∀ s ∈ A, ∀ v ∈ s, p v) (hBp : ∀ s ∈ B, ∀ v ∈ s, ¬ p v)
    (hAm : Acyclic A m) (hBn : Acyclic B n) : Acyclic (joinFaces p A B) (m + n) := by
  classical
  intro k hk z hz hbd
  let P := Finsupp.linearCombination ℤ (splitList p)
  obtain ⟨H, hH, hid⟩ := exists_carried_homotopy P LinearMap.id List.toFinset
    (bd_splitList p) (fun _ => rfl) (by simp [P, Finsupp.linearCombination_single, splitList])
    (fun l hl => by simpa using hl)
    (fun l t ht v hv => List.mem_toFinset.2 (ht (List.mem_toFinset.1 hv)))
    (fun l => by
      simp only [P, Finsupp.linearCombination_single, one_smul]
      refine Finsupp.supported_mono ?_ (splitList_mem p l)
      exact fun t ht => ⟨ht.2.1, fun v hv =>
        List.mem_toFinset.2 ((ht.2.2 v).1 (List.mem_toFinset.1 hv))⟩)
    (fun l => single_mem_chainsOn 1 rfl (Finset.Subset.refl l.toFinset))
  obtain ⟨s, hs, hsid⟩ := exists_contraction hA hAm
  obtain ⟨t, ht, htid⟩ := exists_contraction hB hBn
  -- a homotopy on the sorted lists
  let E : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := LinearMap.id - bd ∘ₗ s - s ∘ₗ bd
  let pre : List V → List V := fun l => l.filter (fun v => decide (p v))
  let suf : List V → List V := fun l => l.filter (fun v => !decide (p v))
  let G : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := Finsupp.linearCombination ℤ fun l =>
    app (s (Finsupp.single (pre l) 1)) (Finsupp.single (suf l) 1) +
      app (eps (E (Finsupp.single (pre l) 1))) (t (Finsupp.single (suf l) 1))
  have hsplit : ∀ l, IsSplit p l → pre l ++ suf l = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hl' := List.pairwise_cons.1 hl
      by_cases ha : p a
      · have e := ih hl'.2
        simp only [pre, suf] at e ⊢
        simp [ha, e]
      · have h0 : ∀ b ∈ l, ¬ p b := fun b hb hpb => ha (hl'.1 b hb hpb)
        have e1 : l.filter (fun v => decide (p v)) = [] :=
          List.filter_eq_nil_iff.2 (by simpa using h0)
        have e2 : l.filter (fun v => !decide (p v)) = l :=
          List.filter_eq_self.2 (by simpa using h0)
        simp [pre, suf, ha, e1, e2]
  have happ : ∀ {i j : ℕ} {u w : List V →₀ ℤ}, u ∈ chainsOn A i → w ∈ chainsOn B j →
      app u w ∈ chainsOn (joinFaces p A B) (i + j) := by
    intro i j u w hu hw
    refine map_mem (app.flip w) (fun a ha => ?_) hu
    simp only [LinearMap.flip_apply]
    refine map_mem _ (fun b hb => ?_) hw
    rw [app_single_single]
    refine single_mem_chainsOn 1 (by simp [ha.1, hb.1]) ⟨?_, ?_⟩
    · have : (a ++ b).toFinset.filter p = a.toFinset := by
        ext v
        have hp := hAp _ ha.2 v
        have hq := hBp _ hb.2 v
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append] at hp hq ⊢
        tauto
      rw [this]; exact ha.2
    · have : (a ++ b).toFinset.filter (fun v => ¬ p v) = b.toFinset := by
        ext v
        have hp := hAp _ ha.2 v
        have hq := hBp _ hb.2 v
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append] at hp hq ⊢
        tauto
      rw [this]; exact hb.2
  have hGapp : ∀ {i j : ℕ} {u w : List V →₀ ℤ}, u ∈ chainsOn A i → w ∈ chainsOn B j →
      G (app u w) = app (s u) w + app (eps (E u)) (t w) := by
    intro i j u w hu hw
    refine map_congr (f := G ∘ₗ app.flip w)
      (g := app.flip w ∘ₗ s + app.flip (t w) ∘ₗ eps ∘ₗ E) (fun a ha => ?_) hu
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply]
    refine map_congr (f := G ∘ₗ app (Finsupp.single a 1))
      (g := app (s (Finsupp.single a 1)) + app (eps (E (Finsupp.single a 1))) ∘ₗ t)
      (fun b hb => ?_) hw
    have ha' : ∀ v ∈ a, p v := fun v hv => hAp _ ha.2 v (List.mem_toFinset.2 hv)
    have hb' : ∀ v ∈ b, ¬ p v := fun v hv => hBp _ hb.2 v (List.mem_toFinset.2 hv)
    have e1 : pre (a ++ b) = a := by
      have f1 : a.filter (fun v => decide (p v)) = a := List.filter_eq_self.2 (by simpa using ha')
      have f2 : b.filter (fun v => decide (p v)) = [] :=
        List.filter_eq_nil_iff.2 (by simpa using hb')
      simp [pre, List.filter_append, f1, f2]
    have e2 : suf (a ++ b) = b := by
      have f1 : a.filter (fun v => !decide (p v)) = [] :=
        List.filter_eq_nil_iff.2 (by simpa using ha')
      have f2 : b.filter (fun v => !decide (p v)) = b :=
        List.filter_eq_self.2 (by simpa using hb')
      simp [suf, List.filter_append, f1, f2]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, app_single_single, G,
      Finsupp.linearCombination_single, one_smul, e1, e2]
  have hsorted : ∀ l ∈ {l : List V | IsSplit p l ∧ l.length = k ∧ l.toFinset ∈ joinFaces p A B},
      G (Finsupp.single l 1) ∈ chainsOn (joinFaces p A B) (k + 1) ∧
        bd (G (Finsupp.single l 1)) + G (bd (Finsupp.single l 1)) = Finsupp.single l 1 := by
    rintro l ⟨hl, hlen, hlA, hlB⟩
    set i := (pre l).length
    set j := (suf l).length
    have hij : i + j = k := by rw [← hlen, ← List.length_append, hsplit l hl]
    have hx : Finsupp.single (pre l) 1 ∈ chainsOn A i := by
      refine single_mem_chainsOn 1 rfl ?_
      convert hlA using 1
      ext v; simp [pre]
    have hy : Finsupp.single (suf l) 1 ∈ chainsOn B j := by
      refine single_mem_chainsOn 1 rfl ?_
      convert hlB using 1
      ext v; simp [suf]
    have hl1 : Finsupp.single l 1 = app (Finsupp.single (pre l) (1 : ℤ))
        (Finsupp.single (suf l) 1) := by rw [app_single_single, hsplit l hl]
    set x := Finsupp.single (pre l) (1 : ℤ)
    set y := Finsupp.single (suf l) (1 : ℤ)
    have hEE : ∀ c w, w ∈ chainsOn A c → E w ∈ chainsOn A c := by
      intro c w hw
      simp only [E, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      refine sub_mem (sub_mem hw (bd_mem hA (hs _ _ hw))) ?_
      rcases c with _ | c
      · simp [bd_eq_zero_of_mem_zero hw]
      · exact hs _ _ (bd_mem hA hw)
    have heps : ∀ {K : Set (Finset V)} {c : ℕ} {w : List V →₀ ℤ}, w ∈ chainsOn K c →
        eps w = (-1 : ℤ) ^ c • w := fun {K c w} hw =>
      map_congr (g := (-1 : ℤ) ^ c • LinearMap.id)
        (fun a ha => by rw [eps_single, ha.1]; rfl) hw
    have hGl : G (Finsupp.single l 1) = app (s x) y + app (eps (E x)) (t y) := by
      rw [hl1]; exact hGapp hx hy
    refine ⟨?_, ?_⟩
    · rw [hGl, heps (hEE _ _ hx)]
      refine add_mem ?_ ?_
      · have := happ (hs _ _ hx) hy
        rwa [show i + 1 + j = k + 1 by omega] at this
      · have := happ (Submodule.smul_mem _ ((-1 : ℤ) ^ i) (hEE _ _ hx)) (ht _ _ hy)
        rwa [show i + (j + 1) = k + 1 by omega] at this
    rw [hGl, hl1, bd_app x y, map_add, map_add G, bd_app, bd_app]
    have hdE : bd (E x) = E (bd x) := by
      simp only [E, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
        bd_bd, map_zero, sub_zero]
    -- the two kinds of terms in the boundary of `x ++ y`
    have h1 : G (app (bd x) y) = app (s (bd x)) y + app (eps (E (bd x))) (t y) := by
      rcases Nat.eq_zero_or_eq_succ_pred i with hi | hi
      · rw [bd_eq_zero_of_mem_zero (hi ▸ hx)]; simp
      · exact hGapp (bd_mem hA (by rwa [hi] at hx)) hy
    have h2 : G (app (eps x) (bd y)) =
        app (s (eps x)) (bd y) + app (eps (E (eps x))) (t (bd y)) := by
      rcases Nat.eq_zero_or_eq_succ_pred j with hj | hj
      · rw [bd_eq_zero_of_mem_zero (hj ▸ hy)]; simp
      · refine hGapp (i := i) ?_ (bd_mem hB (by rwa [hj] at hy))
        rw [heps hx]
        exact Submodule.smul_mem _ _ hx
    have hEd : eps (E (bd x)) = -((-1 : ℤ) ^ i • E (bd x)) := by
      rcases Nat.eq_zero_or_eq_succ_pred i with hi | hi
      · rw [bd_eq_zero_of_mem_zero (hi ▸ hx)]; simp
      · rw [heps (hEE _ _ (bd_mem hA (by rwa [hi] at hx)))]
        conv_rhs => rw [hi, pow_succ]
        simp
    rw [h1, h2, hEd, heps (hs _ _ hx), heps hx, heps (hEE _ _ hx)]
    simp only [map_smul, heps (hEE _ _ hx), smul_smul, ← mul_pow, mul_neg, mul_one,
      neg_neg, one_pow, one_smul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply, pow_succ,
      neg_smul, hdE]
    have key : app (bd (s x)) y + app (s (bd x)) y + (app (E x) (bd (t y)) + app (E x) (t (bd y)))
        = app x y := by
      by_cases hj : j < n
      · rw [← map_add (app (E x)), htid j hj _ hy, ← LinearMap.add_apply,
          ← LinearMap.add_apply, ← map_add, ← map_add]
        congr 1
        simp only [E, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
        abel_nf
      · have hi : i < m := by omega
        have : E x = 0 := by
          simp only [E, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
          rw [sub_sub, hsid i hi _ hx, sub_self]
        rw [this, ← LinearMap.add_apply, ← map_add, hsid i hi _ hx]
        simp
    conv_rhs => rw [← key]
    abel
  have hPz : P z ∈ Finsupp.supported ℤ ℤ
      {l : List V | IsSplit p l ∧ l.length = k ∧ l.toFinset ∈ joinFaces p A B} := by
    refine map_mem P (fun l hl => ?_) hz
    simp only [P, Finsupp.linearCombination_single, one_smul]
    refine Finsupp.supported_mono ?_ (splitList_mem p l)
    rintro u ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂.trans hl.1, ?_⟩
    have : u.toFinset = l.toFinset := by ext v; simpa using h₃ v
    rw [this]; exact hl.2
  have hG : bd (G (P z)) + G (bd (P z)) = P z :=
    map_congr (f := bd ∘ₗ G + G ∘ₗ bd) (g := LinearMap.id) (fun l hl => (hsorted l hl).2) hPz
  refine ⟨G (P z) - H z, sub_mem (map_mem G (fun l hl => (hsorted l hl).1) hPz)
    (map_mem H (fun l hl => ?_) hz), ?_⟩
  · have := hH l
    rw [hl.1] at this
    exact chainsOn_mono (fun u hu => isLowerSet_joinFaces p hA hB hu hl.2) _ this
  · have e := hid z
    rw [hbd, map_zero, add_zero] at e
    rw [bd_splitList, hbd, map_zero, map_zero, add_zero] at hG
    rw [map_sub, hG, e]
    simp

end StableMappingClass.Acyclic
