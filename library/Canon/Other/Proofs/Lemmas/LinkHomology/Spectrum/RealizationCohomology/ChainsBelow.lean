import Canon.Other.Proofs.Lemmas.Algebra.Homology.BasedElementComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.VertexState
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

/-!
# Chains below an object of the enlarged cube

The chains strictly below an object of the enlarged cube, with the alternating sum of the ways of
omitting one element, form a complex with the homology of a sphere of the dimension of the weight
of the object. A generator is found by comparison with the cube complex below the object.
-/

noncomputable section

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex

variable {n : ℕ}

instance : DecidableEq (CubePlus n) := inferInstanceAs (DecidableEq (Option (CubeVertex n)))

instance : Fintype (CubePlus n) := inferInstanceAs (Fintype (Option (CubeVertex n)))

/-- The weight of an object: the number of ones of a vertex, and zero for the added object. -/
def weight : CubePlus n → ℕ
  | some v => (vertexState v).card
  | none => 0

/-- An object of the enlarged cube is the added object or a vertex. -/
theorem eq_star_or_vertex : ∀ a : CubePlus n, a = CubePlus.star ∨ ∃ v, a = CubePlus.vertex v
  | none => .inl rfl
  | some v => .inr ⟨v, rfl⟩

theorem vertexState_ssubset {v w : CubeVertex n} (h : v < w) : vertexState v ⊂ vertexState w := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_, ?_⟩
  · rw [mem_vertexState] at hj ⊢
    exact le_antisymm le_top ((le_of_eq hj.symm).trans (hle j))
  · rw [mem_vertexState]
    exact (Bool.lt_iff.1 hi).2
  · rw [mem_vertexState]
    exact fun e => Bool.false_ne_true ((Bool.lt_iff.1 hi).1.symm.trans e)

theorem vertexState_eq_empty_iff {v : CubeVertex n} : vertexState v = ∅ ↔ v = ⊥ := by
  simp [Finset.eq_empty_iff_forall_notMem, mem_vertexState, funext_iff]

theorem weight_lt_of_lt {a b : CubePlus n} (h : a < b) : weight a < weight b := by
  rcases b with - | w
  · exact absurd h CubePlus.not_lt_star
  rcases a with - | v
  · show 0 < (vertexState w).card
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq, vertexState_eq_empty_iff]
    rintro rfl
    rcases h.le with ⟨v, w', hv, -, -⟩ | ⟨-, h'⟩
    · cases hv
    · exact h' ⊥ rfl rfl
  · exact Finset.card_lt_card (vertexState_ssubset (CubePlus.vertex_lt_vertex.1 h))

/-- A chain of `m` objects below `top`, in decreasing order. -/
abbrev Chain (top : CubePlus n) (m : ℕ) : Type :=
  {c : Fin m → CubePlus n // (∀ i, c i < top) ∧ ∀ i j, i < j → c j < c i}

namespace Chain

variable {a top : CubePlus n} {m : ℕ}

/-- The empty chain. -/
def empty (top : CubePlus n) : Chain top 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem eq_empty (c : Chain top 0) : c = empty top := Subtype.ext (funext fun i => i.elim0)

/-- Omitting one element. -/
def erase (c : Chain top (m + 1)) (i : Fin (m + 1)) : Chain top m :=
  ⟨c.1 ∘ i.succAbove, fun _ => c.2.1 _, fun _ _ h => c.2.2 _ _ (Fin.strictMono_succAbove i h)⟩

/-- The chain without its first element, below that element. -/
def tail (c : Chain top (m + 1)) : Chain (c.1 0) m :=
  ⟨fun j => c.1 j.succ, fun j => c.2.2 _ _ j.succ_pos,
    fun _ _ h => c.2.2 _ _ (Fin.succ_lt_succ_iff.2 h)⟩

/-- A chain below an object, with that object put in front. -/
def prepend (h : a < top) (c : Chain a m) : Chain top (m + 1) :=
  ⟨Fin.cons a c.1, fun i => by
    cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using (c.2.1 i).trans h, fun i j hij => by
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using c.2.1 j
      | succ i => simpa using c.2.2 i j (Fin.succ_lt_succ_iff.1 hij)⟩

/-- A chain below an object, as one below a greater object. -/
def relax (h : a ≤ top) (c : Chain a m) : Chain top m :=
  ⟨c.1, fun i => (c.2.1 i).trans_le h, c.2.2⟩

theorem prepend_tail (c : Chain top (m + 1)) : prepend (c.2.1 0) c.tail = c :=
  Subtype.ext (funext fun i => by cases i using Fin.cases <;> rfl)

theorem prepend_injective (h : a < top) : Function.Injective (prepend (m := m) h) := fun c c' e =>
  Subtype.ext (funext fun j => by
    simpa [prepend] using congrFun (congrArg Subtype.val e) j.succ)

theorem erase_prepend_zero (h : a < top) (c : Chain a m) :
    erase (prepend h c) 0 = relax h.le c :=
  Subtype.ext (funext fun j => by simp [erase, prepend, relax])

theorem erase_prepend_succ (h : a < top) (c : Chain a (m + 1)) (i : Fin (m + 1)) :
    erase (prepend h c) i.succ = prepend h (erase c i) :=
  Subtype.ext (funext fun j => by
    cases j using Fin.cases with
    | zero => simp [erase, prepend]
    | succ j => simp [erase, prepend, Fin.removeNth_apply])

theorem length_le (c : Chain top m) : m ≤ weight top := by
  induction m generalizing top with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt ((ih c.tail).trans_lt (weight_lt_of_lt (c.2.1 0)))

end Chain

/-- Putting `a` in front, on combinations of chains. -/
def prependHom {a top : CubePlus n} (h : a < top) (m : ℕ) :
    (Chain a m →₀ ℤ) →+ (Chain top (m + 1) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (Chain.prepend h)

/-- Combinations of chains below an object as ones below a greater object. -/
def relaxHom {a top : CubePlus n} (h : a ≤ top) (m : ℕ) :
    (Chain a m →₀ ℤ) →+ (Chain top m →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (Chain.relax h)

theorem prependHom_single {a top : CubePlus n} (h : a < top) {m : ℕ} (c : Chain a m) (t : ℤ) :
    prependHom h m (Finsupp.single c t) = Finsupp.single (Chain.prepend h c) t :=
  Finsupp.mapDomain_single

theorem relaxHom_single {a top : CubePlus n} (h : a ≤ top) {m : ℕ} (c : Chain a m) (t : ℤ) :
    relaxHom h m (Finsupp.single c t) = Finsupp.single (Chain.relax h c) t :=
  Finsupp.mapDomain_single

/-- The alternating sum of the omissions of one element. -/
def faceSum (top : CubePlus n) (m : ℕ) : (Chain top (m + 1) →₀ ℤ) →+ (Chain top m →₀ ℤ) :=
  ofValues fun c => ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (c.erase i) 1

theorem faceSum_single {top : CubePlus n} {m : ℕ} (c : Chain top (m + 1)) :
    faceSum top m (Finsupp.single c 1) =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (c.erase i) 1 := by
  rw [faceSum, ofValues_single, one_smul]

theorem faceSum_prependHom_zero {a top : CubePlus n} (h : a < top) (x : Chain a 0 →₀ ℤ) :
    faceSum top 0 (prependHom h 0 x) = relaxHom h.le 0 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single c t =>
    rw [← Finsupp.smul_single_one c t, map_zsmul, map_zsmul, map_zsmul, prependHom_single,
      faceSum_single, relaxHom_single]
    simp [Chain.erase_prepend_zero]

theorem faceSum_prependHom {a top : CubePlus n} (h : a < top) (m : ℕ)
    (x : Chain a (m + 1) →₀ ℤ) :
    faceSum top (m + 1) (prependHom h (m + 1) x) =
      relaxHom h.le (m + 1) x - prependHom h m (faceSum a m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single c t =>
    rw [← Finsupp.smul_single_one c t]
    simp only [map_zsmul, prependHom_single, faceSum_single, relaxHom_single, map_sum]
    rw [Fin.sum_univ_succ, ← zsmul_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [Chain.erase_prepend_zero, Chain.erase_prepend_succ, pow_succ]

theorem faceSum_relaxHom {a top : CubePlus n} (h : a ≤ top) (m : ℕ) (x : Chain a (m + 1) →₀ ℤ) :
    faceSum top m (relaxHom h (m + 1) x) = relaxHom h m (faceSum a m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single c t =>
    rw [← Finsupp.smul_single_one c t]
    simp only [map_zsmul, relaxHom_single, faceSum_single, map_sum]
    rfl

theorem faceSum_faceSum (top : CubePlus n) (m : ℕ) (x : Chain top (m + 1 + 1) →₀ ℤ) :
    faceSum top m (faceSum top (m + 1) x) = 0 := by
  induction m generalizing top with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single c t =>
      rw [← c.prepend_tail, ← prependHom_single, faceSum_prependHom, map_sub, faceSum_relaxHom,
        faceSum_prependHom_zero, sub_self]
  | succ m ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single c t =>
      rw [← c.prepend_tail, ← prependHom_single, faceSum_prependHom, map_sub, faceSum_relaxHom,
        faceSum_prependHom, ih, map_zero, sub_zero, sub_self]

/-- The complex of the chains below an object. -/
abbrev chainComplex (top : CubePlus n) : ElementComplex :=
  ofBasis (faceSum top) (faceSum_faceSum top)

/-- A vertex with the coordinate `i` put to zero. -/
def clearBit (v : CubeVertex n) (i : Fin n) : CubeVertex n := Function.update v i false

/-- A vertex with the coordinate `i` put to one. -/
def setBit (v : CubeVertex n) (i : Fin n) : CubeVertex n := Function.update v i true

theorem vertexState_clearBit (v : CubeVertex n) (i : Fin n) :
    vertexState (clearBit v i) = (vertexState v).erase i := by
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [mem_vertexState, clearBit, *]

theorem vertexState_setBit (v : CubeVertex n) (i : Fin n) :
    vertexState (setBit v i) = insert i (vertexState v) := by
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [mem_vertexState, setBit, *]

theorem clearBit_lt {v : CubeVertex n} {i : Fin n} (h : i ∈ vertexState v) : clearBit v i < v := by
  rw [mem_vertexState] at h
  exact Pi.lt_def.2 ⟨fun j => by rcases eq_or_ne j i with rfl | e <;> simp [clearBit, *], i,
    by simp [clearBit, h]⟩

/-- The sign of the edge of the cube into a vertex in the direction `i`. -/
def edgeSign (v : CubeVertex n) (i : Fin n) : ℤ :=
  (-1) ^ ((vertexState v).filter fun b => i < b).card

theorem edgeSign_mul_self (v : CubeVertex n) (i : Fin n) : edgeSign v i * edgeSign v i = 1 := by
  rw [edgeSign, ← mul_pow]
  norm_num

/-- The signs of the two ways round a square of the cube are opposite. -/
theorem edgeSign_square {v : CubeVertex n} {i j : Fin n} (hi : i ∈ vertexState v)
    (hj : j ∈ vertexState v) (h : i ≠ j) :
    edgeSign v i * edgeSign (clearBit v i) j = -(edgeSign v j * edgeSign (clearBit v j) i) := by
  wlog hij : i < j generalizing i j with H
  · rw [H hj hi h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm), neg_neg]
  have h1 : ((vertexState (clearBit v i)).filter fun b => j < b) =
      (vertexState v).filter fun b => j < b := by
    rw [vertexState_clearBit, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [hij.le]
  have h2 : ((vertexState v).filter fun b => i < b).card =
      ((vertexState (clearBit v j)).filter fun b => i < b).card + 1 := by
    rw [vertexState_clearBit, Finset.filter_erase, Finset.card_erase_add_one]
    simp [hij, hj]
  simp only [edgeSign]
  rw [h1, h2, pow_succ]
  ring

/-- The boundary of a cell of the cube complex with the empty chain and the added object. -/
def cubeBoundaryValue : Option (CubePlus n) → (Option (CubePlus n) →₀ ℤ)
  | none => 0
  | some none => Finsupp.single none 1
  | some (some v) => if (vertexState v).card = 0 then Finsupp.single none 1 else
      (∑ i ∈ vertexState v,
        edgeSign v i • Finsupp.single (some (CubePlus.vertex (clearBit v i))) (1 : ℤ)) -
      if (vertexState v).card = 1 then Finsupp.single (some CubePlus.star) 1 else 0

/-- The differential of the cube complex with the empty chain and the added object. -/
def cubeBoundary : (Option (CubePlus n) →₀ ℤ) →+ (Option (CubePlus n) →₀ ℤ) :=
  ofValues cubeBoundaryValue

theorem cubeBoundary_vertex {v : CubeVertex n} (h : (vertexState v).card ≠ 0) :
    cubeBoundary (Finsupp.single (some (CubePlus.vertex v)) 1) =
      (∑ i ∈ vertexState v,
        edgeSign v i • Finsupp.single (some (CubePlus.vertex (clearBit v i))) (1 : ℤ)) -
      if (vertexState v).card = 1 then Finsupp.single (some CubePlus.star) 1 else 0 := by
  rw [cubeBoundary, ofValues_single, one_smul]
  exact if_neg h

theorem cubeBoundary_bot {v : CubeVertex n} (h : (vertexState v).card = 0) :
    cubeBoundary (Finsupp.single (some (CubePlus.vertex v)) 1) = Finsupp.single none 1 := by
  rw [cubeBoundary, ofValues_single, one_smul]
  exact if_pos h

theorem cubeBoundary_star :
    cubeBoundary (Finsupp.single (some (CubePlus.star (n := n))) 1) = Finsupp.single none 1 := by
  rw [cubeBoundary, ofValues_single, one_smul]
  rfl

theorem cubeBoundary_none : cubeBoundary (Finsupp.single (none : Option (CubePlus n)) 1) = 0 := by
  rw [cubeBoundary, ofValues_single, one_smul]
  rfl

theorem card_clearBit {v : CubeVertex n} {i : Fin n} (hi : i ∈ vertexState v) :
    (vertexState (clearBit v i)).card + 1 = (vertexState v).card := by
  rw [vertexState_clearBit, Finset.card_erase_add_one hi]

theorem cubeBoundary_cubeBoundary (x : Option (CubePlus n) →₀ ℤ) :
    cubeBoundary (cubeBoundary x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single o t =>
    rw [← Finsupp.smul_single_one o t, map_zsmul, map_zsmul]
    suffices cubeBoundary (cubeBoundary (Finsupp.single o 1)) = 0 by rw [this, smul_zero]
    rcases o with - | - | v
    · rw [cubeBoundary_none, map_zero]
    · exact (congrArg cubeBoundary cubeBoundary_star).trans cubeBoundary_none
    rcases eq_or_ne (vertexState v).card 0 with h | h
    · exact (congrArg cubeBoundary (cubeBoundary_bot h)).trans cubeBoundary_none
    refine (congrArg cubeBoundary (cubeBoundary_vertex h)).trans ?_
    rw [map_sub, map_sum]
    simp only [map_zsmul]
    rcases eq_or_ne (vertexState v).card 1 with h1 | h1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      have hiv : i ∈ vertexState v := hi ▸ Finset.mem_singleton_self i
      have hc := card_clearBit hiv
      have hs : edgeSign v i = 1 := by simp [edgeSign, hi, Finset.filter_singleton]
      rw [if_pos h1, hi, Finset.sum_singleton, hs, one_smul, cubeBoundary_bot (by omega),
        cubeBoundary_star, sub_self]
    rw [if_neg h1, map_zero, sub_zero]
    have hstep : ∀ i ∈ vertexState v,
        cubeBoundary (Finsupp.single (some (CubePlus.vertex (clearBit v i))) 1) =
          ∑ j ∈ (vertexState v).erase i, edgeSign (clearBit v i) j •
            (Finsupp.single (some (CubePlus.vertex (clearBit (clearBit v i) j))) (1 : ℤ) -
              if (vertexState v).card = 2 then Finsupp.single (some CubePlus.star) 1 else 0) := by
      intro i hi
      have hc := card_clearBit hi
      rw [cubeBoundary_vertex (by omega), vertexState_clearBit]
      rw [vertexState_clearBit] at hc
      by_cases h2 : (vertexState v).card = 2
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1
          (show ((vertexState v).erase i).card = 1 by omega)
        simp [hj, h2, edgeSign, vertexState_clearBit, Finset.filter_singleton, zsmul_sub]
      · simp [h2, show ((vertexState v).erase i).card ≠ 1 by omega]
    rw [Finset.sum_congr rfl fun i hi => by rw [hstep i hi, Finset.smul_sum],
      Finset.sum_sigma']
    refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨i, j⟩ hp
      obtain ⟨hi, hne, hj⟩ : i ∈ vertexState v ∧ j ≠ i ∧ j ∈ vertexState v := by
        simpa using hp
      have e : clearBit (clearBit v i) j = clearBit (clearBit v j) i :=
        Function.update_comm hne.symm _ _ _
      simp only [smul_smul, e, edgeSign_square hi hj hne.symm, neg_smul, neg_add_cancel]
    · rintro ⟨i, j⟩ hp - heq
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp
      exact hp.2.1 (congrArg Sigma.fst heq)
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

end Canon.LinkHomology.RealizationCohomology

end
