/-
Integral bases of the flags with a given top cell.
-/
import Canon.Lemmas.Topology.RegularCells.BoundaryExact
import Canon.Lemmas.Torsion.IntegralSplitting
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Int.Basic

/-!
# Bases of the flags with a given top cell

Erasing the top identifies the flags with top `c` with the flags below `c`, the empty one
included.  By exactness below `c`, in every degree the fundamental chain of `c`, the boundaries of
chosen chains and chosen chains form an integral basis.

* `Topology.RegularCells.flagMatrix`: the matrix of the boundary on sets of vertices.
* `Topology.RegularCells.cone`: the cone with a given top.
* `Topology.RegularCells.exists_cellBasis`: the bases.
-/

open Metric Set

noncomputable section

namespace Topology.RegularCells

variable {n : ℕ}

/-- The matrix of the boundary between two kinds of sets of vertices. -/
def flagMatrix (p p' : Finset (Fin n) → Prop) : Matrix {t // p t} {t // p' t} ℤ :=
  Matrix.of fun t t' => ∑ v ∈ t'.1, if t.1 = t'.1.erase v then flagSign t'.1 v else 0

/-- The matrix of the boundary gives the boundary. -/
theorem sum_flagMatrix_mul {p p' : Finset (Fin n) → Prop} [DecidablePred p']
    [Fintype {t // p' t}] (z : Finset (Fin n) → ℤ) (hz : ∀ s, z s ≠ 0 → p' s) (t : {t // p t}) :
    ∑ t', flagMatrix p p' t t' * z t'.1 = flagBoundary z t.1 := by
  simp only [flagMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun (t' : {t // p' t}) _ => (Fintype.sum_ite_mem t'.1 _).symm]
  rw [Finset.sum_comm, flagBoundary]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t.1
  · rw [if_pos hv]
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [if_neg (fun h : t.1 = t'.1.erase v => Finset.notMem_erase v t'.1 (h ▸ hv)), zero_mul]
    exact ite_self 0
  rw [if_neg hv]
  by_cases hp : p' (insert v t.1)
  · rw [Finset.sum_eq_single (⟨insert v t.1, hp⟩ : {t // p' t})]
    · simp [Finset.erase_insert hv]
    · intro t' _ hne
      split_ifs with h1 h2
      · exact absurd (Subtype.ext (show t'.1 = insert v t.1 by rw [h2, Finset.insert_erase h1]))
          hne
      all_goals simp
    · simp
  · rw [show z (insert v t.1) = 0 from by_contra fun h => hp (hz _ h), mul_zero]
    refine Finset.sum_eq_zero fun t' _ => ?_
    split_ifs with h1 h2
    · exact absurd (by rw [h2, Finset.insert_erase h1]; exact t'.2) hp
    all_goals simp

/-- The boundary of a boundary is zero. -/
theorem flagBoundary_flagBoundary (z : Finset (Fin n) → ℤ) (t : Finset (Fin n)) :
    flagBoundary (flagBoundary z) t = 0 := by
  let Φ : Fin n → Fin n → ℤ := fun v w => if v ∈ t ∨ w ∈ t ∨ w = v then 0 else
    flagSign (insert v t) v * (flagSign (insert w (insert v t)) w * z (insert w (insert v t)))
  have h : flagBoundary (flagBoundary z) t = ∑ v, ∑ w, Φ v w := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ t
    · simp [Φ, hv]
    · rw [if_neg hv, flagBoundary, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ insert v t
      · rcases Finset.mem_insert.1 hw with h | h <;> simp [Φ, h]
      · simp only [Finset.mem_insert, not_or] at hw
        simp [Φ, hv, hw.1, hw.2]
  rw [h, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx hxx => hx ?_)
    (fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun _ _ => rfl
  · obtain ⟨v, w⟩ := x
    show Φ v w + Φ w v = 0
    by_cases hd : v ∈ t ∨ w ∈ t ∨ w = v
    · have hd' : w ∈ t ∨ v ∈ t ∨ v = w := by tauto
      simp [Φ, hd, hd']
    simp only [not_or] at hd
    obtain ⟨hv, hw, hne⟩ := hd
    simp only [Φ, hv, hw, hne, Ne.symm hne, or_self, if_false]
    rw [Finset.insert_comm v w t]
    have hs : ∀ a b : Fin n, a ∉ t → a < b →
        flagSign (insert a (insert b t)) b = -flagSign (insert b t) b ∧
          flagSign (insert a (insert b t)) a = flagSign (insert a t) a := by
      intro a b ha hab
      simp only [flagSign, Finset.filter_insert, if_pos hab, if_neg (lt_irrefl _),
        if_neg hab.not_gt]
      rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_of_mem_filter _ h), pow_succ]
      simp
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨h1, h2⟩ := hs w v hw hlt
      rw [h1, h2]
      ring
    · obtain ⟨h1, h2⟩ := hs v w hv hlt
      rw [Finset.insert_comm v w t] at h1 h2
      rw [h1, h2]
      ring
  · have : x.2 = x.1 := congrArg Prod.fst hxx
    simp [Φ, this]

/-- The cone with top `a` on a function on sets of smaller vertices. -/
def cone (a : Fin n) (φ : Finset (Fin n) → ℤ) (s : Finset (Fin n)) : ℤ :=
  if a ∈ s ∧ ∀ v ∈ s, v ≤ a then φ (s.erase a) else 0

/-- Where the top lies in the set, the boundary of a cone is the cone on the boundary. -/
theorem flagBoundary_cone (a : Fin n) (φ : Finset (Fin n) → ℤ)
    (hφ : ∀ s, φ s ≠ 0 → ∀ v ∈ s, v < a) {t : Finset (Fin n)} (ha : a ∈ t)
    (hle : ∀ v ∈ t, v ≤ a) : flagBoundary (cone a φ) t = flagBoundary φ (t.erase a) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  have h0 : a ≤ v → φ (insert v (t.erase a)) = 0 := fun h =>
    by_contra fun h' => absurd h (not_le.2 (hφ _ h' v (Finset.mem_insert_self _ _)))
  by_cases hvt : v ∈ t
  · rw [if_pos hvt]
    by_cases hva : v = a
    · rw [if_neg (by simp [hva]), h0 hva.ge, mul_zero]
    · rw [if_pos (Finset.mem_erase.2 ⟨hva, hvt⟩)]
  have hne : v ≠ a := fun h => hvt (h ▸ ha)
  rw [if_neg hvt, if_neg fun h => hvt (Finset.mem_of_mem_erase h)]
  rcases lt_or_gt_of_ne hne with hv | hv
  · have h1 : (insert v t).erase a = insert v (t.erase a) := Finset.erase_insert_of_ne hne
    have h2 : flagSign (insert v t) v = flagSign (insert v (t.erase a)) v := by
      rw [← h1, flagSign, flagSign, Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [not_lt.2 hv.le]
    rw [cone, if_pos ⟨Finset.mem_insert_of_mem ha,
      (Finset.forall_mem_insert _ _ _).2 ⟨hv.le, hle⟩⟩, h1, h2]
  · rw [cone, if_neg fun h => not_le.2 hv (h.2 v (Finset.mem_insert_self _ _)), h0 hv.le,
      mul_zero, mul_zero]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Fintype C] [DecidableEq C]
  {R : RegularCells X C} {e : C ≃ Fin n} {ε : C → C → ℤ}

omit [T2Space X] [DecidableEq C] in
/-- The fundamental chain of a cell on the flags below it, a sign times the boundary chain. -/
theorem fundamentalChain_insert (he : ∀ a b, R.dim a < R.dim b → e a < e b) {q : ℕ} {c : C}
    {t : Finset (Fin n)} (ht : IsBoundaryFlag R e c (q + 1) t) :
    R.fundamentalChain e ε (q + 1) c (insert (e c) t) =
      (-1) ^ (q + 1) * ∑ f, ε f c * R.fundamentalChain e ε q f t := by
  have hlt : ∀ v ∈ t, v < e c := fun v hv => by
    simpa using (ht.2.1 v hv).lt_of_monotone he
  rw [fundamentalChain, if_pos ⟨Finset.mem_insert_self _ _,
    (Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun v hv => (hlt v hv).le⟩⟩,
    Finset.erase_insert fun h => (hlt _ h).false]

/-- **The bases of the flags with a given top cell.** -/
theorem exists_cellBasis (hε : R.IsIncidence ε) (he : ∀ a b, R.dim a < R.dim b → e a < e b)
    (c : C) [∀ q, Fintype {t // IsBoundaryFlag R e c q t}] :
    ∃ (σ : ℕ → ℕ) (s : ∀ q, Fin (σ q) → Finset (Fin n) → ℤ), σ 0 = 0 ∧
      (∀ q a t, s q a t ≠ 0 → IsBoundaryFlag R e c q t) ∧
      ∀ q, ∃ b : Module.Basis ({_u : Unit // R.dim c = q} ⊕ (Fin (σ (q + 1)) ⊕ Fin (σ q))) ℤ
          ({t // IsBoundaryFlag R e c q t} → ℤ),
        ⇑b = Sum.elim (fun _ t => R.fundamentalChain e ε q c (insert (e c) t.1))
          (Sum.elim (fun a t => flagBoundary (s (q + 1) a) t.1) fun a t => s q a t.1) := by
  classical
  set k := R.dim c with hk
  let ι : ℕ → Type := fun q => {t // IsBoundaryFlag R e c q t}
  let ext : ∀ q, (ι q → ℤ) → Finset (Fin n) → ℤ := fun q z t =>
    if h : IsBoundaryFlag R e c q t then z ⟨t, h⟩ else 0
  have hext : ∀ q z t, ext q z t ≠ 0 → IsBoundaryFlag R e c q t := fun q z t h =>
    by_contra fun hn => h (dif_neg hn)
  let M : ∀ q, (ι (q + 1) → ℤ) →ₗ[ℤ] (ι q → ℤ) := fun q =>
    Matrix.mulVecLin (flagMatrix (IsBoundaryFlag R e c q) (IsBoundaryFlag R e c (q + 1)))
  have hMapply : ∀ q z (t : ι q), M q z t = flagBoundary (ext (q + 1) z) t.1 := by
    intro q z t
    rw [← sum_flagMatrix_mul _ (hext (q + 1) z) t]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp [ext, t'.2]
  have hmono : ∀ {q s v}, IsBoundaryFlag R e c (q + 1) (insert v s) → v ∉ s →
      IsBoundaryFlag R e c q s := by
    rintro q s v ⟨h1, h2, h3⟩ hv
    refine ⟨?_, fun w hw => h2 w (Finset.mem_insert_of_mem hw), fun a ha b hb =>
      h3 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    rw [Finset.card_insert_of_notMem hv] at h1
    omega
  have hbd : ∀ q z s, flagBoundary (ext (q + 1) z) s ≠ 0 → IsBoundaryFlag R e c q s := by
    intro q z s h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hv with hvs
    · exact absurd rfl hv
    · exact hmono (hext _ _ _ (right_ne_zero_of_mul hv)) hvs
  have hM : ∀ q, M q ∘ₗ M (q + 1) = 0 := fun q => LinearMap.ext fun z => funext fun t => by
    have h : ext (q + 1) (M (q + 1) z) = flagBoundary (ext (q + 2) z) := funext fun s => by
      by_cases hs : IsBoundaryFlag R e c (q + 1) s
      · simp only [ext, dif_pos hs, hMapply]
      · rw [show ext (q + 1) (M (q + 1) z) s = 0 from dif_neg hs]
        exact (by_contra fun h => hs (hbd _ _ _ (Ne.symm h)))
    rw [LinearMap.comp_apply, hMapply, h, flagBoundary_flagBoundary]
    rfl
  have hbig : ∀ q, k < q → IsEmpty (ι q) := fun q hq => ⟨fun t => by
    obtain ⟨h1, h2, h3⟩ := t.2
    have hinj : Set.InjOn (fun v => R.dim (e.symm v)) (t.1 : Set (Fin n)) :=
      fun a ha b hb h => by_contra fun hne => by
        simp only at h
        rcases h3 a ha b hb hne with hab | hab <;> have := hab.dim_lt <;> omega
    have hle := Finset.card_le_card_of_injOn (t := Finset.range k) _
      (fun v hv => Finset.mem_range.2 (h2 v hv).dim_lt) hinj
    rw [h1, Finset.card_range] at hle
    omega⟩
  let z : ι k → ℤ := fun t => R.fundamentalChain e ε k c (insert (e c) t.1)
  have hz : z ≠ 0 := fun h => by
    obtain ⟨s, hs⟩ := exists_fundamentalChain_eq_unit hε he k c rfl
    have hs0 : R.fundamentalChain e ε k c s ≠ 0 := fun h => by simp [h] at hs
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := of_fundamentalChain_ne_zero hε he k c s hs0
    refine hs0 ?_
    have ht : IsBoundaryFlag R e c k (s.erase (e c)) := by
      refine ⟨by rw [Finset.card_erase_of_mem h1, h3]; omega,
        fun v hv => h5 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv),
        fun a ha b hb hne => h4.2 _ (Finset.mem_map_of_mem _ (Finset.mem_of_mem_erase ha)) _
          (Finset.mem_map_of_mem _ (Finset.mem_of_mem_erase hb))
          fun h => hne (e.symm.injective h)⟩
    have := congrFun h ⟨_, ht⟩
    simpa [z, Finset.insert_erase h1] using this
  have hpow : ∀ m : ℕ, ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := fun m => by
    rw [← pow_add, Even.neg_one_pow ⟨m, rfl⟩]
  have hbot : 0 < k → LinearMap.range (M 0) = ⊤ := fun hpos => by
    obtain ⟨f, hf⟩ := hε.exists_unit c (by omega)
    have hfc := (hε.support f c fun h => by simp [h] at hf).2
    refine LinearMap.range_eq_top.2 fun y => ⟨fun t => if t.1 = {e f} then
      y ⟨∅, Finset.card_empty, by simp, by simp⟩ else 0, funext fun t => ?_⟩
    have ht : t.1 = ∅ := Finset.card_eq_zero.1 t.2.1
    rw [hMapply, ht, flagBoundary, Finset.sum_eq_single (e f)]
    · have hef : IsBoundaryFlag R e c (0 + 1) {e f} :=
        ⟨Finset.card_singleton _, by simpa using hfc, by simp⟩
      simp [ext, hef, flagSign, Finset.filter_singleton]
      exact congrArg y (Subtype.ext ht.symm)
    · intro v _ hv
      simp [ext, hv]
    · simp
  have hexact : ∀ q, q + 1 < k → LinearMap.ker (M q) ≤ LinearMap.range (M (q + 1)) := by
    intro q hq y hy
    obtain ⟨w, hw, hw'⟩ := exists_flagBoundary_eq hq (ext (q + 1) y) (hext _ y)
      fun t ht => by simpa [hMapply] using congrFun hy ⟨t, ht⟩
    refine ⟨fun t => w t.1, funext fun t => ?_⟩
    have h : ext (q + 2) (fun t => w t.1) = w := funext fun s => by
      by_cases hs : IsBoundaryFlag R e c (q + 2) s
      · exact dif_pos hs
      · rw [show w s = 0 from by_contra fun h => hs (hw s h)]
        exact dif_neg hs
    rw [hMapply, h, hw' t.1 t.2]
    exact dif_pos t.2
  have htop : ∀ v : ι k → ℤ, (∀ q (h : q + 1 = k), M q (h ▸ v) = 0) → ∃ a : ℤ, v = a • z := by
    intro v hv
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · refine ⟨v ⟨∅, by simp [IsBoundaryFlag, h0]⟩, funext fun t => ?_⟩
      have ht : t.1 = ∅ := Finset.card_eq_zero.1 (by rw [t.2.1, h0])
      have hz1 : z t = 1 := by
        show R.fundamentalChain e ε k c (insert (e c) t.1) = 1
        rw [ht, h0]
        simp [fundamentalChain, ← hk, h0]
      rw [Pi.smul_apply, smul_eq_mul, hz1, mul_one]
      exact congrArg v (Subtype.ext ht)
    · obtain ⟨q, hq⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      clear_value k
      subst hq
      obtain ⟨a, ha⟩ := exists_eq_mul_boundaryChain hε he hk.symm (ext (q + 1) v) (hext _ v)
        fun t ht => by simpa [hMapply] using congrFun (hv q rfl) ⟨t, ht⟩
      refine ⟨a * (-1) ^ (q + 1), funext fun t => ?_⟩
      have := ha t.1
      simp only [ext, dif_pos t.2] at this
      rw [this, Pi.smul_apply, smul_eq_mul]
      show _ = _ * R.fundamentalChain e ε (q + 1) c (insert (e c) t.1)
      rw [fundamentalChain_insert he t.2]
      linear_combination -(a * ∑ f, ε f c * R.fundamentalChain e ε q f t.1) * hpow (q + 1)
  have hcyc : ∀ q (h : q + 1 = k), M q (h ▸ z) = 0 := by
    intro q hq
    clear_value k
    subst hq
    funext t
    set b := fun s => ∑ f, ε f c * R.fundamentalChain e ε q f s with hb
    have h : ext (q + 1) z = fun s => (-1) ^ (q + 1) * b s := funext fun s => by
      by_cases hs : IsBoundaryFlag R e c (q + 1) s
      · simp only [ext, dif_pos hs, z]
        exact fundamentalChain_insert he hs
      · rw [show b s = 0 from by_contra fun h =>
          hs (isBoundaryFlag_of_boundaryChain_ne_zero hε he h), mul_zero]
        exact dif_neg hs
    show M q z t = 0
    rw [hMapply, h, show (fun s => (-1) ^ (q + 1) * b s) =
      fun s => ∑ _i ∈ ({()} : Finset Unit), (-1) ^ (q + 1) * b s by simp,
      flagBoundary_sum, Finset.sum_singleton, mul_eq_zero]
    right
    rw [hb, flagBoundary_sum]
    cases q with
    | zero =>
      refine (Finset.sum_congr rfl fun f _ => ?_).trans (hε.edge c hk.symm)
      by_cases hf : ε f c = 0
      · simp [hf]
      · have hd : R.dim f = 0 := by have := (hε.support f c hf).1; omega
        rw [Finset.card_eq_zero.1 t.2.1, flagBoundary, Finset.sum_eq_single (e f)]
        · simp [fundamentalChain, flagSign, Finset.filter_singleton, hd]
        · intro v _ hv
          simp [fundamentalChain, hv]
        · simp
    | succ p =>
      simp only [fun f => flagBoundary_fundamentalChain hε he p f t.1 t.2.1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      simp only [mul_left_comm (ε _ c), ← mul_assoc, ← Finset.sum_mul, hε.mul_self, zero_mul]
  obtain ⟨σ, s, hσ0, hσbig, hlow, bk, hbk⟩ :=
    Torsion.exists_splitting_of_exact_below M hM k z hz hbot hexact htop hcyc
  refine ⟨σ, fun q a => ext q (s q a), hσ0, fun q a t => hext q _ t, fun q => ?_⟩
  have hs : ∀ q a, (fun t : ι q => ext q (s q a) t.1) = s q a := fun q a =>
    funext fun t => dif_pos t.2
  rcases lt_trichotomy q k with hq | hq | hq
  · have : IsEmpty {_u : Unit // k = q} := ⟨fun u => by have := u.2; omega⟩
    obtain ⟨b, hb⟩ := hlow q hq
    refine ⟨b.reindex (Equiv.emptySum _ _).symm, funext fun i => ?_⟩
    rcases i with u | i | i
    · exact isEmptyElim u
    · funext t
      simp [hb, hMapply]
    · simp [hb]
      exact (hs _ i).symm
  · subst hq
    have : IsEmpty (Fin (σ (k + 1))) := by rw [hσbig _ (Nat.lt_succ_self k)]; infer_instance
    have : Unique {_u : Unit // k = k} := ⟨⟨⟨(), rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    refine ⟨bk.reindex ((Equiv.ofUnique _ _).sumCongr (Equiv.emptySum _ _).symm),
      funext fun i => ?_⟩
    rcases i with u | i | i
    · simp [hbk, z]
      rfl
    · exact isEmptyElim i
    · simp [hbk]
      exact (hs _ i).symm
  · have := hbig q hq
    have : IsEmpty {_u : Unit // k = q} := ⟨fun u => by have := u.2; omega⟩
    have : IsEmpty (Fin (σ (q + 1))) := by rw [hσbig _ (by omega)]; infer_instance
    have : IsEmpty (Fin (σ q)) := by rw [hσbig _ hq]; infer_instance
    exact ⟨Module.Basis.empty _, funext fun i => isEmptyElim i⟩

end Topology.RegularCells
