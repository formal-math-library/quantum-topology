import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.ModularLattice

/-!
# Graded `p`-complexes over a field

A `p`-complex is a graded vector space with a homogeneous endomorphism `d` such that `d ^ p = 0`.
It has a homogeneous basis that consists of strings `v, d v, ..., d ^ a v` with `a < p`, without
any finiteness hypothesis (`PComplex.exists_string_basis`), from which the dimensions of the
graded pieces are read off (`PComplex.finrank_piece`).
-/

universe u v

open DirectSum Module

namespace PComplex

variable {k : Type v} [Field k] {M : Type u} [AddCommGroup M] [Module k M]
  (𝒜 : ℤ → Submodule k M) {δ : ℤ} {p : ℕ} {d : M →ₗ[k] M}

variable {𝒜} in
/-- The powers of a homogeneous map of degree `δ` are homogeneous. -/
theorem pow_mem (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (i : ℕ) {n : ℤ} {m : M}
    (hm : m ∈ 𝒜 n) : (d ^ i) m ∈ 𝒜 (n + i * δ) := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact hd _ _ ih

/-- Powers of the differential from the `p`th on vanish. -/
theorem pow_apply_eq_zero (hp : d ^ p = 0) {i : ℕ} (hi : p ≤ i) (m : M) : (d ^ i) m = 0 := by
  rw [← Nat.sub_add_cancel hi, pow_add, hp, mul_zero, LinearMap.zero_apply]

variable [DirectSum.Decomposition 𝒜]

/-- The homogeneous components of the image of a vector under a map of degree `c`. -/
theorem decompose_map {f : M →ₗ[k] M} {c : ℤ} (hf : ∀ n, ∀ m ∈ 𝒜 n, f m ∈ 𝒜 (n + c)) (m : M)
    (n : ℤ) : (decompose 𝒜 (f m) (n + c) : M) = f (decompose 𝒜 m n : M) := by
  induction m using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rcases eq_or_ne i n with rfl | h
    · rw [decompose_of_mem_same 𝒜 (hf i m m.2), decompose_of_mem_same 𝒜 m.2]
    · rw [decompose_of_mem_ne 𝒜 (hf i m m.2) (by omega), decompose_of_mem_ne 𝒜 m.2 h, map_zero]
  | add x y hx hy => simp [decompose_add, hx, hy]

/-- If a vector is killed by `d`, so are its components. -/
theorem decompose_mem_ker (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) {m : M} (hm : d m = 0) (n : ℤ) :
    d (decompose 𝒜 m n : M) = 0 := by
  rw [← decompose_map 𝒜 hd, hm]
  simp

/-- If a vector is in the range of a power of `d`, so are its components. -/
theorem decompose_mem_range (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) {m : M} (i : ℕ)
    (hm : m ∈ LinearMap.range (d ^ i)) (n : ℤ) :
    (decompose 𝒜 m n : M) ∈ LinearMap.range (d ^ i) := by
  obtain ⟨w, rfl⟩ := hm
  have h := decompose_map 𝒜 (fun _ _ h => pow_mem hd i h) w (n - i * δ)
  rw [sub_add_cancel] at h
  exact ⟨_, h.symm⟩

omit [DirectSum.Decomposition 𝒜] in
/-- Complements of the next step of the socle filtration, degree by degree. -/
theorem exists_socle_complement (i : ℕ) (n : ℤ) :
    ∃ C : Submodule k M, C ≤ LinearMap.ker d ⊓ LinearMap.range (d ^ i) ⊓ 𝒜 n ∧
      Disjoint (LinearMap.ker d ⊓ LinearMap.range (d ^ (i + 1)) ⊓ 𝒜 n) C ∧
      LinearMap.ker d ⊓ LinearMap.range (d ^ i) ⊓ 𝒜 n ≤
        LinearMap.ker d ⊓ LinearMap.range (d ^ (i + 1)) ⊓ 𝒜 n ⊔ C := by
  obtain ⟨C, hC⟩ :=
    Submodule.exists_isCompl (LinearMap.ker d ⊓ LinearMap.range (d ^ (i + 1)) ⊓ 𝒜 n)
  have hle : LinearMap.ker d ⊓ LinearMap.range (d ^ (i + 1)) ⊓ 𝒜 n ≤
      LinearMap.ker d ⊓ LinearMap.range (d ^ i) ⊓ 𝒜 n :=
    inf_le_inf_right _ (inf_le_inf_left _
      (by rw [pow_succ]; exact LinearMap.range_comp_le_range _ _))
  refine ⟨C ⊓ (LinearMap.ker d ⊓ LinearMap.range (d ^ i) ⊓ 𝒜 n), inf_le_right,
    hC.disjoint.mono_right inf_le_left, ?_⟩
  rw [← sup_inf_assoc_of_le _ hle, hC.sup_eq_top, top_inf_eq]

/-- The complements in the socle filtration are independent. -/
theorem iSupIndep_socle {C : Fin p × ℤ → Submodule k M}
    (hle : ∀ x, C x ≤ LinearMap.ker d ⊓ LinearMap.range (d ^ (x.1 : ℕ)) ⊓ 𝒜 x.2)
    (hdis : ∀ x,
      Disjoint (LinearMap.ker d ⊓ LinearMap.range (d ^ ((x.1 : ℕ) + 1)) ⊓ 𝒜 x.2) (C x)) :
    iSupIndep C := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero C).mpr fun s v hv hsum => ?_
  by_contra hne
  obtain ⟨x, hx⟩ : ({x ∈ s | v x ≠ 0}).Nonempty := by
    simpa [Finset.Nonempty, Finset.mem_filter] using hne
  obtain ⟨x₀, hx₀, hmin⟩ :=
    Finset.exists_min_image {x ∈ s | v x ≠ 0} (fun x => (x.1 : ℕ)) ⟨x, hx⟩
  rw [Finset.mem_filter] at hx₀
  have hproj : ∑ x ∈ s, (decompose 𝒜 (v x) x₀.2 : M) = 0 := by
    rw [← AddSubmonoidClass.coe_finsetSum, ← DFinsupp.finsetSum_apply, ← decompose_sum, hsum,
      decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
  rw [← Finset.add_sum_erase s _ hx₀.1,
    decompose_of_mem_same 𝒜 (hle x₀ (hv x₀ hx₀.1)).2] at hproj
  refine hx₀.2 (Submodule.disjoint_def.mp (hdis x₀) _ ?_ (hv x₀ hx₀.1))
  rw [eq_neg_of_add_eq_zero_left hproj]
  refine neg_mem (sum_mem fun y hy => ?_)
  rw [Finset.mem_erase] at hy
  have hy' := hle y (hv y hy.2)
  rcases eq_or_ne (v y) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne y.2 x₀.2 with h2 | h2
  · rw [← h2, decompose_of_mem_same 𝒜 hy'.2]
    have h1 : (x₀.1 : ℕ) + 1 ≤ y.1 := by
      have := hmin y (Finset.mem_filter.mpr ⟨hy.2, h0⟩)
      have : (x₀.1 : ℕ) ≠ y.1 := fun h => hy.1 (Prod.ext (Fin.ext h.symm) h2)
      omega
    refine ⟨⟨hy'.1.1, ?_⟩, hy'.2⟩
    obtain ⟨w, hw⟩ := hy'.1.2
    refine ⟨(d ^ ((y.1 : ℕ) - ((x₀.1 : ℕ) + 1))) w, ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' h1, hw]
  · rw [decompose_of_mem_ne 𝒜 hy'.2 h2]
    exact zero_mem _

/-- **A graded `p`-complex over a field is a sum of strings**: it has a basis
`d ^ j (v t)`, `j ≤ a t`, with `v t` homogeneous of degree `e t`, `a t < p` and
`d ^ (a t + 1) (v t) = 0`. -/
theorem exists_string_basis (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hp : d ^ p = 0) :
    ∃ (ι : Type u) (a : ι → ℕ) (e : ι → ℤ) (v : ι → M) (b : Basis (Σ t, Fin (a t + 1)) k M),
      (∀ t, v t ∈ 𝒜 (e t) ∧ a t < p ∧ (d ^ (a t + 1)) (v t) = 0) ∧
        ∀ x, b x = (d ^ (x.2 : ℕ)) (v x.1) := by
  classical
  choose C hle hdis hsup using fun x : Fin p × ℤ => exists_socle_complement (d := d) 𝒜 x.1 x.2
  let ι : Type u := Σ x : Fin p × ℤ, Basis.ofVectorSpaceIndex k (C x)
  let c : ι → M := fun t => ((Basis.ofVectorSpace k (C t.1) t.2 : C t.1) : M)
  have hc (t : ι) := hle t.1 (Basis.ofVectorSpace k (C t.1) t.2).2
  choose w hw using fun t : ι => (hc t).1.2
  let e : ι → ℤ := fun t => t.1.2 - (t.1.1 : ℕ) * δ
  let v : ι → M := fun t => (decompose 𝒜 (w t) (e t) : M)
  have hv (t : ι) : (d ^ (t.1.1 : ℕ)) (v t) = c t := by
    rw [← decompose_map 𝒜 (fun _ _ h => pow_mem hd _ h), hw, sub_add_cancel,
      decompose_of_mem_same 𝒜 (hc t).2]
  have hv' (t : ι) : (d ^ ((t.1.1 : ℕ) + 1)) (v t) = 0 := by
    rw [pow_succ', Module.End.mul_apply, hv]
    exact (hc t).1.1
  have hspanC (x : Fin p × ℤ) :
      Submodule.span k (Set.range fun i => c ⟨x, i⟩) = C x := by
    have h := congrArg (Submodule.map (C x).subtype) (Basis.ofVectorSpace k (C x)).span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
    exact h
  have hli : LinearIndependent k c := by
    refine linearIndependent_iUnion_finite (f := fun x i => c ⟨x, i⟩) (fun x => ?_)
      fun x s _ hxs => ?_
    · exact (Basis.ofVectorSpace k (C x)).linearIndependent.map' (C x).subtype
        (Submodule.ker_subtype _)
    · simp only [hspanC]
      exact (iSupIndep_socle 𝒜 hle hdis x).mono_right
        (iSup₂_le fun y hy => le_iSup₂_of_le y (fun (h : y = x) => hxs (h ▸ hy)) le_rfl)
  let B : (Σ t : ι, Fin ((t.1.1 : ℕ) + 1)) → M := fun x => (d ^ (x.2 : ℕ)) (v x.1)
  have hBli : LinearIndependent k B := by
    rw [linearIndependent_iff']
    intro s g hg
    by_contra hne
    obtain ⟨x, hx⟩ : ({x ∈ s | g x ≠ 0}).Nonempty := by
      simpa [Finset.Nonempty, Finset.mem_filter] using hne
    obtain ⟨x₀, hx₀, hmax⟩ :=
      Finset.exists_max_image {x ∈ s | g x ≠ 0} (fun x => (x.1.1.1 : ℕ) - x.2) ⟨x, hx⟩
    set r := (x₀.1.1.1 : ℕ) - x₀.2 with hr
    have h := congrArg (d ^ r) hg
    rw [map_sum, map_zero, ← Finset.sum_filter_of_ne (s := s)
      (p := fun x => g x ≠ 0 ∧ (x.1.1.1 : ℕ) - x.2 = r) ?_] at h
    · have hinj : Set.InjOn (fun x => x.1)
          ({x ∈ s | g x ≠ 0 ∧ (x.1.1.1 : ℕ) - x.2 = r} :
            Set (Σ t : ι, Fin ((t.1.1 : ℕ) + 1))) := by
        rintro ⟨t, j⟩ hj ⟨t', j'⟩ hj' (rfl : t = t')
        obtain rfl : j = j' := Fin.ext (by
          have h1 := hj.2.2
          have h2 := hj'.2.2
          have := j.isLt
          have := j'.isLt
          dsimp at h1 h2
          omega)
        rfl
      have hli' := (hli.linearIndepOn (Sigma.fst ''
        ({x ∈ s | g x ≠ 0 ∧ (x.1.1.1 : ℕ) - x.2 = r} : Set _))).comp_of_image hinj
      rw [linearIndepOn_iff'] at hli'
      have h0 := hli' {x ∈ s | g x ≠ 0 ∧ (x.1.1.1 : ℕ) - x.2 = r} g (by simp) ?_ x₀
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx₀).1, (Finset.mem_filter.mp hx₀).2, rfl⟩)
      · exact (Finset.mem_filter.mp hx₀).2 h0
      · refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) h
        rw [map_smul, Function.comp_apply, ← hv, ← Module.End.mul_apply, ← pow_add,
          show r + (x.2 : ℕ) = x.1.1.1 by
            have := (Finset.mem_filter.mp hx).2.2
            have := x.2.isLt
            omega]
    · intro x hx hne'
      have hg0 : g x ≠ 0 := fun h0 => hne' (by simp [h0])
      refine ⟨hg0, le_antisymm (hmax x (Finset.mem_filter.mpr ⟨hx, hg0⟩)) ?_⟩
      by_contra hlt
      refine hne' ?_
      have := x.2.isLt
      rw [map_smul, ← Module.End.mul_apply, ← pow_add,
        ← Nat.sub_add_cancel (show (x.1.1.1 : ℕ) + 1 ≤ r + x.2 by omega), pow_add,
        Module.End.mul_apply, hv', map_zero, smul_zero]
  have hsoc : ∀ j r : ℕ, p ≤ r + j → ∀ n,
      LinearMap.ker d ⊓ LinearMap.range (d ^ r) ⊓ 𝒜 n ≤
        (Submodule.span k (Set.range B)).map (d ^ r) := by
    intro j
    induction j with
    | zero =>
      rintro r hr n m ⟨⟨-, w', hw'⟩, -⟩
      rw [← hw', pow_apply_eq_zero hp (by simpa using hr)]
      exact zero_mem _
    | succ j ih =>
      intro r hr n
      rcases le_or_gt p r with hpr | hrp
      · rintro m ⟨⟨-, w', hw'⟩, -⟩
        rw [← hw', pow_apply_eq_zero hp hpr]
        exact zero_mem _
      refine (hsup (⟨r, hrp⟩, n)).trans (sup_le ((ih (r + 1) (by omega) n).trans ?_) ?_)
      · rintro m ⟨u', hu', rfl⟩
        refine ⟨d u', ?_, by rw [pow_succ, Module.End.mul_apply]⟩
        refine (Submodule.span_le (p := (Submodule.span k (Set.range B)).comap d)).mpr ?_ hu'
        rintro _ ⟨⟨t, i⟩, rfl⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
        · simp [B, hi, ← Module.End.mul_apply, ← pow_succ', hv']
        · exact Submodule.subset_span ⟨⟨t, ⟨i + 1, by omega⟩⟩, by
            simp [B, pow_succ']⟩
      · rw [← hspanC, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨v ⟨_, i⟩, Submodule.subset_span ⟨⟨⟨_, i⟩, 0⟩, by simp [B]⟩, hv ⟨(⟨r, hrp⟩, n), i⟩⟩
  have hker : ∀ r, LinearMap.ker (d ^ r) ≤ Submodule.span k (Set.range B) := by
    intro r
    induction r with
    | zero => intro m hm; simp_all
    | succ r ih =>
      intro m hm
      have hmem : (d ^ r) m ∈ (Submodule.span k (Set.range B)).map (d ^ r) := by
        rw [← sum_support_decompose 𝒜 ((d ^ r) m)]
        refine sum_mem fun n _ => hsoc p r (by omega) n ⟨⟨?_, ?_⟩, Subtype.coe_prop _⟩
        · refine decompose_mem_ker 𝒜 hd ?_ n
          rw [← Module.End.mul_apply, ← pow_succ']
          exact hm
        · exact decompose_mem_range 𝒜 hd r ⟨m, rfl⟩ n
      obtain ⟨u', hu', heq⟩ := hmem
      rw [show m = (m - u') + u' from (sub_add_cancel m u').symm]
      exact add_mem (ih (by simp [heq])) hu'
  refine ⟨ι, fun t => t.1.1, e, v,
    Basis.mk hBli fun m _ => hker p (by simp [hp]),
    fun t => ⟨Subtype.coe_prop _, t.1.1.isLt, hv' t⟩, fun x => by simp [B]⟩

omit [DirectSum.Decomposition 𝒜] in
/-- The range of `d ^ (p - 1)` is spanned by last members of strings of length `p`. -/
theorem range_pow_pred_le_span {ι : Type*} {a : ι → ℕ} {v : ι → M}
    (b : Basis (Σ t, Fin (a t + 1)) k M) (ha : ∀ t, a t < p)
    (hv : ∀ t, (d ^ (a t + 1)) (v t) = 0) (hb : ∀ x, b x = (d ^ (x.2 : ℕ)) (v x.1)) :
    LinearMap.range (d ^ (p - 1)) ≤ Submodule.span k (b '' {x | a x.1 = p - 1}) := by
  rw [LinearMap.range_le_iff_comap, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨t, j⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hb, ← Module.End.mul_apply, ← pow_add]
  rcases le_or_gt (p - 1 + j) (a t) with hle | hlt
  · have := ha t
    exact Submodule.subset_span
      ⟨⟨t, Fin.last (a t)⟩, show a t = p - 1 by omega, by
        rw [hb, show p - 1 + (j : ℕ) = a t by omega, Fin.val_last]⟩
  · rw [← Nat.sub_add_cancel (show a t + 1 ≤ p - 1 + j by omega), pow_add,
      Module.End.mul_apply, hv, map_zero]
    exact zero_mem _

variable {𝒜} in
/-- The homogeneous piece of degree `n` is spanned by the members of a homogeneous basis that have
degree `n`. -/
theorem piece_eq_span {κ : Type*} (b : Basis κ k M) (deg : κ → ℤ)
    (hb : ∀ x, b x ∈ 𝒜 (deg x)) (n : ℤ) : 𝒜 n = Submodule.span k (b '' {x | deg x = n}) := by
  refine le_antisymm (fun m hm => ?_) (Submodule.span_le.mpr ?_)
  · have h : m ∈ Submodule.span k (Set.range b) := b.mem_span m
    rw [← decompose_of_mem_same 𝒜 hm]
    clear hm
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rcases eq_or_ne (deg y) n with hy | hy
      · subst hy
        rw [decompose_of_mem_same 𝒜 (hb y)]
        exact Submodule.subset_span ⟨y, rfl, rfl⟩
      · rw [decompose_of_mem_ne 𝒜 (hb y) hy]
        exact zero_mem _
    | zero => simp
    | add x y _ _ hx hy => simpa [decompose_add] using add_mem hx hy
    | smul c x _ hx =>
      rw [decompose_smul]
      exact Submodule.smul_mem _ c hx
  · rintro _ ⟨x, rfl, rfl⟩
    exact hb x

variable {𝒜} in
/-- The dimension of a homogeneous piece counts the members of a homogeneous basis of that
degree. -/
theorem finrank_piece {κ : Type*} (b : Basis κ k M) (deg : κ → ℤ)
    (hb : ∀ x, b x ∈ 𝒜 (deg x)) (n : ℤ) [Fintype {x // deg x = n}] :
    finrank k (𝒜 n) = Fintype.card {x // deg x = n} := by
  rw [piece_eq_span b deg hb n, ← finrank_span_eq_card
    (b.linearIndependent.comp (Subtype.val : {x // deg x = n} → κ) Subtype.val_injective)]
  rw [Set.range_comp, Subtype.range_coe_subtype]

end PComplex
