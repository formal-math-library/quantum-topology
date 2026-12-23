/-
Sections of a sheaf on the common parts of affine charts, as submodules of one vector space.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Coboundary
import Canon.Lemmas.StatementNotions.GenusOne.LatticeRegular
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Systems of sections on charts

The field `K` is the function field of a projective scheme over `R` with the homogeneous coordinates
`z a`, and the vector space `W` over `K` is the generic fibre of a sheaf without torsion. Then the
sections on the common parts of the charts `z a ≠ 0` are submodules of `W`.

## Main definitions

* `StatementNotions.GenusOne.IsChartSystem`: a family of sections.
* `StatementNotions.GenusOne.Covers`: some of the charts cover the others.

## Main results

* `StatementNotions.GenusOne.IsChartSystem.isExactOn`: the complex of a covering is exact over each
  chart.
* `StatementNotions.GenusOne.IsChartSystem.isWeaklyRegular_of_covers`: weak regularity is local.
* `StatementNotions.GenusOne.IsChartSystem.atPrime`, `covers_atPrime`: localisation at a prime.
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R K W : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup W] [Module R W]
  [Module K W] [IsScalarTower R K W] {Ω : Type} [LinearOrder Ω]

/-- The submodules `G t` are the sections of a sheaf on the common parts of the charts `z a ≠ 0`,
`a ∈ t`, where the `z a` are homogeneous coordinates. -/
structure IsChartSystem (z : Ω → K) (G : Finset Ω → Submodule R W) : Prop where
  ne_zero : ∀ a, z a ≠ 0
  mono : Monotone G
  smul_mem : ∀ a, ∀ t, ∀ b ∈ t, ∀ w ∈ G t, (z a / z b) • w ∈ G t
  exists_smul_mem : ∀ a, ∀ t, ∀ b ∈ t, ∀ w ∈ G (insert a t), ∃ k : ℕ, (z a / z b) ^ k • w ∈ G t

/-- The charts of `A` cover all charts. -/
def Covers (z : Ω → K) (G : Finset Ω → Submodule R W) (A : Finset Ω) : Prop :=
  ∀ b, ∃ g : Ω → K, ∑ a ∈ A, g a * (z a / z b) = 1 ∧
    ∀ a ∈ A, ∀ t, b ∈ t → ∀ w ∈ G t, g a • w ∈ G t

variable {z : Ω → K} {G : Finset Ω → Submodule R W}

omit [Algebra R K] [IsScalarTower R K W] in
theorem Covers.mono {A A' : Finset Ω} (h : A ⊆ A') (hA : Covers z G A) : Covers z G A' := by
  intro b
  obtain ⟨g, hg, hgG⟩ := hA b
  refine ⟨fun a => if a ∈ A then g a else 0, ?_, fun a _ t ht w hw => ?_⟩
  · rw [← hg, ← Finset.sum_subset h fun a _ ha => by simp [ha]]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · dsimp only
    split_ifs with ha
    · exact hgG a ha t ht w hw
    · rw [zero_smul]
      exact zero_mem _

/-- The scalars that act on the sections over all parts of the chart of `b`. -/
def actingScalars (G : Finset Ω → Submodule R W) (b : Ω) : Subring K where
  carrier := {g | ∀ t, b ∈ t → ∀ w ∈ G t, g • w ∈ G t}
  mul_mem' hf hg t ht w hw := by
    rw [mul_smul]
    exact hf t ht _ (hg t ht w hw)
  one_mem' t _ w hw := by rwa [one_smul]
  add_mem' hf hg t ht w hw := by
    rw [add_smul]
    exact add_mem (hf t ht w hw) (hg t ht w hw)
  zero_mem' t _ w _ := by
    rw [zero_smul]
    exact zero_mem _
  neg_mem' hf t ht w hw := by
    rw [neg_smul]
    exact neg_mem (hf t ht w hw)

omit [Algebra R K] [IsScalarTower R K W] in
theorem Covers.exists_pow (hG : IsChartSystem z G) {A : Finset Ω} (hA : Covers z G A) (b : Ω)
    (n : ℕ) : ∃ g : Ω → K, ∑ a ∈ A, g a * (z a / z b) ^ n = 1 ∧
      ∀ a ∈ A, ∀ t, b ∈ t → ∀ w ∈ G t, g a • w ∈ G t := by
  obtain ⟨g, hg, hgG⟩ := hA b
  let u : Ω → actingScalars G b := fun a => ⟨z a / z b, fun t ht => hG.smul_mem a t b ht⟩
  let g' : Ω → actingScalars G b := fun a =>
    if ha : a ∈ A then ⟨g a, fun t ht => hgG a ha t ht⟩ else 0
  have h₁ : ∑ a ∈ A, g' a * u a = 1 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← hg]
    exact Finset.sum_congr rfl fun a ha => by simp [g', u, ha])
  have h₂ := Ideal.sum_pow_mem_span_pow A (fun a => g' a * u a) n
  rw [h₁, one_pow, Ideal.span, Submodule.mem_span_image_finset_iff_exists_fun'] at h₂
  obtain ⟨c, hc⟩ := h₂
  refine ⟨fun a => c a * g' a ^ (n + 1) * u a, ?_, fun a _ t ht w hw =>
    (c a * g' a ^ (n + 1) * u a).2 t ht w hw⟩
  have h₃ := congrArg (actingScalars G b).subtype hc
  rw [map_sum, map_one] at h₃
  rw [← h₃]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [smul_eq_mul, map_mul, map_pow, Subring.subtype_apply, u]
  ring

omit [Algebra R K] [IsScalarTower R K W] in
theorem IsChartSystem.pow_smul_mem (hG : IsChartSystem z G) {a b : Ω} {t : Finset Ω} (hb : b ∈ t)
    {w : W} {k n : ℕ} (hw : (z a / z b) ^ k • w ∈ G t) (h : k ≤ n) : (z a / z b) ^ n • w ∈ G t := by
  induction n, h using Nat.le_induction with
  | base => exact hw
  | succ n _ ih =>
    rw [pow_succ', mul_smul]
    exact hG.smul_mem a t b hb _ ih

omit [Algebra R K] [IsScalarTower R K W] in
/-- The complex of the sections over a chart is exact. -/
theorem IsChartSystem.isExactOn (hG : IsChartSystem z G) {A : Finset Ω} (hA : Covers z G A)
    (b : Ω) : IsExactOn G A {b} := by
  refine IsExactOn.of_partition (K := K) fun c hc => ?_
  have h : ∀ p : Ω × Finset Ω, ∃ k : ℕ, p.1 ∈ A → p.2 ⊆ A →
      (z p.1 / z b) ^ k • c (insert p.1 p.2) ∈ G ({b} ∪ p.2) := fun p => by
    by_cases hp : p.1 ∈ A ∧ p.2 ⊆ A
    · obtain ⟨k, hk⟩ := hG.exists_smul_mem p.1 ({b} ∪ p.2) b (by simp) (c (insert p.1 p.2)) (by
        rw [← Finset.union_insert]
        exact hc _ (Finset.insert_subset hp.1 hp.2))
      exact ⟨k, fun _ _ => hk⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hp⟩
  choose k hk using h
  obtain ⟨g, hg, hgG⟩ := hA.exists_pow hG b ((A ×ˢ A.powerset).sup k)
  refine ⟨fun a => g a * (z a / z b) ^ (A ×ˢ A.powerset).sup k, hg, fun a ha t ht _ => ?_⟩
  rw [mul_smul]
  exact hgG a ha _ (by simp) _ (hG.pow_smul_mem (by simp) (hk (a, t) ha ht)
    (Finset.le_sup (Finset.mem_product.2 ⟨ha, Finset.mem_powerset.2 ht⟩)))

theorem IsChartSystem.exists_smul_mem_smul (hG : IsChartSystem z G) (I : Ideal R) {a b : Ω}
    {t : Finset Ω} (hb : b ∈ t) {v : W} (hv : v ∈ I • G (insert a t)) :
    ∃ k : ℕ, ∀ n ≥ k, (z a / z b) ^ n • v ∈ I • G t := by
  induction hv using Submodule.smul_induction_on' with
  | smul r hr v hv =>
    obtain ⟨k, hk⟩ := hG.exists_smul_mem a t b hb v hv
    exact ⟨k, fun n hn => by
      rw [smul_comm]
      exact Submodule.smul_mem_smul hr (hG.pow_smul_mem hb hk hn)⟩
  | add v _ w _ hv hw =>
    obtain ⟨k, hk⟩ := hv
    obtain ⟨l, hl⟩ := hw
    exact ⟨max k l, fun n hn => by
      rw [smul_add]
      exact add_mem (hk n (le_of_max_le_left hn)) (hl n (le_of_max_le_right hn))⟩

theorem smul_mem_smul_of_forall {C : Submodule R W} {g : K} (hg : ∀ w ∈ C, g • w ∈ C) (I : Ideal R)
    {v : W} (hv : v ∈ I • C) : g • v ∈ I • C := by
  induction hv using Submodule.smul_induction_on' with
  | smul r hr v hv =>
    rw [smul_comm]
    exact Submodule.smul_mem_smul hr (hg v hv)
  | add v _ w _ hv hw =>
    rw [smul_add]
    exact add_mem hv hw

/-- A sequence that is weakly regular on the sections over some charts is weakly regular on the
sections over a smaller part. -/
theorem IsChartSystem.isWeaklyRegular_insert (hG : IsChartSystem z G) {t : Finset Ω}
    (ht : t.Nonempty) (a : Ω) {rs : List R} (h : IsWeaklyRegular (G t) rs) :
    IsWeaklyRegular (G (insert a t)) rs := by
  obtain ⟨b, hb⟩ := ht
  refine isWeaklyRegular_of_forall (α := Unit) (C := fun _ => G t) (fun I r h w hw hrw => ?_)
    fun _ => h
  obtain ⟨k, hk⟩ := hG.exists_smul_mem_smul I hb hrw
  obtain ⟨l, hl⟩ := hG.exists_smul_mem a t b hb w hw
  have h₁ := h () _ (hG.pow_smul_mem hb hl (le_max_right k l)) (by
    rw [smul_comm]
    exact hk _ (le_max_left k l))
  have h₂ := smul_mem_smul_of_forall (g := (z b / z a) ^ max k l) (fun v hv =>
    hG.pow_smul_mem (Finset.mem_insert_self a t) (k := 0) (by rwa [pow_zero, one_smul])
      (Nat.zero_le _)) I (Submodule.smul_mono le_rfl (hG.mono (Finset.subset_insert a t)) h₁)
  rwa [smul_smul, ← mul_pow, div_mul_div_comm, mul_comm (z b), div_self
    (mul_ne_zero (hG.ne_zero a) (hG.ne_zero b)), one_pow, one_smul] at h₂

theorem IsChartSystem.isWeaklyRegular_of_subset (hG : IsChartSystem z G) {s t : Finset Ω}
    (hs : s.Nonempty) (hst : s ⊆ t) {rs : List R} (h : IsWeaklyRegular (G s) rs) :
    IsWeaklyRegular (G t) rs := by
  have h' : ∀ u : Finset Ω, IsWeaklyRegular (G (u ∪ s)) rs := fun u => by
    induction u using Finset.induction_on with
    | empty => rwa [Finset.empty_union]
    | insert a u _ ih =>
      rw [Finset.insert_union]
      exact hG.isWeaklyRegular_insert (hs.mono Finset.subset_union_right) a ih
  rw [← Finset.union_eq_left.2 hst]
  exact h' t

/-- A sequence that is weakly regular on the sections over all parts of a covering is weakly
regular on the sections. -/
theorem IsChartSystem.isWeaklyRegular_of_covers (hG : IsChartSystem z G) {A t : Finset Ω}
    (hA : Covers z G A) (ht : t.Nonempty) {rs : List R}
    (h : ∀ a ∈ A, IsWeaklyRegular (G (insert a t)) rs) : IsWeaklyRegular (G t) rs := by
  obtain ⟨b, hb⟩ := ht
  refine isWeaklyRegular_of_forall (α := A) (C := fun a => G (insert a.1 t))
    (fun I r h w hw hrw => ?_) fun a => h a.1 a.2
  have h₁ : ∀ a : Ω, ∃ k : ℕ, a ∈ A → ∀ n ≥ k, (z a / z b) ^ n • w ∈ I • G t := fun a => by
    by_cases ha : a ∈ A
    · have hle : G t ≤ G (insert a t) := hG.mono (Finset.subset_insert a t)
      obtain ⟨k, hk⟩ := hG.exists_smul_mem_smul I hb
        (h ⟨a, ha⟩ w (hle hw) (Submodule.smul_mono le_rfl hle hrw))
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose k hk using h₁
  obtain ⟨g, hg, hgG⟩ := hA.exists_pow hG b (A.sup k)
  rw [← one_smul K w, ← hg, Finset.sum_smul]
  refine sum_mem fun a ha => ?_
  rw [mul_smul]
  exact smul_mem_smul_of_forall (hgG a ha t hb) I (hk a ha _ (Finset.le_sup ha))

/-- The localisation of a chart system. -/
theorem IsChartSystem.atPrime (hG : IsChartSystem z G) (ξ : Ideal R) [ξ.IsPrime] :
    IsChartSystem z fun t => atPrime ξ (G t) where
  ne_zero := hG.ne_zero
  mono _ _ h := atPrime_mono ξ (hG.mono h)
  smul_mem a t b hb w := fun ⟨s, hs, hw⟩ => ⟨s, hs, by
    rw [smul_comm]
    exact hG.smul_mem a t b hb _ hw⟩
  exists_smul_mem a t b hb w := fun ⟨s, hs, hw⟩ => by
    obtain ⟨k, hk⟩ := hG.exists_smul_mem a t b hb _ hw
    exact ⟨k, s, hs, by rwa [smul_comm]⟩

/-- Quotients of forms by a coordinate act on the sections over its chart. -/
theorem div_pow_mem_actingScalars (hG : IsChartSystem z G) {ι : Type} (f : ι → Ω) (b : Ω) {k : ℕ}
    {h : K} (hh : h ∈ Submodule.span R (Set.range (z ∘ f)) ^ k) :
    h / z b ^ k ∈ actingScalars G b := by
  induction k generalizing h with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hh
    obtain ⟨r, rfl⟩ := hh
    intro t _ w hw
    rw [pow_zero, div_one, algebraMap_smul]
    exact (G t).smul_mem r hw
  | succ k ih =>
    rw [pow_succ] at hh
    induction hh using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      rw [pow_succ, mul_div_mul_comm]
      refine mul_mem (ih hm) ?_
      induction hn using Submodule.span_induction with
      | mem n hn =>
        obtain ⟨i, rfl⟩ := hn
        exact fun t ht => hG.smul_mem (f i) t b ht
      | zero => rw [zero_div]; exact zero_mem _
      | add m n _ _ hm hn => rw [add_div]; exact add_mem hm hn
      | smul r n _ hn =>
        intro t ht w hw
        rw [Algebra.smul_def, mul_div_assoc, mul_smul, algebraMap_smul]
        exact (G t).smul_mem r (hn t ht w hw)
    | add m _ n _ hm hn => rw [add_div]; exact add_mem hm hn

/-- Members of the product with a module that is spanned by finitely many elements. -/
theorem exists_eq_sum_mul {κ : Type} [Fintype κ] {y : κ → K} {N : Submodule R K} {m : K}
    (hm : m ∈ Submodule.span R (Set.range y) * N) :
    ∃ h : κ → K, (∀ j, h j ∈ N) ∧ m = ∑ j, y j * h j := by
  induction hm using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn =>
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hm
    exact ⟨fun j => r j • n, fun j => N.smul_mem _ hn, by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm]⟩
  | add m _ n _ hm hn =>
    obtain ⟨h, hh, rfl⟩ := hm
    obtain ⟨h', hh', rfl⟩ := hn
    exact ⟨h + h', fun j => add_mem (hh j) (hh' j), by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (mul_add _ _ _).symm⟩

/-- Charts cover over the local ring at `ξ`, if a power of every coordinate is, up to a factor
outside `ξ`, in the ideal of their coordinates. -/
theorem covers_atPrime [FaithfulSMul R K] (hG : IsChartSystem z G) (ξ : Ideal R) [ξ.IsPrime]
    {ι κ : Type} (f : ι → Ω) [Fintype κ] (g : κ ↪ Ω) {k : ℕ}
    (h : ∀ b, z b ^ (k + 1) ∈ atPrime ξ
      (Submodule.span R (Set.range (z ∘ g)) * Submodule.span R (Set.range (z ∘ f)) ^ k)) :
    Covers z (fun t => atPrime ξ (G t)) (Finset.univ.map g) := fun b => by
  obtain ⟨s, hs, hsb⟩ := h b
  obtain ⟨c, hc, hcb⟩ := exists_eq_sum_mul hsb
  have hs0 : algebraMap R K s ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact hs ξ.zero_mem
  have hc' : ∀ j, Function.extend g c 0 (g j) = c j := g.injective.extend_apply c 0
  refine ⟨fun a => (algebraMap R K s)⁻¹ * (Function.extend g c 0 a / z b ^ k), ?_,
    fun a ha t ht w hw => ?_⟩
  · have hb := hG.ne_zero b
    rw [Algebra.smul_def] at hcb
    have h₁ : ∀ j, (algebraMap R K s)⁻¹ * (c j / z b ^ k) * (z (g j) / z b) =
        (algebraMap R K s * z b ^ (k + 1))⁻¹ * ((z ∘ g) j * c j) := fun j => by
      rw [Function.comp_apply]
      field_simp
      ring
    rw [Finset.sum_map]
    simp only [hc', h₁]
    rw [← Finset.mul_sum, ← hcb]
    exact inv_mul_cancel₀ (mul_ne_zero hs0 (pow_ne_zero _ hb))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨r, hr, hrw⟩ := hw
    refine ⟨s * r, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs hr, ?_⟩
    dsimp only
    rw [hc', mul_smul, smul_comm r, ← algebraMap_smul K s, smul_smul, mul_inv_cancel_left₀ hs0]
    exact div_pow_mem_actingScalars hG f b (hc j) t ht _ hrw

end StatementNotions.GenusOne
