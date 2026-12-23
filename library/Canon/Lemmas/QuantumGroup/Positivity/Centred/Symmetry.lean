/-
Counting members of centred families by class and centre.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Family
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Classes and centres in centred families

Linking is an equivalence on the non-zero members of a centred family, isomorphic copies of the
members form a centred family again, and two orthogonal subfamilies with the same sum have as
many members of each class and centre.

## Main definitions and results

* `QuantumGroup.PositivityRoute.HasSymmetricCentres`
* `QuantumGroup.PositivityRoute.IsCentredFamily.of_iso`
* `QuantumGroup.PositivityRoute.IsCentredFamily.card_le_of_sum_eq`
* `QuantumGroup.PositivityRoute.IsCentredFamily.hasSymmetricCentres`
-/

open Finset Module

namespace QuantumGroup.PositivityRoute

variable {K R ι W : Type*} [Field K] [Ring R] [Algebra K R] {𝒜 : ℤ → Submodule K R} {e : ι → R}
  {z : ι → ℤ}

/-- Over each `w`, every class has as many members of centre `s` as of centre `-s`. -/
def HasSymmetricCentres (𝒜 : ℤ → Submodule K R) (e : ι → R) (z : ι → ℤ) (p : ι → W) : Prop :=
  ∀ (w : W) (i : ι) (s : ℤ), Nat.card {a // p a = w ∧ z a = s ∧ Linked 𝒜 e z a i} =
    Nat.card {a // p a = w ∧ z a = -s ∧ Linked 𝒜 e z a i}

variable [SetLike.GradedMonoid 𝒜]

omit [SetLike.GradedMonoid 𝒜] in
theorem IsCentredFamily.linked_symm (h : IsCentredFamily 𝒜 e z) {i j : ι}
    (hij : Linked 𝒜 e z i j) : Linked 𝒜 e z j i := by
  obtain ⟨x, hx, hixj, hx0⟩ := hij
  obtain ⟨y, hy, hjyi, hxy, hyx⟩ := h.exists_inverse i j x hx hixj hx0
  refine ⟨y, hy, hjyi, fun hy0 => hx0 ?_⟩
  calc x = e i * x * e j := hixj.symm
    _ = 0 := by rw [← hxy, hy0, mul_zero, zero_mul, zero_mul]

theorem IsCentredFamily.linked_trans (h : IsCentredFamily 𝒜 e z) {i j k : ι}
    (hij : Linked 𝒜 e z i j) (hjk : Linked 𝒜 e z j k) : Linked 𝒜 e z i k := by
  obtain ⟨x, hx, hixj, hx0⟩ := hij
  obtain ⟨y, hy, hjyk, hy0⟩ := hjk
  obtain ⟨y', -, -, hyy', -⟩ := h.exists_inverse j k y hy hjyk hy0
  have hxl : e i * x = x := by rw [← hixj, ← mul_assoc, ← mul_assoc, (h.idem i).eq]
  have hxr : x * e j = x := by rw [← hixj, mul_assoc, (h.idem j).eq]
  have hyr : y * e k = y := by rw [← hjyk, mul_assoc, (h.idem k).eq]
  refine ⟨x * y, by simpa using SetLike.mul_mem_graded hx hy, ?_, fun h0 => hx0 ?_⟩
  · rw [← mul_assoc, hxl, mul_assoc, hyr]
  · rw [← hxr, ← hyy', ← mul_assoc, h0, zero_mul]

/-- A family of isomorphic copies of members of a centred family is centred. -/
theorem IsCentredFamily.of_iso (h : IsCentredFamily 𝒜 e z) {ι' : Type*} {e' : ι' → R}
    {z' : ι' → ℤ} (g : ι' → ι) (hiso : ∀ a, ∃ u ∈ 𝒜 (z' a - z (g a)),
      ∃ v ∈ 𝒜 (z (g a) - z' a), u * e (g a) = u ∧ e (g a) * v = v ∧ u * v = e' a ∧
        v * u = e (g a)) :
    IsCentredFamily 𝒜 e' z' := by
  choose u hu v hv hur hvl huv hvu using hiso
  have hidem : ∀ a, IsIdempotentElem (e' a) := fun a => by
    rw [IsIdempotentElem, ← huv, mul_assoc, ← mul_assoc (v a), hvu, hvl]
  have hul : ∀ a, e' a * u a = u a := fun a => by rw [← huv, mul_assoc, hvu, hur]
  have hvr : ∀ a, v a * e' a = v a := fun a => by rw [← huv, ← mul_assoc, hvu, hvl]
  refine ⟨fun a => ?_, hidem, fun a b δ hδ x hx => ?_, fun a b x hx hfix hx0 => ?_⟩
  · simpa [← huv] using SetLike.mul_mem_graded (hu a) (hv a)
  · have hmem : v a * x * u b ∈ 𝒜 (δ + (z (g a) - z' a) + (z' b - z (g b))) := by
      convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (hv a) hx) (hu b) using 2
      ring
    have h0 := h.eq_zero (g a) (g b) _ (by omega) _ hmem
    calc e' a * x * e' b = u a * (e (g a) * (v a * x * u b) * e (g b)) * v b := by
          simp only [← mul_assoc, hur, huv]
          simp only [mul_assoc, hvl, huv]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · have hmem : v a * x * u b ∈ 𝒜 (z (g a) - z (g b)) := by
      convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (hv a) hx) (hu b) using 2
      ring
    have hback : u a * (v a * x * u b) * v b = x := by
      simp only [← mul_assoc, huv]
      rw [mul_assoc _ (u b), huv, hfix]
    obtain ⟨y, hy, hfix', hxy, hyx⟩ := h.exists_inverse _ _ _ hmem
      (by simp only [← mul_assoc, hvl]; simp only [mul_assoc, hur])
      (fun h0 => hx0 (by rw [← hback, h0, mul_zero, zero_mul]))
    refine ⟨u b * y * v a, ?_, ?_, ?_, ?_⟩
    · convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (hu b) hy) (hv a) using 2
      ring
    · simp only [← mul_assoc, hul]
      simp only [mul_assoc, hvr]
    · calc x * (u b * y * v a) = e' a * (x * u b * y) * v a := by
            conv_lhs => rw [← hfix]
            simp only [mul_assoc]
            rw [← mul_assoc (e' b) (u b), hul]
        _ = u a * (v a * x * u b * y) * v a := by rw [← huv]; simp only [mul_assoc]
        _ = e' a := by rw [hxy, hur, huv]
    · calc u b * y * v a * x = u b * (y * v a * x) * e' b := by
            conv_lhs => rw [← hfix]
            simp only [← mul_assoc]
            rw [mul_assoc _ (v a) (e' a), hvr]
        _ = u b * (y * (v a * x * u b)) * v b := by rw [← huv]; simp only [mul_assoc]
        _ = e' b := by rw [hyx, hur, huv]

/-- The elements of degree `z a - z i` between `e a` and `e i`. -/
def linkSpace (𝒜 : ℤ → Submodule K R) (e : ι → R) (z : ι → ℤ) (a i : ι) : Submodule K R where
  carrier := {x | x ∈ 𝒜 (z a - z i) ∧ e a * x * e i = x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [mul_add, add_mul, hx.2, hy.2]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' r x hx := ⟨Submodule.smul_mem _ r hx.1, by rw [mul_smul_comm, smul_mul_assoc, hx.2]⟩

theorem linkSpace_mul_mem (h : IsCentredFamily 𝒜 e z) {a b c : ι} {x y : R}
    (hx : x ∈ linkSpace 𝒜 e z a b) (hy : y ∈ linkSpace 𝒜 e z b c) :
    x * y ∈ linkSpace 𝒜 e z a c := by
  refine ⟨by simpa using SetLike.mul_mem_graded hx.1 hy.1, ?_⟩
  conv_rhs => rw [← hx.2, ← hy.2]
  simp only [← mul_assoc]
  conv_rhs => rw [mul_assoc _ (e b) (e b), (h.idem b).eq]
  conv_lhs => rw [← hx.2]
  conv_lhs => rw [← hy.2]
  simp only [← mul_assoc]
  rw [(h.idem a).eq]
  simp only [mul_assoc]
  rw [(h.idem c).eq, ← mul_assoc (e b) (e b), (h.idem b).eq]

omit [SetLike.GradedMonoid 𝒜] in
theorem linkSpace_le (a i : ι) : linkSpace 𝒜 e z a i ≤ 𝒜 (z a - z i) := fun _ hx => hx.1

/-- Two orthogonal subfamilies with the same sum: the first has no more members of a class
and centre than the second. -/
theorem IsCentredFamily.card_le_of_sum_eq [Finite ι] [FiniteDimensional K (𝒜 0)]
    (h : IsCentredFamily 𝒜 e z) (S T : Finset ι)
    (hS : (S : Set ι).Pairwise fun a b => e a * e b = 0) (hST : ∑ a ∈ S, e a = ∑ a ∈ T, e a)
    (i : ι) (s : ℤ) :
    Nat.card {a // a ∈ S ∧ z a = s ∧ Linked 𝒜 e z a i} ≤
      Nat.card {a // a ∈ T ∧ z a = s ∧ Linked 𝒜 e z a i} := by
  classical
  have := Fintype.ofFinite ι
  by_cases hi : ∃ a, Linked 𝒜 e z a i
  swap
  · have : IsEmpty {a // a ∈ S ∧ z a = s ∧ Linked 𝒜 e z a i} :=
      ⟨fun a => hi ⟨a.1, a.2.2.2⟩⟩
    simp
  obtain ⟨a₀, ha₀⟩ := hi
  have hii : Linked 𝒜 e z i i := h.linked_trans (h.linked_symm ha₀) ha₀
  have hfin : FiniteDimensional K (linkSpace 𝒜 e z i i) := by
    have hle : linkSpace 𝒜 e z i i ≤ 𝒜 0 := by simpa using linkSpace_le (𝒜 := 𝒜) (e := e) i i
    exact Submodule.finiteDimensional_of_le hle
  have hpos : 0 < finrank K (linkSpace 𝒜 e z i i) := by
    obtain ⟨x, hx, hfix, hx0⟩ := hii
    exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hx, hfix⟩, fun h0 => hx0 (congrArg Subtype.val h0)⟩
  have hequiv : ∀ a, Linked 𝒜 e z a i →
      Nonempty (linkSpace 𝒜 e z a i ≃ₗ[K] linkSpace 𝒜 e z i i) := by
    rintro a ⟨x, hx, hfix, hx0⟩
    obtain ⟨y, hy, hyfix, hxy, hyx⟩ := h.exists_inverse a i x hx hfix hx0
    refine ⟨LinearEquiv.ofBijective
      ((LinearMap.mulLeft K y).restrict fun t ht => linkSpace_mul_mem h ⟨hy, hyfix⟩ ht) ⟨?_, ?_⟩⟩
    · intro t t' htt
      have h1 : y * (t : R) = y * (t' : R) := congrArg Subtype.val htt
      refine Subtype.ext ?_
      rw [← t.2.2, ← t'.2.2, ← hxy, mul_assoc x y, mul_assoc x y, h1]
    · intro r
      refine ⟨⟨x * r, linkSpace_mul_mem h ⟨hx, hfix⟩ r.2⟩, Subtype.ext ?_⟩
      change y * (x * (r : R)) = r
      rw [← mul_assoc, hyx, ← r.2.2, ← mul_assoc, ← mul_assoc, (h.idem i).eq]
  let Φ := fun a (ha : Linked 𝒜 e z a i) => (hequiv a ha).some
  let S' := {a // a ∈ S ∧ z a = s ∧ Linked 𝒜 e z a i}
  let T' := {a // a ∈ T ∧ z a = s ∧ Linked 𝒜 e z a i}
  have hfin' : ∀ a, Linked 𝒜 e z a i → FiniteDimensional K (linkSpace 𝒜 e z a i) := fun a ha =>
    Module.Finite.equiv (Φ a ha).symm
  have hmove : ∀ (a : S') (b : T') (x : linkSpace 𝒜 e z a i),
      e b * (x : R) ∈ linkSpace 𝒜 e z b i := fun a b x => by
    have hx2 : (x : R) * e i = x := by rw [← x.2.2, mul_assoc, (h.idem i).eq]
    refine ⟨?_, by rw [← mul_assoc, (h.idem _).eq, mul_assoc, hx2]⟩
    rw [show z b.1 - z i = z a.1 - z i by rw [b.2.2.1, a.2.2.1]]
    simpa using SetLike.mul_mem_graded (h.mem_zero b) x.2.1
  let L : (∀ a : S', linkSpace 𝒜 e z a i) →ₗ[K] ∀ b : T', linkSpace 𝒜 e z b i :=
    LinearMap.pi fun b => ∑ a : S',
      ((LinearMap.mulLeft K (e b)).restrict fun x hx => hmove a b ⟨x, hx⟩).comp
        (LinearMap.proj a)
  have hLapp : ∀ x b, ((L x b : linkSpace 𝒜 e z b.1 i) : R) = e b.1 * ∑ a : S', (x a : R) := by
    intro x b
    simp [L, mul_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun _ _ => rfl
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
    funext a
    refine Subtype.ext ?_
    have hleft : ∀ a' : S', e a'.1 * (x a' : R) = x a' := fun a' => by
      rw [← (x a').2.2, ← mul_assoc, ← mul_assoc, (h.idem _).eq]
    have hT0 : ∀ b ∈ T, e a.1 * (e b * ∑ a' : S', (x a' : R)) = 0 := by
      intro b hb
      rw [mul_sum, mul_sum]
      by_cases hb' : z b = s ∧ Linked 𝒜 e z b i
      · rw [← mul_sum, ← mul_sum, ← hLapp x ⟨b, hb, hb'⟩, hx]
        simp
      refine sum_eq_zero fun a' _ => ?_
      rw [← hleft a', ← mul_assoc (e b) (e a'.1), ← mul_assoc (e a.1)]
      by_cases h1 : e a.1 * e b = 0
      · rw [← mul_assoc (e a.1) (e b), h1, zero_mul, zero_mul]
      by_cases h2 : e b * e a'.1 = 0
      · rw [h2, mul_zero, zero_mul]
      exfalso
      have hle1 : z a.1 ≤ z b := by
        by_contra hc
        exact h1 (by simpa using h.eq_zero a.1 b 0 (by omega) 1 (SetLike.one_mem_graded 𝒜))
      have hle2 : z b ≤ z a'.1 := by
        by_contra hc
        exact h2 (by simpa using h.eq_zero b a'.1 0 (by omega) 1 (SetLike.one_mem_graded 𝒜))
      have hzb : z b = s := by have := a.2.2.1; have := a'.2.2.1; omega
      refine hb' ⟨hzb, h.linked_trans ⟨e b * e a'.1, ?_, ?_, h2⟩ a'.2.2.2⟩
      · rw [hzb, a'.2.2.1, sub_self]
        simpa using SetLike.mul_mem_graded (h.mem_zero b) (h.mem_zero a'.1)
      · simp only [← mul_assoc, (h.idem b).eq]
        rw [mul_assoc _ (e a'.1), (h.idem _).eq]
    calc (x a : R) = e a.1 * ∑ a' : S', (x a' : R) := by
          rw [mul_sum, sum_eq_single a (fun a' _ ha => ?_) (fun ha => (ha (mem_univ a)).elim),
            hleft]
          rw [← hleft a', ← mul_assoc,
            hS a.2.1 a'.2.1 (fun h' => ha (Subtype.ext h'.symm)), zero_mul]
      _ = e a.1 * (∑ b ∈ S, e b) * ∑ a' : S', (x a' : R) := by
          congr 1
          rw [mul_sum, sum_eq_single a.1 (fun b hb hba => hS a.2.1 hb (Ne.symm hba))
            (fun ha => (ha a.2.1).elim), (h.idem _).eq]
      _ = 0 := by rw [hST, mul_assoc, sum_mul, mul_sum]; exact sum_eq_zero hT0
      _ = ((0 : ∀ a : S', linkSpace 𝒜 e z a i) a : R) := rfl
  have : ∀ a : S', FiniteDimensional K (linkSpace 𝒜 e z a.1 i) := fun a => hfin' _ a.2.2.2
  have : ∀ b : T', FiniteDimensional K (linkSpace 𝒜 e z b.1 i) := fun b => hfin' _ b.2.2.2
  have hdim := L.finrank_le_finrank_of_injective hinj
  have hSdim : ∀ a : S', finrank K (linkSpace 𝒜 e z a.1 i) = finrank K (linkSpace 𝒜 e z i i) :=
    fun a => (Φ a.1 a.2.2.2).finrank_eq
  have hTdim : ∀ b : T', finrank K (linkSpace 𝒜 e z b.1 i) = finrank K (linkSpace 𝒜 e z i i) :=
    fun b => (Φ b.1 b.2.2.2).finrank_eq
  rw [finrank_pi_fintype, finrank_pi_fintype] at hdim
  simp only [hSdim, hTdim] at hdim
  simp only [sum_const, card_univ, smul_eq_mul] at hdim
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right hdim hpos

/-- A centred family has symmetric centres when, over each `w`, copies of its members with the
opposite centres form an orthogonal family with the same sum. -/
theorem IsCentredFamily.hasSymmetricCentres [Finite ι] [FiniteDimensional K (𝒜 0)]
    (h : IsCentredFamily 𝒜 e z) (p : ι → W) (S : W → Finset ι) (hS : ∀ w a, a ∈ S w ↔ p a = w)
    (horth : Pairwise fun a b => e a * e b = 0) (e' : ι → R)
    (hcopy : ∀ a, ∃ u ∈ 𝒜 (-z a - z a), ∃ v ∈ 𝒜 (z a - -z a),
      u * e a = u ∧ e a * v = v ∧ u * v = e' a ∧ v * u = e a)
    (hne : ∀ a, e a ≠ 0) (hsum : ∀ w, ∑ a ∈ S w, e' a = ∑ a ∈ S w, e a) :
    HasSymmetricCentres 𝒜 e z p := by
  classical
  have := Fintype.ofFinite ι
  let e₂ : ι ⊕ ι → R := Sum.elim e e'
  let z₂ : ι ⊕ ι → ℤ := Sum.elim z (-z)
  have h₂ : IsCentredFamily 𝒜 e₂ z₂ := by
    refine h.of_iso (Sum.elim id id) ?_
    rintro (a | a)
    · exact ⟨e a, by simpa [z₂] using h.mem_zero a, e a, by simpa [z₂] using h.mem_zero a,
        (h.idem a).eq, (h.idem a).eq, (h.idem a).eq, (h.idem a).eq⟩
    · simpa [e₂, z₂] using hcopy a
  have hinl : ∀ a b, Linked 𝒜 e₂ z₂ (Sum.inl a) (Sum.inl b) ↔ Linked 𝒜 e z a b :=
    fun _ _ => Iff.rfl
  have hside : ∀ a, Linked 𝒜 e₂ z₂ (Sum.inr a) (Sum.inl a) := by
    intro a
    obtain ⟨u, hu, v, -, hue, -, huv, hvu⟩ := hcopy a
    refine ⟨u, by simpa [z₂] using hu, ?_, fun hu0 => hne a (by rw [← hvu, hu0, mul_zero])⟩
    change e' a * u * e a = u
    rw [← huv, mul_assoc u v, hvu, hue, hue]
  have hcard : ∀ (w : W) (i : ι) (s : ℤ), Nat.card {a // p a = w ∧ z a = s ∧ Linked 𝒜 e z a i} ≤
      Nat.card {a // p a = w ∧ z a = -s ∧ Linked 𝒜 e z a i} := by
    intro w i s
    have hle := h₂.card_le_of_sum_eq ((S w).image Sum.inl) ((S w).image Sum.inr) (by
      intro a ha b hb hab
      obtain ⟨a, -, rfl⟩ := mem_image.1 ha
      obtain ⟨b, -, rfl⟩ := mem_image.1 hb
      exact horth fun h' => hab (by rw [h']))
      (by rw [sum_image fun _ _ _ _ h' => Sum.inl_injective h',
        sum_image fun _ _ _ _ h' => Sum.inr_injective h']; exact (hsum w).symm)
      (Sum.inl i) s
    refine le_trans (le_of_eq ?_) (le_trans hle (le_of_eq ?_))
    · refine Nat.card_congr
        ⟨fun a => ⟨Sum.inl a.1, mem_image_of_mem _ ((hS w a.1).2 a.2.1), a.2.2.1,
          (hinl _ _).2 a.2.2.2⟩, ?_, ?_, ?_⟩
      · rintro ⟨a | a, ha, hs, hl⟩
        · exact ⟨a, (hS w a).1 (by simpa using ha), hs, (hinl _ _).1 hl⟩
        · exact absurd ha (by simp)
      · intro a
        rfl
      · rintro ⟨a | a, ha, hs, hl⟩
        · rfl
        · exact absurd ha (by simp)
    · refine Nat.card_congr (Equiv.symm
        ⟨fun a => ⟨Sum.inr a.1, mem_image_of_mem _ ((hS w a.1).2 a.2.1),
          by simp [z₂, a.2.2.1], h₂.linked_trans (hside a.1) ((hinl _ _).2 a.2.2.2)⟩, ?_, ?_, ?_⟩)
      · rintro ⟨a | a, ha, hs, hl⟩
        · exact absurd ha (by simp)
        · exact ⟨a, (hS w a).1 (by simpa using ha), by rw [← hs]; exact (neg_neg (z a)).symm,
            (hinl _ _).1 (h₂.linked_trans (h₂.linked_symm (hside a)) hl)⟩
      · intro a
        rfl
      · rintro ⟨a | a, ha, hs, hl⟩
        · exact absurd ha (by simp)
        · rfl
  intro w i s
  refine le_antisymm (hcard w i s) (le_trans (hcard w i (-s)) ?_)
  rw [neg_neg]

end QuantumGroup.PositivityRoute
