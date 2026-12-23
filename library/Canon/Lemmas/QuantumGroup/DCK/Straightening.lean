/-
The product of two PBW monomials of the quantum group, modulo smaller monomials.
-/
import Canon.Lemmas.QuantumGroup.DCK.FormBasis
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos

/-!
# Products of PBW monomials of the quantum group

For a longest word `u` the product of the monomials `ω(E^a) K_μ E^b` and `ω(E^a') K_μ' E^b'` is
a power of `q` times the monomial of the sum of the indices, modulo smaller monomials.  A monomial
is smaller when its height `ht(a) + ht(b)` is smaller, or the height is the same and `(a, b)` is
smaller in the lexicographic order.

## Main definitions

* `Uq.dckHeight`: the height of an index of the monomials.
* `Uq.IsDckLower`: the relation of being smaller.
* `Uq.dckTwist`: the exponent of `q` in the leading coefficient.

## Main results

* `Uq.mul_sub_mem_wordsBelow`: the positive part commutes with the negative part modulo products
  of smaller length.
* `Uq.dckMonomial_mul_sub_mem`: the straightening of a product of two monomials.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

open OrderedMonomial

section Cross

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (k q C) in
/-- The span of the products `F_(i_1) ⋯ F_(i_r) K_μ E_(j_1) ⋯ E_(j_s)` with `r + s < n`. -/
def wordsBelow (n : ℤ) : Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  Submodule.span k {z | ∃ (l₁ : List I) (μ : I →₀ ℤ) (l₂ : List I),
    (l₁.length : ℤ) + l₂.length < n ∧
      z = (l₁.map (F k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) μ *
        (l₂.map (E k q (RootDatum.rootLattice C))).prod}

/-- A product of generators lies in `wordsBelow n` when it is short enough. -/
theorem prod_mem_wordsBelow {n : ℤ} {l₁ l₂ : List I} (μ : I →₀ ℤ)
    (h : (l₁.length : ℤ) + l₂.length < n) :
    (l₁.map (F k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) μ *
      (l₂.map (E k q (RootDatum.rootLattice C))).prod ∈ wordsBelow k q C n :=
  Submodule.subset_span ⟨l₁, μ, l₂, h, rfl⟩

/-- Multiplying `wordsBelow n` by negative generators on the left, positive ones on the right and
group-like elements in between. -/
theorem mul_mem_wordsBelow (m₁ m₂ : List I) (μ ν : I →₀ ℤ) {n n' : ℤ}
    (hn : n + m₁.length + m₂.length ≤ n') {z : Uq k q (RootDatum.rootLattice C)}
    (hz : z ∈ wordsBelow k q C n) :
    (m₁.map (F k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) μ * z *
      K k q (RootDatum.rootLattice C) ν * (m₂.map (E k q (RootDatum.rootLattice C))).prod ∈
        wordsBelow k q C n' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l₁, ρ, l₂, hl, rfl⟩ := hz
    obtain ⟨c, hc⟩ : ∃ c : k, K k q (RootDatum.rootLattice C) μ *
        (l₁.map (F k q (RootDatum.rootLattice C))).prod =
          c • ((l₁.map (F k q (RootDatum.rootLattice C))).prod *
            K k q (RootDatum.rootLattice C) μ) :=
      ⟨_, K_mul_prod_map_F μ l₁⟩
    obtain ⟨c', hc'⟩ : ∃ c' : kˣ, K k q (RootDatum.rootLattice C) ν *
        (l₂.map (E k q (RootDatum.rootLattice C))).prod =
          (c' : k) • ((l₂.map (E k q (RootDatum.rootLattice C))).prod *
            K k q (RootDatum.rootLattice C) ν) :=
      ⟨_, K_mul_prod_map_E ν l₂⟩
    have hc'' : (l₂.map (E k q (RootDatum.rootLattice C))).prod *
        K k q (RootDatum.rootLattice C) ν = ((c'⁻¹ : kˣ) : k) •
          (K k q (RootDatum.rootLattice C) ν *
            (l₂.map (E k q (RootDatum.rootLattice C))).prod) := by
      rw [hc', smul_smul, Units.inv_mul, one_smul]
    have e : (m₁.map (F k q (RootDatum.rootLattice C))).prod *
          K k q (RootDatum.rootLattice C) μ *
          ((l₁.map (F k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) ρ *
            (l₂.map (E k q (RootDatum.rootLattice C))).prod) *
          K k q (RootDatum.rootLattice C) ν *
          (m₂.map (E k q (RootDatum.rootLattice C))).prod =
        (c * ((c'⁻¹ : kˣ) : k)) • (((m₁ ++ l₁).map (F k q (RootDatum.rootLattice C))).prod *
          K k q (RootDatum.rootLattice C) (μ + ρ + ν) *
          ((l₂ ++ m₂).map (E k q (RootDatum.rootLattice C))).prod) := by
      rw [List.map_append, List.prod_append, List.map_append, List.prod_append, ← K_mul_K,
        ← K_mul_K]
      simp only [← mul_assoc]
      rw [mul_assoc _ (K k q (RootDatum.rootLattice C) μ), hc]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [← mul_assoc ((l₂.map (E k q (RootDatum.rootLattice C))).prod), hc'']
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [e]
    refine Submodule.smul_mem _ _ (prod_mem_wordsBelow _ ?_)
    simp only [List.length_append, Nat.cast_add]
    linarith
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ a hx

/-- `E_i` commutes with a product of negative generators modulo shorter products times group-like
elements. -/
theorem E_mul_prod_F_sub_mem (i : I) (l : List I) :
    E k q (RootDatum.rootLattice C) i * (l.map (F k q (RootDatum.rootLattice C))).prod -
      (l.map (F k q (RootDatum.rootLattice C))).prod * E k q (RootDatum.rootLattice C) i ∈
    Submodule.span k {z | ∃ (m : List I) (μ : I →₀ ℤ), m.length < l.length ∧
      z = (m.map (F k q (RootDatum.rootLattice C))).prod *
        K k q (RootDatum.rootLattice C) μ} := by
  classical
  induction l with
  | nil => simp
  | cons j l ih =>
    set P := (l.map (F k q (RootDatum.rootLattice C))).prod with hP
    set f := F k q (RootDatum.rootLattice C) j with hf
    set e := E k q (RootDatum.rootLattice C) i with he
    rw [List.map_cons, List.prod_cons, ← hP, ← hf,
      show e * (f * P) - f * P * e = (e * f - f * e) * P + f * (e * P - P * e) by noncomm_ring]
    refine add_mem ?_ ?_
    · have hK : ∀ ν, K k q (RootDatum.rootLattice C) ν * P ∈ Submodule.span k
          {z | ∃ (m : List I) (μ : I →₀ ℤ), m.length < (j :: l).length ∧
            z = (m.map (F k q (RootDatum.rootLattice C))).prod *
              K k q (RootDatum.rootLattice C) μ} := by
        intro ν
        rw [hP, K_mul_prod_map_F]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, ν, by simp, rfl⟩)
      rcases eq_or_ne i j with rfl | hij
      · rw [he, hf, E_mul_F_sub, smul_mul_assoc, sub_mul]
        exact Submodule.smul_mem _ _ (sub_mem (hK _) (hK _))
      · rw [he, hf, E_mul_F_comm hij, sub_self, zero_mul]
        exact zero_mem _
    · refine Submodule.span_induction (p := fun z _ => f * z ∈ _) ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨m, μ, hm, rfl⟩
        exact Submodule.subset_span ⟨j :: m, μ, by simpa using hm,
          by rw [List.map_cons, List.prod_cons, ← hf, mul_assoc]⟩
      · rw [mul_zero]; exact zero_mem _
      · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
      · intro a x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- Left multiplication by `E_i` raises the bound of `wordsBelow` by one. -/
theorem E_mul_mem_wordsBelow (i : I) {n : ℤ} {z : Uq k q (RootDatum.rootLattice C)}
    (hz : z ∈ wordsBelow k q C n) :
    E k q (RootDatum.rootLattice C) i * z ∈ wordsBelow k q C (n + 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l₁, μ, l₂, hl, rfl⟩ := hz
    set Q := (l₁.map (F k q (RootDatum.rootLattice C))).prod with hQ
    set e := E k q (RootDatum.rootLattice C) i with he
    set K' := K k q (RootDatum.rootLattice C) μ with hK'
    set R := (l₂.map (E k q (RootDatum.rootLattice C))).prod with hR
    rw [show e * (Q * K' * R) = (e * Q - Q * e) * K' * R + Q * (e * K') * R by noncomm_ring]
    refine add_mem ?_ ?_
    · refine Submodule.span_induction (p := fun z _ => z * K' * R ∈ _) ?_ ?_ ?_ ?_
        (E_mul_prod_F_sub_mem i l₁)
      · rintro _ ⟨m, ν, hm, rfl⟩
        rw [mul_assoc _ (K k q _ ν), hK', K_mul_K]
        exact prod_mem_wordsBelow _ (by omega)
      · simp
      · intro x y _ _ hx hy; rw [add_mul, add_mul]; exact add_mem hx hy
      · intro a x _ hx; rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ a hx
    · obtain ⟨c, hc⟩ : ∃ c : kˣ, K' * e = (c : k) • (e * K') := ⟨_, K_mul_E μ i⟩
      have hc' : e * K' = ((c⁻¹ : kˣ) : k) • (K' * e) := by
        rw [hc, smul_smul, Units.inv_mul, one_smul]
      rw [hc', mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ e]
      refine Submodule.smul_mem _ _ ?_
      rw [hR, he, ← List.prod_cons, ← List.map_cons]
      exact prod_mem_wordsBelow _ (by rw [List.length_cons, Nat.cast_succ]; linarith)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- **Products of positive generators commute with products of negative ones** modulo shorter
products. -/
theorem mul_sub_mem_wordsBelow (l l' : List I) :
    (l.map (E k q (RootDatum.rootLattice C))).prod *
        (l'.map (F k q (RootDatum.rootLattice C))).prod -
      (l'.map (F k q (RootDatum.rootLattice C))).prod *
        (l.map (E k q (RootDatum.rootLattice C))).prod ∈
      wordsBelow k q C ((l.length : ℤ) + l'.length) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    set P := (l.map (E k q (RootDatum.rootLattice C))).prod with hP
    set Q := (l'.map (F k q (RootDatum.rootLattice C))).prod with hQ
    set e := E k q (RootDatum.rootLattice C) i with he
    rw [List.map_cons, List.prod_cons, ← hP, ← he,
      show e * P * Q - Q * (e * P) = e * (P * Q - Q * P) + (e * Q - Q * e) * P by noncomm_ring,
      List.length_cons, Nat.cast_succ]
    refine add_mem ?_ ?_
    · rw [add_right_comm]
      exact E_mul_mem_wordsBelow i ih
    · refine Submodule.span_induction (p := fun z _ => z * P ∈ _) ?_ ?_ ?_ ?_
        (E_mul_prod_F_sub_mem i l')
      · rintro _ ⟨m, ν, hm, rfl⟩
        exact prod_mem_wordsBelow _ (by omega)
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact add_mem hx hy
      · intro a x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

/-- The Chevalley involution on a product of positive generators. -/
theorem chevalleyHom_prod_map_E (l : List I) :
    chevalleyHom k q (RootDatum.rootLattice C)
        (l.map (E k q (RootDatum.rootLattice C))).prod =
      (l.map (F k q (RootDatum.rootLattice C))).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => chevalleyHom_E i

/-- The Chevalley involution carries the positive piece of degree `ν` into the negative one. -/
theorem chevalleyHom_mem_monomialSpan_F {ν : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν) :
    chevalleyHom k q (RootDatum.rootLattice C) x ∈
      monomialSpan k q C (F k q (RootDatum.rootLattice C)) ν := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    exact Submodule.subset_span ⟨l, hl, chevalleyHom_prod_map_E l⟩
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Homogeneous elements of the two parts commute modulo shorter products. -/
theorem monomialSpan_mul_sub_mem_wordsBelow {ν η : I →₀ ℤ}
    {x y : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν)
    (hy : y ∈ monomialSpan k q C (F k q (RootDatum.rootLattice C)) η) :
    x * y - y * x ∈ wordsBelow k q C (height ν + height η) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l', rfl, rfl⟩ := hy
      rw [height_list_sum_map_root, height_list_sum_map_root]
      exact mul_sub_mem_wordsBelow l l'
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact add_mem hu hv
    | smul c u _ hu =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact add_mem hu hv
  | smul c u _ hu =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ c hu

/-- Multiplying `wordsBelow n` by homogeneous elements of the two parts. -/
theorem monomialSpan_mul_mem_wordsBelow (μ ν : I →₀ ℤ) {η η' : I →₀ ℤ} {n : ℤ}
    {x y z : Uq k q (RootDatum.rootLattice C)}
    (hy : y ∈ monomialSpan k q C (F k q (RootDatum.rootLattice C)) η)
    (hx : x ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) η')
    (hz : z ∈ wordsBelow k q C n) :
    y * K k q (RootDatum.rootLattice C) μ * z * K k q (RootDatum.rootLattice C) ν * x ∈
      wordsBelow k q C (n + height η + height η') := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l', rfl, rfl⟩ := hx
      exact mul_mem_wordsBelow l l' μ ν
        (by rw [height_list_sum_map_root, height_list_sum_map_root]) hz
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv => simp only [add_mul]; exact add_mem hu hv
  | smul c u _ hu => simp only [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

end Cross

section Monomials

variable {I : Type*} [DecidableEq I] [Fintype I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

variable (C) in
/-- The height `ht(a) + ht(b)` of the index `(a, μ, b)` of a monomial. -/
def dckHeight (u : List I) :
    (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ) →+ ℤ where
  toFun p := height (C.wordWeight u p.1) + height (C.wordWeight u p.2.2)
  map_zero' := by simp
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

variable (C) in
/-- The index `c` is smaller than `p`: its height is smaller, or the height is the same and the
pair of exponents is lexicographically smaller. -/
def IsDckLower (u : List I) (c p : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) : Prop :=
  dckHeight C u c < dckHeight C u p ∨ dckHeight C u c = dckHeight C u p ∧
    (toLex c.1 < toLex p.1 ∨ c.1 = p.1 ∧ toLex c.2.2 < toLex p.2.2)

variable (C) in
/-- The exponent of `q` in the leading coefficient of a product of two monomials. -/
def dckTwist (u : List I)
    (p p' : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) : ℤ :=
  C.wordTwist u p.1 p'.1 + C.wordTwist u p.2.2 p'.2.2 -
    C.latticeForm (C.wordWeight u p'.1) p.2.1 - C.latticeForm (C.wordWeight u p.2.2) p'.2.1

/-- The monomials are combinations of products of generators of the same degree. -/
theorem monoInc_mem_monomialSpan_E {u : List I} (hu : C.IsReducedWord u)
    (a : Fin u.length → ℕ) :
    monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a ∈
      monomialSpan k q C (E k q (RootDatum.rootLattice C)) (C.wordWeight u a) :=
  mem_monomialSpan_E_of_mem_posPart (monoInc_mem_posPart hC hq hu a)
    (monoInc_mem_gradedPart hC hq u a)

variable {u : List I} (hu : C.IsLongestWord u)
include hu

/-- An element of `U⁺` of degree `ν` is a combination of the monomials of degree `ν`. -/
theorem mem_span_monoInc_of_mem_gradedPart {ν : I →₀ ℤ}
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ posPart k q (RootDatum.rootLattice C))
    (hν : x ∈ gradedPart k q (RootDatum.rootLattice C) ν) :
    x ∈ Submodule.span k (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u ''
      {c | C.wordWeight u c = ν}) := by
  have h : x ∈ Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u '' Set.univ) := by
    rw [Set.image_univ, span_monoInc_eq_posPart hC hq hu]
    exact hx
  refine Submodule.span_mono (Set.image_mono ?_) (mem_span_image_of_mem_gradedPart _
    (C.wordWeight u) (monoInc_mem_gradedPart hC hq u) _ h hν)
  exact fun c hc => hc.2

/-- Short products of generators are combinations of monomials of small height. -/
theorem wordsBelow_le_span_dckMonomial (n : ℤ) :
    wordsBelow k q C n ≤
      Submodule.span k (dckMonomial hC hq u '' {c | dckHeight C u c < n}) := by
  have hword : ∀ l : List I, (l.map (E k q (RootDatum.rootLattice C))).prod ∈ Submodule.span k
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u ''
        {c | C.wordWeight u c = (l.map (RootDatum.rootLattice C).root).sum}) := fun l =>
    mem_span_monoInc_of_mem_gradedPart hC hq hu
      (list_prod_mem fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        exact Algebra.subset_adjoin ⟨i, rfl⟩)
      (prod_E_mem_gradedPart q (RootDatum.rootLattice C) l)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l₁, μ, l₂, hl, rfl⟩
  rw [← chevalleyHom_prod_map_E]
  set S := Submodule.span k (dckMonomial hC hq u '' {c | dckHeight C u c < n})
  refine Submodule.span_induction (p := fun x _ =>
    chevalleyHom k q (RootDatum.rootLattice C) x * K k q (RootDatum.rootLattice C) μ *
      (l₂.map (E k q (RootDatum.rootLattice C))).prod ∈ S) ?_ ?_ ?_ ?_ (hword l₁)
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun y _ =>
      chevalleyHom k q (RootDatum.rootLattice C)
          (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a) *
        K k q (RootDatum.rootLattice C) μ * y ∈ S) ?_ ?_ ?_ ?_ (hword l₂)
    · rintro _ ⟨b, hb, rfl⟩
      refine Submodule.subset_span ⟨(a, μ, b), ?_, rfl⟩
      show height (C.wordWeight u a) + height (C.wordWeight u b) < n
      rw [ha, hb, height_list_sum_map_root, height_list_sum_map_root]
      exact hl
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [map_add, add_mul, add_mul]; exact add_mem hx hy
  · intro c x _ hx
    rw [map_smul, smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- The product of `ω(E^a) K_μ E^b` and `ω(E^a') K_μ' E^b'` in which `E^b` and `ω(E^a')` are
exchanged, modulo smaller monomials. -/
theorem straighten_parts_mem (a a' b b' : Fin u.length → ℕ) (μ : I →₀ ℤ) :
    chevalleyHom k q (RootDatum.rootLattice C)
          (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a *
            monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u a') *
        K k q (RootDatum.rootLattice C) μ *
        (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u b *
          monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u b') -
      ((q ^ (C.wordTwist u a a' + C.wordTwist u b b') : kˣ) : k) •
        dckMonomial hC hq u (a + a', μ, b + b') ∈
    Submodule.span k (dckMonomial hC hq u '' {c | IsDckLower C u c (a + a', μ, b + b')}) := by
  set M := monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u with hM
  set ω := chevalleyHom k q (RootDatum.rootLattice C) with hω
  set S := Submodule.span k (dckMonomial hC hq u '' {c | IsDckLower C u c (a + a', μ, b + b')})
  set gA : kˣ := q ^ C.wordTwist u a a' with hgA
  set gB : kˣ := q ^ C.wordTwist u b b' with hgB
  have hbb : M b * M b' ∈ Submodule.span k
      (M '' {c | C.wordWeight u c = C.wordWeight u b + C.wordWeight u b'}) :=
    mem_span_monoInc_of_mem_gradedPart hC hq hu
      (mul_mem (monoInc_mem_posPart hC hq hu.1 b) (monoInc_mem_posPart hC hq hu.1 b'))
      (SetLike.mul_mem_graded (monoInc_mem_gradedPart hC hq u b)
        (monoInc_mem_gradedPart hC hq u b'))
  have h1 : ω (M a * M a' - (gA : k) • M (a + a')) * K k q (RootDatum.rootLattice C) μ *
      (M b * M b') ∈ S := by
    refine Submodule.span_induction (p := fun x _ =>
      ω x * K k q (RootDatum.rootLattice C) μ * (M b * M b') ∈ S) ?_ ?_ ?_ ?_
      (monoInc_mul_sub_mem hC hq hu.1 a a')
    · rintro _ ⟨c, ⟨hc, hcw⟩, rfl⟩
      refine Submodule.span_induction (p := fun y _ =>
        ω (M c) * K k q (RootDatum.rootLattice C) μ * y ∈ S) ?_ ?_ ?_ ?_ hbb
      · rintro _ ⟨d, hd, rfl⟩
        refine Submodule.subset_span ⟨(c, μ, d), Or.inr ⟨?_, Or.inl hc⟩, rfl⟩
        show height (C.wordWeight u c) + height (C.wordWeight u d) =
          height (C.wordWeight u (a + a')) + height (C.wordWeight u (b + b'))
        rw [hcw, show C.wordWeight u d = _ from hd, map_add (C.wordWeight u),
          map_add (C.wordWeight u)]
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
      · intro t x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ t hx
    · simp
    · intro x y _ _ hx hy; rw [map_add, add_mul, add_mul]; exact add_mem hx hy
    · intro t x _ hx
      rw [map_smul, smul_mul_assoc, smul_mul_assoc]
      exact Submodule.smul_mem _ t hx
  have h2 : ω (M (a + a')) * K k q (RootDatum.rootLattice C) μ *
      (M b * M b' - (gB : k) • M (b + b')) ∈ S := by
    refine Submodule.span_induction (p := fun y _ =>
      ω (M (a + a')) * K k q (RootDatum.rootLattice C) μ * y ∈ S) ?_ ?_ ?_ ?_
      (monoInc_mul_sub_mem hC hq hu.1 b b')
    · rintro _ ⟨d, ⟨hd, hdw⟩, rfl⟩
      refine Submodule.subset_span ⟨(a + a', μ, d), Or.inr ⟨?_, Or.inr ⟨rfl, hd⟩⟩, rfl⟩
      show height (C.wordWeight u (a + a')) + height (C.wordWeight u d) =
        height (C.wordWeight u (a + a')) + height (C.wordWeight u (b + b'))
      rw [hdw, map_add (C.wordWeight u) b b']
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
    · intro t x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ t hx
  have e : ω (M a * M a') * K k q (RootDatum.rootLattice C) μ * (M b * M b') -
      ((q ^ (C.wordTwist u a a' + C.wordTwist u b b') : kˣ) : k) •
        dckMonomial hC hq u (a + a', μ, b + b') =
      ω (M a * M a' - (gA : k) • M (a + a')) * K k q (RootDatum.rootLattice C) μ * (M b * M b') +
        (gA : k) • (ω (M (a + a')) * K k q (RootDatum.rootLattice C) μ *
          (M b * M b' - (gB : k) • M (b + b'))) := by
    rw [zpow_add, Units.val_mul, ← hgA, ← hgB, map_sub, map_smul, dckMonomial, ← hM, ← hω]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    abel
  rw [e]
  exact add_mem h1 (Submodule.smul_mem _ _ h2)

/-- **The straightening of a product of two monomials**: a power of `q` times the monomial of
the sum of the indices, modulo smaller monomials. -/
theorem dckMonomial_mul_sub_mem
    (p p' : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) :
    dckMonomial hC hq u p * dckMonomial hC hq u p' -
      ((q ^ dckTwist C u p p' : kˣ) : k) • dckMonomial hC hq u (p + p') ∈
    Submodule.span k (dckMonomial hC hq u '' {c | IsDckLower C u c (p + p')}) := by
  obtain ⟨a, μ, b⟩ := p
  obtain ⟨a', μ', b'⟩ := p'
  set M := monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) u with hM
  set ω := chevalleyHom k q (RootDatum.rootLattice C) with hω
  have hE := monoInc_mem_monomialSpan_E hC hq (k := k) (q := q) hu.1
  have hF : ∀ c, ω (M c) ∈ monomialSpan k q C (F k q (RootDatum.rootLattice C))
      (C.wordWeight u c) := fun c => chevalleyHom_mem_monomialSpan_F (hE c)
  -- the term of the commutator
  have hB : ω (M a) * K k q (RootDatum.rootLattice C) μ *
      (M b * ω (M a') - ω (M a') * M b) * K k q (RootDatum.rootLattice C) μ' * M b' ∈
      Submodule.span k (dckMonomial hC hq u ''
        {c | IsDckLower C u c ((a, μ, b) + (a', μ', b'))}) := by
    refine Submodule.span_mono (Set.image_mono ?_) (wordsBelow_le_span_dckMonomial hC hq hu
      (dckHeight C u ((a, μ, b) + (a', μ', b'))) ?_)
    · exact fun c hc => Or.inl hc
    · have h := monomialSpan_mul_mem_wordsBelow μ μ' (hF a) (hE b')
        (monomialSpan_mul_sub_mem_wordsBelow (hE b) (hF a'))
      have e : dckHeight C u ((a, μ, b) + (a', μ', b')) =
          height (C.wordWeight u b) + height (C.wordWeight u a') + height (C.wordWeight u a) +
            height (C.wordWeight u b') := by
        show height (C.wordWeight u (a + a')) + height (C.wordWeight u (b + b')) = _
        simp only [map_add]
        ring
      rw [e]
      exact h
  -- the exchanged term
  set s₁ : kˣ := q ^ (-(C.latticeForm (C.wordWeight u a') μ)) with hs₁
  set s₂ : kˣ := q ^ (-(C.latticeForm (C.wordWeight u b) μ')) with hs₂
  have e₁ : K k q (RootDatum.rootLattice C) μ * ω (M a') =
      (s₁ : k) • (ω (M a') * K k q (RootDatum.rootLattice C) μ) := by
    rw [K_mul_of_mem_monomialSpan_F μ (hF a'), sum_mul_pairing_eq_latticeForm]
  have e₂ : M b * K k q (RootDatum.rootLattice C) μ' =
      (s₂ : k) • (K k q (RootDatum.rootLattice C) μ' * M b) := by
    rw [K_mul_of_mem_monomialSpan_E μ' (hE b), sum_mul_pairing_eq_latticeForm, smul_smul,
      ← Units.val_mul, hs₂, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hA : ω (M a) * K k q (RootDatum.rootLattice C) μ * (ω (M a') * M b) *
      K k q (RootDatum.rootLattice C) μ' * M b' =
      ((s₁ : k) * s₂) • (ω (M a * M a') * K k q (RootDatum.rootLattice C) (μ + μ') *
        (M b * M b')) := by
    rw [map_mul, ← K_mul_K]
    simp only [← mul_assoc]
    rw [mul_assoc _ (K k q (RootDatum.rootLattice C) μ), e₁]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (M b), e₂]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  have hs : ((q ^ dckTwist C u (a, μ, b) (a', μ', b') : kˣ) : k) = (s₁ : k) * s₂ *
      ((q ^ (C.wordTwist u a a' + C.wordTwist u b b') : kˣ) : k) := by
    rw [← Units.val_mul, ← Units.val_mul, hs₁, hs₂, ← zpow_add, ← zpow_add, dckTwist]
    congr 2
    ring
  have e : dckMonomial hC hq u (a, μ, b) * dckMonomial hC hq u (a', μ', b') -
      ((q ^ dckTwist C u (a, μ, b) (a', μ', b') : kˣ) : k) •
        dckMonomial hC hq u ((a, μ, b) + (a', μ', b')) =
      ((s₁ : k) * s₂) • (ω (M a * M a') * K k q (RootDatum.rootLattice C) (μ + μ') *
          (M b * M b') - ((q ^ (C.wordTwist u a a' + C.wordTwist u b b') : kˣ) : k) •
          dckMonomial hC hq u (a + a', μ + μ', b + b')) +
        ω (M a) * K k q (RootDatum.rootLattice C) μ * (M b * ω (M a') - ω (M a') * M b) *
          K k q (RootDatum.rootLattice C) μ' * M b' := by
    rw [smul_sub, ← hA, smul_smul, ← hs]
    simp only [dckMonomial, ← hM, ← hω, Prod.mk_add_mk, mul_sub, sub_mul, mul_assoc]
    abel
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (straighten_parts_mem hC hq hu a a' b b' (μ + μ'))) hB

end Monomials

end Uq

end QuantumGroup
