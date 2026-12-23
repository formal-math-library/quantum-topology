/-
The quotient by a power of the product of the strands.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Periods
import Canon.Lemmas.GroupTheory.TreeSpelling.Strands
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Twist

/-!
# The quotient by a power of the product of the strands

Let `A` be locally indicable, `C` a subgroup, `η q` elements of `C * ⟨t⟩` and `α q` elements of
`A`, none in `C`, for `q < m`, let `w` be the product along the strands `η`, `α` in `A * ⟨t⟩` and
`Π` the quotient by the normal closure of `wⁿ`, `n ≥ 2`.  Both `A` and `C * ⟨t⟩` inject in `Π`,
translates of the lines of `w` through different strands stay apart, and cocycles on `C * ⟨t⟩`
that vanish on `C` have all sums over the orbits of `w` that are invariant under the root of `w`
on its axis: all invariant ones, or `w = rᵏ` with `k ≥ 2`, when the first two properties also hold
for `n = 1`.

## Main results

* `Manifold3.CyclicSurgery.Tower.injective_mk_inl`, `injective_mk_map`.
* `Manifold3.CyclicSurgery.Tower.eq_and_eq_one_of_strand_eq`.
* `Manifold3.CyclicSurgery.Tower.exists_cocycle_of_axis`, `exists_gauge_or_root`.

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Monoid TreeSpelling TreeSpelling.CoprodInt Finset

section

variable {W W' I P V : Type*} [Group W] [Group W'] [Group I] [Group P] [AddCommGroup V]

theorem map_strandWord (f : W →* W') (a b : ℕ → W) (j : ℕ) :
    f (strandWord a b j) = strandWord (fun i => f (a i)) (fun i => f (b i)) j := by
  induction j with
  | zero => simp [strandWord]
  | succ j ih => simp [strandWord, ih]

/-- A cocycle along the strands. -/
theorem IsCocycle.map_strandWord {p : I →* P} {d : I → P → V} (hd : IsCocycle p d) (a b : ℕ → I)
    (j : ℕ) : d (strandWord a b j) =
      strandSum (fun i => p (a i)) (fun i => p (b i)) (fun i => d (a i)) (fun i => d (b i)) j := by
  induction j with
  | zero => exact funext hd.map_one
  | succ j ih =>
    funext x
    rw [strandWord, hd (b j * a j), hd (b j) (a j), ih, strandSum, map_mul]

/-- A cocycle on a power. -/
theorem IsCocycle.map_pow {p : I →* P} {d : I → P → V} (hd : IsCocycle p d) (g : I) (k : ℕ)
    (x : P) : d (g ^ k) x = ∑ i ∈ range k, d g ((p g ^ i)⁻¹ * x) := by
  induction k generalizing x with
  | zero => simp [hd.map_one]
  | succ k ih =>
    rw [pow_succ, hd, ih, sum_range_succ, _root_.map_pow]

end

/-- A locally indicable group has no torsion. -/
theorem eq_one_of_pow_eq_one {G : Type*} [Group G] (hG : IsLocallyIndicable G) {x : G} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  by_contra hne
  obtain ⟨ψ, hψ⟩ := hG (Subgroup.zpowers x)
    ⟨{x}, by rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]⟩
    (by simpa [Subgroup.zpowers_eq_bot] using hne)
  refine hψ (MonoidHom.ext fun ⟨y, hy⟩ => ?_)
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have h₁ : ψ ⟨x, Subgroup.mem_zpowers x⟩ ^ n = 1 := by
    rw [← _root_.map_pow, show (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^ n = 1 from
      Subtype.ext hx, map_one]
  have h₂ : ψ ⟨x, Subgroup.mem_zpowers x⟩ = 1 := (pow_eq_one_iff_left hn.ne').1 h₁
  show ψ ⟨x ^ z, hy⟩ = 1
  rw [show (⟨x ^ z, hy⟩ : Subgroup.zpowers x) = ⟨x, Subgroup.mem_zpowers x⟩ ^ z from
    Subtype.ext rfl, map_zpow, h₂, one_zpow]

/-- An element and its inverse have the same normal closures of powers. -/
theorem normalClosure_inv_pow {G : Type*} [Group G] (x : G) (n : ℕ) :
    Subgroup.normalClosure ({x⁻¹ ^ n} : Set G) = Subgroup.normalClosure {x ^ n} := by
  refine le_antisymm ?_ ?_ <;>
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
  · rw [inv_pow]; exact inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))
  · refine (Subgroup.inv_mem_iff _).1 ?_
    rw [← inv_pow]; exact Subgroup.subset_normalClosure (Set.mem_singleton _)

universe u

variable {A : Type u} [Group A] {C : Subgroup A} {η : ℕ → CoprodInt ↥C} {α : ℕ → A} {m n : ℕ}

variable (C) in
/-- The inclusion of `C * ⟨t⟩` in `A * ⟨t⟩`. -/
abbrev strandIncl : CoprodInt ↥C →* CoprodInt A :=
  Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))

variable (η α) in
/-- The product of the first `j` pairs of strands in `A * ⟨t⟩`. -/
abbrev strandProduct (j : ℕ) : CoprodInt A :=
  strandWord (fun q => strandIncl C (η q)) (fun q => (Coprod.inl (α q) : CoprodInt A)) j

variable (η α) in
/-- The normal closure of a power of the product of the strands. -/
abbrev strandRelations (m n : ℕ) : Subgroup (CoprodInt A) :=
  Subgroup.normalClosure {strandProduct η α m ^ n}

/-- The first coordinate of an element of `C * ⟨t⟩` lies in `C`. -/
theorem fst_map_subtype_mem (z : CoprodInt ↥C) : Coprod.fst ((strandIncl C) z) ∈ C := by
  induction z using Coprod.induction_on with
  | inl c => simp
  | inr _ => simp
  | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

theorem map_subtype_notMem_range_inl {z : CoprodInt ↥C}
    (hz : z ∉ (Coprod.inl : ↥C →* CoprodInt ↥C).range) :
    (strandIncl C) z ∉ (Coprod.inl : A →* CoprodInt A).range := by
  rintro ⟨a, ha⟩
  have haC : a ∈ C := by simpa [← ha] using fst_map_subtype_mem z
  exact hz ⟨⟨a, haC⟩, map_subtype_injective C (by simpa using ha)⟩

theorem inl_notMem_range_map_subtype {a : A} (ha : a ∉ C) :
    (Coprod.inl a : CoprodInt A) ∉ (strandIncl C).range := by
  rintro ⟨z, hz⟩
  exact ha (by simpa [hz] using fst_map_subtype_mem z)

/-- The inverse of a strand product is the cyclic prefix of the inverse strands. -/
theorem cyclicPrefix_inv_eq {c : ℕ} (hc : c ≤ m) :
    cyclicPrefix (fun q => ((strandIncl C) (η q))⁻¹) (fun q =>
      (Coprod.inl (α q) : CoprodInt A)⁻¹) m c =
      (strandProduct η α c)⁻¹ := by
  induction c with
  | zero => simp [cyclicPrefix, strandWord]
  | succ c ih =>
    rw [cyclicPrefix_succ, ih (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [strandWord, mul_assoc]

variable (hA : IsLocallyIndicable A)
  (hη : ∀ q < m, η q ∉ (Coprod.inl : ↥C →* CoprodInt ↥C).range) (hα : ∀ q < m, α q ∉ C)
  (hm : 0 < m) (hn : 2 ≤ n)

include hη hα hm

/-- The primitive axis of the product of the strands. -/
theorem exists_root_axis :
    ∃ (r : CoprodInt A) (B : Axis (tree A) r) (k : ℕ) (j₀ : ℤ), 0 < k ∧
      (strandProduct η α m)⁻¹ = r ^ k ∧ B.Primitive ∧ (B.dart j₀).1 ∈ (strandIncl C).range ∧
      r ^ k ∉ (strandIncl C).range := by
  set D := (strandIncl C).range
  let η' : ℕ → CoprodInt A := fun q => ((strandIncl C) (η q))⁻¹
  let α' : ℕ → CoprodInt A := fun q => (Coprod.inl (α q) : CoprodInt A)⁻¹
  have h₁ : ∀ q < m, η' q ∈ D := fun q _ => inv_mem ⟨η q, rfl⟩
  have h₂ : ∀ q < m, η' q ∉ (Coprod.inl : A →* CoprodInt A).range := fun q hq h =>
    map_subtype_notMem_range_inl (hη q hq) ((Subgroup.inv_mem_iff _).1 h)
  have h₃ : ∀ q < m, α' q ∈ (Coprod.inl : A →* CoprodInt A).range := fun q _ =>
    inv_mem ⟨α q, rfl⟩
  have h₄ : ∀ q < m, α' q ∉ D := fun q hq h =>
    inl_notMem_range_map_subtype (hα q hq) ((Subgroup.inv_mem_iff _).1 h)
  obtain ⟨Ax, pos, hpos⟩ := exists_strandAxis C h₁ h₂ h₃ h₄ hm
  obtain ⟨r, B, k, hk, hwr, hdart, hB⟩ := Ax.exists_primitive
  have hQ : cyclicPrefix η' α' m m = (strandProduct η α m)⁻¹ := cyclicPrefix_inv_eq le_rfl
  refine ⟨r, B, k, pos ⟨0, hm⟩, hk, hQ.symm.trans hwr, hB, ?_, fun h => ?_⟩
  · have h₀ := hpos ⟨0, hm⟩
    rwa [show cyclicPrefix η' α' m ((⟨0, hm⟩ : Fin m) : ℕ) = 1 from rfl, inv_one, one_mul,
      ← hdart] at h₀
  · refine hm.ne' (mk_cyclicPrefix_injective C h₁ h₂ h₃ h₄ hm
      (QuotientGroup.eq.2 ?_ : (QuotientGroup.mk (cyclicPrefix η' α' m m) : CoprodInt A ⧸ D) =
        QuotientGroup.mk (cyclicPrefix η' α' m 0)))
    rw [hwr]
    simpa [cyclicPrefix] using inv_mem h

omit hη hα hm
include hA

/-- The side `A` injects if the relator is a proper power of the root of the axis. -/
theorem injective_mk_inl_of_axis {r : CoprodInt A} {B : Axis (tree A) r} {k : ℕ}
    (hwr : (strandProduct η α m)⁻¹ = r ^ k) (hB : B.Primitive) (hkn : 2 ≤ k * n) :
    Function.Injective ((QuotientGroup.mk' (strandRelations η α m n)).comp Coprod.inl) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => by_contra fun hne => ?_
  have hu : (Coprod.inl a : CoprodInt A) ∈ Subgroup.normalClosure {r ^ (k * n)} := by
    rw [pow_mul, ← hwr, normalClosure_inv_pow]
    exact (QuotientGroup.eq_one_iff _).1 ha
  obtain ⟨y, i, h⟩ := B.isSpelt_path hB (stabilizer_isLocallyIndicable hA)
    hkn hu
    (fun h => hne (by simpa using congrArg Coprod.fst h)) (vertex 1)
  rw [show (Coprod.inl a : CoprodInt A) • vertex (1 : CoprodInt A) = vertex 1 by
    rw [smul_vertex, mul_one, ← one_mul (Coprod.inl a), vertex_mul_inl], FreeTree.path_self,
    List.infix_nil, List.infix_nil] at h
  rcases h with h | h
  · simp [Axis.segment] at h
  · simp [Axis.segment] at h

/-- The side `C * ⟨t⟩` injects if the relator is a proper power of the root of the axis. -/
theorem injective_mk_map_of_axis {r : CoprodInt A} {B : Axis (tree A) r} {k : ℕ} {j₀ : ℤ}
    (hwr : (strandProduct η α m)⁻¹ = r ^ k) (hB : B.Primitive)
      (hj₀ : (B.dart j₀).1 ∈ (strandIncl C).range)
    (hwD : r ^ k ∉ (strandIncl C).range) (hkn : 2 ≤ k * n) :
    Function.Injective ((QuotientGroup.mk' (strandRelations η α m n)).comp (strandIncl C)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => by_contra fun hne => ?_
  set D := (strandIncl C).range with hD
  have hu : (strandIncl C) x ∈ Subgroup.normalClosure {r ^ (k * n)} := by
    rw [pow_mul, ← hwr, normalClosure_inv_pow]
    exact (QuotientGroup.eq_one_iff _).1 hx
  obtain ⟨y, i, h⟩ := B.isSpelt_path hB (stabilizer_isLocallyIndicable hA)
    hkn hu
    (fun h => hne (map_subtype_injective C (by rw [h, map_one]))) (vertex 1)
  rw [smul_vertex, mul_one] at h
  -- One period and one more edge lie in one coset of `C * ⟨t⟩`.
  have hedge : ∀ j, i ≤ j → j ≤ i + B.period → y * (B.dart j).1 ∈ D := fun j h₁ h₂ => by
    refine mem_range_of_mem_path C ⟨x, rfl⟩ _ ?_
    have hle : B.period ≤ (k * n - 1) * B.period :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hmem : y * (B.dart j).1 ∈
        ((B.segment i ((k * n - 1) * B.period + 1)).map (moveDart y)).map Prod.fst :=
      List.mem_map.2 ⟨_, List.mem_map_of_mem (B.mem_segment h₁ (by omega)), rfl⟩
    rcases h with h | h
    · exact (h.map Prod.fst).subset hmem
    · refine (h.map Prod.fst).subset ?_
      simpa [List.map_reverse, List.map_map, Function.comp_def] using hmem
  -- So the whole axis does.
  have hstep : ∀ j, (B.dart j).1⁻¹ * (B.dart (j + 1)).1 ∈ D := fun j => by
    have hp : (B.period : ℤ) ≠ 0 := by have := B.period_pos; omega
    have h₁ := Int.emod_nonneg (j - i) hp
    have h₂ := Int.emod_lt_of_pos (j - i) (b := (B.period : ℤ)) (by have := B.period_pos; omega)
    have h₃ := Int.emod_add_mul_ediv (j - i) (B.period : ℤ)
    set j' := i + (j - i) % (B.period : ℤ)
    set a := (j - i) / (B.period : ℤ)
    rw [show j = j' + a * B.period by simp only [j']; linarith,
      show j' + a * B.period + 1 = j' + 1 + a * B.period by ring,
      ← B.translates_zpow a j', ← B.translates_zpow a (j' + 1), moveDart_fst, moveDart_fst,
      smul_eq_mul, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have := mul_mem (inv_mem (hedge j' (by omega) (by omega)))
      (hedge (j' + 1) (by omega) (by omega))
    simpa [mul_assoc] using this
  have hall : ∀ c : ℕ, (B.dart j₀).1⁻¹ * (B.dart (j₀ + c)).1 ∈ D := fun c => by
    induction c with
    | zero => simp
    | succ c ih =>
      have := mul_mem ih (hstep (j₀ + c))
      rw [mul_assoc, mul_inv_cancel_left] at this
      rwa [Nat.cast_succ, ← add_assoc]
  have h₁ := hall (k * B.period)
  rw [Nat.cast_mul, ← B.translates_zpow (k : ℤ) j₀, moveDart_fst, smul_eq_mul, zpow_natCast] at h₁
  refine hwD ?_
  have h₂ := mul_mem (mul_mem hj₀ h₁) (inv_mem hj₀)
  simpa [mul_assoc] using h₂

include hη hα hm hn

/-- **The side `A` injects.** -/
theorem injective_mk_inl :
    Function.Injective ((QuotientGroup.mk' (strandRelations η α m n)).comp Coprod.inl) := by
  obtain ⟨r, B, k, -, hk, hwr, hB, -, -⟩ := exists_root_axis hη hα hm
  exact injective_mk_inl_of_axis hA hwr hB (hn.trans (Nat.le_mul_of_pos_left n hk))

/-- **The side `C * ⟨t⟩` injects.** -/
theorem injective_mk_map : Function.Injective
  ((QuotientGroup.mk' (strandRelations η α m n)).comp (strandIncl C)) := by
  obtain ⟨r, B, k, j₀, hk, hwr, hB, hj₀, hwD⟩ := exists_root_axis hη hα hm
  exact injective_mk_map_of_axis hA hwr hB hj₀ hwD (hn.trans (Nat.le_mul_of_pos_left n hk))

/-- **Strands stay apart.**  If a translate of the line of `w` through one strand meets the coset
of `C * ⟨t⟩` in the translate through another one, the strands and the translates are equal. -/
theorem eq_and_eq_one_of_strand_eq {i j : ℕ} (hi : i < m) (hj : j < m) (e : ℤ)
    (h : CoprodInt ↥C) :
    let π := QuotientGroup.mk' (strandRelations η α m n)
    let a := fun q => π ((strandIncl C) (η q))
    let b := fun q => π (Coprod.inl (α q))
    strandWord a b i * strandWord a b m ^ e * (strandWord a b j)⁻¹ = π ((strandIncl C) h) →
      i = j ∧ π ((strandIncl C) h) = 1 := by
  intro π a b heq
  simp only [a, b, ← map_strandWord π] at heq
  let P : ℕ → CoprodInt A := fun c => ((List.range c).map fun q =>
    (strandIncl C) ((η q)⁻¹) * Coprod.inl ((α q)⁻¹)).prod
  have hP : ∀ c, P c = (strandProduct η α c)⁻¹ := fun c => by
    induction c with
    | zero => simp [P, strandWord]
    | succ c ih =>
      simp only [P, map_inv] at ih
      simp [P, List.range_succ, ih, strandWord, mul_assoc]
  have hN : Subgroup.normalClosure {P m ^ n} = (strandRelations η α m n) := by
    rw [hP, normalClosure_inv_pow]
  have heq' : π (P i * (strandIncl C) h * (P j)⁻¹) = π (P m) ^ (-e) → i = j := by
    have hinst : ∀ (N : Subgroup (CoprodInt A)) [N.Normal], N = (strandRelations η α m n) →
        ∀ x y, π x = π y ^ (-e) → QuotientGroup.mk' N x = QuotientGroup.mk' N y ^ (-e) := by
      intro N _ hNeq x y hxy
      subst hNeq
      exact hxy
    intro hx
    exact eq_of_mk_prefix_eq C hA (fun q => (η q)⁻¹) (fun q => (α q)⁻¹)
      (fun q hq hmem => hη q hq ((Subgroup.inv_mem_iff _).1 hmem))
      (fun q hq hmem => hα q hq ((Subgroup.inv_mem_iff _).1 hmem)) hn hi hj h (-e)
      (hinst _ hN _ _ hx)
  have hij : i = j := heq' (by
    rw [hP, hP, hP, inv_inv, map_mul, map_mul, ← heq, map_inv, map_inv, inv_zpow, zpow_neg,
      inv_inv]
    group)
  subst hij
  refine ⟨rfl, ?_⟩
  have hwn : π (strandProduct η α m) ^ n = 1 := by
    rw [← _root_.map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hpowers : ∀ {G : Type u} [Group G] (x : G), x ^ n = 1 → (x ^ e) ^ n = 1 := fun x hx => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm e, zpow_mul, zpow_natCast, hx, one_zpow]
  have hpow : π ((strandIncl C) (h ^ n)) = 1 := by
    rw [_root_.map_pow, _root_.map_pow, ← heq, conj_pow, hpowers _ hwn, mul_one, mul_inv_cancel]
  have h1 : h ^ n = 1 := injective_mk_map hA hη hα hm hn (a₂ := 1) (by
    simpa only [MonoidHom.comp_apply, map_one] using hpow)
  rw [eq_one_of_pow_eq_one (isLocallyIndicable (hA.of_injective C.subtype C.subtype_injective))
    (by omega) h1, map_one, map_one]

omit hη hα hm hn

omit η α m n in
/-- **Periods.**  A cocycle on `A * ⟨t⟩` modulo a power of the root of an axis that vanishes on `A`
takes any values invariant under the root on that power. -/
theorem exists_cocycle_periods {r : CoprodInt A} {B : Axis (tree A) r} (hB : B.Primitive) {e : ℕ}
    (he : 0 < e) {N : Subgroup (CoprodInt A)} [N.Normal]
    (hN : Subgroup.normalClosure {r ^ e} = N) (V : Type*) [AddCommGroup V] [Module ℚ V]
    (σ : CoprodInt A ⧸ N → V) (hσ : ∀ x, σ (QuotientGroup.mk' N r * x) = σ x) :
    ∃ d : CoprodInt A → CoprodInt A ⧸ N → V, IsCocycle (QuotientGroup.mk' N) d ∧
      (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, d (r ^ e) x = σ x := by
  set π := QuotientGroup.mk' N
  have hr : ∀ (l : ℤ) x, σ (π r ^ l * x) = σ x := fun l => by
    induction l using Int.induction_on with
    | zero => simp
    | succ l ih => intro x; rw [zpow_add_one, mul_assoc, ih, hσ]
    | pred l ih =>
      intro x
      rw [zpow_sub_one, mul_assoc, ih, ← hσ, mul_inv_cancel_left]
  obtain ⟨ke, hke, hsum⟩ := B.exists_periodSum_eq hB (stabilizer_isLocallyIndicable hA)
    (n := e) he (fun x => σ (π x)⁻¹) (fun u hu x l => by
      rw [map_mul, map_mul, show π u = 1 from (QuotientGroup.eq_one_iff _).2 (hN.le hu), one_mul,
        mul_inv_rev, map_zpow, ← zpow_neg, hr])
  let g : CoprodInt A ⧸ N → V := fun y => ke y⁻¹.out
  have hg : ∀ e', g (π e')⁻¹ = ke e' := fun e' => by
    simp only [g, inv_inv]
    obtain ⟨⟨u, hu⟩, hout⟩ := QuotientGroup.mk_out_eq_mul N e'
    rw [show (π e').out = e' * u from hout,
      show e' * u = (e' * u * e'⁻¹) • e' by rw [smul_eq_mul, inv_mul_cancel_right]]
    exact hke _ ((Subgroup.normalClosure_normal (s := ({r ^ e} : Set _))).conj_mem _
      (hN.ge hu) e') e'
  let Φ : CoprodInt A →* Multiplicative V ≀ᵣ (CoprodInt A ⧸ N) :=
    Coprod.lift (RegularWreathProduct.inl.comp (π.comp Coprod.inl))
      (zpowersHom _ (fibre (MonoidHom.id _) g * RegularWreathProduct.inl (π gen)))
  have hΦ : ∀ u, (Φ u).right = π u := fun u => DFunLike.congr_fun
    (show RegularWreathProduct.rightHom.comp Φ = π from Coprod.hom_ext
      (MonoidHom.ext fun c => by simp [Φ]) (MonoidHom.ext_mint (by simp [Φ]))) u
  let d : CoprodInt A → CoprodInt A ⧸ N → V := fun u x => ((Φ u).left x).toAdd
  have hd : IsCocycle π d := fun u v x => by simp [d, hΦ]
  have hdinl : ∀ c, d (Coprod.inl c) = 0 := fun c => funext fun x => by simp [d, Φ]
  have hdgen : d gen = g := funext fun x => by simp [d, Φ]
  refine ⟨d, hd, hdinl, fun x => ?_⟩
  -- The sum along the axis is the value on the power.
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (B.pos 0)
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk'_surjective N x⁻¹
  let F : Vertex A → V := fun p => d p.out x
  have hF : ∀ u, F (vertex u) = d u x := fun u => by
    obtain ⟨⟨_, ⟨c, rfl⟩⟩, hout⟩ :=
      QuotientGroup.mk_out_eq_mul (Coprod.inl : A →* CoprodInt A).range u
    show d (vertex u).out x = _
    rw [show (vertex u).out = u * Coprod.inl c from hout, hd, hdinl]
    simp
  have hdart : ∀ (e' : CoprodInt A) (c : Bool),
      F ((tree A).head (e', c)) - F ((tree A).tail (e', c)) =
        if c then ke (x₀ * e') else -ke (x₀ * e') := fun e' c => by
    have h₁ : d (e' * gen) x = d e' x + ke (x₀ * e') := by
      rw [hd, hdgen, ← hg, map_mul, mul_inv_rev, show π x₀ = x⁻¹ from hx₀, inv_inv]
    cases c
    · show F (edgeEnds e' false) - F (edgeEnds e' true) = _
      simp [edgeEnds, hF, h₁]
    · show F (edgeEnds e' true) - F (edgeEnds e' false) = _
      simp [edgeEnds, hF, h₁]
  have htel : ∀ M : ℕ, ∑ j ∈ range M, (if (B.dart j).2 then ke (x₀ • (B.dart j).1)
      else -ke (x₀ • (B.dart j).1)) = F (B.pos (M : ℕ)) - F (B.pos 0) := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, smul_eq_mul, ← hdart, show ((B.dart M).1, (B.dart M).2) = B.dart M
        from rfl, B.head_dart]
      push_cast
      abel
  have hend : B.pos ((e * B.period : ℕ) : ℤ) = vertex (r ^ e * v) := by
    have h := (B.translates_zpow (e : ℤ)).smul_pos 0
    rw [zpow_natCast, zero_add] at h
    rw [Nat.cast_mul, ← h, ← hv]
    exact smul_vertex _ _
  have hrn : π (r ^ e) = 1 := (QuotientGroup.eq_one_iff _).2
    (hN.le (Subgroup.subset_normalClosure (Set.mem_singleton _)))
  have key := hsum x₀
  rw [Axis.periodSum, htel, hend, ← hv, show (QuotientGroup.mk v : Vertex A) = vertex v from rfl,
    hF, hF, hd, hrn, inv_one, one_mul, add_sub_cancel_right, show π x₀ = x⁻¹ from hx₀,
    inv_inv] at key
  exact key

omit hA in
/-- A cocycle vanishing on `A` on the product of the strands. -/
theorem strandSum_eq_cocycle {P V : Type*} [Group P] [AddCommGroup V] {f : CoprodInt A →* P}
    {d : CoprodInt A → P → V} (hd : IsCocycle f d) (hd0 : ∀ c, d (Coprod.inl c) = 0) :
    strandSum (fun q => f (strandIncl C (η q))) (fun q => f (Coprod.inl (α q)))
        (fun q => d (strandIncl C (η q))) (fun _ _ => 0) m = d (strandProduct η α m) := by
  rw [hd.map_strandWord]
  simp only [hd0]
  rfl

/-- **The gauge.**  Cocycles on `C * ⟨t⟩` vanishing on `C` have all sums over orbits invariant
under the root of the axis of the product of the strands. -/
theorem exists_cocycle_of_axis {r : CoprodInt A} {B : Axis (tree A) r} {k : ℕ} (hk : 0 < k)
    (hwr : (strandProduct η α m)⁻¹ = r ^ k) (hB : B.Primitive) (hn₀ : 0 < n) (V : Type*)
      [AddCommGroup V]
    [Module ℚ V] (σ : CoprodInt A ⧸ (strandRelations η α m n) → V)
    (hσ : ∀ x, σ ((QuotientGroup.mk' (strandRelations η α m n) r⁻¹)⁻¹ * x) = σ x) :
    let π := QuotientGroup.mk' (strandRelations η α m n)
    let a := fun q => π ((strandIncl C) (η q))
    let b := fun q => π (Coprod.inl (α q))
    ∃ d : CoprodInt ↥C → CoprodInt A ⧸ (strandRelations η α m n) → V, IsCocycle
      (π.comp (strandIncl C)) d ∧
      (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, ∑ i ∈ range n,
        strandSum a b (fun q => d (η q)) (fun _ _ => 0) m ((strandWord a b m ^ i)⁻¹ * x) =
          σ x := by
  intro π a b
  have hN : Subgroup.normalClosure ({r ^ (k * n)} : Set (CoprodInt A)) =
    (strandRelations η α m n) := by
    rw [pow_mul, ← hwr, normalClosure_inv_pow]
  obtain ⟨d, hd, hdinl, hdr⟩ := exists_cocycle_periods hA hB (Nat.mul_pos hk hn₀) hN V
    (fun x => -σ x) fun x => congrArg Neg.neg (by simpa using hσ x)
  refine ⟨fun z => d ((strandIncl C) z), hd.comp (strandIncl C), fun c => ?_, fun x => ?_⟩
  · simp [hdinl]
  have hword : strandWord a b m = π (strandProduct η α m) := (map_strandWord π _ _ m).symm
  simp only [hword, a, b, π, strandSum_eq_cocycle hd hdinl, ← hd.map_pow]
  have hwn : π (strandProduct η α m ^ n) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have key := hdr x
  rw [show r ^ (k * n) = (strandProduct η α m ^ n)⁻¹ by rw [pow_mul, ← hwr, inv_pow], hd.map_inv,
    hwn, one_mul, neg_inj] at key
  exact key

include hη hα hm

/-- **All invariant sums, or a root.**  Either cocycles on `C * ⟨t⟩` vanishing on `C` have all
invariant sums over the orbits of the product of the strands in each quotient by a power of it,
or this product is a power `rᵏ`, `k ≥ 2`, in its quotient both sides inject and those cocycles
have all sums invariant under `r`, and in the quotient by `r` itself `A` injects and one of
those cocycles has a non-zero sum along the strands. -/
theorem exists_gauge_or_root :
    (∀ (n : ℕ), 0 < n → ∀ (V : Type*) [AddCommGroup V] [Module ℚ V]
      (σ : CoprodInt A ⧸ strandRelations η α m n → V),
      let π := QuotientGroup.mk' (strandRelations η α m n)
      let a := fun q => π ((strandIncl C) (η q))
      let b := fun q => π (Coprod.inl (α q))
      (∀ x, σ ((strandWord a b m)⁻¹ * x) = σ x) →
      ∃ d : CoprodInt ↥C → _ → V, IsCocycle (π.comp (strandIncl C)) d ∧
        (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, ∑ i ∈ range n,
          strandSum a b (fun q => d (η q)) (fun _ _ => 0) m ((strandWord a b m ^ i)⁻¹ * x) =
            σ x) ∨
    ∃ (r : CoprodInt A) (k : ℕ), 2 ≤ k ∧ r ^ k = strandProduct η α m ∧
      let π := QuotientGroup.mk' (strandRelations η α m 1)
      let a := fun q => π ((strandIncl C) (η q))
      let b := fun q => π (Coprod.inl (α q))
      Function.Injective (π.comp Coprod.inl) ∧ Function.Injective (π.comp (strandIncl C)) ∧
        strandWord a b m = 1 ∧
        (let πr := QuotientGroup.mk' (Subgroup.normalClosure {r})
        Function.Injective (πr.comp Coprod.inl) ∧
          ∃ d : CoprodInt ↥C → CoprodInt A ⧸ Subgroup.normalClosure {r} → ℚ,
            IsCocycle (πr.comp (strandIncl C)) d ∧ (∀ c, d (Coprod.inl c) = 0) ∧
            strandSum (fun q => πr (strandIncl C (η q))) (fun q => πr (Coprod.inl (α q)))
              (fun q => d (η q)) (fun _ _ => 0) m 1 ≠ 0) ∧
        ∀ (V : Type*) [AddCommGroup V] [Module ℚ V] (dist : ℕ), 0 < dist → ∀ σ : _ → V,
          (∀ x, σ ((π r)⁻¹ * x) = σ x) →
          ∃ d : CoprodInt ↥C → _ → V, IsCocycle (π.comp (strandIncl C)) d ∧
            (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, ∑ i ∈ range dist,
              strandSum a b (fun q => d (η q)) (fun _ _ => 0) m
                ((strandWord a b m ^ i)⁻¹ * x) = σ x := by
  obtain ⟨r, B, k, j₀, hk, hwr, hB, hj₀, hwD⟩ := exists_root_axis hη hα hm
  rcases eq_or_ne k 1 with rfl | hk1
  · left
    intro n hn₀ V _ _ σ π a b hσ
    refine exists_cocycle_of_axis hA hk hwr hB hn₀ V σ fun x => ?_
    rw [show r⁻¹ = strandProduct η α m by rw [pow_one] at hwr; rw [← hwr, inv_inv], map_strandWord]
    exact hσ x
  have hk2 : 2 ≤ k := by omega
  refine Or.inr ⟨r⁻¹, k, hk2, by rw [inv_pow, ← hwr, inv_inv], ?_⟩
  intro π a b
  have hi := injective_mk_map_of_axis (n := 1) hA hwr hB hj₀ hwD (by omega)
  have hw : π (strandProduct η α m) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (by simp))
  have hword : strandWord a b m = 1 := (map_strandWord π _ _ m).symm.trans hw
  refine ⟨injective_mk_inl_of_axis (n := 1) hA hwr hB (by omega), hi, hword,
    ?_, fun V _ _ dist hdist σ hσ => ?_⟩
  · intro πr
    have hN : Subgroup.normalClosure {r ^ 1} = Subgroup.normalClosure {r⁻¹} := by
      rw [← pow_one r⁻¹, normalClosure_inv_pow]
    refine ⟨(injective_iff_map_eq_one _).2 fun c hc => ?_, ?_⟩
    · have hu : (Coprod.inl c : CoprodInt A) ∈ Subgroup.normalClosure {r} := by
        rw [← pow_one r, hN]
        exact (QuotientGroup.eq_one_iff _).1 hc
      have h1 := (tree A).eq_one_of_mem_normalClosure B (stabilizer_isLocallyIndicable hA) hu
        (v := vertex 1)
        (by rw [smul_vertex, mul_one, ← one_mul (Coprod.inl c), vertex_mul_inl])
      simpa using congrArg Coprod.fst h1
    · obtain ⟨d, hd, hd0, hdr⟩ := exists_cocycle_periods hA hB Nat.one_pos hN ℚ
        (fun _ => 1) fun _ => rfl
      refine ⟨fun z => d (strandIncl C z), hd.comp (strandIncl C), fun c => by simp [hd0], ?_⟩
      have hr1 : πr r = 1 := by
        refine (QuotientGroup.eq_one_iff _).2 (hN.le ?_)
        rw [pow_one]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      rw [pow_one] at hdr
      rw [strandSum_eq_cocycle hd hd0, show strandProduct η α m = (r ^ k)⁻¹ by rw [← hwr, inv_inv],
        hd.map_inv, hd.map_pow, map_pow, hr1]
      simp [hdr, hk.ne']
  · obtain ⟨d, hd, hd0, hsum⟩ := exists_cocycle_of_axis hA hk hwr hB Nat.one_pos V
      (fun x => (dist : ℚ)⁻¹ • σ x) fun x => congrArg _ (hσ x)
    refine ⟨d, hd, hd0, fun x => ?_⟩
    have h := hsum x
    simp only [range_one, sum_singleton, pow_zero, inv_one, one_mul] at h
    simp only [hword, one_pow, inv_one, one_mul, sum_const, card_range]
    rw [h, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hdist.ne')]

end Manifold3.CyclicSurgery.Tower
