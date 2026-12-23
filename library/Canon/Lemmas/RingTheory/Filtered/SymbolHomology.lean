import Canon.Lemmas.RingTheory.Filtered.FreeResolution
import Mathlib.RingTheory.Ideal.Height

/-!
# Homology of filtered complexes near a prime of the symbols

For matrices over a filtered ring with Noetherian ring of symbols and a prime `q` of symbols, this
file compares exactness of a complex with exactness of its symbols at `q`. Where the symbols are
exact at `q`, the homology has no support at `q`. Conversely, where the complex is exact and its
symbols are exact at `q` on both sides, they are exact at `q` in the middle as well; this takes
the place of the degeneration of the spectral sequence of the filtration.
-/

namespace FilteredAlgebra

open Matrix

/-- Exactness of `a`, `b` after localisation at `q`, said by denominators. -/
def IsExactAtPrime {S ι κ μ : Type*} [CommRing S] [Fintype ι] [Fintype κ] (q : Ideal S)
    (a : Matrix ι κ S) (b : Matrix κ μ S) : Prop :=
  ∀ v, v ᵥ* b = 0 → ∃ s ∉ q, ∃ u, u ᵥ* a = s • v

namespace SymbolRing

variable {D S : Type*} [Ring D] [CommRing S] {F : SymbolRing D S}

theorem exists_component_notMem {q : Ideal S} {s : S} (hs : s ∉ q) :
    ∃ p, F.component p s ∉ q := by
  by_contra! h
  obtain ⟨T, hT⟩ := F.exists_support s
  refine hs ?_
  have : s = ∑ p ∈ T, F.component p s := F.eq_of_component_eq fun r => by
    rw [map_sum, Finset.sum_eq_single r]
    · rw [F.component_eq_self (F.component_mem _ _)]
    · exact fun p _ hp => by rw [F.component_of_mem (F.component_mem _ _), if_neg (Ne.symm hp)]
    · exact fun hr => by rw [hT r hr, map_zero]
  rw [this]
  exact sum_mem fun p _ => h p

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] {q : Ideal S}
  {d : ι → ℤ} {e : κ → ℤ} {f : μ → ℤ} {A : Matrix ι κ D} {B : Matrix κ μ D}

/-- Where the symbols are exact, a vector whose image drops in order is, up to a denominator, in
the image up to lower order. -/
theorem exists_smul_sub_mem_piecePi (hA : F.IsFilteredMatrix d e A)
    (hB : F.IsFilteredMatrix e f B)
    (h : IsExactAtPrime q (F.symbolMatrix d e A) (F.symbolMatrix e f B))
    {p : ℤ} {x : κ → D} (hx : x ∈ F.piecePi e p) (hxB : x ᵥ* B ∈ F.piecePi f (p - 1)) :
    ∃ r, ∃ a ∈ F.piece r, F.symbol r a ∉ q ∧
      ∃ u ∈ F.piecePi d (r + p), a • x - u ᵥ* A ∈ F.piecePi e (r + p - 1) := by
  have h0 : F.symbolPi e p x ᵥ* F.symbolMatrix e f B = 0 := by
    rw [← hB.symbolPi_vecMul hx, F.symbolPi_eq_zero (hB.vecMul_mem hx)]
    exact hxB
  obtain ⟨s, hs, w, hw⟩ := h _ h0
  obtain ⟨r, hr⟩ := exists_component_notMem (F := F) hs
  obtain ⟨a, ha, har⟩ := F.exists_symbol (F.component_mem r s)
  obtain ⟨u, hu, huw⟩ := F.exists_symbolPi (F.componentPi_mem d (r + p) w)
  refine ⟨r, a, ha, har ▸ hr, u, hu,
    F.sub_mem_piecePi_of_symbolPi_eq (F.smul_mem_piecePi ha hx) (hA.vecMul_mem hu) ?_⟩
  rw [F.symbolPi_smul ha hx, hA.symbolPi_vecMul hu, huw, ← hA.componentPi_vecMul, hw,
    F.componentPi_smul_of_mem (F.symbolPi_mem hx), har]

/-- Membership in the image is strict up to a bounded shift of order. -/
theorem exists_forall_exists_vecMul_eq [IsNoetherianRing S] [Finite μ]
    (F : SymbolRing D S) (e : κ → ℤ) (f : μ → ℤ) (B : Matrix κ μ D) :
    ∃ R : ℕ, ∀ p, ∀ x : κ → D, x ᵥ* B ∈ F.piecePi f p →
      ∃ y ∈ F.piecePi e (p + R), y ᵥ* B = x ᵥ* B := by
  have := Fintype.ofFinite μ
  obtain ⟨m, g, Y, hY⟩ := F.exists_isSymbolBasis f (LinearMap.range B.vecMulLinear)
  choose w hw using fun j => hY.row_mem j
  choose l hl using fun j => F.exists_mem_piecePi e (w j)
  obtain ⟨R, hR⟩ := Finite.exists_le fun j => (l j - g j).toNat
  refine ⟨R, fun p x hx => ?_⟩
  obtain ⟨c, hc, hcY⟩ := hY.exists_vecMul_eq hx ⟨x, rfl⟩
  have hW : ∀ j i, w j i ∈ F.piece (g j + R - e i) := fun j i =>
    F.mono (by have := hR j; omega) (F.mem_piecePi.1 (hl j) i)
  refine ⟨c ᵥ* Matrix.of w, F.mem_piecePi.2 fun i => ?_, ?_⟩
  · change (∑ j, c j * w j i) ∈ _
    refine sum_mem fun j _ => ?_
    rw [show p + R - e i = (p - g j) + (g j + R - e i) by ring]
    exact F.mul_mem (F.mem_piecePi.1 hc j) (hW j i)
  · have : Matrix.of w * B = Y := funext hw
    rw [Matrix.vecMul_vecMul, this, hcY]

variable [q.IsPrime]

/-- Where the next symbols are exact, a cycle of the symbols is, up to a denominator, the symbol of
a cycle. -/
theorem exists_cycle_symbolPi [IsNoetherianRing S] [Fintype μ] [Finite ν] {g : ν → ℤ}
    {C : Matrix μ ν D} (hB : F.IsFilteredMatrix e f B) (hC : F.IsFilteredMatrix f g C)
    (hBC : B * C = 0) (h : IsExactAtPrime q (F.symbolMatrix e f B) (F.symbolMatrix f g C))
    {p : ℤ} {x : κ → D} (hx : x ∈ F.piecePi e p) (hxB : x ᵥ* B ∈ F.piecePi f (p - 1)) :
    ∃ r, ∃ a ∈ F.piece r, F.symbol r a ∉ q ∧
      ∃ y ∈ F.piecePi e (r + p), y ᵥ* B = 0 ∧
        F.symbolPi e (r + p) y = F.symbol r a • F.symbolPi e p x := by
  obtain ⟨R, hR⟩ := exists_forall_exists_vecMul_eq F e f B
  suffices key : ∀ (j : ℕ) (p : ℤ) (x : κ → D), x ∈ F.piecePi e p →
      x ᵥ* B ∈ F.piecePi f (p - 1) → x ᵥ* B ∈ F.piecePi f (p - 1 - R + j) →
      ∃ r, ∃ a ∈ F.piece r, F.symbol r a ∉ q ∧
        ∃ y ∈ F.piecePi e (r + p), y ᵥ* B = 0 ∧
          F.symbolPi e (r + p) y = F.symbol r a • F.symbolPi e p x from
    key R p x hx hxB (by simpa using hxB)
  intro j
  induction j with
  | zero =>
    intro p x hx _ hxB
    obtain ⟨y, hy, hyB⟩ := hR _ x hxB
    have hy1 : y ∈ F.piecePi e (p - 1) := F.piecePi_mono e (by omega) hy
    have hy0 := F.piecePi_mono e (show p - 1 ≤ p by omega) hy1
    refine ⟨0, 1, F.one_mem, ?_, x - y, ?_, ?_, ?_⟩
    · rw [F.symbol_one]
      exact fun h1 => ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).2 h1)
    · simpa using sub_mem hx hy0
    · rw [Matrix.sub_vecMul, hyB, sub_self]
    · rw [zero_add, F.symbolPi_sub hx hy0, (F.symbolPi_eq_zero hy0).2 hy1, F.symbol_one,
        sub_zero, one_smul]
  | succ j ih =>
    intro p x hx hxB1 hxB
    set m := p - 1 - R + ((j + 1 : ℕ) : ℤ) with hm
    by_cases hjR : p - 1 < m
    · exact ih p x hx hxB1 (F.piecePi_mono f (by omega) hxB1)
    have hzero : x ᵥ* B ᵥ* C ∈ F.piecePi g (m - 1) := by
      rw [Matrix.vecMul_vecMul, hBC, Matrix.vecMul_zero]
      exact zero_mem _
    obtain ⟨r, a, ha, haq, u, hu, hau⟩ := exists_smul_sub_mem_piecePi hB hC h hxB hzero
    have hu1 : u ∈ F.piecePi e (r + p - 1) := F.piecePi_mono e (by omega) hu
    have hu0 := F.piecePi_mono e (show r + p - 1 ≤ r + p by omega) hu1
    have hax := F.smul_mem_piecePi ha hx
    have himg : (a • x - u) ᵥ* B = a • (x ᵥ* B) - u ᵥ* B := by
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul]
    obtain ⟨r', a', ha', haq', y, hy, hyB, hys⟩ := ih (r + p) (a • x - u) (sub_mem hax hu0)
      (by rw [himg]; exact F.piecePi_mono f (by omega) hau)
      (by rw [himg]; exact F.piecePi_mono f (by omega) hau)
    refine ⟨r' + r, a' * a, F.mul_mem ha' ha, ?_, y, by rwa [add_assoc], hyB, ?_⟩
    · rw [F.symbol_mul ha' ha]
      exact fun hmem => (‹q.IsPrime›.mem_or_mem hmem).elim haq' haq
    · rw [add_assoc, hys, F.symbolPi_sub hax hu0, (F.symbolPi_eq_zero hu0).2 hu1, sub_zero,
        F.symbolPi_smul ha hx, F.symbol_mul ha' ha, mul_smul]

omit [Fintype κ] in
/-- Where the previous symbols are exact, the symbol of an element of the image is, up to a
denominator, the image of a symbol. -/
theorem exists_vecMul_eq_smul [Fintype ν] {g : ν → ℤ} {A₀ : Matrix ν ι D}
    (hA₀ : F.IsFilteredMatrix g d A₀) (hA : F.IsFilteredMatrix d e A) (h0 : A₀ * A = 0)
    (h : IsExactAtPrime q (F.symbolMatrix g d A₀) (F.symbolMatrix d e A))
    {p : ℤ} {w : ι → D} (hwA : w ᵥ* A ∈ F.piecePi e p) :
    ∃ r, ∃ a ∈ F.piece r, F.symbol r a ∉ q ∧
      ∃ u ∈ F.piecePi d (r + p), u ᵥ* A = a • (w ᵥ* A) := by
  obtain ⟨l, hl⟩ := F.exists_mem_piecePi d w
  suffices key : ∀ (k : ℕ) (p : ℤ) (w : ι → D), w ∈ F.piecePi d (p + k) →
      w ᵥ* A ∈ F.piecePi e p → ∃ r, ∃ a ∈ F.piece r, F.symbol r a ∉ q ∧
        ∃ u ∈ F.piecePi d (r + p), u ᵥ* A = a • (w ᵥ* A) from
    key (l - p).toNat p w (F.piecePi_mono d (by omega) hl) hwA
  intro k
  induction k with
  | zero =>
    intro p w hw _
    refine ⟨0, 1, F.one_mem, ?_, w, by simpa using hw, (one_smul _ _).symm⟩
    rw [F.symbol_one]
    exact fun h1 => ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  | succ k ih =>
    intro p w hw hwA
    obtain ⟨r, a, ha, haq, u, -, hau⟩ := exists_smul_sub_mem_piecePi hA₀ hA h hw
      (F.piecePi_mono e (by omega) hwA)
    have himg : (a • w - u ᵥ* A₀) ᵥ* A = a • (w ᵥ* A) := by
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, h0, Matrix.vecMul_zero,
        sub_zero]
    obtain ⟨r', a', ha', haq', y, hy, hyA⟩ := ih (r + p) (a • w - u ᵥ* A₀)
      (F.piecePi_mono d (by push_cast; omega) hau) (himg ▸ F.smul_mem_piecePi ha hwA)
    refine ⟨r' + r, a' * a, F.mul_mem ha' ha, ?_, y, by rwa [add_assoc], ?_⟩
    · rw [F.symbol_mul ha' ha]
      exact fun hmem => (‹q.IsPrime›.mem_or_mem hmem).elim haq' haq
    · rw [hyA, himg, mul_smul]

/-- An exact filtered complex with symbols exact at `q` on both sides of a place has symbols exact
at `q` at that place. -/
theorem isExactAtPrime_symbolMatrix [IsNoetherianRing S] [Fintype μ] [Fintype ν]
    {τ : Type*} [Finite τ] {g₀ : ν → ℤ} {g : τ → ℤ} {A₀ : Matrix ν ι D} {C : Matrix μ τ D}
    (hA₀ : F.IsFilteredMatrix g₀ d A₀) (hA : F.IsFilteredMatrix d e A)
    (hB : F.IsFilteredMatrix e f B) (hC : F.IsFilteredMatrix f g C)
    (h0 : A₀ * A = 0) (hBC : B * C = 0)
    (hexact : LinearMap.ker B.vecMulLinear ≤ LinearMap.range A.vecMulLinear)
    (hleft : IsExactAtPrime q (F.symbolMatrix g₀ d A₀) (F.symbolMatrix d e A))
    (hright : IsExactAtPrime q (F.symbolMatrix e f B) (F.symbolMatrix f g C)) :
    IsExactAtPrime q (F.symbolMatrix d e A) (F.symbolMatrix e f B) := by
  intro v hv
  have hcomp : ∀ p, ∃ s ∉ q, ∃ u, u ᵥ* F.symbolMatrix d e A = s • F.componentPi e p v := by
    intro p
    obtain ⟨x, hx, hxv⟩ := F.exists_symbolPi (F.componentPi_mem e p v)
    have hxB : x ᵥ* B ∈ F.piecePi f (p - 1) := by
      rw [← F.symbolPi_eq_zero (hB.vecMul_mem hx), hB.symbolPi_vecMul hx, hxv,
        ← hB.componentPi_vecMul, hv, map_zero]
    obtain ⟨r, a, ha, haq, y, hy, hyB, hys⟩ := exists_cycle_symbolPi hB hC hBC hright hx hxB
    obtain ⟨w, hw⟩ := hexact (LinearMap.mem_ker.2 hyB : y ∈ LinearMap.ker B.vecMulLinear)
    rw [Matrix.vecMulLinear_apply] at hw
    obtain ⟨r', a', ha', haq', u, hu, huA⟩ :=
      exists_vecMul_eq_smul hA₀ hA h0 hleft (hw ▸ hy : w ᵥ* A ∈ F.piecePi e (r + p))
    refine ⟨F.symbol r' a' * F.symbol r a, fun hmem =>
      (‹q.IsPrime›.mem_or_mem hmem).elim haq' haq, F.symbolPi d (r' + (r + p)) u, ?_⟩
    rw [← hA.symbolPi_vecMul hu, huA, hw, F.symbolPi_smul ha' hy, hys, hxv, mul_smul]
  choose s hs u hu using hcomp
  obtain ⟨T, hT⟩ := F.exists_sum_componentPi e v
  classical
  refine ⟨∏ p ∈ T, s p, fun h => ?_, ∑ p ∈ T, (∏ l ∈ T.erase p, s l) • u p, ?_⟩
  · obtain ⟨p, -, hp⟩ := (‹q.IsPrime›.prod_mem_iff).1 h
    exact hs p hp
  · conv_rhs => rw [← hT, Finset.smul_sum]
    rw [Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Matrix.smul_vecMul, hu p, ← mul_smul, Finset.prod_erase_mul T s hp]

omit [q.IsPrime] in
/-- The homology of a filtered complex has no support where the symbols are exact. -/
theorem exists_notMem_smul_single_mem {m : ℕ} [Finite μ] {z : Fin m → ℤ}
    {Z : Matrix (Fin m) κ D} (hA : F.IsFilteredMatrix d e A) (hB : F.IsFilteredMatrix e f B)
    (hAB : A * B = 0) (hZ : F.IsSymbolBasis e (LinearMap.ker B.vecMulLinear) z Z)
    (h : IsExactAtPrime q (F.symbolMatrix d e A) (F.symbolMatrix e f B)) (j : Fin m) :
    ∃ s ∉ q, s • (Pi.single j 1 : Fin m → S) ∈ F.symbolSpan z
      ((LinearMap.range A.vecMulLinear).comap Z.vecMulLinear) := by
  classical
  set δ : Fin m → D := Pi.single j 1 with hδ
  have hδmem : δ ∈ F.piecePi z (z j) := F.mem_piecePi.2 fun i => by
    by_cases hij : i = j
    · subst hij
      simp [δ, F.one_mem]
    · simp [δ, hij]
  have hδsymb : F.symbolPi z (z j) δ = (Pi.single j 1 : Fin m → S) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [symbolPi, δ, F.symbol_one]
    · simp [symbolPi, δ, hij, F.symbol_zero]
  have hδZ : δ ᵥ* Z = Z j := Matrix.single_one_vecMul j Z
  have hzB : Z j ᵥ* B = 0 := hZ.row_mem j
  have hz : Z j ∈ F.piecePi e (z j) := hδZ ▸ hZ.filtered.vecMul_mem hδmem
  obtain ⟨r, a, ha, haq, u, hu, hau⟩ :=
    exists_smul_sub_mem_piecePi hA hB h hz (by rw [hzB]; exact zero_mem _)
  have hker : a • Z j - u ᵥ* A ∈ LinearMap.ker B.vecMulLinear := by
    simp [hzB, Matrix.vecMul_vecMul, hAB]
  obtain ⟨y, hy, hyZ⟩ := hZ.exists_vecMul_eq hau hker
  have hy0 := F.piecePi_mono z (show r + z j - 1 ≤ r + z j by omega) hy
  refine ⟨F.symbol r a, haq, ?_⟩
  have : F.symbolPi z (r + z j) (a • δ - y) = F.symbol r a • (Pi.single j 1 : Fin m → S) := by
    rw [F.symbolPi_sub (F.smul_mem_piecePi ha hδmem) hy0, (F.symbolPi_eq_zero hy0).2 hy,
      sub_zero, F.symbolPi_smul ha hδmem, hδsymb]
  refine this ▸ symbolPi_mem_symbolSpan ?_ (sub_mem (F.smul_mem_piecePi ha hδmem) hy0)
  refine ⟨u, ?_⟩
  simp only [Matrix.vecMulLinear_apply, Matrix.sub_vecMul, Matrix.smul_vecMul, hδZ, hyZ]
  abel

omit [q.IsPrime] in
/-- A prime containing the annihilator of the symbols of the homology is one at which the symbols
are not exact. -/
theorem not_isExactAtPrime_of_annihilator_le {m : ℕ} [Finite μ] [hq : q.IsPrime] {z : Fin m → ℤ}
    {Z : Matrix (Fin m) κ D} (hA : F.IsFilteredMatrix d e A) (hB : F.IsFilteredMatrix e f B)
    (hAB : A * B = 0) (hZ : F.IsSymbolBasis e (LinearMap.ker B.vecMulLinear) z Z)
    (hle : Module.annihilator S ((Fin m → S) ⧸ F.symbolSpan z
      ((LinearMap.range A.vecMulLinear).comap Z.vecMulLinear)) ≤ q) :
    ¬ IsExactAtPrime q (F.symbolMatrix d e A) (F.symbolMatrix e f B) := by
  classical
  intro h
  choose s hs hmem using fun j => exists_notMem_smul_single_mem hA hB hAB hZ h j
  have hprod : ∏ j, s j ∉ q := fun hp => by
    obtain ⟨j, -, hj⟩ := hq.prod_mem_iff.1 hp
    exact hs j hj
  refine hprod (hle (Module.mem_annihilator.2 fun x => ?_))
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ' v,
      Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_comm, ← Finset.prod_erase_mul Finset.univ s (Finset.mem_univ j), mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmem j))

/-- The weak inequality: the support of the symbols of a non-zero finitely presented module
contains a prime of height at most `n`. -/
def HasHeightBound (F : SymbolRing D S) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℤ) (K : Submodule D (Fin m → D)), K ≠ ⊤ →
    ∃ q : Ideal S, q.IsPrime ∧
      Module.annihilator S ((Fin m → S) ⧸ F.symbolSpan d K) ≤ q ∧ q.height ≤ n

/-- Under the weak inequality a filtered complex is exact where its symbols are exact at all
primes of small height. -/
theorem ker_le_range_of_forall_isExactAtPrime [IsNoetherianRing S] [Finite μ] {n : ℕ}
    (weak : F.HasHeightBound n) (hA : F.IsFilteredMatrix d e A) (hB : F.IsFilteredMatrix e f B)
    (hAB : A * B = 0)
    (h : ∀ q : Ideal S, q.IsPrime → q.height ≤ n →
      IsExactAtPrime q (F.symbolMatrix d e A) (F.symbolMatrix e f B)) :
    LinearMap.ker B.vecMulLinear ≤ LinearMap.range A.vecMulLinear := by
  by_contra hne
  obtain ⟨m, z, Z, hZ⟩ := F.exists_isSymbolBasis e (LinearMap.ker B.vecMulLinear)
  obtain ⟨q, hq, hle, hqn⟩ := weak m z
    ((LinearMap.range A.vecMulLinear).comap Z.vecMulLinear) fun htop => hne fun x hx => by
      rw [← hZ.range_vecMulLinear] at hx
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.mem_comap.1 (htop ▸ Submodule.mem_top)
  exact not_isExactAtPrime_of_annihilator_le hA hB hAB hZ hle (h q hq hqn)

end SymbolRing

end FilteredAlgebra
