import Canon.Cluster.CoordinateSeed.Mutation
import Canon.Lemmas.Cluster.GreenRun
import Canon.Lemmas.QuantumGroup.ClusterRealisation.MutationFactor
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Data.Rat.Floor

/-!
# One mutation of quantum coordinates in the completion

Coordinates whose images are the conjugates `P e (C i) P⁻¹` of monomials, where the form on the
exponents `C i` is twice the exchange function, keep this shape under a mutation at a vertex `k`
of positive degree: the exponents make the green tropical mutation `Cluster.GreenRun.step` for
the negative of the form of the torus, and `P` gains the quantum dilogarithm of `e (C k)` on the
right.

## Main results

* `form_greenStep`: the form on the new exponents is twice the mutated exchange function.
* `isImage_mutateCoordinates`: the images of the mutated coordinates.
* `exists_algHom_isImage`: a homomorphism into the completion is lifted to the division ring.
-/

open Skein FractionImage Cluster

namespace QuasiRFactorisation

variable {I Λ : Type*} [DecidableEq I] [AddCommGroup Λ]

variable {ω : Λ →+ Λ →+ ℤ} {ε : I → I → ℚ} {C : I → Λ}

omit [DecidableEq I] in
/-- An exchange function that is a form on exponents is skew-symmetric. -/
theorem exchange_antisymm (hω : ∀ a b, ω b a = -ω a b)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i) (i j : I) : ε j i = -ε i j := by
  have h := hC j i
  rw [hω (C i) (C j), Int.cast_neg, hC i j] at h
  linarith

/-- The green mutation of the exponents, in terms of the exchange function. -/
theorem greenStep_of_ne (hω : ∀ a b, ω b a = -ω a b)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i) {i k : I} (hi : i ≠ k) {e : ℤ}
    (he : ε k i = e) : GreenRun.step (-ω) C k i = C i + max e 0 • C k := by
  have h : ω (C i) (C k) = 2 * e := by
    have h' := hC i k
    rw [he] at h'
    exact_mod_cast h'
  rw [GreenRun.step_of_ne _ _ hi, GreenRun.arrows, AddMonoidHom.neg_apply,
    AddMonoidHom.neg_apply, hω (C i) (C k), neg_neg, h]
  congr 2
  omega

/-- The form on the mutated exponents is twice the mutated exchange function. -/
theorem form_greenStep (hω : ∀ a b, ω b a = -ω a b)
    (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i) {k : I} (hk : ∀ i, ∃ e : ℤ, ε k i = e)
    (i j : I) :
    (ω (GreenRun.step (-ω) C k i) (GreenRun.step (-ω) C k j) : ℚ) =
      2 * CoordinateSeed.mutateExchange ε k j i := by
  have hkk : ω (C k) (C k) = 0 := by
    have := hω (C k) (C k)
    omega
  obtain ⟨a, ha⟩ := hk i
  obtain ⟨b, hb⟩ := hk j
  have hjk : ε j k = -(b : ℚ) := by rw [exchange_antisymm hω hC k j, hb]
  unfold CoordinateSeed.mutateExchange
  by_cases hi : i = k <;> by_cases hj : j = k
  · have h := hC k k
    rw [hkk, Int.cast_zero] at h
    rw [hi, hj, GreenRun.step_self, if_pos (Or.inl rfl)]
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg, hkk, Int.cast_zero]
    linarith
  · rw [hi, GreenRun.step_self, greenStep_of_ne hω hC hj hb, if_pos (Or.inr rfl)]
    simp [hkk, hC]
  · rw [hj, GreenRun.step_self, greenStep_of_ne hω hC hi ha, if_pos (Or.inl rfl)]
    simp [hkk, hC]
  rw [greenStep_of_ne hω hC hi ha, greenStep_of_ne hω hC hj hb, if_neg (by tauto)]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hkk,
    smul_eq_mul, Int.cast_add, Int.cast_mul, hC, Int.cast_max, Int.cast_zero, ha, hjk]
  rcases le_total (a : ℚ) 0 with h1 | h1 <;> rcases le_total (b : ℚ) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, abs_neg, abs_of_nonpos, abs_of_nonneg] <;>
    split_ifs with h <;> nlinarith

/-- Integrality in the rows of the vertices of a set is kept by a mutation in the set. -/
theorem mutateExchange_integral_row (S : Set I) (hS : ∀ k ∈ S, ∀ i, ∃ e : ℤ, ε k i = e)
    {k : I} (hk : k ∈ S) {l : I} (hl : l ∈ S) (i : I) :
    ∃ e : ℤ, CoordinateSeed.mutateExchange ε k l i = e := by
  obtain ⟨a, ha⟩ := hS k hk i
  obtain ⟨b, hb⟩ := hS l hl k
  obtain ⟨c, hc⟩ := hS l hl i
  unfold CoordinateSeed.mutateExchange
  split_ifs
  · exact ⟨-c, by simp [hc]⟩
  · exact ⟨c + |b| * a, by simp [ha, hb, hc]⟩
  · exact ⟨c, hc⟩

variable {k : Type*} [Field k] {t : kˣ} [UniqueSums Λ] {φ : Λ →+ ℤ} {D : Type*} [DivisionRing D]
  [Algebra k D] {ι : QuantumTorus k t ω →ₐ[k] D}

/-- **One mutation.** Coordinates with the images `P e (C i) P⁻¹` are mutated at `v` into
coordinates with the images `(P Ψ) e (C' i) (P Ψ)⁻¹`, with `Ψ` the dilogarithm of `e (C v)`. -/
theorem isImage_mutateCoordinates (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {v : I}
    (hv : ∀ i, ∃ e : ℤ, ε v i = e) (hC : ∀ i j, (ω (C i) (C j) : ℚ) = 2 * ε j i)
    (hpos : 0 < φ (C v)) {X : I → D} (P W : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hW : ↑W = hahnDilog t ω φ (C v))
    (hX : ∀ i, IsImage ι (torusToHahn t ω φ) (X i) (P * hahnMono t ω φ (C i) * ↑P⁻¹)) (i : I) :
    IsImage ι (torusToHahn t ω φ)
      (if i = v then (X v)⁻¹
        else X i * IsQuantumXVariety.mutationFactor (algebraMap k D ((t ^ 2 : kˣ) : k)) (X v)
          ⌊ε v i⌋)
      ((P * W).val * hahnMono t ω φ (GreenRun.step (-ω) C v i) * (P * W)⁻¹.val) := by
  obtain ⟨e, he⟩ := hv i
  have hvi : ω (C v) (C i) = -(2 * e) := by
    have h := hC i v
    rw [he] at h
    have h2 : ω (C i) (C v) = 2 * e := by exact_mod_cast h
    rw [hω (C i) (C v), h2]
  by_cases hi : i = v
  · subst hi
    rw [if_pos rfl, GreenRun.step_self]
    have hcc : ω (C i) (C i) = 0 := by
      have := hω (C i) (C i)
      omega
    have hcomm : W.val * hahnMono t ω φ (-C i) = hahnMono t ω φ (-C i) * W.val := by
      have h := hahnDilog_mul_hahnMono_nonneg (m := 0) hω hq hpos (a := -C i)
        (by rw [map_neg, hcc]; simp)
      simpa [hW] using h
    have hone : hahnMono t ω φ (C i) * hahnMono t ω φ (-C i) = 1 := by
      rw [hahnMono_mul, map_neg, hcc, neg_zero, zpow_zero, Units.val_one, one_smul, add_neg_cancel,
        hahnMono, map_zero, QuantumTorus.e_zero, HahnSeries.single_zero_one]
    have hg : (P.val * hahnMono t ω φ (C i) * ↑P⁻¹) *
        (P.val * hahnMono t ω φ (-C i) * ↑P⁻¹) = 1 := by
      rw [conj_mul_conj, hone, mul_one, Units.mul_inv]
    have hne : P.val * hahnMono t ω φ (C i) * ↑P⁻¹ ≠ 0 :=
      ((P.isUnit.mul (isUnit_hahnMono _)).mul P⁻¹.isUnit).ne_zero
    have S := isSetting_torusToHahn φ hι
    have h := (hX i).inv S ((hX i).ne_zero S hne) hg
    convert h using 1
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc P.val, hcomm]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [if_neg hi, greenStep_of_ne hω hC hi he, he, Int.floor_intCast]
  exact isImage_mul_mutationFactor hι hω hq hpos hvi P W hW (hX i) (hX v)

/-- A homomorphism `f` of a quantum torus of finite rank into the completion is lifted to the
division ring as soon as its values at the monomials of a basis of the lattice are images. -/
theorem exists_algHom_isImage (hι : Function.Injective ι) {J : Type*} [Finite J] [DecidableEq J]
    {s : kˣ} {η : (J → ℤ) →+ (J → ℤ) →+ ℤ}
    (f : QuantumTorus k s η →ₐ[k] HahnSeries ℤ (QuantumTorus k t ω)) (y : J → D)
    (h : ∀ a, IsImage ι (torusToHahn t ω φ) (y a) (f (QuantumTorus.e s η (Pi.single a 1)))) :
    ∃ g : QuantumTorus k s η →ₐ[k] D, (∀ a, g (QuantumTorus.e s η (Pi.single a 1)) = y a) ∧
      ∀ x, IsImage ι (torusToHahn t ω φ) (g x) (f x) := by
  have S := isSetting_torusToHahn φ hι
  have hzero : IsImage ι (torusToHahn t ω φ) (0 : D) 0 := by
    simpa using isImage_apply (ι := ι) (j := torusToHahn t ω φ) 0
  have hone : IsImage ι (torusToHahn t ω φ) (1 : D) 1 := by
    simpa using isImage_apply (ι := ι) (j := torusToHahn t ω φ) 1
  let A : AddSubgroup (J → ℤ) :=
    { carrier := {a | ∃ z, IsImage ι (torusToHahn t ω φ) z (f (QuantumTorus.e s η a))}
      zero_mem' := ⟨1, by rw [QuantumTorus.e_zero, map_one]; exact hone⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨z, hz⟩ := ha
        obtain ⟨w, hw⟩ := hb
        refine ⟨((s ^ (-η a b) : kˣ) : k) • (z * w), ?_⟩
        have h2 := (IsImage.mul S hz hw).smul ((s ^ (-η a b) : kˣ) : k)
        rwa [← map_mul f, ← map_smul f, QuantumTorus.e_mul_e, smul_smul, ← Units.val_mul,
          ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at h2
      neg_mem' := fun {a} ha => by
        obtain ⟨z, hz⟩ := ha
        have hr : f (QuantumTorus.e s η a) *
            ((s ^ η a a : kˣ) : k) • f (QuantumTorus.e s η (-a)) = 1 := by
          rw [mul_smul_comm, ← map_mul, ← map_smul, QuantumTorus.e_mul_e_neg, smul_smul,
            ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul,
            map_one]
        have hne : z ≠ 0 := hz.ne_zero S (left_ne_zero_of_mul_eq_one hr)
        have h2 := (hz.inv S hne hr).smul ((s ^ (-η a a) : kˣ) : k)
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul] at h2
        exact ⟨_, h2⟩ }
  have hA : ∀ a, a ∈ A := by
    intro a
    cases nonempty_fintype J
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (a i) : J → ℤ) = a i • Pi.single i 1 := by
      ext l
      simp [Pi.single_apply]
    rw [this]
    exact zsmul_mem (show Pi.single i 1 ∈ A from ⟨y i, h i⟩) _
  have hall : ∀ x, ∃ z, IsImage ι (torusToHahn t ω φ) z (f x) := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range (QuantumTorus.e s η)) := by
      rw [QuantumTorus.span_e]
      trivial
    induction hx using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hA a
    | zero => exact ⟨0, by rw [map_zero]; exact hzero⟩
    | add v w _ _ hv hw =>
      obtain ⟨z, hz⟩ := hv
      obtain ⟨z', hz'⟩ := hw
      exact ⟨z + z', by rw [map_add]; exact hz.add S hz'⟩
    | smul r v _ hv =>
      obtain ⟨z, hz⟩ := hv
      exact ⟨r • z, by rw [map_smul]; exact hz.smul r⟩
  choose g hg using hall
  refine ⟨AlgHom.ofLinearMap
    { toFun := g
      map_add' := fun x w => (hg (x + w)).eq_of_eq S (by rw [map_add]; exact (hg x).add S (hg w))
      map_smul' := fun r x => (hg (r • x)).eq_of_eq S (by rw [map_smul]; exact (hg x).smul r) }
    ((hg 1).eq_of_eq S (by rw [map_one]; exact hone))
    (fun x w => (hg (x * w)).eq_of_eq S (by rw [map_mul]; exact (hg x).mul S (hg w))),
    fun a => (hg _).eq_of_eq S (h a), hg⟩

end QuasiRFactorisation
