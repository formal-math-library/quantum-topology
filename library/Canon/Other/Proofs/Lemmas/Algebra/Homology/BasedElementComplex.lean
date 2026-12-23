import Canon.Other.Proofs.Lemmas.Algebra.Homology.FreeComplexDual
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# Elementwise complexes with a basis

A differential between the free abelian groups on the index types of consecutive degrees gives an
elementwise complex of free groups, and a level of the basis that the differential does not raise
gives a filtration of it.
-/

noncomputable section

namespace Canon

namespace ElementComplex

variable {I : ℕ → Type} (δ : ∀ n, (I (n + 1) →₀ ℤ) →+ (I n →₀ ℤ))

/-- The differential of a based complex between any two degrees. -/
def basedD : ∀ i j, (I i →₀ ℤ) →+ (I j →₀ ℤ)
  | 0, _ => 0
  | i + 1, j => if h : j = i then h ▸ δ i else 0

theorem basedD_succ (n : ℕ) : basedD δ (n + 1) n = δ n := dif_pos rfl

theorem basedD_eq_zero : ∀ i j, j + 1 ≠ i → basedD δ i j = 0
  | 0, _, _ => rfl
  | i + 1, _, h => dif_neg fun e => h (by rw [e])

/-- The complex of the free groups on index types with a given differential. -/
abbrev ofBasis (hδ : ∀ n x, δ n (δ (n + 1) x) = 0) : ElementComplex where
  X n := I n →₀ ℤ
  d := basedD δ
  shape := basedD_eq_zero δ
  d_d i j k x := by
    by_cases hij : j + 1 = i
    · subst hij
      by_cases hjk : k + 1 = j
      · subst hjk
        rw [basedD_succ, basedD_succ, hδ]
      · rw [basedD_eq_zero δ _ _ hjk, AddMonoidHom.zero_apply]
    · rw [basedD_eq_zero δ _ _ hij, AddMonoidHom.zero_apply, map_zero]

variable {δ} {hδ : ∀ n x, δ n (δ (n + 1) x) = 0}

theorem ofBasis_d (n : ℕ) (x : I (n + 1) →₀ ℤ) : (ofBasis δ hδ).d (n + 1) n x = δ n x :=
  DFunLike.congr_fun (basedD_succ δ n) x

theorem isCycle_ofBasis_succ {n : ℕ} {x : I (n + 1) →₀ ℤ} :
    (ofBasis δ hδ).IsCycle (n := n + 1) x ↔ δ n x = 0 := by
  refine ⟨fun h => (ofBasis_d n x).symm.trans (h n), fun h j => ?_⟩
  rcases eq_or_ne j n with rfl | hj
  · exact (ofBasis_d (hδ := hδ) j x).trans h
  · exact DFunLike.congr_fun (basedD_eq_zero δ (n + 1) j (by omega)) x

/-- The basis vectors are free generators. -/
theorem isFreeOn_single (ι : Type) : IsFreeOn fun i : ι => (Finsupp.single i 1 : ι →₀ ℤ) :=
  ⟨fun v => ⟨Finsupp.liftAddHom fun i => zmultiplesHom _ (v i), fun i => by simp⟩,
    fun h => Finsupp.addHom_ext fun i c => by
      rw [← Finsupp.smul_single_one i c, map_zsmul, map_zsmul, h i]⟩

theorem isFree_ofBasis : IsFree (ofBasis δ hδ) :=
  fun n => ⟨I n, _, isFreeOn_single (I n)⟩

/-- The homomorphism with given values on the basis vectors. -/
def ofValues {ι M : Type} [AddCommGroup M] (v : ι → M) : (ι →₀ ℤ) →+ M :=
  Finsupp.liftAddHom fun i => zmultiplesHom M (v i)

theorem ofValues_single {ι M : Type} [AddCommGroup M] (v : ι → M) (i : ι) (c : ℤ) :
    ofValues v (Finsupp.single i c) = c • v i := by
  simp [ofValues]

/-- The combinations of the basis vectors with a given property. -/
def supportedOn {ι : Type} (P : ι → Prop) : AddSubgroup (ι →₀ ℤ) where
  carrier := {x | ∀ z, ¬ P z → x z = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy z hz := by simp [hx z hz, hy z hz]
  neg_mem' hx z hz := by simp [hx z hz]

theorem mem_supportedOn {ι : Type} {P : ι → Prop} {x : ι →₀ ℤ} :
    x ∈ supportedOn P ↔ ∀ z, ¬ P z → x z = 0 := Iff.rfl

theorem single_mem_supportedOn {ι : Type} {P : ι → Prop} {z : ι} (h : P z) (c : ℤ) :
    Finsupp.single z c ∈ supportedOn P := fun w hw => by
  classical
  rw [Finsupp.single_apply, if_neg]
  rintro rfl
  exact hw h

/-- A homomorphism sends the combinations of some basis vectors into a subgroup if it does so on
these vectors. -/
theorem map_mem_of_mem_supportedOn {ι : Type} {P : ι → Prop} {M : Type} [AddCommGroup M]
    (f : (ι →₀ ℤ) →+ M) {H : AddSubgroup M} (h : ∀ z, P z → f (Finsupp.single z 1) ∈ H)
    {x : ι →₀ ℤ} (hx : x ∈ supportedOn P) : f x ∈ H := by
  rw [← x.sum_single, map_finsuppSum]
  refine sum_mem fun z hz => ?_
  show f (Finsupp.single z (x z)) ∈ H
  rw [← Finsupp.smul_single_one z (x z), map_zsmul]
  refine zsmul_mem (h z (not_not.1 fun hn => ?_)) _
  exact Finsupp.mem_support_iff.1 hz (hx z hn)

/-- Homomorphisms that agree on some basis vectors agree on their combinations. -/
theorem eq_of_mem_supportedOn {ι : Type} {P : ι → Prop} {M : Type} [AddCommGroup M]
    {f g : (ι →₀ ℤ) →+ M} (h : ∀ z, P z → f (Finsupp.single z 1) = g (Finsupp.single z 1))
    {x : ι →₀ ℤ} (hx : x ∈ supportedOn P) : f x = g x :=
  sub_eq_zero.1 (map_mem_of_mem_supportedOn (f - g) (H := ⊥) (fun z hz => by simp [h z hz]) hx)

/-- The combinations of the basis vectors of level less than `r`. -/
def levelGroup {ι : Type} (lev : ι → ℕ) (r : ℕ) : AddSubgroup (ι →₀ ℤ) :=
  supportedOn fun z => lev z < r

theorem mem_levelGroup {ι : Type} {lev : ι → ℕ} {r : ℕ} {x : ι →₀ ℤ} :
    x ∈ levelGroup lev r ↔ ∀ z, r ≤ lev z → x z = 0 := by
  simp only [levelGroup, mem_supportedOn, not_lt]

open scoped Classical in
/-- The filtration by the degree. -/
def degreeFiltration (C : ElementComplex) : Filtration C where
  F r n := if n < r then ⊤ else ⊥
  F_zero n := if_neg (Nat.not_lt_zero n)
  mono r n := by
    by_cases h : n < r
    · simp [h, show n < r + 1 by omega]
    · simp [h]
  d_mem r i j x hx := by
    by_cases h : j < r
    · simp [h]
    · rw [if_neg h, AddSubgroup.mem_bot]
      rcases eq_or_ne (j + 1) i with rfl | hij
      · rw [if_neg (by omega), AddSubgroup.mem_bot] at hx
        rw [hx, map_zero]
      · rw [C.shape i j hij, AddMonoidHom.zero_apply]
  exhaustive n x := ⟨n + 1, by simp⟩

/-- The filtration by a level of the basis that the differential does not raise. -/
def levelFiltration (lev : ∀ n, I n → ℕ)
    (hlev : ∀ n z, δ n (Finsupp.single z 1) ∈ levelGroup (lev n) (lev (n + 1) z + 1)) :
    Filtration (ofBasis δ hδ) where
  F r n := levelGroup (lev n) r
  F_zero n := (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
    Finsupp.ext fun z => mem_levelGroup.1 hx z (Nat.zero_le _)
  mono r n x hx := mem_levelGroup.2 fun z hz => mem_levelGroup.1 hx z (by omega)
  d_mem r i j x hx := by
    rcases eq_or_ne (j + 1) i with rfl | h
    · rw [show (ofBasis δ hδ).d (j + 1) j = δ j from basedD_succ δ j]
      exact map_mem_of_mem_supportedOn (P := fun z => lev (j + 1) z < r) (δ j)
        (H := levelGroup (lev j) r) (fun z hz => mem_levelGroup.2 fun w hw =>
          mem_levelGroup.1 (hlev j z) w (by omega)) hx
    · rw [show (ofBasis δ hδ).d i j = 0 from basedD_eq_zero δ i j h]
      exact zero_mem _
  exhaustive n x := ⟨x.support.sup (lev n) + 1, mem_levelGroup.2 fun z hz =>
    Finsupp.notMem_support_iff.1 fun h => by
    have := Finset.le_sup (f := lev n) h
    omega⟩

end ElementComplex

end Canon

end
