/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLeading
import Canon.Lemmas.OblomkovRozansky.WeightedCechFibration

/-!
# Exact columns from a leading differential

In a map of double complexes suppose the differential of the target splits as `d₀ + d₁` for a
grading of the module, `d₀` raising the degree by one and `d₁` keeping it.  Adding to the degree
the number of indices of the second part grades each column, and there `d₀` and the restrictions
between the second indices form the leading differential, with the rest keeping the degree.  So
the columns are exact as soon as the homology of the leading differential on each is the image of
the map, in one degree and injectively (`hasExactColumns_of_leading`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `LocalizedCech.WeightedModule.LevelSplit`: the splitting.
* `LocalizedCech.WeightedModule.LevelSplit.leadingOn`: the leading differential of a column.

## Main results

* `LocalizedCech.WeightedModule.hasExactColumns_of_leading`.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*}

section Monoid

variable [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ)

/-- A finite grading of a module with weights and a part of the differential of degree one, the
rest having degree zero. -/
structure LevelSplit where
  /-- The bound of the degrees. -/
  top : ℕ
  /-- The projections. -/
  π : ℤ → Module.End (MvPolynomial ι ℂ) M.carrier
  /-- The part of degree one. -/
  d₀ : Module.End (MvPolynomial ι ℂ) M.carrier
  π_self : ∀ q, π q * π q = π q
  π_of_ne : ∀ {p q}, p ≠ q → π p * π q = 0
  π_eq_zero : ∀ {q}, q < 0 ∨ (top : ℤ) ≤ q → π q = 0
  sum_π : ∑ q ∈ Finset.Ico (0 : ℤ) top, π q = 1
  π_d₀ : ∀ q, π (q + 1) * d₀ = d₀ * π q
  π_rest : ∀ q, π q * (M.differential - d₀) = (M.differential - d₀) * π q
  π_action : ∀ q s m, π q (M.action s m) = M.action s (π q m)
  d₀_action : ∀ s m, d₀ (M.action s m) = (δ s : ℂ) • M.action s (d₀ m)

variable {M} (L : M.LevelSplit) (B : Finset ι)

/-- The degree of a cochain, counting the indices of `B`. -/
def LevelSplit.columnπ (q : ℤ) : Module.End ℂ M.Cochain :=
  LinearMap.pi fun J =>
    (localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J
      (L.π (q - (J ∩ B).card))).restrictScalars ℂ ∘ₗ LinearMap.proj J

theorem LevelSplit.columnπ_apply (q : ℤ) (x : M.Cochain) (J : Finset ι) :
    L.columnπ B q x J =
      localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J (L.π (q - (J ∩ B).card)) (x J) :=
  rfl

theorem LevelSplit.columnπ_self (q : ℤ) (x : M.Cochain) :
    L.columnπ B q (L.columnπ B q x) = L.columnπ B q x := funext fun J => by
  simp only [columnπ_apply, ← Module.End.mul_apply, ← localEnd_mul, L.π_self]

theorem LevelSplit.columnπ_of_ne {p q : ℤ} (h : p ≠ q) (x : M.Cochain) :
    L.columnπ B p (L.columnπ B q x) = 0 := funext fun J => by
  simp only [columnπ_apply, ← Module.End.mul_apply, ← localEnd_mul,
    L.π_of_ne (show p - ((J ∩ B).card : ℤ) ≠ q - (J ∩ B).card by omega), map_zero,
    LinearMap.zero_apply]
  rfl

theorem LevelSplit.columnπ_eq_zero {q : ℤ} (h : q < 0 ∨ (L.top : ℤ) + B.card ≤ q) (x : M.Cochain) :
    L.columnπ B q x = 0 := funext fun J => by
  have hK : (J ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  rw [columnπ_apply, L.π_eq_zero (h.imp (fun h => by omega) fun h => by omega), map_zero]
  rfl

theorem LevelSplit.sum_columnπ (x : M.Cochain) :
    ∑ q ∈ Finset.Ico (0 : ℤ) (L.top + B.card), L.columnπ B q x = x := funext fun J => by
  have hK : (J ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  simp only [Finset.sum_apply, columnπ_apply, ← LinearMap.sum_apply, ← map_sum]
  rw [← Finset.sum_subset (s₁ := Finset.Ico ((J ∩ B).card : ℤ) (L.top + (J ∩ B).card))
    (fun q hq => by simp only [Finset.mem_Ico] at hq ⊢; omega)
    (fun q _ hq => L.π_eq_zero (by simp only [Finset.mem_Ico] at hq; omega)),
    show ∑ q ∈ Finset.Ico ((J ∩ B).card : ℤ) (L.top + (J ∩ B).card), L.π (q - (J ∩ B).card) =
      ∑ q ∈ Finset.Ico (0 : ℤ) L.top, L.π q from Finset.sum_bij' (fun q _ => q - (J ∩ B).card)
        (fun q _ => q + (J ∩ B).card) (fun q hq => by simp only [Finset.mem_Ico] at hq ⊢; omega)
        (fun q hq => by simp only [Finset.mem_Ico] at hq ⊢; omega) (fun q _ => by omega)
        (fun q _ => by omega) (fun q _ => rfl),
    L.sum_π, localEnd_one]
  rfl

theorem LevelSplit.eq_zero_of_columnπ {x : M.Cochain} (h : ∀ q, L.columnπ B q x = 0) : x = 0 := by
  rw [← L.sum_columnπ B x]
  exact Finset.sum_eq_zero fun q _ => h q

/-- The projections keep the weights and the support. -/
theorem LevelSplit.columnπ_mem {W : Set (Finset ι)} {c : Γ →* ℂˣ} {x : M.Cochain} (q : ℤ)
    (hx : x ∈ M.supported W c) : L.columnπ B q x ∈ M.supported W c := by
  refine ⟨fun J hJ => by rw [columnπ_apply, hx.1 J hJ, map_zero], fun J => ?_⟩
  obtain ⟨n, m, hm, hn⟩ := hx.2 J
  refine ⟨n, L.π (q - (J ∩ B).card) m, fun s => ?_, ?_⟩
  · rw [← L.π_action, M.mem_weightSpace.1 hm s, LinearMap.map_smul_of_tower]
    rfl
  · rw [columnπ_apply, ← map_smul, hn, localEnd_apply]

variable (C : Set (Finset ι))

/-- The leading differential of a family of sets: `d₀` and the restrictions between the indices
of `B`. -/
def LevelSplit.leadingOn : Module.End ℂ M.Cochain :=
  M.projOn C * LinearMap.pi fun J =>
    (((-1 : MvPolynomial ι ℂ) ^ J.card) •
        localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J L.d₀).restrictScalars ℂ ∘ₗ
      LinearMap.proj J +
    ∑ b ∈ J ∩ B, ((sign b J : MvPolynomial ι ℂ) •
        restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase b) J).restrictScalars ℂ ∘ₗ
      LinearMap.proj (J.erase b)

theorem LevelSplit.leadingOn_apply_of_mem {x : M.Cochain} {J : Finset ι} (hJ : J ∈ C) :
    L.leadingOn B C x J = (-1 : MvPolynomial ι ℂ) ^ J.card •
        localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J L.d₀ (x J) +
      ∑ b ∈ J ∩ B, (sign b J : MvPolynomial ι ℂ) •
        restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase b) J (x (J.erase b)) := by
  refine (proj_apply_of_mem hJ).trans ?_
  simp [LinearMap.sum_apply]

theorem LevelSplit.leadingOn_apply_of_notMem {x : M.Cochain} {J : Finset ι} (hJ : J ∉ C) :
    L.leadingOn B C x J = 0 :=
  proj_apply_of_notMem hJ

/-- The leading differential raises the degree by one. -/
theorem LevelSplit.columnπ_leadingOn (q : ℤ) (x : M.Cochain) :
    L.columnπ B (q + 1) (L.leadingOn B C x) = L.leadingOn B C (L.columnπ B q x) := by
  funext J
  rw [columnπ_apply]
  by_cases hJ : J ∈ C
  swap
  · rw [L.leadingOn_apply_of_notMem B C hJ, L.leadingOn_apply_of_notMem B C hJ, map_zero]
  rw [L.leadingOn_apply_of_mem B C hJ, L.leadingOn_apply_of_mem B C hJ, map_add, map_smul, map_sum,
    columnπ_apply]
  congr 1
  · rw [← Module.End.mul_apply, ← localEnd_mul, add_sub_right_comm, L.π_d₀, localEnd_mul,
      Module.End.mul_apply]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_smul, localEnd_restrict _ _ (J.erase_subset b), columnπ_apply]
    congr 4
    rw [Finset.erase_inter, Finset.card_erase_of_mem hb, Nat.cast_sub (Finset.card_pos.2 ⟨b, hb⟩)]
    push_cast
    ring_nf

variable {C}

/-- The rest of the differential of a column keeps the degree. -/
theorem LevelSplit.differentialOn_sub_leadingOn {x : M.Cochain}
    (hC : ∀ J ∈ C, ∀ i ∈ J, i ∉ B → J.erase i ∉ C) (hx : ∀ J ∉ C, x J = 0) {J : Finset ι}
    (hJ : J ∈ C) :
    M.differentialOn C x J - L.leadingOn B C x J = (-1 : MvPolynomial ι ℂ) ^ J.card •
      localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J (M.differential - L.d₀) (x J) := by
  rw [differentialOn_apply_of_mem M hJ, L.leadingOn_apply_of_mem B C hJ,
    LocalizedCech.differential_apply, map_sub, LinearMap.sub_apply, smul_sub,
    ← Finset.sum_subset (Finset.inter_subset_left (s₂ := B)) fun i hi hi' => ?_]
  · abel
  · rw [hx _ (hC J hJ i hi fun hB => hi' (Finset.mem_inter.2 ⟨hi, hB⟩)), map_zero, smul_zero]

/-- The component in degree `q + 1` of the differential of a column. -/
theorem LevelSplit.columnπ_differentialOn (hC : ∀ J ∈ C, ∀ i ∈ J, i ∉ B → J.erase i ∉ C) (q : ℤ)
    {x : M.Cochain} (hx : ∀ J ∉ C, x J = 0) :
    L.columnπ B (q + 1) (M.differentialOn C x) = L.leadingOn B C (L.columnπ B q x) +
      (M.differentialOn C (L.columnπ B (q + 1) x) -
        L.leadingOn B C (L.columnπ B (q + 1) x)) := by
  rw [← L.columnπ_leadingOn B C q x, ← sub_eq_iff_eq_add', ← map_sub]
  funext J
  rw [columnπ_apply, Pi.sub_apply, Pi.sub_apply]
  by_cases hJ : J ∈ C
  swap
  · rw [differentialOn_apply_of_notMem M hJ, differentialOn_apply_of_notMem M hJ,
      L.leadingOn_apply_of_notMem B C hJ, L.leadingOn_apply_of_notMem B C hJ, sub_self, map_zero]
  rw [L.differentialOn_sub_leadingOn B hC hx hJ, L.differentialOn_sub_leadingOn B hC
      (fun K hK => by rw [columnπ_apply, hx K hK, map_zero]) hJ, map_smul, columnπ_apply,
    ← Module.End.mul_apply, ← localEnd_mul, L.π_rest, localEnd_mul, Module.End.mul_apply]

/-- The module with the leading part as its differential. -/
abbrev LevelSplit.leadingModule : WeightedModule χ δ :=
  M.withDifferential L.d₀ L.d₀_action

/-- On cochains of a family closed downwards in the indices outside `B` the leading differential
is that of the module with the leading part as differential. -/
theorem LevelSplit.leadingOn_eq {x : M.Cochain}
    (hC : ∀ J ∈ C, ∀ i ∈ J, i ∉ B → J.erase i ∉ C) (hx : ∀ J ∉ C, x J = 0) :
    L.leadingOn B C x = L.leadingModule.differentialOn C x := by
  funext J
  by_cases hJ : J ∈ C
  swap
  · rw [L.leadingOn_apply_of_notMem B C hJ]
    exact (differentialOn_apply_of_notMem L.leadingModule hJ).symm
  rw [L.leadingOn_apply_of_mem B C hJ]
  refine Eq.trans ?_ (differentialOn_apply_of_mem L.leadingModule hJ).symm
  rw [LocalizedCech.differential_apply,
    ← Finset.sum_subset (Finset.inter_subset_left (s₁ := J) (s₂ := B))
      (f := fun i => (sign i J : MvPolynomial ι ℂ) •
        restrict (fun i => (X i : MvPolynomial ι ℂ)) L.leadingModule.toLocal (J.erase i) J
          (x (J.erase i))) fun i hi hi' => ?_]
  · rw [hx _ (hC J hJ i hi fun hB => hi' (Finset.mem_inter.2 ⟨hi, hB⟩)), map_zero, smul_zero]

end Monoid

section Columns

variable [CommGroup Γ] [Fintype ι] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {M : WeightedModule χ δ}
  {ι₁ : Type} [LinearOrder ι₁] [Fintype ι₁] {Γ₁ : Type*} [CommGroup Γ₁]
  {χ₁ : ι₁ → Γ₁ →* ℂˣ} {δ₁ : Γ₁ →* ℂˣ} {Q : WeightedModule χ₁ δ₁}
  {f : Q.Cochain →ₗ[ℂ] M.Cochain} {e : ι₁ ↪o ι} {B : Finset ι}
  {θ : (Γ₁ →* ℂˣ) → Γ →* ℂˣ}

omit [Fintype ι] in
theorem erase_notMem_column {A : Finset ι₁} {J : Finset ι} (hJ : J ∈ column e B A) {i : ι}
    (hi : i ∈ J) (hB : i ∉ B) : J.erase i ∉ column e B A := fun h => by
  have hI : i ∈ univ.map e.toEmbedding := (Finset.mem_union.1 (hJ.1.1 hi)).resolve_right hB
  have h₁ := h.2
  rw [← hJ.2] at h₁
  have := h₁.symm ▸ Finset.mem_inter.2 ⟨hi, hI⟩
  exact (Finset.mem_erase.1 (Finset.mem_inter.1 this).1).1 rfl

omit [Fintype ι] in
/-- The map is supported on the sets meeting both parts. -/
theorem IsDoubleMap.map_eq_zero (h : IsDoubleMap f e B θ) {a : Q.Cochain}
    (ha : ∀ A ∉ cover univ, a A = 0) {J : Finset ι}
    (hJ : J ∉ doubleSets (univ.map e.toEmbedding) B) : f a J = 0 := by
  have hle : ⨆ b, Q.graded univ b ≤ LinearMap.ker ((LinearMap.proj J : _ →ₗ[ℂ] M.Local J) ∘ₗ f) :=
    iSup_le fun b x hx => LinearMap.mem_ker.2 ((h.map_mem b x hx).1 J hJ)
  exact LinearMap.mem_ker.1 (hle (Q.mem_iSup_graded ha))

omit [Fintype ι] in
/-- The map on the other weights of a set of base indices. -/
theorem IsDoubleMap.projOn_map_mem_other (h : IsDoubleMap f e B θ) {A : Finset ι₁}
    (hA : A ∈ cover univ) {b : Γ₁ →* ℂˣ} {x : Q.Cochain}
    (hx : x ∈ ⨆ (u) (_ : u ≠ b), Q.supported {A} u) {C : Set (Finset ι)} :
    M.projOn C (f x) ∈ ⨆ (u) (_ : u ≠ θ b), M.supported C u := by
  have hle : ⨆ (u) (_ : u ≠ b), Q.supported {A} u ≤
      (⨆ (u) (_ : u ≠ θ b), M.supported C u).comap (M.projOn C ∘ₗ f) :=
    iSup₂_le fun u hu x hx => le_iSup₂ (f := fun v (_ : v ≠ θ b) => M.supported C v) (θ u)
      (fun he => hu (h.injective he))
      (M.projOn_mem_supported (h.map_mem u x
        (supported_mono (Set.singleton_subset_iff.2 hA) hx)))
  exact hle hx

omit [Fintype ι] in
/-- The map commutes with the differentials of the columns. -/
theorem IsDoubleMap.column_comm (h : IsDoubleMap f e B θ) {A : Finset ι₁} (hA : A ∈ cover univ)
    {a : Q.Cochain} (ha : ∀ A' ∉ ({A} : Set (Finset ι₁)), a A' = 0) :
    M.projOn (column e B A) (f (Q.differentialOn {A} a)) =
      M.differentialOn (column e B A) (M.projOn (column e B A) (f a)) := by
  have ha' : ∀ A' ∉ cover univ, a A' = 0 := fun A' h' =>
    ha A' fun e' => h' (Set.mem_singleton_iff.1 e' ▸ hA)
  funext J
  by_cases hJ : J ∈ column e B A
  swap
  · rw [differentialOn_apply_of_notMem M hJ]
    exact proj_apply_of_notMem hJ
  rw [differentialOn_apply_of_mem M hJ, LinearMap.restrictScalars_apply, proj_apply_of_mem hJ,
    h.apply_eq_of_eq (x := Q.differentialOn {A} a) (y := Q.coverDifferential univ a) hJ.2
      (by rw [differentialOn_apply_of_mem Q (Set.mem_singleton A), coverDifferential_apply,
        proj_apply_of_mem hA]),
    h.comm a ha', differentialOn_apply_of_mem M hJ.1]
  refine differential_congr _ _ _ fun K hK => ?_
  by_cases hK' : K ∈ column e B A
  · exact (proj_apply_of_mem hK').symm
  rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem hK']
  obtain ⟨A', hA'⟩ := exists_column (e := e) K
  by_cases hAA : A' ∈ ({A} : Set (Finset ι₁))
  · rw [Set.mem_singleton_iff] at hAA
    subst hAA
    exact h.map_eq_zero ha' fun hKD => hK' ⟨hKD, hA'⟩
  · exact h.local' a K A' hA' (ha A' hAA)

omit [Fintype ι] in
theorem ordConnected_column (A : Finset ι₁) : (column e B A).OrdConnected :=
  ⟨fun _ hK _ hK' _ hJ => ⟨ordConnected_doubleSets.out hK.1 hK'.1 hJ, le_antisymm
    ((Finset.inter_subset_inter_right hJ.2).trans hK'.2.le)
    (hK.2.symm.le.trans (Finset.inter_subset_inter_right hJ.1))⟩⟩

/-- **Exact columns from the leading differential.**  The map has degree `k`; on each column the
leading homology of the weights is its image, and it meets no leading boundary. -/
theorem hasExactColumns_of_leading (h : IsDoubleMap f e B θ) (L : M.LevelSplit) {k : ℤ}
    {c : Γ₁ →* ℂˣ}
    (hdeg : ∀ A, ∀ a : Q.Cochain, L.columnπ B k (M.projOn (column e B A) (f a)) =
      M.projOn (column e B A) (f a))
    (hcycle : ∀ A ∈ cover (univ : Finset ι₁), ∀ (j : ℤ) (q : ℤ),
      ∀ z ∈ M.supported (column e B A) (θ c * δ ^ (j + 1)),
      L.columnπ B q z = z → L.leadingOn B (column e B A) z = 0 →
      ∃ b : Q.Cochain, (∀ A' ∉ ({A} : Set (Finset ι₁)), b A' = 0) ∧
        ∃ y : M.Cochain, (∀ J ∉ column e B A, y J = 0) ∧
          z = M.projOn (column e B A) (f b) + L.leadingOn B (column e B A) y)
    (hinj : ∀ A ∈ cover (univ : Finset ι₁), ∀ j : ℤ, ∀ a ∈ Q.supported {A} (c * δ₁ ^ j),
      ∀ y : M.Cochain, (∀ J ∉ column e B A, y J = 0) →
      M.projOn (column e B A) (f a) = L.leadingOn B (column e B A) y → a = 0)
    (hQ : Q.differential * Q.differential = 0) (hM : M.differential * M.differential = 0) :
    HasExactColumns f e B θ c := by
  intro A hA j a ha z hz hda haz
  set C := column e B A with hCdef
  have hCU : C ⊆ cover univ := (columnSets_subset _).trans doubleSets_subset_cover
  have hAU : ({A} : Set (Finset ι₁)) ⊆ cover univ := Set.singleton_subset_iff.2 hA
  have hCB : ∀ J ∈ C, ∀ i ∈ J, i ∉ B → J.erase i ∉ C := fun J hJ i hi hB =>
    erase_notMem_column hJ hi hB
  suffices H : ∀ (n : ℕ), ∀ a ∈ Q.supported {A} (c * δ₁ ^ j),
      ∀ z ∈ M.supported C (θ c * δ ^ (j + 1)), Q.differentialOn {A} a = 0 →
      M.projOn C (f a) = M.differentialOn C z → (∀ q : ℤ, (n : ℤ) ≤ q → L.columnπ B q z = 0) →
      ∃ a' : Q.Cochain, (∀ A' ∉ ({A} : Set (Finset ι₁)), a' A' = 0) ∧
        ∃ z' : M.Cochain, (∀ J ∉ C, z' J = 0) ∧ Q.differentialOn {A} a' = a ∧
          M.projOn C (f a') + M.differentialOn C z' = z from
    H (L.top + B.card) a ha z hz hda haz fun q hq => L.columnπ_eq_zero B (Or.inr (by omega)) z
  intro n
  induction n with
  | zero =>
    intro a ha z hz _ haz hq
    have hz0 : z = 0 := L.eq_zero_of_columnπ B fun q => by
      rcases lt_or_ge q 0 with h | h
      · exact L.columnπ_eq_zero B (Or.inl h) z
      · exact hq q (by omega)
    subst hz0
    have ha0 := hinj A hA j a ha 0 (fun _ _ => rfl) (by rw [haz, map_zero, map_zero])
    exact ⟨0, fun _ _ => rfl, 0, fun _ _ => rfl, by rw [map_zero, ha0], by simp⟩
  | succ n ih =>
    intro a ha z hz hda haz hq
    set zq := L.columnπ B n z with hzq
    have hzqmem : zq ∈ M.supported C (θ c * δ ^ (j + 1)) := L.columnπ_mem B n hz
    -- the top component is a leading cycle
    have htop : L.leadingOn B C zq = L.columnπ B ((n : ℤ) + 1) (M.projOn C (f a)) := by
      rw [haz, L.columnπ_differentialOn B hCB n hz.1,
        hq ((n : ℤ) + 1) (by push_cast; omega), map_zero,
        map_zero,
        sub_zero, add_zero]
    have hlead : L.leadingOn B C zq = 0 := by
      rw [htop, ← hdeg A a]
      by_cases hk : (n : ℤ) + 1 = k
      · subst hk
        rw [L.columnπ_self, hdeg A a]
        have ha0 := hinj A hA j a ha zq hzqmem.1 (by rw [htop, hdeg A a])
        rw [ha0, map_zero, map_zero]
      · exact L.columnπ_of_ne B hk _
    obtain ⟨b, hb, y, hy, hby⟩ := hcycle A hA j n zq hzqmem (L.columnπ_self B n z) hlead
    obtain ⟨b₁, hb₁, hb₂⟩ := exists_component hAU hb (c * δ₁ ^ (j + 1))
    obtain ⟨y₁, hy₁, hy₂⟩ := exists_component hCU hy (θ c * δ ^ (j + 1) * δ)
    have hfb₁ : M.projOn C (f b₁) ∈ M.supported C (θ c * δ ^ (j + 1)) :=
      M.projOn_mem_supported (h.map_mul_zpow c (j + 1) ▸
        h.map_mem _ b₁ (supported_mono hAU hb₁))
    have hly₁ : L.leadingOn B C y₁ ∈ M.supported C (θ c * δ ^ (j + 1)) := by
      rw [L.leadingOn_eq B hCB hy₁.1]
      exact L.leadingModule.differentialOn_mem_supported hCU hy₁
    have hby₁ : zq = M.projOn C (f b₁) + L.leadingOn B C y₁ := by
      refine sub_eq_zero.1 (eq_zero_of_mem_other hCU (c := θ c * δ ^ (j + 1))
        (sub_mem hzqmem (add_mem hfb₁ hly₁)) ?_)
      rw [show zq - (M.projOn C (f b₁) + L.leadingOn B C y₁) =
          M.projOn C (f (b - b₁)) + L.leadingOn B C (y - y₁) by
        rw [hby, map_sub, map_sub, map_sub]; abel]
      refine add_mem (h.map_mul_zpow c (j + 1) ▸ h.projOn_map_mem_other hA hb₂) ?_
      rw [L.leadingOn_eq B hCB fun J hJ => by rw [Pi.sub_apply, hy J hJ, hy₁.1 J hJ, sub_zero]]
      exact differentialOn_mem_other (M := L.leadingModule) hCU hy₂
    -- keep the parts of degree `n`
    classical
    set b₂ : Q.Cochain := if (n : ℤ) = k then b₁ else 0 with hb₂def
    have hb₂mem : b₂ ∈ Q.supported {A} (c * δ₁ ^ (j + 1)) := by
      rw [hb₂def]; split_ifs; exacts [hb₁, zero_mem _]
    set y₂ := L.columnπ B ((n : ℤ) - 1) y₁ with hy₂def
    have hy₂mem : y₂ ∈ M.supported C (θ c * δ ^ (j + 1) * δ) := L.columnπ_mem B _ hy₁
    have hfb₂ : M.projOn C (f b₂) = L.columnπ B n (M.projOn C (f b₁)) := by
      rw [hb₂def, ← hdeg A b₁]
      split_ifs with hk
      · rw [hk, L.columnπ_self, hdeg A b₁]
      · rw [L.columnπ_of_ne B hk, map_zero, map_zero]
    have hzq' : zq = M.projOn C (f b₂) + L.leadingOn B C y₂ := by
      have e₁ := congrArg (L.columnπ B n) hby₁
      rw [hzq, L.columnπ_self, map_add] at e₁
      rw [hzq, hfb₂, hy₂def, ← L.columnπ_leadingOn B C, sub_add_cancel]
      exact e₁
    set a' := a - Q.differentialOn {A} b₂ with ha'
    set z' := z - (M.projOn C (f b₂) + M.differentialOn C y₂) with hz'
    have ha'mem : a' ∈ Q.supported {A} (c * δ₁ ^ j) :=
      sub_mem ha (Q.differentialOn_mem_supported hAU (weight_zpow_succ c δ₁ j ▸ hb₂mem))
    have hz'mem : z' ∈ M.supported C (θ c * δ ^ (j + 1)) := by
      refine sub_mem hz (add_mem ?_ (M.differentialOn_mem_supported hCU hy₂mem))
      exact M.projOn_mem_supported (h.map_mul_zpow c (j + 1) ▸
        h.map_mem _ b₂ (supported_mono hAU hb₂mem))
    obtain ⟨a'', ha'', z'', hz'', e₁, e₂⟩ := ih a' ha'mem z' hz'mem
      (by
        rw [ha', map_sub, hda, Q.differentialOn_differentialOn hQ Set.ordConnected_singleton
          hb₂mem.1, sub_zero])
      (by
        rw [ha', hz', map_sub, map_sub, map_sub, map_add, h.column_comm hA hb₂mem.1,
          M.differentialOn_differentialOn hM (ordConnected_column A) hy₂mem.1, add_zero, ← haz])
      fun q hqn => by
        rw [hz', map_sub, map_add]
        rcases eq_or_lt_of_le hqn with rfl | hlt
        · rw [← sub_add_cancel (n : ℤ) 1, L.columnπ_differentialOn B hCB _ hy₂mem.1, hy₂def,
            L.columnπ_self, L.columnπ_of_ne B (by omega), map_zero, map_zero, sub_zero, add_zero,
            sub_add_cancel]
          conv_lhs => arg 2; rw [hfb₂, L.columnπ_self, ← hfb₂]
          rw [← hy₂def, ← hzq', hzq, sub_self]
        · rw [← sub_add_cancel q 1, L.columnπ_differentialOn B hCB _ hy₂mem.1, hy₂def,
            L.columnπ_of_ne B (by omega), L.columnπ_of_ne B (by omega), map_zero, map_zero,
            sub_zero, add_zero, add_zero, sub_add_cancel, hfb₂, L.columnπ_of_ne B (by omega),
            hq q (by push_cast; omega), sub_zero]
    refine ⟨a'' + b₂, fun A' hA' => by rw [Pi.add_apply, ha'' A' hA', hb₂mem.1 A' hA', add_zero],
      z'' + y₂, fun J hJ => by rw [Pi.add_apply, hz'' J hJ, hy₂mem.1 J hJ, add_zero], ?_, ?_⟩
    · rw [map_add, e₁, ha', sub_add_cancel]
    · rw [map_add, map_add, map_add, add_add_add_comm, e₂, hz', sub_add_cancel]

end Columns

end LocalizedCech.WeightedModule

end
