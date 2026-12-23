/-
The homology of the associated graded complexes of two quasi-isomorphic filtered complexes.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.MixedLemmas.KnotFloer.GradedRoof

/-!
# Associated graded homology of quasi-isomorphic filtered complexes

Two filtered complexes over `F₂[v]` that are quasi-isomorphic through a third one have isomorphic
homology of their associated graded complexes, over the whole of `F₂[v]`: the variable lowers the
level by one, so it shifts the pieces.

## Main results

* `MixedLemmas.KnotFloer.exists_addEquiv_of_filteredQuasiIsomorphic`.
-/

open Grid (endHomology)

open MvPolynomial (X)

universe v

namespace MixedLemmas.KnotFloer

section Union

variable {C A : Type*} [AddCommGroup C] [AddCommGroup A] {dC : C →+ C} {dA : A →+ A} {φ : C →+ A}

/-- A map that is bijective on the homology of all levels is so on the homology of the union of the
levels below a given one. -/
theorem IsLevelIso.of_lt {L : ℚ → AddSubgroup C} {M : ℚ → AddSubgroup A} (hL : Monotone L)
    (hM : Monotone M) (h : ∀ t, IsLevelIso (L t) (M t) dC dA φ) {s : ℚ} {L' : AddSubgroup C}
    {M' : AddSubgroup A} (hL' : ∀ c, c ∈ L' ↔ ∃ t < s, c ∈ L t)
    (hM' : ∀ a, a ∈ M' ↔ ∃ t < s, a ∈ M t) : IsLevelIso L' M' dC dA φ where
  mem c hc := by
    obtain ⟨t, ht, hc⟩ := (hL' c).1 hc
    exact (hM' _).2 ⟨t, ht, (h t).mem c hc⟩
  exists_bound c hc hdc a ha hac := by
    obtain ⟨t, ht, hc⟩ := (hL' c).1 hc
    obtain ⟨u, hu, ha⟩ := (hM' a).1 ha
    obtain ⟨c', hc', h'⟩ := (h (max t u)).exists_bound c (hL (le_max_left t u) hc) hdc a
      (hM (le_max_right t u) ha) hac
    exact ⟨c', (hL' c').2 ⟨_, max_lt ht hu, hc'⟩, h'⟩
  exists_cycle a ha hda := by
    obtain ⟨t, ht, ha⟩ := (hM' a).1 ha
    obtain ⟨c, hc, hdc, a', ha', h'⟩ := (h t).exists_cycle a ha hda
    exact ⟨c, (hL' c).2 ⟨t, ht, hc⟩, hdc, a', (hM' a').2 ⟨t, ht, ha'⟩, h'⟩

end Union

variable {ι : Type*} {g : Fin 1 → ι → ℚ} {A B : Type v} [AddCommGroup A]
  [Module (MvPolynomial (Fin 1) (ZMod 2)) A] [AddCommGroup B]
  [Module (MvPolynomial (Fin 1) (ZMod 2)) B] {gradeA : ℤ → AddSubgroup A}
  {levelA : (ι → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial (Fin 1) (ZMod 2)] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) B}
  {dB : B →ₗ[MvPolynomial (Fin 1) (ZMod 2)] B} {R R' : Type*} [Ring R] [Ring R'] [Module R A]
  [Module R' B] {d₀ : A →ₗ[R] A} {e₀ : B →ₗ[R'] B} {M M' : ℚ → AddSubgroup A}
  {N N' : ℚ → AddSubgroup B} {p : A →+ (ℚ →₀ A)} {q : B →+ (ℚ →₀ B)}

/-- **Quasi-isomorphic filtered complexes have isomorphic associated graded homology.**  The
isomorphism commutes with the variable, which acts on the two complexes as the elements `r` and
`r'` of their rings of scalars. -/
theorem exists_addEquiv_of_filteredQuasiIsomorphic (hg : ∀ j, g 0 j = 1)
    (h : Grid.FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB)
    (hdA : ∀ a, dA (dA a) = 0) (hdB : ∀ b, dB (dB b) = 0)
    (hp : IsGradedPart M M' dA.toAddMonoidHom d₀.toAddMonoidHom p)
    (hq : IsGradedPart N N' dB.toAddMonoidHom e₀.toAddMonoidHom q)
    (hM : ∀ s, M s = (levelA fun _ => s).toAddSubgroup)
    (hN : ∀ s, N s = (levelB fun _ => s).toAddSubgroup) (hMm : Monotone M) (hNm : Monotone N)
    (hM' : ∀ s a, a ∈ M' s ↔ ∃ t < s, a ∈ M t) (hN' : ∀ s b, b ∈ N' s ↔ ∃ t < s, b ∈ N t)
    {r : R} {r' : R'} (hr : ∀ a : A, r • a = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • a)
    (hr' : ∀ b : B, r' • b = (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • b)
    (hpr : ∀ a s, p (r • a) (s - 1) = r • p a s)
    (hqr : ∀ b s, q (r' • b) (s - 1) = r' • q b s) :
    ∃ Φ : endHomology d₀ ≃+ endHomology e₀, ∀ x, Φ (r • x) = r' • Φ x := by
  obtain ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  set L : ℚ → AddSubgroup C := fun s => (levelC fun _ => s).toAddSubgroup
  have hLm : Monotone L := fun s t hst => hC.level_mono _ _ fun _ => hst
  let L' : ℚ → AddSubgroup C := fun s => ⨆ t : Set.Iio s, L t
  have hL' : ∀ s c, c ∈ L' s ↔ ∃ t < s, c ∈ L t := fun s c => by
    have : Nonempty (Set.Iio s) := ⟨⟨s - 1, sub_one_lt s⟩⟩
    refine (AddSubgroup.mem_iSup_of_directed (hLm.comp (Subtype.mono_coe _)).directed_le).trans ?_
    simp
  have hφ' : ∀ s, IsLevelIso (L s) (M s) dC.toAddMonoidHom dA.toAddMonoidHom φ.toAddMonoidHom :=
    fun s => by
      rw [hM]
      exact ⟨hφ.2.1 _, fun c hc hdc a ha hac => (hφ.2.2.2 _).1 c hc hdc ⟨a, ha, hac⟩,
        (hφ.2.2.2 _).2⟩
  have hψ' : ∀ s, IsLevelIso (L s) (N s) dC.toAddMonoidHom dB.toAddMonoidHom ψ.toAddMonoidHom :=
    fun s => by
      rw [hN]
      exact ⟨hψ.2.1 _, fun c hc hdc a ha hac => (hψ.2.2.2 _).1 c hc hdc ⟨a, ha, hac⟩,
        (hψ.2.2.2 _).2⟩
  have hle : ∀ {E : Type v} [AddCommGroup E] {P P' : ℚ → AddSubgroup E}, Monotone P →
      (∀ s a, a ∈ P' s ↔ ∃ t < s, a ∈ P t) → ∀ s, P' s ≤ P s := fun hP hP' s a ha => by
    obtain ⟨t, ht, ha⟩ := (hP' s a).1 ha
    exact hP ht.le ha
  have huL : ∀ s, ∀ c ∈ L s, (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ L (s - 1) :=
    fun s c hc => by
      have h1 := hC.X_smul_mem_level 0 _ c hc
      rwa [show (fun _ => s) - g 0 = fun _ => s - 1 from funext fun j => by simp [hg]] at h1
  exact exists_endHomology_addEquiv_of_roof hp hq (hle hLm hL') (hle hMm hM') (hle hNm hN')
    hφ.2.2.1 hψ.2.2.1 (fun c => LinearMap.congr_fun hC.d_comp_d c) hdA hdB hφ'
    (fun s => .of_lt hLm hMm hφ' (hL' s) (hM' s)) hψ'
    (fun s => .of_lt hLm hNm hψ' (hL' s) (hN' s)) (Equiv.subRight 1)
    (DistribSMul.toAddMonoidHom C (X 0 : MvPolynomial (Fin 1) (ZMod 2)))
    (fun c => (map_smul dC _ c).symm) huL (fun s c hc => by
      obtain ⟨t, ht, hc⟩ := (hL' s c).1 hc
      exact (hL' _ _).2 ⟨t - 1, sub_lt_sub_right ht 1, huL t c hc⟩) r r'
    (fun c => (map_smul φ _ c).trans (hr _).symm) (fun c => (map_smul ψ _ c).trans (hr' _).symm)
    hpr hqr

end MixedLemmas.KnotFloer
