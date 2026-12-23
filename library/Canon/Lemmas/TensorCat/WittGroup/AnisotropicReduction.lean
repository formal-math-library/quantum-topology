import Canon.Lemmas.TensorCat.WittGroup.CondensationStep

/-!
# Completely anisotropic representatives

Condensing connected étale algebras ends at a category without one other than the unit, as each
step divides the Frobenius–Perron dimension by at least `4`.

* `TensorCat.NondegenerateBraidedFusionCat.exists_forall_isCondensable_iso_unit`: this induction,
  for a preorder on non-degenerate braided fusion categories.
-/

open CategoryTheory MonoidalCategory

universe w v

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

/-- Let `R` be a reflexive and transitive relation on non-degenerate braided fusion categories
that relates `C` to a category of the dimension of `K` whenever `C ⊠ K` is a Drinfeld centre.
Then every category is related to one in which each connected étale algebra is isomorphic to
the unit algebra (Davydov–Müger–Nikshych–Ostrik 2013, Theorem 5.13). -/
theorem exists_forall_isCondensable_iso_unit {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (R : NondegenerateBraidedFusionCat.{w, v} k → NondegenerateBraidedFusionCat.{w, v} k → Prop)
    (hrefl : ∀ C, R C C) (htrans : ∀ {C D E}, R C D → R D E → R C E)
    (hstep : ∀ C K P, IsProduct C K P → IsCenter P → ∃ D, R C D ∧
      ∀ [IsFusion k K.Obj] [IsFusion k D.Obj], FPdimCat k D.Obj = FPdimCat k K.Obj)
    (C : NondegenerateBraidedFusionCat.{w, v} k) :
    ∃ D, R C D ∧
      ∀ (A : D.Obj) [MonObj A], IsCondensable k A → ∃ e : A ≅ 𝟙_ D.Obj, IsMonHom e.hom := by
  suffices h : ∀ (n : ℕ) (C : NondegenerateBraidedFusionCat.{w, v} k),
      (∀ [IsFusion k C.Obj], FPdimCat k C.Obj < 4 ^ n) → ∃ D, R C D ∧
        ∀ (A : D.Obj) [MonObj A], IsCondensable k A → ∃ e : A ≅ 𝟙_ D.Obj, IsMonHom e.hom by
    have : IsFusion k C.Obj := C.2.2.2.2.2.2.1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (FPdimCat k C.Obj) (show (1 : ℝ) < 4 by norm_num)
    exact h n C hn
  intro n
  induction n with
  | zero =>
    intro C hC
    have : IsFusion k C.Obj := C.2.2.2.2.2.2.1
    have h1 := one_le_FPdimCat_of_isFusion k C.Obj
    have h2 : FPdimCat k C.Obj < 4 ^ 0 := hC
    rw [pow_zero] at h2
    linarith
  | succ n ih =>
    intro C hC
    have : IsFusion k C.Obj := C.2.2.2.2.2.2.1
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.Obj)
    by_cases hA : ∀ (A : C.Obj) [MonObj A], IsCondensable k A →
        ∃ e : A ≅ 𝟙_ C.Obj, IsMonHom e.hom
    · exact ⟨C, hrefl C, hA⟩
    obtain ⟨A, hA⟩ := not_forall.1 hA
    obtain ⟨iA, hA⟩ := not_forall.1 hA
    obtain ⟨hc, hne⟩ := Classical.not_imp.1 hA
    have h2 : 2 ≤ FPdim A := not_lt.1 fun h =>
      hne (exists_isMonHom_iso_unit_of_FPdim_lt_two k hc.2.2 h)
    obtain ⟨K, P, hP, hZ, hK, hd⟩ := exists_isProduct_isCenter_of_isCondensable C hc
    obtain ⟨D, hCD, hdim⟩ := hstep C K P hP hZ
    obtain ⟨E, hDE, hE⟩ := ih D fun {hD} => by
      rw [hdim]
      have h4 : (4 : ℝ) ≤ FPdim A ^ 2 := by nlinarith
      have h5 : 0 ≤ FPdimCat k K.Obj := zero_le_one.trans (one_le_FPdimCat_of_isFusion k K.Obj)
      have h6 : FPdimCat k C.Obj < 4 ^ (n + 1) := hC
      rw [← hd, pow_succ (4 : ℝ)] at h6
      nlinarith
    exact ⟨E, htrans hCD hDE, hE⟩

end NondegenerateBraidedFusionCat

end TensorCat
