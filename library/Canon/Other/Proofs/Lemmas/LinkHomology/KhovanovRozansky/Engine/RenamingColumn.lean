import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.TriangularColumn
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Columns of differences of variables

Differences that set variables equal one by one form a regular column, and the ideal that they
span is the kernel of the renaming that identifies these variables.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {R ι κ : Type*} [CommRing R] {p : ℕ}

/-- Distinct variables form a regular column. -/
lemma isRegularColumn_X {e : Fin p → ι} (he : Function.Injective e) :
    IsRegularColumn fun r => (X (e r) : MvPolynomial ι R) := by
  classical
  intro r x hx
  have hset : (fun r => (X (e r) : MvPolynomial ι R)) '' Set.Iio r = X '' (e '' Set.Iio r) :=
    (Set.image_image _ _ _).symm
  rw [hset, mem_ideal_span_X_image] at hx ⊢
  intro m hm
  obtain ⟨i, hi, hne⟩ := hx (Finsupp.single (e r) 1 + m) (by
    rw [mem_support_iff, coeff_X_mul]
    exact mem_support_iff.1 hm)
  obtain ⟨l, hl, rfl⟩ := hi
  refine ⟨e l, ⟨l, hl, rfl⟩, fun h => hne ?_⟩
  rw [Finsupp.add_apply, h, Finsupp.single_eq_of_ne (he.ne (Set.mem_Iio.1 hl).ne), add_zero]

/-- A polynomial less its renaming lies in the ideal of the differences of the variables. -/
lemma sub_rename_mem {g : ι → ι} {I : Ideal (MvPolynomial ι R)}
    (h : ∀ i, X i - X (g i) ∈ I) (f : MvPolynomial ι R) : f - rename g f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f f' hf hf' =>
    have e : f + f' - rename g (f + f') = (f - rename g f) + (f' - rename g f') := by
      rw [map_add]; ring
    rw [e]
    exact add_mem hf hf'
  | mul_X f i hf =>
    have e : f * X i - rename g (f * X i) =
        (f - rename g f) * X i + rename g f * (X i - X (g i)) := by
      rw [map_mul, rename_X]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ (h i))

variable {e : Fin p → ι} (g : ι → ι)

/-- Differences of distinct variables and variables among none of them form a regular column. -/
lemma isRegularColumn_X_sub_X (he : Function.Injective e)
    (hg : ∀ r, g (e r) ∉ Set.range e) :
    IsRegularColumn fun r => (X (e r) - X (g (e r)) : MvPolynomial ι R) := by
  classical
  let θ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun i => if i ∈ Set.range e then X i - X (g i) else X i
  let θ' : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun i => if i ∈ Set.range e then X i + X (g i) else X i
  have hsub : ∀ i ∈ Set.range e, g i ∉ Set.range e := by
    rintro _ ⟨r, rfl⟩
    exact hg r
  have h₁ : θ.comp θ' = AlgHom.id R _ := algHom_ext fun i => by
    simp only [θ, θ', AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    split_ifs with hi
    · simp only [map_add, aeval_X, if_pos hi, if_neg (hsub i hi)]
      ring
    · rw [aeval_X, if_neg hi]
  have h₂ : θ'.comp θ = AlgHom.id R _ := algHom_ext fun i => by
    simp only [θ, θ', AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    split_ifs with hi
    · simp only [map_sub, aeval_X, if_pos hi, if_neg (hsub i hi)]
      ring
    · rw [aeval_X, if_neg hi]
  have h := (isRegularColumn_X (R := R) he).map_equiv (AlgEquiv.ofAlgHom θ θ' h₁ h₂).toRingEquiv
  convert h using 2 with r
  show _ = θ (X (e r))
  simp [θ]

/-- A column that, up to signs, sets the variables `e r` equal one by one to variables among none
of them or to earlier ones of the same class is regular, and its ideal is the kernel of the
renaming to the classes `π`. -/
theorem regular_and_ker_of_identifications {π : ι → κ} (σ : κ → ι) (hπ : ∀ k, π (σ k) = k)
    (he : Function.Injective e) (hout : ∀ i, i ∈ Set.range e ↔ i ∉ Set.range σ)
    {b : Fin p → MvPolynomial ι R} {q : Fin p → ι}
    (hb : ∀ r, b r = X (e r) - X (q r) ∨ b r = X (q r) - X (e r))
    (hq : ∀ r, q r = σ (π (e r)) ∨ ∃ l < r, q r = e l ∧ π (e l) = π (e r)) :
    IsRegularColumn b ∧ ∀ f, rename π f = 0 ↔ f ∈ Ideal.span (Set.range b) := by
  set g := σ ∘ π
  set c : Fin p → MvPolynomial ι R := fun r => X (e r) - X (g (e r)) with hc
  set b₁ : Fin p → MvPolynomial ι R := fun r => X (e r) - X (q r) with hb₁
  have hg : ∀ r, g (e r) ∉ Set.range e := fun r h => (hout _).1 h ⟨π (e r), rfl⟩
  have hstep : ∀ r, b₁ r - c r = 0 ∨ ∃ l < r, b₁ r - c r = -c l := by
    intro r
    rcases hq r with h | ⟨l, hl, h, hπl⟩
    · exact .inl (by simp [hb₁, hc, g, h])
    · exact .inr ⟨l, hl, by simp [hb₁, hc, g, h, hπl]⟩
  have hunit : ∀ r, ∃ u : (MvPolynomial ι R)ˣ, b r = u * b₁ r := by
    intro r
    rcases hb r with h | h
    · exact ⟨1, by simp [hb₁, h]⟩
    · exact ⟨-1, by simp [hb₁, h]⟩
  refine ⟨((isRegularColumn_X_sub_X g he hg).congr fun r => ?_).of_unit hunit, fun f => ?_⟩
  · rcases hstep r with h | ⟨l, hl, h⟩
    · exact h ▸ zero_mem _
    · rw [h]
      exact neg_mem (Ideal.subset_span ⟨l, hl, rfl⟩)
  constructor
  · intro hf
    have hb₁m : ∀ r, b₁ r ∈ Ideal.span (Set.range b) := fun r => by
      obtain ⟨u, hu⟩ := hunit r
      rw [show b₁ r = (↑u⁻¹ : MvPolynomial ι R) * b r by rw [hu, Units.inv_mul_cancel_left]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
    have hcm : ∀ r, c r ∈ Ideal.span (Set.range b) := by
      suffices h : ∀ (N : ℕ) (r : Fin p), (r : ℕ) < N → c r ∈ Ideal.span (Set.range b) from
        fun r => h _ r r.val.lt_succ_self
      intro N
      induction N with
      | zero => exact fun r hr => absurd hr (Nat.not_lt_zero _)
      | succ N ih =>
        intro r hr
        rcases hstep r with h | ⟨l, hl, h⟩
        · exact sub_eq_zero.1 h ▸ hb₁m r
        · rw [show c r = b₁ r + c l by rw [← sub_sub_cancel (b₁ r) (c r), h, sub_neg_eq_add]]
          exact add_mem (hb₁m r) (ih l (lt_of_lt_of_le hl (Nat.lt_succ_iff.1 hr)))
    have hmem : ∀ i, (X i - X (g i) : MvPolynomial ι R) ∈ Ideal.span (Set.range b) := by
      intro i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨r, rfl⟩ := hi
        exact hcm r
      · obtain ⟨k, rfl⟩ := not_not.1 (mt (hout i).2 hi)
        simp [g, hπ]
    have hz : rename g f = 0 := by
      rw [← rename_rename, hf, map_zero]
    simpa [hz] using sub_rename_mem hmem f
  · intro hf
    refine (Ideal.span_le (I := RingHom.ker (rename π : MvPolynomial ι R →ₐ[R] _))).2 ?_ hf
    rintro _ ⟨r, rfl⟩
    show rename π (b r) = 0
    have hπq : π (q r) = π (e r) := by
      rcases hq r with h | ⟨l, -, h, hl⟩
      · rw [h, hπ]
      · rw [h, hl]
    rcases hb r with h | h <;> simp [h, hπq]

end Canon.LinkHomology.KhovanovRozansky

end
