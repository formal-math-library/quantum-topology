/-
A superalgebra without homogeneous two-sided ideals is a simple ring or has an odd central unit.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.GroupLaw
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Superalgebras without homogeneous two-sided ideals

Let `A` be a superalgebra over a field `k` in which `2 ≠ 0`, not zero, whose only homogeneous
two-sided ideals are `⊥` and `⊤`. Then either `A` is a simple ring, or `A` contains an odd
element `u` that commutes with every element and has `u * u = 1`.

Indeed, let `σ` be the parity automorphism and `I` a two-sided ideal other than `⊥` and `⊤`.
The ideals `I ⊓ σ I` and `I ⊔ σ I` are stable under `σ`, hence homogeneous, so the first is `⊥`
and the second is `⊤`: write `1 = e + e'` with `e ∈ I` and `e' ∈ σ I`. Then `e` is central,
`σ e = e'`, and `u = e - e'` is the element sought.
-/

universe u v

namespace Algebra

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The parity automorphism sends an element to the difference of its even and its odd
component. -/
theorem parityAlgHom_apply (a : A) :
    parityAlgHom 𝒜 a = GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a := by
  change LinearMap.parityInvolution 𝒜 a = _
  rw [parityInvolution_apply]

/-- When `2 ≠ 0`, an ideal that contains `p + q` and `p - q` contains `p` and `q`. -/
theorem mem_and_mem_of_add_mem_of_sub_mem (h2 : (2 : k) ≠ 0) (J : Ideal A) {p q : A}
    (hadd : p + q ∈ J) (hsub : p - q ∈ J) : p ∈ J ∧ q ∈ J := by
  have smul_mem : ∀ (c : k) (x : A), x ∈ J → c • x ∈ J := fun c x hx => by
    rw [← smul_one_mul c x]
    exact J.mul_mem_left _ hx
  have hp : p = (2⁻¹ : k) • (p + q + (p - q)) := by
    rw [show p + q + (p - q) = (2 : k) • p by rw [two_smul]; abel, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  have hq : q = (2⁻¹ : k) • (p + q - (p - q)) := by
    rw [show p + q - (p - q) = (2 : k) • q by rw [two_smul]; abel, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  exact ⟨hp ▸ smul_mem _ _ (J.add_mem hadd hsub), hq ▸ smul_mem _ _ (J.sub_mem hadd hsub)⟩

/-- When `2 ≠ 0`, an ideal that is stable under the parity automorphism is homogeneous. -/
theorem isHomogeneous_of_parityAlgHom_mem (h2 : (2 : k) ≠ 0) (J : Ideal A)
    (hJ : ∀ a ∈ J, parityAlgHom 𝒜 a ∈ J) : J.IsHomogeneous 𝒜 := by
  intro i a ha
  have hσ := hJ a ha
  rw [parityAlgHom_apply] at hσ
  rw [← SuperOpposite.proj_zero_add_proj_one 𝒜 a] at ha
  have h := mem_and_mem_of_add_mem_of_sub_mem h2 J ha hσ
  rw [← GradedAlgebra.proj_apply]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · exact h.1
  · exact h.2

/-- When `2 ≠ 0`, an element that the parity automorphism sends to its negative is odd. -/
theorem mem_one_of_parityAlgHom_eq_neg (h2 : (2 : k) ≠ 0) {a : A}
    (ha : parityAlgHom 𝒜 a = -a) : a ∈ 𝒜 1 := by
  rw [parityAlgHom_apply] at ha
  have hsum := SuperOpposite.proj_zero_add_proj_one 𝒜 a
  have h0 : (2 : k) • GradedAlgebra.proj 𝒜 0 a = 0 := by
    rw [two_smul]
    calc GradedAlgebra.proj 𝒜 0 a + GradedAlgebra.proj 𝒜 0 a
        = (GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a) +
          (GradedAlgebra.proj 𝒜 0 a + GradedAlgebra.proj 𝒜 1 a) := by abel
      _ = 0 := by rw [ha, hsum, neg_add_cancel]
  have h0' : GradedAlgebra.proj 𝒜 0 a = 0 := (smul_eq_zero.1 h0).resolve_left h2
  rw [h0', zero_add] at hsum
  rw [← hsum, GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- A superalgebra over a field in which `2 ≠ 0`, not zero, whose only homogeneous two-sided
ideals are `⊥` and `⊤`, is a simple ring or contains an odd element `u` with `u * u = 1` that
commutes with every element. -/
theorem isSimpleRing_or_exists_odd_central [Nontrivial A] (h2 : (2 : k) ≠ 0)
    (hs : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤) :
    IsSimpleRing A ∨ ∃ u ∈ 𝒜 1, u * u = 1 ∧ ∀ a, u * a = a * u := by
  by_cases hsimple : ∀ I : Ideal A, I.IsTwoSided → I = ⊥ ∨ I = ⊤
  · exact Or.inl (isSimpleRing_iff_isTwoSided_imp.2 ⟨inferInstance, hsimple⟩)
  refine Or.inr ?_
  push Not at hsimple
  obtain ⟨I, hI, hbot, htop⟩ := hsimple
  have hσσ : ∀ a, parityAlgHom 𝒜 (parityAlgHom 𝒜 a) = a := parityAlgHom_parityAlgHom 𝒜
  -- the image of `I` under the parity automorphism
  let I' : Ideal A := I.comap (parityAlgHom 𝒜)
  have hmem : ∀ a, a ∈ I' ↔ parityAlgHom 𝒜 a ∈ I := fun a => Iff.rfl
  have hI' : ∀ a ∈ I', ∀ b, a * b ∈ I' := fun a ha b => by
    rw [hmem, map_mul]
    exact I.mul_mem_right _ ((hmem a).1 ha)
  -- the intersection is zero
  have hinf : ∀ a, a ∈ I → a ∈ I' → a = 0 := by
    have h2s : (I ⊓ I').IsTwoSided :=
      ⟨fun {a} b ha => ⟨I.mul_mem_right b ha.1, hI' a ha.2 b⟩⟩
    have hh : (I ⊓ I').IsHomogeneous 𝒜 :=
      isHomogeneous_of_parityAlgHom_mem 𝒜 h2 _ fun a ha =>
        ⟨(hmem a).1 ha.2, (hmem _).2 ((hσσ a).symm ▸ ha.1)⟩
    rcases hs _ h2s hh with h | h
    · intro a ha ha'
      have : a ∈ I ⊓ I' := ⟨ha, ha'⟩
      rwa [h, Ideal.mem_bot] at this
    · exact absurd (top_unique (h ▸ inf_le_left)) htop
  -- the sum is everything
  obtain ⟨e, he, e', he', hee⟩ : ∃ e ∈ I, ∃ e' ∈ I', e + e' = 1 := by
    have h2s : (I ⊔ I').IsTwoSided := ⟨fun {a} b ha => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
      rw [add_mul]
      exact Submodule.add_mem_sup (I.mul_mem_right b hx) (hI' y hy b)⟩
    have hh : (I ⊔ I').IsHomogeneous 𝒜 :=
      isHomogeneous_of_parityAlgHom_mem 𝒜 h2 _ fun a ha => by
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, add_comm]
        exact Submodule.add_mem_sup ((hmem y).1 hy) ((hmem _).2 ((hσσ x).symm ▸ hx))
    rcases hs _ h2s hh with h | h
    · exact absurd (bot_unique (h ▸ le_sup_left)) hbot
    · exact Submodule.mem_sup.1 (h ▸ Submodule.mem_top : (1 : A) ∈ I ⊔ I')
  -- `e` is central
  have hcomm : ∀ x, x * e = e * x := fun x => by
    have ha : x * e + x * e' = e' * x + e * x := by
      rw [← mul_add, add_comm (e' * x), ← add_mul, hee, mul_one, one_mul]
    have h1 : x * e - e * x ∈ I := I.sub_mem (I.mul_mem_left x he) (I.mul_mem_right x he)
    have h3 : x * e - e * x ∈ I' :=
      (sub_eq_sub_iff_add_eq_add.2 ha) ▸ I'.sub_mem (hI' e' he' x) (I'.mul_mem_left x he')
    exact sub_eq_zero.1 (hinf _ h1 h3)
  -- the parity automorphism exchanges `e` and `e'`
  have hσe : parityAlgHom 𝒜 e = e' := by
    have h1 : parityAlgHom 𝒜 e + parityAlgHom 𝒜 e' = e + e' := by
      rw [← map_add, hee, map_one]
    have h2' : parityAlgHom 𝒜 e - e' = e - parityAlgHom 𝒜 e' :=
      sub_eq_sub_iff_add_eq_add.2 h1
    exact sub_eq_zero.1 (hinf _ (h2' ▸ I.sub_mem he ((hmem e').1 he'))
      (I'.sub_mem ((hmem _).2 ((hσσ e).symm ▸ he)) he'))
  have hσe' : parityAlgHom 𝒜 e' = e := by rw [← hσe, hσσ]
  have hee' : e * e' = 0 := hinf _ (I.mul_mem_right e' he) (I'.mul_mem_left e he')
  have he'e : e' * e = 0 := hinf _ (I.mul_mem_left e' he) (hI' e' he' e)
  have hesq : e * e = e := by
    have h := congrArg (e * ·) hee
    simp only [mul_add, hee', add_zero, mul_one] at h
    exact h
  have he'sq : e' * e' = e' := by
    have h := congrArg (e' * ·) hee
    simp only [mul_add, he'e, zero_add, mul_one] at h
    exact h
  refine ⟨e - e', mem_one_of_parityAlgHom_eq_neg 𝒜 h2 (by rw [map_sub, hσe, hσe', neg_sub]),
    ?_, fun a => ?_⟩
  · rw [mul_sub, sub_mul, sub_mul, hesq, hee', he'e, he'sq, sub_zero, zero_sub, sub_neg_eq_add,
      hee]
  · have he' : e' = 1 - e := eq_sub_of_add_eq' hee
    rw [he', sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hcomm a]

end Algebra
