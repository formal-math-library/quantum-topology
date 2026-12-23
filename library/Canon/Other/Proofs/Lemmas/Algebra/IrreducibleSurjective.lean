import Canon.Other.Proofs.Lemmas.Algebra.Schur
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Burnside's theorem for irreducible representations of algebras

Over an algebraically closed field a finite-dimensional irreducible representation is onto, and a
family of pairwise inequivalent ones is jointly onto.
-/

namespace Canon

open Module (End)

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- Density: a finite-dimensional irreducible representation with no endomorphisms other than the
scalars is surjective. -/
theorem surjective_of_commute_scalar {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : A →ₐ[k] End k V}
    (hρ : Representation.IsIrreducible (ρ : A →* End k V))
    (hcomm : ∀ f : End k V, (∀ a, f * ρ a = ρ a * f) → ∃ c : k, f = algebraMap k (End k V) c) :
    Function.Surjective ρ := by
  classical
  have := hρ
  have := nontrivial_of_isIrreducible hρ
  let : Module A V := Module.compHom V ρ.toRingHom
  have hsmul : ∀ (a : A) (v : V), a • v = ρ a v := fun _ _ => rfl
  have : IsScalarTower k A V := ⟨fun c a v => by rw [hsmul, hsmul, map_smul]; rfl⟩
  have : IsSimpleModule A V := isSimpleModule_iff _ _ |>.2
    { exists_pair_ne := exists_pair_ne _
      eq_bot_or_eq_top := fun W => by
        let S : Subrepresentation (ρ : A →* End k V) :=
          ⟨W.restrictScalars k, fun a v hv => W.smul_mem a hv⟩
        rcases eq_bot_or_eq_top S with h | h
        · exact Or.inl (SetLike.ext' (congrArg (fun T => (T.toSubmodule : Set V)) h :))
        · exact Or.inr (SetLike.ext' (congrArg (fun T => (T.toSubmodule : Set V)) h :)) }
  intro f
  let f' : End (End A V) V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun g v => by
        obtain ⟨c, hc⟩ := hcomm (g.restrictScalars k) fun a =>
          LinearMap.ext fun w => g.map_smul a w
        have hg : ∀ w, g w = c • w := fun w => LinearMap.congr_fun hc w
        simp [hg] }
  let b := Module.finBasis k V
  obtain ⟨r, hr⟩ := jacobson_density f' (Finset.univ.image b)
  exact ⟨r, b.ext fun i => (hr (b i) (by simp)).symm⟩

variable [IsAlgClosed k]

/-- **Burnside's theorem**: a finite-dimensional irreducible representation is surjective. -/
theorem surjective_of_isIrreducible {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : A →ₐ[k] End k V}
    (hρ : Representation.IsIrreducible (ρ : A →* End k V)) : Function.Surjective ρ :=
  surjective_of_commute_scalar hρ fun _ => exists_scalar_of_commute hρ

variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]

/-- If the kernel of one irreducible representation does not contain that of another, then some
element acts as the identity in the first and as zero in the second. -/
theorem exists_map_one_map_zero {ρ : A →ₐ[k] End k V} {σ : A →ₐ[k] End k W}
    (hρ : Representation.IsIrreducible (ρ : A →* End k V))
    (h : ∃ a, σ a = 0 ∧ ρ a ≠ 0) : ∃ a, ρ a = 1 ∧ σ a = 0 := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, ρ a v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha' (LinearMap.ext hall)
  let b := Module.finBasis k V
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[k] k, φ (ρ a v) = 1 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
    exact ⟨(φ (ρ a v))⁻¹ • φ, by simp [inv_mul_cancel₀ hφ]⟩
  choose g hg using fun i => surjective_of_isIrreducible hρ (φ.smulRight (b i))
  choose h hh using fun i => surjective_of_isIrreducible hρ ((b.coord i).smulRight v)
  refine ⟨∑ i, g i * a * h i, ?_, by simp [ha]⟩
  refine b.ext fun j => ?_
  simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp [hg, hh, hφ]
  · exact fun i _ hij => by simp [hh, Finsupp.single_eq_of_ne hij]
  · simp

variable [FiniteDimensional k W]

/-- Two inequivalent irreducible representations are separated by an element that acts as the
identity in the first and as zero in the second. -/
theorem exists_map_one_map_zero_of_not_equiv {ρ : A →ₐ[k] End k V} {σ : A →ₐ[k] End k W}
    (hρ : Representation.IsIrreducible (ρ : A →* End k V))
    (hσ : Representation.IsIrreducible (σ : A →* End k W))
    (hne : IsEmpty (Representation.Equiv (ρ : A →* End k V) (σ : A →* End k W))) :
    ∃ a, ρ a = 1 ∧ σ a = 0 := by
  refine exists_map_one_map_zero hρ ?_
  by_contra! hker
  have := nontrivial_of_isIrreducible hρ
  have hsσ := surjective_of_isIrreducible hσ
  by_cases hrev : ∃ a, ρ a = 0 ∧ σ a ≠ 0
  · obtain ⟨a, ha, ha'⟩ := exists_map_one_map_zero hσ hrev
    have h1 : ρ (a - 1) = 0 := hker _ (by simp [ha])
    rw [map_sub, ha', map_one, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  push Not at hrev
  have hwd : ∀ x y, σ x = σ y → ρ x = ρ y := fun x y hxy =>
    sub_eq_zero.1 (by rw [← map_sub]; exact hker _ (by simp [hxy]))
  let ψ : End k W →ₐ[k] End k V :=
    { toFun := fun f => ρ (Function.surjInv hsσ f)
      map_one' := by rw [← map_one ρ]; exact hwd _ _ (by simp [Function.surjInv_eq hsσ])
      map_mul' := fun f g => by
        rw [← map_mul]; exact hwd _ _ (by simp [Function.surjInv_eq hsσ])
      map_zero' := by rw [← map_zero ρ]; exact hwd _ _ (by simp [Function.surjInv_eq hsσ])
      map_add' := fun f g => by
        rw [← map_add]; exact hwd _ _ (by simp [Function.surjInv_eq hsσ])
      commutes' := fun r => by
        rw [← ρ.commutes r]; exact hwd _ _ (by simp [Function.surjInv_eq hsσ]) }
  have hψ : ∀ a, ψ (σ a) = ρ a := fun a => hwd _ _ (Function.surjInv_eq hsσ _)
  have hbij : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun f hf => ?_, fun f => ?_⟩
    · obtain ⟨x, rfl⟩ := hsσ f
      exact hrev x (by rwa [hψ] at hf)
    · obtain ⟨x, rfl⟩ := surjective_of_isIrreducible hρ f
      exact ⟨σ x, hψ x⟩
  obtain ⟨T, hT⟩ := LinearEquiv.conjAlgEquiv_surjective k W V (AlgEquiv.ofBijective ψ hbij)
  refine hne.false (Representation.Equiv.mk T.symm fun a => LinearMap.ext fun v => ?_)
  have h : T (σ a (T.symm v)) = ρ a v := by
    have := LinearMap.congr_fun (DFunLike.congr_fun hT (σ a)) v
    simpa [LinearEquiv.conjAlgEquiv_apply, hψ] using this
  simp [← h]

/-- Pairwise inequivalent irreducible representations are jointly surjective. -/
theorem surjective_pi_of_pairwise_not_equiv {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, A →ₐ[k] End k (V i))
    (hρ : ∀ i, Representation.IsIrreducible (ρ i : A →* End k (V i)))
    (hne : Pairwise fun i j =>
      IsEmpty (Representation.Equiv (ρ i : A →* End k (V i)) (ρ j : A →* End k (V j)))) :
    Function.Surjective fun a i => ρ i a := by
  classical
  have h : ∀ i, ∀ s : Finset ι, i ∉ s → ∃ a, ρ i a = 1 ∧ ∀ j ∈ s, ρ j a = 0 := by
    intro i s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, map_one _, by simp⟩
    | insert j s hj ih =>
      intro hi
      simp only [Finset.mem_insert, not_or] at hi
      obtain ⟨a, ha, ha'⟩ := ih hi.2
      obtain ⟨b, hb, hb'⟩ := exists_map_one_map_zero_of_not_equiv (hρ i) (hρ j) (hne hi.1)
      exact ⟨b * a, by simp [ha, hb], by simp +contextual [hb', ha']⟩
  choose e he he' using fun i => h i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  intro f
  choose x hx using fun i => surjective_of_isIrreducible (hρ i) (f i)
  refine ⟨∑ i, x i * e i, funext fun j => ?_⟩
  simp only [map_sum, map_mul]
  rw [Finset.sum_eq_single j]
  · simp [he, hx]
  · exact fun i _ hij => by simp [he' i j (by simpa using Ne.symm hij)]
  · simp

end Canon
