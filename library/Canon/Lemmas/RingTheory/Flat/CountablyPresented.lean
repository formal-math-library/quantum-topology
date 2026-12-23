import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Countably presented flat modules have projective dimension at most one

If a free module surjects onto a flat module with countably generated kernel, the kernel is
projective. By the equational criterion finitely many elements of the kernel are fixed by some
endomorphism with values in the kernel; composing the complementary endomorphisms writes the
identity of the kernel as a locally finite sum of maps through the free module.

For a faithfully flat finitely presented algebra `B` over `A` this makes every map of degree at
least two from the countably presented flat `A`-module `(B ⧸ A) ⊗ (B ⧸ A)` to `A` vanish, which
is the descendability behind descent of ind-coherent sheaves along smooth covers.

* `Module.Flat.exists_map_ker_fixing`: the endomorphisms fixing finitely many elements.
* `Module.Flat.projective_ker_of_countable`: the kernel is projective.
* `Module.Flat.hasProjectiveDimensionLE_one_of_countable`: the bound on projective dimension.
-/

universe u v

open CategoryTheory

namespace Module.Flat

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] [Flat R M]
  {ι : Type*}

/-- Finitely many elements of the kernel of a surjection from a free module onto a flat module
are fixed by an endomorphism with values in the kernel. -/
theorem exists_map_ker_fixing {π : (ι →₀ R) →ₗ[R] M} (hπ : Function.Surjective π) {n : ℕ}
    (x : Fin n → ι →₀ R) (hx : ∀ i, π (x i) = 0) :
    ∃ θ : (ι →₀ R) →ₗ[R] ι →₀ R, (∀ z, π (θ z) = 0) ∧ ∀ i, θ (x i) = x i := by
  classical
  let s : Finset ι := Finset.univ.biUnion fun i => (x i).support
  let incl : (s →₀ R) →ₗ[R] ι →₀ R := Finsupp.lmapDomain R R Subtype.val
  let proj : (ι →₀ R) →ₗ[R] s →₀ R :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective
  have hincl : ∀ i, incl (proj (x i)) = x i := fun i =>
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun j hj =>
      ⟨⟨j, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hj⟩⟩, rfl⟩
  let g : (Fin n →₀ R) →ₗ[R] s →₀ R := Finsupp.linearCombination R fun i => proj (x i)
  obtain ⟨l, a, y, hy, ha⟩ := exists_factorization_of_comp_eq_zero_of_free
    (f := g) (x := π ∘ₗ incl) (Finsupp.lhom_ext fun i r => by simp [g, hincl, hx])
  obtain ⟨y', hy'⟩ := Module.projective_lifting_property π y hπ
  refine ⟨incl ∘ₗ proj - y' ∘ₗ a ∘ₗ proj, fun z => ?_, fun i => ?_⟩
  · have h₁ : π (incl (proj z)) = y (a (proj z)) := LinearMap.congr_fun hy _
    have h₂ : π (y' (a (proj z))) = y (a (proj z)) := LinearMap.congr_fun hy' _
    simp [h₁, h₂]
  · have h : a (proj (x i)) = 0 := by
      simpa [g] using LinearMap.congr_fun ha (Finsupp.single i 1)
    simp [h, hincl]

/-- The kernel of a surjection from a free module onto a flat module is projective if it is
countably generated. -/
theorem projective_ker_of_countable {π : (ι →₀ R) →ₗ[R] M} (hπ : Function.Surjective π)
    (g : ℕ → ι →₀ R) (hg : Submodule.span R (Set.range g) = LinearMap.ker π) :
    Module.Projective R (LinearMap.ker π) := by
  classical
  have hmem : ∀ j, π (g j) = 0 := fun j =>
    LinearMap.mem_ker.1 (hg ▸ Submodule.subset_span ⟨j, rfl⟩)
  have hex : ∀ (n : ℕ) (V : (ι →₀ R) →ₗ[R] ι →₀ R), ∃ θ : (ι →₀ R) →ₗ[R] ι →₀ R,
      (∀ z, π (θ z) = 0) ∧
        ((∀ j, π (V (g j)) = 0) → ∀ j ≤ n, θ (V (g j)) = V (g j)) := by
    intro n V
    by_cases hV : ∀ j, π (V (g j)) = 0
    · obtain ⟨θ, h₁, h₂⟩ :=
        exists_map_ker_fixing hπ (fun i : Fin (n + 1) => V (g i)) fun i => hV i
      exact ⟨θ, h₁, fun _ j hj => h₂ ⟨j, Nat.lt_succ_of_le hj⟩⟩
    · exact ⟨0, by simp, fun h => absurd h hV⟩
  choose θ hθ hfix using hex
  let U : ℕ → (ι →₀ R) →ₗ[R] ι →₀ R :=
    Nat.rec LinearMap.id fun n V => V - θ n V ∘ₗ V
  have hU : ∀ n z, U (n + 1) z = U n z - θ n (U n) (U n z) := fun _ _ => rfl
  have hker : ∀ n j, π (U n (g j)) = 0 := fun n => by
    induction n with
    | zero => exact hmem
    | succ n ih => exact fun j => by simp [hU, ih j, hθ]
  have hzero : ∀ j n, j < n → U n (g j) = 0 := fun j n hjn => by
    induction n, hjn using Nat.le_induction with
    | base => simp [hU, hfix j (U j) (hker j) j le_rfl]
    | succ n _ ih => simp [hU, ih]
  have hev : ∀ x ∈ LinearMap.ker π, ∃ N, ∀ n, N ≤ n → U n x = 0 := fun x hx => by
    rw [← hg] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨j + 1, fun n hn => hzero j n hn⟩
    | zero => exact ⟨0, fun _ _ => map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨max a b, fun n hn => by
        simp [ha n (le_of_max_le_left hn), hb n (le_of_max_le_right hn)]⟩
    | smul r x _ hx => exact hx.imp fun N hN n hn => by simp [hN n hn]
  have hfin : ∀ x : LinearMap.ker π, (Function.support fun n => U n x.1).Finite := fun x => by
    obtain ⟨N, hN⟩ := hev x.1 x.2
    exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun h => hn (hN n h)
  let s : LinearMap.ker π →ₗ[R] ℕ →₀ ι →₀ R :=
    { toFun := fun x => Finsupp.ofSupportFinite _ (hfin x)
      map_add' := fun x y => Finsupp.ext fun n => map_add (U n) x.1 y.1
      map_smul' := fun r x => Finsupp.ext fun n => map_smul (U n) r x.1 }
  let p : (ℕ →₀ ι →₀ R) →ₗ[R] LinearMap.ker π :=
    Finsupp.lsum R fun n => (θ n (U n)).codRestrict _ fun z => LinearMap.mem_ker.2 (hθ n _ z)
  refine Module.Projective.of_split s p (LinearMap.ext fun x => Subtype.ext ?_)
  obtain ⟨N, hN⟩ := hev x.1 x.2
  have hsum : ∀ m, ∑ n ∈ Finset.range m, θ n (U n) (U n x.1) = x.1 - U m x.1 := fun m => by
    induction m with
    | zero => exact (sub_self _).symm
    | succ m ih => rw [Finset.sum_range_succ, ih, hU]; abel
  have hsupp : (s x).support ⊆ Finset.range N := fun n hn => Finset.mem_range.2 <|
    lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (hN n h)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, p, Finsupp.lsum_apply]
  rw [Finsupp.sum_of_support_subset _ hsupp _ (by simp)]
  rw [Submodule.coe_sum]
  exact (hsum N).trans (by rw [hN N le_rfl, sub_zero])

/-- A countably presented flat module has projective dimension at most one. -/
theorem hasProjectiveDimensionLE_one_of_countable {M : Type u} [AddCommGroup M] [Module R M]
    [Flat R M] {ι : Type u} {π : (ι →₀ R) →ₗ[R] M} (hπ : Function.Surjective π)
    (g : ℕ → ι →₀ R) (hg : Submodule.span R (Set.range g) = LinearMap.ker π) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have := projective_ker_of_countable hπ g hg
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk (X₁ := LinearMap.ker π) (X₂ := ι →₀ R) (X₃ := M)
      (LinearMap.ker π).subtype π π.comp_ker_subtype
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        exact fun x hx => ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 (LinearMap.ker π).injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).2 hπ }
  have h₁ : CategoryTheory.Projective (ModuleCat.of R (LinearMap.ker π)) := inferInstance
  have h₂ : CategoryTheory.Projective (ModuleCat.of R (ι →₀ R)) := inferInstance
  have : CategoryTheory.Projective S.X₁ := h₁
  have : CategoryTheory.Projective S.X₂ := h₂
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

end Module.Flat
