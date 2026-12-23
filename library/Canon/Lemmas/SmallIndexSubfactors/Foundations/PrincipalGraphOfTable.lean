import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Subfactor.AsaedaHaagerupEven
import Canon.Lemmas.Subfactor.HaagerupPrincipal

/-!
# A principal graph from the table of its even bimodules

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. An
orthonormal family of even bimodules, numbered by one colour of a graph `Γ`, whose products with
`M` are counted by the paths of length two of `Γ`, makes `Γ` the principal graph, when these
numbers determine `Γ` and the unit sits at the base.

## Main statement

* `SmallIndexSubfactors.isPrincipalGraph_of_table`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor

universe u

namespace SmallIndexSubfactors

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **A principal graph from its even bimodules.** An orthonormal family of even bimodules at the
colour `ev` of `Γ`, the one at the base being the unit, whose products with `M` are sums of
members counted by the paths of length two of `Γ`, makes `Γ` the principal graph, when these
numbers determine `Γ`. -/
theorem isPrincipalGraph_of_table
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    {K' : ObjectProperty (BimodCatB ℂ ↥N)} (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop) (hbase : ev Γ.base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ ≃ {w // ev w}) {T : κ → BimodCatB ℂ ↥N}
    (hev : ∀ a, IsEvenBimodule N (T a))
    (horth : ∀ a a', finrank ℂ (T a ⟶ T a') = if a = a' then 1 else 0)
    (hunit : Nonempty (T (v.symm ⟨Γ.base, hbase⟩) ≅ 𝟙_ (BimodCatB ℂ ↥N)))
    (hright : ∀ a, K'.HasMultiplicity ℂ T
      (fun a' => ∑ x, Γ.adj (v a).1 x * Γ.adj (v a').1 x) (T a ⊗ inclusionBimodule N))
    (hbip : ∀ w w', Γ.adj w w' ≠ 0 → (ev w ↔ ¬ ev w'))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {w // ev w} → ℕ), (∀ j, ∃ w, e j w ≠ 0) →
      (∀ w w', ∑ j, e j w * e j w' = ∑ x, Γ.adj w x * Γ.adj w' x) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j w, e j w = Γ.adj (σ j) w) :
    IsPrincipalGraph N Γ := by
  have hTK : ∀ a, K' (T a) := fun a => isEvenBimodule_le_of_isFrobeniusClass hK' (hev a)
  have hreal : ∀ a, ∃ A : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧
      Nonempty (T a ≅ SubBimodule.obj A) := fun a => by
    obtain ⟨A, hA, ⟨i⟩⟩ := exists_subBimodule_iso_of_finrank_end_eq_one hNN (hev a)
      (by rw [horth, if_pos rfl])
    exact ⟨A, hA, ⟨i.symm⟩⟩
  choose A hA hAiso using hreal
  have e : ∀ a, T a ≅ SubBimodule.obj (A a) := fun a => (hAiso a).some
  have hmul : ∀ a, K'.HasMultiplicity ℂ T (fun a' => ∑ x, Γ.adj (v a).1 x * Γ.adj (v a').1 x)
      (tensorObj (C := BimodCatB ℂ ↥N) (SubBimodule.obj (A a)) (inclusionBimodule N)) :=
    fun a => (hright a).of_iso hK'.toIsSchurClass (whiskerRightIso (e a) (inclusionBimodule N))
  obtain ⟨i₀⟩ := hunit
  obtain ⟨i₁⟩ := nonempty_unitSubBimodule_iso_unit (N := N)
  let a₀ := v.symm ⟨Γ.base, hbase⟩
  have hu : Nonempty (↥(A a₀).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2) :=
    ⟨Iso.toLinearEquiv (X := SubBimodule.obj (A a₀))
      (Y := SubBimodule.obj (unitSubBimodule N N N)) ((e a₀).symm ≪≫ i₀ ≪≫ i₁.symm)⟩
  have hstep : ∀ a (R : SubBimodule N N N), IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) R.2 →
      (∃ f : bimodTensor (A a).obj (inclusionBimodule N).toModuleCat ⟶ R.obj, f ≠ 0) →
      ∃ a', Nonempty (↥R.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A a').2) := by
    rintro a R hR ⟨f, hf⟩
    have hRK : K' (SubBimodule.obj R : BimodCatB ℂ ↥N) :=
      isEvenBimodule_le_of_isFrobeniusClass hK'
        (isEvenBimodule_subBimoduleObj (fun j => (hNN j).1) R)
    obtain ⟨a', -, ⟨i⟩⟩ := (hmul a).exists_iso_of_ne_zero hK'.toIsSchurClass hTK horth hRK
      (finrank_end_subBimodule_obj hNN R hR) f hf
    exact ⟨a', ⟨Iso.toLinearEquiv (X := SubBimodule.obj R) (Y := SubBimodule.obj (A a'))
      (i ≪≫ e a')⟩⟩
  have := (hNN 0).1
  refine Exists.elim (exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hNN hNT Γ ev
    (fun w => A (v.symm w)) (fun w => hA _) ?_ ?_ ?_ ?_ hbip hrigid) ?_
  · rintro w w' ⟨g⟩
    by_contra hne
    have h1 : finrank ℂ (T (v.symm w) ⟶ T (v.symm w')) =
        finrank ℂ (T (v.symm w) ⟶ T (v.symm w)) :=
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _)
        (e _ ≪≫ g.symm.toModuleIso ≪≫ (e _).symm)
    rw [horth, horth, if_pos rfl, if_neg fun h => hne (v.symm.injective h)] at h1
    exact zero_ne_one h1
  · rintro ⟨k, S⟩ (hk : k = 1) hS
    subst hk
    obtain ⟨a', ha'⟩ := hstep a₀ ⟨1, S⟩ hS
      (SubBimodule.exists_hom_ne_zero_of_unit (A a₀) hu S hS)
    exact ⟨v a', by rw [Equiv.symm_apply_apply]; exact ha'⟩
  · intro w R hR hf
    obtain ⟨a', ha'⟩ := hstep (v.symm w) R hR hf
    exact ⟨v a', by rw [Equiv.symm_apply_apply]; exact ha'⟩
  · intro w w'
    obtain ⟨a, rfl⟩ := v.surjective w
    obtain ⟨a', rfl⟩ := v.surjective w'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ((hmul a).finrank_hom hK'.toIsSchurClass hTK horth
      ((ObjectProperty.HasMultiplicity.single (k := ℂ) hTK a').of_iso hK'.toIsSchurClass
        (e a'))).trans ?_
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  · rintro X ⟨hX, hXe⟩
    refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
    rw [show X Γ.base = Sum.inl (A (v.symm ⟨Γ.base, hbase⟩)) from hXe ⟨Γ.base, hbase⟩]
    exact hu

end SmallIndexSubfactors
