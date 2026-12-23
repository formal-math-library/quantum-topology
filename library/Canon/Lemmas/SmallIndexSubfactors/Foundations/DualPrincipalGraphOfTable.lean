import Canon.Lemmas.Subfactor.HaagerupDual

/-!
# A dual principal graph from the table of its bimodules over `M` and `N`

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. A family
of simple bimodules over `M` and `N`, numbered by one colour of a graph `Γ`, closed under
tensoring with `M`, whose numbers of maps are counted by the paths of length two of `Γ`, makes
`Γ` the dual principal graph, when these numbers determine `Γ`.

## Main statement

* `SmallIndexSubfactors.isDualPrincipalGraph_of_table`
-/

open CategoryTheory TensorProduct Module ModuleCat.Algebra Subfactor

universe u

namespace SmallIndexSubfactors

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **A dual principal graph from its bimodules over `M` and `N`.** Simple bimodules for one
colour of `Γ`, the one at `v₁` being `M`, closed under tensoring with `M`, with the paths of
length two of `Γ` as numbers of maps, make `Γ` the dual principal graph, when these numbers
determine `Γ` and only the base vertex is joined to no vertex of that colour but `v₁`. -/
theorem isDualPrincipalGraph_of_table
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop)
    (A : {v // ev v} → SubBimodule N ⊤ N)
    (hA : ∀ w, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (A w).2)
    (hAinj : ∀ w w', Nonempty (↥(A w).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2) →
      w = w')
    (v₁ : {v // ev v})
    (g : ↥(A v₁).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1)
    (hstep : ∀ w (R : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) R.2 →
      (∃ f : bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ R.obj, f ≠ 0) →
      ∃ w', Nonempty (↥R.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2))
    (hgram : ∀ w w',
      Module.finrank ℂ (bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ (A w').obj) =
        ∑ x, Γ.adj w.1 x * Γ.adj w'.1 x)
    (hbip : ∀ v w, Γ.adj v w ≠ 0 → (ev v ↔ ¬ ev w))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {v // ev v} → ℕ), (∀ j, ∃ v, e j v ≠ 0) →
      (∀ v v', ∑ j, e j v * e j v' = ∑ w, Γ.adj v w * Γ.adj v' w) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j v, e j v = Γ.adj (σ j) v)
    (hkey : ∀ w, ¬ ev w → (∀ x : {v // ev v}, x ≠ v₁ → Γ.adj w x = 0) → w = Γ.base) :
    IsDualPrincipalGraph N Γ := by
  have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
    haveI := hA v₁
    IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
      (N := ↥(A v₁).2) g.symm
  have hnt : Nontrivial M := by
    have : Nontrivial (TensorPowerSucc N 0) :=
      IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)
    exact (TensorPowerSucc.zeroEquiv N).symm.toEquiv.nontrivial
  have := (hTT 0).1
  refine Exists.elim (exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hTN hTT
    Γ ev A hA hAinj ?_ hstep hgram hbip hrigid) ?_
  · rintro ⟨k, S⟩ (hk : k = 1) hS
    subst hk
    refine ⟨v₁, ?_⟩
    have hS' : S = ⊤ := by
      rcases hs1.toIsSimpleOrder.eq_bot_or_eq_top S with h | h
      · exfalso
        subst h
        have := IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1))
        exact not_subsingleton
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)) inferInstance
      · exact h
    exact ⟨((LinearEquiv.ofEq _ _ hS').trans Submodule.topEquiv).trans g.symm⟩
  · rintro X ⟨hX, hXe⟩
    refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
    obtain ⟨w, hw⟩ := hX.2.2.1 (Sum.inr (unitSubBimodule N ⊤ ⊤))
      (isSimpleModule_unitSubBimodule_top_top hZ)
    have hwev : ¬ ev w := fun hmem => by
      rw [hXe ⟨w, hmem⟩] at hw
      exact hw
    have hw0 : w = Γ.base := hkey w hwev fun x hx => by
      rw [hX.2.2.2 w x.1, ← Label.edges_congr hw, hXe x, edges_unitSubBimodule_top_inl]
      have hne : ¬ Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) := fun ⟨g'⟩ => hx (hAinj v₁ x ⟨g.trans g'⟩).symm
      have := hA x
      have hsub : Subsingleton (TensorPower N 1 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) :=
        ⟨fun f f' => (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f).trans
          (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f').symm⟩
      exact Module.finrank_zero_of_subsingleton
    subst hw0
    exact Label.iso_symm hw

end SmallIndexSubfactors
