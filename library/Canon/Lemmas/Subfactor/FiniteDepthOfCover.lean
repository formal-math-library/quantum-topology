import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.HaagerupLabels
import Canon.Lemmas.Subfactor.LabelRecognition
import Canon.Lemmas.Subfactor.FiniteIndexModule

/-!
# Finite depth from finitely many simple bimodules over `N`

Let `N` be a subalgebra of a complex algebra `M` with the algebraic data of a subfactor of finite
index: a map `E : M → N` of bimodules over `N` with a finite dual basis, semisimple tensor powers
`M ⊗_N ⋯ ⊗_N M` whose simple sub-bimodules have only scalar endomorphisms, and trivial centre of
`N`. If the simple sub-bimodules over `N` of the tensor powers fall into finitely many
isomorphism classes, then `N` has finite depth in `M`: the principal graph is the finite graph of
all classes of simple sub-bimodules over `N` and `N`, and over `N` and `M`.

## Main statements

* `Subfactor.isSimpleModule_unitSubBimodule`: the sub-bimodule `N` of `M` is simple.
* `Subfactor.exists_isPrincipalGraph_of_cover`: from finitely many simple sub-bimodules over `N`,
  no two of them isomorphic, that contain every simple sub-bimodule up to isomorphism, a pointed
  graph on a finite type that is the principal graph.
* `Subfactor.isFiniteDepth_of_finite_cover`: finite depth from finitely many bimodules over `N`
  that contain every simple sub-bimodule of a tensor power up to isomorphism.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite Module

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- The sub-bimodule `N` of `M` is a simple bimodule over `N`, when the tensor powers are
semisimple with scalar endomorphisms on their simple sub-bimodules and the centre of `N` is
`ℂ`. -/
theorem isSimpleModule_unitSubBimodule [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N)) :
    IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (unitSubBimodule N N N).2 := by
  obtain ⟨⟨k, S⟩, hS, ⟨e⟩⟩ := exists_subBimodule_iso_of_finrank_end_eq_one hNN
    (isEvenBimodule_unit N) (finrank_end_unit_eq_one hc)
  obtain ⟨e'⟩ := nonempty_unitSubBimodule_iso_unit (N := N)
  have g : ↥(unitSubBimodule N N N).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥S :=
    Iso.toLinearEquiv (X := SubBimodule.obj (unitSubBimodule N N N))
      (Y := SubBimodule.obj ⟨k, S⟩) (e' ≪≫ e.symm)
  have : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥S := hS
  exact IsSimpleModule.congr (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := ↥(unitSubBimodule N N N).2)
    (N := ↥S) g

section Count

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
  (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)

include hEN hEl hEr hb hbs hNN hNT

/-- **The principal graph from a finite list of the simple sub-bimodules over `N`.** Let `A i`
be finitely many simple sub-bimodules over `N` of the tensor powers, no two of them isomorphic,
such that every simple sub-bimodule over `N` of a tensor power is isomorphic to one of them, the
unit sub-bimodule `N` being isomorphic to `A i₀`. Then some pointed graph on `Fin n ⊕ Fin m` is
the principal graph of `N` in `M`. -/
theorem exists_isPrincipalGraph_of_cover {n : ℕ} (A : Fin n → SubBimodule N N N)
    (hA : ∀ i, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (A i).2)
    (hAinj : ∀ i i', Nonempty (↥(A i).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i').2) → i = i')
    (hAcov : ∀ T : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ i, Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2))
    (i₀ : Fin n)
    (hi₀ : Nonempty (↥(A i₀).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2)) :
    ∃ (m : ℕ) (Γ : PointedGraph (Fin n ⊕ Fin m)), IsPrincipalGraph N Γ := by
  obtain ⟨m, R, hR, hRinj, hRcov⟩ :=
    SubBimodule.exists_fin_representatives hEN hEl hEr b bs hb hbs hNN hNT A hAcov
  -- the graph of all simple sub-bimodules, labelled by the two families
  let X : Fin n ⊕ Fin m → Label N N := Sum.elim (fun i => Sum.inl (A i)) (fun j => Sum.inr (R j))
  let Γ : PointedGraph (Fin n ⊕ Fin m) :=
    { adj := fun x y => (X x).edges (X y)
      adj_comm := fun x y => Label.edges_comm _ _
      base := Sum.inl i₀ }
  refine ⟨m, Γ, finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, ⟨?_, ?_, ?_, fun _ _ => rfl⟩, hi₀⟩
  · rintro (i | j)
    · exact hA i
    · exact hR j
  · rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (hAinj i i' h)
    · exact h.elim
    · exact h.elim
    · exact congrArg Sum.inr (hRinj j j' h)
  · rintro (T | R') hL
    · obtain ⟨i, hi⟩ := hAcov T hL
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := hRcov R' hL
      exact ⟨Sum.inr j, hj⟩

/-- **Finite depth from finitely many simple bimodules.** Let `N` be a subalgebra of a non-zero
complex algebra `M` with a map `E : M → N` of bimodules over `N` and a finite dual basis, whose
tensor powers are finitely generated semisimple bimodules over `N` and `N`, and over `N` and `M`,
with only scalar endomorphisms on their simple sub-bimodules, and let the centre of `N` be `ℂ`.
If finitely many bimodules `Z i` over `N` are such that every simple sub-bimodule over `N` of a
tensor power is isomorphic to one of them, then `N` has finite depth in `M`. -/
theorem isFiniteDepth_of_finite_cover [Nontrivial M]
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {κ : Type*} [Finite κ] (Z : κ → BimodCatB ℂ ↥N)
    (hZ : ∀ T : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ i, Nonempty ((SubBimodule.obj T : BimodCatB ℂ ↥N) ≅ Z i)) :
    IsFiniteDepth N := by
  -- one simple sub-bimodule for each `Z i` that is isomorphic to one
  let I₀ : Type _ := {i : κ // ∃ T : SubBimodule N N N,
    IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 ∧ Nonempty ((SubBimodule.obj T : BimodCatB ℂ ↥N) ≅ Z i)}
  choose A₀ hA₀ hA₀Z using fun i : I₀ => i.2
  have e₀ : ∀ i : I₀, (SubBimodule.obj (A₀ i) : BimodCatB ℂ ↥N) ≅ Z i.1 := fun i => (hA₀Z i).some
  -- representatives of their isomorphism classes
  let r : Setoid I₀ :=
    { r := fun i i' => Nonempty (↥(A₀ i).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A₀ i').2)
      iseqv := ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨g⟩ => ⟨g.symm⟩,
        fun ⟨g⟩ ⟨g'⟩ => ⟨g.trans g'⟩⟩ }
  obtain ⟨n, c, hc1, hc2⟩ := Canon.exists_fin_representatives r
  have hcov : ∀ T : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ j, Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A₀ (c j)).2) := fun T hT => by
    obtain ⟨i, ⟨e⟩⟩ := hZ T hT
    obtain ⟨j, ⟨g⟩⟩ := hc2 ⟨i, T, hT, ⟨e⟩⟩
    exact ⟨j, ⟨(Iso.toLinearEquiv (X := SubBimodule.obj T)
      (Y := SubBimodule.obj (A₀ ⟨i, T, hT, ⟨e⟩⟩)) (e ≪≫ (e₀ ⟨i, T, hT, ⟨e⟩⟩).symm)).trans g⟩⟩
  obtain ⟨i₀, ⟨g₀⟩⟩ := hcov (unitSubBimodule N N N) (isSimpleModule_unitSubBimodule hNN hc)
  obtain ⟨m, Γ, hΓ⟩ := exists_isPrincipalGraph_of_cover hEN hEl hEr b bs hb hbs hNN hNT
    (fun j => A₀ (c j)) (fun j => hA₀ (c j)) hc1 hcov i₀ ⟨g₀.symm⟩
  exact ⟨Fin n ⊕ Fin m, inferInstance, Γ, hΓ⟩

end Count

end Subfactor
