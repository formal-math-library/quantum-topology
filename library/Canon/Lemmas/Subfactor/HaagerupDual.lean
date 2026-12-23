import Canon.Lemmas.Semisimple.HaagerupInduced
import Canon.Lemmas.Subfactor.HaagerupPrincipal
import Canon.Lemmas.Subfactor.TopInduction

/-!
# The dual principal graph from the Haagerup fusion rules

Let `N` be a subalgebra of a complex algebra `M` with the algebraic data of a subfactor of
finite index, semisimple tensor powers and trivial centre, and let `S`, `Y` be bimodules over
`N` that satisfy, with the bimodule `M`, the Haagerup fusion rules, `S ≇ N`. Then the dual
principal graph of `N` in `M` is the second graph of the Haagerup pair.

* `Subfactor.isDualPrincipalGraph_haagerupDual_of_induction`: the statement for an induction
  (`CategoryTheory.HaagerupCount.IsInduction`) from the even bimodules over `N` to a class of
  bimodules over `M` and `N` whose members with one-dimensional endomorphisms are the simple
  sub-bimodules of the tensor powers.
* `Subfactor.isInduction_inductionTop`: tensoring with `M` on the left is such an induction, to
  the class of the induced bimodules.
* `Subfactor.isDualPrincipalGraph_haagerupDual_of_rules`: the dual principal graph from the
  fusion rules.

The four bimodules over `M` and `N` at the vertices of one colour are `M`, `M ⊗_N S`,
`M ⊗_N S ⊗_N S` and the complement of `M` in `M ⊗_N Y`
(`CategoryTheory.HaagerupCount.Rules.exists_four`); the centre of `M` is `ℂ` because the
relative commutant of `N` is (`Subfactor.exists_eq_smul_one_of_haagerupRules`).
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **The dual principal graph from an induction.** Let the even bimodules over `N` be a
Frobenius class with generator the bimodule `M`, and let `I` and `J` be functors that form an
induction from it to a class `L` of bimodules over `M` and `N`, where `J` is tensoring with `M`
over `N`, `I` maps the unit bimodule to `M`, and the members of `L` with one-dimensional
endomorphisms are, up to isomorphism, the simple sub-bimodules of the tensor powers. If the
centre of `M` is `ℂ`, the Haagerup fusion rules make the second graph of the Haagerup pair the
dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_haagerupDual_of_induction
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    {S Y : BimodCatB ℂ ↥N} (h : HaagerupCount.Rules (inclusionBimodule N) S Y)
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N)))
    (hK : (IsEvenBimodule N).IsFrobeniusClass ℂ (inclusionBimodule N))
    {L : ObjectProperty (ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ))}
    {I : BimodCatB ℂ ↥N ⥤ ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}
    {J : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) ⥤
      ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}
    (hI : HaagerupCount.IsInduction ℂ (IsEvenBimodule N) (inclusionBimodule N) L I J)
    (hJ : ∀ W, Nonempty (J.obj W ≅ bimodTensor W (inclusionBimodule N).toModuleCat))
    (hunit : Nonempty (I.obj (𝟙_ (BimodCatB ℂ ↥N)) ≅ TensorPowerSucc.bimod N ⊤ N 0))
    (hreal : ∀ W, L W → finrank ℂ (W ⟶ W) = 1 → ∃ A : SubBimodule N ⊤ N,
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧ Nonempty (A.obj ≅ W))
    (hsimple : ∀ A : SubBimodule N ⊤ N,
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 →
        L A.obj ∧ finrank ℂ (A.obj ⟶ A.obj) = 1) :
    IsDualPrincipalGraph N PointedGraph.haagerupDual := by
  obtain ⟨c, hLc, -, horth, hgram, hclos⟩ := HaagerupCount.Rules.exists_four hK h h5 hI
  have hLF : ∀ i, L (HaagerupCount.four I S c i) := by
    intro i
    fin_cases i
    · exact hI.prop_ind hK.prop_unit
    · exact hI.prop_ind (h.prop_S hK)
    · exact hI.prop_ind (hK.prop_tensor (h.prop_S hK) (h.prop_S hK))
    · exact hLc
  have h1 : ∀ i, finrank ℂ (HaagerupCount.four I S c i ⟶ HaagerupCount.four I S c i) = 1 :=
    fun i => by rw [horth, if_pos rfl]
  choose A hA hAiso using fun i => hreal _ (hLF i) (h1 i)
  have e : ∀ i, (A i).obj ≅ HaagerupCount.four I S c i := fun i => (hAiso i).some
  refine isDualPrincipalGraph_haagerupDual_of_table hEN hEl hEr b bs hb hbs hTN hTT hZ A hA
    ?_ ?_ ?_ ?_
  · rintro i j ⟨g⟩
    by_contra hij
    have h0 : finrank ℂ (HaagerupCount.four I S c i ⟶ HaagerupCount.four I S c j) = 0 := by
      rw [horth, if_neg hij]
    have h2 : finrank ℂ (HaagerupCount.four I S c i ⟶ HaagerupCount.four I S c j) =
        finrank ℂ (HaagerupCount.four I S c i ⟶ HaagerupCount.four I S c i) :=
      (Linear.homCongr ℂ (Iso.refl _) ((e j).symm ≪≫ g.symm.toModuleIso ≪≫ e i)).finrank_eq
    rw [h0, h1] at h2
    exact absurd h2 (by decide)
  · obtain ⟨u⟩ := hunit
    exact ⟨(e 0 ≪≫ u).toLinearEquiv⟩
  · rintro i R hR ⟨f, hf⟩
    obtain ⟨hLR, hR1⟩ := hsimple R hR
    obtain ⟨t⟩ := hJ (HaagerupCount.four I S c i)
    have hfin : Module.Finite ℂ (J.obj (HaagerupCount.four I S c i) ⟶ R.obj) :=
      hI.schur.finite (hI.prop_step (hLF i)) hLR
    have hne : finrank ℂ (J.obj (HaagerupCount.four I S c i) ⟶ R.obj) ≠ 0 := by
      intro h0
      have hsub : Subsingleton (J.obj (HaagerupCount.four I S c i) ⟶ R.obj) :=
        Module.finrank_zero_iff.1 h0
      apply hf
      have h3 : (t.hom ≫ (bimodTensor.mapIso (e i) (Iso.refl _)).inv) ≫ f = 0 :=
        Subsingleton.elim _ _
      rw [← cancel_epi (t.hom ≫ (bimodTensor.mapIso (e i) (Iso.refl _)).inv), h3, comp_zero]
    obtain ⟨j, ⟨g⟩⟩ := hclos i R.obj hLR hR1 hne
    exact ⟨j, ⟨(g ≪≫ (e j).symm).toLinearEquiv⟩⟩
  · intro i j
    obtain ⟨t⟩ := hJ (HaagerupCount.four I S c i)
    rw [← hgram i j]
    exact (Linear.homCongr ℂ (bimodTensor.mapIso (e i) (Iso.refl _) ≪≫ t.symm) (e j)).finrank_eq

omit hEN hEl hEr hb hbs [Fintype ι] in
/-- **Tensoring with `M` on the left is an induction** from the even bimodules over `N`, with
generator the bimodule `M`, to the induced bimodules over `M` and `N`, with tensoring with `M`
over `N` on the right as the step. -/
theorem isInduction_inductionTop (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N) :
    HaagerupCount.IsInduction ℂ (IsEvenBimodule N) (inclusionBimodule N) (IsInducedBimodule N)
      (inductionTop N) (tensorInclusionTop N) where
  schur := isSchurClass_isInducedBimodule hTN
  prop_ind hX := hX.isInducedBimodule
  prop_step hW := hW.tensorInclusionTop
  step_biprod := nonempty_tensorInclusionTop_biprod_iso N
  step_ind X := ⟨tensorInclusionTopInductionIso N X⟩
  finrank_ind {X Z} _ _ := finrank_inductionTop_hom N X Z

/-- **The dual principal graph from the fusion rules.** Let `N` be a subalgebra with trivial
centre of a non-zero complex algebra `M`, with a map `E : M → N` of bimodules over `N` and a
finite dual basis, such that the tensor powers of `M` over `N` are semisimple bimodules over
`N` and `N`, over `M` and `N` and over `M` and `M`, with scalar endomorphisms on the simple
ones. If bimodules `S` and `Y` over `N` satisfy, with the bimodule `M`, the Haagerup fusion
rules, and `S` is not isomorphic to `N`, then the second graph of the Haagerup pair is the dual
principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_haagerupDual_of_rules [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {S Y : BimodCatB ℂ ↥N} (h : HaagerupCount.Rules (inclusionBimodule N) S Y)
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N))) :
    IsDualPrincipalGraph N PointedGraph.haagerupDual :=
  isDualPrincipalGraph_haagerupDual_of_induction hEN hEl hEr b bs hb hbs hTN hTT
    (fun z hz => exists_eq_smul_one_of_haagerupRules hEN hEl hEr b bs hb hbs hNN hc h h5 z
      fun n _ => hz n)
    h h5 (isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc)
    (isInduction_inductionTop hTN) (fun _ => ⟨Iso.refl _⟩) ⟨inductionTopUnitIso N⟩
    (fun W hW h1 => by
      obtain ⟨A, hA, ⟨e⟩⟩ := hW.exists_subBimodule_iso hTN h1
      exact ⟨A, hA, ⟨e.symm⟩⟩)
    (fun A hA => ⟨A.isInducedBimodule hTN,
      A.finrank_end_obj_eq_one hA ((hTN A.1.natPred).2.2 A.2 hA)⟩)

end Subfactor
