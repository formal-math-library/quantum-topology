import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Semisimple.HaagerupTable
import Canon.Lemmas.Subfactor.HaagerupRecognition

/-!
# The principal graph from the Haagerup fusion rules

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index,
semisimple tensor powers and trivial centre, and let `S`, `Y` be bimodules over `N` that
satisfy, with the bimodule `M`, the Haagerup fusion rules, `S ≇ N`. Then the relative commutant
of `N` in `M` is `ℂ` and the principal graph of `N` in `M` is the first Haagerup graph.

## Main statements

* `Subfactor.exists_eq_smul_one_of_haagerupRules`: the relative commutant is `ℂ`.
* `Subfactor.isPrincipalGraph_haagerup_of_rules`: the principal graph is the first graph of the
  Haagerup pair.

The even bimodules form a Frobenius class, so the six bimodules `S^g`, `S^g ⊗ Y` have
one-dimensional endomorphisms, no non-zero maps between two of them, and their products with
`M` are direct sums of them with the multiplicities `HaagerupGram.evenMatrix (Fin 3)`. Each of
the six is realised as a simple sub-bimodule of a tensor power, and the recognition of the graph
from such a table (`Subfactor.isPrincipalGraph_haagerup_of_table`) applies.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module

universe u

/-- A member with one-dimensional endomorphisms that receives a non-zero morphism from an object
with multiplicities is isomorphic to a member of the family that occurs in it. -/
theorem CategoryTheory.ObjectProperty.HasMultiplicity.exists_iso_of_ne_zero {k : Type*} [Field k]
    {C : Type*} [Category C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
    {K : ObjectProperty C} (hK : K.IsSchurClass k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → C} (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0) {n : ι → ℕ} {Z : C}
    (h : K.HasMultiplicity k T n Z) {W : C} (hW : K W) (hW1 : finrank k (W ⟶ W) = 1)
    (f : Z ⟶ W) (hf : f ≠ 0) : ∃ a, n a ≠ 0 ∧ Nonempty (W ≅ T a) :=
  haveI := hK.finite h.1 hW
  h.exists_iso hK hT horth hW hW1 (Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩).ne'

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **No central vectors.** Under the Haagerup fusion rules the relative commutant of `N` in
`M` consists of the scalars. -/
theorem exists_eq_smul_one_of_haagerupRules [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {S Y : BimodCatB ℂ ↥N} (h : HaagerupCount.Rules (inclusionBimodule N) S Y)
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N))) (x : M) (hx : ∀ n ∈ N, n * x = x * n) :
    ∃ c : ℂ, x = c • (1 : M) := by
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  refine exists_eq_smul_one_of_finrank_unit_hom ?_ x hx
  obtain ⟨e⟩ := h.gen
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl (𝟙_ (BimodCatB ℂ ↥N))) e,
    hK.toIsSchurClass.finrank_hom_biprod hK.prop_unit (h.prop_Y hK) hK.prop_unit,
    hK.finrank_end_unit, h.finrank_unit_hom_eq_zero hK h5]

/-- **The principal graph from the fusion rules.** -/
theorem isPrincipalGraph_haagerup_of_rules [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {S Y : BimodCatB ℂ ↥N} (h : HaagerupCount.Rules (inclusionBimodule N) S Y)
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N))) :
    IsPrincipalGraph N PointedGraph.haagerup := by
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have hKS := hK.toIsSchurClass
  have hBK : ∀ u, IsEvenBimodule N (HaagerupCount.six S Y u) := h.prop_six hK
  have horth : ∀ u v, finrank ℂ (HaagerupCount.six S Y u ⟶ HaagerupCount.six S Y v) =
      if u = v then 1 else 0 := h.finrank_six_hom_six hK h5
  -- the six bimodules as simple sub-bimodules of tensor powers
  have hreal : ∀ u, ∃ A : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧
      Nonempty (HaagerupCount.six S Y u ≅ SubBimodule.obj A) := fun u => by
    obtain ⟨A, hA, ⟨i⟩⟩ := exists_subBimodule_iso_of_finrank_end_eq_one hNN (hBK u)
      (by rw [horth, if_pos rfl])
    exact ⟨A, hA, ⟨i.symm⟩⟩
  choose A hA hAiso using hreal
  have e : ∀ u, HaagerupCount.six S Y u ≅ SubBimodule.obj (A u) := fun u => (hAiso u).some
  -- the products with the generator
  have hmul : ∀ u, (IsEvenBimodule N).HasMultiplicity ℂ (HaagerupCount.six S Y)
      (fun a => HaagerupGram.evenMatrix (Fin 3) a u)
      (tensorObj (C := BimodCatB ℂ ↥N) (SubBimodule.obj (A u)) (inclusionBimodule N)) :=
    fun u => (h.hasMultiplicity_tensor_gen hK u).of_iso hKS
      (whiskerRightIso (e u) (inclusionBimodule N))
  refine isPrincipalGraph_haagerup_of_table hEN hEl hEr b bs hb hbs hNN hNT A hA ?_ ?_ ?_ ?_
  · rintro u u' ⟨g⟩
    by_contra hne
    have h1 : finrank ℂ (HaagerupCount.six S Y u ⟶ HaagerupCount.six S Y u') =
        finrank ℂ (HaagerupCount.six S Y u ⟶ HaagerupCount.six S Y u) :=
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _)
        (e u' ≪≫ g.symm.toModuleIso ≪≫ (e u).symm)
    rw [horth, horth, if_neg hne, if_pos rfl] at h1
    exact zero_ne_one h1
  · obtain ⟨e'⟩ := nonempty_unitSubBimodule_iso_unit (N := N)
    exact ⟨Iso.toLinearEquiv (X := SubBimodule.obj (A (Sum.inl 0)))
      (Y := SubBimodule.obj (unitSubBimodule N N N)) ((e (Sum.inl 0)).symm ≪≫ e'.symm)⟩
  · rintro u T hT ⟨f, hf⟩
    have hTK : IsEvenBimodule N (SubBimodule.obj T : BimodCatB ℂ ↥N) :=
      isEvenBimodule_subBimoduleObj (fun j => (hNN j).1) T
    obtain ⟨a, -, ⟨i⟩⟩ := (hmul u).exists_iso_of_ne_zero hKS hBK horth hTK
      (finrank_end_subBimodule_obj hNN T hT) f hf
    exact ⟨a, ⟨Iso.toLinearEquiv (X := SubBimodule.obj T) (Y := SubBimodule.obj (A a))
      (i ≪≫ e a)⟩⟩
  · intro u u'
    have h1 := (hmul u).finrank_hom hKS hBK horth
      ((ObjectProperty.HasMultiplicity.single (k := ℂ) hBK u').of_iso hKS (e u'))
    refine h1.trans ?_
    rw [Finset.sum_eq_single u' (fun a _ ha => by rw [Pi.single_eq_of_ne ha, mul_zero])
      (fun hu => absurd (Finset.mem_univ u') hu), Pi.single_eq_same, mul_one]
    -- the matrix is symmetric
    rcases u with i | i <;> rcases u' with j | j <;>
      simp only [HaagerupGram.evenMatrix_inl_inl, HaagerupGram.evenMatrix_inl_inr,
        HaagerupGram.evenMatrix_inr_inl, HaagerupGram.evenMatrix_inr_inr, eq_comm (a := i)]

end Subfactor
