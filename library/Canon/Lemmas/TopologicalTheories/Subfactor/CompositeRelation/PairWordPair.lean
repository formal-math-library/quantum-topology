/-
A composite pair of even bimodules is a pair that gives word data.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.CompositePair
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenWordData
import Canon.Lemmas.TensorCat.FullSubcategory

/-!
# From composite pairs to word data

A composite pair in the class of even bimodules, with the right rank as dimension and `δ = φ`, is
a pair of even bimodules that gives word data: a class of simple objects that contains the unit
and is closed under the constituents of products with `g` and `τ` contains the constituents of
every power of `g ⊞ τ`, hence every class.

## Main results

* `FarTopology.Subfactor.IsCompositePair.isWordPair`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite Module
open TensorCat Subfactor CategoryTheory.Semisimple

noncomputable section

universe u

namespace FarTopology.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] [Nontrivial M] {N : Subalgebra ℂ M}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A non-zero map into a product sees a non-zero constituent of the right factor. -/
theorem exists_finrank_hom_tensor_ne_zero {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [IsLocallyFinite ℂ C] [IsSemisimple C]
    {b A Y : C} {f : b ⟶ A ⊗ Y} (hf : f ≠ 0) :
    ∃ a : SimpleClass C, finrank ℂ (a.out ⟶ Y) ≠ 0 ∧ ∃ f' : b ⟶ A ⊗ a.out, f' ≠ 0 := by
  set D := classDecomposition Y
  by_contra hcon
  push Not at hcon
  refine hf ?_
  have hz : ∀ j, f ≫ A ◁ D.π j = 0 := fun j => by
    refine hcon (D.idx j) ?_ _
    have := IsLocallyFinite.finite_hom (k := ℂ) (D.idx j).out Y
    intro h0
    have : Subsingleton ((D.idx j).out ⟶ Y) := finrank_zero_iff.1 h0
    refine id_nonzero (D.idx j).out ?_
    rw [← D.ι_π j, Subsingleton.elim (D.ι j) 0, zero_comp]
  calc f = f ≫ A ◁ (∑ j, D.π j ≫ D.ι j) := by rw [D.total, whiskerLeft_id, Category.comp_id]
    _ = ∑ j, (f ≫ A ◁ D.π j) ≫ A ◁ D.ι j := by
        rw [whiskerLeft_sum, Preadditive.comp_sum]
        simp only [whiskerLeft_comp, Category.assoc]
    _ = 0 := by simp only [hz, zero_comp, Finset.sum_const_zero]

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) (tr : M →ₗ[ℂ] ℂ)
  (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
  (hNN : TensorPowerSucc.IsSchurSemisimple N N N)

include hEN hEl hEr hb hbs hc hNN in
/-- **A composite pair gives a word pair.** -/
theorem IsCompositePair.isWordPair {Mo T g τ : BimodCatB ℂ ↥N}
    (h : IsCompositePair ℂ (IsEvenBimodule N) (rightRank (TensorPowerSucc.traceRestrict N tr))
      Real.goldenRatio Mo T g τ) :
    IsWordPair tr (⟨g, h.selfAdjoint_g.prop⟩ : EvenBimod N) ⟨τ, h.selfAdjoint_tau.prop⟩ := by
  obtain ⟨hT, hS⟩ := isTensor_isSemisimple_bimodClass N (IsEvenBimodule N)
    (isEvenBimodule_le_summandOfPowers N) (isEvenBimodule_inclusionBimodule N) hEN hEl hEr b bs hb
    hbs hNN hc
  have : IsTensor ℂ (EvenBimod N) := hT
  have : IsSemisimple (EvenBimod N) := hS
  have : MonoidalPreadditive (EvenBimod N) :=
    inferInstanceAs (MonoidalPreadditive (IsEvenBimodule N).FullSubcategory)
  set g' : EvenBimod N := ⟨g, h.selfAdjoint_g.prop⟩
  set τ' : EvenBimod N := ⟨τ, h.selfAdjoint_tau.prop⟩
  have hhom : ∀ X Y : EvenBimod N, finrank ℂ (X ⟶ Y) = finrank ℂ (X.obj ⟶ Y.obj) :=
    fun (X Y : (IsEvenBimodule N).FullSubcategory) =>
      (InducedCategory.homLinearEquiv (R := ℂ) (X := X) (Y := Y)).finrank_eq
  refine
    { simple_g := simple_of_finrank_end_eq_one ℂ g' ((hhom g' g').trans h.finrank_end_g)
      simple_τ := simple_of_finrank_end_eq_one ℂ τ' ((hhom τ' τ').trans h.finrank_end_tau)
      dual_g := ?_
      dual_τ := ?_
      g_ne := ?_
      g_sq := ?_
      τ_sq := fun Z => ?_
      rank_g := h.dim_g
      rank_τ := h.dim_tau
      generated := fun S h1 hg hτ => ?_ }
  · obtain ⟨p⟩ := h.exactPairing_g
    exact ⟨(IsEvenBimodule N).exactPairingFullSubcategory g' g'⟩
  · obtain ⟨p⟩ := h.exactPairing_tau
    exact ⟨(IsEvenBimodule N).exactPairingFullSubcategory τ' τ'⟩
  · refine ⟨fun e => ?_⟩
    have := h.finite h.prop_unit h.selfAdjoint_g.prop
    have : Subsingleton (𝟙_ (BimodCatB ℂ ↥N) ⟶ g) := finrank_zero_iff.1 h.finrank_unit_hom_g
    have h0 : e.inv = 0 :=
      ObjectProperty.hom_ext _ (Subsingleton.elim (α := 𝟙_ (BimodCatB ℂ ↥N) ⟶ g) _ _)
    have hs : Simple g' := simple_of_finrank_end_eq_one ℂ g' ((hhom g' g').trans h.finrank_end_g)
    exact id_nonzero g' (by rw [← e.hom_inv_id, h0, comp_zero])
  · obtain ⟨e⟩ := h.g_tensor_g
    exact ⟨(IsEvenBimodule N).isoMk e⟩
  · obtain ⟨e⟩ := h.tau_tensor_tau
    rw [hhom, hhom, hhom]
    exact (ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl Z.obj) e).trans
      (h.finrank_hom_biprod h.prop_unit h.selfAdjoint_tau.prop Z.property)
  · refine Set.eq_univ_of_forall fun a => ?_
    let G : EvenBimod N := ⟨g ⊞ τ, h.prop_biprod h.selfAdjoint_g.prop h.selfAdjoint_tau.prop⟩
    let pg : G ⟶ g' := ObjectProperty.homMk biprod.fst
    let pτ : G ⟶ τ' := ObjectProperty.homMk biprod.snd
    let ig : g' ⟶ G := ObjectProperty.homMk biprod.inl
    let iτ : τ' ⟶ G := ObjectProperty.homMk biprod.inr
    have htot : pg ≫ ig + pτ ≫ iτ = 𝟙 G := ObjectProperty.hom_ext _ biprod.total
    have hne : ∀ {X Y : EvenBimod N} {f : X ⟶ Y}, f ≠ 0 → finrank ℂ (X ⟶ Y) ≠ 0 := by
      intro X Y f hf h0
      have := IsLocallyFinite.finite_hom (k := ℂ) X Y
      have : Subsingleton (X ⟶ Y) := finrank_zero_iff.1 h0
      exact hf (Subsingleton.elim f 0)
    have hpow : ∀ (n : ℕ) (c : SimpleClass (EvenBimod N)),
        finrank ℂ (c.out ⟶ (fun Y : EvenBimod N => G ⊗ Y)^[n] (𝟙_ (EvenBimod N))) ≠ 0 → c ∈ S := by
      intro n
      induction n with
      | zero =>
        intro c hc
        refine h1 c ?_
        rw [Function.iterate_zero_apply] at hc
        have := IsLocallyFinite.finite_hom (k := ℂ) c.out (𝟙_ (EvenBimod N))
        obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hc)
        have : Simple (𝟙_ (EvenBimod N)) :=
          simple_of_finrank_end_eq_one ℂ _ ((hhom _ _).trans h.finrank_end_unit)
        let := IsLocallyFinite.toAbelian ℂ (EvenBimod N)
        have := isIso_of_hom_simple hf
        exact ⟨asIso f⟩
      | succ n ih =>
        intro c hc
        rw [Function.iterate_succ_apply'] at hc
        have := IsLocallyFinite.finite_hom (k := ℂ) c.out
          (G ⊗ (fun Y : EvenBimod N => G ⊗ Y)^[n] (𝟙_ (EvenBimod N)))
        obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hc)
        obtain ⟨d, hd, f', hf'⟩ := exists_finrank_hom_tensor_ne_zero hf
        have hdS := ih d hd
        by_cases h2 : f' ≫ pg ▷ d.out = 0
        · refine hτ d hdS c (hne (f := f' ≫ pτ ▷ d.out) fun h3 => hf' ?_)
          calc f' = f' ≫ (pg ≫ ig + pτ ≫ iτ) ▷ d.out := by
                rw [htot, id_whiskerRight, Category.comp_id]
            _ = (f' ≫ pg ▷ d.out) ≫ ig ▷ d.out + (f' ≫ pτ ▷ d.out) ≫ iτ ▷ d.out := by
                simp only [MonoidalPreadditive.add_whiskerRight, comp_whiskerRight,
                  Preadditive.comp_add, Category.assoc]
            _ = 0 := by rw [h2, h3, zero_comp, zero_comp, add_zero]
        · exact hg d hdS c (hne h2)
    have hiter : ∀ n, ((fun Y : EvenBimod N => G ⊗ Y)^[n] (𝟙_ (EvenBimod N))).obj =
        (fun Y : BimodCatB ℂ ↥N => (g ⊞ τ) ⊗ Y)^[n] (𝟙_ (BimodCatB ℂ ↥N)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    obtain ⟨J, hJ, m, ⟨R⟩⟩ := h.generated _ a.out.property
    have hex : ∃ j, R.i ≫ biproduct.π _ j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : R.i = 0 := biproduct.hom_ext _ _ fun j => by rw [hcon j, zero_comp]
      exact id_nonzero a.out ((EvenBimod.hom_eq_zero_iff _).1 (by
        show 𝟙 a.out.obj = 0
        rw [← R.retract, h0, zero_comp]))
    obtain ⟨j, hj⟩ := hex
    refine hpow (m j) a (hne (f := ObjectProperty.homMk
      ((R.i ≫ biproduct.π _ j) ≫ eqToHom (hiter (m j)).symm)) fun h0 => hj ?_)
    have h3 : (R.i ≫ biproduct.π _ j) ≫ eqToHom (hiter (m j)).symm = 0 :=
      (EvenBimod.hom_eq_zero_iff _).2 h0
    have h4 := congrArg (fun f => f ≫ eqToHom (hiter (m j))) h3
    simpa using h4

end FarTopology.Subfactor
