import Canon.Lemmas.SmallIndexSubfactors.Foundations.CountFactor
import Canon.Lemmas.SmallIndexSubfactors.Foundations.IdentityFactor
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Counts
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.EvenObjects
import Canon.Lemmas.Subfactor.AsaedaHaagerupEven
import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.HaagerupDual

/-!
# The four even bimodules of the 2221 connection

Carried to bimodules over `N` by a full faithful monoidal functor, the product `G = α ᾱ` of the
2221 connection with its conjugate and the rotation `S` satisfy the bounds for the four even
objects. The case of two copies of `X` in `X ⊗ X` would write the identity of `G ⊗ G` through
fewer vertical edges from the end of an arm to the centre than there are, so there are four even
bimodules with the table of 2221.

## Main statements

* `SmallIndexSubfactors.Izumi2221.bounds_map`
* `SmallIndexSubfactors.Izumi2221.exists_evenObjects_of_functor`
-/

open CategoryTheory MonoidalCategory Limits Module Subfactor
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe v u

namespace SmallIndexSubfactors

namespace Izumi2221

section Map

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (Φ : ConnCat graph ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

omit [MonoidalCategory C] [Φ.Monoidal] in
/-- A full faithful functor keeps the numbers of morphisms, up to isomorphisms of the images. -/
theorem finrank_hom_map {d d' : ConnCat graph} {A B : C} (eA : Φ.obj d ≅ A) (eB : Φ.obj d' ≅ B) :
    finrank ℂ (A ⟶ B) = finrank ℂ (d ⟶ d') := by
  rw [← finrank_hom_congr (k := ℂ) eA eB]
  exact (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := d) (Y := d'))
    ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm

/-- The bounds hold of the images of the two connections. -/
theorem bounds_map {G : C} (e : Φ.obj algebraObj ≅ G)
    (h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1) : Bounds G (Φ.obj rotObj) := by
  let u : Φ.obj (𝟙_ (ConnCat graph)) ≅ 𝟙_ C := (Functor.Monoidal.εIso Φ).symm
  let r : Φ.obj rotObj ≅ Φ.obj rotObj := Iso.refl _
  have t : ∀ {d d' : ConnCat graph} {A B : C}, (Φ.obj d ≅ A) → (Φ.obj d' ≅ B) →
      (Φ.obj (d ⊗ d') ≅ A ⊗ B) := fun eA eB =>
    (Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso eA eB
  obtain ⟨c⟩ := nonempty_rotObj_cube_iso
  refine ⟨⟨(t (t r r) r).symm ≪≫ Φ.mapIso c ≪≫ u⟩, (finrank_hom_map Φ u e).trans h1,
    (finrank_hom_map Φ e e).trans_le hom_G_G,
    (finrank_hom_map Φ (t e e) (t e e)).trans_le hom_GG_GG,
    (finrank_hom_map Φ r e).trans hom_S_G, (finrank_hom_map Φ (t r r) e).trans hom_SS_G,
    (finrank_hom_map Φ u r).trans hom_unit_S, ?_⟩
  rw [finrank_hom_map Φ (t r e) e]
  obtain ⟨f, hf⟩ := exists_hom_ne_zero
  have := Connection.finite_hom isConnected_graph (rotObj ⊗ algebraObj) algebraObj
  exact (Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩).ne'

end Map

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (Φ : ConnCat graph ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
  [Φ.Faithful]

include hEN hEl hEr hb hbs

/-- **The four even bimodules of the connection.** -/
theorem exists_evenObjects_of_functor [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {K' : ObjectProperty (BimodCatB ℂ ↥N)} (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hΦ : ∀ d, K' (Φ.obj d)) (e : Φ.obj algebraObj ≅ inclusionBimodule N)
    (h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1) :
    ∃ T, IsEvenObjects (IsEvenBimodule N) (inclusionBimodule N) T := by
  have hB := bounds_map Φ e h1
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  -- the rotation is a summand of the square of `M`
  have hS : IsEvenBimodule N (Φ.obj rotObj) := by
    obtain ⟨⟨X, hX⟩, hne⟩ := Bounds.exists_complement hK' hB (hΦ _)
    obtain ⟨Z, -, ⟨i⟩⟩ := hK'.exists_iso_biprod (hΦ rotObj)
      (hK'.prop_tensor hK'.prop_gen hK'.prop_gen) (hX.orth 2 2) hne
    exact ((isEvenBimodule_inclusionBimodule N).tensor
      (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ i.inv, i.hom ≫ biprod.fst, by simp⟩
  obtain ⟨⟨X, hX⟩, -⟩ := Bounds.exists_complement hK hB hS
  obtain ⟨hcases, hsq⟩ := hX.sq_cases hK (isInduction_inductionTop hTN) hB.hom_GG_GG
  refine ⟨_, hX.isEvenObjects hK ?_ hsq⟩
  -- the connections through which the identity of the square factors
  let δ : Fin 4 → ConnCat graph :=
    ![𝟙_ (ConnCat graph), algebraObj, rotObj, rotObj ⊗ rotObj]
  obtain ⟨eg⟩ := hX.gen
  have hret : ∀ a, Nonempty (Retract (family (Φ.obj rotObj) X a) (Φ.obj (δ a))) := fun a =>
    match a with
    | 0 => ⟨Retract.ofIso (Functor.Monoidal.εIso Φ)⟩
    | 1 => ⟨(⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ : Retract X (𝟙_ _ ⊞ X)).trans
        (Retract.ofIso (eg.symm ≪≫ e.symm))⟩
    | 2 => ⟨Retract.refl _⟩
    | 3 => ⟨Retract.ofIso (Functor.Monoidal.μIso Φ rotObj rotObj)⟩
  let r := fun a => (hret a).some
  obtain ⟨n, idx, f, g, hsum, hw⟩ := exists_sum_comp_eq_id hK.toIsSchurClass (hX.prop_family hK)
    hX.orth (hK.prop_tensor hK.prop_gen hK.prop_gen) hsq
  let j : Φ.obj (algebraObj ⊗ algebraObj) ≅ inclusionBimodule N ⊗ inclusionBimodule N :=
    (Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso e e
  have hid : ∑ t, Φ.preimage (j.hom ≫ f t ≫ (r (idx t)).i) ≫
      Φ.preimage ((r (idx t)).r ≫ g t ≫ j.inv) = 𝟙 (algebraObj ⊗ algebraObj) := by
    refine Φ.map_injective ?_
    rw [Functor.map_sum, Φ.map_id]
    calc _ = j.hom ≫ (∑ t, f t ≫ g t) ≫ j.inv := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun t _ => by simp
      _ = 𝟙 _ := by rw [hsum]; simp
  -- five edges run from the end of an arm to the centre
  have hle := count_le_sum_of_id_eq_sum isConnected_graph _ _ hid (0 : Fin 8) (2 : Fin 8)
  rw [hw fun a => Connection.count (K := graph) (L := graph) (δ a) (0 : Fin 8) (2 : Fin 8),
    Fin.sum_univ_four, hX.hom_gen_sq hK, hX.hom_gen_sq hK, hX.hom_gen_sq hK,
    hX.hom_gen_sq hK] at hle
  simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, count_tensorObj,
    count_tensorUnit, count_algebraObj, count_rotObj] at hle
  rcases hcases with h2 | h3
  · rw [h2] at hle
    exact absurd hle (by decide +kernel)
  · exact h3

end Izumi2221

end SmallIndexSubfactors
