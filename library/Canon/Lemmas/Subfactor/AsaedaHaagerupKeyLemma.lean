import Canon.Lemmas.Semisimple.AsaedaHaagerupAbsorb
import Canon.Lemmas.Semisimple.AsaedaHaagerupBounds
import Canon.Lemmas.Semisimple.AsaedaHaagerupNine
import Canon.Lemmas.Semisimple.AsaedaHaagerupTable
import Canon.Lemmas.Subfactor.AsaedaHaagerupDual
import Canon.Lemmas.Subfactor.AsaedaHaagerupEven
import Canon.Lemmas.Subfactor.AsaedaHaagerupPrincipal
import Canon.Lemmas.Subfactor.AsaedaHaagerupTemperleyLieb
import Canon.Lemmas.Subfactor.TraceFrobenius

/-!
# The key lemma for index `(5 + √17) / 2`: from the dimensions to the two graphs

Let `N` be a subalgebra of a complex algebra `M` with the algebraic data of a subfactor of index
`r`, where `r ^ 2 = 5 r - 2`, and let `S` be a bimodule over `N` with `S ⊗ S ≅ N`. The
principal graph and the dual principal graph of `N` in `M` are the two graphs of the
Asaeda–Haagerup pair as soon as the spaces of maps of bimodules between the tensor words in `M`
and `S` of `CategoryTheory.AsaedaHaagerupCount.Bounds` have the dimensions listed there.

* `CategoryTheory.AsaedaHaagerupCount.exists_nine_tables`: in a Frobenius class, the
  Temperley–Lieb structure of the generator `G` and the numbers of `Bounds` give nine simple
  objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S`, pairwise without morphisms, whose products
  with `G` on either side are sums of them with the multiplicities of the two tables.
* `Subfactor.isPrincipalGraph_asaedaHaagerup_of_bounds`: the two graphs, when `S` lies in a
  Frobenius class of bimodules over `N` with generator the bimodule `M`.
* `Subfactor.isPrincipalGraph_asaedaHaagerup_of_functor`: the two graphs, when the bimodules
  `M` and `S` are the images of objects `m`, `s` under a full faithful linear monoidal functor
  from a category with finite-dimensional spaces of morphisms and a non-degenerate trace; the
  dimensions are then those of the spaces of morphisms of that category.

The nine objects and their right table give the principal graph by the bipartite description of
the even bimodules; the left table and the induction `X ↦ M ⊗_N X` give the dual one.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory.AsaedaHaagerupCount

open Subfactor.AsaedaHaagerupGram (rightTable leftTable)

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {K : ObjectProperty C} {G S Y Z V V' : C}

/-- **The nine objects with their two tables.** In a Frobenius class with generator `G` that
contains an object `S` with `S ⊗ S ≅ 𝟙`, the Temperley–Lieb structure of `G` and the numbers
`Bounds k G S` give an object `R` such that the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S,
Y S` belong to the class, have one-dimensional endomorphisms and no non-zero morphisms between
two of them, and their products with `G` on the right and on the left are the direct sums of
them with the multiplicities of the two tables. -/
theorem exists_nine_tables (hK : K.IsFrobeniusClass k G) (hS : K S)
    (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C)) (hTL : TemperleyLieb k K G Y Z V V') (hB : Bounds k G S) :
    ∃ R : C, (∀ a, K (nine S Y Z R a)) ∧
      (∀ a b, finrank k (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0) ∧
      (∀ a, K.HasMultiplicity k (nine S Y Z R) (fun b => rightTable b a)
        (nine S Y Z R a ⊗ G)) ∧
      ∀ a, K.HasMultiplicity k (nine S Y Z R) (fun b => leftTable b a)
        (G ⊗ nine S Y Z R a) := by
  obtain ⟨R, hN⟩ := exists_nine hK hS hSS hTL hB
  obtain ⟨hSR, hRS, hV, hV'⟩ := nine_absorb hK hS hSS hTL hN
  exact ⟨R, prop_nine hK hS hTL hN, hN.orth,
    hasMultiplicity_nine_tensor_gen hK hS hSS hTL hN hSR hRS hV hV',
    hasMultiplicity_gen_tensor_nine hK hS hSS hTL hN hSR hRS hV hV'⟩

end CategoryTheory.AsaedaHaagerupCount

namespace Subfactor

open CategoryTheory.AsaedaHaagerupCount
open Subfactor.AsaedaHaagerupGram (rightTable leftTable)

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **The key lemma for index `(5 + √17) / 2`, algebraic form.** Let `N` be a subalgebra of
`M` with the algebraic data of a subfactor of index `r`, where `r ^ 2 = 5 r - 2`: a map
`E : M → N` of bimodules over `N` with a finite dual basis `b`, `bs` with `∑ j, b j * bs j = r`,
a trace `tr` of `M` preserved by `E`, tensor powers that are semisimple with positive ranks, and
the centre of `N` equal to `ℂ`. Let `S` be a bimodule over `N` with `S ⊗ S ≅ N` in a Frobenius
class `K'` of bimodules over `N` with generator the bimodule `M`, and let the dimensions of the
spaces of maps between the tensor words in `M` and `S` be as in `Bounds`. Then the elements of
`M` that commute with `N` are the scalars, and the principal graph and the dual principal graph
of `N` in `M` are the two graphs of the Asaeda–Haagerup pair. -/
theorem isPrincipalGraph_asaedaHaagerup_of_bounds [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {r : ℝ} (hr : r ^ 2 = 5 * r - 2) (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
    (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
    (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
      (TensorPowerSucc N k))
    (S : BimodCatB ℂ ↥N) (hSS : Nonempty (S ⊗ S ≅ 𝟙_ (BimodCatB ℂ ↥N)))
    (K' : ObjectProperty (BimodCatB ℂ ↥N))
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) (hS : K' S)
    (hB : Bounds ℂ (inclusionBimodule N) S) :
    (∀ x : M, (∀ n ∈ N, n * x = x * n) → ∃ c : ℂ, x = c • (1 : M)) ∧
      IsPrincipalGraph N PointedGraph.asaedaHaagerup ∧
      IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual := by
  obtain ⟨h1', Y, Z, V, V', hTL⟩ := exists_temperleyLieb_isEvenBimodule hEN hEl hEr b bs hb hbs
    hNN hTN hc hr hbr tr htr htrE htr1 hX hB.hom_unit_G hB.hom_G_G hB.hom_GG_GG hB.hom_GGG_GG
    hB.hom_GGG_GGG
  have hrel : ∀ x : M, (∀ n ∈ N, n * x = x * n) → ∃ c : ℂ, x = c • (1 : M) :=
    exists_eq_smul_one_of_finrank_unit_hom h1'
  have hle : ∀ {X : BimodCatB ℂ ↥N}, IsEvenBimodule N X → K' X :=
    fun hX => isEvenBimodule_le_of_isFrobeniusClass hK' hX
  have hTL' : TemperleyLieb ℂ K' (inclusionBimodule N) Y Z V V' :=
    { prop_Y := hle hTL.prop_Y
      prop_Z := hle hTL.prop_Z
      prop_V := hle hTL.prop_V
      prop_V' := hle hTL.prop_V'
      gen := hTL.gen
      sq := hTL.sq
      right := hTL.right
      left := hTL.left
      orth := hTL.orth
      hom_V := hTL.hom_V
      hom_V' := hTL.hom_V'
      end_V := hTL.end_V
      end_V' := hTL.end_V' }
  obtain ⟨R, hT, horth, hright, hleft⟩ := exists_nine_tables hK' hS hSS hTL' hB
  have hev : ∀ a, IsEvenBimodule N (nine S Y Z R a) := isEvenBimodule_nine hK' hT horth hright
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have hright' : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun b => rightTable b a) (nine S Y Z R a ⊗ inclusionBimodule N) := fun a =>
    ⟨hK.prop_tensor (hev a) hK.prop_gen, fun W hW => (hright a).2 W (hle hW)⟩
  have hleft' : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun b => leftTable b a) (inclusionBimodule N ⊗ nine S Y Z R a) := fun a =>
    ⟨hK.prop_tensor hK.prop_gen (hev a), fun W hW => (hleft a).2 W (hle hW)⟩
  exact ⟨hrel,
    isPrincipalGraph_asaedaHaagerup_of_nine hEN hEl hEr b bs hb hbs hNN hNT hc hev horth hright',
    isDualPrincipalGraph_asaedaHaagerupDual_of_nine hEN hEl hEr b bs hb hbs hNN hTN hTT hc
      (fun z hz => hrel z fun n _ => hz n) hev horth hright' hleft'⟩

/-- **The key lemma for index `(5 + √17) / 2`, algebraic form with a model.** Let `N` be a
subalgebra of `M` with the algebraic data of a subfactor of index `r`, `r ^ 2 = 5 r - 2`, and
let `Φ` be a linear monoidal full faithful functor to the bimodules over `N` from a linear
monoidal category `D` with finite-dimensional spaces of morphisms and a non-degenerate trace on
its endomorphisms, in which an object `m` goes to the bimodule `M`, an object `s` has
`s ⊗ s ≅ 𝟙` and the numbers `Bounds ℂ m s` hold. Then the elements of `M` that commute with `N`
are the scalars, and the principal graph and the dual principal graph of `N` in `M` are the two
graphs of the Asaeda–Haagerup pair. -/
theorem isPrincipalGraph_asaedaHaagerup_of_functor [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {r : ℝ} (hr : r ^ 2 = 5 * r - 2) (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
    (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
    (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
      (TensorPowerSucc N k))
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    (Φ : D ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hfin : ∀ X Y : D, Module.Finite ℂ (X ⟶ Y))
    (trD : ∀ X : D, (X ⟶ X) →ₗ[ℂ] ℂ)
    (htrD : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), trD X (f ≫ g) = trD Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, trD X (f ≫ g) ≠ 0)
    (m s : D) (hm : Nonempty (Φ.obj m ≅ inclusionBimodule N))
    (hss : Nonempty (s ⊗ s ≅ 𝟙_ D)) (hB : Bounds ℂ m s) :
    (∀ x : M, (∀ n ∈ N, n * x = x * n) → ∃ c : ℂ, x = c • (1 : M)) ∧
      IsPrincipalGraph N PointedGraph.asaedaHaagerup ∧
      IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual := by
  obtain ⟨K', hK', hΦ⟩ := exists_isFrobeniusClass_of_trace hEN hEl hEr b bs hb hbs hc Φ hfin trD
    htrD hnd m hm
  obtain ⟨e⟩ := hm
  obtain ⟨ess⟩ := hss
  exact isPrincipalGraph_asaedaHaagerup_of_bounds hEN hEl hEr b bs hb hbs hNN hNT hTN hTT hc hr
    hbr tr htr htrE htr1 hX (Φ.obj s)
    ⟨(Functor.Monoidal.μIso Φ s s) ≪≫ Φ.mapIso ess ≪≫ (Functor.Monoidal.εIso Φ).symm⟩ K' hK'
    (hΦ s) (hB.map Φ e)

end Subfactor
