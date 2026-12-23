import Canon.TensorCat.Prime
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.TensorCat.CentralizerModular

/-!
# Modular categories of prime rank are prime

Let `C` be a pre-modular category with split simple objects and `K` a fusion subcategory whose
block of the S-matrix is invertible.  By Müger's factorization the classes of simple objects of
`C` are, bijectively, the products of a class in `K` and a class in the centralizer of `K`; so
the number of classes in `K` divides the rank of `C`.  A modular category whose rank is a prime
number has therefore no modular subcategory besides the trivial one and itself.

* `TensorCat.exists_equiv_prod_centralizer_of_isUnit_det`: the bijection;
* `TensorCat.card_dvd_card_simpleClass_of_isUnit_det`: the number of classes of simple objects
  of a fusion subcategory with an invertible block of the S-matrix divides the rank;
* `TensorCat.IsModular.isPrimeModular_of_forall_card`: a modular category of rank at least two
  is prime as soon as every such number of classes is `1` or the rank;
* `TensorCat.IsModular.isPrimeModular_of_prime_rank`: a modular category of prime rank is
  prime.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The simple objects of a pre-modular category are the products of those of a modular
subcategory and of its centralizer.**  Let `C` be a pre-modular category over `k` whose simple
objects have only scalar endomorphisms and `K` a fusion subcategory, with `Kf` the finite set of
the classes of its simple objects.  If the block of the S-matrix of `C` on `Kf` is invertible,
then `(y, w) ↦ y ⊗ w` induces a bijection from the pairs of a class of simple objects in `K` and
a class of simple objects in the centralizer of `K` onto the classes of simple objects of
`C`. -/
theorem exists_equiv_prod_centralizer_of_isUnit_det [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.out)
    (hKdet : IsUnit (Matrix.of fun a b : Kf => sMatrix k θ a b).det) :
    ∃ φ : {a : SimpleClass C // K a.out} × {a : SimpleClass C // centralizer K a.out} ≃
        SimpleClass C, ∀ y w, Nonempty ((φ (y, w)).out ≅ y.1.out ⊗ w.1.out) := by
  classical
  have hF : IsFusion k C := hC.1
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hMP := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hML := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨tr, htr, hcyc, hptr, hunit, hleft⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  let X : SimpleClass C → C := fun a => a.out
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.out
  let one : SimpleClass C := SimpleClass.mk (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual' : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual i).some.symm⟩
  obtain ⟨hone, hKdual, hKdec, hcent⟩ := IsThickMonoidal.finset_simpleClass k hsplit' K Kf
    hKf X' one e1 dual hdual'
  have o : HomOrthogonal X := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i) := fun i =>
    hsplit' i.out inferInstance
  have hX : ∀ i, 𝟙 (X i) ≠ 0 := SimpleClass.id_out_ne_zero
  have hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)) := fun y z =>
    nonempty_decomposition_out k _
  have hKdet' : IsUnit (Matrix.of fun i j : Kf =>
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))).det := by
    have hM : (Matrix.of fun i j : Kf => tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))) =
        Matrix.of fun a b : Kf => sMatrix k θ a b := by
      ext i j
      simp only [Matrix.of_apply]
      rw [htr]
      rfl
    rw [hM]
    exact hKdet
  have hZ := ((Pivotal.isUnit_det_trace_monodromy_finset_iff X X' tr hcyc (fun i => hptr (X i))
    hunit (fun i => hleft (X i)) o hs hX one e1 dual hdual' Kf hone hKdual hKdec).mp hKdet').2
  have hgen := Pivotal.exists_iso_tensor_of_isUnit_det X X' tr hcyc (fun i => hptr (X i)) hunit
    (fun i => hleft (X i)) o hs hX hdec one e1 dual hdual' Kf hone hKdual hKdec hKdet'
  -- the classes of the simple objects of the centralizer of `K`
  let K'f : Finset (SimpleClass C) := Finset.univ.filter fun w =>
    ∀ i ∈ Kf, Pivotal.monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)
  have hK'f : ∀ w, w ∈ K'f ↔ ∀ i ∈ Kf, Pivotal.monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) :=
    fun w => by simp [K'f]
  have hK'f' : ∀ a, a ∈ K'f ↔ centralizer K a.out := fun a =>
    ⟨fun h => hcent _ ((hK'f a).mp h), fun h => (hK'f a).mpr fun i hi => h _ ((hKf i).mp hi)⟩
  obtain ⟨e, he⟩ := Pivotal.exists_equiv_prod_of_forall_eq_one X X' o hs hX hdec one e1 dual
    hdual' Kf hKdual hKdec hZ K'f hK'f hgen
  exact ⟨((Equiv.subtypeEquivRight hKf).symm.prodCongr
    (Equiv.subtypeEquivRight hK'f').symm).trans e, fun y w => he _⟩

/-- The number of classes of simple objects of a fusion subcategory of a pre-modular category
whose block of the S-matrix is invertible divides the number of classes of simple objects of
the category. -/
theorem card_dvd_card_simpleClass_of_isUnit_det [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.out)
    (hKdet : IsUnit (Matrix.of fun a b : Kf => sMatrix k θ a b).det) :
    Kf.card ∣ Fintype.card (SimpleClass C) := by
  classical
  obtain ⟨φ, -⟩ := exists_equiv_prod_centralizer_of_isUnit_det k θ hC hsplit K Kf hKf hKdet
  have h1 := Fintype.card_congr φ
  rw [Fintype.card_prod, Fintype.card_congr (Equiv.subtypeEquivRight hKf).symm,
    Fintype.card_coe] at h1
  exact Dvd.intro _ h1

/-- **A criterion for primality.**  A modular category with split simple objects and at least
two classes of simple objects is prime as soon as the number of classes of simple objects of
each of its modular subcategories, which divides the rank, is `1` or the rank. -/
theorem IsModular.isPrimeModular_of_forall_card {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (h2 : 2 ≤ rank C)
    (hcard : ∀ P : ObjectProperty C, IsModularSubcategory k θ P →
      Nat.card {a : SimpleClass C // P a.out} ∣ rank C →
      Nat.card {a : SimpleClass C // P a.out} = 1 ∨
        Nat.card {a : SimpleClass C // P a.out} = rank C) :
    IsPrimeModular k θ := by
  classical
  have hpre := hC.1
  obtain ⟨hfin, -⟩ := hC.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hF : IsFusion k C := hpre.1
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.mk (𝟙_ C)).out ≅ 𝟙_ C) :=
    SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hrank : rank C = Fintype.card (SimpleClass C) := Nat.card_eq_fintype_card
  refine ⟨hC, ?_, fun P hP => ?_⟩
  · -- a simple object that is not the unit object
    by_contra hcon
    push Not at hcon
    have hall : ∀ a : SimpleClass C, a = SimpleClass.mk (𝟙_ C) := fun a => by
      obtain ⟨e⟩ := hcon a.out inferInstance
      exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e1.symm⟩
    have hsub : Subsingleton (SimpleClass C) := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hle : Fintype.card (SimpleClass C) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  · -- a modular subcategory is trivial or everything
    obtain ⟨hthick, hdual, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
    let Kf : Finset (SimpleClass C) := Finset.univ.filter fun a => P a.out
    have hKf : ∀ a, a ∈ Kf ↔ P a.out := fun a => by simp [Kf]
    have hdet := (isModularSubcategory_iff_isUnit_det k θ P hdual hpre Kf hKf).mp hP
    have hdvd := card_dvd_card_simpleClass_of_isUnit_det k θ hpre hsplit P Kf hKf hdet
    have hKcard : Nat.card {a : SimpleClass C // P a.out} = Kf.card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hKf).symm, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    rw [← hrank, ← hKcard] at hdvd
    rcases hcard P hP hdvd with h1 | h1
    · left
      intro X hPX hX
      rw [hKcard] at h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hone : SimpleClass.mk (𝟙_ C) ∈ Kf :=
        (hKf _).mpr (IsThickMonoidal.prop_of_iso P e1.symm P.prop_unit)
      obtain ⟨e⟩ := @SimpleClass.nonempty_out_mk_iso C _ _ X hX
      have hmem : @SimpleClass.mk C _ _ X hX ∈ Kf :=
        (hKf _).mpr (IsThickMonoidal.prop_of_iso P e.symm hPX)
      rw [hb, Finset.mem_singleton] at hone hmem
      rw [hmem, ← hone] at e
      exact ⟨e.symm ≪≫ e1⟩
    · right
      intro X
      rw [hKcard, hrank] at h1
      have huniv : Kf = Finset.univ := Finset.eq_univ_of_card Kf h1
      have hall : ∀ a : SimpleClass C, P a.out := fun a =>
        (hKf a).mp (by rw [huniv]; exact Finset.mem_univ a)
      have := IsLocallyFinite.hasFiniteBiproducts k C
      obtain ⟨D⟩ := nonempty_decomposition_out k X
      exact IsThickMonoidal.prop_of_decomposition P D fun j => hall _

/-- **A modular category of prime rank is prime.**  A modular category with split simple
objects whose number of classes of simple objects is a prime number has no modular subcategory
besides the trivial one and itself. -/
theorem IsModular.isPrimeModular_of_prime_rank {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (hp : (rank C).Prime) : IsPrimeModular k θ :=
  hC.isPrimeModular_of_forall_card k hsplit hp.two_le fun _ _ hdvd =>
    (Nat.dvd_prime hp).mp hdvd

end TensorCat
