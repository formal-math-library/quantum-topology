import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite type descends along smooth surjections of the source

If `C → A` is smooth and faithfully flat and `A` is of finite type over a ring `k`, then so is
`C`.  The map has a smooth model `C₀ → B₀` over a finitely generated subalgebra; enlarging `C₀`
by finitely many elements makes the model onto on spectra and the comparison with `A` onto, and
then the quotient of `C` by the enlarged subalgebra dies after a faithfully flat base change.

## Main results

* `Algebra.FiniteType.of_smooth_faithfullyFlat`.
* `RingHom.finiteType_of_smooth_cover`: the version for a cover.
-/

open TensorProduct

universe u

namespace Algebra.FiniteType

/-- A prime over one in the range of a flat algebra is in the range of the base change. -/
theorem mem_range_comap_baseChange {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] [Module.Flat R B] (q : PrimeSpectrum S)
    (h : PrimeSpectrum.comap (algebraMap R S) q ∈
      Set.range (PrimeSpectrum.comap (algebraMap R B))) :
    q ∈ Set.range (PrimeSpectrum.comap (algebraMap S (S ⊗[R] B))) := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  have hnt := (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).2 h
  let f : p.asIdeal.ResidueField →ₐ[R] q.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R S) rfl
  have : Nontrivial (q.asIdeal.ResidueField ⊗[R] B) :=
    (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap
      f.toRingHom.injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (q.asIdeal.ResidueField ⊗[R] B)
  refine ⟨PrimeSpectrum.comap (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom R S q.asIdeal.ResidueField) (AlgHom.id R B)).toRingHom
      ⟨m, hm.isPrime⟩, PrimeSpectrum.ext (Ideal.ext fun s => ?_)⟩
  have hker : algebraMap S q.asIdeal.ResidueField s = 0 ↔ s ∈ q.asIdeal :=
    Ideal.algebraMap_residueField_eq_zero
  rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_comap]
  show algebraMap S q.asIdeal.ResidueField s ⊗ₜ (1 : B) ∈ m ↔ s ∈ q.asIdeal
  refine ⟨fun hs => by_contra fun hq => hm.ne_top (Ideal.eq_top_of_isUnit_mem m hs ?_),
    fun hs => by rw [hker.2 hs, zero_tmul]; exact zero_mem m⟩
  exact (isUnit_iff_ne_zero.2 (mt hker.1 hq)).map
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := B) :
      q.asIdeal.ResidueField →ₐ[R] _)

variable (k C A : Type u) [CommRing k] [CommRing C] [CommRing A] [Algebra k C] [Algebra k A]
  [Algebra C A] [IsScalarTower k C A]

/-- **Finite type descends along smooth surjections of the source.** -/
theorem of_smooth_faithfullyFlat [Algebra.Smooth C A] [Module.FaithfullyFlat C A]
    [Algebra.FiniteType k A] : Algebra.FiniteType k C := by
  classical
  obtain ⟨C₀, B₀, _, _, hC₀, hsm, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg k C A
  let _ : Algebra k B₀ := Algebra.compHom B₀ (algebraMap k C₀)
  have : IsScalarTower k C₀ B₀ := IsScalarTower.of_algebraMap_eq' rfl
  -- elements spanning the part of the spectrum where the model has points
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := C₀) (S := B₀)
      ).isOpen_range.isClosed_compl
  have hJC : J.map C₀.val = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := C) (B := A)
      ⟨m, hm.isPrime⟩
    have hmem : PrimeSpectrum.comap (algebraMap C₀ C) ⟨m, hm.isPrime⟩ ∈
        Set.range (PrimeSpectrum.comap (algebraMap C₀ B₀)) := by
      refine ⟨PrimeSpectrum.comap ((e.symm : C ⊗[C₀] B₀ →+* A).comp
        (Algebra.TensorProduct.includeRight (R := C₀) (A := C)).toRingHom) Q, ?_⟩
      rw [← hQ, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
      refine congrArg (fun φ => PrimeSpectrum.comap φ Q) (RingHom.ext fun c => ?_)
      show e.symm ((1 : C) ⊗ₜ algebraMap C₀ B₀ c) = algebraMap C A (algebraMap C₀ C c)
      rw [Algebra.algebraMap_eq_smul_one c, ← TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, ← e.symm.commutes,
        Algebra.TensorProduct.algebraMap_apply]
      rfl
    refine (hJ.ge ?_ : PrimeSpectrum.comap (algebraMap C₀ C) ⟨m, hm.isPrime⟩ ∈ _) hmem
    exact fun g hg => hle (Ideal.mem_map_of_mem _ hg)
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1
    (hJC.ge Submodule.mem_top : (1 : C) ∈ J.map C₀.val)
  -- coefficients of generators
  obtain ⟨gens, hgens⟩ := Algebra.FiniteType.out (R := k) (A := A)
  choose S hS using fun a : A => TensorProduct.exists_finset (e a)
  let s : Finset C := Finset.univ.image c ∪ gens.biUnion fun a => (S a).image Prod.fst
  let C₁ : Subalgebra k C := C₀ ⊔ adjoin k (s : Set C)
  let _ : Algebra C₀ C₁ := (Subalgebra.inclusion (le_sup_left : C₀ ≤ C₁)).toRingHom.toAlgebra
  have : IsScalarTower C₀ C₁ C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k C₀ C₁ := IsScalarTower.of_algebraMap_eq' rfl
  have hs : ∀ x ∈ s, x ∈ C₁ := fun x hx =>
    (le_sup_right : _ ≤ C₁) (Algebra.subset_adjoin hx)
  suffices htop : C₁ = ⊤ by
    exact ⟨htop ▸ hC₀.sup (Subalgebra.fg_adjoin_finset s)⟩
  -- the model is faithfully flat over the enlarged subalgebra
  have : Module.FaithfullyFlat C₁ (C₁ ⊗[C₀] B₀) :=
    Module.FaithfullyFlat.of_comap_surjective fun q => by
      refine mem_range_comap_baseChange q (by_contra fun h => ?_)
      have hle : ∀ g ∈ J, algebraMap C₀ C₁ g ∈ q.asIdeal := fun g hg => hJ.le h hg
      refine q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have hcC : ∀ i, c i ∈ C₁ := fun i =>
        hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ i)))
      choose g' hg' hgg' using fun i => (g i).2
      have h1 : (1 : C₁) = ∑ i, (⟨c i, hcC i⟩ : C₁) * algebraMap C₀ C₁ (g' i) := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hcg.symm.trans (Finset.sum_congr rfl fun i _ =>
          congrArg (c i * ·) (hgg' i).symm))
      rw [h1]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (hle _ (hg' i))
  -- the base change to `C` only needs coefficients in the subalgebra
  let ψ : C₁ ⊗[C₀] B₀ →ₐ[k] C ⊗[C₀] B₀ :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C₀ C₁ C) (AlgHom.id C₀ B₀)).restrictScalars k
  have hψ : ψ.range = ⊤ := by
    have hle : adjoin k (gens : Set A) ≤ ψ.range.comap (e.toAlgHom.restrictScalars k) := by
      refine adjoin_le fun a ha => ?_
      show e a ∈ ψ.range
      rw [hS a]
      refine sum_mem fun p hp => ⟨⟨p.1, hs _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ hp⟩))⟩ ⊗ₜ p.2, rfl⟩
    refine Algebra.eq_top_iff.2 fun x => ?_
    have := hle (hgens ▸ Algebra.mem_top (x := e.symm x))
    have h : e (e.symm x) ∈ ψ.range := this
    rwa [e.apply_symm_apply] at h
  refine Algebra.eq_top_iff.2 fun x => ?_
  let P : Submodule C₁ C := LinearMap.range (Algebra.linearMap C₁ C)
  suffices hx : x ∈ P by
    obtain ⟨y, rfl⟩ := hx
    exact y.2
  refine (Submodule.Quotient.mk_eq_zero P).1
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := C₁) (B := C₁ ⊗[C₀] B₀) (C ⧸ P) ?_)
  rw [map_zero]
  obtain ⟨y, hy⟩ := (hψ ▸ Algebra.mem_top : x ⊗ₜ[C₀] (1 : B₀) ∈ ψ.range)
  let E := (_root_.TensorProduct.comm C₁ (C₁ ⊗[C₀] B₀) (C ⧸ P)) ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange C₀ C₁ C₁ (C ⧸ P) B₀
  refine E.toEquiv.injective (Eq.trans ?_ (LinearEquiv.map_zero E).symm)
  let m := (P.mkQ.restrictScalars C₀).rTensor B₀
  show AlgebraTensorModule.cancelBaseChange C₀ C₁ C₁ (C ⧸ P) B₀
    (Submodule.Quotient.mk x ⊗ₜ[C₁] ((1 : C₁) ⊗ₜ[C₀] (1 : B₀))) = 0
  rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  show m (x ⊗ₜ 1) = 0
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a b =>
    show P.mkQ (algebraMap C₁ C a) ⊗ₜ[C₀] b = 0
    rw [show P.mkQ (algebraMap C₁ C a) = 0 from (Submodule.Quotient.mk_eq_zero P).2 ⟨a, rfl⟩,
      zero_tmul]

end Algebra.FiniteType

/-- An algebra over a Noetherian ring covered by smooth algebras of finite type is of finite
type. -/
theorem RingHom.finiteType_of_smooth_cover {k R : Type u} [CommRing k] [IsNoetherianRing k]
    [CommRing R] [Algebra k R] {ι : Type*} {S : ι → Type u} [∀ i, CommRing (S i)]
    [∀ i, Algebra k (S i)] [∀ i, Algebra.FiniteType k (S i)] (f : ∀ i, R →ₐ[k] S i)
    (hf : ∀ i, (f i).toRingHom.Smooth)
    (hsurj : ∀ p : PrimeSpectrum R,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i).toRingHom)) :
    Algebra.FiniteType k R := by
  classical
  let (i : ι) : Algebra R (S i) := (f i).toRingHom.toAlgebra
  have (i : ι) : IsScalarTower k R (S i) :=
    IsScalarTower.of_algebraMap_eq fun c => ((f i).commutes c).symm
  have (i : ι) : Algebra.Smooth R (S i) := hf i
  obtain ⟨t, ht⟩ := Algebra.exists_finset_range_comap_cover hsurj
  -- reindexed, so that the product lives in the universe of the rings
  let T (j : Fin t.card) : Type u := S (t.equivFin.symm j).1
  obtain ⟨s, hsm, hff⟩ := Algebra.exists_finset_smooth_faithfullyFlat_pi (R := R) (S := T) fun p => by
    obtain ⟨i, hi, hp⟩ := ht p
    exact ⟨t.equivFin ⟨i, hi⟩, by
      show p ∈ Set.range (PrimeSpectrum.comap
        (algebraMap R (S (t.equivFin.symm (t.equivFin ⟨i, hi⟩)).1)))
      rwa [Equiv.symm_apply_apply]⟩
  have (i : s) : Algebra.FinitePresentation k (T i) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact Algebra.FiniteType.of_smooth_faithfullyFlat k R (∀ i : s, T i)
