import Canon.Lemmas.EtaleDuality.Noetherian.AffineSections
import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion

/-!
# Constructible sheaves are noetherian on small étale sites

## Main results

* `WebsterWilliamson.exists_finite_sections`: over an affine scheme, finitely many sections of a
  constructible sheaf give all its sections, locally.
* `WebsterWilliamson.isNoetherianObject_smallRestriction`
-/

open CategoryTheory Opposite AlgebraicGeometry

namespace WebsterWilliamson

open QuotientStack LisseEtale Weil Supplements.WebsterWilliamson

attribute [local instance] smallAlgebra

instance {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    [Algebra.IsSeparable k F] (p : LisseEtale S F) : IsNoetherianRing p.ring :=
  let := p.structureMap.toRingHom.toAlgebra
  have : Algebra.FiniteType F p.ring := p.finiteType
  Algebra.FiniteType.isNoetherianRing F p.ring

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : constructibleSheaf S F R K)
  (p : LisseEtale S F)

include hK

/-- Over an affine scheme, finitely many sections of a constructible sheaf give all its sections,
locally. -/
theorem exists_finite_sections : ∃ (ι : Type) (_ : Finite ι) (q : ι → LisseEtale S F)
    (b : ∀ i, q i ⟶ p) (_ : ∀ i, IsEtale (b i)) (t : ∀ i, K.obj.obj (op (q i))),
      ∀ {r : LisseEtale S F} (a : r ⟶ p) (_ : IsEtale a) (s : K.obj.obj (op r))
        (P : PrimeSpectrum r.ring), ∃ (r' : LisseEtale S F) (f : r' ⟶ r) (i : ι) (g : r' ⟶ q i),
          IsEtale f ∧ P ∈ Set.range (spectrumMap f) ∧ g ≫ b i = f ≫ a ∧
            K.obj.map f.op s = K.obj.map g.op (t i) := by
  have key (y : PrimeSpectrum p.ring) : ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ (q : LisseEtale S F) (b : q ⟶ p)
      (_ : IsEtale b) (V : Submodule R (K.obj.obj (op q))) (_ : Finite V),
        ∀ {r : LisseEtale S F} (a : r ⟶ p) (_ : IsEtale a) (s : K.obj.obj (op r))
          (P : PrimeSpectrum r.ring), spectrumMap a P ∈ closure {y} ∩ U →
            ∃ (r' : LisseEtale S F) (f : r' ⟶ r) (v : V) (g : r' ⟶ q), IsEtale f ∧
              P ∈ Set.range (spectrumMap f) ∧ g ≫ b = f ≫ a ∧
                K.obj.map f.op s = K.obj.map g.op v := by
    obtain ⟨U, hU, ⟨z, hz, hz'⟩, h⟩ := (constructibleSheaf_iff.1 hK).1 p (closure {y})
      isClosed_closure isIrreducible_singleton.closure
    have hy := (specializes_iff_mem_closure.2 hz).mem_open hU hz'
    obtain ⟨q, b, hb, hq, V, hV, h⟩ := h y ⟨subset_closure rfl, hy⟩
    refine ⟨U ∩ Set.range (spectrumMap b), hU.inter (isOpenMap_spectrumMap hb).isOpen_range,
      ⟨hy, hq⟩, q, b, hb, V, hV, fun {r} a ha s P ⟨hP₁, hP₂, Q, hQ⟩ ↦ ?_⟩
    obtain ⟨r', f, g, T, hf, e, rfl, -⟩ := hb.exists_pullback (f := a) P Q hQ.symm
    obtain ⟨v, ⟨r'', c, hc, ⟨T', hT'⟩, hv⟩, -⟩ := h r' g (.of_comp hb (e ▸ hf.comp ha))
      (K.obj.map f.op s) T (e ▸ ⟨hP₁, hP₂⟩)
    refine ⟨r'', c ≫ f, v, c ≫ g, hc.comp hf, ⟨T', congrArg (spectrumMap f) hT'⟩, ?_, ?_⟩
    · rw [Category.assoc, ← e, Category.assoc]
    · rw [map_sub, sub_eq_zero] at hv
      simpa using hv
  choose U hU hU' q b hb V hV h using key
  obtain ⟨t, ht⟩ := exists_finset_mem_closure hU hU'
  refine ⟨Σ y : t, V y, inferInstance, fun i ↦ q i.1, fun i ↦ b i.1, fun i ↦ hb i.1,
    fun i ↦ i.2.1, fun {r} a ha s P ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := ht (spectrumMap a P)
  obtain ⟨r', f, v, g, h⟩ := h y a ha s P hy'
  exact ⟨r', f, ⟨⟨y, hy⟩, v⟩, g, h⟩

omit [Fintype k] [IsAlgClosure k F] hK in
open EtaleDuality in
theorem exists_mem_range_ringMap [Algebra.IsSeparable k F] {p : LisseEtale S F}
    {W : p.spectrum.AffineEtale} (w : PrimeSpectrum (AffineEtale.ring W)) :
    ∃ P, ∀ (Z) (f : Z ⟶ W), P ∈ Set.range (spectrumMap ((ofSmall p).map f).left) →
      w ∈ Set.range (PrimeSpectrum.comap (AffineEtale.ringMap f).hom) :=
  ⟨w, fun _ _ h ↦ h⟩

/-- A constructible sheaf on a quotient stack is noetherian on the small étale sites. -/
theorem isNoetherianObject_smallRestriction : IsNoetherianObject
    ((Scheme.AffineEtale.sheafEquiv p.spectrum _).functor.obj ((smallRestriction R p).obj K)) := by
  obtain ⟨ι, _, q, b, hb, t, h⟩ := exists_finite_sections hK p
  choose U i using fun j ↦ exists_iso_ofSmall (Y := Over.mk (b j)) (hb j)
  replace i j := (i j).some
  have (j : ι) : IsNoetherianRing (EtaleDuality.AffineEtale.ring (U j)) :=
    Algebra.FiniteType.isNoetherianRing p.ring _
  have hmap {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
      K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
    congr($(K.obj.map_comp g.op f.op) s).symm
  refine EtaleDuality.AffineEtale.isNoetherianObject_of_sections (V := U)
    (fun j ↦ K.obj.map (i j).inv.left.op (t j)) fun W s w ↦ ?_
  obtain ⟨w', hw⟩ := exists_mem_range_ringMap w
  obtain ⟨r, f, j, g, hf, ⟨P, hP⟩, e, h⟩ := h ((ofSmall p).obj W).hom (isEtale_ofSmall_hom W) s w'
  let Y : Over p := Over.mk (f ≫ ((ofSmall p).obj W).hom)
  obtain ⟨Z, ⟨i'⟩⟩ := exists_iso_ofSmall (Y := Y) (hf.comp (isEtale_ofSmall_hom W))
  let f' : Y ⟶ (ofSmall p).obj W := Over.homMk f
  let g' : Y ⟶ Over.mk (b j) := Over.homMk g e
  obtain ⟨a, ha⟩ := (ofSmall p).map_surjective (i'.inv ≫ f')
  obtain ⟨c, hc⟩ := (ofSmall p).map_surjective (i'.inv ≫ g' ≫ (i j).hom)
  refine ⟨Z, a, hw Z a ⟨spectrumMap i'.hom.left P, ?_⟩, .inr ⟨j, c, ?_⟩⟩
  · have h : i'.hom ≫ (ofSmall p).map a = f' := by rw [ha, i'.hom_inv_id_assoc]
    exact (congr(spectrumMap (Over.Hom.left $h) P)).trans hP
  · have h₁ := (hmap i'.inv.left f s).symm.trans
      ((congrArg (K.obj.map i'.inv.left.op) h).trans (hmap i'.inv.left g (t j)))
    refine (congr(K.obj.map (Over.Hom.left $ha).op s)).trans (h₁.trans ?_)
    refine Eq.trans ?_ (congr(K.obj.map (Over.Hom.left $hc).op _)).symm
    refine Eq.trans ?_ (hmap _ _ _).symm
    have e : (i'.inv ≫ g' ≫ (i j).hom) ≫ (i j).inv = i'.inv ≫ g' := by simp
    exact congr(K.obj.map (Over.Hom.left $e).op _).symm

end WebsterWilliamson
