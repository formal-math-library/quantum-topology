import Canon.Lemmas.WebsterWilliamson.GaloisDescent.AdicMembers
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Cartesian
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.LocallyConstant

/-!
# Constructible sheaves over a finite field

A projective system of sheaves over a finite field is a constructible `ℓ`-adic sheaf if and only if
its inverse image over an algebraic closure of the field is one.

## Main results

* `WebsterWilliamson.QuotientStack.isConstructible_toWeilSheaf_iff`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale Chart.Model

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} {m : ℕ}

omit [S.IsAlgebraic] in
/-- Every irreducible closed subset of a scheme over `k` is, near a point, the image of an
irreducible closed subset of the extension of scalars. -/
theorem exists_isIrreducible_projection (q : LisseEtale S k) {Z : Set (PrimeSpectrum q.ring)}
    (hZ : IsClosed Z) (hZ' : IsIrreducible Z) :
    ∃ (P : PrimeSpectrum ((extendFunctor F).obj q).ring)
      (U : Set (PrimeSpectrum ((extendFunctor F).obj q).ring)), IsOpen U ∧ P ∈ U ∧
        projection q P ∈ Z ∧ ∀ T ∈ U, projection q T ∈ Z → T ∈ closure {P} := by
  let A := ((extendFunctor F).obj q).ring
  let φ : q.ring →+* A := (extendProj (F := F) 0 q).algHom.toRingHom
  have : IsNoetherianRing A := by
    let : Algebra F A := ((extendFunctor F).obj q).structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F A := ((extendFunctor F).obj q).finiteType
    exact Algebra.FiniteType.isNoetherianRing F A
  obtain ⟨x, rfl⟩ := QuasiSober.sober hZ' hZ
  obtain ⟨y, rfl⟩ := projection_surjective (F := F) q x
  let I : Ideal A := (projection q y).asIdeal.map φ
  have hI : I ≤ y.asIdeal := Ideal.map_comap_le
  obtain ⟨J, hJ, hJ'⟩ := Ideal.exists_minimalPrimes_le hI
  let P : PrimeSpectrum A := ⟨J, hJ.1.1⟩
  have hP : projection q P = projection q y := PrimeSpectrum.ext <|
    (Ideal.comap_mono hJ').antisymm (Ideal.le_comap_map.trans (Ideal.comap_mono hJ.1.2))
  refine ⟨P, ⋂ J' ∈ I.minimalPrimes \ {J}, (PrimeSpectrum.zeroLocus J')ᶜ,
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).sdiff.isOpen_biInter fun J' _ ↦
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, Set.mem_iInter₂.2 fun J' hJ' h ↦ ?_,
        subset_closure hP, fun T hT hT' ↦ ?_⟩
  · exact hJ'.2 ((hJ.2 hJ'.1.1 h).antisymm h).symm
  · have hT₁ : I ≤ T.asIdeal :=
      Ideal.map_le_iff_le_comap.2 ((PrimeSpectrum.le_iff_mem_closure _ _).2 hT')
    obtain ⟨J', hJ₁, hJ₂⟩ := Ideal.exists_minimalPrimes_le hT₁
    obtain rfl : J' = J := by_contra fun h ↦ Set.mem_iInter₂.1 hT J' ⟨hJ₁, h⟩ hJ₂
    exact (PrimeSpectrum.le_iff_mem_closure P T).1 hJ₂

/-- If the inverse image of a sheaf over `k` is locally constant on a nonempty open subset of every
irreducible closed subset, then so is the sheaf. -/
theorem exists_isLocallyConstantOn_of_levelImage
    (h : ∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)), IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn (levelImage F K m) (Z ∩ U))
    (q : LisseEtale S k) (Z : Set (PrimeSpectrum q.ring)) (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn (K.obj (op m)) (Z ∩ U) := by
  obtain ⟨P, U, hU, hPU, hP, h'⟩ := exists_isIrreducible_projection (F := F) q hZ hZ'
  obtain ⟨V, hV, ⟨T, hT, hTV⟩, hV'⟩ := h _ _ isClosed_closure isIrreducible_singleton.closure
  have hPV : P ∈ V := (specializes_iff_mem_closure.2 hT).mem_open hV hTV
  obtain ⟨U', hU', hPU', hK⟩ := exists_isLocallyConstantOn_inter (Z := Z) hV' (hU.inter hV)
    (fun T hT hT' ↦ ⟨h' T hT.1 hT', hT.2⟩) ⟨subset_closure rfl, hPV⟩ ⟨hPU, hPV⟩
  exact ⟨U', hU', ⟨_, hP, hPU'⟩, hK⟩

/-- If a sheaf over `k` is locally constant on a nonempty open subset of every irreducible closed
subset, then so is its inverse image. -/
theorem exists_isLocallyConstantOn_levelImage
    (h : ∀ (q : LisseEtale S k) (Z : Set (PrimeSpectrum q.ring)), IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn (K.obj (op m)) (Z ∩ U))
    (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)) (hZ : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn (levelImage F K m) (Z ∩ U) := by
  obtain ⟨M⟩ := Chart.nonempty_model (p.toChart m)
  let π (T : PrimeSpectrum p.ring) : PrimeSpectrum M.scheme.ring :=
    projection M.scheme (T.comap M.toExtend.algHom.toRingHom)
  have hπ : Continuous π :=
    (PrimeSpectrum.continuous_comap _).comp (PrimeSpectrum.continuous_comap _)
  obtain ⟨U, hU, ⟨x, hx, hx'⟩, hK⟩ := h M.scheme (closure (π '' Z)) isClosed_closure
    (hZ.image π hπ.continuousOn).closure
  obtain ⟨_, hT, T, hTZ, rfl⟩ := mem_closure_iff.1 hx U hU hx'
  refine ⟨π ⁻¹' U, hU.preimage hπ, ⟨T, hTZ, hT⟩, ?_⟩
  have hZU {T : PrimeSpectrum p.ring} (hT : T ∈ Z ∩ π ⁻¹' U) : π T ∈ closure (π '' Z) ∩ U :=
    ⟨subset_closure ⟨T, hT.1, rfl⟩, hT.2⟩
  intro P hP
  obtain ⟨p', f, hf, hP', V, hV, h⟩ :=
    isLocallyConstantOn_levelImage hK M.isEtale_toExtend P (hZU hP)
  exact ⟨p', f, hf, hP', V, hV, fun r g hg t T hT ↦ h r g hg t T (hZU hT)⟩

/-- A projective system of sheaves over a finite field is a constructible `ℓ`-adic sheaf if and only
if its inverse image is one. -/
theorem isConstructible_toWeilSheaf_iff {ℓ : ℕ} :
    Weil.IsConstructible ℓ ((toWeilSheaf S F R ⋙ toSystem S F R ⋙ forgetSystem S F R).obj K) ↔
      Weil.IsConstructible ℓ K :=
  ⟨fun h m ↦ ⟨exists_isLocallyConstantOn_of_levelImage (h m).1,
      fun _ ↦ isInverseImage_of_extendFunctor ((h m).2.1 _),
        (exists_isColimit_levelSystem_iff _).1 (h m).2.2⟩,
    fun h m ↦ ⟨fun p Z _ hZ ↦ exists_isLocallyConstantOn_levelImage (h m).1 p Z hZ,
      fun f ↦ isInverseImage_levelImage (h m).2.1 f,
        (exists_isColimit_levelSystem_iff _).2 (h m).2.2⟩⟩

end WebsterWilliamson.QuotientStack
