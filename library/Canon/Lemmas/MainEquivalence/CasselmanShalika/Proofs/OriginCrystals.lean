import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitOrigin
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport

/-!
# Crystals at the origin of an orbit

Let a crystal on the affine Grassmannian vanish off the orbit of `t ^ ν` and another one on this
orbit without its origin.  Then their product vanishes off the class of `t ^ ν`.

## Main definitions

* `SatakeTheory.MainEquivalence.originPoint`: the origin of an affine space.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_inter_of_avoiding`: crystals that vanish off a locally
  closed part.
* `SatakeTheory.MainEquivalence.zeroColours_avoiding_ofGround`: products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra
  SatakeTheory.OneLabel LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.Operators (isEquivalence_underlyingToColours)
open LanglandsTheory.Kashiwara (CutOut avoiding isReduced_obj_classicalPointAt locusPoints
  locusPoints_of_hom)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {E X : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {S O S' O' A : Set X.obj} {M : Crystals X}

/-- Crystals that vanish off a locally closed part vanish where they do on this part. -/
theorem zeroOver_of_inter_of_avoiding (h : CutOut X S O) (h' : CutOut X S' O')
    (hΦ : ∀ Q, IsReduced (X.p.obj Q) → (Q ∈ S ∩ O' ↔ ∃ z, Nonempty (Φ.obj z ⟶ Q)))
    (hM : ZeroOver (avoiding X {Q | ∃ z, Nonempty (Φ.obj z ⟶ Q)}) M)
    (hA : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ A → b ∈ A)
    (hA' : ZeroOver (A ∩ {Q | ∃ z, Nonempty (Φ.obj z ⟶ Q)}) M) : ZeroOver A M := by
  obtain ⟨hO, hS'⟩ := (zeroOver_avoiding_iff h h' (V := {Q | ∃ z, Nonempty (Φ.obj z ⟶ Q)})
    (fun f ⟨a, ⟨g⟩⟩ => ⟨a, ⟨g ≫ f⟩⟩) fun Q hQ => (hΦ Q hQ).symm).1 hM
  have h₁ : ZeroOver (A ∩ {a | locusPoints S a}) M := by
    refine zeroOver_of_cutOut h' (fun f ha => ⟨hA f ha.1, locusPoints_of_hom f ha.2⟩)
      (fun y hy => hS' y hy.2) fun y hy => hA' y ⟨hy.1.1, (hΦ _ ?_).1 ⟨hy.1.2 _ (𝟙 _) ?_, hy.2⟩⟩
    · exact isReduced_obj_classicalPointAt y
    · exact isReduced_obj_classicalPointAt y
  exact zeroOver_of_cutOut h hA (fun y hy => h₁ y ⟨hy.1, (h.locusPoints_iff
    (isReduced_obj_classicalPointAt y)).2 hy.2⟩) fun y hy => hO y hy.2

end

/-- The origin of an affine space. -/
abbrev originPoint (k σ : Type*) [Field k] : PrimeSpectrum (MvPolynomial σ k) :=
  PrimeSpectrum.comap (MvPolynomial.aeval (0 : σ → k)).toRingHom (IsLocalRing.closedPoint k)

section

variable {k σ R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- A family of points of an affine space is the origin at the points over the origin. -/
theorem mk_comp_eq_of_comap_eq {φ : MvPolynomial σ k →ₐ[k] R} {p : PrimeSpectrum R}
    (h : PrimeSpectrum.comap φ.toRingHom p = originPoint k σ) :
    (Ideal.Quotient.mkₐ k p.asIdeal).comp φ = (Algebra.ofId k _).comp (MvPolynomial.aeval 0) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  have h₁ : MvPolynomial.X j ∈ (originPoint k σ).asIdeal := by
    change MvPolynomial.aeval (0 : σ → k) (MvPolynomial.X j) ∈ IsLocalRing.maximalIdeal k
    rw [MvPolynomial.aeval_X]
    exact zero_mem _
  rw [← h] at h₁
  have h₂ : φ (MvPolynomial.X j) ∈ p.asIdeal := h₁
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 h₂

end

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The points of a family over an affine space that avoid the class of its value at the origin
come from the complement of the origin. -/
theorem range_comap_subset_of_mem_avoiding {σ : Type u}
    {U : LoopGroup k H (CommAlgCat.of k (MvPolynomial σ k))} {g : LoopGroup k H k}
    (hU : pointsMap k H (mapCoeffAlgHom (MvPolynomial.aeval (0 : σ → k))) U = g)
    {Q : (framedChains k H 1).obj} (hQ : Q ∈ avoiding (framedChains k H 1)
      {Q | ∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ Q)}) {z}
    (f : (LoopFamily.ofLoop U).point.obj z ⟶ Q) :
    Set.range (PrimeSpectrum.comap (z.2 ≫ FramedChain.Hom.base f).hom.toRingHom) ⊆
      {originPoint k σ}ᶜ := by
  rintro _ ⟨p, rfl⟩ hp
  let S : CommAlgCat.{u} k := CommAlgCat.of k (FramedChain.base Q ⧸ p.asIdeal)
  let π : FramedChain.base Q ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p.asIdeal)
  refine hQ (FramedChain.push Q π) (FramedChain.toPush Q π)
    (inferInstanceAs (Nontrivial (FramedChain.base Q ⧸ p.asIdeal)))
    ((nonempty_ofGround_hom_iff g).2 ?_)
  have h := FramedChain.Hom.isArc (f ≫ FramedChain.toPush Q π) 0
  let b : z.1 ⟶ S := FramedChain.Hom.base (f ≫ FramedChain.toPush Q π)
  have e : (DiscChange.ofUnit b 1).loops H ((LoopFamily.ofLoop U).loop z) =
      constantLoop k H S g := by
    refine ((LoopFamily.ofLoop U).loops_loop (z := z) (z' := ⟨S, z.2 ≫ b⟩) ⟨b, rfl⟩).trans
      ((DiscChange.loops_ofUnit_one (z.2 ≫ b) U).trans ?_)
    rw [show (z.2 ≫ b).hom = (Algebra.ofId k S).comp (MvPolynomial.aeval (0 : σ → k)) from
      mk_comp_eq_of_comap_eq hp, ← hU]
    exact (pointsMap_pointsMap (k := k) (mapCoeffAlgHom (MvPolynomial.aeval (0 : σ → k)))
      (mapCoeffAlgHom (Algebra.ofId k S)) U).symm
  exact (congrArg (fun x => ((FramedChain.push Q π).loop 0)⁻¹ * x ∈
    (ArcGroup.toLoopGroup k H S).range) e).mp h

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {W K : sheafColours (framedChains k H 1).deRham} {ν : X →+ ℤ}

include hH hroot hev htor hlpos in
/-- A sheaf that vanishes off an orbit and on the complement of its origin vanishes off the class of
the translation. -/
theorem zeroColours_avoiding_ofGround (hW : zeroColours (avoiding _
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height ν).obj z ⟶ Q)}) W)
    (hK : zeroColours {z : (orbitSpace D b b.height ν).obj |
        Set.range (PrimeSpectrum.comap z.2.hom.toRingHom) ⊆ {originPoint k _}ᶜ}
      ((colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj K)) :
    zeroColours (avoiding _ {Q | ∃ S, Nonempty ((LoopFamily.ofGround (D.tpow (ofAdd ν))).point.obj S
      ⟶ Q)}) (W ⊗ K) := by
  have : (toSheafColours (framedChains k H 1).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor (framedChains k H 1).deRham)
  obtain ⟨S, O, S', O', hS, hS', -, h⟩ :=
    exists_cutOut_orbitPoint hH R hroot hev htor hlpos (fun _ _ _ h => (b.height_add h).ge) ν
  let i := (toSheafColours (framedChains k H 1).deRham).objObjPreimageIso (W ⊗ K)
  have hU : pointsMap k H (mapCoeffAlgHom (MvPolynomial.aeval (0 : D.OrbitIndex b b.height ν → k)))
      (D.orbitLoop b b.height ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν))) =
      D.tpow (ofAdd ν) := by
    rw [map_mul, D.map_orbitLoop_zero, one_mul]
    exact (map_constantLoop k H (CommAlgCat.ofHom (MvPolynomial.aeval
      (0 : D.OrbitIndex b b.height ν → k))) (D.tpow (ofAdd ν))).trans (constantLoop_self k H _)
  refine ⟨_, zeroOver_of_inter_of_avoiding hS hS' h
    (zeroOver_of_zeroColours i (zeroColours_tensor_left mem_avoiding_of_hom hW K))
    mem_avoiding_of_hom (zeroOver_of_zeroColours i (zeroColours_tensor_right ?_
      (zeroColours_anti ?_ (zeroColours_reached (orbitPoint D b b.height ν) ?_ hK)) W)), ⟨i⟩⟩
  · rintro a b f ⟨h₁, z, ⟨g⟩⟩
    exact ⟨mem_avoiding_of_hom f h₁, z, ⟨g ≫ f⟩⟩
  · rintro Q ⟨hQ, z, ⟨f⟩⟩
    refine ⟨⟨FramedChain.base Q, z.2 ≫ FramedChain.Hom.base f⟩,
      range_comap_subset_of_mem_avoiding hU hQ f, ?_⟩
    obtain ⟨χ, -⟩ := (FramedChain.existsUnique_hom (R := Q) ((orbitPoint D b b.height ν).map
      (⟨FramedChain.Hom.base f, rfl⟩ : z ⟶ ⟨FramedChain.base Q, z.2 ≫ FramedChain.Hom.base f⟩))
        (𝟙 _) f (Category.comp_id _).symm).exists
    exact ⟨χ⟩
  · rintro a b f ha _ ⟨p, rfl⟩
    have h : a.2 ≫ f.1 = b.2 := f.2
    exact h ▸ ha ⟨PrimeSpectrum.comap f.1.hom.toRingHom p, rfl⟩

end SatakeTheory.MainEquivalence

end
