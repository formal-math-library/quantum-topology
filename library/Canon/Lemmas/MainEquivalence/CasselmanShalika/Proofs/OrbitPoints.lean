import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# Universal points of orbits, with parameters

The universal loop of an orbit and its character do not depend on the coefficients. So a point of
the product of an orbit with a prestack whose algebra is the polynomial algebra over that of the
point of the prestack is the universal point of the orbit over the latter.

## Main results

* `HopfAlgebra.CellDatum.map_orbitLoop_eq`, `HopfAlgebra.CellDatum.map_orbitCharacter_eq`: change of
  coefficients.
* `SatakeTheory.MainEquivalence.exists_hom_orbitOver`: points of an orbit over a point of a prestack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
  HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap prodLift)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] MvPolynomial (D.OrbitIndex b m ν) S}
  (hf : ∀ i, f (MvPolynomial.X i) = MvPolynomial.X i)

include hf

/-- The universal point of an orbit does not depend on the coefficients. -/
theorem map_orbitLoop_eq :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν R) = D.orbitLoop b m ν S := by
  have h (s : ℕ → Prop) [DecidablePred s] : mapCoeffAlgHom f ∘ D.orbitParameter b m ν R s =
      D.orbitParameter b m ν S s := funext fun i => by
    rw [Function.comp_apply, mapCoeff_orbitParameter]
    simp only [hf, orbitParameter]
  rw [map_orbitLoop, h, h, orbitLoop]

/-- The character of an orbit does not depend on the coefficients. -/
theorem map_orbitCharacter_eq : f (D.orbitCharacter b m ν R) = D.orbitCharacter b m ν S := by
  rw [orbitCharacter, orbitCharacter, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.coeff (-m i)) (D.mapCoeff_orbitParameter b m ν f (· = 0)
    ⟨i, b.isPos_of_mem_support i.2⟩)
  simp only [hf] at this
  exact this

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

/-- The map of algebras under a morphism, between equal algebras. -/
theorem comp_eqToHom_of_isHomLift {k : Type u} [CommRing k] {Z : ClassicalPrestack k}
    {R S : CommAlgCat.{u} k} (σ : R ⟶ S) {y y' : Z.obj} (χ : y ⟶ y') [Z.p.IsHomLift σ χ]
    (e : R = Z.p.obj y) (e' : S = Z.p.obj y') : σ ≫ eqToHom e' = eqToHom e ≫ Z.p.map χ := by
  rw [IsHomLift.fac' Z.p σ χ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) {Z : ClassicalPrestack k} {z : Z.obj}
  (v : ((orbitSpace D b m ν).prod Z).obj) (f : z ⟶ (prodSnd _ Z).obj v)
  {φ : Z.p.obj z ⟶ ((orbitSpace D b m ν).prod Z).p.obj v} [hφ : Z.p.IsHomLift φ f]
  (hv : Function.Bijective (MvPolynomial.eval₂Hom φ.hom.toRingHom fun i =>
    v.fst.2.hom (MvPolynomial.X i)))

include f hφ hv in
/-- **The universal point of an orbit over a point** of a prestack is that over its algebra. -/
theorem exists_hom_orbitOver :
    ∃ (σ : ((orbitSpace D b m ν).prod Z).p.obj v ⟶
        CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) (Z.p.obj z)))
      (g : (timesMap (orbitPoint D b m ν) Z).obj v ⟶
        (prodLift (prodFst (framedChains k H 1) _) ((prodSnd _ _).comp (pointsTo z))).obj
          (orbitOver D b m ν (Z.p.obj z))),
      Function.Bijective σ.hom ∧ ((framedChains k H 1).prod Z).p.map g = σ ∧
        φ ≫ σ = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ∧
        ∀ i, σ.hom (v.fst.2.hom (MvPolynomial.X i)) = MvPolynomial.X i := by
  let A := ((orbitSpace D b m ν).prod Z).p.obj v
  let S := Z.p.obj z
  let e := RingEquiv.ofBijective _ hv
  have he : ∀ s, e.symm (φ.hom s) = MvPolynomial.C s := fun s =>
    e.symm_apply_eq.2 (MvPolynomial.eval₂Hom_C _ _ s).symm
  let σ : A →ₐ[k] MvPolynomial (D.OrbitIndex b m ν) S :=
    { toRingHom := e.symm.toRingHom
      commutes' := fun c => by
        change e.symm _ = _
        rw [← φ.hom.commutes, he]
        rfl }
  have hσ : ∀ i, σ (v.fst.2.hom (MvPolynomial.X i)) = MvPolynomial.X i := fun i =>
    e.symm_apply_eq.2 (MvPolynomial.eval₂Hom_X' φ.hom.toRingHom
      (fun i => v.fst.2.hom (MvPolynomial.X i)) i).symm
  let g (R : Type u) [CommRing R] [Algebra k R] :
      LoopGroup k H (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) R)) :=
    D.orbitLoop b m ν R * constantLoop k H (.of k _) (D.tpow (ofAdd ν))
  have hg : (LoopFamily.ofLoop (g S)).loop ⟨_, 𝟙 _⟩ = (DiscChange.ofUnit (CommAlgCat.ofHom σ)
      1).loops H ((LoopFamily.ofLoop (g k)).loop v.fst) := by
    have h := (LoopFamily.ofLoop (g k)).loops_loop (z := v.fst)
      (z' := ⟨_, v.fst.2 ≫ CommAlgCat.ofHom σ⟩)
      (CategoryOfElements.homMk _ _ (CommAlgCat.ofHom σ) rfl)
    refine Eq.trans ?_ h.symm
    change (DiscChange.ofUnit (𝟙 _) 1).loops H (g S) =
      (DiscChange.ofUnit (v.fst.2 ≫ CommAlgCat.ofHom σ) 1).loops H (g k)
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, DiscChange.loops_ofUnit_one, map_mul]
    exact congrArg₂ (· * ·) (D.map_orbitLoop_eq b m ν hσ).symm (map_constantLoop k H _ _).symm
  let a := (prodSnd (framedChains k H 1) _).obj (orbitOver D b m ν S)
  have ha : Z.p.IsHomLift a.2 (pointLiftHom z a) := (Z.exists_lift z a.2).choose_spec.choose_spec
  have := Z.isStronglyCocartesian_of_isHomLift φ f
  have hc : a.2 = φ ≫ CommAlgCat.ofHom σ :=
    (Category.comp_id _).trans (CommAlgCat.hom_ext (AlgHom.ext fun s => (he s).symm))
  let χ := Functor.IsStronglyCocartesian.map Z.p φ f hc (pointLiftHom z a)
  have : Z.p.IsHomLift (CommAlgCat.ofHom σ) χ :=
    Functor.IsStronglyCocartesian.map_isHomLift Z.p φ f hc (pointLiftHom z a)
  refine ⟨CommAlgCat.ofHom σ, ⟨⟨CommAlgCat.ofHom σ, fun _ => ?_⟩, χ, ?_⟩, e.symm.bijective, rfl,
    CommAlgCat.hom_ext (AlgHom.ext he), hσ⟩
  · refine (congrArg (_⁻¹ * ·) hg.symm).trans (inv_mul_cancel _) ▸ one_mem _
  · exact comp_eqToHom_of_isHomLift (CommAlgCat.ofHom σ) χ v.base_eq.symm (obj_pointLift z a).symm

end SatakeTheory.MainEquivalence
