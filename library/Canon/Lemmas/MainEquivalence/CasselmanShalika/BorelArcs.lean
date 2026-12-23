import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Irregular.WhittakerPoints

/-!
# Arcs of a Borel subgroup and Whittaker orbits

Translations carry the loops in the unipotent radical of a Borel subgroup with bounded poles to arcs
of the Borel subgroup.  So the orbit of a dominant translation under these arcs is a translate of a
Whittaker orbit, and its points are the values of a universal point over an affine space.

## Main results

* `SatakeTheory.MainEquivalence.exists_arc_orbitPoint`: the universal point comes from an arc.
* `SatakeTheory.MainEquivalence.existsUnique_orbitPoint_of_arc`: the points of the orbit.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} [Algebra.Smooth k H] {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hpos

/-- A Borel subgroup is determined by its positive roots. -/
theorem borel_eq_borelIdeal : P.borel = R.borelIdeal b := by
  obtain ⟨b', hb'⟩ := R.exists_base_borel_eq
  have h : {i | b'.IsPos i} = {i | b.IsPos i} :=
    D.P.root.injective.image_injective ((R.positiveRoots_eq hb').symm.trans hpos)
  rw [hb']
  change generatedIdeal (R.torusRootSpan {i | b'.IsPos i}) =
    generatedIdeal (R.torusRootSpan {i | b.IsPos i})
  rw [h]

/-- The unipotent radical of a Borel subgroup is determined by its positive roots. -/
theorem radical_eq_radicalIdeal : P.radical = R.radicalIdeal b :=
  P.isUnipotentRadical.unique (by
    rw [borel_eq_borelIdeal R hpos]
    exact R.isUnipotentRadical b)

include R htor hlpos in
/-- Arcs of the Borel subgroup lie in the Iwahori subgroup. -/
theorem comap_toLoopGroup_mem_iwahori (h : ArcGroup k (H ⧸ P.borel) k) :
    Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) k h) ∈ D.iwahori b := by
  have : ConnectedSpace (PrimeSpectrum H) := by
    have : UniqueSums Λ :=
      (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain (AddMonoidAlgebra k Λ) := NoZeroDivisors.to_isDomain _
    have := D.cell.1.isDomain
    infer_instance
  have hH := R.isReductive b
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hr h
  obtain ⟨a, ha⟩ := D.exists_pos_eq R htor b hlpos fun c hc =>
    subgroupPoints_vanish P.radical n (radical_eq_radicalIdeal R hpos ▸ hc)
  have h1 := congrArg (ArcGroup.toLoopGroup k H k) (hn.trans (congrArg _ ha))
  rw [map_mul, map_list_prod, List.map_map, ← htor] at h1
  refine h1 ▸ mul_mem (D.torusArcs_le_iwahori b ⟨_, fun x => ?_, (D.map_tor _ _).symm⟩)
    (Subgroup.list_prod_mem _ fun p hp => ?_)
  · exact LaurentSeries.mem_degreeGE_zero_iff.2 ⟨_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact D.loopRoot_le_iwahori b (.inr ⟨rfl, (hlpos i).1 hi⟩)
      ⟨_, LaurentSeries.mem_degreeGE_zero_iff.2 ⟨a i, rfl⟩, (D.map_x _ _ _).symm⟩

include R hev htor in
/-- **The universal loops of the Whittaker orbits** are arcs of the Borel subgroup between
translations. -/
theorem exists_arc_orbitPoint (ν κ : Λ →+ ℤ) (S : Type u) [CommRing S] [Algebra k S] :
    ∃ h : ArcGroup k (H ⧸ P.borel) (MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i ν) κ) S),
      Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
          (ArcGroup.toLoopGroup k (H ⧸ P.borel) _ h) *
            constantLoop k H (.of k _) (P.loopPoint (ν + κ)) =
        constantLoop k H (.of k _) (P.loopPoint ν) * D.orbitPoint b _ κ S := by
  let A := MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i ν) κ) S
  let t (y : Λ →+ ℤ) : LoopGroup k H A := constantLoop k H (.of k A) (D.tpow (ofAdd y))
  let U : Subgroup (LoopGroup k H A) :=
    ((Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)).comp
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) A)).range.comap (MulAut.conj (t ν)).toMonoidHom
  have hx (i : {i // b.IsPos i}) (j : ℕ) (c : A) :
      D.x i.1 (HahnSeries.single ((j : ℤ) - D.P.root' i ν) c) ∈ U := by
    obtain ⟨h, hh⟩ := exists_subgroupPoints_eq P.borel
      (g := D.x i.1 (PowerSeries.C c * PowerSeries.X ^ j)) fun a ha =>
        D.x_apply_eq_zero R htor b i.2 _ (generatedIdeal_anti le_sup_right
          (borel_eq_borelIdeal R hpos ▸ ha))
    refine ⟨h, ?_⟩
    have h1 := D.tpow_mul_x ν i.1 ((j : ℤ) - D.P.root' i ν) c
    rw [sub_add_cancel, ← mul_inv_eq_iff_eq_mul] at h1
    refine (congrArg (ArcGroup.toLoopGroup k H A) hh).trans (Eq.trans ?_ h1.symm)
    refine (D.map_x _ _ _).trans (congrArg _ ?_)
    change HahnSeries.ofPowerSeries ℤ A _ = _
    rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  obtain ⟨h, hh⟩ : D.orbitLoop b (fun i => D.P.root' i ν) κ S ∈ U := by
    refine mul_mem (D.rootProduct_mem b fun i => ?_) (D.rootProduct_mem b fun i => ?_) <;>
    · refine Finset.sum_induction _ (fun r => D.x i.1 r ∈ U) (fun r s hr hs => ?_) ?_ fun j _ => ?_
      · rw [D.x_add]
        exact mul_mem hr hs
      · rw [D.x_zero]
        exact one_mem _
      · split_ifs
        · exact hx i j _
        · rw [D.x_zero]
          exact one_mem _
  refine ⟨h, ?_⟩
  have h1 : constantLoop k H (.of k A) (P.loopPoint (ν + κ)) = t ν * t κ := by
    rw [BorelTorus.loopPoint_eq_tpow hev htor, ofAdd_add, map_mul]
    exact map_mul (pointsMap k H (mapCoeffAlgHom (Algebra.ofId k A))) _ _
  rw [h1, CellDatum.orbitPoint, BorelTorus.loopPoint_eq_tpow hev htor, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * t κ) (mul_inv_eq_iff_eq_mul.1 hh.symm).symm

include hroot hev htor hlpos in
/-- **The points of the Whittaker orbits**: an arc of the Borel subgroup times a dominant
translation is in one way a value of the universal point. -/
theorem existsUnique_orbitPoint_of_arc {ν κ : Λ →+ ℤ}
    (hν : ∀ j ∈ b.support, 0 < D.P.root' j ν) (hκ : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    {S A : Type u} [CommRing S] [Algebra k S] [CommRing A] [Algebra k A] [Algebra S A]
    [IsScalarTower k S A] [Algebra.FiniteType k A] [IsReduced A]
    (h : ArcGroup k (H ⧸ P.borel) A) :
    ∃! f : MvPolynomial (D.OrbitIndex b (fun i => D.P.root' i ν) κ) S →ₐ[S] A,
      (constantLoop k H (.of k A) (P.loopPoint ν) *
        pointsMap k H (mapCoeffAlgHom (f.restrictScalars k)) (D.orbitPoint b _ κ S))⁻¹ *
          (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
            (ArcGroup.toLoopGroup k (H ⧸ P.borel) A h) *
              constantLoop k H (.of k A) (P.loopPoint (ν + κ))) ∈
                (ArcGroup.toLoopGroup k H A).range := by
  simp only [mul_inv_rev, mul_assoc]
  refine existsUnique_orbitPoint D R hroot hev htor b hlpos κ (fun i j l hl => ?_) fun ψ => ?_
  · rw [RootPairing.root', RootPairing.root', RootPairing.root', hl, map_add]
    rfl
  have hc (y : Λ →+ ℤ) : pointsMap k H (mapCoeffAlgHom ψ)
      (constantLoop k H (.of k A) (P.loopPoint y)) = D.tpow (ofAdd y) :=
    (map_constantLoop k H (CommAlgCat.ofHom ψ) _).trans ((constantLoop_self k H _).trans
      (BorelTorus.loopPoint_eq_tpow hev htor y))
  obtain ⟨u, hu, hu'⟩ := D.exists_movingSubgroup_mul (l := ν + κ)
    (comap_toLoopGroup_mem_iwahori R htor hlpos hpos
      (pointsMap k _ (PowerSeries.mapAlgHom ψ) h))
  refine ⟨(D.tpow (ofAdd ν))⁻¹ * u * D.tpow (ofAdd ν), ?_, ?_⟩
  · have h1 := CellDatum.tpow_monomials (D := D) (y := -ν)
      (A := {p | D.IsMovingRoot b (ν + κ) p.1 p.2})
      (B := D.orbitRoots b (fun i => D.P.root' i ν) κ) (fun p hp => ?_)
      ((iSup_le fun p => CellDatum.monomialRoot_le_monomials p.2 :
        D.movingSubgroup b (ν + κ) ≤ _) hu)
    · rwa [ofAdd_neg, map_inv, inv_inv] at h1
    have h2 := hp.2
    have h3 := hp.1.nonneg D
    rw [map_add] at h2
    refine ⟨by_contra fun hi => ?_, ?_⟩
    · let := D.P.indexNeg
      have h4 := b.root'_pos_of_isPos (μ := ν + κ) (fun j hj => by
        rw [map_add]
        exact add_pos_of_pos_of_nonneg (hν j hj) (hκ j hj))
          ((RootPairing.Base.IsPos.neg_iff_not b p.1).2 hi)
      have h5 : D.P.root' (-p.1) (ν + κ) = -D.P.root' p.1 (ν + κ) := by simp [RootPairing.root']
      rw [h5, map_add] at h4
      omega
    · simp only [map_neg]
      omega
  · have h1 : pointsMap k H (mapCoeffAlgHom ψ) (Points.comap
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) (ArcGroup.toLoopGroup k _ A h)) =
        Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
          (ArcGroup.toLoopGroup k _ k (pointsMap k _ (PowerSeries.mapAlgHom ψ) h)) :=
      congrArg (Points.comap _)
        congr($((arcGroupToLoopGroup k (H ⧸ P.borel)).naturality (CommAlgCat.ofHom ψ)) h).symm
    rw [map_mul, map_inv, map_mul, hc, hc, h1, ofAdd_add, map_mul]
    rw [ofAdd_add, map_mul] at hu'
    convert hu' using 1
    group

end SatakeTheory.MainEquivalence
