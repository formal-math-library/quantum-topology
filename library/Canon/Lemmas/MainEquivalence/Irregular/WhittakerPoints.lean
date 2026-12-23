import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriOrbit

/-!
# Points of the Whittaker orbits over algebras

Over a reduced algebra of finite type a loop with values in the orbit of `t ^ ν` is, up to arcs, a
value of the universal point of the orbit at exactly one point.  So arcs in the opposite Iwahori
subgroup permute the points of the orbit of `t ^ μ` for the loops in `N` that are `1` at `t = 0`.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_orbitPoint`: the points of an orbit.
* `SatakeTheory.MainEquivalence.exists_orbitPoint_mul`: the action of the opposite Iwahori subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra MvPolynomial SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)

/-- A positive root is positive on a coweight that is positive on the simple roots. -/
theorem RootPairing.Base.root'_pos_of_isPos {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base) {μ : Y}
    (hμ : ∀ i ∈ b.support, 0 < P.root' i μ) {i : ι} (hi : b.IsPos i) : 0 < P.root' i μ :=
  IsPos.induction_on_add (p := fun i ↦ 0 < P.root' i μ) hi hμ fun i j l hl hi hj ↦ by
    have h : P.root' l μ = P.root' i μ + P.root' j μ := by
      rw [RootPairing.root', hl, map_add]
      rfl
    rw [h]
    exact add_pos hi (hμ j hj)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {m : ι → ℤ} {ν : Y} {R S A : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [CommRing A] [Algebra k A]

/-- The universal point of an orbit does not depend on the coefficients. -/
theorem map_orbitPoint_eq {f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] A}
    {f' : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[k] A}
    (h : ∀ a, f (MvPolynomial.X a) = f' (MvPolynomial.X a)) :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitPoint b m ν R) =
      pointsMap k H (mapCoeffAlgHom f') (D.orbitPoint b m ν S) := by
  have key (s : ℕ → Prop) [DecidablePred s] : mapCoeffAlgHom f ∘ D.orbitParameter b m ν R s =
      mapCoeffAlgHom f' ∘ D.orbitParameter b m ν S s := funext fun i ↦ by
    simp only [Function.comp_apply, mapCoeff_orbitParameter, h]
  rw [orbitPoint, orbitPoint, map_mul, map_mul, map_orbitLoop, map_orbitLoop, key, key]
  exact congrArg _ ((map_constantLoop k H (CommAlgCat.ofHom f) _).trans
    (map_constantLoop k H (CommAlgCat.ofHom f') _).symm)

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {m : ι → ℤ} {S : Type u} [CommRing S] [Algebra k S]

include hroot hev htor hpos in
/-- **The points of a Whittaker orbit** over reduced algebras of finite type. -/
theorem existsUnique_orbitPoint (ν : X →+ ℤ)
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    [Algebra.FiniteType k A] [IsReduced A] {g : LoopGroup k H A}
    (hg : ∀ ψ : A →ₐ[k] k, ∃ u ∈ D.monomials (D.orbitRoots b m ν),
      (D.tpow (.ofAdd ν))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g ∈
        (ArcGroup.toLoopGroup k H k).range) :
    ∃! f : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[S] A,
      (pointsMap k H (mapCoeffAlgHom (f.restrictScalars k)) (D.orbitPoint b m ν S))⁻¹ * g ∈
        (ArcGroup.toLoopGroup k H A).range := by
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨z, hz⟩ := b.exists_forall_root'_pos
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le fun i ↦ m i
  have hy (i : ι) (hi : b.IsPos i) : m i ≤ D.P.root' i (N₀.toNat • z) := by
    rw [map_nsmul, nsmul_eq_mul]
    have h1 := hN₀ i
    have h2 := hz i hi
    have h3 := Int.self_le_toNat N₀
    nlinarith
  obtain ⟨h1, h2⟩ := exists_orbitLoop D F hroot hev htor b hpos ρ ν (N₀.toNat • z) hm hy
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint (ν + N₀.toNat • z))
  obtain ⟨h3, h4⟩ := h1 N (hasLevel_iff_isBounded.1 (hN N le_rfl))
  obtain ⟨f₀, hf₀⟩ := h2 A g hg
  have key (f : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[S] A) :
      pointsMap k H (mapCoeffAlgHom (f.restrictScalars k)) (D.orbitPoint b m ν S) =
        pointsMap k H (mapCoeffAlgHom (aeval fun a ↦ f (MvPolynomial.X a)))
          (D.orbitPoint b m ν k) := D.map_orbitPoint_eq b fun a ↦ by simp
  have h5 : pointsMap k H (mapCoeffAlgHom f₀) (D.orbitPoint b m ν k) =
      pointsMap k H (mapCoeffAlgHom f₀) (D.orbitLoop b m ν k) *
        constantLoop k H (.of k A) (D.tpow (.ofAdd ν)) := by
    rw [CellDatum.orbitPoint, map_mul]
    exact congrArg _ (map_constantLoop k H (CommAlgCat.ofHom f₀) _)
  rw [← h5] at hf₀
  refine ⟨aeval fun a ↦ f₀ (MvPolynomial.X a), ?_, fun f hf ↦ ?_⟩
  · beta_reduce
    rw [key, show (aeval fun a ↦ _) = f₀ from algHom_ext fun a ↦ by simp]
    exact hf₀
  · beta_reduce at hf
    rw [key] at hf
    have h6 := mul_mem hf (inv_mem hf₀)
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h6
    have h7 := eq_of_inv_mul_mem h3 h6
    exact MvPolynomial.algHom_ext fun a ↦ by
      simpa using DFunLike.congr_fun h7 (MvPolynomial.X a)

variable {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : X →+ ℤ}
  (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ) {c : ArcGroup k H S} (hc : D.IsIwahoriArc b' c)

omit [CharZero k] [Algebra.Smooth k H] [Module.Free ℤ X] [Module.Finite ℤ X] in
include hb' hμ hc in
/-- The values of an arc in the opposite Iwahori subgroup times the universal point lie in the
orbit. -/
theorem exists_monomials_mul_orbitPoint
    (ψ : MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S →ₐ[k] k) :
    ∃ u ∈ D.monomials (D.orbitRoots b (fun _ ↦ -1) μ), (D.tpow (.ofAdd μ))⁻¹ * u⁻¹ *
      pointsMap k H (mapCoeffAlgHom ψ)
        (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k S _))
          (ArcGroup.toLoopGroup k H S c) * D.orbitPoint b (fun _ ↦ -1) μ S) ∈
            (ArcGroup.toLoopGroup k H k).range := by
  let u₀ := pointsMap k H (mapCoeffAlgHom ψ) (D.orbitLoop b (fun _ ↦ -1) μ S)
  have hu₀ : u₀ ∈ D.iwahori b' := by
    refine (iSup₂_le fun p hp ↦ ?_ : D.monomials _ ≤ _) (D.map_orbitLoop_mem_monomials b ψ)
    rintro _ ⟨r, rfl⟩
    have h0 : - -1 ≤ p.2 := hp.2.1
    exact D.loopRoot_le_iwahori b' (.inl (by omega))
      (D.x_mem_loopRoot (LaurentSeries.single_mem_degreeGE _ r))
  have h1 := mul_mem (hc (ψ.comp (IsScalarTower.toAlgHom k S _))) hu₀
  obtain ⟨u, hu, h2⟩ := D.exists_movingSubgroup_mul (l := μ) h1
  have hμ' (i : ι) (hi : ¬ b.IsPos i) : D.P.root' i μ ≤ 0 := by
    let := D.P.indexNeg
    have h := b.root'_pos_of_isPos hμ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
    have h3 : D.P.root' (-i) μ = -D.P.root' i μ := by simp [RootPairing.root']
    omega
  refine ⟨u, ?_, ?_⟩
  · refine (iSup_le fun p ↦ CellDatum.monomialRoot_le_monomials ?_ : D.movingSubgroup b' μ ≤ _) hu
    obtain ⟨⟨i, n⟩, h, h'⟩ := p
    have h3 : b.IsPos i := by
      by_contra h3
      have := hμ' i h3
      have := h.nonneg D
      dsimp at *
      omega
    refine ⟨h3, ?_, h'⟩
    rcases h with h | ⟨-, h⟩
    · dsimp at *
      omega
    · exact ((hb' i).1 h h3).elim
  · have h3 : pointsMap k H (mapCoeffAlgHom ψ) (constantLoop k H (.of k _)
        (D.tpow (.ofAdd μ))) = D.tpow (.ofAdd μ) :=
      (map_constantLoop k H (CommAlgCat.ofHom ψ) _).trans (constantLoop_self k H _)
    rw [map_mul, CellDatum.orbitPoint, map_mul, h3, pointsMap_pointsMap,
      ← LaurentSeries.mapCoeffAlgHom_comp]
    simpa only [mul_assoc] using h2

include hroot hev htor hpos hb' hμ hc in
/-- **Arcs in the opposite Iwahori subgroup permute the orbit of `t ^ μ`.** -/
theorem exists_orbitPoint_mul [Algebra.Smooth k S] :
    ∃ σ : MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S ≃ₐ[S]
      MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S,
      (D.orbitPoint b (fun _ ↦ -1) μ S)⁻¹ *
        pointsMap k H (mapCoeffAlgHom (σ.toAlgHom.restrictScalars k))
          (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k S _))
            (ArcGroup.toLoopGroup k H S c) * D.orbitPoint b (fun _ ↦ -1) μ S) ∈
              (ArcGroup.toLoopGroup k H _).range := by
  let A := MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S
  have : Algebra.Smooth S A := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A := Algebra.Smooth.comp k S A
  have : Algebra.FiniteType k A := inferInstance
  have : IsReduced A := Algebra.Smooth.isReduced_of_field k
  have hm (i j l : ι) (_ : D.P.root l = D.P.root i + D.P.root j) : (-1 : ℤ) + -1 ≤ -1 := by omega
  let W := D.orbitPoint b (fun _ ↦ -1) μ S
  let Φ (f : A →ₐ[S] A) : LoopGroup k H A →* LoopGroup k H A :=
    pointsMap k H (mapCoeffAlgHom (f.restrictScalars k))
  let C : ArcGroup k H S →* LoopGroup k H A :=
    (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k S A))).comp
      (ArcGroup.toLoopGroup k H S)
  have hC (f : A →ₐ[S] A) (c : ArcGroup k H S) : Φ f (C c) = C c := by
    have h : (f.restrictScalars k).comp (IsScalarTower.toAlgHom k S A) =
        IsScalarTower.toAlgHom k S A := AlgHom.ext f.commutes
    simp only [Φ, C, MonoidHom.comp_apply, pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp,
      h]
  have hΦ (f f' : A →ₐ[S] A) (g : LoopGroup k H A) : Φ (f.comp f') g = Φ f (Φ f' g) := by
    simp only [Φ, pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp]
    rfl
  have hΦ' (f : A →ₐ[S] A) {g : LoopGroup k H A} (hg : g ∈ (ArcGroup.toLoopGroup k H A).range) :
      Φ f g ∈ (ArcGroup.toLoopGroup k H A).range := map_mem_range_toLoopGroup hg _
  have hex {c : ArcGroup k H S} (hc : D.IsIwahoriArc b' c) :
      ∃ f : A →ₐ[S] A, (Φ f W)⁻¹ * (C c * W) ∈ (ArcGroup.toLoopGroup k H A).range :=
    (existsUnique_orbitPoint D F hroot hev htor b hpos μ hm
      (exists_monomials_mul_orbitPoint D b hb' hμ hc)).exists
  have huniq {f : A →ₐ[S] A} (hf : (Φ f W)⁻¹ * W ∈ (ArcGroup.toLoopGroup k H A).range) :
      f = AlgHom.id S A := by
    have hone : D.IsIwahoriArc b' (1 : ArcGroup k H S) := fun ψ ↦ by simp [one_mem]
    have h1 := existsUnique_orbitPoint (S := S) (A := A) D F hroot hev htor b hpos μ hm
      (exists_monomials_mul_orbitPoint D b hb' hμ hone)
    refine h1.unique ?_ ?_
    · simpa using hf
    · have h2 : pointsMap k H (mapCoeffAlgHom ((AlgHom.id S A).restrictScalars k)) W = W := by
        rw [show (AlgHom.id S A).restrictScalars k = AlgHom.id k A from rfl,
          LaurentSeries.mapCoeffAlgHom_id]
        rfl
      rw [h2, map_one, map_one, one_mul, inv_mul_cancel]
      exact one_mem _
  obtain ⟨f, hf⟩ := hex hc
  obtain ⟨f', hf'⟩ := hex (c := c⁻¹) fun ψ ↦ by simpa using hc ψ
  have h1 {f f' : A →ₐ[S] A} {c : ArcGroup k H S}
      (hf : (Φ f W)⁻¹ * (C c * W) ∈ (ArcGroup.toLoopGroup k H A).range)
      (hf' : (Φ f' W)⁻¹ * (C c⁻¹ * W) ∈ (ArcGroup.toLoopGroup k H A).range) :
      f.comp f' = AlgHom.id S A := huniq (by
    have h2 := mul_mem (hΦ' f hf') hf
    rw [map_mul, map_inv, map_mul, hC, map_inv] at h2
    rw [hΦ]
    convert h2 using 1
    group)
  refine ⟨AlgEquiv.ofAlgHom f' f (h1 hf' (by rwa [inv_inv])) (h1 hf hf'), ?_⟩
  change W⁻¹ * Φ f' (C c * W) ∈ _
  have h2 := inv_mem hf'
  rw [map_inv] at h2
  rw [map_mul, hC]
  convert h2 using 1
  group

end SatakeTheory.MainEquivalence
