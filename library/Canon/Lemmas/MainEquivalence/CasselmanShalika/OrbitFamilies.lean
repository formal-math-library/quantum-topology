import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitCharacter
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriPaving

/-!
# The affine Grassmannian as a union of immersed orbits

Let `m` be proportional to the pairing of the roots with a coweight.  Up to a translation by one
loop the orbits of the root points `x_i (c t ^ n)`, with `0 < n + m i`, or `n = -m i` and `i`
positive, are those of the Iwahori subgroup.  So they are immersed affine spaces, and finitely many
of them have all loops of a given level.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitFamilies`: this statement.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {S : ℤ} {z l : Y}

/-- Sums of affine roots that move a translation do so. -/
theorem add_mem_movingRoots {p q : ι × ℤ} (hp : p ∈ D.movingRoots S z l)
    (hq : q ∈ D.movingRoots S z l) {i : ι} (hi : D.P.root i = D.P.root p.1 + D.P.root q.1) :
    (i, p.2 + q.2) ∈ D.movingRoots S z l := by
  have h1 (y : Y) : D.P.root' i y = D.P.root' p.1 y + D.P.root' q.1 y := by
    rw [RootPairing.root', hi, map_add, LinearMap.add_apply]
  have hp1 : 0 < S * p.2 + D.P.root' p.1 z := hp.1
  have hq1 : 0 < S * q.2 + D.P.root' q.1 z := hq.1
  refine ⟨?_, ?_⟩
  · change 0 < S * (p.2 + q.2) + D.P.root' i z
    rw [h1]
    linarith
  · change p.2 + q.2 < D.P.root' i l
    rw [h1]
    exact add_lt_add hp.2 hq.2

/-- The root points of the fundamental alcove are arcs. -/
theorem monomials_movingRoots_le_range {b : D.P.Base}
    (hz : ∀ i, b.IsPos i → 0 < D.P.root' i z ∧ D.P.root' i z < S) :
    D.monomials (D.movingRoots S z l) ≤ (ArcGroup.toLoopGroup k H k).range :=
  iSup₂_le fun p hp => by
    rintro _ ⟨c, rfl⟩
    exact D.loopRoot_le_range (((mem_alcoveRoots_iff hz).1 hp.1).elim le_of_lt fun h => h.1.ge)
      (D.x_mem_loopRoot (LaurentSeries.single_mem_degreeGE _ c))

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
private theorem map_constant {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] k)
    (v : LoopGroup k H k) : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (.of k A) v) = v :=
  (map_constantLoop k H (CommAlgCat.ofHom f) v).trans (constantLoop_self k H v)

include hH hroot hev htor in
/-- The orbits of the fundamental alcove. -/
private theorem exists_alcoveOrbits (ρ : MatrixRealisation k H) {S : ℤ} {r : X →+ ℤ}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r ∧ D.P.root' i r < S) (v : LoopGroup k H k) :
    ∃ (d : (X →+ ℤ) → ℕ) (U : ∀ l, LoopGroup k H (MvPolynomial (Fin (d l)) k)),
      (∀ N, ∃ s : Finset (X →+ ℤ), (∀ l ∈ s, ∃ h : HasLevel ρ N
          (constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) v⁻¹ * U l),
            IsImmersion (windowPoint h)) ∧
        ∀ g : LoopGroup k H k, ρ.IsBounded N (v⁻¹ * g) → ∃ l ∈ s,
          ∃ f : MvPolynomial (Fin (d l)) k →ₐ[k] k,
            (pointsMap k H (mapCoeffAlgHom f) (U l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) ∧
      ∀ l (f : MvPolynomial (Fin (d l)) k →ₐ[k] k), ∃ g,
        pointsMap k H (mapCoeffAlgHom f) (U l) = v * g ∧ ∃ u ∈ D.monomials (D.movingRoots S r l),
          (D.tpow (ofAdd l))⁻¹ * u⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range := by
  have := hH.1
  have h0 (l : X →+ ℤ) := exists_orbit D F hroot hev htor ρ (A := D.movingRoots S r l) l 0
    (fun p hp => ⟨by
      simpa using ((CellDatum.mem_alcoveRoots_iff hr).1 hp.1).elim le_of_lt fun h => h.1.ge, hp.2⟩)
    fun p hp q hq i hi => CellDatum.add_mem_movingRoots hp hq hi
  choose d r' hinj hrange himm hlift using h0
  refine ⟨d, fun l => constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) v *
    D.cellLoop (r' l) l MvPolynomial.X, fun N => ?_, fun l f =>
      ⟨D.cellLoop (r' l) l (f ∘ MvPolynomial.X), ?_, D.monomialLoop (r' l) (f ∘ MvPolynomial.X),
        D.monomialLoop_mem_monomials _ (fun a => hrange l ▸ ⟨a, rfl⟩) _, ?_⟩⟩
  · have hfin := ρ.finite_setOf_isBounded_loopPoint hH P (N := N)
    refine ⟨hfin.toFinset, fun l hl => ?_, fun g hg => ?_⟩
    · have h := himm l N (by rw [add_zero]; exact hfin.mem_toFinset.1 hl)
      have e : constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) (D.tpow (ofAdd 0)) *
          D.cellLoop (r' l) l MvPolynomial.X =
          constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) v⁻¹ *
            (constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) v *
              D.cellLoop (r' l) l MvPolynomial.X) := by
        rw [ofAdd_zero, map_one, ← mul_assoc]
        refine congrArg (· * _) ((map_one _).trans (Eq.trans ?_ (map_mul
          (pointsMap k H (mapCoeffAlgHom (Algebra.ofId k _))) v⁻¹ v)))
        rw [inv_mul_cancel, map_one]
      rwa [e] at h
    · obtain ⟨l, hl⟩ := D.exists_moving_mul b hr (CellDatum.isAlcovePoint_of_forall hr) (v⁻¹ * g)
      obtain ⟨c, hc⟩ := hlift l k (v⁻¹ * g) fun ψ => by
        have e : pointsMap k H (mapCoeffAlgHom ψ) (v⁻¹ * g) = v⁻¹ * g := by
          rw [Subsingleton.elim ψ (Algebra.ofId k k)]
          exact constantLoop_self k H _
        rwa [e]
      refine ⟨l, hfin.mem_toFinset.2 ?_, MvPolynomial.aeval c, ?_⟩
      · obtain ⟨u, hu, a, ha⟩ := hl
        obtain ⟨a', rfl⟩ := CellDatum.monomials_movingRoots_le_range hr hu
        have := hg.arc_mul_mul_arc a'⁻¹ a⁻¹
        rw [Set.mem_ofPred_eq, P.loopPoint_eq_tpow hev htor]
        convert this using 1
        rw [map_inv, map_inv, ha]
        group
      · have e' : MvPolynomial.aeval (R := k) c ∘ MvPolynomial.X = c :=
          funext (MvPolynomial.aeval_X c)
        rw [map_mul, D.map_cellLoop, mul_inv_rev, mul_assoc, map_constant, e']
        exact hc
  · rw [map_mul, D.map_cellLoop, map_constant]
  · rw [CellDatum.cellLoop, constantLoop_self]
    simp [mul_assoc, one_mem]

include hH hroot hev htor hpos in
/-- **The affine Grassmannian is a union of immersed affine spaces**, and finitely many have all
loops of a given level.  Each of them consists of products of root points with a translation, and is
an orbit when the translation is dominant. -/
theorem exists_orbitFamilies (ρ : MatrixRealisation k H) {m : ι → ℤ} {q : ℤ} (hq : 0 < q)
    {w : X →+ ℤ} (hw : ∀ i, D.P.root' i w = q * m i) :
    ∃ (v : LoopGroup k H k) (d : (X →+ ℤ) → ℕ)
      (U : ∀ l, LoopGroup k H (MvPolynomial (Fin (d l)) k)),
      (∀ N, ∃ s : Finset (X →+ ℤ), (∀ l ∈ s, ∃ h : HasLevel ρ N
          (constantLoop k H (.of k (MvPolynomial (Fin (d l)) k)) v * U l),
            IsImmersion (windowPoint h)) ∧
        ∀ g : LoopGroup k H k, ρ.IsBounded N (v * g) → ∃ l ∈ s,
          ∃ f : MvPolynomial (Fin (d l)) k →ₐ[k] k,
            (pointsMap k H (mapCoeffAlgHom f) (U l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) ∧
      ∀ l, ∃ ν : X →+ ℤ, (∃ (n : ℕ) (r : Fin n → ι × ℤ) (c : Fin n → MvPolynomial (Fin (d l)) k),
          (∀ a, D.IsPosAffine b (r a).1 ((r a).2 + m (r a).1)) ∧
            (D.cellLoop r ν c)⁻¹ * U l ∈ (ArcGroup.toLoopGroup k H _).range) ∧
        ((∀ j ∈ b.support, 0 < m j + D.P.root' j ν) →
          ∃ f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] MvPolynomial (Fin (d l)) k,
            (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
              constantLoop k H (.of k _) (D.tpow (ofAdd ν)))⁻¹ * U l ∈
                (ArcGroup.toLoopGroup k H _).range) := by
  have := hH.1
  obtain ⟨S, z, r, hr, hz, hA, -⟩ := D.exists_characterPoint b hq hw
  obtain ⟨v, hv⟩ := D.exists_mul_moving b hr hz
  obtain ⟨d, U, hU, hUv⟩ := exists_alcoveOrbits hH D F hroot hev htor b ρ hr v
  refine ⟨v⁻¹, d, U, hU, fun l => ?_⟩
  obtain ⟨ν, hν⟩ := hv l
  have hval (ψ : MvPolynomial (Fin (d l)) k →ₐ[k] k) : ∃ u ∈ D.monomials (D.movingRoots S z ν),
      (D.tpow (ofAdd ν))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) (U l) ∈
        (ArcGroup.toLoopGroup k H k).range := by
    obtain ⟨g, hg, h⟩ := hUv l ψ
    rw [hg]
    exact hν g h
  refine ⟨ν, ?_, fun hrel => ?_⟩
  · obtain ⟨n, r₁, -, hr₁, -, h⟩ := exists_orbit D F hroot hev htor ρ
      (A := D.movingRoots S z ν) ν ((q - 1) • ν + w) (fun p hp => ⟨by
        have h1 := ((hA _ _).1 hp.1).elim le_of_lt fun h => h.1.ge
        have h2 := hp.2
        rw [map_add, hw, map_smul, smul_eq_mul]
        nlinarith, hp.2⟩) fun p hp q hq i hi => CellDatum.add_mem_movingRoots hp hq hi
    obtain ⟨c, hc⟩ := h _ _ hval
    exact ⟨n, r₁, c, fun a => (hA _ _).1 (hr₁.subset ⟨a, rfl⟩).1, hc⟩
  · rw [CellDatum.movingRoots_eq_orbitRoots hq hw hA hrel] at hval
    exact exists_orbitLoop_inv_mul D F hroot hev htor b hpos ρ hq hw hval

end SatakeTheory.MainEquivalence
