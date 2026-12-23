import Canon.Lemmas.MainEquivalence.CasselmanShalika.DepthCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts

/-!
# The root points on the Whittaker orbits

Let `m` be proportional to the pairing of the roots with a coweight.  The affine roots `(β, n)` with
`0 < n + m β`, or `n = -m β` and `β` positive, are those of an alcove.  Their root points keep the
orbit of `t ^ ν`, for `ν` with `0 < m α + ⟨α, ν⟩` at the simple roots `α`.  They keep the character
`orbitCharacter` of its universal point, except for the root points `x_α (c t ^ (-m α))` of the
simple roots, which add `c` to it.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitLoop_inv_mul`: families of loops with values in the orbit.
* `SatakeTheory.MainEquivalence.exists_x_mul_orbitLoop`: this statement.
-/

universe u

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup constantLoop)
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {m : ι → ℤ}

/-- The affine roots of the group of a character are those of an alcove, and its simple affine roots
are the lowest ones. -/
theorem exists_characterPoint [Finite ι] [D.P.IsReduced] {q : ℤ} (hq : 0 < q) {w : Y}
    (hw : ∀ i, D.P.root' i w = q * m i) :
    ∃ (S : ℤ) (z r : Y), (∀ i, b.IsPos i → 0 < D.P.root' i r ∧ D.P.root' i r < S) ∧
      b.IsAlcovePoint S z ∧
      (∀ i n, (i, n) ∈ D.alcoveRoots S z ↔ D.IsPosAffine b i (n + m i)) ∧
      (∀ p ∈ D.alcoveRoots S z, 2 ≤ S * p.2 + D.P.root' p.1 z) ∧
      ∀ j ∈ b.support, D.P.root' j z < S * m j + 2 * 2 := by
  classical
  have := Fintype.ofFinite ι
  let := D.P.indexNeg
  set r : Y := ∑ᶠ i ∈ {i | b.IsPos i}, D.P.coroot i with hr
  have h2 (j : ι) (hj : j ∈ b.support) : D.P.root' j r = 2 := b.root'_finsum_coroot_isPos hj
  have hpos (i : ι) (hi : b.IsPos i) : 2 ≤ D.P.root' i r := by
    refine hi.induction_on_add (p := fun i => 2 ≤ D.P.root' i r) (fun j hj => (h2 j hj).ge)
      fun i j l hl hi hj => ?_
    have : D.P.root' l r = D.P.root' i r + D.P.root' j r := by
      rw [RootPairing.root', hl, map_add, LinearMap.add_apply]
    have := h2 j hj
    omega
  have hneg (i : ι) (hi : ¬b.IsPos i) : D.P.root' i r ≤ -2 := by
    have := hpos _ ((RootPairing.Base.IsPos.or_neg b i).resolve_left hi)
    have h2 : D.P.root' (-i) r = -D.P.root' i r := by
      simp [RootPairing.root', RootPairing.indexNeg_neg]
    omega
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, |D.P.root' i r| ≤ B :=
    ⟨∑ i, |D.P.root' i r|, fun i => Finset.single_le_sum (f := fun i => |D.P.root' i r|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩
  have hB0 (i : ι) := abs_le.1 (hB i)
  have hS (i : ι) (n : ℤ) : q * (|B| + 2) * n + D.P.root' i ((|B| + 2) • w + r) =
      q * (|B| + 2) * (n + m i) + D.P.root' i r := by
    rw [map_add, map_smul, hw, smul_eq_mul]
    ring
  have hBB := le_abs_self B
  have key (i : ι) (n : ℤ) : (D.IsPosAffine b i (n + m i) ∧
      2 ≤ q * (|B| + 2) * (n + m i) + D.P.root' i r) ∨ (¬D.IsPosAffine b i (n + m i) ∧
        q * (|B| + 2) * (n + m i) + D.P.root' i r < 0) := by
    have hi := hB0 i
    have hq' : |B| + 2 ≤ q * (|B| + 2) := by nlinarith [abs_nonneg B]
    rcases lt_trichotomy (n + m i) 0 with hn | hn | hn
    · have : q * (|B| + 2) * (n + m i) ≤ -(q * (|B| + 2)) := by nlinarith [abs_nonneg B]
      refine .inr ⟨fun h => ?_, by linarith⟩
      rcases h with h | h <;> omega
    · rw [hn, mul_zero, zero_add]
      by_cases hi : b.IsPos i
      · exact .inl ⟨.inr ⟨rfl, hi⟩, hpos i hi⟩
      · refine .inr ⟨fun h => ?_, by linarith [hneg i hi]⟩
        rcases h with h | h
        · exact lt_irrefl _ h
        · exact hi h.2
    · have : q * (|B| + 2) ≤ q * (|B| + 2) * (n + m i) := by nlinarith [abs_nonneg B]
      exact .inl ⟨.inl hn, by linarith⟩
  refine ⟨q * (|B| + 2), (|B| + 2) • w + r, r, fun i hi => ?_, fun i n => ?_, fun i n => ?_,
    fun p hp => ?_, fun j hj => ?_⟩
  · have := hpos i hi
    have := hB0 i
    exact ⟨by omega, by nlinarith [abs_nonneg B]⟩
  · rw [hS]
    rcases key i n with h | h <;> omega
  · change 0 < q * (|B| + 2) * n + D.P.root' i ((|B| + 2) • w + r) ↔ _
    rw [hS]
    rcases key i n with h | h
    · exact iff_of_true (by omega) h.1
    · exact iff_of_false (by omega) h.1
  · rw [hS]
    change 0 < q * (|B| + 2) * p.2 + D.P.root' p.1 ((|B| + 2) • w + r) at hp
    rw [hS] at hp
    rcases key p.1 p.2 with h | h <;> omega
  · have := hS j 0
    rw [h2 j hj] at this
    linarith

variable {D b}

/-- The affine roots that move a sufficiently dominant translation. -/
theorem movingRoots_eq_orbitRoots [Finite ι] {q : ℤ} (hq : 0 < q) {w : Y}
    (hw : ∀ i, D.P.root' i w = q * m i) {S : ℤ} {z ν : Y}
    (hz : ∀ i n, (i, n) ∈ D.alcoveRoots S z ↔ D.IsPosAffine b i (n + m i))
    (hν : ∀ j ∈ b.support, 0 < m j + D.P.root' j ν) :
    D.movingRoots S z ν = D.orbitRoots b m ν := by
  let := D.P.indexNeg
  have hpos (i : ι) (hi : b.IsPos i) : 0 < m i + D.P.root' i ν := by
    refine hi.induction_on_add (p := fun i => 0 < m i + D.P.root' i ν) hν fun i j l hl hi hj => ?_
    have hadd (v : Y) : D.P.root' l v = D.P.root' i v + D.P.root' j v := by
      rw [RootPairing.root', hl, map_add, LinearMap.add_apply]
    have h1 := hadd w
    rw [hw, hw, hw, ← mul_add] at h1
    have := hν j hj
    rw [mul_left_cancel₀ hq.ne' h1, hadd]
    omega
  ext ⟨i, n⟩
  change (i, n) ∈ D.alcoveRoots S z ∧ n < D.P.root' i ν ↔
    b.IsPos i ∧ -m i ≤ n ∧ n < D.P.root' i ν
  rw [hz]
  by_cases hi : b.IsPos i
  · simp only [IsPosAffine, hi, and_true, true_and]
    omega
  · have h1 := hpos _ ((RootPairing.Base.IsPos.or_neg b i).resolve_left hi)
    have hneg (v : Y) : D.P.root' (-i) v = -D.P.root' i v := by
      simp [RootPairing.root', RootPairing.indexNeg_neg]
    have h2 := hneg w
    rw [hw, hw, ← mul_neg] at h2
    rw [mul_left_cancel₀ hq.ne' h2, hneg] at h1
    simp only [IsPosAffine, hi, and_false, or_false, false_and, iff_false]
    omega

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement SatakeTheory.OneLabel

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

omit [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Finite ι] [D.P.IsReduced] in
include hpos in
/-- The values of an additive function at the universal point of an orbit. -/
theorem character_orbitLoop {m : ι → ℤ} {ν : X →+ ℤ} {J : LoopGroup k H k → Prop}
    (hJ : ∀ u ∈ D.monomials (D.orbitRoots b m ν), J u) {ψ : LoopGroup k H k → k}
    (hadd : ∀ g g', J g → J g' → ψ (g * g') = ψ g + ψ g')
    (hx : ∀ i r, ψ (D.x i r) = open Classical in if i ∈ b.support then r.coeff (-m i) else 0)
    (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] k) :
    ψ (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k)) = f (D.orbitCharacter b m ν k) := by
  classical
  have h1 : ψ 1 = 0 := by simpa using hadd 1 1 (hJ 1 (one_mem _)) (hJ 1 (one_mem _))
  have hmem (s : ℕ → Prop) [DecidablePred s] : D.rootProduct b (mapCoeffAlgHom f ∘
      D.orbitParameter b m ν k s) ∈ D.monomials (D.orbitRoots b m ν) :=
    D.rootProduct_mem b (D.x_orbitParameter_mem_monomials b f _)
  have key (s : ℕ → Prop) [DecidablePred s] :
      ψ (D.rootProduct b (mapCoeffAlgHom f ∘ D.orbitParameter b m ν k s)) =
        ∑ i : b.support, f ((D.orbitParameter b m ν k s
          ⟨i, b.isPos_of_mem_support i.2⟩).coeff (-m i)) := by
    set F : ι → LoopGroup k H k := fun i => if hi : b.IsPos i then
      D.x i ((mapCoeffAlgHom f ∘ D.orbitParameter b m ν k s) ⟨i, hi⟩) else 1 with hF
    have hFmem (i : ι) : F i ∈ D.monomials (D.orbitRoots b m ν) := by
      rw [hF]
      beta_reduce
      split_ifs with hi
      · exact D.x_orbitParameter_mem_monomials b f _ ⟨i, hi⟩
      · exact one_mem _
    have hL (L : List ι) : ψ (L.map F).prod = (L.map fun i => ψ (F i)).sum := by
      induction L with
      | nil => simpa using h1
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, hadd _ _ (hJ _ (hFmem i)) (hJ _ (Subgroup.list_prod_mem _
          fun g hg => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg; exact hFmem j)), ih,
          List.map_cons, List.sum_cons]
    have hsub : b.support ⊆ D.lpos.toFinset := fun i hi => by
      rw [List.mem_toFinset, hpos]
      exact b.isPos_of_mem_support hi
    refine (hL _).trans ((List.sum_toFinset _ D.lpos_nodup).symm.trans ?_)
    rw [← Finset.sum_subset hsub fun i hi hi' => ?_, ← Finset.sum_coe_sort]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF]
      beta_reduce
      rw [dif_pos (b.isPos_of_mem_support i.2), hx, if_pos i.2, Function.comp_apply,
        LaurentSeries.coeff_mapCoeffAlgHom]
    · rw [hF]
      beta_reduce
      rw [dif_pos ((hpos i).1 (List.mem_toFinset.1 hi)), hx, if_neg hi']
  rw [D.map_orbitLoop, hadd _ _ (hJ _ (hmem _)) (hJ _ (hmem _)), key, key, CellDatum.orbitCharacter,
    map_sum, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [CellDatum.orbitParameter, HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · rw [HahnSeries.coeff_single_of_ne, map_zero]
    change -m i.1 ≠ (j : ℤ) - m i.1
    omega
  · rw [HahnSeries.coeff_zero, map_zero]

include hroot hev htor hpos in
/-- **Families of loops with values in an orbit** are values of its universal point up to arcs. -/
theorem exists_orbitLoop_inv_mul (ρ : MatrixRealisation k H) {m : ι → ℤ} {q : ℤ} (hq : 0 < q)
    {w : X →+ ℤ} (hw : ∀ i, D.P.root' i w = q * m i) {ν : X →+ ℤ} {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] [IsReduced S] {g : LoopGroup k H S}
    (hg : ∀ ψ : S →ₐ[k] k, ∃ u ∈ D.monomials (D.orbitRoots b m ν),
      (D.tpow (ofAdd ν))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g ∈
        (ArcGroup.toLoopGroup k H k).range) :
    ∃ f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S,
      (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd ν)))⁻¹ * g ∈
          (ArcGroup.toLoopGroup k H S).range := by
  have := Fintype.ofFinite ι
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  obtain ⟨S₀, -, r, hr, -⟩ := D.exists_characterPoint b hq hw
  refine (exists_orbitLoop D F hroot hev htor b hpos ρ ν ((∑ i, |m i|) • r) (fun i j l hl => ?_)
    fun i hi => ?_).2 S g hg
  · have h1 : D.P.root' l w = D.P.root' i w + D.P.root' j w := by
      rw [hroot', hroot', hroot', hl, map_add]
    rw [hw, hw, hw, ← mul_add] at h1
    exact (mul_left_cancel₀ hq.ne' h1).ge
  · have h1 : |m i| ≤ ∑ i, |m i| := Finset.single_le_sum (f := fun i => |m i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [map_smul, smul_eq_mul]
    nlinarith [hr i hi, le_abs_self (m i), abs_nonneg (m i)]

include hroot hev htor hpos in
/-- **The root points keep the orbits and add to the character.** -/
theorem exists_x_mul_orbitLoop (ρ : MatrixRealisation k H) {m : ι → ℤ} {q : ℤ} (hq : 0 < q)
    {w : X →+ ℤ} (hw : ∀ i, D.P.root' i w = q * m i) {ν : X →+ ℤ}
    (hν : ∀ j ∈ b.support, 0 < m j + D.P.root' j ν) {S : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] [IsReduced S] (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S)
    {i : ι} {n : ℤ} (hin : D.IsPosAffine b i (n + m i)) (c : S) :
    ∃ f' : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S,
      (pointsMap k H (mapCoeffAlgHom f') (D.orbitLoop b m ν k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd ν)))⁻¹ *
          (D.x i (HahnSeries.single n c) * (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
            constantLoop k H (.of k S) (D.tpow (ofAdd ν)))) ∈ (ArcGroup.toLoopGroup k H S).range ∧
      f' (D.orbitCharacter b m ν k) = f (D.orbitCharacter b m ν k) +
        open Classical in if i ∈ b.support ∧ n = -m i then c else 0 := by
  classical
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  obtain ⟨S₀, z, r, hr, hz, hA, h2, hψ⟩ := D.exists_characterPoint b hq hw
  obtain ⟨ψ, hadd, hx, hνψ⟩ := CellDatum.exists_character (S := S₀) (δ := 2) (z := z) b m hψ
  have hJ : ∀ u ∈ D.monomials (D.alcoveRoots S₀ z), D.IsDeep S₀ 2 z u := fun u hu =>
    CellDatum.isDeep_of_mem_monomials (by norm_num) h2 hu
  have hmov := CellDatum.movingRoots_eq_orbitRoots hq hw hA hν
  have hle : D.monomials (D.orbitRoots b m ν) ≤ D.monomials (D.alcoveRoots S₀ z) := by
    rw [← hmov]
    exact iSup₂_le fun p hp => CellDatum.monomialRoot_le_monomials hp.1
  have hval' (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) (φ : S →ₐ[k] k) :
      pointsMap k H (mapCoeffAlgHom φ) (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd ν))) =
      pointsMap k H (mapCoeffAlgHom (φ.comp f)) (D.orbitLoop b m ν k) * D.tpow (ofAdd ν) := by
    rw [map_mul]
    exact congrArg₂ _ (pointsMap_pointsMap _ _ _)
      ((map_constantLoop k H (CommAlgCat.ofHom φ) _).trans (constantLoop_self k H _))
  have hval (φ : S →ₐ[k] k) : pointsMap k H (mapCoeffAlgHom φ) (D.x i (HahnSeries.single n c) *
      (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd ν)))) = D.x i (HahnSeries.single n (φ c)) *
      (pointsMap k H (mapCoeffAlgHom (φ.comp f)) (D.orbitLoop b m ν k) * D.tpow (ofAdd ν)) := by
    rw [map_mul, hval']
    exact congrArg (· * _) ((D.map_x _ _ _).trans (congrArg _ (CellDatum.mapCoeff_single φ n c)))
  have hx' (φ : S →ₐ[k] k) : D.x i (HahnSeries.single n (φ c)) ∈
      D.monomials (D.alcoveRoots S₀ z) :=
    CellDatum.monomialRoot_le_monomials ((hA i n).2 hin) ⟨_, rfl⟩
  have hU (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] k) := D.map_orbitLoop_mem_monomials b f
  obtain ⟨f', hf'⟩ := exists_orbitLoop_inv_mul D F hroot hev htor b hpos ρ hq hw fun φ => by
    rw [hval, ← mul_assoc (D.x _ _)]
    have := D.exists_moving_mul_of_mem b hr hz ν (mul_mem (hx' φ) (hle (hU (φ.comp f))))
    rwa [hmov] at this
  refine ⟨f', hf', eq_of_forall_algHom (k := k) fun φ => ?_⟩
  have h1 := map_mem_range_toLoopGroup hf' φ
  rw [map_mul, hval, map_inv, hval'] at h1
  have hψU := character_orbitLoop D b hpos (fun u hu => hJ u (hle hu)) hadd hx (ν := ν)
  have h3 := hνψ ν hν _ h1
  have e : D.tpow (ofAdd ν) * ((pointsMap k H (mapCoeffAlgHom (φ.comp f')) (D.orbitLoop b m ν k) *
      D.tpow (ofAdd ν))⁻¹ * (D.x i (HahnSeries.single n (φ c)) *
        (pointsMap k H (mapCoeffAlgHom (φ.comp f)) (D.orbitLoop b m ν k) * D.tpow (ofAdd ν)))) *
          (D.tpow (ofAdd ν))⁻¹ =
      (pointsMap k H (mapCoeffAlgHom (φ.comp f')) (D.orbitLoop b m ν k))⁻¹ *
        (D.x i (HahnSeries.single n (φ c)) *
          pointsMap k H (mapCoeffAlgHom (φ.comp f)) (D.orbitLoop b m ν k)) := by group
  rw [e] at h3
  have h4 := hadd _ _ (hJ _ (hle (hU (φ.comp f'))))
    (hJ _ (mul_mem (inv_mem (hle (hU (φ.comp f')))) (mul_mem (hx' φ) (hle (hU (φ.comp f))))))
  rw [mul_inv_cancel_left, h3, add_zero, hadd _ _ (hJ _ (hx' φ)) (hJ _ (hle (hU _))), hψU, hψU,
    hx] at h4
  refine h4.symm.trans ?_
  rw [map_add, add_comm]
  refine congrArg _ ?_
  by_cases hi : i ∈ b.support
  · rw [if_pos hi, HahnSeries.coeff_single]
    by_cases hn : n = -m i
    · rw [if_pos hn.symm, if_pos ⟨hi, hn⟩]
    · rw [if_neg (Ne.symm hn), if_neg fun h => hn h.2, map_zero]
  · rw [if_neg hi, if_neg fun h => hi h.1, map_zero]

end SatakeTheory.MainEquivalence
