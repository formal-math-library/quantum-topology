import Canon.Lemmas.MainEquivalence.CasselmanShalika.HigherPoles
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedClosures
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SimpleCoordinates

/-!
# The sum of the residues on closures

The sum of the residues of the coordinates along the simple roots is a function on the semi-infinite
orbit of `1` in the affine Grassmannian.  If it vanishes on some points of the affine space of a
Whittaker orbit, it vanishes on the points of the semi-infinite orbit in their closure.

## Main results

* `SatakeTheory.MainEquivalence.sum_residue_eq_zero_of_mem_closure`: this statement.
-/

universe u

noncomputable section

open AlgebraicGeometry HopfAlgebra SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- A root point whose parameter has finitely many terms is a product of monomial root points. -/
theorem x_mem_monomials {A : Set (ι × ℤ)} {i : ι} {l n : ℤ} {r : LaurentSeries k}
    (hr : ∀ j, r.coeff j ≠ 0 → l ≤ j ∧ j < n) (h : ∀ j, l ≤ j → j < n → (i, j) ∈ A) :
    D.x i r ∈ D.monomials A := by
  have e : r = ∑ j ∈ Finset.Ico l n, HahnSeries.single j (r.coeff j) := by
    ext j
    rw [HahnSeries.coeff_sum]
    by_cases hj : r.coeff j = 0
    · rw [hj]
      refine (Finset.sum_eq_zero fun j' _ => ?_).symm
      by_cases e : j = j'
      · rw [← e, hj, HahnSeries.single_eq_zero, HahnSeries.coeff_zero]
      · exact HahnSeries.coeff_single_of_ne e
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_Ico.2 (hr j hj)) fun j' _ e =>
        HahnSeries.coeff_single_of_ne e.symm, HahnSeries.coeff_single_same]
  rw [e]
  refine Finset.sum_induction _ (fun r => D.x i r ∈ D.monomials A) (fun r r' h h' => ?_) ?_
    fun j hj => ?_
  · rw [D.x_add]
    exact mul_mem h h'
  · rw [D.x_zero]
    exact one_mem _
  · have hj := Finset.mem_Ico.1 hj
    exact monomialRoot_le_monomials (h j hj.1 hj.2) ⟨_, rfl⟩

/-- Products of monomial root points of positive roots are loops in `N`. -/
theorem monomials_le_loopUnipotent {A : Set (ι × ℤ)} (hA : ∀ p ∈ A, b.IsPos p.1) :
    D.monomials A ≤ D.loopUnipotent b :=
  iSup₂_le fun p hp => by
    rintro _ ⟨c, rfl⟩
    exact D.x_mem_loopUnipotent b (hA p hp) _

variable [D.P.IsReduced] [Finite ι] [Infinite k]

/-- **A loop in `N` is a product of monomial root points up to arcs.** -/
theorem exists_monomials_mul (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {n : LoopGroup k H k}
    (hn : n ∈ D.loopUnipotent b) : ∃ c : ℕ, ∀ m : ι → ℤ, (∀ i, b.IsPos i → c ≤ m i) →
      ∃ u ∈ D.monomials (D.orbitRoots b m (0 : Y)), ∃ h ∈ D.unipotentGE b 0, n = u * h := by
  obtain ⟨y, hy, hny⟩ := D.exists_mem_unipotentGE b hn
  obtain ⟨a, ha, h, hh, e⟩ := D.exists_polarForm b D.lpos_nodup hpos (μ := 0)
    (fun i hi => (hy i hi).trans_eq (map_zero _).symm) hny
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => -D.P.root' i y
  refine ⟨c.toNat, fun m hm => ⟨_, Subgroup.list_prod_mem _ fun g hg => ?_, h, hh, e⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi' := (hpos i).1 hi
  refine x_mem_monomials (ha i hi) fun j hj hj' => ⟨hi', ?_, hj'⟩
  have h1 := hc i
  have h2 := hm i hi'
  have h3 := Int.self_le_toNat c
  dsimp at *
  omega

/-- **The sum of the residues does not change under arcs.** -/
theorem sum_residue_mul {a : ι → LoopGroup k H k → LaurentSeries k} (ha : D.IsSimpleCoordinates b a)
    {g h : LoopGroup k H k} (hg : g ∈ D.loopUnipotent b) (hh : h ∈ D.loopUnipotent b)
    (h0 : h ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∑ j ∈ b.support, (a j (g * h)).coeff (-1) = ∑ j ∈ b.support, (a j g).coeff (-1) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ha.map_mul j hj g hg h hh, HahnSeries.coeff_add, add_eq_left]
  have h1 := D.mem_unipotentGE_zero_of_mem_range b hh h0
  have hx {i : ι} (hi : b.IsPos i) {r : LaurentSeries k}
      (hr : r ∈ LaurentSeries.degreeGE (k := k) (D.P.root' i 0)) :
      (a j (D.x i r)).coeff (-1) = 0 := by
    rw [map_zero] at hr
    by_cases hij : i = j
    · subst hij
      obtain ⟨e, -, he⟩ := ha.exists_map_x i hj
      rw [he]
      exact LaurentSeries.algebraMap_mul_mem_degreeGE e hr _ (by norm_num)
    · rw [ha.map_x j hj i hi hij, HahnSeries.coeff_zero]
  clear h0 hh
  induction h1 using Subgroup.closure_induction'' with
  | mem s hs =>
    obtain ⟨i, hi, r, hr, rfl⟩ := hs
    exact hx hi hr
  | inv_mem s hs =>
    obtain ⟨i, hi, r, hr, rfl⟩ := hs
    rw [D.x_inv]
    exact hx hi (neg_mem hr)
  | one => rw [ha.map_one hj, HahnSeries.coeff_zero]
  | mul s s' hs hs' h h' =>
    rw [ha.map_mul j hj s (D.unipotentGE_le_loopUnipotent b 0 hs) s'
      (D.unipotentGE_le_loopUnipotent b 0 hs'), HahnSeries.coeff_add, h, h', add_zero]

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH F hroot hev htor hpos in
/-- **The sum of the residues vanishes on the closure** of points where it vanishes. -/
theorem sum_residue_eq_zero_of_mem_closure {a : ι → LoopGroup k H k → LaurentSeries k}
    (ha : D.IsSimpleCoordinates b a) (hx : ∀ i r, a i (D.x i r) = r)
    (hx' : ∀ i j r, i ≠ j → a j (D.x i r) = 0) {n : LoopGroup k H k} (hn : n ∈ D.loopUnipotent b)
    (h : loopQuotientPoint k H (CommAlgCat.of k k) n ∈ closure
      {z | ∃ f : MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k →ₐ[k] k,
        f (D.orbitCharacter b b.height 0 k) = 0 ∧ loopQuotientPoint k H (CommAlgCat.of k k)
          (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b b.height 0 k)) = z}) :
    ∑ j ∈ b.support, (a j n).coeff (-1) = 0 := by
  classical
  have := hH.1
  let ψ (g : LoopGroup k H k) : k := ∑ j ∈ b.support, (a j g).coeff (-1)
  have hadd (g) (hg : g ∈ D.loopUnipotent b) (g') (hg' : g' ∈ D.loopUnipotent b) :
      ψ (g * g') = ψ g + ψ g' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [ha.map_mul j hj g hg g' hg', HahnSeries.coeff_add]
  have hψ (i r) : ψ (D.x i r) = if i ∈ b.support then r.coeff (-1) else 0 := by
    rw [← Finset.sum_ite_eq b.support i fun _ => r.coeff (-1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [← hij, hx]
    · rw [hx' i j r hij, HahnSeries.coeff_zero]
  have hle (m : ι → ℤ) : D.monomials (D.orbitRoots b m (0 : X →+ ℤ)) ≤ D.loopUnipotent b :=
    CellDatum.monomials_le_loopUnipotent fun _ hp => hp.1
  have hval (m : ι → ℤ) (f : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k →ₐ[k] k) :
      ψ (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m 0 k)) =
        f (D.residueCharacter b m 0 k) :=
    D.map_orbitLoop_of_additive b hpos hadd hψ (hle m) f
  obtain ⟨c, hc⟩ := CellDatum.exists_monomials_mul hpos hn
  let m : ι → ℤ := (c + 1) • b.height
  have hm (i : ι) : m i = (c + 1) * b.height i := by simp [m]
  let y : X →+ ℤ := ((c : ℤ) + 1) • ∑ᶠ (l) (_ : b.IsPos l), D.P.coroot l
  have hy (i : ι) : D.P.root' i y = 2 * m i := by
    rw [map_smul, show D.P.root' i _ = _ from b.toLinearMap_root_sum_posCoroot i, hm, smul_eq_mul]
    ring
  have hpos' (i : ι) (hi : b.IsPos i) : b.height i ≤ m i ∧ c ≤ m i := by
    have := b.isPos_iff.1 hi
    rw [hm]
    constructor <;> nlinarith
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨h1, h2⟩ := exists_orbitLoop D F hroot hev htor b hpos ρ (m := m) 0 y
    (fun i j l hl => by rw [hm, hm, hm, b.height_add hl, mul_add]) fun i hi => by
      have := b.isPos_iff.1 hi
      have := (hpos' i hi).1
      rw [hy]
      omega
  have h0 (A : CommAlgCat.{u} k) : constantLoop k H A (D.tpow (ofAdd 0)) = 1 := by
    rw [ofAdd_zero, map_one]
    exact map_one ((loopGroupPresheaf k H).map (constantHom k A)).hom
  simp only [h0, mul_one] at h1 h2
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint (0 + y))
  obtain ⟨h3, h4⟩ := h1 N (hasLevel_iff_isBounded.1 (hN N le_rfl))
  have hlift (g : LoopGroup k H k) (hg : g ∈ D.monomials (D.orbitRoots b m (0 : X →+ ℤ))) :
      ∃ f : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k →ₐ[k] k,
        f (D.residueCharacter b m 0 k) = ψ g ∧ loopQuotientPoint k H (CommAlgCat.of k k)
          (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m 0 k)) =
            loopQuotientPoint k H (CommAlgCat.of k k) g := by
    obtain ⟨f, hf⟩ := h2 k g fun φ => ⟨g, hg, by
      rw [ofAdd_zero, map_one, inv_one, one_mul, show φ = AlgHom.id k k from Subsingleton.elim _ _,
        show pointsMap k H (mapCoeffAlgHom (AlgHom.id k k)) g = g from by ext; rfl]
      exact (inv_mul_cancel g).symm ▸ one_mem _⟩
    have hfU := hle m (D.map_orbitLoop_mem_monomials b f)
    refine ⟨f, ?_, loopQuotientPoint_ground_eq_iff.2 hf⟩
    have := CellDatum.sum_residue_mul ha hfU (mul_mem (inv_mem hfU) (hle m hg)) hf
    rw [mul_inv_cancel_left] at this
    exact (hval m f).symm.trans this.symm
  obtain ⟨u, hu, h', hh, rfl⟩ := hc m fun i hi => (hpos' i hi).2
  have hh' : h' ∈ (ArcGroup.toLoopGroup k H k).range := by
    have := D.tpow_unipotentGE b 0 hh
    rwa [ofAdd_zero, map_one, inv_one, one_mul, mul_one] at this
  obtain ⟨f, hf, hf'⟩ := hlift u hu
  rw [CellDatum.sum_residue_mul ha (hle m hu) (D.unipotentGE_le_loopUnipotent b 0 hh) hh']
  have hcls : loopQuotientPoint k H (CommAlgCat.of k k) (u * h') =
      loopQuotientPoint k H (CommAlgCat.of k k) u :=
    loopQuotientPoint_ground_eq_iff.2 (by
      rw [mul_inv_rev, inv_mul_cancel_right]
      exact inv_mem hh')
  rw [hcls, ← hf'] at h
  refine hf.symm.trans (apply_eq_zero_of_mem_closure hH P h3 (closure_mono ?_ h))
  rintro z ⟨f₀, hf₀, rfl⟩
  have h4 : D.orbitRoots b b.height (0 : X →+ ℤ) ⊆ D.orbitRoots b m 0 := fun p hp =>
    ⟨hp.1, (neg_le_neg (hpos' _ hp.1).1).trans hp.2.1, hp.2.2⟩
  obtain ⟨f', h5, h6⟩ := hlift _ (CellDatum.monomials_mono h4 (D.map_orbitLoop_mem_monomials b f₀))
  exact ⟨f', by rw [h5, hval, D.residueCharacter_height, hf₀], h6⟩

end SatakeTheory.MainEquivalence
