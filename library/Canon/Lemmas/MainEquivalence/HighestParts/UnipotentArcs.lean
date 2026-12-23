import Canon.Lemmas.MainEquivalence.CasselmanShalika.ResidueClosures
import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalWeights
import Canon.Lemmas.MainEquivalence.OpenCell.Reductive
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction

/-!
# Arcs in the unipotent part of an attractor

Let `N` be the unipotent part of the attractor of a dominant cocharacter `l` of a reductive group,
and let `ν` be dominant.  The classes of `n t^ν`, for `n ∈ N(k⟦t⟧)`, form an affine space with one
coordinate for each root `β` on which `l` is positive and each degree from `0` to `ν β - 1`.

## Main results

* `SatakeTheory.Parabolic.mem_range_of_levi_mul_mem`: the unipotent factor of an integral point.
* `MainEquivalence.exists_monomials_mul_tpow`: representatives by root points.
* `MainEquivalence.exists_isImmersion_arcs`: the affine space.
-/

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open Multiplicative (ofAdd)

namespace SatakeTheory.Parabolic

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {T : CharacterAction k H X} {l : X →+ ℤ}

/-- The unipotent factor of an integral point of the attractor is integral. -/
theorem mem_range_of_levi_mul_mem {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] {j : A →ₐ[k] K} (hj : Function.Injective j) {m u : Points k H K}
    (hm : m ∈ (subgroupPoints (fixedIdeal T l)).range)
    (hu : u ∈ (subgroupPoints (unipotentIdeal T l)).range)
    (h : m * u ∈ (pointsMap k H j).range) : u ∈ (pointsMap k H j).range := by
  obtain ⟨p, hp⟩ := h
  have hp' : ∀ a ∈ attractorIdeal T l, pointHom p a = 0 := fun a ha => hj (by
    obtain ⟨m, rfl⟩ := hm
    obtain ⟨u, rfl⟩ := hu
    have h : subgroupPoints _ m * subgroupPoints _ u ∈
        (subgroupPoints (k := k) (R := K) (attractorIdeal T l)).range := mul_mem
      (exists_subgroupPoints_eq _ fun a ha =>
        subgroupPoints_vanish _ m (attractorIdeal_le_fixedIdeal T l ha))
      (exists_subgroupPoints_eq _ fun a ha =>
        subgroupPoints_vanish _ u (attractorIdeal_le_unipotentIdeal T l ha))
    obtain ⟨q, hq⟩ := h
    rw [map_zero]
    exact (congrArg (pointHom · a) (hp.trans hq.symm)).trans (subgroupPoints_vanish _ _ ha))
  obtain ⟨m', u', hm', hu', rfl⟩ := exists_levi_mul_unipotent T l hp'
  have hmap {I : Ideal H} [I.IsHopfIdeal k] {g : Points k H A} (hg : ∀ a ∈ I, pointHom g a = 0) :
      pointsMap k H j g ∈ (subgroupPoints I).range :=
    exists_subgroupPoints_eq _ fun a ha => (congrArg j (hg a ha)).trans (map_zero j)
  have e : m⁻¹ * pointsMap k H j m' = u * (pointsMap k H j u')⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← map_mul, hp, inv_mul_cancel_left]
  obtain ⟨x, hx⟩ : m⁻¹ * pointsMap k H j m' ∈ (subgroupPoints (fixedIdeal T l)).range :=
    mul_mem (inv_mem hm) (hmap hm')
  obtain ⟨y, hy⟩ : u * (pointsMap k H j u')⁻¹ ∈ (subgroupPoints (unipotentIdeal T l)).range :=
    mul_mem hu (inv_mem (hmap hu'))
  have h1 := eq_one_of_fixed_of_unipotent T l (g := u * (pointsMap k H j u')⁻¹)
    (fun a ha => e ▸ hx ▸ subgroupPoints_vanish _ x ha)
    fun a ha => hy ▸ subgroupPoints_vanish _ y ha
  exact ⟨u', (mul_inv_eq_one.1 h1).symm⟩

end SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X]

/-- Root points of a root on which a cocharacter is positive are points with limit `1`. -/
theorem x_mem_range_unipotentIdeal {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι X Y)
    {l : X →+ ℤ} {i : ι} (hi : 0 < l (D.P.root i)) {R : Type u} [CommRing R] [Algebra k R] (r : R) :
    D.x i r ∈ (subgroupPoints (R := R) (unipotentIdeal (innerAction D.torus) l)).range :=
  exists_subgroupPoints_eq _ fun a ha => (D.pointHom_x i r a).trans (by
    rw [D.root_eq_zero_of_mem_unipotentIdeal hi ha, map_zero])

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) {b : D.P.Base}
  (F : RootDecomposition P.torus D.P) (htor : D.torus = P.torus)
  [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {l ν : X →+ ℤ} (hl : P.IsDominant l)
  (hν : P.IsDominant ν)

include hG F htor hev hlpos hpos hl hν

/-- **Arcs in the unipotent part of an attractor** are products of monomial root points of its
roots, up to arcs on the other side of a dominant translation. -/
theorem exists_monomials_mul_tpow {n : LoopGroup k H k}
    (hn : ∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom n a = 0)
    (h : n ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∃ u ∈ D.monomials {p | 0 < l (D.P.root p.1) ∧ 0 ≤ p.2 ∧ p.2 < ν (D.P.root p.1)},
      (u * D.tpow (ofAdd ν))⁻¹ * (n * D.tpow (ofAdd ν)) ∈ (ArcGroup.toLoopGroup k H k).range := by
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  have hn' : n ∈ D.loopUnipotent b := by
    obtain ⟨m, hm⟩ := exists_regular b
    have h1 := unipotentIdeal_le_of_pos hG P (m := m) hl fun α hα _ => by
      obtain ⟨i, hi, rfl⟩ := hpos ▸ hα
      exact (hm i).1.1 hi
    rw [unipotentIdeal_eq_radicalIdeal F fun i => (hm i).1] at h1
    exact (D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos).le fun a ha => hn a (h1 ha)
  let L₁ := D.lpos.filter fun i => 0 < l (D.P.root i)
  let L₂ := D.lpos.filter fun i => !decide (0 < l (D.P.root i))
  have hperm : (L₁ ++ L₂).Perm D.lpos := List.filter_append_perm _ _
  obtain ⟨a, ha, h', hh, e⟩ := D.exists_polarForm b (L := L₁ ++ L₂)
    (hperm.nodup_iff.2 D.lpos_nodup) (fun i => hperm.mem_iff.trans (hlpos i)) (ν := 0) (μ := ν)
    (fun i hi => by
      rw [hroot', hroot', AddMonoidHom.zero_apply]
      exact hν _ (hpos ▸ Set.mem_image_of_mem _ hi)) (D.mem_unipotentGE_zero_of_mem_range b hn' h)
  simp only [hroot', AddMonoidHom.zero_apply] at ha
  rw [List.map_append, List.prod_append] at e
  refine ⟨(L₁.map fun i => D.x i (a i)).prod, Subgroup.list_prod_mem _ fun g hg => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact CellDatum.x_mem_monomials (ha i (List.mem_append_left _ hi)) fun j hj hj' =>
      ⟨by simpa using (List.mem_filter.1 hi).2, hj, hj'⟩
  · have ht : D.tpow (ofAdd ν) ∈ (subgroupPoints (fixedIdeal (innerAction P.torus) l)).range :=
      htor ▸ tor_mem_range D _
    have hm : (L₂.map fun i => D.x i (a i)).prod ∈
        (subgroupPoints (fixedIdeal (innerAction P.torus) l)).range :=
      Subgroup.list_prod_mem _ fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
        have h0 := hl _ (hpos ▸ Set.mem_image_of_mem D.P.root
          ((hlpos i).1 (List.mem_filter.1 hi).1))
        have h1 : ¬ 0 < l (D.P.root i) := by simpa using (List.mem_filter.1 hi).2
        exact htor ▸ x_mem_range D (by omega) _
    have hu : (L₁.map fun i => D.x i (a i)).prod ∈
        (subgroupPoints (unipotentIdeal (innerAction P.torus) l)).range :=
      Subgroup.list_prod_mem _ fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
        exact htor ▸ x_mem_range_unipotentIdeal D (by simpa using (List.mem_filter.1 hi).2) _
    refine mem_range_of_levi_mul_mem (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k))
      (j := LaurentSeries.ofPowerSeriesAlgHom k k) (inv_mem (mul_mem (mul_mem (inv_mem ht) hm) ht))
      ?_ ?_
    · obtain ⟨t, ht⟩ := inv_mem ht
      obtain ⟨v, hv⟩ := mul_mem (inv_mem hu) (exists_subgroupPoints_eq _ hn)
      have h := conj_unipotentIdeal (innerAction P.torus) l (p := subgroupPoints _ t)
        (u := subgroupPoints _ v)
        (fun a ha => subgroupPoints_vanish _ _ (attractorIdeal_le_fixedIdeal _ _ ha))
        fun a ha => subgroupPoints_vanish _ _ ha
      rw [ht, hv, inv_inv] at h
      refine (congrArg (· ∈ _) ?_).mpr (exists_subgroupPoints_eq _ h)
      group
    · refine (congrArg (· ∈ _) ?_).mpr (D.tpow_unipotentGE b ν hh)
      rw [e]
      group

open LanglandsStatement SatakeTheory.OneLabel in
/-- **The arcs in the unipotent part of an attractor**, applied to a dominant translation, form an
affine space. -/
theorem exists_isImmersion_arcs (hroot : D.root = F.rootCurve) (ρ : MatrixRealisation k H) {N : ℕ}
    (hb : ρ.IsBounded N (P.loopPoint ν)) [Fintype ι] :
    ∃ (d : ℕ) (f : Spec (.of (MvPolynomial (Fin d) k)) ⟶ (ρ.latticeAmbient N k).left),
      IsImmersion f ∧ (d : ℤ) = ∑ i with 0 < l (D.P.root i), ν (D.P.root i) ∧
        ∀ n : LoopGroup k H k, (∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom n a = 0) →
          n ∈ (ArcGroup.toLoopGroup k H k).range →
            ρ.loopClosedPoint N (n * P.loopPoint ν) ∈ Set.range f := by
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  have := hG.1
  obtain ⟨d, r, hinj, hrange, himm, hlift⟩ := SatakeTheory.MainEquivalence.exists_orbit D F hroot hev
    htor ρ (A := {p | 0 < l (D.P.root p.1) ∧ 0 ≤ p.2 ∧ p.2 < ν (D.P.root p.1)}) ν 0
    (fun p hp => by
      rw [hroot', hroot', AddMonoidHom.zero_apply, add_zero]
      exact hp.2) fun p hp q hq i hi => by
      obtain ⟨h1, h2, h3⟩ := hp
      obtain ⟨h1', h2', h3'⟩ := hq
      refine ⟨?_, add_nonneg h2 h2', ?_⟩ <;> simp only [hi, map_add] <;> omega
  obtain ⟨h, hi⟩ := himm N (by rwa [add_zero])
  refine ⟨d, windowPoint h, hi, ?_, fun n hn hn' => ?_⟩
  · have hcard : (Finset.univ : Finset (Fin d)).card =
        ((Finset.univ.filter fun i => 0 < l (D.P.root i)).sigma fun i =>
          Finset.Ico 0 (ν (D.P.root i))).card := by
      refine Finset.card_bij (fun a _ => ⟨(r a).1, (r a).2⟩) (fun a _ => ?_)
        (fun a _ a' _ h => hinj ?_) fun q hq => ?_
      · simpa using hrange.le ⟨a, rfl⟩
      · simpa [Prod.ext_iff] using h
      · obtain ⟨a, ha⟩ : (q.1, q.2) ∈ Set.range r := hrange.ge (by simpa using hq)
        exact ⟨a, Finset.mem_univ a, by rw [ha]⟩
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_sigma] at hcard
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg]
    exact hν _ (hpos ▸ Set.mem_image_of_mem _
      (isPos_of_apply_pos hpos hl (Finset.mem_filter.1 hi).2))
  · obtain ⟨u, hu, h1⟩ := exists_monomials_mul_tpow hG D F htor hev hlpos hpos hl hν hn hn'
    obtain ⟨c, hc⟩ := hlift k (n * D.tpow (ofAdd ν)) fun ψ => ⟨u, hu, by
      have e : pointsMap k H (LaurentSeries.mapCoeffAlgHom ψ) (n * D.tpow (ofAdd ν)) =
          n * D.tpow (ofAdd ν) := by
        rw [Subsingleton.elim ψ (Algebra.ofId k k)]
        exact constantLoop_self k H _
      rwa [e, ← mul_inv_rev]⟩
    let f : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval c
    have e : pointsMap k H (LaurentSeries.mapCoeffAlgHom f)
        (constantLoop k H (.of k (MvPolynomial (Fin d) k)) (D.tpow (ofAdd 0)) *
          D.cellLoop r ν MvPolynomial.X) = D.cellLoop r ν c := by
      rw [map_mul, D.map_cellLoop, ofAdd_zero, map_one, show f ∘ MvPolynomial.X = c from
        funext fun a => MvPolynomial.aeval_X _ _]
      exact (congrArg (· * _) ((congrArg _ (map_one _)).trans (map_one _))).trans (one_mul _)
    have hf : HasLevel ρ N (D.cellLoop r ν c) := e ▸ h.map f
    have hclass := loopQuotientPoint_ground_eq_iff.2 hc
    rw [BorelTorus.loopPoint_eq_tpow hev htor, ← (ρ.loopClosedPoint_eq_iff_class hG P
      (hasLevel_iff_isBounded.1 hf) (ρ.isBounded_of_class_eq hG P hclass
        (hasLevel_iff_isBounded.1 hf))).2 hclass]
    exact ⟨Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k),
      (congrArg (fun g : Spec (.of k) ⟶ _ => g (IsLocalRing.closedPoint k))
        ((map_windowPoint h f).trans (windowPoint_eq_loopPoint (h.map f)))).trans
          (congrArg (ρ.loopClosedPoint N) e)⟩

end MainEquivalence
