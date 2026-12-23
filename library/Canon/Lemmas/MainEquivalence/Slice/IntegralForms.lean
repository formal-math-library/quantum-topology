import Canon.Lemmas.MainEquivalence.OpenCell.Factorisation
import Canon.Lemmas.MainEquivalence.Separated.CocharacterFiltration
import Canon.Lemmas.MainEquivalence.Slice.DeformedGauge
import Canon.Lemmas.MainEquivalence.Slice.LeviCocharacters

/-!
# Integral forms of a deformed connection

Let `c = c₀ + a A + b B` be a member of the slice at an irreducible connection `c₀` under the
centraliser of a fundamental cocharacter `l`, over power series with `b = 0` at `t = 0`. A loop that
keeps `c` integral is the translation by a multiple of `l` followed by an arc, up to a central
cocharacter. So for `a b ≠ 0` the connection has no reduction to a proper parabolic subgroup over
Laurent series.

## Main results

* `MainEquivalence.IsSliceDatum.exists_eq_mul`: the integral forms.
* `MainEquivalence.IsSliceDatum.fixedIdeal_eq_bot_of_attractor`: no reductions.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsTheory
open TrivSqZeroExt
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

section Forms

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {E : Type u} [Field E] [Algebra k E] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {V : WeightRep P.torus n}

/-- A representation does not move a central cocharacter. -/
theorem apply_eq_of_fixedIdeal_eq_bot (V : WeightRep P.torus n) {z : Λ →+ ℤ}
    (hz : fixedIdeal (innerAction P.torus) z = ⊥) {i j : Fin n} (hij : V.c i j ≠ 0) :
    z (V.χ i) = z (V.χ j) := by
  by_contra h
  exact hij ((Submodule.mem_bot H).1 (hz ▸ Ideal.subset_span
    ⟨_, by rw [map_sub, sub_ne_zero]; exact h, V.c_mem_grading i j⟩))

/-- Translations by central cocharacters commute with all loops. -/
theorem loopTranslation_mul_comm (V : WeightRep P.torus n) {z : Λ →+ ℤ}
    (hz : fixedIdeal (innerAction P.torus) z = ⊥) {R : Type u} [CommRing R] [Algebra k R]
    (g : LoopGroup k H R) : g * loopTranslation P z R = loopTranslation P z R * g := by
  refine V.ext_mat (Matrix.ext fun i j => ?_)
  rw [V.mat_mul, V.mat_mul, mat_loopTranslation, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases h : V.c i j = 0
  · rw [show V.mat g i j = 0 from (congrArg (pointHom g) h).trans (map_zero _), mul_zero, mul_zero]
  · rw [apply_eq_of_fixedIdeal_eq_bot V hz h]

/-- A cocharacter is central if a faithful representation does not move it. -/
theorem fixedIdeal_eq_bot
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) {x : Λ →+ ℤ}
    (hx : ∀ i j, V.c i j ≠ 0 → x (V.χ i) = x (V.χ j)) : fixedIdeal (innerAction P.torus) x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha =>
    (forall_fixedIdeal_iff (innerAction P.torus) x (universalPoint k H)).2 (fun b => ?_) a ha
  have hb : b ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) := hV ▸ trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hb
    change pointHom _ (V.c i j) = LaurentPolynomial.C (pointHom _ (V.c i j))
    rw [pointHom_orbit_of_mem _ _ _ (V.c_mem_grading i j)]
    by_cases h0 : V.c i j = 0
    · rw [h0, map_zero, map_zero, zero_mul]
    · rw [map_sub, hx i j h0, sub_self, LaurentPolynomial.T_zero, mul_one]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  | add b c _ _ hb hc => rw [map_add, map_add, map_add, hb, hc]
  | mul b c _ _ hb hc => rw [map_mul, map_mul, map_mul, hb, hc]

/-- A translation that is an arc has natural degrees. -/
theorem nonneg_of_loopTranslation_mem (V : WeightRep P.torus n) {x : Λ →+ ℤ}
    (hx : loopTranslation P x E ∈ (ArcGroup.toLoopGroup k H E).range) (i : Fin n) :
    0 ≤ x (V.χ i) := by
  obtain ⟨a, ha⟩ := hx
  by_contra! h
  have h1 := congrArg (fun g => (V.mat g i i).coeff (x (V.χ i))) ha
  simp only [mat_loopTranslation, Matrix.diagonal_apply_eq, HahnSeries.coeff_single_same] at h1
  refine zero_ne_one (α := E) (Eq.trans ?_ h1)
  change 0 = (HahnSeries.ofPowerSeries ℤ E (V.mat a i i)).coeff (x (V.χ i))
  rw [PowerSeries.coeff_coe, if_pos h]

namespace IsSliceDatum

variable (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {D : Derivation k E E} {l : Λ →+ ℤ} {c₀ : Points k H (DualNumber E)}
  {A B : Matrix (Fin n) (Fin n) E} (h : IsSliceDatum V D l c₀ A B) {a b : E⟦X⟧}
  (hb0 : PowerSeries.X ∣ b) {c : ArcGroup k H (DualNumber E)} (hc : IsMember V c₀ A B a b c)

include h

/-- The entries of the connection of the Levi subgroup. -/
theorem mat_eq_zero {i j : Fin n} (hij : l (V.χ i) ≠ l (V.χ j)) : V.mat c₀ i j = 0 :=
  h.mem_levi _ (Ideal.subset_span ⟨_, by rw [map_sub, sub_ne_zero]; exact hij,
    V.c_mem_grading i j⟩)

include hb0 hc

/-- The matrix of the constant term of a member of the slice. -/
theorem mat_constant (i j : Fin n) :
    V.mat (pointsMap k H (constantAlgHom k (DualNumber E)) c) i j =
      V.mat c₀ i j + inr (PowerSeries.constantCoeff a * A i j) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_add, fst_inr, add_zero]
    have h1 : PowerSeries.constantCoeff (V.mat (ArcGroup.map k H (fstHom k E E) c) i j) =
        (1 : Matrix (Fin n) (Fin n) E) i j := by
      rw [hc.fst_eq_one, V.mat_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      exacts [map_one _, map_zero _]
    have h2 : V.mat (pointsMap k H (fstHom k E E) c₀) i j = (1 : Matrix (Fin n) (Fin n) E) i j := by
      rw [h.fst_eq_one, V.mat_one]
    exact h1.trans h2.symm
  · have h1 := hc.snd_eq i j 0
    simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.X_dvd_iff.1 hb0, zero_mul, add_zero] at h1
    rw [snd_add, snd_inr]
    exact h1

include hV

/-- The constant term of a member of the slice lies in the attractor of the cocharacter. -/
theorem constant_mem_attractorPoints : pointsMap k H (constantAlgHom k (DualNumber E)) c ∈
    attractorPoints P.torus l (DualNumber E) := by
  refine mem_attractorPoints.2 ((V.forall_attractorIdeal_iff hV l _).2 fun i j hij => ?_)
  refine (h.mat_constant hb0 hc i j).trans ?_
  rw [h.mat_eq_zero hij.ne, h.weight_A i j (by omega), mul_zero, inr_zero, add_zero]

/-- The cocharacter of a translation that keeps a member of the slice integral: its opposite
parabolic subgroup contains the centraliser of `l`. -/
theorem attractorIdeal_neg_le {g : ArcGroup k H E}
    (hg : pointsMap k H (constantAlgHom k E) g ∈ attractorPoints P.torus l E) {x : Λ →+ ℤ}
    (hx : ∀ i j, x (V.χ j) < x (V.χ i) → PowerSeries.X ∣ V.mat (arcGauge D c g) i j) :
    attractorIdeal (innerAction P.torus) (-x) ≤ fixedIdeal (innerAction P.torus) l := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := h.constant_mem_attractorPoints hV hb0 hc
  obtain ⟨r, hr, hr'⟩ := exists_contract_eq_gauge D q p
  have hq' : subgroupPoints _ (contract (innerAction P.torus) l 0 q) = c₀ := by
    refine V.ext_mat (Matrix.ext fun i j => ?_)
    rw [mat_contract_zero, hq, h.mat_constant hb0 hc]
    split_ifs with hij
    · rw [h.weight_A i j (by omega), mul_zero, inr_zero, add_zero]
    · exact (h.mat_eq_zero hij).symm
  rw [hq, hp, ← constant_arcGauge] at hr
  rw [hq'] at hr'
  refine h.attractorIdeal_le _ (contract_zero_mem _ l p) (-x) ?_
  rw [← hr']
  refine (V.forall_attractorIdeal_iff hV (-x) _).2 fun i j hij => ?_
  refine (mat_contract_zero V r i j).trans ?_
  split_ifs with h0
  · rw [hr]
    exact PowerSeries.X_dvd_iff.1 (hx i j (neg_lt_neg_iff.1 hij))
  · rfl

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (ha : ∀ m, D (PowerSeries.coeff m a) = 0) (hb : ∀ m, D (PowerSeries.coeff m b) = 0)

include ha hb

/-- A translation by a multiple of the cocharacter that keeps a member of the slice integral. -/
theorem exists_eq_translation_mul {u g : ArcGroup k H E} {c' : ArcGroup k H (DualNumber E)}
    (hu : pointsMap k H (constantAlgHom k E) u ∈ attractorPoints P.torus l E) {r : ℤ}
    (hg : loopGauge D (ArcGroup.toLoopGroup k H _ c) (ArcGroup.toLoopGroup k H E u *
      loopTranslation P (r • l) E * ArcGroup.toLoopGroup k H E g) = ArcGroup.toLoopGroup k H _ c') :
    ∃ g' : ArcGroup k H E, ArcGroup.toLoopGroup k H E u * loopTranslation P (r • l) E *
        ArcGroup.toLoopGroup k H E g =
          loopTranslation P (r • l) E * ArcGroup.toLoopGroup k H E g' ∧
      (0 ≤ r → PowerSeries.X ^ r.toNat ∣ a) ∧ (r ≤ 0 → PowerSeries.X ^ (-r).toNat ∣ b) := by
  have hc1 : (V.mat c).map sndSeries = ((V.mat c₀).map snd).map PowerSeries.C +
      a • A.map PowerSeries.C + b • B.map PowerSeries.C := by
    refine Matrix.ext fun i j => PowerSeries.ext fun m => ?_
    exact (coeff_sndSeries _ _).trans (hc.snd_eq i j m)
  have hC₀ (i j : Fin n) (hij : l (V.χ i) ≠ l (V.χ j)) : (V.mat c₀).map snd i j = 0 := by
    rw [Matrix.map_apply, h.mat_eq_zero hij, snd_zero]
  have hunit {v : ArcGroup k H E}
      (hv : pointsMap k H (constantAlgHom k E) v ∈ attractorPoints P.torus l E) (e : ℤ) :
      IsUnit (V.lowMinor l e v) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact V.lowMinor_pointsMap (l := l) (constantAlgHom k E) e v ▸
      V.isUnit_lowMinor (mem_attractorPoints.1 hv) e
  rcases le_or_gt r 0 with hr | hr
  · obtain ⟨s, rfl⟩ := Int.exists_eq_neg_ofNat hr
    obtain ⟨p, w, hp, hw, hpw⟩ := V.exists_attractor_mul_unipotent l u⁻¹
      (hunit (by rw [map_inv]; exact inv_mem hu))
    obtain rfl : w⁻¹ * p⁻¹ = u := by rw [← mul_inv_rev, hpw, inv_inv]
    have hs : (-(s : ℤ)) • l = -(s • l) := by rw [neg_smul, natCast_zsmul]
    rw [hs] at hg ⊢
    have hw0 : pointsMap k H (constantAlgHom k E) w⁻¹ = 1 := by
      refine eq_one_of_attractor_of_unipotent (innerAction P.torus) l (mem_attractorPoints.1 ?_)
        fun f hf => (congrArg (constantAlgHom k E) (WeightRep.forall_pointHom_inv hw f hf)).trans
          (map_zero _)
      rw [← inv_mul_cancel_right w⁻¹ p, map_mul]
      exact mul_mem hu (pointsMap_mem_attractorPoints _ (mem_attractorPoints.2 hp))
    have h0 (i j : Fin n) (hij : l (V.χ i) < l (V.χ j)) : PowerSeries.X ∣ V.mat w⁻¹ i j := by
      refine PowerSeries.X_dvd_iff.2 ((congrArg (fun v => V.mat v i j) hw0).trans ?_)
      rw [V.mat_one, Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hij)]
    obtain ⟨h1, g', hg'⟩ := exists_translation_mul D hV hC₀ h.weight_A h.weight_B h.not_exact_B hb
      hc.fst_eq_one hc1 (WeightRep.forall_pointHom_inv hw) (WeightRep.forall_pointHom_inv hp) hg
      (.inl ⟨hb0, h0⟩)
    refine ⟨g', hg', fun _ => ?_, fun _ => by rwa [neg_neg, Int.toNat_natCast]⟩
    rw [Int.toNat_of_nonpos hr, pow_zero]
    exact one_dvd _
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
    obtain ⟨p, w, hp, hw, rfl⟩ := V.exists_attractor_mul_unipotent l u (hunit hu)
    obtain ⟨m, v, hm, hv, rfl⟩ := exists_levi_mul_unipotent _ l hp
    have hs : (s : ℤ) • l = -(s • (-l)) := by rw [smul_neg, neg_neg, natCast_zsmul]
    have huv : m * v * w = m * v * m⁻¹ * (m * w) := by group
    rw [hs, huv] at hg ⊢
    have hm' := fun f hf => hm f (attractorIdeal_le_fixedIdeal _ l hf)
    have hv' := conj_unipotentIdeal _ l hm' hv
    have hmw : m * w ∈ attractorPoints P.torus (-l) E⟦X⟧ := mul_mem
      (mem_attractorPoints.2 fun f hf => hm f (by
        rw [← fixedIdeal_neg]; exact attractorIdeal_le_fixedIdeal _ (-l) hf))
      (mem_attractorPoints.2 fun f hf => hw f (attractorIdeal_le_unipotentIdeal _ _ hf))
    have h0 (i j : Fin n) (hij : (-l) (V.χ j) < (-l) (V.χ i)) :
        PowerSeries.X ∣ sndSeries (V.mat (arcGauge D c (m * v * m⁻¹)) i j) := by
      have h1 : pointsMap k H (constantAlgHom k E) (m * v * m⁻¹) ∈ attractorPoints P.torus l E :=
        pointsMap_mem_attractorPoints _ (mem_attractorPoints.2 fun f hf =>
          hv' f (attractorIdeal_le_unipotentIdeal _ _ hf))
      have h2 : pointsMap k H (constantAlgHom k _) (arcGauge D c (m * v * m⁻¹)) ∈
          attractorPoints P.torus l (DualNumber E) := by
        rw [constant_arcGauge]
        exact mul_mem (mul_mem (inv_mem (pointsMap_mem_attractorPoints _ h1))
          (h.constant_mem_attractorPoints hV hb0 hc)) (pointsMap_mem_attractorPoints _ h1)
      rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sndSeries,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrArg snd (V.mat_eq_zero_of_attractor (mem_attractorPoints.1 h2)
        (neg_lt_neg_iff.1 hij))
    obtain ⟨h1, g', hg'⟩ := exists_translation_mul D hV (l := -l) (A := B) (B := A) (a := b)
      (fun i j hij => hC₀ i j fun e => hij (congrArg Neg.neg e))
      (fun i j hij => h.weight_B i j fun e => hij (by simp only [AddMonoidHom.neg_apply]; omega))
      (fun i j hij => h.weight_A i j fun e => hij (by simp only [AddMonoidHom.neg_apply]; omega))
      (fun Y α hα hY => h.not_exact_A Y α hα fun i j hij => hY i j (neg_le_neg hij)) ha
      hc.fst_eq_one (hc1.trans (by abel)) (by rwa [neg_neg]) (mem_attractorPoints.1 hmw) hg
      (.inr ⟨hb0, h0⟩)
    refine ⟨g', hg', fun _ => by rwa [Int.toNat_natCast], fun h => absurd hr h.not_gt⟩

end IsSliceDatum

end Forms

namespace IsSliceDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {E : Type u} [Field E] [Algebra k E] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ}
  {V : WeightRep P.torus n}
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {D : Derivation k E E} {l : Λ →+ ℤ} {α : Λ} (hl : P.IsFundamental α l)
  {c₀ : Points k H (DualNumber E)} {A B : Matrix (Fin n) (Fin n) E} (h : IsSliceDatum V D l c₀ A B)
  {a b : E⟦X⟧} (ha : ∀ m, D (PowerSeries.coeff m a) = 0) (hb : ∀ m, D (PowerSeries.coeff m b) = 0)
  (hb0 : PowerSeries.X ∣ b) {c : ArcGroup k H (DualNumber E)} (hc : IsMember V c₀ A B a b c)
  {g : LoopGroup k H E}

include hH hV hl h ha hb hb0 hc

/-- **The integral forms of a member of the slice are its translates by the cocharacter.** -/
theorem exists_eq_mul {c' : ArcGroup k H (DualNumber E)}
    (hg : loopGauge D (ArcGroup.toLoopGroup k H (DualNumber E) c) g =
      ArcGroup.toLoopGroup k H (DualNumber E) c') :
    ∃ (r : ℤ) (z : Λ →+ ℤ) (g' : ArcGroup k H E), fixedIdeal (innerAction P.torus) z = ⊥ ∧
      g = loopTranslation P (r • l + z) E * ArcGroup.toLoopGroup k H E g' ∧
        (0 ≤ r → PowerSeries.X ^ r.toNat ∣ a) ∧ (r ≤ 0 → PowerSeries.X ^ (-r).toNat ∣ b) := by
  obtain ⟨x, u, v, rfl, hu⟩ := exists_iwahori_extension P hH g
  have hu' : pointsMap k H (constantAlgHom k E) u ∈ attractorPoints P.torus l E :=
    mem_attractorPoints.2 (hu l hl.1)
  obtain ⟨r, hr⟩ : ∃ r : ℤ, fixedIdeal (innerAction P.torus) (x - r • l) = ⊥ := by
    obtain ⟨m, hm⟩ := exists_fixedIdeal_sub_eq_bot hH hl <|
      h.attractorIdeal_neg_le hV hb0 hc hu' (x := x) fun i j hij =>
        (dvd_pow_self PowerSeries.X (by omega)).trans (pow_dvd_mat_arcGauge D hV hg i j)
    exact ⟨-m, by rw [← hm, ← fixedIdeal_neg, show -(x - -m • l) = -x - m • l by module]⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = r • l + z := ⟨x - r • l, by abel⟩
  rw [add_sub_cancel_left] at hr
  have hz : ArcGroup.toLoopGroup k H E u * loopTranslation P (r • l + z) E *
      ArcGroup.toLoopGroup k H E v = ArcGroup.toLoopGroup k H E u * loopTranslation P (r • l) E *
        ArcGroup.toLoopGroup k H E v * loopTranslation P z E := by
    rw [loopTranslation_add, mul_assoc _ (ArcGroup.toLoopGroup k H E v),
      loopTranslation_mul_comm V hr (ArcGroup.toLoopGroup k H E v)]
    simp only [mul_assoc]
  rw [hz, loopGauge_mul, loopGauge_loopTranslation, mul_assoc, loopTranslation_mul_comm V hr,
    inv_mul_cancel_left] at hg
  obtain ⟨g', hg', h1⟩ := h.exists_eq_translation_mul hV hb0 hc ha hb hu' hg
  refine ⟨r, z, g', hr, ?_, h1⟩
  rw [hz, hg', mul_assoc, loopTranslation_mul_comm V hr, ← mul_assoc, loopTranslation_add]

/-- **A member of the slice with `a b ≠ 0` has no horizontal reductions to parabolic subgroups.** -/
theorem fixedIdeal_eq_bot_of_attractor (ha' : a ≠ 0) (hb' : b ≠ 0) {x : Λ →+ ℤ}
    (hg : ∀ f ∈ attractorIdeal (innerAction P.torus) x,
      pointHom (loopGauge D (ArcGroup.toLoopGroup k H (DualNumber E) c) g) f = 0) :
    fixedIdeal (innerAction P.torus) x = ⊥ := by
  obtain ⟨u, p, hp, rfl⟩ := exists_arc_mul_attractor P hH x g
  -- the connection in the frame of the arc lies in the attractor
  have hu : arcGauge D c u ∈ attractorPoints P.torus x (DualNumber E)⟦X⟧ := by
    refine mem_attractorPoints_of_pointsMap (ψ := LaurentSeries.ofPowerSeriesAlgHom k _)
      HahnSeries.ofPowerSeries_injective ?_
    rw [loopGauge_mul, loopGauge_toLoopGroup] at hg
    have h1 (ψ : E →ₐ[k] DualNumber E) :
        LoopGroup.map k H ψ p ∈ attractorPoints P.torus x (DualNumber E)⸨X⸩ :=
      pointsMap_mem_attractorPoints _ hp
    have h2 := mul_mem (mul_mem (h1 (flow D)) (mem_attractorPoints.2 hg))
      (inv_mem (h1 (TrivSqZeroExt.inlAlgHom k E E)))
    rwa [loopGauge, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
      mul_inv_cancel_left] at h2
  -- so it stays integral after all natural multiples of the translation
  have hm (m : ℕ) : ∃ c' : ArcGroup k H (DualNumber E), loopGauge D (ArcGroup.toLoopGroup k H _ c)
      (ArcGroup.toLoopGroup k H E u * loopTranslation P (-(m • x)) E) =
        ArcGroup.toLoopGroup k H _ c' := by
    rw [loopGauge_mul, loopGauge_toLoopGroup, loopGauge_loopTranslation]
    obtain ⟨c', hc'⟩ := (conj_toLoopGroup_mem_range_iff V (-(m • x)) hV).2 fun i j => by
      rcases lt_or_ge (x (V.χ i)) (x (V.χ j)) with hij | hij
      · rw [V.mat_eq_zero_of_attractor (mem_attractorPoints.1 hu) hij]
        exact dvd_zero _
      · rw [Int.toNat_of_nonpos, pow_zero]
        · exact one_dvd _
        · have := mul_le_mul_of_nonneg_left hij (Int.natCast_nonneg m)
          simp only [AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
          linarith
    exact ⟨c', hc'.symm⟩
  choose c' hc' using hm
  choose r z g' hz hg' hra hrb using fun m => h.exists_eq_mul hH hV hl ha hb hb0 hc (hc' m)
  obtain ⟨m, m', hmm', hr⟩ : ∃ m m', m ≠ m' ∧ r m = r m' := by
    obtain ⟨N, hN⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 ha'
    obtain ⟨M, hM⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 hb'
    have h1 (m : ℕ) : r m ∈ Set.Icc (-(M : ℤ)) N := by
      constructor <;> by_contra! h1
      · exact hM (PowerSeries.X_pow_dvd_iff.1 (hrb m (by omega)) M (by omega))
      · exact hN (PowerSeries.X_pow_dvd_iff.1 (hra m (by omega)) N (by omega))
    obtain ⟨m, m', h2, h3⟩ := Finite.exists_ne_map_eq_of_infinite
      fun m => (⟨r m, h1 m⟩ : Set.Icc (-(M : ℤ)) N)
    exact ⟨m, m', h2, congrArg Subtype.val h3⟩
  -- a positive multiple of `x` is central up to a translation that is an arc
  have key (m m' : ℕ) (hr : r m = r m') (i : Fin n) :
      0 ≤ (m' • x + z m' - (m • x + z m)) (V.χ i) := by
    refine nonneg_of_loopTranslation_mem V (E := E) ⟨(g' m')⁻¹ * g' m, ?_⟩ i
    have h1 := hg' m
    have h2 := hg' m'
    rw [← hr] at h2
    rw [loopTranslation_add, loopTranslation_neg] at h1 h2
    rw [sub_eq_add_neg, loopTranslation_add, loopTranslation_neg, loopTranslation_add,
      loopTranslation_add, map_mul, map_inv, eq_inv_mul_of_mul_eq h1.symm,
      eq_inv_mul_of_mul_eq h2.symm]
    generalize ArcGroup.toLoopGroup k H E u = U, loopTranslation P (r m • l) E = R,
      loopTranslation P (m • x) E = A, loopTranslation P (m' • x) E = A'
    have h3 : Commute (R⁻¹ * U) (loopTranslation P (z m') E * (loopTranslation P (z m) E)⁻¹) :=
      (show Commute _ _ from loopTranslation_mul_comm V (hz m') _).mul_right
        (show Commute _ _ from loopTranslation_mul_comm V (hz m) _).inv_right
    generalize loopTranslation P (z m') E = Z, loopTranslation P (z m) E = Z' at h3 ⊢
    calc _ = A' * ((R⁻¹ * U)⁻¹ * (Z * Z'⁻¹ * (R⁻¹ * U))) * A⁻¹ := by group
      _ = A' * ((R⁻¹ * U)⁻¹ * (R⁻¹ * U * (Z * Z'⁻¹))) * A⁻¹ := by rw [h3.eq]
      _ = _ := by group
  refine fixedIdeal_eq_bot hV fun i j hij => ?_
  have h1 := apply_eq_of_fixedIdeal_eq_bot V (hz m) hij
  have h2 := apply_eq_of_fixedIdeal_eq_bot V (hz m') hij
  have h3 := key m m' hr
  have h4 := key m' m hr.symm
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    nsmul_eq_mul] at h3 h4
  have h5 : ((m' : ℤ) - m) * (x (V.χ i) - x (V.χ j)) = 0 := by
    linarith [h3 i, h3 j, h4 i, h4 j]
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd (Int.ofNat_inj.1 (sub_eq_zero.1 h6)).symm hmm'
  · exact sub_eq_zero.1 h6

end IsSliceDatum

end MainEquivalence
