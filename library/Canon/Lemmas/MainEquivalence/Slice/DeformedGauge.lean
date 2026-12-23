import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.MainEquivalence.Slice.UnipotentGauge
import Canon.MainEquivalence.SliceDatum

/-!
# Gauge transformations of deformed connections in matrices

A connection over power series is an arc `c` over the dual numbers with constant part `1`. A
representation with a basis of weight vectors of a torus turns gauge transformations into those of
matrices. Let `c = c₀ + a A + b B` for matrices `A` and `B` of weights `1` and `-1` under a
cocharacter `l`. If a unipotent arc of negative weights, followed by the translation by a multiple
of `l`, keeps `c` integral, then it is the translation followed by an arc.

## Main definitions

* `MainEquivalence.sndSeries`: the second components of the coefficients.
* `MainEquivalence.arcGauge`: the gauge transformation by an arc.

## Main results

* `MainEquivalence.coeff_mat_arcGauge`: the matrix of a gauge transformation.
* `MainEquivalence.exists_contract_eq_gauge`: limits of gauge transformations.
* `MainEquivalence.exists_translation_mul`: unipotent arcs that keep a deformation integral.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsTheory
open TrivSqZeroExt
open scoped PowerSeries

namespace MainEquivalence

section Coefficients

variable {R : Type*} [CommRing R]

/-- The second components of the coefficients of a power series over the dual numbers. -/
def sndSeries : (DualNumber R)⟦X⟧ →+ R⟦X⟧ where
  toFun f := .mk fun m => (PowerSeries.coeff m f).snd
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

/-- The coefficients. -/
@[simp]
theorem coeff_sndSeries (f : (DualNumber R)⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (sndSeries f) = (PowerSeries.coeff m f).snd :=
  PowerSeries.coeff_mk m fun m => (PowerSeries.coeff m f).snd

/-- The product rule. -/
theorem sndSeries_mul (f g : (DualNumber R)⟦X⟧) :
    sndSeries (f * g) = PowerSeries.map (fstHom R R R).toRingHom f * sndSeries g +
      sndSeries f * PowerSeries.map (fstHom R R R).toRingHom g := by
  ext m
  simp only [map_add, PowerSeries.coeff_mul, coeff_sndSeries, snd_sum, DualNumber.snd_mul,
    Finset.sum_add_distrib, PowerSeries.coeff_map]
  rfl

/-- Divisibility by powers of the variable. -/
theorem dvd_sndSeries {f : (DualNumber R)⟦X⟧} {m : ℕ} (h : PowerSeries.X ^ m ∣ f) :
    PowerSeries.X ^ m ∣ sndSeries f :=
  PowerSeries.X_pow_dvd_iff.2 fun i hi => by
    rw [coeff_sndSeries, PowerSeries.X_pow_dvd_iff.1 h i hi, snd_zero]

end Coefficients

section Gauge

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {E : Type u} [Field E]
  [Algebra k E] {Λ : Type u} [AddCommGroup Λ] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ}
  (V : WeightRep φ n) (D : Derivation k E E)

/-- The gauge transformation of a connection over power series by an arc. -/
def arcGauge (c : ArcGroup k H (DualNumber E)) (g : ArcGroup k H E) : ArcGroup k H (DualNumber E) :=
  (ArcGroup.map k H (flow D) g)⁻¹ * c * ArcGroup.map k H (TrivSqZeroExt.inlAlgHom k E E) g

/-- The displacement of an arc lies over the arc. -/
theorem map_fst_map_flow (g : ArcGroup k H E) :
    ArcGroup.map k H (fstHom k E E) (ArcGroup.map k H (flow D) g) = g :=
  Points.toAlgHom_injective (AlgHom.ext fun a => PowerSeries.ext fun m =>
    fst_flow D (PowerSeries.coeff m (g.toAlgHom a)))

/-- A constant arc over the dual numbers lies over the arc. -/
theorem map_fst_map_inl (g : ArcGroup k H E) :
    ArcGroup.map k H (fstHom k E E) (ArcGroup.map k H (TrivSqZeroExt.inlAlgHom k E E) g) = g :=
  Points.toAlgHom_injective (AlgHom.ext fun _ => PowerSeries.ext fun _ => rfl)

/-- Gauge transformations by arcs keep connections. -/
theorem map_fst_arcGauge {c : ArcGroup k H (DualNumber E)}
    (hc : ArcGroup.map k H (fstHom k E E) c = 1) (g : ArcGroup k H E) :
    ArcGroup.map k H (fstHom k E E) (arcGauge D c g) = 1 := by
  rw [arcGauge, map_mul, map_mul, map_inv, hc, mul_one, map_fst_map_flow, map_fst_map_inl,
    inv_mul_cancel]

/-- The matrix of a gauge transformation. -/
theorem coeff_mat_arcGauge {c : ArcGroup k H (DualNumber E)}
    (hc : ArcGroup.map k H (fstHom k E E) c = 1) (g : ArcGroup k H E) (i j : Fin n) (m : ℕ) :
    D (PowerSeries.coeff m (V.mat g i j)) = PowerSeries.coeff m
      (((V.mat c).map sndSeries * V.mat g -
        V.mat g * (V.mat (arcGauge D c g)).map sndSeries) i j) := by
  have h0 : ArcGroup.map k H (flow D) g * arcGauge D c g =
      c * ArcGroup.map k H (TrivSqZeroExt.inlAlgHom k E E) g := by
    rw [arcGauge, mul_assoc, mul_inv_cancel_left]
  have key (p q : ArcGroup k H (DualNumber E)) : sndSeries (V.mat (p * q) i j) =
      (V.mat (ArcGroup.map k H (fstHom k E E) p) * (V.mat q).map sndSeries +
        (V.mat p).map sndSeries * V.mat (ArcGroup.map k H (fstHom k E E) q)) i j := by
    rw [V.mat_mul, Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => sndSeries_mul _ _
  have h1 := (key _ _).symm.trans ((congrArg (fun p => sndSeries (V.mat p i j)) h0).trans (key _ _))
  rw [map_fst_map_flow, map_fst_arcGauge D hc, map_fst_map_inl, hc, V.mat_one, Matrix.mul_one,
    Matrix.one_mul, show (V.mat (ArcGroup.map k H (TrivSqZeroExt.inlAlgHom k E E) g)).map
      sndSeries = 0 from Matrix.ext fun i j => PowerSeries.ext fun m => coeff_sndSeries _ _,
    zero_add] at h1
  have h2 : PowerSeries.coeff m ((V.mat (ArcGroup.map k H (flow D) g)).map sndSeries i j) =
      D (PowerSeries.coeff m (V.mat g i j)) := (coeff_sndSeries _ _).trans (snd_flow D _)
  rw [← h2, Matrix.sub_apply, map_sub, eq_sub_iff_add_eq', ← h1, Matrix.add_apply, map_add]

/-- Gauge transformations compose. -/
theorem loopGauge_mul (c : LoopGroup k H (DualNumber E)) (g g' : LoopGroup k H E) :
    loopGauge D c (g * g') = loopGauge D (loopGauge D c g) g' := by
  simp only [loopGauge, map_mul, mul_inv_rev, mul_assoc]

/-- Gauge transformations by arcs. -/
theorem loopGauge_toLoopGroup (c : ArcGroup k H (DualNumber E)) (g : ArcGroup k H E) :
    loopGauge D (ArcGroup.toLoopGroup k H _ c) (ArcGroup.toLoopGroup k H E g) =
      ArcGroup.toLoopGroup k H _ (arcGauge D c g) := by
  simp only [arcGauge, map_mul, map_inv, toLoopGroup_arcMap, loopGauge]

/-- The constant term of a gauge transformation. -/
theorem constant_arcGauge (c : ArcGroup k H (DualNumber E)) (g : ArcGroup k H E) :
    pointsMap k H (constantAlgHom k (DualNumber E)) (arcGauge D c g) =
      gauge D (pointsMap k H (constantAlgHom k (DualNumber E)) c)
        (pointsMap k H (constantAlgHom k E) g) := by
  have h (ψ : E →ₐ[k] DualNumber E) : pointsMap k H (constantAlgHom k (DualNumber E))
      (ArcGroup.map k H ψ g) = pointsMap k H ψ (pointsMap k H (constantAlgHom k E) g) :=
    Points.toAlgHom_injective (AlgHom.ext fun _ => rfl)
  rw [arcGauge, gauge, map_mul, map_mul, map_inv, h, h]

end Gauge

section Limit

/-- A cocharacter and its opposite have the same fixed points. -/
theorem fixedIdeal_neg {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
    (T : CharacterAction k H Λ) (l : Λ →+ ℤ) : fixedIdeal T (-l) = fixedIdeal T l := by
  simp [fixedIdeal]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} (V : WeightRep φ n) {l : Λ →+ ℤ}

/-- The matrix of the limit of a point of the attractor of a cocharacter. -/
theorem mat_contract_zero {R : Type u} [CommRing R] [Algebra k R]
    (p : Points k (H ⧸ attractorIdeal (innerAction φ) l) R) (i j : Fin n) :
    V.mat (subgroupPoints _ (contract (innerAction φ) l 0 p)) i j =
      if l (V.χ i) = l (V.χ j) then V.mat (subgroupPoints _ p) i j else 0 := by
  rcases lt_or_ge (l (V.χ i - V.χ j)) 0 with h | h
  · rw [V.mat_eq_zero_of_attractor (fun _ hf => subgroupPoints_vanish _ _ hf)
      (by rw [map_sub] at h; omega), if_neg (by rw [map_sub] at h; omega)]
  · refine (pointHom_contract_of_mem (innerAction φ) l 0 p (V.c_mem_grading i j) h).trans ?_
    rw [map_sub] at h ⊢
    split_ifs with hij
    · rw [hij, sub_self, Int.toNat_zero, pow_zero, one_mul]
      rfl
    · rw [zero_pow (by omega), zero_mul]

/-- The limit of a gauge transformation. -/
theorem exists_contract_eq_gauge {E : Type u} [Field E] [Algebra k E] (D : Derivation k E E)
    (c : Points k (H ⧸ attractorIdeal (innerAction φ) l) (DualNumber E))
    (p : Points k (H ⧸ attractorIdeal (innerAction φ) l) E) :
    ∃ q : Points k (H ⧸ attractorIdeal (innerAction φ) l) (DualNumber E),
      subgroupPoints _ q = gauge D (subgroupPoints _ c) (subgroupPoints _ p) ∧
        subgroupPoints _ (contract (innerAction φ) l 0 q) =
          gauge D (subgroupPoints _ (contract (innerAction φ) l 0 c))
            (subgroupPoints _ (contract (innerAction φ) l 0 p)) := by
  refine ⟨(pointsMap k _ (flow D) p)⁻¹ * c * pointsMap k _ (TrivSqZeroExt.inlAlgHom k E E) p,
    by simp only [map_mul, map_inv, gauge, pointsMap_subgroupPoints], ?_⟩
  have h (ψ : E →ₐ[k] DualNumber E) : contractEnd (innerAction φ) l 0 (pointsMap k _ ψ p) =
      pointsMap k _ ψ (contract (innerAction φ) l 0 p) := by
    rw [pointsMap_contract, map_zero]
    rfl
  change subgroupPoints _ (contractEnd (innerAction φ) l 0 (_ * c * _)) = _
  simp only [map_mul, map_inv, h, gauge, pointsMap_subgroupPoints]
  rfl

end Limit

section Loops

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {E : Type u} [Field E] [Algebra k E] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} (D : Derivation k E E)

/-- Gauge transformations by translations. -/
theorem loopGauge_loopTranslation (c : LoopGroup k H (DualNumber E)) (x : Λ →+ ℤ) :
    loopGauge D c (loopTranslation P x E) =
      (loopTranslation P x (DualNumber E))⁻¹ * c * loopTranslation P x (DualNumber E) := by
  rw [loopGauge, map_loopTranslation, map_loopTranslation]

variable {n : ℕ} {V : WeightRep P.torus n}
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)

include hV

/-- The matrix of a connection that stays integral after a translation. -/
theorem pow_dvd_mat_arcGauge {c c' : ArcGroup k H (DualNumber E)} {u g : ArcGroup k H E}
    {x : Λ →+ ℤ} (hg : loopGauge D (ArcGroup.toLoopGroup k H _ c) (ArcGroup.toLoopGroup k H E u *
      loopTranslation P x E * ArcGroup.toLoopGroup k H E g) = ArcGroup.toLoopGroup k H _ c')
    (i j : Fin n) :
    PowerSeries.X ^ (x (V.χ i) - x (V.χ j)).toNat ∣ V.mat (arcGauge D c u) i j := by
  rw [loopGauge_mul, loopGauge_mul, loopGauge_toLoopGroup, loopGauge_loopTranslation, loopGauge,
    ← toLoopGroup_arcMap, ← toLoopGroup_arcMap] at hg
  refine (conj_toLoopGroup_mem_range_iff V x hV).1 ⟨ArcGroup.map k H (flow D) g * c' *
    (ArcGroup.map k H (TrivSqZeroExt.inlAlgHom k E E) g)⁻¹, ?_⟩ i j
  rw [map_mul, map_mul, ← hg, map_inv]
  group

/-- A unipotent arc followed by a translation that makes a deformed connection integral. -/
theorem exists_translation_mul {l : Λ →+ ℤ} {C₀ A B : Matrix (Fin n) (Fin n) E}
    (hC₀ : ∀ i j, l (V.χ i) ≠ l (V.χ j) → C₀ i j = 0)
    (hA : ∀ i j, l (V.χ i) ≠ l (V.χ j) + 1 → A i j = 0)
    (hB : ∀ i j, l (V.χ i) + 1 ≠ l (V.χ j) → B i j = 0)
    (h : ∀ (Y : Matrix (Fin n) (Fin n) E) (β : E), D β = 0 →
      (∀ i j, l (V.χ j) ≤ l (V.χ i) → Y i j = 0) →
        Y.map D = C₀ * Y - Y * C₀ + β • B → Y = 0 ∧ β = 0)
    {a b : E⟦X⟧} (hb : ∀ m, D (PowerSeries.coeff m b) = 0) {c c' : ArcGroup k H (DualNumber E)}
    (hc1 : ArcGroup.map k H (fstHom k E E) c = 1)
    (hc : (V.mat c).map sndSeries =
      C₀.map PowerSeries.C + a • A.map PowerSeries.C + b • B.map PowerSeries.C)
    {u p g : ArcGroup k H E}
    (hu : ∀ f ∈ unipotentIdeal (innerAction P.torus) (-l), pointHom u f = 0)
    (hp : ∀ f ∈ attractorIdeal (innerAction P.torus) l, pointHom p f = 0) {s : ℕ}
    (hg : loopGauge D (ArcGroup.toLoopGroup k H _ c) (ArcGroup.toLoopGroup k H E (u * p) *
      loopTranslation P (-(s • l)) E * ArcGroup.toLoopGroup k H E g) =
        ArcGroup.toLoopGroup k H _ c')
    (h0 : (PowerSeries.X ∣ b ∧ ∀ i j, l (V.χ i) < l (V.χ j) → PowerSeries.X ∣ V.mat u i j) ∨
      PowerSeries.X ∣ a ∧ ∀ i j, l (V.χ j) < l (V.χ i) →
        PowerSeries.X ∣ sndSeries (V.mat (arcGauge D c u) i j)) :
    PowerSeries.X ^ s ∣ b ∧ ∃ g' : ArcGroup k H E, ArcGroup.toLoopGroup k H E (u * p) *
      loopTranslation P (-(s • l)) E * ArcGroup.toLoopGroup k H E g =
        loopTranslation P (-(s • l)) E * ArcGroup.toLoopGroup k H E g' := by
  set τ := loopTranslation P (-(s • l)) E
  have hx (i j : Fin n) : ((-(s • l)) (V.χ i) - (-(s • l)) (V.χ j)).toNat =
      s * (l (V.χ j) - l (V.χ i)).toNat := by
    rw [show (-(s • l)) (V.χ i) - (-(s • l)) (V.χ j) = s * (l (V.χ j) - l (V.χ i)) by simp; ring]
    rcases le_or_gt 0 (l (V.χ j) - l (V.χ i)) with ht | ht
    · rw [Int.toNat_mul (Int.natCast_nonneg s) ht, Int.toNat_natCast]
    · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg s) ht.le),
        Int.toNat_of_nonpos ht.le, mul_zero]
  obtain ⟨p', hp'⟩ : τ⁻¹ * ArcGroup.toLoopGroup k H E p * τ ∈
      (ArcGroup.toLoopGroup k H E).range := by
    refine (conj_toLoopGroup_mem_range_iff V _ hV).2 fun i j => ?_
    rcases lt_or_ge (l (V.χ i)) (l (V.χ j)) with hij | hij
    · rw [V.mat_eq_zero_of_attractor hp hij]
      exact dvd_zero _
    · rw [hx, Int.toNat_of_nonpos (by omega), mul_zero, pow_zero]
      exact one_dvd _
  have hg' : ArcGroup.toLoopGroup k H E (u * p) * τ * ArcGroup.toLoopGroup k H E g =
      ArcGroup.toLoopGroup k H E u * τ * ArcGroup.toLoopGroup k H E (p' * g) := by
    rw [map_mul, map_mul, hp']
    group
  rw [hg'] at hg
  obtain ⟨h1, h2⟩ := Matrix.pow_dvd_of_gauge (D.restrictScalars ℤ) (fun i => l (V.χ i)) hC₀ hA hB h
    hb (N := V.mat u) (C' := (V.mat (arcGauge D c u)).map sndSeries) (r := s)
    (fun i j hij => V.mat_of_unipotent hu hij)
    (fun i j m => hc ▸ coeff_mat_arcGauge V D hc1 u i j m)
    (fun i j _ => dvd_sndSeries (hx i j ▸ pow_dvd_mat_arcGauge D hV hg i j)) h0
  refine ⟨h1, ?_⟩
  obtain ⟨u', hu'⟩ : τ⁻¹ * ArcGroup.toLoopGroup k H E u * τ ∈
      (ArcGroup.toLoopGroup k H E).range := by
    refine (conj_toLoopGroup_mem_range_iff V _ hV).2 fun i j => ?_
    rcases lt_or_ge (l (V.χ i)) (l (V.χ j)) with hij | hij
    · exact hx i j ▸ h2 i j hij
    · rw [hx, Int.toNat_of_nonpos (by omega), mul_zero, pow_zero]
      exact one_dvd _
  refine ⟨u' * (p' * g), ?_⟩
  rw [hg', map_mul _ u', hu']
  group

end Loops

end MainEquivalence
