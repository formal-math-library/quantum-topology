import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.MainEquivalence.Separated.SeriesExpansion
import Canon.Lemmas.OblomkovRozansky.BlockAction
import Canon.MainEquivalence.SliceDatum

/-!
# Gauge transformations under maps of rings

Gauge transformations of connections are natural in the differential ring. If the entries of a point
over a differential field are quotients of a subring whose denominators do not vanish in Laurent
series, then the gauge transformation by it specialises to one over Laurent series.

## Main definitions and results

* `MainEquivalence.pointsMap_gauge`: gauge transformations are natural.
* `MainEquivalence.dualSeries`: the map `a + b ε ↦ φ a + φ b ε` to Laurent series.
* `MainEquivalence.exists_forall_loopGauge_eq_zero`: **gauge transformations specialise.**
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra TrivSqZeroExt DualNumber PositiveGradedBialgebra
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R R' : Type*}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {D : Derivation k R R}

/-- Injective maps are injective on dual numbers. -/
theorem injective_mapAlgHom {φ : R →ₐ[k] R'} (hφ : Function.Injective φ) :
    Function.Injective (mapAlgHom φ 1) := fun x y h =>
  TrivSqZeroExt.ext (hφ (by simpa using congrArg fst h)) (hφ (by simpa using congrArg snd h))

/-- Gauge transformations are natural. -/
theorem pointsMap_gauge [IsAlgClosed k] {D' : Derivation k R' R'} {φ : R →ₐ[k] R'}
    (hφ : ∀ x, D' (φ x) = φ (D x)) (c : Points k H (DualNumber R)) (g : Points k H R) :
    pointsMap k H (mapAlgHom φ 1) (gauge D c g) =
      gauge D' (pointsMap k H (mapAlgHom φ 1) c) (pointsMap k H φ g) := by
  have h1 (x : R) : mapAlgHom φ 1 (flow D x) = flow D' (φ x) :=
    TrivSqZeroExt.ext (by simp) (by simp [hφ])
  have h2 (x : R) : mapAlgHom φ 1 (inl x) = inl (φ x) := TrivSqZeroExt.ext (by simp) (by simp)
  rw [gauge, map_mul, map_mul, map_inv, gauge]
  exact congrArg₂ (fun a b => a⁻¹ * pointsMap k H (mapAlgHom φ 1) c * b)
    (Points.toAlgHom_injective (AlgHom.ext fun _ => h1 _))
    (Points.toAlgHom_injective (AlgHom.ext fun _ => h2 _))

variable {E : Type u} [Field E] [Algebra k E] (φ : R →ₐ[k] E⸨X⸩)

/-- The map `a + b ε ↦ φ a + φ b ε` to Laurent series over the dual numbers. -/
def dualSeries : DualNumber R →ₐ[k] (DualNumber E)⸨X⸩ :=
  DualNumber.lift ⟨((LaurentSeries.mapAlgHom (inlAlgHom k E E)).comp φ, HahnSeries.C ε), by
    rw [← map_mul, eps_mul_eps, map_zero], fun _ => Commute.all (S := (DualNumber E)⸨X⸩) _ _⟩

/-- The coefficients. -/
theorem coeff_dualSeries (z : DualNumber R) (m : ℤ) :
    (dualSeries φ z).coeff m = inl ((φ z.fst).coeff m) + inr ((φ z.snd).coeff m) := by
  have h : dualSeries φ z = LaurentSeries.mapAlgHom (inlAlgHom k E E) (φ z.fst) +
      HahnSeries.C ε * LaurentSeries.mapAlgHom (inlAlgHom k E E) (φ z.snd) :=
    (lift_apply_apply _ _).trans (congrArg _ (mul_comm (G := (DualNumber E)⸨X⸩) _ _))
  rw [h, HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  refine congrArg (inl ((φ z.fst).coeff m) + ·) ?_
  show ε * inl ((φ z.snd).coeff m) = _
  exact TrivSqZeroExt.ext (by simp) (by simp)

/-- Gauge transformations over Laurent series. -/
theorem pointsMap_dualSeries_gauge [IsAlgClosed k] {D' : Derivation k E E}
    (hφ : ∀ x m, D' ((φ x).coeff m) = (φ (D x)).coeff m) (c : Points k H (DualNumber R))
    (g : Points k H R) : pointsMap k H (dualSeries φ) (gauge D c g) =
      loopGauge D' (pointsMap k H (dualSeries φ) c) (pointsMap k H φ g) := by
  have h1 (x : R) : dualSeries φ (flow D x) = LaurentSeries.mapAlgHom (flow D') (φ x) :=
    HahnSeries.ext (funext fun m => by
      rw [coeff_dualSeries, fst_flow, snd_flow, ← hφ]
      exact (flow_apply D' _).symm)
  have h2 (x : R) : dualSeries φ (inl x) = LaurentSeries.mapAlgHom (inlAlgHom k E E) (φ x) :=
    HahnSeries.ext (funext fun m => by
      rw [coeff_dualSeries, fst_inl, snd_inl, map_zero, HahnSeries.coeff_zero, inr_zero, add_zero]
      rfl)
  have h3 : pointsMap k H (dualSeries φ) (pointsMap k H (flow D) g) =
      LoopGroup.map k H (flow D') (pointsMap k H φ g) :=
    Points.toAlgHom_injective (AlgHom.ext fun a => h1 (g.toAlgHom a))
  have h4 : pointsMap k H (dualSeries φ) (pointsMap k H (TrivSqZeroExt.inlAlgHom k R R) g) =
      LoopGroup.map k H (inlAlgHom k E E) (pointsMap k H φ g) :=
    Points.toAlgHom_injective (AlgHom.ext fun a => h2 (g.toAlgHom a))
  rw [gauge, map_mul, map_mul, map_inv, h3, h4, loopGauge]

/-- A derivation that is natural on a ring is natural on a localisation. -/
theorem derivation_localization_apply {S T W : Type*} [CommRing S] [Algebra k S] [CommRing T]
    [Algebra k T] [Algebra S T] [CommRing W] [Algebra k W] (M : Submonoid S) [IsLocalization M T]
    {d : Derivation k S S} {d' : Derivation k T T} {δ : Derivation k W W}
    (h : ∀ s, d' (algebraMap S T s) = algebraMap S T (d s)) {φ : T →ₐ[k] W}
    (hφ : ∀ s, δ (φ (algebraMap S T s)) = φ (algebraMap S T (d s))) (x : T) :
    δ (φ x) = φ (d' x) := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  refine ((IsLocalization.map_units T s).map φ).mul_left_cancel ?_
  have h1 := congrArg (fun y => δ (φ y)) hx
  have h2 := congrArg (fun y => φ (d' y)) hx
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hφ, h] at h1 h2
  linear_combination h1 - h2

/-- A point with a matrix over a subring comes from it. -/
theorem exists_pointsMap_eq_of_mat {Λ : Type u} [AddCommGroup Λ]
    {T : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} (V : WeightRep T n)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {φ : R →ₐ[k] R'} (hφ : Function.Injective φ) (g : Points k H R')
    (hg : ∀ i j, ∃ r, φ r = V.mat g i j) : ∃ g' : Points k H R, pointsMap k H φ g' = g := by
  refine CellDatum.exists_pointsMap_eq hφ g fun a => ?_
  have h : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ≤
      φ.range.comap g.toAlgHom := Algebra.adjoin_le (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact hg i j)
  exact h (hV ▸ Algebra.mem_top)

/-- **Gauge transformations specialise**: let the derivation of a field extend that of a ring `S`,
and let the entries of a point be quotients of `S` with denominators that do not vanish in Laurent
series. -/
theorem exists_forall_loopGauge_eq_zero [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ]
    {T : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} (V : WeightRep T n)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {S L : Type u} [CommRing S] [Algebra k S] [Field L] [Algebra k L] {d : Derivation k S S}
    {D : Derivation k E E} {D' : Derivation k L L} {j : S →ₐ[k] L} (hj : Function.Injective j)
    (hd : ∀ s, D' (j s) = j (d s)) {φ : S →ₐ[k] E⸨X⸩}
    (hφ : ∀ s, laurentDerivation D (φ s) = φ (d s)) {g : Points k H L}
    (hg : ∀ p q, ∃ a b, φ b ≠ 0 ∧ V.mat g p q * j b = j a) (c : Points k H (DualNumber S)) :
    ∃ g' : LoopGroup k H E, ∀ f,
      pointHom (gauge D' (pointsMap k H (mapAlgHom j 1) c) g) f = 0 →
        pointHom (loopGauge D (pointsMap k H (dualSeries φ) c) g') f = 0 := by
  have := RingHom.ker_isPrime φ
  let M := (RingHom.ker φ).primeCompl
  let U := Localization M
  have hM (s : S) (hs : φ s ≠ 0) : j s ≠ 0 :=
    (map_ne_zero_iff j hj).2 fun h => hs (by rw [h, map_zero])
  let p : U →ₐ[k] L := IsLocalization.liftAlgHom (M := M) (f := j) fun s =>
    isUnit_iff_ne_zero.2 (hM s s.2)
  let q : U →ₐ[k] E⸨X⸩ := IsLocalization.liftAlgHom (M := M) (f := φ) fun s =>
    isUnit_iff_ne_zero.2 s.2
  have hp (s : S) : p (algebraMap S U s) = j s := IsLocalization.lift_eq _ s
  have hq (s : S) : q (algebraMap S U s) = φ s := IsLocalization.lift_eq _ s
  have hp' : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx => by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M x
    have h1 := congrArg p hs
    rw [map_mul, hx, zero_mul, hp] at h1
    rw [(map_eq_zero_iff j hj).1 h1.symm, map_zero] at hs
    exact (IsLocalization.map_units U s).mul_left_eq_zero.1 hs
  obtain ⟨d', hd'⟩ := OblomkovRozansky.exists_derivation_localization M U d
  obtain ⟨g, rfl⟩ := exists_pointsMap_eq_of_mat V hV hp' g fun i l => by
    obtain ⟨a, b, hb, h⟩ := hg i l
    have h1 := IsLocalization.mk'_spec U a (⟨b, hb⟩ : M)
    have h2 := congrArg p h1
    rw [map_mul, hp, hp, ← h] at h2
    exact ⟨_, mul_right_cancel₀ (hM b hb) h2⟩
  let i : S →ₐ[k] U := IsScalarTower.toAlgHom k S U
  have hc : pointsMap k H (mapAlgHom p 1) (pointsMap k H (mapAlgHom i 1) c) =
      pointsMap k H (mapAlgHom j 1) c := by
    have h (x : DualNumber S) : mapAlgHom p 1 (mapAlgHom i 1 x) = mapAlgHom j 1 x :=
      TrivSqZeroExt.ext (by simp [i, hp]) (by simp [i, hp])
    exact Points.toAlgHom_injective (AlgHom.ext fun a => h (c.toAlgHom a))
  have hc' : (pointsMap k H (dualSeries q) (pointsMap k H (mapAlgHom i 1) c) :
      LoopGroup k H (DualNumber E)) = pointsMap k H (dualSeries φ) c := by
    have h (x : DualNumber S) : dualSeries q (mapAlgHom i 1 x) = dualSeries φ x :=
      HahnSeries.ext (funext fun m => by simp [coeff_dualSeries, i, hq])
    exact Points.toAlgHom_injective (AlgHom.ext fun a => h (c.toAlgHom a))
  refine ⟨pointsMap k H q g, fun f hf => ?_⟩
  rw [← hc, ← pointsMap_gauge (derivation_localization_apply M hd' fun s => by rw [hp, hp, hd])]
    at hf
  have h0 : pointHom (gauge d' (pointsMap k H (mapAlgHom i 1) c) g) f = 0 :=
    injective_mapAlgHom hp' (hf.trans (map_zero _).symm)
  have hq' (x) := derivation_localization_apply M hd' (δ := laurentDerivation D)
    (fun s => by rw [hq, hq, hφ]) x
  rw [← hc', ← pointsMap_dualSeries_gauge q fun x m => congrArg (fun y => y.coeff m) (hq' x)]
  exact (congrArg (dualSeries q) h0).trans (map_zero _)

end MainEquivalence
