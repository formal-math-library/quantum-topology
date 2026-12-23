import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Constants
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.WeightMatrix
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.Lemmas.SatakeTheory.Parabolic.Regular
import Canon.Lemmas.SatakeTheory.Parabolic.Triangular

/-!
# Maps between bundles induced from a Borel subgroup

On a projective curve with two charts, bundles of a reductive group that are induced from a Borel
subgroup `B` are given by transitions in `B`.  If the line bundles of the torus bundle have no maps
that lower the degrees, the maps between two such bundles with the same torus bundle preserve `B`,
and they are constant on the torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_torusPart_of_transition`
-/

noncomputable section

open TensorProduct HopfAlgebra BunUnipotent WithConv PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) {R : Type u} [CommRing R] [Algebra k R]
  {x₀ : R ⊗[k] C.A₀} {x₁ : R ⊗[k] C.A₁}

/-- A line without sections has none with coefficients in an algebra. -/
theorem eq_zero_of_res₀_eq {v : C.A} (hv : LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) v) = ⊥)
    (h : C.res₀ R x₀ = (1 : R) ⊗ₜ[k] v * C.res₁ R x₁) : x₀ = 0 ∧ x₁ = 0 := by
  let D : C.A₀ × C.A₁ →ₗ[k] C.A :=
    lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) v
  let z := (LinearMap.inl k C.A₀ C.A₁).lTensor R x₀ + (LinearMap.inr k C.A₀ C.A₁).lTensor R x₁
  have h₀ (y : R ⊗[k] C.A₀) : D.lTensor R ((LinearMap.inl k C.A₀ C.A₁).lTensor R y) =
      C.res₀ R y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
    | tmul r a => simp [D, lineDifference]
  have h₁ (y : R ⊗[k] C.A₁) : D.lTensor R ((LinearMap.inr k C.A₀ C.A₁).lTensor R y) =
      -((1 : R) ⊗ₜ[k] v * C.res₁ R y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, neg_zero]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add, neg_add]
    | tmul r a => simp [D, lineDifference, TensorProduct.tmul_neg]
  have hz : z = 0 := Module.Flat.lTensor_preserves_injective_linearMap (M := R) D
    (LinearMap.ker_eq_bot.1 hv) (by rw [map_add, h₀, h₁, h, add_neg_cancel, map_zero])
  constructor
  · have := congrArg ((LinearMap.fst k C.A₀ C.A₁).lTensor R) hz
    simpa [z, ← LinearMap.lTensor_comp_apply] using this
  · have := congrArg ((LinearMap.snd k C.A₀ C.A₁).lTensor R) hz
    simpa [z, ← LinearMap.lTensor_comp_apply] using this

/-- A function with coefficients in an algebra that comes from both charts is constant. -/
theorem exists_eq_tmul_one [IsAlgClosed k] (h : C.res₀ R x₀ = C.res₁ R x₁) :
    ∃ c : R, x₀ = c ⊗ₜ 1 ∧ x₁ = c ⊗ₜ 1 := by
  let π := (LinearMap.range C.i₁.toLinearMap).mkQ
  have hex : Function.Exact (Algebra.linearMap k C.A₀) (π ∘ₗ C.i₀.toLinearMap) := fun a ↦ by
    refine ⟨fun ha ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := C.mem_range_algebraMap_of_mem_range ⟨a, rfl⟩
        ((Submodule.Quotient.mk_eq_zero _).1 ha)
      exact ⟨r, C.injective₀ ((C.i₀.commutes r).trans hr)⟩
    · rintro ⟨r, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2
        ⟨algebraMap k C.A₁ r, (C.i₁.commutes r).trans (C.i₀.commutes r).symm⟩
  have h₀ : (π ∘ₗ C.i₀.toLinearMap).lTensor R x₀ = 0 := by
    have h₁ : π ∘ₗ C.i₁.toLinearMap = 0 :=
      LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨b, rfl⟩
    rw [LinearMap.lTensor_comp_apply]
    refine (congrArg (π.lTensor R) h).trans ?_
    refine (LinearMap.lTensor_comp_apply R π C.i₁.toLinearMap x₁).symm.trans ?_
    rw [h₁, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact R hex _).1 h₀
  have hy : (Algebra.linearMap k C.A₀).lTensor R y = TensorProduct.rid k R y ⊗ₜ 1 := by
    conv_lhs => rw [← (TensorProduct.rid k R).symm_apply_apply y, TensorProduct.rid_symm_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
  refine ⟨_, hy, C.res₁_injective R ?_⟩
  rw [← h, hy]
  simp

end ClassicalLanglands.Picard.TwoChartCurve

namespace SatakeTheory.CoarseFunctor

section Matrices

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {T : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} (V : WeightRep T n) {l : Λ →+ ℤ}

/-- The points with the limit `1` have unipotent matrices. -/
theorem mat_eq_of_forall_unipotentIdeal {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom u a = 0) {i j : Fin n}
    (hij : l (V.χ i) ≤ l (V.χ j)) : V.mat u i j = if i = j then 1 else 0 := by
  rcases hij.lt_or_eq with h | h
  · rw [if_neg (by rintro rfl; exact h.false)]
    exact (forall_attractorIdeal_iff_mat V l u).1
      (fun a ha ↦ hu a (attractorIdeal_le_unipotentIdeal _ l ha)) i j h
  · have h1 := hu _ (sub_algebraMap_counit_mem _ l (c_mem_grading V i j)
      (by rw [map_sub, h, sub_self]))
    rw [map_sub, sub_eq_zero, AlgHom.commutes, V.isComatrix.2] at h1
    refine h1.trans ?_
    split_ifs
    exacts [map_one _, map_zero _]

variable {C : TwoChartCurve k} {t : Multiplicative Λ →* C.A}
  (hneg : ∀ χ, l χ < 0 → LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
    (CommAlgCat.ofHom C.i₁) (t (ofAdd χ))) = ⊥)
  {g₀ : Points k H (R ⊗[k] C.A₀)} {g₁ : Points k H (R ⊗[k] C.A₁)} {u u' : Points k H (R ⊗[k] C.A)}

include hneg in
/-- The maps between two bundles have block triangular matrices. -/
theorem mat_eq_zero_of_transition
    (hu : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom u a = 0)
    (hu' : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom u' a = 0)
    {d : Points k H (R ⊗[k] C.A)} (hd : V.mat d = Matrix.diagonal fun i ↦ 1 ⊗ₜ t (ofAdd (V.χ i)))
    (h : pointsMap k H ((C.res₀ R).restrictScalars k) g₀ * (u' * d) =
      u * d * pointsMap k H ((C.res₁ R).restrictScalars k) g₁) {i j : Fin n}
    (hij : l (V.χ i) < l (V.χ j)) : V.mat g₀ i j = 0 ∧ V.mat g₁ i j = 0 := by
  by_contra hne
  -- an entry of the lowest degree
  let f (p : Fin n × Fin n) : ℤ := l (V.χ p.1) - l (V.χ p.2)
  obtain ⟨⟨i, j⟩, ⟨hij, hne⟩, hmin⟩ := Set.exists_min_image
    {p : Fin n × Fin n | f p < 0 ∧ ¬(V.mat g₀ p.1 p.2 = 0 ∧ V.mat g₁ p.1 p.2 = 0)} f
      (Set.toFinite _) ⟨(i, j), sub_neg.2 hij, hne⟩
  have hz (p) (hp : f p < f (i, j)) : V.mat g₀ p.1 p.2 = 0 ∧ V.mat g₁ p.1 p.2 = 0 :=
    by_contra fun hp' ↦ (hmin p ⟨hp.trans hij, hp'⟩).not_gt hp
  have e := congrFun (congrFun (congrArg V.mat h) i) j
  rw [V.mat_mul, V.mat_mul, V.mat_mul, V.mat_mul, V.map_mat, V.map_mat, hd, Matrix.mul_apply,
    Matrix.mul_apply] at e
  simp only [Matrix.mul_diagonal, Matrix.map_apply] at e
  rw [Finset.sum_eq_single j (fun m _ hm ↦ ?_) (by simp), Finset.sum_eq_single i (fun m _ hm ↦ ?_)
    (by simp), mat_eq_of_forall_unipotentIdeal V hu le_rfl,
    mat_eq_of_forall_unipotentIdeal V hu' le_rfl, if_pos rfl, if_pos rfl, one_mul, one_mul] at e
  · refine hne (C.eq_zero_of_res₀_eq (hneg (V.χ i - V.χ j) (by rwa [map_sub])) ?_)
    have h1 : (1 : R) ⊗ₜ[k] t (ofAdd (V.χ j)) * (1 : R) ⊗ₜ[k] t (ofAdd (-V.χ j)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
        map_one, mul_one, Algebra.TensorProduct.one_def]
    refine (mul_one _).symm.trans ((congrArg _ h1.symm).trans ((mul_assoc _ _ _).symm.trans
      ((congrArg (· * (1 : R) ⊗ₜ[k] t (ofAdd (-V.χ j))) e).trans ?_)))
    rw [mul_right_comm, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← ofAdd_add, mul_one,
      ← sub_eq_add_neg]
    rfl
  · rcases le_or_gt (l (V.χ i)) (l (V.χ m)) with hm' | hm'
    · rw [mat_eq_of_forall_unipotentIdeal V hu hm', if_neg (Ne.symm hm), zero_mul, zero_mul]
    · rw [(hz (m, j) (sub_lt_sub_right hm' _)).2, map_zero, mul_zero]
  · rcases le_or_gt (l (V.χ m)) (l (V.χ j)) with hm' | hm'
    · rw [mat_eq_of_forall_unipotentIdeal V hu' hm', if_neg hm, zero_mul, mul_zero]
    · rw [(hz (i, m) (sub_lt_sub_left hm' _)).1, map_zero, zero_mul]

end Matrices

section Torus

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {T : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}

/-- Points of a torus are known by their values. -/
theorem torusPoint_injective (hT : Function.Surjective T) : Function.Injective
    (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k Λ) : (Multiplicative Λ →* R) → Points k H R) := by
  refine fun τ τ' h ↦ MonoidHom.ext fun x ↦ ?_
  obtain ⟨a, ha⟩ := hT (.single x.toAdd 1)
  have h' : AddMonoidAlgebra.lift k R Λ τ (T a) = AddMonoidAlgebra.lift k R Λ τ' (T a) :=
    congrArg (fun g : Points k H R ↦ g.toAlgHom a) h
  simpa [ha] using h'

/-- Points of the torus are fixed by the torus. -/
theorem torusPoint_fixed (τ : Multiplicative Λ →* R) : ∀ a ∈ fixedIdeal (innerAction T) l,
    pointHom (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k Λ) τ) a = 0 := fun a ha ↦ by
  refine (congrArg (AddMonoidAlgebra.lift k R Λ τ) ?_).trans (map_zero _)
  exact apply_eq_zero_of_mem_fixedIdeal T l ha

/-- **Torus parts.**  Maps between transitions with the same torus part have the same torus parts on
both charts. -/
theorem eq_of_mul_torusPoint {n₀ n₁ u u' : Points k H R} {τ₀ τ₁ t : Multiplicative Λ →* R}
    (hT : Function.Surjective T)
    (hn₀ : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom n₀ a = 0)
    (hn₁ : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom n₁ a = 0)
    (hu : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom u a = 0)
    (hu' : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom u' a = 0)
    (h : n₀ * torusPoint (T : H →ₐ[k] _) τ₀ * (u' * torusPoint (T : H →ₐ[k] _) t) =
      u * torusPoint (T : H →ₐ[k] _) t * (n₁ * torusPoint (T : H →ₐ[k] _) τ₁)) : τ₀ = τ₁ := by
  let p (τ : Multiplicative Λ →* R) : Points k H R :=
    torusPoint (T : H →ₐ[k] AddMonoidAlgebra k Λ) τ
  let S (I : Ideal H) [I.IsHopfIdeal k] : Subgroup (Points k H R) :=
    (subgroupPoints I : Points k (H ⧸ I) R →* Points k H R).range
  have hS (I : Ideal H) [I.IsHopfIdeal k] {g : Points k H R} :
      g ∈ S I ↔ ∀ a ∈ I, pointHom g a = 0 :=
    ⟨fun ⟨q, hq⟩ a ha ↦ hq ▸ subgroupPoints_vanish I q ha, exists_subgroupPoints_eq I⟩
  have hconj (τ) {g} (hg : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom g a = 0) :
      p τ * g * (p τ)⁻¹ ∈ S (unipotentIdeal (innerAction T) l) := (hS _).2 (conj_unipotentIdeal _ l
    (fun a ha ↦ torusPoint_fixed τ a (attractorIdeal_le_fixedIdeal _ l ha)) hg)
  have hcomm : (p t)⁻¹ * p τ₁ = p τ₁ * (p t)⁻¹ := by
    have : p t * p τ₁ = p τ₁ * p t := by
      rw [← torusPoint_mul, mul_comm, torusPoint_mul]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, this, mul_inv_cancel_right]
  have key : p τ₁ * (p τ₀)⁻¹ =
      (p t * n₁ * (p t)⁻¹)⁻¹ * (u⁻¹ * (n₀ * (p τ₀ * u' * (p τ₀)⁻¹))) := by
    rw [eq_inv_mul_iff_mul_eq]
    calc p t * n₁ * (p t)⁻¹ * (p τ₁ * (p τ₀)⁻¹)
      _ = p t * n₁ * ((p t)⁻¹ * p τ₁) * (p τ₀)⁻¹ := by group
      _ = u⁻¹ * (u * p t * (n₁ * p τ₁)) * (p t)⁻¹ * (p τ₀)⁻¹ := by rw [hcomm]; group
      _ = u⁻¹ * (n₀ * p τ₀ * (u' * p t)) * (p t)⁻¹ * (p τ₀)⁻¹ := by rw [← h]
      _ = u⁻¹ * (n₀ * (p τ₀ * u' * (p τ₀)⁻¹)) := by group
  have h₁ := eq_one_of_fixed_of_unipotent _ l (g := p τ₁ * (p τ₀)⁻¹)
    ((hS _).1 ((S _).mul_mem ((hS _).2 (torusPoint_fixed τ₁))
      ((S _).inv_mem ((hS _).2 (torusPoint_fixed τ₀))))) ((hS _).1 (key ▸ (S _).mul_mem
        ((S _).inv_mem (hconj t hn₁)) ((S _).mul_mem ((S _).inv_mem ((hS _).2 hu))
          ((S _).mul_mem ((hS _).2 hn₀) (hconj τ₀ hu')))))
  exact (torusPoint_injective hT (mul_inv_eq_one.1 h₁)).symm

end Torus

section Points

variable {k H Λ R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
  (hl : ∀ α ∈ P.positiveRoots, 0 < l α) [CommRing R] [Algebra k R]

include hG hl

/-- The points with the limit `1` form the radical of the Borel subgroup. -/
theorem unipotentIdeal_eq_radical : unipotentIdeal (innerAction P.torus) l = P.radical := by
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hrad : P.radical = F.radicalIdeal b :=
    P.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b)
  have hpos (i) (hi : b.IsPos i) : 0 < l (R.root i) := hl _ (F.positiveRoots_eq hb ▸ ⟨i, hi, rfl⟩)
  refine (unipotentIdeal_eq_radicalIdeal F fun i ↦ ⟨hpos i, fun hi ↦ by_contra fun hi' ↦ ?_⟩).trans
    hrad.symm
  have h := hpos (R.reflectionPerm i i) ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi')
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg] at h
  omega

/-- The points of the Borel subgroup are products of points of its radical and of the torus. -/
theorem exists_mul_torusPoint_eq {g : Points k H R}
    (hg : ∀ a ∈ attractorIdeal (innerAction P.torus) l, pointHom g a = 0) :
    ∃ (n : Points k H R) (τ : Multiplicative Λ →* R),
      (∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom n a = 0) ∧
        n * torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ = g := by
  obtain ⟨m, v, hm, hv, rfl⟩ := exists_levi_mul_unipotent _ l hg
  have hm' := hm
  rw [fixedIdeal_eq_ker hG P fun α hα ↦ (hl α hα).ne'] at hm'
  let f : AddMonoidAlgebra k Λ →ₐ[k] R := (Ideal.Quotient.liftₐ _ (pointHom m) hm').comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))
      P.torus_surjective).symm
  let τ : Multiplicative Λ →* R := (f : AddMonoidAlgebra k Λ →* R).comp (AddMonoidAlgebra.of k Λ)
  have hf : AddMonoidAlgebra.lift k R Λ τ = f := algHom_ext_single fun x ↦ by simp [τ]
  have hτ : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ = m := by
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    rw [torusPoint, Points.toAlgHom_ofAlgHom, hf]
    exact congrArg (Ideal.Quotient.liftₐ _ (pointHom m) hm')
      (Ideal.quotientKerAlgEquivOfSurjective_symm_apply P.torus_surjective a)
  exact ⟨m * v * m⁻¹, τ, conj_unipotentIdeal _ l
    (fun a ha ↦ hm a (attractorIdeal_le_fixedIdeal _ l ha)) hv, by rw [hτ, inv_mul_cancel_right]⟩

end Points

/-- **The maps between two bundles induced from `B` preserve `B`** if the lines of the torus bundle
have no maps that lower the degrees. -/
theorem exists_torusPart_of_transition {k H Λ R : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
    (P : BorelTorus k H Λ) {C : TwoChartCurve k} {t : Multiplicative Λ →* C.A} {deg : Λ →+ ℤ}
    (hpos : ∀ α ∈ P.positiveRoots, 0 < deg α)
    (hneg : ∀ χ, deg χ < 0 → LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (.ofAdd χ))) = ⊥) [CommRing R] [Algebra k R]
    {u u' : H →ₐ[k] R ⊗[k] C.A} (hu : ∀ a ∈ P.radical, u a = 0) (hu' : ∀ a ∈ P.radical, u' a = 0)
    {p₀ : H →ₐ[k] R ⊗[k] C.A₀} {p₁ : H →ₐ[k] R ⊗[k] C.A₁}
    (h : toConv (((C.res₀ R).restrictScalars k).comp p₀) * (toConv u' * toConv
        ((Algebra.TensorProduct.includeRight.comp (AddMonoidAlgebra.lift k C.A Λ t)).comp
          (P.torus : H →ₐ[k] _))) =
      toConv u * toConv ((Algebra.TensorProduct.includeRight.comp
        (AddMonoidAlgebra.lift k C.A Λ t)).comp (P.torus : H →ₐ[k] _)) *
          toConv (((C.res₁ R).restrictScalars k).comp p₁)) :
    ∃ (τ : Multiplicative Λ →* R) (n₀ : H →ₐ[k] R ⊗[k] C.A₀) (n₁ : H →ₐ[k] R ⊗[k] C.A₁),
      (∀ a ∈ P.radical, n₀ a = 0) ∧ (∀ a ∈ P.radical, n₁ a = 0) ∧
      toConv p₀ = toConv n₀ * toConv ((Algebra.TensorProduct.includeLeft.comp
        (AddMonoidAlgebra.lift k R Λ τ)).comp (P.torus : H →ₐ[k] _)) ∧
      toConv p₁ = toConv n₁ * toConv ((Algebra.TensorProduct.includeLeft.comp
        (AddMonoidAlgebra.lift k R Λ τ)).comp (P.torus : H →ₐ[k] _)) := by
  have hrad := unipotentIdeal_eq_radical hG P hpos
  obtain ⟨n, -, V, -⟩ := exists_weightRep P.torus
  let t' : Multiplicative Λ →* R ⊗[k] C.A :=
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A).toMonoidHom.comp t
  let g₀ := Points.ofAlgHom k H p₀
  let g₁ := Points.ofAlgHom k H p₁
  let w := Points.ofAlgHom k H u
  let w' := Points.ofAlgHom k H u'
  let d := torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t'
  have ht' : Algebra.TensorProduct.includeRight.comp (AddMonoidAlgebra.lift k C.A Λ t) =
      AddMonoidAlgebra.lift k (R ⊗[k] C.A) Λ t' := algHom_ext_single fun x ↦ by simp [t']
  rw [ht'] at h
  have hg : pointsMap k H ((C.res₀ R).restrictScalars k) g₀ * (w' * d) =
      w * d * pointsMap k H ((C.res₁ R).restrictScalars k) g₁ := Units.ext h
  have hw : ∀ a ∈ unipotentIdeal (innerAction P.torus) deg, pointHom w a = 0 := hrad ▸ hu
  have hw' : ∀ a ∈ unipotentIdeal (innerAction P.torus) deg, pointHom w' a = 0 := hrad ▸ hu'
  have htri {i j} (hij : deg (V.χ i) < deg (V.χ j)) :=
    mat_eq_zero_of_transition V hneg hw hw' (V.mat_torusPoint t') hg hij
  obtain ⟨n₀, τ₀, hn₀, h₀⟩ := exists_mul_torusPoint_eq hG P hpos
    ((forall_attractorIdeal_iff_mat V deg g₀).2 fun i j hij ↦ (htri hij).1)
  obtain ⟨n₁, τ₁, hn₁, h₁⟩ := exists_mul_torusPoint_eq hG P hpos
    ((forall_attractorIdeal_iff_mat V deg g₁).2 fun i j hij ↦ (htri hij).2)
  -- the torus parts agree on the overlap, so they are constant
  have hτ : ((C.res₀ R).restrictScalars k : R ⊗[k] C.A₀ →* R ⊗[k] C.A).comp τ₀ =
      ((C.res₁ R).restrictScalars k : R ⊗[k] C.A₁ →* R ⊗[k] C.A).comp τ₁ := by
    rw [← h₀, ← h₁, map_mul, map_mul, pointsMap_torusPoint, pointsMap_torusPoint] at hg
    refine eq_of_mul_torusPoint P.torus_surjective (fun a ha ↦ ?_) (fun a ha ↦ ?_) hw hw' hg
    · exact (congrArg (C.res₀ R) (hn₀ a ha)).trans (map_zero _)
    · exact (congrArg (C.res₁ R) (hn₁ a ha)).trans (map_zero _)
  choose c hc₀ hc₁ using fun χ ↦ C.exists_eq_tmul_one (DFunLike.congr_fun hτ χ)
  have hinj {a b : R} (e : a ⊗ₜ[k] (1 : C.A₀) = b ⊗ₜ 1) : a = b :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k C.A₀).injective e
  let τ : Multiplicative Λ →* R := {
    toFun := c
    map_one' := hinj (by rw [← hc₀, map_one, Algebra.TensorProduct.one_def])
    map_mul' := fun x y ↦ hinj (by
      rw [← hc₀, map_mul, hc₀, hc₀, Algebra.TensorProduct.tmul_mul_tmul, one_mul]) }
  refine ⟨τ, n₀.toAlgHom, n₁.toAlgHom, hrad ▸ hn₀, hrad ▸ hn₁, ?_, ?_⟩
  · have e : Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k R Λ τ) =
        AddMonoidAlgebra.lift k (R ⊗[k] C.A₀) Λ τ₀ := algHom_ext_single fun x ↦ by simp [τ, hc₀]
    rw [e]
    exact congrArg Units.val h₀.symm
  · have e : Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k R Λ τ) =
        AddMonoidAlgebra.lift k (R ⊗[k] C.A₁) Λ τ₁ := algHom_ext_single fun x ↦ by simp [τ, hc₁]
    rw [e]
    exact congrArg Units.val h₁.symm

end SatakeTheory.CoarseFunctor
