import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartRing
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.LaurentSeries

/-!
# Sections with coefficients in a small ring

The sections of a system have Laurent series over a large ring `Z` as entries.  Finitely many of
them have coefficients in a small subring `R`, and the functions of the system with coefficients in
`R` are an algebra over the functions of the curve with coefficients in `R`.  It is a torsor as soon
as some of these sections resolve the identity.

## Main definitions

* `SatakeTheory.CoarseFunctor.mapSeries`: the map of Laurent series of a map of coefficients.
* `SatakeTheory.CoarseFunctor.expandOver`: expansions of functions on a curve over a ring.
* `SatakeTheory.CoarseFunctor.SectionSystem.order`: the functions with entries in a smaller ring.

## Main results

* `SatakeTheory.CoarseFunctor.exists_small_series`: small subrings of coefficients.
* `SatakeTheory.CoarseFunctor.mem_span_of_coeff_eq_zero`: combinations without pole.
* `SatakeTheory.CoarseFunctor.SectionSystem.isTorsorOrder_order`: torsors with small coefficients.
-/

noncomputable section

universe u v w

open TensorProduct HopfAlgebra RightComodule Matrix LaurentSeries

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Series

variable {k : Type u} [Field k] {Z : Type v} [CommRing Z] [Algebra k Z] {R : Type w} [CommRing R]
  [Algebra k R]

/-- The map of Laurent series of a map of the coefficients. -/
def mapSeries (f : R →ₐ[k] Z) : R⸨X⸩ →ₐ[k] Z⸨X⸩ where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (f : R →+* Z).toMonoidWithZeroHom
  map_mul' x y := HahnSeries.map_mul (f : R →ₙ+* Z)
  map_zero' := HahnSeries.map_zero (f : ZeroHom R Z)
  map_add' x y := HahnSeries.map_add (f : R →+ Z)
  commutes' c := by
    show (HahnSeries.C (algebraMap k R c)).map f = HahnSeries.C (algebraMap k Z c)
    rw [← f.commutes]
    exact HahnSeries.map_C _ (f : R →+* Z)

@[simp]
theorem coeff_mapSeries (f : R →ₐ[k] Z) (x : R⸨X⸩) (n : ℤ) :
    (mapSeries f x).coeff n = f (x.coeff n) :=
  rfl

/-- **Small subrings**: a small family of elements of an algebra lies in a small subalgebra. -/
theorem exists_small_algebra {ι : Type u} (x : ι → Z) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] Z),
      Function.Injective f ∧ ∀ i, x i ∈ f.range := by
  let S := (MvPolynomial.aeval (R := k) x).range
  have : Small.{u} S := small_of_surjective (MvPolynomial.aeval (R := k) x).rangeRestrict_surjective
  let e := Shrink.algEquiv k S
  refine ⟨Shrink.{u} S, inferInstance, inferInstance, S.val.comp e.toAlgHom,
    Subtype.val_injective.comp e.injective, fun i => ?_⟩
  exact ⟨e.symm ⟨x i, MvPolynomial.X i, MvPolynomial.aeval_X x i⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A series has coefficients in a subring as soon as each of them lies there. -/
theorem mem_range_mapSeries {f : R →ₐ[k] Z} (hf : Function.Injective f) {x : Z⸨X⸩}
    (hx : ∀ n, x.coeff n ∈ f.range) : x ∈ (mapSeries f).range := by
  choose y hy using hx
  refine ⟨⟨y, x.isPWO_support.mono fun n hn h => hn (hf ?_)⟩, HahnSeries.ext (funext hy)⟩
  exact (hy n).trans (h.trans (map_zero f).symm)

/-- **Small subrings of coefficients**: a small family of series has its coefficients in a small
subalgebra. -/
theorem exists_small_series {ι : Type u} (x : ι → Z⸨X⸩) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] Z),
      Function.Injective f ∧ ∀ i, x i ∈ (mapSeries f).range := by
  obtain ⟨R, _, _, f, hf, h⟩ := exists_small_algebra (k := k) fun p : ι × ULift.{u} ℤ =>
    (x p.1).coeff p.2.down
  exact ⟨R, _, _, f, hf, fun i => mem_range_mapSeries hf fun n => h (i, ⟨n⟩)⟩

/-- Coefficients of a multiple of a series over the field. -/
theorem coeff_smul_ofId (z : Z) (y : k⸨X⸩) (n : ℤ) :
    (z • mapSeries (Algebra.ofId k Z) y).coeff n = y.coeff n • z := by
  rw [HahnSeries.coeff_smul, coeff_mapSeries, smul_eq_mul, mul_comm, Algebra.smul_def]
  rfl

/-- **Combinations with small coefficients**: a series with coefficients in `R` that is a
combination over `Z` of series over the field is one over `R`. -/
theorem mem_span_of_mapSeries {f : R →ₐ[k] Z} (hf : Function.Injective f) {E : Set k⸨X⸩} {x : R⸨X⸩}
    (hx : mapSeries f x ∈ Submodule.span Z (mapSeries (Algebra.ofId k Z) '' E)) :
    x ∈ Submodule.span R (mapSeries (Algebra.ofId k R) '' E) := by
  obtain ⟨ρ, hρ⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  obtain ⟨m, z, y, h⟩ := Submodule.mem_span_set'.1 hx
  choose e he hey using fun i => (y i).2
  have hx' : x = ∑ i, ρ (z i) • mapSeries (Algebra.ofId k R) (e i) := by
    ext n
    have h₁ : ρ (f (x.coeff n)) = x.coeff n := LinearMap.congr_fun hρ _
    rw [← h₁, ← coeff_mapSeries, ← h, HahnSeries.coeff_sum, HahnSeries.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hey, coeff_smul_ofId, coeff_smul_ofId, map_smul]
  rw [hx']
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, he i, rfl⟩)

/-- **Combinations without pole**: a combination over `R` of series over the field, some of whose
coefficients vanish, is a combination of series in the same space for which they vanish. -/
theorem mem_span_of_coeff_eq_zero {E : Submodule k k⸨X⸩} {N : Set ℤ} {x : R⸨X⸩}
    (hx : x ∈ Submodule.span R (mapSeries (Algebra.ofId k R) '' E)) (hN : ∀ n ∈ N, x.coeff n = 0) :
    x ∈ Submodule.span R (mapSeries (Algebra.ofId k R) '' {e ∈ E | ∀ n ∈ N, e.coeff n = 0}) := by
  obtain ⟨m, r, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  choose e he hey using fun i => (y i).2
  let b := Module.Basis.ofVectorSpace k R
  let c j : k⸨X⸩ := ∑ i, b.repr (r i) j • e i
  have hx n : (∑ i, r i • (y i : R⸨X⸩)).coeff n = ∑ i, (e i).coeff n • r i := by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hey, coeff_smul_ofId]
  have hc j n : (c j).coeff n = b.repr ((∑ i, r i • (y i : R⸨X⸩)).coeff n) j := by
    rw [hx, HahnSeries.coeff_sum, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [HahnSeries.coeff_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  classical
  let J := Finset.univ.biUnion fun i => (b.repr (r i)).support
  have hsum : ∑ i, r i • (y i : R⸨X⸩) = ∑ j ∈ J, b j • mapSeries (Algebra.ofId k R) (c j) := by
    have hr i : r i = ∑ j ∈ J, b.repr (r i) j • b j := by
      conv_lhs => rw [← b.linearCombination_repr (r i), Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun i => (b.repr (r i)).support) (Finset.mem_univ i)) _ fun j _ => zero_smul k _
    ext n
    rw [hx, HahnSeries.coeff_sum]
    simp_rw [coeff_smul_ofId, c, HahnSeries.coeff_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hr i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [HahnSeries.coeff_smul, smul_smul, smul_eq_mul, mul_comm]
  rw [hsum]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c j, ⟨?_, ?_⟩, rfl⟩)
  · exact sum_mem fun i _ => E.smul_mem _ (he i)
  · intro n hn
    rw [hc, hN n hn, map_zero, Finsupp.zero_apply]

variable {A : Type*} [CommRing A] [Algebra k A] (e : A →ₐ[k] k⸨X⸩)

variable (R) in
/-- The expansion of the functions on a curve over a ring. -/
def expandOver : R ⊗[k] A →ₐ[k] R⸨X⸩ :=
  Algebra.TensorProduct.productMap (Algebra.algHom k R R⸨X⸩)
    ((mapSeries (Algebra.ofId k R)).comp e)

@[simp]
theorem expandOver_tmul (r : R) (a : A) :
    expandOver R e (r ⊗ₜ a) = r • mapSeries (Algebra.ofId k R) (e a) := by
  rw [expandOver, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
  rfl

/-- The expansion of a function is a combination of expansions of functions on the curve. -/
theorem mem_range_expandOver {x : R⸨X⸩} : x ∈ (expandOver R e).range ↔
    x ∈ Submodule.span R (mapSeries (Algebra.ofId k R) '' Set.range e) := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩
    show expandOver R e z ∈ _
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
    | tmul r a =>
      rw [expandOver_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩)
  · induction hx using Submodule.span_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mem x hx =>
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
      exact ⟨1 ⊗ₜ a, (expandOver_tmul e 1 a).trans (one_smul _ _)⟩
    | smul r x _ hx =>
      obtain ⟨z, rfl⟩ := hx
      refine ⟨r ⊗ₜ 1 * z, (map_mul (expandOver R e) _ _).trans ?_⟩
      rw [expandOver_tmul, map_one, map_one, smul_one_mul]
      rfl

/-- **Expansions over any ring are injective** if those over the field are. -/
theorem injective_expandOver (he : Function.Injective e) : Function.Injective (expandOver R e) := by
  have h : ∀ (φ : R →ₗ[k] k) (z : R ⊗[k] A) (n : ℤ),
      (e (TensorProduct.lid k A (φ.rTensor A z))).coeff n = φ ((expandOver R e z).coeff n) := by
    intro φ z n
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, HahnSeries.coeff_add, hz, hw]
    | tmul r a =>
      rw [expandOver_tmul, coeff_smul_ofId, map_smul, LinearMap.rTensor_tmul, lid_tmul, map_smul,
        HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  classical
  let b := Module.Basis.ofVectorSpace k R
  refine (injective_iff_map_eq_zero _).2 fun z hz =>
    (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.zero_apply]
  refine he (HahnSeries.ext (funext fun n => ?_))
  rw [h, hz, map_zero, HahnSeries.coeff_zero, map_zero]
  rfl

end Series

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K' : Type v} [CommRing K']
  [Algebra k K'] {K : Type w} [CommRing K] [Algebra k K]

/-- The preimage of a stable submodule under an equivariant map is stable. -/
theorem isStable_comap {k C M N : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {P : RightComodule k C M} {Q : RightComodule k C N} {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f)
    {W : Submodule k N} (hW : Q.IsStable W) : P.IsStable (W.comap f) := by
  intro m hm
  have hex : Function.Exact (W.comap f).subtype (W.mkQ ∘ₗ f) := fun x => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  refine (Module.Flat.rTensor_exact C hex _).1 ?_
  rw [LinearMap.rTensor_comp_apply, hf.apply]
  obtain ⟨z, hz⟩ := hW (f m) hm
  rw [← hz, ← LinearMap.rTensor_comp_apply,
    show W.mkQ ∘ₗ W.subtype = 0 from LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero W).2 x.2,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Translation commutes with a map of the functions on the base. -/
theorem isEquivariant_map (κ : K →ₐ[k] K') : (cofree k H K).IsEquivariant (cofree k H K')
    (Algebra.TensorProduct.map κ (AlgHom.id k H)).toLinearMap := by
  let φ := Algebra.TensorProduct.map κ (AlgHom.id k H)
  let J : (K ⊗[k] H) ⊗[k] H →ₐ[k] (K' ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.map φ (AlgHom.id k H)
  have hJ : ∀ w : H ⊗[k] H, J (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
      (AlgHom.id k H) w) =
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [J, φ]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine TensorProduct.ext' fun x h => ?_
  show J ((cofree k H K).coact (x ⊗ₜ h)) = (cofree k H K').coact (κ x ⊗ₜ h)
  rw [← mul_one x, ← one_mul h, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul κ, map_one κ,
    ← Algebra.TensorProduct.tmul_mul_tmul, (isAlgebraCoaction_cofree k H K).coact_mul,
    (isAlgebraCoaction_cofree k H K').coact_mul, map_mul J, cofree_coact_tmul_one,
    cofree_coact_tmul_one, cofree_coact_one_tmul, cofree_coact_one_tmul, hJ]
  simp [J, φ]

variable (L : SectionSystem k H K') (κ : K →ₐ[k] K') {S : Type*} [CommRing S] [Algebra k S]
  [Algebra S K] [IsScalarTower k S K]

/-- The functions with entries in `K` that belong to the system. -/
def SectionSystem.order (hS : ∀ s : S, κ (algebraMap S K s) ⊗ₜ 1 ∈ L.functions) :
    Subalgebra S (K ⊗[k] H) where
  toSubsemiring := (L.functions.comap (Algebra.TensorProduct.map κ (AlgHom.id k H))).toSubsemiring
  algebraMap_mem' s := by
    show Algebra.TensorProduct.map κ (AlgHom.id k H) (algebraMap S (K ⊗[k] H) s) ∈ L.functions
    rw [Algebra.TensorProduct.algebraMap_apply]
    simpa using hS s

variable {L κ} {hS : ∀ s : S, κ (algebraMap S K s) ⊗ₜ 1 ∈ L.functions}

theorem SectionSystem.mem_order {z : K ⊗[k] H} : z ∈ L.order κ hS ↔
    Algebra.TensorProduct.map κ (AlgHom.id k H) z ∈ L.functions :=
  Iff.rfl

variable {n m : ℕ} {c : Fin n → Fin n → H}

/-- **Orders from rows**: a stable subalgebra that meets `K` in `S` is a torsor order as soon as it
has the coordinates of rows that resolve the identity. -/
theorem isTorsorOrder_of_rows {T : Subalgebra S (K ⊗[k] H)}
    (hT : (cofree k H K).IsStable (Subalgebra.toSubmodule (T.restrictScalars k)))
    (hK : ∀ x : K, x ⊗ₜ 1 ∈ T → x ∈ (algebraMap S K).range) (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {v φ : Fin m → Fin n → K} (hv : ∀ a i, colCoord k c (v a) i ∈ T)
    (hφ : ∀ a j, rowCoord k c (φ a) j ∈ T) (hres : ∑ a, vecMulVec (v a) (φ a) = 1) :
    IsTorsorOrder T := by
  refine ⟨hT, hK, fun h => ?_⟩
  have hh : h ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) :=
    hgen ▸ Algebra.mem_top
  suffices H' : h ∈ (orderShear T).range.comap Algebra.TensorProduct.includeRight from H'
  refine (Algebra.adjoin_le ?_) hh
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨∑ a, (⟨_, hv a i⟩ : T.restrictScalars k) ⊗ₜ ⟨_, hφ a j⟩, ?_⟩
  show orderShear T _ = 1 ⊗ₜ c i j
  simp only [map_sum, orderShear_tmul, cofree_coact_rowCoord hc, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm]
  simp only [← sum_tmul, sum_colCoord_mul_rowCoord hc hres, ite_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **The functions with entries in `K` form a torsor order** as soon as rows of a representation
whose entries generate the functions of the group resolve the identity. -/
theorem SectionSystem.isTorsorOrder_order
    (hK : ∀ x : K, κ x ⊗ₜ 1 ∈ L.functions → x ∈ (algebraMap S K).range)
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {v φ : Fin m → Fin n → K} (hv : ∀ a i, colCoord k c (v a) i ∈ L.order κ hS)
    (hφ : ∀ a j, rowCoord k c (φ a) j ∈ L.order κ hS) (hres : ∑ a, vecMulVec (v a) (φ a) = 1) :
    IsTorsorOrder (L.order κ hS) := by
  have e : Subalgebra.toSubmodule ((L.order κ hS).restrictScalars k) =
      (Subalgebra.toSubmodule L.functions).comap
        (Algebra.TensorProduct.map κ (AlgHom.id k H)).toLinearMap := Submodule.ext fun _ => Iff.rfl
  have hT : (cofree k H K).IsStable
      (Subalgebra.toSubmodule ((L.order κ hS).restrictScalars k)) := by
    rw [e]
    exact isStable_comap (C := H) (M := K ⊗[k] H) (N := K' ⊗[k] H) (isEquivariant_map κ)
      L.isStable_functions
  have hx : ∀ x : K, x ⊗ₜ 1 ∈ L.order κ hS → x ∈ (algebraMap S K).range := fun x hx => by
    have h : Algebra.TensorProduct.map κ (AlgHom.id k H) (x ⊗ₜ 1) = κ x ⊗ₜ 1 :=
      Algebra.TensorProduct.map_tmul ..
    have h' : κ x ⊗ₜ 1 ∈ L.functions := h ▸ hx
    exact hK x h'
  exact isTorsorOrder_of_rows hT hx hc hgen hv hφ hres

end SatakeTheory.CoarseFunctor
