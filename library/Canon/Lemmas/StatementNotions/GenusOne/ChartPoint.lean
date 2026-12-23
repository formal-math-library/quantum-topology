/-
A common point of a projective scheme and its twist.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartMaps
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A common point of a projective scheme and its twist

An automorphism of the coordinates of a projective scheme over a flat extension of the base extends
to the scheme. At a point over the closed point of the base the functions on one chart have values,
and so have the functions on some chart after the twist.

## Main result

* `StatementNotions.GenusOne.exists_chartPoint`
-/

universe u

open IsLocalRing TensorProduct

namespace StatementNotions.GenusOne

/-- A prime ideal of a base change over the closed point. -/
private theorem exists_isPrime_comap_eq {R C S : Type*} [CommRing R] [IsLocalRing R] [CommRing C]
    [Algebra R C] [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    {P : Ideal C} [P.IsPrime] (hP : P.comap (algebraMap R C) = maximalIdeal R) :
    ∃ Q : Ideal (S ⊗[R] C), Q.IsPrime ∧
      Q.comap (algebraMap S (S ⊗[R] C)) = maximalIdeal S := by
  let : Algebra (ResidueField R) (C ⧸ P) := (Ideal.quotientMap P (algebraMap R C) hP.ge).toAlgebra
  have : IsScalarTower R (ResidueField R) (C ⧸ P) := .of_algebraMap_eq fun r => rfl
  let F := ResidueField S ⊗[ResidueField R] (C ⧸ P)
  have : Nontrivial F :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _
      (algebraMap (ResidueField R) (C ⧸ P)).injective
  let i₁ : ResidueField S →ₐ[ResidueField R] F := Algebra.TensorProduct.includeLeft
  let i₂ : C ⧸ P →ₐ[ResidueField R] F := Algebra.TensorProduct.includeRight
  let g : S ⊗[R] C →ₐ[R] F := Algebra.TensorProduct.lift
    ((i₁.restrictScalars R).comp (IsScalarTower.toAlgHom R S (ResidueField S)))
    ((i₂.restrictScalars R).comp (Ideal.Quotient.mkₐ R P)) fun _ _ => Commute.all _ _
  obtain ⟨m, hm⟩ := Ideal.exists_maximal F
  refine ⟨m.comap g, inferInstance, ?_⟩
  refine ((IsLocalRing.maximalIdeal.isMaximal S).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    fun s hs => ?_).symm
  have h1 : g (s ⊗ₜ 1) = residue S s ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  show g (s ⊗ₜ 1) ∈ m
  rw [h1, (residue_eq_zero_iff s).2 hs, zero_tmul]
  exact m.zero_mem

/-- Flat homomorphisms keep elements that are no zero divisors. -/
private theorem map_mem_nonZeroDivisors {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.Flat) {a : A} (ha : a ∈ nonZeroDivisors A) : f a ∈ nonZeroDivisors B := by
  algebraize [f]
  have h1 : IsSMulRegular B (algebraMap A B a) :=
    .of_flat fun _ _ => (mul_cancel_left_mem_nonZeroDivisors ha).1
  exact mem_nonZeroDivisors_iff_left.2 fun y hy => h1 (hy.trans (mul_zero _).symm)

/-- A flat extension of the base is flat over the functions. -/
private theorem flat_includeRight (R S C : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [CommRing C] [Algebra R C] :
    ((Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C) : C →+* S ⊗[R] C).Flat :=
  .comp (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat C (C ⊗[R] S)))
    (.of_bijective (Algebra.TensorProduct.comm R C S).bijective)

/-- A point of a base change over the closed point, and the values at it. -/
private theorem exists_localization {R L H C S : Type u} [CommRing R] [IsLocalRing R]
    [Field L] [Algebra R L] [CommRing H] [Algebra R H] [Module.Finite R H] [Algebra H L]
    [IsScalarTower R H L] [IsFractionRing H L] [CommRing C] [Algebra R C] [Algebra.FiniteType R C]
    [Algebra C L] [IsScalarTower R C L] (hC : Function.Injective (algebraMap C L)) {i : H →ₐ[R] C}
    (hi : ∀ a, algebraMap C L (i a) = algebraMap H L a) {P : Ideal C} [P.IsPrime]
    (hP : P.comap (algebraMap R C) = maximalIdeal R) [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    [IsLocalRing (S ⊗[R] H)] :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (_ : IsNoetherianRing T)
      (f : S ⊗[R] H →+* T) (β : C →+* T), IsLocalHom f ∧ β.Flat ∧ (∀ a, β (i a) = f (1 ⊗ₜ a)) ∧
        ∀ t ∈ nonZeroDivisors (S ⊗[R] H), f t ∈ nonZeroDivisors T := by
  obtain ⟨Q, hQ, hQS⟩ := exists_isPrime_comap_eq (S := S) hP
  have hN : IsNoetherianRing (S ⊗[R] C) := Algebra.FiniteType.isNoetherianRing S _
  let T := Localization.AtPrime Q
  let F : S ⊗[R] H →ₐ[S] S ⊗[R] C := Algebra.TensorProduct.map (.id S S) i
  let f : S ⊗[R] H →+* T := (algebraMap (S ⊗[R] C) T).comp F
  refine ⟨T, inferInstance, inferInstance, IsLocalization.isNoetherianRing Q.primeCompl T hN, f,
    (algebraMap (S ⊗[R] C) T).comp (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C),
    ((local_hom_TFAE f).out 0 4).2 ?_, ?_, fun a => ?_, fun t ht => ?_⟩
  · have h1 : ((maximalIdeal T).comap f).comap (algebraMap S (S ⊗[R] H)) = maximalIdeal S := by
      refine (Ideal.ext fun s => ?_).trans hQS
      refine Iff.trans ?_ (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q _)
      exact (congrArg (algebraMap (S ⊗[R] C) T · ∈ maximalIdeal T) (F.commutes s)).to_iff
    exact eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := S) _
      (h1 ▸ inferInstance))
  · exact .comp (flat_includeRight R S C)
      (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat T Q.primeCompl))
  · exact congrArg (algebraMap (S ⊗[R] C) T) (Algebra.TensorProduct.map_tmul (.id S S) i 1 a).symm
  · refine IsLocalization.map_nonZeroDivisors_le Q.primeCompl T ⟨F t, ?_, rfl⟩
    have h1 : (Algebra.TensorProduct.map (.id S S) (IsScalarTower.toAlgHom R H L)).Flat :=
      .tensorProductMap (.id S) (RingHom.flat_algebraMap_iff.2
        (IsLocalization.flat L (nonZeroDivisors H)))
    let j : S ⊗[R] C →ₐ[S] S ⊗[R] L :=
      Algebra.TensorProduct.map (.id S S) (IsScalarTower.toAlgHom R C L)
    have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (IsScalarTower.toAlgHom R C L).toLinearMap hC
    have hjF : j (F t) = Algebra.TensorProduct.map (.id S S) (IsScalarTower.toAlgHom R H L) t := by
      refine DFunLike.congr_fun (?_ : j.comp F = _) t
      ext a
      simp [j, F, hi]
    exact mem_nonZeroDivisors_of_injective hj (hjF ▸ map_mem_nonZeroDivisors h1 ht)

/-- **A common point of a projective scheme and its twist**: a point of the scheme over a flat
extension `S` of the base, and the values at it of the functions on two charts, one of them twisted
by an automorphism `κ` of the coordinates. -/
theorem exists_chartPoint {R L H S : Type u} [CommRing R] [IsLocalRing R] [Field L] [Algebra R L]
    [CommRing H] [Algebra R H] [Module.Finite R H] [Algebra H L] [IsScalarTower R H L]
    [IsFractionRing H L] {ι : Type} [Finite ι] {x : ι → L}
    (hx : ∀ l, x l ≠ 0) (hO' : ∀ l, IsIntegrallyClosedIn (chartRing R x l) L) {c : L} (hc : c ≠ 0)
    {h : ι → H} (hh : ∀ l, algebraMap H L (h l) = c * x l) {l₀ : ι}
    {P : Ideal (chartRing R x l₀)} [P.IsPrime]
    (hP : P.comap (algebraMap R (chartRing R x l₀)) = maximalIdeal R)
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] [IsLocalRing (S ⊗[R] H)] {κ : S ⊗[R] H ≃+* S ⊗[R] H} {h' : ι → S ⊗[R] H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range fun l => (1 : S) ⊗ₜ[R] h l))
    (hκh : ∀ l l', κ (1 ⊗ₜ h l) * h' l' = κ (1 ⊗ₜ h l') * h' l) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (_ : IsNoetherianRing T)
      (f : S ⊗[R] H →+* T) (β : chartRing R x l₀ →+* T) (l : ι) (β' : chartRing R x l →+* T),
      IsLocalHom f ∧ β.Flat ∧
      (∀ (y : chartRing R x l₀) (a : H), algebraMap H L a = y → β y = f (1 ⊗ₜ a)) ∧
      ∀ (y : chartRing R x l) (a : H), algebraMap H L a = y → β' y = f (κ (1 ⊗ₜ a)) := by
  have hLH : Function.Injective (algebraMap H L) := IsFractionRing.injective H L
  have : IsDomain H := hLH.isDomain _
  -- the coordinates are functions on the chart
  have hmem (a : H) : algebraMap H L a ∈ chartRing R x l₀ := by
    have h1 : IsIntegral (chartRing R x l₀) (algebraMap H L a) :=
      ((Algebra.IsIntegral.isIntegral (R := R) a).map (IsScalarTower.toAlgHom R H L)).tower_top
    obtain ⟨y, hy⟩ := (hO' l₀).isIntegral_iff.1 h1
    exact hy ▸ y.2
  have hfin : Algebra.FiniteType R (chartRing R x l₀) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  obtain ⟨T, _, _, _, f, β, hf, hβ, hfβ, hfT⟩ := exists_localization (S := S) (L := L)
    (C := chartRing R x l₀) Subtype.val_injective
    (i := (IsScalarTower.toAlgHom R H L).codRestrict _ hmem) (fun _ => rfl) hP
  have h0 (l : ι) : h l ≠ 0 := fun h1 => mul_ne_zero hc (hx l) ((hh l).symm.trans (h1 ▸ map_zero _))
  have hreg {a : H} (ha : a ≠ 0) : (1 ⊗ₜ a : S ⊗[R] H) ∈ nonZeroDivisors (S ⊗[R] H) :=
    map_mem_nonZeroDivisors (flat_includeRight R S H) (mem_nonZeroDivisors_of_ne_zero ha)
  -- the ideal of the coordinates is generated by one of them, also after the twist
  have hg := hfT _ (hreg (h0 l₀))
  set g := f (1 ⊗ₜ h l₀)
  have h1 (j : ι) : ∃ w, w * g = f (h' j) := by
    refine Ideal.mem_span_singleton'.1 ((?_ : Ideal.span _ ≤ (Ideal.span {g}).comap f)
      (hs.le (Ideal.subset_span ⟨j, rfl⟩)))
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_span_singleton'.2
      ⟨β ⟨x j / x l₀, Algebra.subset_adjoin ⟨j, rfl⟩⟩, ?_⟩)
    refine (congrArg (_ * ·) (hfβ (h l₀)).symm).trans (((map_mul β _ _).symm.trans
      (congrArg β (Subtype.ext ?_))).trans (hfβ (h j)))
    show x j / x l₀ * algebraMap H L (h l₀) = algebraMap H L (h j)
    rw [hh, hh, mul_left_comm, div_mul_cancel₀ _ (hx l₀)]
  choose w hw using h1
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (w l) := by
    by_contra! hw'
    have h1 : Ideal.span (Set.range h') ≤ (maximalIdeal T * Ideal.span {g}).comap f :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
        Ideal.mem_mul_span_singleton.2 ⟨w j, hw' j, hw j⟩)
    obtain ⟨m, hm, hmg⟩ := Ideal.mem_mul_span_singleton.1
      (h1 (hs.ge (Ideal.subset_span ⟨l₀, rfl⟩)))
    exact hm (((mul_cancel_right_mem_nonZeroDivisors hg).1 (hmg.trans (one_mul g).symm)) ▸
      isUnit_one)
  obtain ⟨v, hv⟩ := hl
  have hu (j : ι) : ∃ u, f (κ (1 ⊗ₜ h j)) = u * f (κ (1 ⊗ₜ h l)) := by
    have h1 := congrArg f (hκh j l)
    rw [map_mul, map_mul, ← hw, ← hw, ← mul_assoc, ← mul_assoc] at h1
    refine ⟨w j * ↑v⁻¹, ?_⟩
    rw [mul_right_comm, mul_comm (w j), ← (mul_cancel_right_mem_nonZeroDivisors hg).1 h1, ← hv,
      Units.mul_inv_cancel_right]
  obtain ⟨β', hβ'⟩ := exists_ringHom_chartRing (R := R)
    (f.comp ((κ : S ⊗[R] H →+* S ⊗[R] H).comp
      (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H))) hh (hx l)
    (hfT _ (map_mem_nonZeroDivisors (f := (κ : S ⊗[R] H →+* S ⊗[R] H)) (.of_bijective κ.bijective)
      (hreg (h0 l)))) hu
  exact ⟨T, inferInstance, inferInstance, inferInstance, f, β, l, β', hf, hβ,
    fun y a hy => (congrArg β (Subtype.ext hy.symm)).trans (hfβ a), hβ'⟩

end StatementNotions.GenusOne
