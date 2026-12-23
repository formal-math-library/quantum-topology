import Canon.Lemmas.LanglandsStatement.Whittaker.UnramifiedPoint
import Canon.Lemmas.SatakeTheory.VacuumChart.ConstantFunctions
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart
import Canon.Lemmas.Unicity.Density

/-!
# Charts that meet few points of a class

Let a chart of a prestack be unramified at the points of a class over an algebraically closed field
of characteristic zero. Then it meets this class in few points, and an open part of the chart around
one of its points meets the class in no other point.

## Main results

* `DerivedGeometry.ClassicalPrestack.finiteDimensional_range_of_isUnramifiedAt`
* `DerivedGeometry.ClassicalPrestack.exists_slice`: the open parts.
* `DerivedGeometry.ClassicalPrestack.subsingleton_of_isEmpty_iso`: points of different classes have
  no common values.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

section Range

variable {w b d : X.obj}
  (hb : Function.Bijective (algebraMap k (X.p.obj b))) (hw : ∀ f : w ⟶ b, IsUnramifiedAt f)
  (m : b ⟶ d) (n : w ⟶ d)

include hb hw m

/-- A tangent vector of the points over a chart and a class where the chart is unramified does not
move the point of the chart. -/
private theorem snd_eq_zero_of_isUnramifiedAt (τ : X.p.obj d →ₐ[k] DualNumber k) (a : X.p.obj w) :
    (τ ((X.p.map n).hom a)).snd = 0 := by
  obtain ⟨t, g, e, hg⟩ := X.exists_lift_iso d (S := .of k (DualNumber k)) (CommAlgCat.ofHom τ)
  have he (x) : e.inv.hom (e.hom.hom x) = x := congrArg (fun h ↦ h.hom x) e.hom_inv_id
  obtain ⟨r, hr, hmr⟩ := X.exists_factor (m ≫ g) (𝟙 b)
    (e.inv ≫ CommAlgCat.ofHom ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k k))) (by
      ext x
      obtain ⟨c, rfl⟩ := hb.2 x
      exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm)
  have hr' {x} (hx : (X.p.map r).hom x = 0) : (e.inv.hom x).fst = 0 := by
    rw [hr] at hx
    exact hb.1 (hx.trans (map_zero _).symm)
  have h := hw (n ≫ g ≫ r) (m ≫ g) r hmr (fun x y hx hy ↦
    (CommAlgCat.algEquivOfIso e).symm.injective (by
      change e.inv.hom (x * y) = e.inv.hom 0
      rw [map_mul, map_zero]
      ext <;> simp [hr' hx, hr' hy])) (n ≫ g) (Category.assoc _ _ _)
  obtain ⟨c, hc⟩ := hb.2 ((X.p.map (n ≫ g ≫ r)).hom a)
  have h' := congrArg (fun h ↦ (e.inv.hom (h.hom a)).snd) h
  rw [Functor.map_comp, Functor.map_comp _ (n ≫ g ≫ r), hg] at h'
  refine (congrArg TrivSqZeroExt.snd (he _)).symm.trans (h'.trans ?_)
  change (e.inv.hom ((X.p.map (m ≫ g)).hom ((X.p.map (n ≫ g ≫ r)).hom a))).snd = 0
  rw [← hc, AlgHom.commutes, AlgHom.commutes]
  exact TrivSqZeroExt.snd_inl _ _

variable [IsAlgClosed k] [CharZero k]

/-- **Few points of a smooth chart lie in a class where it is unramified.** -/
theorem finiteDimensional_range_of_isUnramifiedAt [Algebra.Smooth k (X.p.obj d)] :
    FiniteDimensional k (X.p.map n).hom.range := by
  have : IsReduced (X.p.obj d) := Algebra.Smooth.isReduced_of_field k
  refine Algebra.finiteDimensional_range_of_derivation_eq_zero _ fun a ↦
    (Module.forall_dual_apply_eq_zero_iff (X.p.obj d) _).1 fun ℓ ↦ by_contra fun h ↦ ?_
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) h
  let τ : X.p.obj d →ₐ[k] DualNumber k :=
    { toFun := fun x ↦ .inl (ψ x) + .inr (ψ (ℓ (KaehlerDifferential.D k _ x)))
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      commutes' := fun c ↦ by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] }
  exact hψ (by simpa [τ] using snd_eq_zero_of_isUnramifiedAt hb hw m n τ a)

end Range

/-- A function that is one at a point and kills the functions that vanish there, on a reduced space
with finitely many values. -/
private theorem exists_mem_forall_mul_eq_zero {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [IsReduced B] (φ : A →ₐ[k] B) [FiniteDimensional k φ.range] (P : Ideal A) :
    ∃ p ∈ P, ∀ r ∈ P, φ ((1 - p) * r) = 0 := by
  have : IsArtinianRing φ.range := .of_finite k _
  have : IsReduced φ.range := isReduced_of_injective φ.range.val Subtype.val_injective
  have : IsSemisimpleRing φ.range := IsArtinianRing.isSemisimpleRing_of_isReduced _
  obtain ⟨e, he, hP⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (P.map φ.rangeRestrict)
  obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ.rangeRestrict
    φ.rangeRestrict_surjective).1 (hP ▸ Ideal.mem_span_singleton_self e)
  refine ⟨p, hp, fun r hr => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hP ▸ Ideal.mem_map_of_mem φ.rangeRestrict hr)
  have h : φ.rangeRestrict ((1 - p) * r) = 0 := by
    rw [map_mul, map_sub, map_one, ← hc]
    linear_combination -c * he.eq
  exact congrArg Subtype.val h

variable [IsAlgClosed k]

/-- Points of different classes have no common values. -/
theorem subsingleton_of_isEmpty_iso {b b' d : X.obj}
    (hb : Function.Bijective (algebraMap k (X.p.obj b)))
    (hb' : Function.Bijective (algebraMap k (X.p.obj b'))) (h : IsEmpty (b ≅ b'))
    [Algebra.FiniteType k (X.p.obj d)] (m : b ⟶ d) (m' : b' ⟶ d) : Subsingleton (X.p.obj d) := by
  by_contra! hd
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (X.p.obj d)
  obtain ⟨ψ, -⟩ := Unicity.exists_algHom_ker_eq (k := k) M
  obtain ⟨t, f, e, -⟩ := X.exists_lift_iso d (S := .of k k) (CommAlgCat.ofHom ψ)
  have ht : Function.Bijective (algebraMap k (X.p.obj t)) :=
    (congrArg Function.Bijective (funext (CommAlgCat.algEquivOfIso e).commutes)).mp
      (CommAlgCat.algEquivOfIso e).bijective
  have key {a : X.obj} (ha : Function.Bijective (algebraMap k (X.p.obj a))) (g : a ⟶ t) :
      IsIso g := by
    have := X.isStronglyCocartesian g
    have : IsIso (X.p.map g) := (ConcreteCategory.isIso_iff_bijective _).2
      ((Function.Bijective.of_comp_iff _ ha).1
        ((congrArg Function.Bijective (funext (X.p.map g).hom.commutes)).mpr ht))
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map g) g
  have := key hb (m ≫ f)
  have := key hb' (m' ≫ f)
  exact h.false (asIso (m ≫ f) ≪≫ (asIso (m' ≫ f)).symm)

variable [CharZero k]

/-- **Charts that meet given classes in one point only.** -/
theorem exists_slice {b : X.obj} {n : ℕ} (S : AffineSpaceChart X b n) (hS : ∀ i, S.weight i = 0)
    (hlift : ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : S.point ⟶ d),
      (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : S.point ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {ι : Type*} [Finite ι] {b' : ι → X.obj} (T : ∀ i, AffineSpaceChart X (b' i) n)
    (hT : ∀ i j, (T i).weight j = 0) (h : ∀ i, IsUnramifiedAt (T i).slice) :
    ∃ S' : AffineSpaceChart X b n, (∀ i, S'.weight i = 0) ∧
      ∀ i {y : X.obj} (_ : b' i ⟶ y) (v : S'.point ⟶ y) (r : X.p.obj S'.point),
        (X.p.map S'.slice).hom r = 0 → (X.p.map v).hom r = 0 := by
  cases nonempty_fintype ι
  have hb (i) : Function.Bijective (algebraMap k (X.p.obj (b' i))) := by
    have : IsEmpty {j // 0 < (T i).weight j} := ⟨fun j => (hT i j).not_gt j.2⟩
    refine (congrArg Function.Bijective (funext fun c => MvPolynomial.aeval_C _ c)).mp
      ((T i).bijective_aeval.comp (MvPolynomial.isEmptyRingEquiv k _).symm.bijective)
  let e (i) : k ≃ₐ[k] X.p.obj (b' i) := .ofBijective (Algebra.ofId k _) (hb i)
  choose d m l hm hd using fun i => hlift (b' i)
  have key (i) : ∃ p, (X.p.map S.slice).hom p = 0 ∧ ∀ r, (X.p.map S.slice).hom r = 0 →
      (X.p.map (l i)).hom ((1 - p) * r) = 0 := by
    let _ := (X.p.map (m i)).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj (b' i)) (X.p.obj (d i)) :=
      .of_algebraMap_eq fun c => ((X.p.map (m i)).hom.commutes c).symm
    have : Algebra.Smooth (X.p.obj (b' i)) (X.p.obj (d i)) := hm i
    have : Algebra.Smooth k (X.p.obj (b' i)) := .of_equiv (e i)
    have : Algebra.Smooth k (X.p.obj (d i)) := .comp k (X.p.obj (b' i)) _
    have := finiteDimensional_range_of_isUnramifiedAt (hb i) (fun f =>
      IsUnramifiedAt.of_coordinates S.coordinates (T i).coordinates S.hasInfinitesimalLifting
        ((e i).symm.toMulEquiv.isField (Field.toIsField k)) (h i) f) (m i) (l i)
    have : IsReduced (X.p.obj (d i)) := Algebra.Smooth.isReduced_of_field k
    exact exists_mem_forall_mul_eq_zero (X.p.map (l i)).hom (RingHom.ker (X.p.map S.slice).hom)
  choose p hp hp' using key
  obtain ⟨S', q, _, hw, hq, hu, hc, -⟩ := AffineSpaceChart.exists_of_away S.smooth S.coordinates
    S.slice S.ker_slice S.bijective_aeval (f := ∏ i, (1 - p i)) (by simp [map_prod, hp])
    fun _ m e hm => S.hasInfinitesimalLifting.away m _ e hm
  refine ⟨S', fun i => hw ▸ hS i, fun i y f v r hr => ?_⟩
  obtain ⟨t, ⟨-, ht⟩, -⟩ := hd i f (q ≫ v)
  suffices h : RingHom.ker (X.p.map S'.slice).hom ≤ RingHom.ker (X.p.map v).hom from h hr
  rw [S'.ker_slice, Ideal.span_le]
  rintro _ ⟨j, -, rfl⟩
  have h1 (r) : (X.p.map v).hom ((X.p.map q).hom r) = (X.p.map t).hom ((X.p.map (l i)).hom r) := by
    simpa using congrArg (fun f => (X.p.map f).hom r) ht.symm
  have h2 : (X.p.map S.slice).hom (S.coordinates.coord j) = 0 :=
    S.ker_slice.ge (Ideal.subset_span ⟨j, (hS j).le, rfl⟩)
  obtain ⟨s, hs⟩ := Finset.dvd_prod_of_mem (fun i => 1 - p i) (Finset.mem_univ i)
  refine (hu.map (X.p.map v).hom).mul_right_eq_zero.1 ?_
  rw [← hc, ← map_mul, ← map_mul, h1, hs, mul_right_comm, map_mul, hp' i _ h2, zero_mul, map_zero]

end DerivedGeometry.ClassicalPrestack

end
