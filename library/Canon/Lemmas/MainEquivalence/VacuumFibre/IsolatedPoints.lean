import Canon.Lemmas.MainEquivalence.Covectors.Functionals
import Canon.Lemmas.MainEquivalence.VacuumFibre.ConstantMaps
import Canon.Lemmas.RingTheory.SmoothReduced

/-!
# Points that are isolated in their isomorphism class

Let `w` be a chart of a prestack in groupoids whose covectors at a point `x` over the ground field,
and at the isomorphic ones, are all covectors of the prestack: its tangent vectors there are first
order deformations of `x`.  Then only finitely many points of `w` are isomorphic to `x`.  So each
point `y` of `w` has a neighbourhood in which at most `y` is isomorphic to `x`.

## Main results

* `MainEquivalence.exists_chart_factor`: the neighbourhood.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : ClassicalPrestack k} {w x v y : X.obj}

omit [IsAlgClosed k] in
/-- A point with values in the ground field. -/
theorem exists_isClosedPoint (q : X.p.obj v →ₐ[k] k) : ∃ (y : X.obj) (i : v ⟶ y),
    Function.Bijective (algebraMap k (X.p.obj y)) ∧
      ∀ a, (X.p.map i).hom a = algebraMap k (X.p.obj y) (q a) := by
  obtain ⟨y, i, e, hi⟩ := X.exists_lift_iso v (S := .of k k) (CommAlgCat.ofHom q)
  have he (c : k) : e.hom.hom c = algebraMap k (X.p.obj y) c := e.hom.hom.commutes c
  refine ⟨y, i, ?_, fun a ↦ ?_⟩
  · rw [← funext he]
    exact (CommAlgCat.algEquivOfIso e).bijective
  · rw [hi, ← he]
    rfl

/-- The functions of the chart have derivative zero along the isomorphisms with `x`. -/
theorem derivation_map_eq_zero (m : w ⟶ v) (n : x ⟶ v) [Algebra.FiniteType k (X.p.obj v)]
    [IsReduced (X.p.obj v)] (hx : Function.Surjective (algebraMap k (X.p.obj x)))
    (h : ∀ ⦃y : X.obj⦄ (g : w ⟶ y), Nonempty (x ⟶ y) →
      Function.Bijective (algebraMap k (X.p.obj y)) → ∀ φ, ∃ ξ : Covector y, ξ.toFun g = φ)
    (D : Derivation k (X.p.obj v) (X.p.obj v)) (r : X.p.obj w) : D ((X.p.map m).hom r) = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := exists_algHom_ne_zero (k := k) (mt IsNilpotent.eq_zero hne)
  obtain ⟨y, i, hy, hi⟩ := exists_isClosedPoint (X := X) q
  let E : tangentVectors (X.p.map i).hom :=
    ⟨(X.p.map i).hom.toLinearMap ∘ₗ (D : X.p.obj v →ₗ[k] X.p.obj v), fun a b ↦ by simp⟩
  have hE : tangentMap n i rfl E = 0 := Subtype.ext <| LinearMap.ext fun a ↦ by
    obtain ⟨c, rfl⟩ := hx a
    simp [E]
  let φ : tangentVectors (X.p.map (m ≫ i)).hom →ₗ[X.p.obj y] X.p.obj y :=
    { toFun := fun F ↦ F.1 r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨ξ, hξ⟩ := h (m ≫ i) ⟨n ≫ i⟩ hy φ
  refine hq (hy.1 ?_)
  rw [map_zero, ← hi]
  refine Eq.trans (b := φ (tangentMap m i rfl E)) rfl ?_
  rw [← hξ, ξ.toFun_tangentMap, ← ξ.toFun_tangentMap n i rfl, hE, map_zero]

omit [IsAlgClosed k] in
/-- A function that separates a point from finitely many others. -/
theorem exists_apply_eq_one {R : Type*} [CommRing R] [Algebra k R] (q₀ : R →ₐ[k] k)
    {S : Set (R →ₐ[k] k)} (hS : S.Finite) : ∃ f, q₀ f = 1 ∧ ∀ q ∈ S, q ≠ q₀ → q f = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, map_one _, fun _ h ↦ h.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    by_cases ha : a = q₀
    · refine ⟨f, hf, fun q hq hne ↦ h q (hq.resolve_left ?_) hne⟩
      exact fun h ↦ hne (h.trans ha)
    obtain ⟨r, hr⟩ : ∃ r, q₀ r - a r ≠ 0 := by
      by_contra! h0
      exact ha (AlgHom.ext fun r ↦ (sub_eq_zero.1 (h0 r)).symm)
    refine ⟨f * ((q₀ r - a r)⁻¹ • (r - algebraMap k R (a r))), ?_, fun q hq hne ↦ ?_⟩
    · rw [map_mul, hf, one_mul, map_smul, map_sub, q₀.commutes]
      exact inv_mul_cancel₀ hr
    · rw [map_mul]
      obtain rfl | hq := hq
      · rw [map_smul, map_sub, q.commutes]
        simp
      · rw [h q hq hne, zero_mul]

omit [IsAlgClosed k] in
/-- The value of functions at a point with values in the ground field. -/
theorem exists_forall_map_eq (g : w ⟶ y) (hy : Function.Bijective (algebraMap k (X.p.obj y))) :
    ∃ q : X.p.obj w →ₐ[k] k, ∀ r, (X.p.map g).hom r = algebraMap k (X.p.obj y) (q r) :=
  let u : k ≃ₐ[k] X.p.obj y := .ofBijective (Algebra.ofId k (X.p.obj y)) hy
  ⟨u.symm.toAlgHom.comp (X.p.map g).hom, fun _ ↦ (u.apply_symm_apply _).symm⟩

variable [CharZero k]

/-- **A neighbourhood in which at most `y` is isomorphic to `x`**: let all functionals on the
tangent vectors of a chart `w` at the points isomorphic to `x` be covectors of the prestack.  Near
each point `y` the map from the chart to a point to which `x` maps factors through `y`. -/
theorem exists_chart_factor (m : w ⟶ v) (n : x ⟶ v)
    (hv : ∀ {z : X.obj} (f : w ⟶ z) (g : x ⟶ z), ∃ t : v ⟶ z, m ≫ t = f ∧ n ≫ t = g)
    [Algebra.Smooth k (X.p.obj v)] (hx : Function.Surjective (algebraMap k (X.p.obj x)))
    (h : ∀ ⦃y : X.obj⦄ (g : w ⟶ y), Nonempty (x ⟶ y) →
      Function.Bijective (algebraMap k (X.p.obj y)) → ∀ φ, ∃ ξ : Covector y, ξ.toFun g = φ)
    (g : w ⟶ y) (hy : Function.Bijective (algebraMap k (X.p.obj y))) :
    ∃ (f : X.p.obj w) (w' : X.obj) (j : w ⟶ w')
      (e : CommAlgCat.of k (Localization.Away f) ≅ X.p.obj w') (g' : w' ⟶ y),
      X.p.map j = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away f)) ≫
        e.hom ∧ j ≫ g' = g ∧
      ∀ ⦃v' : X.obj⦄ (a : w' ⟶ v') (_ : x ⟶ v'), Algebra.FiniteType k (X.p.obj v') →
        _root_.IsReduced (X.p.obj v') → ∃ t : y ⟶ v', g' ≫ t = a := by
  have : _root_.IsReduced (X.p.obj v) := Algebra.Smooth.isReduced_of_field k
  have hS := finite_range_comp (φ := (X.p.map m).hom) (derivation_map_eq_zero m n hx h)
  obtain ⟨q₀, hq₀⟩ := exists_forall_map_eq g hy
  obtain ⟨f, hf, hfS⟩ := exists_apply_eq_one q₀ hS
  obtain ⟨w', j, e, hj⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away f)))
  have hj' (r : X.p.obj w) : (X.p.map j).hom r = e.hom.hom (algebraMap _ _ r) := by
    rw [hj]
    rfl
  obtain ⟨g', -, hg⟩ := X.exists_factor j g (e.inv ≫ CommAlgCat.ofHom
    (IsLocalization.Away.liftAlgHom (f := (X.p.map g).hom) f (by simp [hq₀, hf]))) (by
      rw [hj, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      exact (IsLocalization.lift_eq _ r).symm)
  obtain ⟨q₁, hq₁⟩ := exists_forall_map_eq g' hy
  have hq (r : X.p.obj w) : q₁ ((X.p.map j).hom r) = q₀ r := hy.1 <| by
    rw [← hq₁, ← hq₀, ← hg, X.p.map_comp]
    rfl
  refine ⟨f, w', j, e, g', hj, hg, fun v' a b _ _ ↦ ?_⟩
  have key (r : X.p.obj w') : (X.p.map a).hom r = algebraMap k _ (q₁ r) := by
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨q, hq'⟩ := exists_algHom_ne_zero (k := k) (mt IsNilpotent.eq_zero hne)
    refine hq' ?_
    rw [map_sub, q.commutes, sub_eq_zero]
    obtain ⟨z, i, hz, hi⟩ := exists_isClosedPoint (X := X) q
    obtain ⟨s, hms, -⟩ := hv (j ≫ a ≫ i) (b ≫ i)
    obtain ⟨q₂, hq₂⟩ := exists_forall_map_eq s hz
    have h1 : (q.comp (X.p.map a).hom).comp (X.p.map j).hom = q₀ := by
      by_contra hne
      have h2 := hfS _ ⟨q₂, AlgHom.ext fun r ↦ hz.1 ?_⟩ hne
      · have h3 : IsUnit ((X.p.map j).hom f) := by
          rw [hj']
          exact (IsLocalization.Away.algebraMap_isUnit f).map e.hom.hom
        exact ((h3.map (X.p.map a).hom).map q).ne_zero h2
      · refine (hq₂ _).symm.trans (Eq.trans ?_ (hi _))
        exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((X.p.map_comp m s).symm.trans
          ((congrArg X.p.map hms).trans
            ((X.p.map_comp _ _).trans (congrArg _ (X.p.map_comp _ _)))))) r
    have h4 : (q.comp (X.p.map a).hom).comp e.hom.hom = q₁.comp e.hom.hom :=
      IsLocalization.algHom_ext (Submonoid.powers f) <| AlgHom.ext fun r ↦ by
        refine Eq.trans ?_ ((AlgHom.congr_fun h1 r).trans ((hq r).symm.trans ?_))
        · exact congrArg (fun b ↦ q ((X.p.map a).hom b)) (hj' r).symm
        · exact congrArg q₁ (hj' r)
    obtain ⟨r, rfl⟩ := (CommAlgCat.algEquivOfIso e).surjective r
    exact AlgHom.congr_fun h4 r
  let u : k ≃ₐ[k] X.p.obj y := .ofBijective (Algebra.ofId k (X.p.obj y)) hy
  obtain ⟨t, -, ht⟩ := X.exists_factor g' a
    (CommAlgCat.ofHom ((Algebra.ofId k (X.p.obj v')).comp u.symm.toAlgHom)) (by
      ext r
      exact (key r).trans (congrArg (algebraMap k _) (u.symm_apply_eq.2 (hq₁ r)).symm))
  exact ⟨t, ht⟩

end MainEquivalence
