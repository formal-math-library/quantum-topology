import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Slices

/-!
# Points with smooth coproducts

Let a map of prestacks in groupoids have a universal point over a point of its target.  If the
latter has smooth coproducts, so has the universal point.  A closed part of a point with smooth
coproducts has them, too, if it lifts along square-zero thickenings.

## Main results

* `SatakeTheory.Transforms.HasCoproductAt.of_isUniversalArrowTo`: universal points.
* `SatakeTheory.Transforms.HasCoproductAt.of_surjective`,
  `SatakeTheory.Transforms.HasCoproductAt.smooth_of_surjective`: closed parts.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {P X : ClassicalPrestack k}

/-- **Coproducts with universal points** are coproducts in the target. -/
theorem HasCoproductAt.of_isUniversalArrowTo {Q : MorphismProperty (CommAlgCat.{u} k)}
    [Q.RespectsIso] {q : P.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hq : SSet.leftFibrations (pointsMap q)) {x : X.obj} {w : P.obj} {m : x ⟶ q.obj w}
    (hm : q.toFunctor.IsUniversalArrowTo m) {z : P.obj} (h : HasCoproductAt Q (q.obj z) x) :
    HasCoproductAt Q z w := by
  obtain ⟨d, i, n, hi, hu⟩ := h
  obtain ⟨d, i', hi'⟩ := LanglandsTheory.exists_isHomLift_of_leftFibrations hq z i
  obtain rfl := IsHomLift.codomain_eq q.toFunctor i i'
  obtain rfl : q.map i' = i := (IsHomLift.fac' q.toFunctor i i').trans
    ((Category.id_comp _).trans (Category.comp_id i))
  obtain ⟨n, rfl⟩ := (hm d).2 n
  refine ⟨d, i', n, ?_, fun {y} f g => ?_⟩
  · rw [map_map_eq, Q.cancel_left_of_respectsIso, Q.cancel_right_of_respectsIso] at hi
    exact hi
  · obtain ⟨t, ⟨ht, ht'⟩, ht₀⟩ := hu (q.map f) (m ≫ q.map g)
    obtain ⟨s, hs, rfl⟩ := exists_factor_of_map q i' f t ht
    refine ⟨s, ⟨hs, (hm y).1 ((congrArg (m ≫ ·) (q.map_comp n s)).trans
      ((Category.assoc _ _ _).symm.trans ht'))⟩, fun s' hs' => ?_⟩
    have h : q.map s' = q.map s := ht₀ _ ⟨by rw [← q.map_comp, hs'.1], by
      rw [Category.assoc, ← q.map_comp, hs'.2]⟩
    have h' := congrArg X.p.map h
    rw [map_map_eq, map_map_eq] at h'
    exact P.hom_ext_of_factor i' ((cancel_mono _).1 ((cancel_epi _).1 h')) (hs'.1.trans hs.symm)

/-- Morphisms of points over surjections are epimorphisms. -/
theorem epi_of_surjective {a b : P.obj} {j : a ⟶ b} (hj : Function.Surjective (P.p.map j).hom) :
    Epi j where
  left_cancellation f g h := P.hom_ext_of_factor j (CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hj x
    have h' := congrArg (fun f => (P.p.map f).hom y) h
    simpa using h')) h

/-- Morphisms out of the source of one over a surjection factor if their maps of algebras do. -/
theorem exists_factor_of_surjective {a b c : P.obj} {j : a ⟶ b}
    (hj : Function.Surjective (P.p.map j).hom) (n : a ⟶ c)
    (h : RingHom.ker (P.p.map j).hom ≤ RingHom.ker (P.p.map n).hom) : ∃ t : b ⟶ c, j ≫ t = n := by
  obtain ⟨t, -, ht⟩ := P.exists_factor j n (CommAlgCat.ofHom (AlgHom.liftOfSurjective _ hj _ h))
    (CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp _ hj _ h).symm)
  exact ⟨t, ht⟩

variable {w s : P.obj} {j : w ⟶ s} (hj : Function.Surjective (P.p.map j).hom)
  (hs : P.HasInfinitesimalLifting s)

include hj hs

/-- **Closed parts that lift** have smooth coproducts. -/
theorem HasCoproductAt.of_surjective [Algebra.FiniteType k (P.p.obj w)] {z : P.obj}
    (h : HasCoproductAt (smoothMaps k) z w) : HasCoproductAt (smoothMaps k) z s := by
  obtain ⟨c, m, n, hm, hu⟩ := h
  have := epi_of_surjective hj
  have : IsNoetherianRing (P.p.obj w) := Algebra.FiniteType.isNoetherianRing k _
  let J := (RingHom.ker (P.p.map j).hom).map (P.p.map n).hom
  have hJ : J.FG := ((isNoetherianRing_iff_ideal_fg _).1 this _).map _
  obtain ⟨c', r, e, hr⟩ := P.exists_lift_iso c (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))
  have hr' : Function.Surjective (P.p.map r).hom := by
    rw [hr]
    exact (CommAlgCat.algEquivOfIso e).surjective.comp Ideal.Quotient.mk_surjective
  have := epi_of_surjective hr'
  have hr'' : RingHom.ker (P.p.map r).hom = J := by
    refine Ideal.ext fun x => ?_
    rw [hr]
    exact (map_eq_zero_iff _ (CommAlgCat.algEquivOfIso e).injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨n', hn'⟩ := exists_factor_of_surjective hj (n ≫ r) fun x hx => by
    rw [P.p.map_comp]
    exact hr''.ge (Ideal.mem_map_of_mem _ hx)
  have hu' {y : P.obj} (f : z ⟶ y) (g : s ⟶ y) :
      ∃! t : c' ⟶ y, (m ≫ r) ≫ t = f ∧ n' ≫ t = g := by
    obtain ⟨t, ⟨ht, ht'⟩, ht₀⟩ := hu f (j ≫ g)
    obtain ⟨t, rfl⟩ := exists_factor_of_surjective hr' t (hr''.trans_le
      (Ideal.map_le_iff_le_comap.2 fun x hx => by
        have h := congrArg (fun t => (P.p.map t).hom x) ht'
        simp only [P.p.map_comp] at h
        exact h.trans ((congrArg (P.p.map g).hom hx).trans (map_zero (P.p.map g).hom))))
    refine ⟨t, ⟨(Category.assoc _ _ _).trans ht, ?_⟩, fun t' ht' => ?_⟩
    · rw [← cancel_epi j, reassoc_of% hn', ht']
    · rw [← cancel_epi r]
      exact ht₀ _ ⟨(Category.assoc _ _ _).symm.trans ht'.1, by
        rw [← reassoc_of% hn', ht'.2]⟩
  refine ⟨c', m ≫ r, n', RingHom.smooth_def.2 ⟨?_, ?_⟩, hu'⟩
  · exact P.formallySmooth_of_coproduct hs n' (m ≫ r) fun _ f g => by
      simpa only [and_comm] using hu' g f
  · rw [P.p.map_comp]
    exact (RingHom.Smooth.finitePresentation hm).comp_surjective hr' (hr'' ▸ hJ)

/-- **Closed parts that lift** are smooth. -/
theorem HasCoproductAt.smooth_of_surjective [Algebra.Smooth k (P.p.obj w)]
    (h : HasCoproductAt (smoothMaps k) s w) : Algebra.Smooth k (P.p.obj s) := by
  obtain ⟨c, m, n, -, hu⟩ := h
  obtain ⟨t, ⟨ht, -⟩, -⟩ := hu (𝟙 s) j
  let _ : Algebra (P.p.obj w) (P.p.obj c) := (P.p.map n).hom.toRingHom.toAlgebra
  have : IsScalarTower k (P.p.obj w) (P.p.obj c) :=
    .of_algebraMap_eq fun r => ((P.p.map n).hom.commutes r).symm
  have : Algebra.FormallySmooth (P.p.obj w) (P.p.obj c) :=
    P.formallySmooth_of_coproduct hs m n fun _ f g => hu f g
  have := Algebra.FormallySmooth.comp k (P.p.obj w) (P.p.obj c)
  have : Algebra.FiniteType k (P.p.obj s) := .of_surjective (P.p.map j).hom hj
  refine ⟨.of_comp_surjective fun B _ _ I hI f => ?_,
    Algebra.FinitePresentation.of_finiteType.1 this⟩
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective k (P.p.obj c) I hI
    (f.comp (P.p.map t).hom)
  refine ⟨l.comp (P.p.map m).hom, AlgHom.ext fun x => (AlgHom.congr_fun hl _).trans ?_⟩
  have h := congrArg (fun t => f ((P.p.map t).hom x)) ht
  simpa using h

end SatakeTheory.Transforms
