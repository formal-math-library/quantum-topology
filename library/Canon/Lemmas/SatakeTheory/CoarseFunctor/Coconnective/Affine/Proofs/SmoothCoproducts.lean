import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Stack
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbePointsDescend

/-!
# Smooth coproducts with charts of the gerbe over the stack of bundles

A chart of the gerbe of square roots over the stack of bundles is a smooth point that lifts along
square-zero thickenings.  Every bundle descends to an algebra of finite type, so such a point has a
coproduct with each point of the gerbe, also over large algebras, which is smooth over that point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_smooth_coproduct_of_lifting`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Pushouts

variable {k : Type u} [CommRing k]

/-- Smooth maps of algebras are stable under pushout. -/
theorem smooth_of_isPushout {A B O P : CommAlgCat.{u} k} {ξ : A ⟶ B} {φ : A ⟶ O} {f : B ⟶ P}
    {i : O ⟶ P} (hP : IsPushout ξ φ f i) (he : φ.hom.toRingHom.Smooth) :
    f.hom.toRingHom.Smooth := by
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  have sq := (hP.op.map (algSpec (CommRingCat.of k))).map (Over.forget _)
  have h : Smooth ((algSpec (CommRingCat.of k)).map φ.op).left :=
    HasRingHomProperty.Spec_iff.2 he
  exact HasRingHomProperty.Spec_iff.1 (MorphismProperty.of_isPullback (P := @Smooth) sq h)

variable {V : ClassicalPrestack k}

/-- Smooth coproducts with a point are kept by maps of the other point. -/
theorem exists_smooth_coproduct_of_hom {t q q' c : V.obj} (f : q ⟶ q') {m : q ⟶ c} {n : t ⟶ c}
    (hm : (V.p.map m).hom.toRingHom.Smooth)
    (h : ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g) :
    ∃ (c' : V.obj) (m' : q' ⟶ c') (n' : t ⟶ c'), (V.p.map m').hom.toRingHom.Smooth ∧
      ∀ {y : V.obj} (f : q' ⟶ y) (g : t ⟶ y), ∃! s : c' ⟶ y, m' ≫ s = f ∧ n' ≫ s = g := by
  have hP := IsPushout.of_hasPushout (V.p.map f) (V.p.map m)
  obtain ⟨c', m', e, hm'⟩ := V.exists_lift_iso q' (pushout.inl (V.p.map f) (V.p.map m))
  obtain ⟨χ, hχ, hχ'⟩ := V.exists_factor m (f ≫ m') (pushout.inr (V.p.map f) (V.p.map m) ≫ e.hom)
    (by rw [V.p.map_comp, hm', ← reassoc_of% hP.w])
  refine ⟨c', m', n ≫ χ, ?_, fun {y} u g => ?_⟩
  · rw [hm']
    exact (smooth_of_isPushout hP hm).comp
      (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  · obtain ⟨s, ⟨hs, hs'⟩, hs₀⟩ := h (f ≫ u) g
    have w : V.p.map f ≫ V.p.map u = V.p.map m ≫ V.p.map s := by
      rw [← V.p.map_comp, ← V.p.map_comp, hs]
    obtain ⟨r, hr, hr'⟩ := V.exists_factor m' u (e.inv ≫ hP.desc _ _ w) (by simp [hm'])
    have hχs : χ ≫ r = s := V.hom_ext_of_factor m (by simp [hχ, hr]) (by
      rw [reassoc_of% hχ', hr', hs])
    refine ⟨r, ⟨hr', by rw [Category.assoc, hχs, hs']⟩, fun r' ⟨h₁, h₂⟩ => ?_⟩
    have hχr : χ ≫ r' = s := hs₀ _ ⟨by rw [reassoc_of% hχ', h₁], by rw [← h₂, Category.assoc]⟩
    refine V.hom_ext_of_factor m' ((cancel_epi e.hom).1 (hP.hom_ext ?_ ?_)) (h₁.trans hr'.symm)
    · rw [← reassoc_of% hm', ← reassoc_of% hm', ← V.p.map_comp, ← V.p.map_comp, h₁, hr']
    · rw [← reassoc_of% hχ, ← reassoc_of% hχ, ← V.p.map_comp, ← V.p.map_comp, hχr, hχs]

end Pushouts

/-- A coproduct with a point that lifts along thickenings is smooth over the other point. -/
theorem smooth_of_coproduct {k : Type u} [Field k] {V : ClassicalPrestack k} {t q c : V.obj}
    (ht : V.HasInfinitesimalLifting t) {m : q ⟶ c} {n : t ⟶ c}
    (h : ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
    [Algebra.FiniteType k (V.p.obj q)] [Algebra.FiniteType k (V.p.obj c)] :
    (V.p.map m).hom.toRingHom.Smooth := by
  let _ : Algebra (V.p.obj q) (V.p.obj c) := (V.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (V.p.obj q) (V.p.obj c) :=
    .of_algebraMap_eq fun r => ((V.p.map m).hom.commutes r).symm
  have : Algebra.FormallySmooth (V.p.obj q) (V.p.obj c) :=
    ClassicalPrestack.formallySmooth_of_coproduct ht n m fun _ f g => by
      simpa only [and_comm] using h g f
  have : IsNoetherianRing (V.p.obj q) := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.FiniteType (V.p.obj q) (V.p.obj c) := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation (V.p.obj q) (V.p.obj c) :=
    Algebra.FinitePresentation.of_finiteType.1 ‹_›
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **Charts have smooth coproducts with all points** of the gerbe of square roots. -/
theorem exists_smooth_coproduct_of_lifting (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {t : (squareRootGerbe L).obj} (ht : (squareRootGerbe L).HasInfinitesimalLifting t)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj t)] (q : (squareRootGerbe L).obj) :
    ∃ (c : (squareRootGerbe L).obj) (m : q ⟶ c) (n : t ⟶ c),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : (squareRootGerbe L).obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y,
        m ≫ s = f ∧ n ≫ s = g := by
  obtain ⟨q', φ, hq', -⟩ := SquareRootPoint.exists_descended q
    (BunG.exists_descend_bunStack C hG q.point)
  have : Algebra.FiniteType k ((squareRootGerbe L).p.obj q') := hq'
  obtain ⟨c, n, m, huniv, hft⟩ := exists_coproduct_squareRootGerbe_bunStack L t q'
  have := hft inferInstance inferInstance
  have huniv' {y : (squareRootGerbe L).obj} (f : q' ⟶ y) (g : t ⟶ y) :
      ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g := by
    simpa only [and_comm] using huniv g f
  exact exists_smooth_coproduct_of_hom φ (smooth_of_coproduct ht huniv') huniv'

end SatakeTheory.CoarseFunctor

end
