import Canon.Lemmas.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenClassicalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.Unicity.Density

/-!
# Points of a curve in common charts

Any two points of a smooth projective curve over an algebraically closed field are connected by
charts with two points each, such that a coordinate minus its value at one of these points generates
the ideal of this point.

## Main definitions and results

* `SatakeTheory.Transforms.chartPoint`: points of a chart.
* `SatakeTheory.Transforms.of_curve`: properties that hold at all points if they hold at one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open DerivedGeometry.SmoothCrystals (openPoint)

/-- Near two points at which a coordinate of a curve has different values, the coordinate minus
these values generates the ideals of the points. -/
private theorem DerivedGeometry.CoordinateSystem.exists_mul_mem_span_pair {k B : Type*} [Field k]
    [CommRing B] [Algebra k B] [IsNoetherianRing B] (t : CoordinateSystem k B (Fin 1))
    {e e' : B →ₐ[k] k} (h : e (t.coord 0) ≠ e' (t.coord 0)) :
    ∃ g, ∀ f, f = e ∨ f = e' → f g ≠ 0 ∧ ∀ b, f b = 0 →
      g * b ∈ Ideal.span (Set.range (t.translate fun _ => f (t.coord 0)).coord) := by
  choose g hg hg' using fun f : B →ₐ[k] k =>
    (t.translate fun _ => f (t.coord 0)).exists_mul_mem_span f fun i => by
      rw [Subsingleton.elim i 0]
      simp [translate]
  let u (f : B →ₐ[k] k) : B := t.coord 0 - algebraMap k B (f (t.coord 0))
  have key {f f' : B →ₐ[k] k} (h : f (t.coord 0) ≠ f' (t.coord 0)) :
      f (g f * u f' + g f' * u f) ≠ 0 ∧ ∀ b, f b = 0 → (g f * u f' + g f' * u f) * b ∈
        Ideal.span (Set.range (t.translate fun _ => f (t.coord 0)).coord) := by
    refine ⟨by simp [u, hg, sub_eq_zero, h], fun b hb => ?_⟩
    rw [add_mul, mul_right_comm, mul_right_comm (g f')]
    exact add_mem (Ideal.mul_mem_right _ _ (hg' f b hb))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
  refine ⟨g e * u e' + g e' * u e, ?_⟩
  rintro f (rfl | rfl)
  · exact key h
  · rw [add_comm]
    exact key h.symm

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point of a scheme at a point of a chart. -/
abbrev chartPoint {B : CommAlgCat.{u} k} (j : (algSpec (.of k)).obj (op B) ⟶ X) (e : B →ₐ[k] k) :
    (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ X :=
  (algSpec (.of k)).map (CommAlgCat.ofHom e).op ≫ j

variable {E : ((algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) → Prop}
  (h : ∀ (B : CommAlgCat.{u} k) [IsDomain B] [Algebra.Smooth k B] (t : CoordinateSystem k B (Fin 1))
    (j : (algSpec (.of k)).obj (op B) ⟶ X) [IsOpenImmersion j.left] (e e' : B →ₐ[k] k),
      (∀ f, f = e ∨ f = e' →
        RingHom.ker f = Ideal.span {t.coord 0 - algebraMap k B (f (t.coord 0))}) →
        E (chartPoint j e) → E (chartPoint j e'))

include h

/-- The case of two points of a chart at which the coordinate has different values. -/
private theorem of_apply_ne {B : CommAlgCat.{u} k} [IsDomain B] [Algebra.Smooth k B]
    (t : CoordinateSystem k B (Fin 1)) (j : (algSpec (.of k)).obj (op B) ⟶ X)
    [IsOpenImmersion j.left] {e e' : B →ₐ[k] k} (he : e (t.coord 0) ≠ e' (t.coord 0))
    (hE : E (chartPoint j e)) : E (chartPoint j e') := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨g, hg⟩ := t.exists_mul_mem_span_pair he
  let C := CommAlgCat.of k (Localization.Away g)
  have : IsDomain C := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h0 => (hg e (.inl rfl)).1 (by simp [h0]))
  have hC : Algebra.Smooth k C := .comp k B (Localization.Away g)
  let s : CoordinateSystem k C (Fin 1) := t.localization (.powers g) C
  have key (f : B →ₐ[k] k) (hf : f = e ∨ f = e') : ∃ f' : C →ₐ[k] k,
      (∀ b, f' (algebraMap B (Localization.Away g) b) = f b) ∧
        RingHom.ker f' = Ideal.span {s.coord 0 - algebraMap k C (f' (s.coord 0))} := by
    have hu (y : Submonoid.powers g) : IsUnit (f y) := by
      obtain ⟨_, n, rfl⟩ := y
      rw [map_pow]
      exact (isUnit_iff_ne_zero.2 (hg f hf).1).pow n
    let f' : C →ₐ[k] k := IsLocalization.liftAlgHom (S := Localization.Away g) hu
    have hf' (b : B) : f' (algebraMap B (Localization.Away g) b) = f b :=
      IsLocalization.lift_eq hu b
    refine ⟨f', hf', ?_⟩
    have h1 := (t.translate fun _ => f (t.coord 0)).ker_eq_span_localization (B := C) (z' := f')
      (fun i => by rw [Subsingleton.elim i 0]; simp [CoordinateSystem.translate]) (hg f hf).2 hf'
    rw [h1, Set.range_unique]
    refine congrArg (fun x => Ideal.span {x}) ?_
    change algebraMap B (Localization.Away g) (t.coord 0 - algebraMap k B (f (t.coord 0))) =
      algebraMap B (Localization.Away g) (t.coord 0) - algebraMap k (Localization.Away g) (f'
        (algebraMap B (Localization.Away g) (t.coord 0)))
    rw [map_sub, hf', ← IsScalarTower.algebraMap_apply]
  obtain ⟨f, hf, hf'⟩ := key e (.inl rfl)
  obtain ⟨f₁, hf₁, hf₁'⟩ := key e' (.inr rfl)
  let i : (algSpec (.of k)).obj (op C) ⟶ (algSpec (.of k)).obj (op B) :=
    (algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away g))).op
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))))
  have : IsOpenImmersion (i ≫ j).left := by
    rw [Over.comp_left]
    infer_instance
  have hp {f : B →ₐ[k] k} {f' : C →ₐ[k] k}
      (hf : ∀ b, f' (algebraMap B (Localization.Away g) b) = f b) :
      chartPoint (i ≫ j) f' = chartPoint j f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (((algSpec (.of k)).map_comp _ _).symm.trans
      (congrArg (fun φ => (algSpec (.of k)).map (CommAlgCat.ofHom φ).op) (AlgHom.ext hf))))
  rw [← hp hf₁]
  refine h C s (i ≫ j) f f₁ ?_ ((hp hf).symm ▸ hE)
  rintro _ (rfl | rfl)
  exacts [hf', hf₁']

variable [IsAlgClosed k]

/-- The case of two points of a chart. -/
private theorem of_chart {B : CommAlgCat.{u} k} [IsDomain B] [Algebra.Smooth k B]
    (t : CoordinateSystem k B (Fin 1)) (j : (algSpec (.of k)).obj (op B) ⟶ X)
    [IsOpenImmersion j.left] {e e' : B →ₐ[k] k} (hE : E (chartPoint j e)) :
    E (chartPoint j e') := by
  have ht (x : k) : t.coord 0 - algebraMap k B x ≠ 0 := fun hx => by
    have h1 := congrArg (t.deriv 0) hx
    rw [map_sub, t.deriv_coord, if_pos rfl, Derivation.map_algebraMap, sub_zero, map_zero] at h1
    exact one_ne_zero h1
  obtain ⟨s, hs⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (mul_ne_zero (ht (e (t.coord 0))) (ht (e' (t.coord 0))))
  rw [map_mul, mul_ne_zero_iff, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_ne_zero,
    sub_ne_zero] at hs
  exact of_apply_ne h t j hs.2 (of_apply_ne h t j (Ne.symm hs.1) hE)

attribute [local instance] sectionsAlgebra in
/-- **A property of the points of a curve** holds for all of them if it holds for one, provided
that it passes between two points of a chart at which a coordinate generates their ideals. -/
theorem of_curve [IsSmoothProjectiveCurve X.hom]
    {p p' : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ X} (hE : E p) : E p' := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := CurveBridge.isIntegral_of_connected X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have hopen {V : X.left.Opens} (hV : IsAffineOpen V) : IsOpenImmersion (openPoint hV).left :=
    inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have hsmooth {V : X.left.Opens} (hV : IsAffineOpen V) :
      Algebra.Smooth k (CommAlgCat.of k Γ(X.left, V)) := (smooth_iff_algSpec _).2 (by
    have := hopen hV
    rw [← Over.w (openPoint hV)]
    infer_instance)
  have lift {V : X.left.Opens} (hV : IsAffineOpen V)
      (p : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ X)
      (hp : p.left (⊥ : PrimeSpectrum k) ∈ V) :
      ∃ e : Γ(X.left, V) →ₐ[k] k, chartPoint (openPoint hV) e = p := by
    have := hopen hV
    obtain ⟨g, hg⟩ := exists_hom_of_range_subset (openPoint hV) p (by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum k) z ⊥]
      exact hV.range_fromSpec.symm ▸ hp)
    exact ⟨g.hom, hg⟩
  have chart (p : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) :
      ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (_ : Nonempty V)
        (_ : CoordinateSystem k Γ(X.left, V) (Fin 1)) (e : Γ(X.left, V) →ₐ[k] k),
          chartPoint (openPoint hV) e = p := by
    obtain ⟨V, -, hx, hV, ⟨t⟩⟩ := exists_coordinateChart_of_relativeDimension X 1 (U := ⊤)
      (x := p.left (⊥ : PrimeSpectrum k)) trivial
    exact ⟨V, hV, ⟨_, hx⟩, t, lift hV p hx⟩
  obtain ⟨V, hV, hV₀, t, e, rfl⟩ := chart p
  obtain ⟨V', hV', hV₀', t', e', rfl⟩ := chart p'
  -- a common point of the two charts
  have hgen (V : X.left.Opens) (hV : Nonempty V) : genericPoint X.left ∈ V :=
    ((genericPoint_spec X.left).mem_open_set_iff V.2).2
      (by simpa using hV.elim fun w => ⟨w.1, w.2⟩)
  obtain ⟨f, hf, hfg⟩ := hV.exists_basicOpen_le ⟨genericPoint X.left, hgen V' hV₀'⟩ (hgen V hV₀)
  have := hopen hV
  have := hopen hV'
  have := hsmooth hV
  have := hsmooth hV'
  have : IsDomain (CommAlgCat.of k Γ(X.left, V)) := inferInstanceAs (IsDomain Γ(X.left, V))
  have : IsDomain (CommAlgCat.of k Γ(X.left, V')) := inferInstanceAs (IsDomain Γ(X.left, V'))
  have : Algebra.FiniteType k Γ(X.left, V) :=
    inferInstanceAs (Algebra.FiniteType k (CommAlgCat.of k Γ(X.left, V)))
  obtain ⟨s, hs⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (c := f) (by
    rintro rfl
    simp at hfg)
  obtain ⟨s', hs'⟩ := lift hV' (chartPoint (openPoint hV) s) (hf (by
    have h1 : PrimeSpectrum.comap s.toRingHom ⊥ ∈ hV.fromSpec ⁻¹ᵁ X.left.basicOpen f := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact hs
    exact h1))
  exact of_chart h t' (openPoint hV') (e := s') (hs' ▸ of_chart h t (openPoint hV) hE)

end SatakeTheory.Transforms

end
