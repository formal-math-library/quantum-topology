import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors

/-!
# Infinitesimal neighbourhoods of a point of a curve

The infinitesimal neighbourhoods of a point of a smooth curve are classical points, with maps from
the point and from every affine chart around it: functions on the chart go to their Taylor
expansions.

## Main results

* `SatakeTheory.CoarseFunctor.exists_infinitesimalPoint`: the points and maps.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement
open DeRhamCrystal (parameters)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Truncations

open PowerSeries

variable {k : Type*} [Field k] (N : ℕ)

/-- A power series modulo a power of the variable is the sum of its first terms. -/
theorem mk_eq_sum_range (φ : k⟦X⟧) :
    Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) φ =
      ∑ j ∈ Finset.range N, coeff j φ • Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) X ^ j := by
  have h : φ - ∑ j ∈ Finset.range N, coeff j φ • X ^ j ∈ Ideal.span {(X : k⟦X⟧) ^ N} := by
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro m hm
    simp [coeff_X_pow, hm]
  rw [Ideal.Quotient.eq.2 h, map_sum]
  rfl

/-- The powers of the variable are linearly independent. -/
theorem linearIndependent_mk_pow : LinearIndependent k fun j : Fin N =>
    Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) X ^ (j : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h : ∑ j : Fin N, g j • (X : k⟦X⟧) ^ (j : ℕ) ∈ Ideal.span {(X : k⟦X⟧) ^ N} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    exact hg
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [coeff_X_pow, Fin.val_inj] using h i i.2

instance : Module.Finite k (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ N}) := by
  refine .of_surjective (Fintype.linearCombination k fun j : Fin N =>
    Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) X ^ (j : ℕ)) fun φ => ?_
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective φ
  exact ⟨fun j => coeff j φ, ((mk_eq_sum_range N φ).trans (Finset.sum_range _)).symm⟩

end Truncations

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {s : X.left.presheaf.stalk (ratPointImage x)} (hs : IsUniformizerAt x s)

/-- The disc at a point in an affine chart. -/
theorem exists_algHom_expansion {W : X.left.Opens} (hW : IsAffineOpen W)
    (hx : ratPointImage x ∈ W) {A : Type u} [CommRing A] [Algebra k A] (ψ : Γ(X.left, W) ≃+* A)
    {c : parameters (CommAlgCat.of k A) ⟶ X}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec) :
    ∃ β : A →ₐ[k] PowerSeries k, algHomEquivSpec β ≫ c = discMap hs ∧
      ∀ f, β (ψ f) = hs.expansion (X.left.presheaf.germ W _ hx f) := by
  let β₀ : A →+* PowerSeries k :=
    (hs.expansion.comp (X.left.presheaf.germ W _ hx).hom).comp ψ.symm.toRingHom
  have h : Spec.map (CommRingCat.ofHom β₀) ≫ c.left = (discMap hs).left := by
    have h₁ : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom β₀ =
        X.left.presheaf.germ W _ hx ≫ CommRingCat.ofHom hs.expansion :=
      CommRingCat.hom_ext (RingHom.ext fun f => congrArg (fun f => hs.expansion
        (X.left.presheaf.germ W _ hx f)) (ψ.symm_apply_apply f))
    rw [hc, ← Spec.map_comp_assoc, h₁]
    exact (congrArg (· ≫ hW.fromSpec) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hW.fromSpecStalk_eq_fromSpecStalk hx)))
  have h' : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom β₀ =
      CommRingCat.ofHom (algebraMap k (PowerSeries k)) := by
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (Over.w c).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) h).trans (Over.w (discMap hs)))
  refine ⟨{ β₀ with commutes' := fun r => congr($h' r) }, Over.OverMorphism.ext h, fun f => ?_⟩
  exact congrArg (fun f => hs.expansion (X.left.presheaf.germ W _ hx f)) (ψ.symm_apply_apply f)

/-- A map from a spectrum to the disc with nilpotent coordinate is constant on the reduction. -/
theorem reductionInclusion_comp_discMap {A : CommAlgCat.{u} k} (π : PowerSeries k →ₐ[k] A)
    (hπ : IsNilpotent (π PowerSeries.X)) {x' : parameters (CommAlgCat.of k k) ⟶ X}
    (hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x.left) :
    ReductionPoint.reductionInclusion A ≫ algHomEquivSpec (Algebra.ofId k A) ≫ x' =
      ReductionPoint.reductionInclusion A ≫ algHomEquivSpec π ≫ discMap hs := by
  let ρ : A →+* A ⧸ nilradical A := Ideal.Quotient.mk _
  have h₁ (φ : PowerSeries k) : ρ (algebraMap k A φ.constantCoeff) = ρ (π φ) := by
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2
      (show (φ - PowerSeries.C φ.constantCoeff).constantCoeff = 0 by simp)
    have h : π φ - algebraMap k A φ.constantCoeff = π PowerSeries.X * π g := by
      rw [← map_mul, ← hg, map_sub]
      exact congrArg (_ - ·) (π.commutes _).symm
    refine (Ideal.Quotient.eq.2 ?_).symm
    rw [h]
    exact (nilradical A).mul_mem_right _ hπ
  have h₂ : Scheme.stalkClosedPointTo x.left ≫ CommRingCat.ofHom (algebraMap k A) ≫
      CommRingCat.ofHom ρ = CommRingCat.ofHom hs.expansion ≫ CommRingCat.ofHom π.toRingHom ≫
        CommRingCat.ofHom ρ := by
    ext f
    exact (congrArg (fun a => ρ (algebraMap k A a)) (constantCoeff_expansion hs f).symm).trans
      (h₁ _)
  refine Over.OverMorphism.ext ?_
  change Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫
    x'.left = Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom hs.expansion) ≫ X.left.fromSpecStalk _
  have h₃ := congrArg (fun φ => Spec.map φ ≫ X.left.fromSpecStalk (ratPointImage x)) h₂
  simp only [Spec.map_comp, Category.assoc] at h₃
  exact (congrArg (fun y => Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom
    (algebraMap k A)) ≫ y) (hx'.trans
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk x.left).symm)).trans h₃

/-- The point maps to the spectra over the disc with nilpotent coordinate. -/
theorem nonempty_chartPoint_hom {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (π : PowerSeries k →ₐ[k] A) (hπ : IsNilpotent (π PowerSeries.X))
    {x' : parameters (CommAlgCat.of k k) ⟶ X}
    (hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x.left) :
    Nonempty (chartPoint k x' ⟶ chartPoint A (algHomEquivSpec π ≫ discMap hs)) := by
  obtain ⟨i, -⟩ := exists_hom_of_comp_eq (x := chartPoint k x')
    (x' := chartPoint A (algHomEquivSpec π ≫ discMap hs)) rfl
    (reductionInclusion_comp_discMap (A := .of k A) hs π hπ hx') (Algebra.ofId k A) rfl
  exact ⟨i⟩

/-- **Infinitesimal neighbourhoods** of a point, with a coordinate `t` that comes from `s`. -/
theorem exists_infinitesimalPoint {W : X.left.Opens} (hW : IsAffineOpen W)
    (hx : ratPointImage x ∈ W) {p : ReductionPoint X} (ψ : Γ(X.left, W) ≃+* p.1.obj)
    {c : parameters p.1.obj ⟶ X}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec)
    (hp : ReductionPoint.reductionInclusion p.1.obj ≫ c = p.2)
    {x' : parameters (CommAlgCat.of k k) ⟶ X}
    (hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x.left) (N : ℕ) :
    ∃ (q : ReductionPoint X) (_ : chartPoint k x' ⟶ q) (m : p ⟶ q) (t : q.1.obj), t ^ N = 0 ∧
      (LinearIndependent k fun j : Fin N => t ^ (j : ℕ)) ∧
      ∀ f, m.1.hom.hom (ψ f) = ∑ j ∈ Finset.range N,
        (hs.expansion (X.left.presheaf.germ W _ hx f)).coeff j • t ^ j := by
  obtain ⟨β, hβ, hβ'⟩ := exists_algHom_expansion hs hW hx ψ hc
  let A := PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ N}
  let π : PowerSeries k →ₐ[k] A := Ideal.Quotient.mkₐ k _
  let q : ReductionPoint X := chartPoint A (algHomEquivSpec π ≫ discMap hs)
  obtain ⟨m, hm⟩ := exists_hom_of_comp_eq (x' := q) hp rfl (π.comp β)
    ((congrArg (· ≫ c) (algHomEquivSpec_comp π β)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hβ)))
  have hX : π PowerSeries.X ^ N = 0 := (map_pow π _ N).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  obtain ⟨i⟩ := nonempty_chartPoint_hom hs π ⟨N, hX⟩ hx'
  refine ⟨q, i, m, π PowerSeries.X, hX, linearIndependent_mk_pow N, fun f => ?_⟩
  rw [hm]
  exact (congrArg π (hβ' f)).trans (mk_eq_sum_range N _)

end SatakeTheory.CoarseFunctor

end
