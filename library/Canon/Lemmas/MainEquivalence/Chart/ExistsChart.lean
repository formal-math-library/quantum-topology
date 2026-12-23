import Canon.Lemmas.MainEquivalence.Chart.GeneratorLocus
import Canon.Lemmas.MainEquivalence.Chart.PointCoordinates
import Canon.Lemmas.MainEquivalence.Chart.SubmersiveChart
import Canon.Lemmas.MainEquivalence.Chart.TorusClasses
import Canon.Lemmas.MainEquivalence.Chart.WeightLifts
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Charts at bundles induced from a torus

Let a bundle be induced from a bundle of a maximal torus and let a regular cocharacter act on it.
There is a chart along exponentials at this bundle whose derivations have given values there, if
these span the first cohomology of the adjoint bundle in the weights other than zero. Linear forms
on the cohomology of weight zero are the differentials of some of the coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rootedChart`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (BorelTorus)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry LanglandsStatement
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Charts at bundles induced from a torus.** -/
theorem exists_rootedChart (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H Λ)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k}
    {F : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k} (r : FamilyAlong P.torus T₀ F)
    {ν : Λ →+ ℤ} (hν : ∀ α ∈ P.roots, ν α ≠ 0) {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁}
    {e : Module.End k T₀.P} (he : IsFamilyGrading T₀ e₀ e₁ e)
    (her : ∀ a χ, F.P.coaction.coact (r.hom.toAlgHom a) = r.hom.toAlgHom a ⊗ₜ .single χ 1 →
      r.hom.toAlgHom (e a) = (ν χ : k) • r.hom.toAlgHom a)
    {n : ℕ} {η : Fin n → Module.End k T₀.P} {w : Fin n → ℤ} (hw : ∀ i, w i ≠ 0)
    (hη : ∀ i, η i ∈ weightDerivations T₀.P e (2 * w i))
    (hspan : ∀ m ≠ 0, weightDerivations T₀.P e m ≤
      extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ⊔ Submodule.span k (Set.range η))
    {s : ℕ} {l : Fin s → Module.Dual k (Module.End k T₀.P)}
    (hl : ∀ t, extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker (l t))
    (hlw : ∀ t, ∀ m ≠ 0, weightDerivations T₀.P e m ≤ LinearMap.ker (l t))
    (hind : LinearIndependent k fun t ↦ (l t).domRestrict (verticalDerivations T₀.P)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (d : ℕ) (V : RootedChart L T₀ R d n) (j : Fin s ↪ Fin d), V.weight = w ∧
        (∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a)) ∧
        (∀ i a, V.toPoint.map ((V.derivation i).1 a) = η i (V.toPoint.map a)) ∧
        ∀ t D ε₀ ε₁ θ, ExtendChartLifts V.family D ε₀ ε₁ →
          (∀ a, V.toPoint.map (ε₀ a - ε₁ a) = θ (V.toPoint.map a)) →
          V.point (D (V.base.coord (j t))) = l t θ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨_, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  have hπ := P.torus_surjective
  -- a submersive family of bundles of the torus, and the induced family
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
    Algebra.FinitePresentation.of_finiteType.1 (HopfAlgebra.finiteType_addMonoidAlgebra k Λ)
  have := HopfAlgebra.connectedSpace_addMonoidAlgebra k Λ
  obtain ⟨R₀, _, _, _, _, z₀, F₁, q₁, hq₁⟩ :=
    exists_isSubmersiveAt (HopfAlgebra.isReductive_addMonoidAlgebra k Λ) F
  obtain ⟨T₁, ⟨r₁⟩⟩ := LanglandsSpectral.exists_familyAlong P.torus hσ hc hμ htop F₁
  obtain ⟨p₁, hpq₁⟩ := r₁.exists_hom r hσ hc hμ htop q₁
  have hz₀ : Function.Surjective z₀ := fun a ↦ ⟨algebraMap k R₀ a, z₀.commutes a⟩
  have hzero {η : Module.End k T₀.P} (hη : η ∈ weightDerivations T₀.P e 0) :=
    exists_extendChartLifts_torus hG P hμ hpq₁ hq₁ hν he.isGrading.mem her hη
  -- the coordinates
  choose l' hl' hll' using fun t ↦ exists_classForm hμ p₁ (hl t)
  have hind' : LinearIndependent k l' := Fintype.linearIndependent_iff.2 fun a ha ↦ by
    refine Fintype.linearIndependent_iff.1 hind a (LinearMap.ext fun θ ↦ ?_)
    have hker : verticalDerivations T₀.P ≤ LinearMap.ker (∑ t, a t • l t) := by
      rw [← he.isGrading.iSup_weightDerivations]
      refine iSup_le fun m η hη ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sum_apply]
      obtain rfl | hm := eq_or_ne m 0
      · obtain ⟨D, e₀, e₁, h, hp⟩ := hzero hη
        have ha := LinearMap.congr_fun ha D
        rw [LinearMap.sum_apply] at ha
        exact (Finset.sum_congr rfl fun t _ ↦
          congrArg (a t • ·) (hll' t D e₀ e₁ η h hp).symm).trans ha
      · exact Finset.sum_eq_zero fun t _ ↦ by
          rw [LinearMap.smul_apply, show l t η = 0 from hlw t m hm hη, smul_zero]
    have := hker θ.2
    simpa using this
  obtain ⟨g, hg, d, base, j, z, hz, hker, hj⟩ := exists_coordinateSystem_point z₀ hl' hind'
  let R := Localization.Away g
  have : IsDomain R := IsLocalization.isDomain_localization <|
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ by simp [h] at hg
  have : Algebra.Smooth k R := .comp k R₀ R
  have hzs : Function.Surjective z := fun a ↦ ⟨algebraMap k R a, z.commutes a⟩
  let ψ : R₀ →ₐ[k] R := IsScalarTower.toAlgHom k R₀ R
  have hψ : z₀ = z.comp ψ := AlgHom.ext fun a ↦ (hz a).symm
  -- the families over them
  obtain ⟨F₂, ⟨f⟩⟩ := F₁.exists_hom ψ
  obtain ⟨T, ⟨t'⟩⟩ := T₁.exists_hom ψ
  obtain ⟨r₂, hr₂⟩ := r₁.exists_familyAlong_hom t' f
  obtain ⟨q, hq⟩ := f.exists_factor hψ q₁
  obtain ⟨p, hp⟩ := t'.exists_factor hψ p₁
  have hp (a : T₁.P) : p.map (t'.map a) = p₁.map a :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hp) a
  have hq (a : F₁.P) : q.map (f.map a) = q₁.map a :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hq) a
  have hpq (a : T.P) : r.hom.toAlgHom (p.map a) = q.map (r₂.hom.toAlgHom a) := by
    refine DFunLike.congr_fun (LanglandsSpectral.algHom_ext_of_hom t'.homOverlap
      (u := r.hom.toAlgHom.comp p.map) (v := q.map.comp r₂.hom.toAlgHom) (fun b ↦ ?_)
      (AlgHom.ext fun a ↦ ?_)) a
    · simp [p.map_algebraMap, q.map_algebraMap, r.hom.map_algebraMap, r₂.hom.map_algebraMap]
    · change r.hom.toAlgHom (p.map (t'.map a)) = q.map (r₂.hom.toAlgHom (t'.map a))
      rw [hp, show r₂.hom.toAlgHom (t'.map a) = _ from DFunLike.congr_fun hr₂.comp a]
      exact (DFunLike.congr_fun hpq₁.comp a).trans (hq _).symm
  -- the action
  obtain ⟨E₀, E₁, E, _, _, D, hE, -, -, -, hD, hD'⟩ := exists_isFamilyGrading r₂ ν
  have hpE (a : T.P) : p.map (E a) = e (p.map a) :=
    apply_eq_of_reduction (r := r₂.hom) (r' := r.hom) (f := p.homOverlap) (g := q.homOverlap)
      (r₂.hom.surjective_toAlgHom hπ) (r.hom.surjective_toAlgHom hπ) hpq hE.isGrading.mem
      he.isGrading.mem (fun a χ h ↦ (hD a).trans (hD' _ χ h)) her a
  choose η' hη' hηη' using fun i ↦ exists_weightDerivation_lift hzs p.homOverlap hE.isGrading hpE
    (hη i)
  let δ (i : Fin n) : nilpotentDerivations T.P :=
    ⟨η' i, hE.isGrading.mem_nilpotentDerivations (mul_ne_zero two_ne_zero (hw i)) (hη' i)⟩
  -- the classes span
  have key (θ : Module.End k T₀.P) (hθ : θ ∈ verticalDerivations T₀.P) : ∃ D e₀ e₁, ∃ c : Fin n → k,
      ExtendChartLifts T D e₀ e₁ ∧ ∀ a, p.map (e₀ a - e₁ a) +
        ∑ i, paramHom T₀.P (c i) * p.map ((δ i).1 a) = θ (p.map a) := by
    have hc (c : k) (x : T₀.P) : paramHom T₀.P c * x = c • x :=
      (congrArg (· * x) (paramHom_algebraMap T₀.P c)).trans (Algebra.smul_def c x).symm
    simp only [hc]
    rw [← he.isGrading.iSup_weightDerivations] at hθ
    induction hθ using Submodule.iSup_induction' with
    | mem m θ hθ =>
      obtain rfl | hm := eq_or_ne m 0
      · obtain ⟨D, e₀, e₁, h, hθ'⟩ := hzero hθ
        obtain ⟨D', hD'⟩ := exists_derivation_algebraMap (B := R) D
        obtain ⟨e₀', e₁', h', hp'⟩ := h.exists_extend_class hz₀ hθ' hzs t' hp hD'
        exact ⟨D', e₀', e₁', 0, h', fun a ↦ by simp [hp']⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hspan m hm hθ)
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hy
        obtain ⟨e₀, e₁, h, hp⟩ := exists_extendChartLifts_zero hzs p hx
        refine ⟨0, e₀, e₁, c, h, fun a ↦ ?_⟩
        rw [LinearMap.add_apply, hp, LinearMap.sum_apply]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (hηη' i a))
    | zero => exact ⟨0, 0, 0, 0, .zero T, by simp⟩
    | add θ θ' _ _ h h' =>
      obtain ⟨D, e₀, e₁, c, h, hθ⟩ := h
      obtain ⟨D', e₀', e₁', c', h', hθ'⟩ := h'
      refine ⟨_, _, _, c + c', h.add h', fun a ↦ ?_⟩
      rw [LinearMap.add_apply θ, ← hθ, ← hθ']
      simp only [LinearMap.add_apply, add_sub_add_comm, map_add, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]
      abel
  obtain ⟨m, hm, hzm, T', q', hsub, E, q₀, q₁, hreal, s, hs⟩ :=
    exists_generator_paramExp L p hE (η := δ) hη' key
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, d,
    { base := base
      point := z
      ker_point := hker
      family := T
      toPoint := p
      action₀ := E₀
      action₁ := E₁
      action := _
      isFamilyGrading := hE
      derivation := δ
      weight := w
      weight_ne_zero := hw
      mem_weightDerivations := hη'
      multiplier := m
      isWeightedHomogeneous := hm
      point_multiplier := hzm
      total := T'
      toTotal := q'
      isSubmersive := hsub
      torsor := E
      map₀ := q₀
      map₁ := q₁
      isRealisation := hreal
      generator := s
      span_generator := hs }, j, rfl, hpE, hηη', fun t D ε₀ ε₁ θ h hθ ↦ ?_⟩
  obtain ⟨f', hf', hD'⟩ := hj t
  obtain ⟨D₀, hD₀⟩ := exists_derivation_comp hz₀
    (d := z.toLinearMap ∘ₗ (D : R →ₗ[k] R) ∘ₗ ψ.toLinearMap) fun a b ↦ by
      change z (D (ψ (a * b))) = z₀ a * z (D (ψ b)) + z₀ b * z (D (ψ a))
      rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hz, ← hz]
      rfl
  replace hD₀ (a : R₀) : z₀ (D₀ a) = z (D (ψ a)) := LinearMap.congr_fun hD₀ a
  obtain ⟨e₀', e₁', h'⟩ := exists_extendChartLifts hμ T₁ D₀
  obtain ⟨θ', -, hθ'⟩ := h'.exists_class hz₀ p₁
  obtain ⟨D₁, hD₁⟩ := exists_derivation_algebraMap (B := R) D₀
  obtain ⟨e₀'', e₁'', h'', hp'⟩ := h'.exists_extend_class hz₀ hθ' hzs t' hp hD₁
  have hDD (b : R) : z (D b) = z (D₁ b) := by
    obtain ⟨⟨a, _, m, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) b
    replace h : b * ψ (g ^ m) = ψ a := h
    have hb (E : Derivation k R R) : z (E b) = z (E (ψ a)) - z b * z (E (ψ (g ^ m))) := by
      rw [← h, E.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        show z (ψ (g ^ m)) = 1 from (hz _).trans (by rw [map_pow, hg, one_pow])]
      ring
    have hψD (a : R₀) : z (D₁ (ψ a)) = z (D (ψ a)) :=
      (congrArg z (hD₁ a)).trans ((hz _).trans (hD₀ a))
    rw [hb, hb, hψD, hψD]
  rw [h.apply_eq hzs (hl t) h'' hDD (fun a ↦ (hθ a).symm) hp', ← hll' t D₀ _ _ _ h' hθ', ← hD',
    hD₀]
  exact congrArg (fun x ↦ z (D x)) hf'.symm

end SatakeTheory.CoarseFunctor
