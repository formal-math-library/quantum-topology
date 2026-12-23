import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.LanglandsStatement.Whittaker.CoordinateEtale
import Canon.Lemmas.MainEquivalence.SmoothLifts.CommonLift
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Smooth subschemes as zero sections

Let `B` be a smooth quotient of a smooth algebra `P`. Near each point the subscheme `Spec B` of
`Spec P` is the zero section of an affine space over `Spec B`, up to smooth maps: an algebra is
smooth over `P` and over `B[X₁, …, X_d]`, and its quotients by the kernel of `P → B` and by the
coordinates agree.

## Main definition and result

* `DerivedGeometry.IsZeroSectionNear`: zero sections, up to smooth maps.
* `DerivedGeometry.isZeroSectionNear`: smooth subschemes are zero sections.
-/

noncomputable section

universe u

open MvPolynomial TensorProduct

/-- **Common lifts of smooth families**, for algebras over a ring: near each point two smooth
families with the same fibre over a closed part of the base are the images of a third one. -/
theorem Algebra.exists_common_lift_algHom {k A S T B : Type u} [CommRing k] [CommRing A]
    [CommRing S] [CommRing T] [CommRing B] [Algebra k A] [Algebra k S] [Algebra k T] [Algebra k B]
    {γ : A →ₐ[k] S} {τ : A →ₐ[k] T} {q : S →ₐ[k] B} {ε : T →ₐ[k] B} (hγ : γ.toRingHom.Smooth)
    (hτ : τ.toRingHom.Smooth) (hq : Function.Surjective q) (hε : Function.Surjective ε)
    {I : Ideal A} (hqI : RingHom.ker q = I.map γ) (hεI : RingHom.ker ε = I.map τ)
    (h : ∀ a, q (γ a) = ε (τ a)) (p : Ideal B) [p.IsPrime] :
    ∃ s ∉ p, ∃ (D : Type u) (_ : CommRing D) (_ : Algebra k D) (α : S →ₐ[k] D) (β : T →ₐ[k] D)
      (π : D →ₐ[k] Localization.Away s), α.toRingHom.Smooth ∧ β.toRingHom.Smooth ∧
        Function.Surjective π ∧ RingHom.ker π = (RingHom.ker q).map α ∧
          RingHom.ker π = (RingHom.ker ε).map β ∧ (∀ x, π (α x) = algebraMap B _ (q x)) ∧
            ∀ x, π (β x) = algebraMap B _ (ε x) := by
  let _ := γ.toRingHom.toAlgebra
  let _ := τ.toRingHom.toAlgebra
  let _ := q.toRingHom.toAlgebra
  let _ := ε.toRingHom.toAlgebra
  have : Algebra.Smooth A S := hγ
  have : Algebra.Smooth A T := hτ
  obtain ⟨s, hs, D, _, α, β, π, hα, hβ, hαβ, hπ, hπI, hπα, hπβ⟩ :=
    Algebra.exists_common_lift_away (S₀ := B) (T₀ := B) hq hε hqI hεI (RingHom.ext h) p
  let _ : Algebra k D := (α.comp (algebraMap k S)).toAlgebra
  have hα' (x : S) : π (α x) = algebraMap B _ (q x) := DFunLike.congr_fun hπα x
  refine ⟨s, hs, D, _, _, { α with commutes' := fun _ => rfl }, { β with commutes' := fun a => ?_ },
    { π with commutes' := fun a => ?_ }, hα, hβ, hπ, ?_, ?_, hα', DFunLike.congr_fun hπβ⟩
  · have := DFunLike.congr_fun hαβ (algebraMap k A a)
    exact ((congrArg β (τ.commutes a)).symm.trans this.symm).trans (congrArg α (γ.commutes a))
  · refine (hα' (algebraMap k S a)).trans ?_
    rw [q.commutes, ← IsScalarTower.algebraMap_apply]
  · rw [hqI]
    exact hπI.trans (Ideal.map_map _ _).symm
  · rw [hεI]
    exact (hπI.trans (congrArg (Ideal.map · I) hαβ)).trans (Ideal.map_map _ _).symm

/-- The zero section of an affine space is cut out by the coordinates. -/
theorem MvPolynomial.ker_constantCoeff (σ : Type*) {B : Type*} [CommRing B] :
    RingHom.ker (constantCoeff (σ := σ) (R := B)) = Ideal.span (Set.range X) := by
  ext f
  rw [RingHom.mem_ker, ← Set.image_univ, mem_ideal_span_X_image]
  refine ⟨fun h m hm => ?_, fun h => ?_⟩
  · by_contra! hm'
    obtain rfl : m = 0 := Finsupp.ext fun i => hm' i trivial
    exact mem_support_iff.1 hm h
  · by_contra h0
    obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.2 h0)
    exact hi rfl

namespace DerivedGeometry

variable {k P B K : Type u} [Field k] [CommRing P] [Algebra k P] [CommRing B] [Algebra k B]
  [CommRing K] [Algebra k K]

/-- Some of the coordinates of a smooth algebra are a smooth map to affine space. -/
theorem CoordinateSystem.smooth_aeval_inr [Algebra.Smooth k P] {r d : ℕ}
    (c : CoordinateSystem k P (Fin r ⊕ Fin d)) :
    (aeval (R := k) fun j => c.coord (.inr j)).toRingHom.Smooth := by
  let c' : CoordinateSystem k P (ULift.{u} (Fin r ⊕ Fin d)) := c.reindex Equiv.ulift.symm
  let φ : MvPolynomial (ULift.{u} (Fin r ⊕ Fin d)) k →ₐ[k] P := aeval c'.coord
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin r ⊕ Fin d)) k) P :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have := c'.formallyEtale_mvPolynomial fun i => aeval_X _ _
  have h₁ : φ.toRingHom.Smooth := RingHom.smooth_algebraMap.2
    ⟨inferInstance, .of_restrict_scalars_finitePresentation k _ P⟩
  have h₂ : (C (σ := Fin r) (R := MvPolynomial (Fin d) k)).Smooth :=
    RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩
  let e := (sumAlgEquiv k (Fin r) (Fin d)).symm.trans (renameEquiv k Equiv.ulift.symm)
  convert (h₂.comp (RingHom.Smooth.of_bijective (f := e.toAlgHom.toRingHom) e.bijective)).comp h₁
  exact MvPolynomial.ringHom_ext (fun a => by simp [e, φ]) fun j => by
    simp [e, φ, c', CoordinateSystem.reindex_coord]

/-- Near the point `v`, the subscheme `Spec B` of `Spec P` is the **zero section** of an affine
space over `Spec B`, up to smooth maps: an algebra `D` is smooth over `P` and over the polynomials
with coefficients in `B`, and its closed subschemes over `Spec B` and over the zero section agree.
-/
def IsZeroSectionNear (q : P →ₐ[k] B) (v : B →ₐ[k] K) : Prop :=
  ∃ (d : ℕ) (D B' : CommAlgCat.{u} k) (α : P →ₐ[k] D) (β : MvPolynomial (Fin d) B →ₐ[k] D)
    (π : D →ₐ[k] B') (m : B →ₐ[k] B') (v' : B' →ₐ[k] K), α.toRingHom.Smooth ∧
      β.toRingHom.Smooth ∧ Function.Surjective π ∧ RingHom.ker π = (RingHom.ker q).map α ∧
        RingHom.ker π = (RingHom.ker (constantCoeff (σ := Fin d) (R := B))).map β ∧
          (∀ x, π (α x) = m (q x)) ∧ (∀ x, π (β x) = m (constantCoeff x)) ∧ ∀ b, v' (m b) = v b

/-- Maps to affine spaces over `Spec B` are maps to products. -/
theorem smooth_productMap_mvPolynomial {σ : Type} {D : Type u} [CommRing D] [Algebra k D]
    {β : MvPolynomial σ B →ₐ[k] D} (hβ : β.toRingHom.Smooth) :
    (Algebra.TensorProduct.productMap (β.comp (mapAlgHom (Algebra.ofId k B)))
      (β.comp (IsScalarTower.toAlgHom k B (MvPolynomial σ B)))).toRingHom.Smooth := by
  let e : MvPolynomial σ k ⊗[k] B ≃ₐ[k] MvPolynomial σ B := (Algebra.TensorProduct.comm k _ _).trans
    ((algebraTensorAlgEquiv k B).restrictScalars k)
  have h : Algebra.TensorProduct.productMap (β.comp (mapAlgHom (Algebra.ofId k B)))
      (β.comp (IsScalarTower.toAlgHom k B (MvPolynomial σ B))) = β.comp e.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun p b => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, ← map_mul]
    exact congrArg β ((mul_comm _ _).trans ((Algebra.smul_def b _).symm.trans
      (algebraTensorAlgEquiv_tmul k B b p).symm))
  rw [h]
  exact (RingHom.Smooth.of_bijective (f := e.toAlgHom.toRingHom) e.bijective).comp hβ

variable {q : P →ₐ[k] B} {v : B →ₐ[k] K} (hK : IsField K)

include hK

/-- Subschemes that are cut out by coordinates are zero sections. -/
theorem CoordinateSystem.isZeroSectionNear [Algebra.Smooth k P] [Algebra.Smooth k B] {r d : ℕ}
    (c : CoordinateSystem k P (Fin r ⊕ Fin d)) (hq : Function.Surjective q)
    (hc : RingHom.ker q = c.subspaceIdeal) : IsZeroSectionNear q v := by
  have := hK.isDomain
  have : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  let τ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) B := mapAlgHom (Algebra.ofId k B)
  let ε : MvPolynomial (Fin d) B →ₐ[k] B :=
    { constantCoeff with commutes' := fun a => constantCoeff_C _ _ }
  have hτ : τ.toRingHom.Smooth := RingHom.smooth_map_algebraMap k B
  have hX {S : Type u} [CommRing S] [Algebra k S] (φ : MvPolynomial (Fin d) k →ₐ[k] S)
      {f : Fin d → S} (hf : ∀ j, φ (X j) = f j) :
      (Ideal.span (Set.range X)).map φ = Ideal.span (Set.range f) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun f => Ideal.span (Set.range f)) (funext hf)
  have hεI : RingHom.ker ε = (Ideal.span (Set.range X)).map τ :=
    (ker_constantCoeff _).trans (hX τ fun j => map_X _ _).symm
  have hqI := hc.trans (hX (aeval fun j => c.coord (.inr j)) fun j => aeval_X _ _).symm
  have h : q.comp (aeval fun j => c.coord (.inr j)) = ε.comp τ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    have h₁ : c.coord (.inr j) ∈ RingHom.ker q := hc ▸ Ideal.subset_span ⟨j, rfl⟩
    have h₂ : ε (τ (X j)) = 0 := (congrArg constantCoeff (map_X _ j)).trans (constantCoeff_X _ j)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h₂, aeval_X]
    exact h₁
  obtain ⟨s, hs, D, _, _, α, β, π, hα, hβ, hπ, h₁, h₂, h₃, h₄⟩ :=
    Algebra.exists_common_lift_algHom c.smooth_aeval_inr hτ hq
      (fun b => ⟨C b, constantCoeff_C _ b⟩) hqI hεI (DFunLike.congr_fun h) (RingHom.ker v)
  have hs' : IsUnit (v s) := let ⟨_, h⟩ := hK.mul_inv_cancel hs; .of_mul_eq_one _ h
  exact ⟨d, .of k D, .of k (Localization.Away s), α, β, π, IsScalarTower.toAlgHom k B _,
    IsLocalization.Away.liftAlgHom s hs', hα, hβ, hπ, h₁, h₂, h₃, h₄,
    fun b => IsLocalization.Away.lift_eq s hs' b⟩

omit hK in
/-- The kernel of a localized homomorphism. -/
theorem ker_awayMapₐ (q : P →ₐ[k] B) (h : P) : RingHom.ker (Localization.awayMapₐ q h) =
    (RingHom.ker q).map (algebraMap P (Localization.Away h)) :=
  IsLocalization.ker_map (S := Localization.Away h) (Localization.Away (q h)) q.toRingHom
    (Submonoid.map_powers _ h)

/-- Zero sections may be found on principal open parts. -/
theorem IsZeroSectionNear.of_away {h : P} (hh : v (q h) ≠ 0)
    (H : ∀ w : Localization.Away (q h) →ₐ[k] K, (∀ b, w (algebraMap B _ b) = v b) →
      IsZeroSectionNear (Localization.awayMapₐ q h) w) : IsZeroSectionNear q v := by
  have hh' : IsUnit (v (q h)) := let ⟨_, h⟩ := hK.mul_inv_cancel hh; .of_mul_eq_one _ h
  obtain ⟨d, D, B', α, β, π, m, v', hα, hβ, hπ, h₁, h₂, h₃, h₄, h₅⟩ :=
    H (IsLocalization.Away.liftAlgHom (q h) hh') (IsLocalization.Away.lift_eq (q h) hh')
  have hP : (algebraMap P (Localization.Away h)).Smooth :=
    RingHom.smooth_algebraMap.2 (.of_isLocalization_Away h)
  have : Algebra.Smooth B (Localization.Away (q h)) := .of_isLocalization_Away (q h)
  have hq (p : P) : Localization.awayMapₐ q h (algebraMap P _ p) = algebraMap B _ (q p) := by
    simp [IsLocalization.Away.map]
  refine ⟨d, D, B', α.comp (IsScalarTower.toAlgHom k P _),
    β.comp (mapAlgHom (IsScalarTower.toAlgHom k B _)), π, m.comp (IsScalarTower.toAlgHom k B _), v',
    hP.comp hα, (RingHom.smooth_map_algebraMap B (Localization.Away (q h))).comp hβ, hπ, ?_, ?_,
    fun x => ?_, fun x => ?_, fun b => ?_⟩
  · rw [h₁, ker_awayMapₐ]
    exact Ideal.map_map _ _
  · rw [h₂, ker_constantCoeff, ker_constantCoeff, Ideal.map_span, Ideal.map_span, ← Set.range_comp,
      ← Set.range_comp]
    exact congrArg (fun f => Ideal.span (Set.range f))
      (funext fun j => congrArg β (map_X _ j).symm)
  · exact (h₃ _).trans (congrArg m (hq x))
  · exact (h₄ _).trans (congrArg m (constantCoeff_map _ x))
  · exact (h₅ _).trans (IsLocalization.Away.lift_eq (q h) hh' b)

/-- **Smooth subschemes are zero sections** near each of their points. -/
theorem isZeroSectionNear [Algebra.Smooth k P] [Algebra.Smooth k B] (hq : Function.Surjective q) :
    IsZeroSectionNear q v := by
  have := hK.isDomain
  have h₁ : (RingHom.ker (v.comp q)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf, hf'⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker (v.comp q))
  obtain ⟨n, ⟨c⟩⟩ := hf' (Localization.Away f)
  refine .of_away hK hf fun w hw => ?_
  let q' := Localization.awayMapₐ q f
  have hq' : Function.Surjective q' := IsLocalization.Away.mapₐ_surjective_of_surjective _ hq
  have : Algebra.Smooth k (Localization.Away f) :=
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away f) f
    .comp k P _
  have : Algebra.Smooth k (Localization.Away (q f)) :=
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away (q f)) (q f)
    .comp k B _
  have : Algebra.Smooth k (Localization.Away f ⧸ RingHom.ker q') :=
    .of_equiv (Ideal.quotientKerAlgEquivOfSurjective hq').symm
  have h₂ : (RingHom.ker (w.comp q')).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, r, d, _, hg, -, -, hg'⟩ := c.exists_adapted_of_smooth (I := RingHom.ker q')
    (RingHom.ker (w.comp q')) fun x hx => (congrArg w hx).trans (map_zero w)
  refine .of_away hK hg fun w' hw' => ?_
  obtain ⟨c', -, hc'⟩ := hg' (Localization.Away g)
  have : Algebra.Smooth k (Localization.Away g) :=
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away g) g
    .comp k (Localization.Away f) _
  have : Algebra.Smooth k (Localization.Away (q' g)) :=
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away (q' g)) (q' g)
    .comp k (Localization.Away (q f)) _
  refine c'.isZeroSectionNear hK (IsLocalization.Away.mapₐ_surjective_of_surjective _ hq') ?_
  exact (ker_awayMapₐ q' g).trans hc'.symm

end DerivedGeometry

end
