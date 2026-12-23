/-
The operator space of a closed surface with marked points is finite-dimensional at a root of
unity, and its radical is not zero.
-/
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.QuantumRep.FiniteImage.Punctured
import Canon.Lemmas.QuantumRep.ThickenedStandard
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Surface.TorusType

/-!
# Operator spaces of closed surfaces with marked points

At a root of unity the operators of the quantum representations of surface groups form a
finite-dimensional space, as the endomorphisms of a finite-dimensional vector space should,
although the skein module of the thickened punctured surface is not finite-dimensional.

* `QuantumRep.finite_quotient_radical_closed`: for a closed surface and a finite set of marked
  points the skein module of the thickened punctured surface modulo the radical is
  finite-dimensional.
* `QuantumRep.OperatorSpace.finite_of_isOfType_closed`,
  `QuantumRep.OperatorSpace.finite_of_isPrimitiveRoot`: so is the operator space, for every
  choice of colours; the second is the case of one marked point at a primitive `4 r`-th root of
  unity.
* `QuantumRep.OperatorSpace.finite_standard_of_isPrimitiveRoot`: in particular on the standard
  closed surface of every genus.
* `QuantumRep.not_finite_skeinModule_punctured_torus`: the skein module of a thickened torus
  with one puncture is not finite-dimensional.
* `QuantumRep.exists_ne_zero_mem_radical_punctured_torus`: so its radical has a non-zero
  element, which is zero in the operator space.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace QuantumRep

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [BoundarylessManifold I S]

/-- For a closed oriented surface `S`, a finite set `P` of its points and a parameter `A` with
`A ^ 4` a primitive `N`-th root of unity, `N > 0`, the skein module of the thickened surface
`(S ∖ P) × ℝ` modulo the radical is finite-dimensional. -/
theorem finite_quotient_radical_closed (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {P : Set S}
    (hP : P.Finite) (A : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) := by
  have hV : (punctured P : Set S) = I.interior S \ P := by
    ext x
    rw [SetLike.mem_coe, mem_punctured, hP.isClosed.closure_eq, mem_sdiff]
    exact ⟨fun h => ⟨BoundarylessManifold.isInteriorPoint, h⟩, fun h => h.2⟩
  exact finite_radicalQuotient hE (o.restrictOpens (punctured P))
    (hS.opens_interior_diff I hE hP (fun _ _ => BoundarylessManifold.isInteriorPoint) hV) A hN hξ

/-- For a closed oriented surface with finitely many marked points the operator space is
finite-dimensional when `A ^ 4` is a primitive `N`-th root of unity, `N > 0`, whatever the
colours. -/
theorem OperatorSpace.finite_of_isOfType_closed (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {P : Set S}
    (hP : P.Finite) (A : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    Module.Finite ℂ (OperatorSpace o P A c d) := by
  have h := finite_quotient_radical_closed hE o hS hP A hN hξ
  exact Module.Finite.of_surjective
    (Submodule.factor (le_sup_left : radical
      (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A ≤
        relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d))
    (Submodule.factor_surjective _)

/-- For a closed oriented surface with one marked point and a primitive `4 r`-th root of unity,
`r > 0`, the operator space is finite-dimensional at every colour: the spaces on which the
quantum representations of the surface group act. -/
theorem OperatorSpace.finite_of_isPrimitiveRoot (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (x₀ : S) {r : ℕ}
    (hr : 0 < r) {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * r))
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    Module.Finite ℂ (OperatorSpace o {x₀} A c d) :=
  OperatorSpace.finite_of_isOfType_closed hE o hS (Set.finite_singleton x₀) A hr
    ((IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) rfl) c d

end Closed

/-- On the standard closed surface of genus `g` with one marked point the operator space is
finite-dimensional at every primitive `4 r`-th root of unity, `r > 0`, and every colour. -/
theorem OperatorSpace.finite_standard_of_isPrimitiveRoot (g : ℕ)
    (o : Manifold.Orientation (𝓡 2) (Surface.standard g)) (x₀ : Surface.standard g) {r : ℕ}
    (hr : 0 < r) {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * r))
    (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ)
    (d : Surface.standard g → ℕ) : Module.Finite ℂ (OperatorSpace o {x₀} A c d) :=
  OperatorSpace.finite_of_isPrimitiveRoot (by simp) o (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.refl _)) x₀ hr
    hA c d

section Torus

/-- Some point of the torus lies off the curve of slope `(1, 0)`. -/
theorem exists_notMem_torusCurve_one_zero :
    ∃ x₀ : Circle × Circle, x₀ ∉ Skein.torusCurve 1 0 := by
  refine ⟨(1, Circle.exp Real.pi), ?_⟩
  rintro ⟨z, hz⟩
  have h : Circle.exp Real.pi = 1 := ((Prod.ext_iff.1 hz).2).symm.trans (zpow_zero z)
  exact absurd (by simpa using congrArg (fun w : Circle => (w : ℂ)) h) (by norm_num : (-1 : ℂ) ≠ 1)

/-- The skein module of the thickened torus minus a point off the curve of slope `(1, 0)` is not
finite-dimensional: it maps onto the powers of the class of this curve on the torus, which are
linearly independent. -/
theorem not_finite_skeinModule_punctured_torus {x₀ : Circle × Circle}
    (hx₀ : x₀ ∉ Skein.torusCurve 1 0) (A : ℂˣ) :
    ¬ Module.Finite ℂ (Skein.SkeinModule (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) ℂ A) :=
    by
  intro hfin
  let V : Opens (Circle × Circle) := punctured ({x₀} : Set (Circle × Circle))
  let ι : V → Circle × Circle := Subtype.val
  have hι : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ι := contMDiff_subtype_val
  have hιinj : Injective ι := Subtype.val_injective
  have hιo : (Surface.torusOrientation.restrictOpens V).Preserves Surface.torusOrientation ι :=
    fun p => (Manifold.Orientation.preservesAt_subtype_val_iff _ _ p).2 rfl
  let f := Skein.SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) hι hιinj hιo
  let x := Skein.curveClass Surface.torusOrientation ℂ A (Skein.torusCurve 1 0)
  -- the class of the curve is the image of a framed link of the punctured surface
  have hx : x ∈ f.range := by
    have hco : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
    obtain ⟨L, hL⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hco
      (by norm_num : (-1 : ℝ) < 1)
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((Circle × Circle) × ℝ), (L₀ : Set ((Circle × Circle) × ℝ)) =
          Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨L.map (Prod.map Subtype.val id),
        (Skein.FramedLink.coe_map_prodMap_id
          (o := Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))
          (o' := Surface.torusOrientation) contMDiff_subtype_val Subtype.val_injective
          (fun p => (Manifold.Orientation.preservesAt_subtype_val_iff _ _ p).2 rfl) L).trans hL⟩
    obtain ⟨m, a, ha, hL₀a⟩ := L₀.exists_bands
    have hL₀a : (L₀ : Set ((Circle × Circle) × ℝ)) = Skein.bandSet a := hL₀a
    have hio := Skein.preserves_prodMap_id_of_contMDiff hι hιo
    obtain ⟨K, hK⟩ := ha.exists_framedLink_image_eq (Skein.contMDiff_prodMap_id hι)
      (hιinj.prodMap injective_id)
      (fun y => ⟨Skein.injective_mfderiv_of_preservesAt (hio y),
        Skein.surjective_mfderiv_of_preservesAt (hio y)⟩)
      (by
        rw [← hL₀a, hL₀]
        rintro ⟨p, t⟩ ⟨hp, -⟩
        refine ⟨(⟨p, ?_⟩, t), rfl⟩
        change p ∈ punctured ({x₀} : Set (Circle × Circle))
        rw [mem_punctured, isClosed_singleton.closure_eq, mem_singleton_iff]
        exact fun h => hx₀ (h ▸ hp))
    refine ⟨Skein.SkeinModule.mk _ ℂ A K, ?_⟩
    refine (Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq hι hιinj hιo
      (hL₀a.trans hK.symm)).trans ?_
    exact (Skein.curveClass_eq_mk_of_coe_eq _ ℂ A hL₀).symm
  obtain ⟨y, hy⟩ := hx
  let u : {u : ℤ × ℤ // Skein.TorusProductToSum.IsRep u ∧ IsCoprime u.1 u.2} :=
    ⟨(1, 0), Or.inl one_pos, isCoprime_one_left⟩
  have hind : LinearIndependent ℂ fun n : ℕ => f (y ^ (n + 1)) := by
    have hpow : (fun n : ℕ => f (y ^ (n + 1))) = fun n => x ^ (n + 1) := funext fun n =>
      (map_pow f y (n + 1)).trans (congrArg (· ^ (n + 1)) hy)
    rw [hpow]
    exact (Skein.linearIndependent_one_pow_curveClass_torusCurve ℂ A).comp
      (fun n => some (u, n)) fun n n' h => (Prod.ext_iff.1 (Option.some_injective _ h)).2
  have : Module.Finite ℂ (Skein.SkeinAlgebra (Surface.torusOrientation.restrictOpens V) ℂ A) :=
    hfin
  have := (LinearIndependent.of_comp f.toLinearMap hind).finite
  exact not_finite ℕ

/-- At a parameter `A` with `A ^ 4` a primitive `N`-th root of unity, `N > 0`, the radical of
the skein module of the thickened torus minus a point off the curve of slope `(1, 0)` has a
non-zero element, whose class in the operator space is zero at every colour. -/
theorem exists_ne_zero_mem_radical_punctured_torus {x₀ : Circle × Circle}
    (hx₀ : x₀ ∉ Skein.torusCurve 1 0) (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    ∃ x : Skein.SkeinModule (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) ℂ A,
      x ≠ 0 ∧ x ∈ radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) A ∧
        ∀ (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
          (d : Circle × Circle → ℕ),
          (Submodule.Quotient.mk x :
            OperatorSpace Surface.torusOrientation ({x₀} : Set (Circle × Circle)) A c d) = 0 := by
  have hfin := finite_quotient_radical_closed (I := (𝓡 1).prod (𝓡 1))
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
    Surface.torusOrientation Surface.isOfType_torus (Set.finite_singleton x₀) A hN hξ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := radical (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) A)
    fun h => not_finite_skeinModule_punctured_torus hx₀ A
      (Module.Finite.equiv (Submodule.quotEquivOfEqBot _ h))
  exact ⟨x, hx0, hx, fun c d => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hx)⟩

end Torus

end QuantumRep
