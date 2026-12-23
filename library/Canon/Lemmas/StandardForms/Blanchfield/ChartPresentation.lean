/-
The Seifert matrix presentation of the Blanchfield pairing for a surface of the sphere with a
rotated chart.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Alexander.Blanchfield.SeifertModuleIsometry
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass
import Canon.Lemmas.StandardForms.Blanchfield.Presentation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The presentation in a rotated chart

Let `F` be a Seifert surface of `K` in the sphere that a rotation `R` shows as an oriented Seifert
surface of `ℝ³`, and let `f` be a map of `F` into its complement homotopic to the small push-offs
along the normal.  Then the linking numbers identify the homology of the complement with the dual
of that of the surface, and the lifts of the dual basis present the Blanchfield pairing.

## Main results

* `StandardForms.Blanchfield.isUnit_seifertForm_fractionRing`: `A - T Aᵀ` is invertible.
* `StandardForms.Blanchfield.presentation_of_chart`: the presentation.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.Blanchfield

/-- When `det (A - Aᵀ)` is a unit, `A - T Aᵀ` is invertible over `ℚ(T)`. -/
theorem isUnit_seifertForm_fractionRing {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsUnit (A - A.transpose).det) :
    IsUnit ((A.map C - (T 1 : ℤ[T;T⁻¹]) • A.transpose.map C).map
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ[T;T⁻¹] _)).2
    (Matrix.det_map_C_sub_T_smul_transpose_ne_zero A hA)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F' : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {E : Type} [TopologicalSpace E]
  {p : E → K.complement} {t : E ≃ₜ E}

set_option maxHeartbeats 800000 in
-- The goal is the whole presentation, so that every step elaborates a large type.
/-- **The presentation in a rotated chart.** -/
theorem presentation_of_chart (h : IsLinkingNumberCovering K p t)
    (Bl : t.homologyModule →ₗ[ℤ[T;T⁻¹]] t.homologyModule
      →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom] FractionRing ℤ[T;T⁻¹] ⧸
        LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))
    (hBl : ∀ a b q, IsBlanchfieldValue h a b q ↔ Bl a b = q)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hK : ∀ s, R (stereoInv (k 0 s)) = (K 0 s : EuclideanSpace ℝ (Fin 4)))
    (hF' : IsSeifertMatrix.IsOrientedSurface k F' ν)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hKF : K.carrier ⊆ F) (χ : F' ≃ₜ F)
    (hχ : ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R (stereoInv (x : EuclideanSpace ℝ (Fin 3))))
    (f : C(F, ↥Fᶜ))
    (hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ φ : C(F', ↥Fᶜ),
      (∀ x : F', ((φ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv ((x : EuclideanSpace ℝ (Fin 3)) + ε • ν x))) ∧
      φ.Homotopic (f.comp (χ : C(F', F))))
    {g : ℕ} (d : _root_.Module.Basis (Fin (2 * g)) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F))) :
    (∃! A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, ∀ i j, IsLinkingNumber (d i)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (d j)) (A i j)) ∧
    (∃! e : _root_.Module.Basis (Fin (2 * g)) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of ↥Fᶜ)),
      ∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) ∧
    (∀ x : E, (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ →
      ∃ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
        Set.range s = connectedComponentIn
          {z | (p z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ} x) ∧
    ∀ A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      (∀ i j, IsLinkingNumber (d i)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom (d j)) (A i j)) →
    IsUnit ((A.map C - (T 1 : ℤ[T;T⁻¹]) • A.transpose.map C).map
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) ∧
    ∀ e : _root_.Module.Basis (Fin (2 * g)) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of ↥Fᶜ)),
      (∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) →
    ∀ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) →
    ∀ u : Fin (2 * g) → t.homologyModule,
      (∀ i, u i = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s)).hom (e i)) →
      Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] u) ∧
        LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] u) = LinearMap.range
          (Matrix.mulVecLin ((T 1 : ℤ[T;T⁻¹]) • A.map C - A.transpose.map C)) ∧
        ∀ v w, Bl (Fintype.linearCombination ℤ[T;T⁻¹] u v)
          (Fintype.linearCombination ℤ[T;T⁻¹] u w) = A.blanchfieldValue v w := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  obtain ⟨⟨g', hType⟩, hint, hedge, hν, hunit, ho⟩ := id hF'
  have hF'c : IsCompact F' := isCompact_iff_compactSpace.2 hType.compactSpace
  have hplanar : ∀ q : F', Surface.IsPlanarAt q ↔ (q : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier :=
    fun q => ⟨fun hpl hq => (hedge q hq).not_isPlanarAt hq hpl,
      fun hq => (hint q ⟨q.2, hq⟩).isPlanarAt⟩
  -- curves for the basis and their Seifert matrix
  obtain ⟨x₀, a, b, hsm, hb, had⟩ := exists_basis_curves k.isClosed_carrier hint hType
    (fun q hq => (hplanar q).1 hq) χ d
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves hF'c hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    hsm (fun i s => by simp) (fun i s => (a i (Circle.exp s)).2)
  have hdet : IsUnit (S - S.transpose).det := by
    rw [(det_seifertMatrix_sub_transpose k.isClosed_carrier hF'c hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hType hplanar a hsm b hb S hS).2]
    exact isUnit_one
  -- the complement, seen in the complement of the knot
  obtain ⟨Φ, hΦR, hΦ⟩ := exists_rotation_diffeomorph R hR
  have hχΦ : ∀ x : F', (χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Φ (stereoInv (x : EuclideanSpace ℝ (Fin 3))) :=
    fun x => Subtype.ext ((hχ x).trans (hΦR _).symm)
  let Y : Set K.complement := {x | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F}
  have hFimg : (fun y => Φ (stereoInv y)) '' F' = F := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · show Φ (stereoInv x) ∈ F
      rw [← hχΦ ⟨x, hx⟩]
      exact (χ ⟨x, hx⟩).2
    · exact ⟨_, (χ.symm ⟨y, hy⟩).2,
        (hχΦ _).symm.trans (congrArg Subtype.val (χ.apply_symm_apply _))⟩
  let ψ : ↥Fᶜ ≃ₜ Y :=
    { toFun := fun y => ⟨⟨y, fun hy => y.2 (hKF hy)⟩, y.2⟩
      invFun := fun y => ⟨(y : K.complement), y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨hYo, hYpc, jY, LK, s₀, hjY, hLK, hrep, hs₀, hpres⟩ := exists_dual_section h Φ hΦ
    (fun s => Subtype.ext ((hΦR _).trans (hK s))) hF' x₀ a hsm b hb S hS Y
    (fun x => by rw [hFimg]; rfl)
  -- linking numbers with the classes of the complement
  let j : H.obj (TopCat.of ↥Fᶜ) ≅ H.obj (TopCat.of Y) := H.mapIso (TopCat.isoOfHomeo ψ)
  let lk : H.obj (TopCat.of ↥Fᶜ) ≃+ (Fin (2 * g) → ℤ) := j.toLinearEquiv.toAddEquiv.trans LK
  have hjψ : ∀ c : C(Circle, ↥Fᶜ),
      j.toLinearEquiv (curveClass c) = curveClass ((ψ : C(↥Fᶜ, Y)).comp c) :=
    fun c => homologyMap_curveClass _ c
  have hlink : ∀ i ξ, IsLinkingNumber (d i) ξ (lk ξ i) := fun i ξ => by
    obtain ⟨c, hc, hcξ⟩ := hrep (j.toLinearEquiv ξ)
    rw [← curveClass_eq] at hcξ
    refine .of_curves disjoint_compl_right R (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
      (fun s => ((c (Circle.exp s) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))
      ((χ : C(F', F)).comp (a i)) ((ψ.symm : C(Y, ↥Fᶜ)).comp (jY.comp c)) hR (hsm i) hc
      (fun s => hχ _) (fun s => ?_) (had i) (j.toLinearEquiv.injective ?_) ?_
    · exact (congrArg Subtype.val (hjY _)).trans (hΦR _)
    · rw [hjψ, ← hcξ]
      rfl
    · show LK (j.toLinearEquiv ξ) i = _
      rw [← hcξ, curveClass_eq]
      exact hLK c hc i
  have hiff : ∀ i ξ n, IsLinkingNumber (d i) ξ n ↔ n = lk ξ i :=
    fun i ξ n => ⟨fun hn => hn.unique (hlink i ξ), fun hn => hn ▸ hlink i ξ⟩
  -- the matrix of the push-off
  have hSlk : ∀ i l, IsLinkingNumber (d i) ((H.map (TopCat.ofHom f)).hom (d l)) (S i l) := by
    obtain ⟨ε, ⟨φ, hφ, hφf⟩, hSε⟩ := (hf.and hS).exists
    intro i l
    refine .of_curves disjoint_compl_right R (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
      (IsSeifertMatrix.pushOff ν ε (fun s => (a l (Circle.exp s) : EuclideanSpace ℝ (Fin 3))))
      ((χ : C(F', F)).comp (a i)) (φ.comp (a l)) hR (hsm i)
      ((hsm l).add ((hν.comp (hsm l)).const_smul ε)) (fun s => hχ _) (fun s => hφ _) (had i) ?_
      (hSε i l)
    rw [← had l, homologyMap_curveClass]
    refine curveClass_eq_of_homotopic ?_
    exact hφf.comp (ContinuousMap.Homotopic.refl (a l))
  let e₀ : _root_.Module.Basis (Fin (2 * g)) ℤ (H.obj (TopCat.of ↥Fᶜ)) :=
    _root_.Module.Basis.ofEquivFun lk.toIntLinearEquiv
  have he₀ : ∀ l, lk (e₀ l) = Pi.single l 1 := fun l => by
    simp [e₀]
  have he : ∀ (e : _root_.Module.Basis (Fin (2 * g)) ℤ (H.obj (TopCat.of ↥Fᶜ))),
      (∀ i l, IsLinkingNumber (d i) (e l) (if i = l then 1 else 0)) →
        ∀ l, e l = lk.symm (Pi.single l 1) := fun e he l => by
    refine lk.injective ?_
    rw [lk.apply_symm_apply]
    funext i
    rw [← (hiff i (e l) _).1 (he i l), Pi.single_apply]
  -- the sections
  let P : Set E := {z | (p z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ}
  have hP : P = p ⁻¹' Y := rfl
  refine ⟨⟨S, hSlk, fun A hA => Matrix.ext fun i l => (hA i l).unique (hSlk i l)⟩,
    ⟨e₀, fun i l => (hiff i _ _).2 (by rw [he₀, Pi.single_apply]),
      fun e hdual => _root_.Module.Basis.eq_of_apply_eq fun l => ?_⟩, fun x hx => ?_,
    fun A hA => ?_⟩
  · rw [he e hdual l, AddEquiv.symm_apply_eq, he₀]
  · obtain ⟨n, hn, hrange, -⟩ := exists_translate_eq_component h.1 hYo s₀ hs₀ x hx
    refine ⟨(((t ^ n : E ≃ₜ E) : C(E, E)).comp s₀).comp (ψ : C(↥Fᶜ, Y)),
      fun y => congrArg Subtype.val (hn (ψ y)), ?_⟩
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_coe, ψ.surjective.range_comp]
    exact hrange
  obtain rfl : A = S := Matrix.ext fun i l => (hA i l).unique (hSlk i l)
  refine ⟨isUnit_seifertForm_fractionRing hdet, fun e hdual s hs u hu => ?_⟩
  -- a section is a translate of the chosen one
  let s' : C(Y, E) := s.comp (ψ.symm : C(Y, ↥Fᶜ))
  have hs' : ∀ y, p (s' y) = y := fun y => Subtype.ext (hs (ψ.symm y))
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨n, -, -, huniq⟩ := exists_translate_eq_component h.1 hYo s₀ hs₀ (s' y₀)
    (by rw [hs']; exact y₀.2)
  have hsn : s' = ((t ^ n : E ≃ₜ E) : C(E, E)).comp s₀ := huniq s' hs'
    ((isPreconnected_range s'.continuous).subset_connectedComponentIn ⟨y₀, rfl⟩
      (range_subset_iff.2 fun y => by rw [mem_preimage, hs']; exact y.2))
  obtain ⟨hsurj, hker, hval⟩ := hpres n u fun i => by
    rw [hu i, he e hdual i, ← hsn]
    show (H.map (TopCat.ofHom s)).hom (lk.symm _) =
      (H.map (TopCat.ofHom s')).hom (LK.symm (Pi.single i 1))
    rw [show TopCat.ofHom s' = (TopCat.isoOfHomeo ψ).inv ≫ TopCat.ofHom s from rfl, H.map_comp]
    rfl
  exact ⟨hsurj, hker, fun v w => (hBl _ _ _).1 ((hval v w _).2 rfl)⟩

end StandardForms.Blanchfield
