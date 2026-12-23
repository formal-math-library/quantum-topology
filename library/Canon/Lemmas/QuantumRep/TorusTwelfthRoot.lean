/-
The quantum representation of the torus at a primitive twelfth root of unity: its kernel on the
modular group is `±Γ(4)`, and the Dehn twist has order four.
-/
import Canon.Lemmas.QuantumRep.TorusModularKernel
import Canon.Lemmas.Skein.TorusSlopeSigns
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.QuantumRep.CableRadical
import Canon.Lemmas.QuantumRep.TwistPower

/-!
# The torus at a primitive twelfth root of unity

Let `A` be a complex number with `A² + A⁻² = 1`, a primitive twelfth root of unity.  The operator
space of the torus without marked points is the quotient of the skein algebra of the torus by
its radical, the skeins that vanish in every embedding into `ℝ³`.  This file shows that the
quantum representation of the torus sends the class of the diffeomorphism of a matrix `M` of
`SL(2, ℤ)` to the identity exactly when `M` is congruent to `1` or `-1` modulo `4`, and that the
Dehn twist acts with order `4`.

The argument for the matrices congruent to `±1` modulo `4`: the radical is a two-sided ideal
(`QuantumRep.mul_mem_radical_left`), and the square of the class of a slope curve is `1` modulo
the radical (`QuantumRep.mk_mul_mk_sub_one_mem_radical_torus`).  So modulo the radical the
classes of the slope curves form a family of involutions with the product-to-sum formula, and
the class of a slope is determined up to sign by the slope modulo `2`
(`Skein.TorusProductToSum.sub_mem_or_add_mem_of_reduce_eq`).  The sign is read off in the
standard embedding of the thickened torus into `ℝ³`, where the band over the curve of slope
`(p, q)` has the linking value `δ κ ^ (p q)` with `κ` of order `4`.  The classes of the slope
curves generate the skein algebra of the torus, and a diffeomorphism acts on it by an algebra
homomorphism.  The other matrices are detected by the linking functional
(`QuantumRep.rep_torus_slDiffeo_ne_one_of_linkingValue`).

## Main definitions

* `QuantumRep.puncturedEmptyDiffeomorph`: a manifold without marked points is diffeomorphic to
  its open subset of unmarked points.
* `QuantumRep.skeinAlgHom`: the action of a diffeomorphism of a marked surface on the skein
  algebra of the punctured surface, as a homomorphism of algebras.
* `QuantumRep.puncturedSlopeClass A p q`: the class of the curve of slope `(p, q)` in the skein
  algebra from which the operator space of the torus is made.

## Main results

* `QuantumRep.puncturedSlopeClass_mul_of_det_eq_one`: the product-to-sum formula.
* `QuantumRep.eq_top_of_pow_puncturedSlopeClass_mem`: the unit and the powers of the slope
  classes span.
* `QuantumRep.puncturedSlopeClass_sub_or_add_mem_radical`: slopes with the same parities have
  the same class up to sign modulo the radical.
* `QuantumRep.rep_torus_slDiffeo_eq_one_iff_forall_sub_mem_radical`: for every parameter, a
  matrix of `SL(2, ℤ)` acts trivially exactly when it fixes every slope class modulo the radical.
* `QuantumRep.rep_torus_slDiffeo_neg_one`: for every parameter, the elliptic involution acts
  trivially.
* `QuantumRep.rep_torus_slDiffeo_eq_one_iff`: the kernel on `SL(2, ℤ)` is `±Γ(4)`.
* `QuantumRep.orderOf_rep_torus_twist`: the Dehn twist acts with order `4`.
-/

open Set Function
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep

/-! ### A surface without marked points -/

section PuncturedEmpty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- Without marked points every point of the manifold lies in the punctured manifold. -/
theorem mem_punctured_empty {S : Type*} [TopologicalSpace S] (x : S) :
    x ∈ punctured (∅ : Set S) :=
  mem_punctured.2 (by rw [closure_empty]; exact notMem_empty x)

/-- The inclusion of the open subset of the points of a manifold outside an empty set of marked
points, as a diffeomorphism onto the manifold. -/
def puncturedEmptyDiffeomorph : ↥(punctured (∅ : Set S)) ≃ₘ^∞⟮I, I⟯ S where
  toFun := Subtype.val
  invFun x := ⟨x, mem_punctured_empty x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun x := by
    have h : ContMDiffAt I I ∞
        (fun y : S => ((⟨y, mem_punctured_empty y⟩ : ↥(punctured (∅ : Set S))) : S)) x :=
      contMDiffAt_id
    rw [contMDiffAt_iff_target] at h ⊢
    exact ⟨(continuous_id.subtype_mk _).continuousAt, h.2⟩

variable {I S}

/-- A framed link of the thickened punctured manifold whose shadow is a product `C × T` has the
underlying set `C' × T`, where `C'` is the set `C` seen in the punctured manifold. -/
theorem coe_eq_preimage_prod_of_shadow_eq {P : Set S}
    {K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)} {C : Set S} {T : Set ℝ}
    (h : shadow K = C ×ˢ T) :
    (K : Set (punctured P × ℝ)) = (Subtype.val ⁻¹' C) ×ˢ T := by
  have hinj : Injective (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
    Subtype.val_injective.prodMap injective_id
  ext x
  rw [← hinj.mem_set_image, ← shadow, h]
  rfl

end PuncturedEmpty

/-! ### Multiplicativity of the action of a diffeomorphism -/

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The homomorphism of the skein algebra of the punctured surface induced by `f × id`, for a
diffeomorphism `f` of the marked surface, as a homomorphism of algebras. -/
def skeinAlgHom {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ) :
    Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A →ₐ[ℂ]
      Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A :=
  Skein.SkeinAlgebra.mapAlgHom (contMDiff_puncturedHomeo f hf.2 hf.1.1.1)
    (puncturedHomeo f hf.2).injective (preserves_puncturedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2)

/-- The algebra homomorphism `QuantumRep.skeinAlgHom` is the homomorphism of skein modules
induced by `f × id`. -/
theorem skeinAlgHom_apply {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ)
    (y : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) :
    skeinAlgHom hf A y =
      Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo f hf.2) y :=
  rfl

end Action

/-! ### The skein algebra of the torus without marked points -/

section Torus

variable (A : ℂˣ)

/-- The isomorphism from the skein algebra of the torus without marked points, from which the
operator space is made, onto the skein algebra of the torus, induced by the inclusion. -/
def torusSkeinAlgEquiv :
    Skein.SkeinAlgebra
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) ℂ A ≃ₐ[ℂ]
      Skein.SkeinAlgebra Surface.torusOrientation ℂ A :=
  Skein.SkeinAlgebra.mapAlgEquiv
    (puncturedEmptyDiffeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (Surface.torusOrientation.restrictOpens_preserves (punctured (∅ : Set (Circle × Circle))))

/-- The class of the curve of slope `(p, q)` in the skein algebra of the torus without marked
points, from which the operator space is made. -/
def puncturedSlopeClass (p q : ℤ) :
    Skein.SkeinAlgebra
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) ℂ A :=
  Skein.curveClass (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))
    ℂ A (Subtype.val ⁻¹' Skein.torusCurve p q)

/-- The class of a framed link of the thickened torus whose shadow is the band of heights
`[-1, 1]` over the curve of slope `(p, q)` is the class of that slope. -/
theorem mk_eq_puncturedSlopeClass {p q : ℤ}
    {K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK : shadow K = Skein.torusCurve p q ×ˢ Icc (-1 : ℝ) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) ℂ A K =
      puncturedSlopeClass A p q :=
  (Skein.ThreadedDiagram.curveClass_eq_mk _ ℂ A (coe_eq_preimage_prod_of_shadow_eq hK)).symm

/-- The isomorphism onto the skein algebra of the torus sends the class of a coprime slope to
the class of the curve of that slope. -/
theorem torusSkeinAlgEquiv_puncturedSlopeClass {p q : ℤ} (h : IsCoprime p q) :
    torusSkeinAlgEquiv A (puncturedSlopeClass A p q) =
      Skein.curveClass Surface.torusOrientation ℂ A (Skein.torusCurve p q) := by
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc h
    (show (-1 : ℝ) < 1 by norm_num)
  have himg : (puncturedEmptyDiffeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :
      punctured (∅ : Set (Circle × Circle)) → Circle × Circle) ''
      (Subtype.val ⁻¹' Skein.torusCurve p q) = Skein.torusCurve p q :=
    image_preimage_eq_of_subset (f := (Subtype.val :
      punctured (∅ : Set (Circle × Circle)) → Circle × Circle))
      fun x _ => ⟨⟨x, mem_punctured_empty x⟩, rfl⟩
  have hmap := Skein.SkeinAlgebra.map_mk_ofSet_prod
    (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))
    Surface.torusOrientation ℂ A
    (puncturedEmptyDiffeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle)).contMDiff
    (puncturedEmptyDiffeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle)).injective
    (Surface.torusOrientation.restrictOpens_preserves (punctured (∅ : Set (Circle × Circle))))
    (C := Subtype.val ⁻¹' Skein.torusCurve p q) (T := Icc (-1 : ℝ) 1)
    ⟨K, coe_eq_preimage_prod_of_shadow_eq hK⟩
  rw [himg] at hmap
  have h1 : puncturedSlopeClass A p q = Skein.SkeinModule.mk (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) ℂ A
      (Skein.FramedLink.ofSet _ ((Subtype.val ⁻¹' Skein.torusCurve p q) ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← mk_eq_puncturedSlopeClass A hK, ← coe_eq_preimage_prod_of_shadow_eq hK,
      Skein.FramedLink.ofSet_coe]
  rw [h1]
  exact hmap.trans (Skein.ThreadedDiagram.curveClass_eq_mk Surface.torusOrientation ℂ A
    (Skein.coe_ofSet_torusCurve_prod_Icc h (show (-1 : ℝ) < 1 by norm_num))).symm

/-- Opposite slopes have the same class. -/
theorem puncturedSlopeClass_neg (p q : ℤ) :
    puncturedSlopeClass A (-p) (-q) = puncturedSlopeClass A p q := by
  unfold puncturedSlopeClass
  rw [Skein.torusCurve_neg_neg]

/-- **The product-to-sum formula.**  For `p s - q r = 1`, the product of the classes of the
slopes `(p, q)` and `(r, s)` is `A` times the class of the slope `(p + r, q + s)` plus `A⁻¹`
times the class of the slope `(p - r, q - s)`. -/
theorem puncturedSlopeClass_mul_of_det_eq_one {p q r s : ℤ} (h : p * s - q * r = 1) :
    puncturedSlopeClass A p q * puncturedSlopeClass A r s =
      (A : ℂ) • puncturedSlopeClass A (p + r) (q + s) +
        ((A⁻¹ : ℂˣ) : ℂ) • puncturedSlopeClass A (p - r) (q - s) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  apply (torusSkeinAlgEquiv A).injective
  rw [map_mul, map_add, map_smul, map_smul, torusSkeinAlgEquiv_puncturedSlopeClass A h1,
    torusSkeinAlgEquiv_puncturedSlopeClass A h2, torusSkeinAlgEquiv_puncturedSlopeClass A h3,
    torusSkeinAlgEquiv_puncturedSlopeClass A h4,
    Skein.curveClass_torusCurve_mul_of_det_eq_one ℂ A h]

/-- **The slope classes generate.**  A submodule of the skein algebra of the torus without
marked points that contains the unit and all powers of the classes of the coprime slopes is
everything. -/
theorem eq_top_of_pow_puncturedSlopeClass_mem
    (J : Submodule ℂ (Skein.SkeinAlgebra
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) ℂ A))
    (h1 : 1 ∈ J)
    (hJ : ∀ p q : ℤ, IsCoprime p q → ∀ g : ℕ, puncturedSlopeClass A p q ^ g ∈ J) : J = ⊤ := by
  obtain ⟨b, hb⟩ := Skein.exists_basis_torusPower ℂ A
  have hle : Submodule.span ℂ (range b) ≤
      J.comap ((torusSkeinAlgEquiv A).symm : _ →ₐ[ℂ] _).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hb]
    change (torusSkeinAlgEquiv A).symm (Skein.torusPower ℂ A i) ∈ J
    rcases i with _ | v
    · rw [show Skein.torusPower ℂ A none = 1 from rfl, map_one]
      exact h1
    · have hg : 0 < Int.gcd v.1.1 v.1.2 := v.2.gcd_pos
      have hcop : IsCoprime (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ))
          (v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ)) :=
        Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
      have he : Skein.torusPower ℂ A (some v) =
          torusSkeinAlgEquiv A (puncturedSlopeClass A (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ))
            (v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ)) ^ Int.gcd v.1.1 v.1.2) := by
        rw [map_pow, torusSkeinAlgEquiv_puncturedSlopeClass A hcop]
        rfl
      rw [he, AlgEquiv.symm_apply_apply]
      exact hJ _ _ hcop _
  refine eq_top_iff.2 fun y _ => ?_
  have hy : torusSkeinAlgEquiv A y ∈ Submodule.span ℂ (range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  have h2 := hle hy
  rw [Submodule.mem_comap] at h2
  change (torusSkeinAlgEquiv A).symm (torusSkeinAlgEquiv A y) ∈ J at h2
  rwa [AlgEquiv.symm_apply_apply] at h2

/-- The image of a coprime pair under a matrix of `SL(2, ℤ)` is coprime. -/
theorem isCoprime_specialLinearGroup_apply (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) {p q : ℤ}
    (hpq : IsCoprime p q) :
    IsCoprime (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rwa [Matrix.det_fin_two] at h
  obtain ⟨u, v, huv⟩ := hpq
  refine ⟨u * M.1 1 1 - v * M.1 1 0, v * M.1 0 0 - u * M.1 0 1, ?_⟩
  linear_combination (u * p + v * q) * hdet + huv

/-- The diffeomorphism of the torus attached to a matrix `M` of `SL(2, ℤ)` sends the class of a
coprime slope `(p, q)` to the class of the image of `(p, q)` under `M`. -/
theorem skeinAlgHom_slDiffeo_puncturedSlopeClass (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {p q : ℤ} (hpq : IsCoprime p q) :
    skeinAlgHom (Torus.slDiffeo Surface.torusOrientation M).2 A (puncturedSlopeClass A p q) =
      puncturedSlopeClass A (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) := by
  have hpq' := isCoprime_specialLinearGroup_apply M hpq
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq
    (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨K', hK'⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq'
    (show (-1 : ℝ) < 1 by norm_num)
  rw [← mk_eq_puncturedSlopeClass A hK, ← mk_eq_puncturedSlopeClass A hK', skeinAlgHom_apply]
  refine skeinMap_mk (Torus.slDiffeo Surface.torusOrientation M).2 A ?_
  rw [hK, hK', image_slDiffeo_torusCurve_prod_Icc]

/-- A matrix `M` of `SL(2, ℤ)` congruent to `1` or `-1` modulo `4` preserves the parities of the
entries of an integer pair `(p, q)` and the product `p q` modulo `4`. -/
theorem apply_of_mem_gamma_four {M : SL(2, ℤ)}
    (hM : M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4) (p q : ℤ) :
    (M.1 0 0 * p + M.1 0 1 * q) % 2 = p % 2 ∧ (M.1 1 0 * p + M.1 1 1 * q) % 2 = q % 2 ∧
      (((M.1 0 0 * p + M.1 0 1 * q) * (M.1 1 0 * p + M.1 1 1 * q) : ℤ) : ZMod 4) =
        ((p * q : ℤ) : ZMod 4) := by
  have key : ∀ (a b c d e : ℤ), (e = 1 ∨ e = -1) → (4 : ℤ) ∣ a - e → (4 : ℤ) ∣ b →
      (4 : ℤ) ∣ c → (4 : ℤ) ∣ d - e →
      (a * p + b * q) % 2 = p % 2 ∧ (c * p + d * q) % 2 = q % 2 ∧
        (((a * p + b * q) * (c * p + d * q) : ℤ) : ZMod 4) = ((p * q : ℤ) : ZMod 4) := by
    rintro a b c d e he ⟨k, hk⟩ ⟨l, hl⟩ ⟨m, hm⟩ ⟨n, hn⟩
    have ha : a = e + 4 * k := by linarith
    have hd : d = e + 4 * n := by linarith
    have h1 : a * p + b * q = e * p + 4 * (k * p + l * q) := by rw [ha, hl]; ring
    have h2 : c * p + d * q = e * q + 4 * (m * p + n * q) := by rw [hd, hm]; ring
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      generalize k * p + l * q = t
      rcases he with rfl | rfl <;> omega
    · rw [h2]
      generalize m * p + n * q = t
      rcases he with rfl | rfl <;> omega
    · rw [h1, h2, ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine ⟨-(e * p * (m * p + n * q) + e * q * (k * p + l * q) +
        4 * (k * p + l * q) * (m * p + n * q)), ?_⟩
      linear_combination (-(p * q)) * hee
  rcases hM with hM | hM
  · rw [CongruenceSubgroup.Gamma_mem] at hM
    obtain ⟨h00, h01, h10, h11⟩ := hM
    refine key _ _ _ _ 1 (Or.inl rfl) ?_ ?_ ?_ ?_
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M.1 0 0) 4).1 (by rw [h00]; simp)
      exact_mod_cast this
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M.1 0 1) 4).1 h01
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M.1 1 0) 4).1 h10
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M.1 1 1) 4).1 (by rw [h11]; simp)
      exact_mod_cast this
  · rw [CongruenceSubgroup.Gamma_mem] at hM
    obtain ⟨h00, h01, h10, h11⟩ := hM
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at h00 h01 h10 h11
    refine key _ _ _ _ (-1) (Or.inr rfl) ?_ ?_ ?_ ?_
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (M.1 0 0) 4).1
        (by rw [Int.cast_neg, Int.cast_one, ← h00, neg_neg])
      exact_mod_cast this
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M.1 0 1) 4).1 (neg_eq_zero.1 h01)
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M.1 1 0) 4).1 (neg_eq_zero.1 h10)
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (M.1 1 1) 4).1
        (by rw [Int.cast_neg, Int.cast_one, ← h11, neg_neg])
      exact_mod_cast this

/-- In an algebra, a submodule stable under left and right multiplication contains
`a ^ g - b ^ g` as soon as it contains `a - b`. -/
theorem pow_sub_pow_mem_of_sub_mem {K : Type*} [Ring K] [Algebra ℂ K] {J : Submodule ℂ K}
    (hJ : ∀ y ∈ J, ∀ z : K, y * z ∈ J ∧ z * y ∈ J) {a b : K} (h : a - b ∈ J) (g : ℕ) :
    a ^ g - b ^ g ∈ J := by
  induction g with
  | zero => simp
  | succ g ih =>
    have e : a ^ (g + 1) - b ^ (g + 1) = a ^ g * (a - b) + (a ^ g - b ^ g) * b := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    rw [e]
    exact J.add_mem (hJ _ h _).2 (hJ _ ih _).1

/-- A complex number `A` with `A² + A⁻² = 1` satisfies `A ^ 6 = -1`. -/
theorem pow_six_eq_neg_one_of_sq_add_sq (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    (A : ℂ) ^ 6 = -1 := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  linear_combination ((A : ℂ) ^ 2 + 1) * (A : ℂ) ^ 2 * hA -
    ((A : ℂ) ^ 2 + 1) * ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAA

/-- A complex number `A` with `A² + A⁻² = 1` is a twelfth root of unity. -/
theorem pow_twelve_eq_one_of_sq_add_sq (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    A ^ 12 = 1 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, show (12 : ℕ) = 6 * 2 from rfl, pow_mul,
    pow_six_eq_neg_one_of_sq_add_sq A hA]
  norm_num

/-- **The square of a slope class.**  When `A² + A⁻² = 1`, the square of the class of a coprime
slope is `1` modulo the radical. -/
theorem puncturedSlopeClass_mul_self_sub_one_mem_radical
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) {p q : ℤ} (h : IsCoprime p q) :
    puncturedSlopeClass A p q * puncturedSlopeClass A p q - 1 ∈
      radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A := by
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc h
    (show (-1 : ℝ) < 1 by norm_num)
  have hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1 := by
    rw [show -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -1 by linear_combination -hA]
    norm_num
  rw [← mk_eq_puncturedSlopeClass A hK]
  exact mk_mul_mk_sub_one_mem_radical_torus (pow_twelve_eq_one_of_sq_add_sq A hA) hδ h
    Surface.torusOrientation hK

/-- **Slopes modulo two.**  When `A² + A⁻² = 1`, the classes of two coprime slopes with the same
parities of entries agree up to sign modulo the radical. -/
theorem puncturedSlopeClass_sub_or_add_mem_radical
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) {p q p' q' : ℤ} (hpq : IsCoprime p q)
    (hpq' : IsCoprime p' q') (hp : p' % 2 = p % 2) (hq : q' % 2 = q % 2) :
    puncturedSlopeClass A p' q' - puncturedSlopeClass A p q ∈
        radical (Skein.thickenedOrientation
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A ∨
      puncturedSlopeClass A p' q' + puncturedSlopeClass A p q ∈
        radical (Skein.thickenedOrientation
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A :=
  Skein.TorusProductToSum.sub_mem_or_add_mem_of_reduce_eq
    (J := radical (Skein.thickenedOrientation
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A)
    (fun _ hy z => ⟨mul_mem_radical_right z hy, mul_mem_radical_left z hy⟩)
    (show (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 by simp) hA (show (3 : ℂ) ≠ 0 by norm_num)
    (x := fun v : ℤ × ℤ => puncturedSlopeClass A v.1 v.2)
    (fun v => puncturedSlopeClass_neg A v.1 v.2)
    (fun _ _ hd => puncturedSlopeClass_mul_of_det_eq_one A hd)
    (fun _ hv => puncturedSlopeClass_mul_self_sub_one_mem_radical A hA hv)
    (v := (p, q)) (v' := (p', q')) hpq hpq' (Prod.ext hp hq)

/-- **Matrices congruent to `±1` modulo `4` fix the slope classes modulo the radical.**  Let
`A² + A⁻² = 1`.  For a matrix `M` of `SL(2, ℤ)` congruent to `1` or `-1` modulo `4` and a coprime
slope `(p, q)`, the classes of the image of `(p, q)` under `M` and of `(p, q)` agree modulo the
radical: they agree up to sign, and they have the same non-zero linking value in the standard
embedding of the thickened torus into `ℝ³`. -/
theorem puncturedSlopeClass_sub_mem_radical (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4)
    {p q : ℤ} (hpq : IsCoprime p q) :
    puncturedSlopeClass A (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) -
        puncturedSlopeClass A p q ∈
      radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A := by
  have hA12 := pow_twelve_eq_one_of_sq_add_sq A hA
  have hpq' := isCoprime_specialLinearGroup_apply M hpq
  obtain ⟨hp2, hq2, hmod⟩ := apply_of_mem_gamma_four hM p q
  rcases puncturedSlopeClass_sub_or_add_mem_radical A hA hpq hpq' hp2 hq2 with h | h
  · exact h
  · exfalso
    obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq
      (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨K', hK'⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq'
      (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨N, hN⟩ := exists_framedLink_coe_eq_image_shadow
      Skein.TorusChart.contMDiff_thickTorusEmbedding
      Skein.TorusChart.injective_thickTorusEmbedding
      Skein.TorusChart.preserves_thickTorusEmbedding K
    obtain ⟨N', hN'⟩ := exists_framedLink_coe_eq_image_shadow
      Skein.TorusChart.contMDiff_thickTorusEmbedding
      Skein.TorusChart.injective_thickTorusEmbedding
      Skein.TorusChart.preserves_thickTorusEmbedding K'
    rw [← mk_eq_puncturedSlopeClass A hK, ← mk_eq_puncturedSlopeClass A hK',
      ← relations_eq_radical Surface.torusOrientation A (fun _ => 0) (fun _ => 0)] at h
    have hQ : OperatorSpace.mk Surface.torusOrientation ∅ A (fun _ => 0) (fun _ => 0) K' +
        OperatorSpace.mk Surface.torusOrientation ∅ A (fun _ => 0) (fun _ => 0) K = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 h
    have hval := congrArg (OperatorSpace.embeddingFunctional (fun _ => 0) (fun _ => 0)
      Skein.TorusChart.contMDiff_thickTorusEmbedding
      Skein.TorusChart.injective_thickTorusEmbedding
      Skein.TorusChart.preserves_thickTorusEmbedding (Skein.linkingFunctional ℂ A hA12)) hQ
    rw [map_add, map_zero, OperatorSpace.embeddingFunctional_mk _ _ _ _ _ _ K' hN',
      OperatorSpace.embeddingFunctional_mk _ _ _ _ _ _ K hN, Skein.linkingFunctional_mk,
      Skein.linkingFunctional_mk, linkingValue_of_coe_eq_torusCurve hpq' (hN'.trans (by rw [hK'])),
      linkingValue_of_coe_eq_torusCurve hpq (hN.trans (by rw [hK])), hmod] at hval
    have hδ := loopValue_ne_zero_of_pow_twelve hA12
    have hκ : (-(A : ℂ) ^ 3) ^ ((p * q : ℤ) : ZMod 4).val ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero 3 A.ne_zero))
    refine mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℂ)) hδ) hκ ?_
    linear_combination hval

/-- **A criterion for trivial action on the torus.**  For every parameter `A`, the quantum
representation of the torus sends the class of the diffeomorphism of a matrix `M` of `SL(2, ℤ)`
to the identity exactly when, for every coprime slope `(p, q)`, the classes of the image of
`(p, q)` under `M` and of `(p, q)` agree modulo the radical. -/
theorem rep_torus_slDiffeo_eq_one_iff_forall_sub_mem_radical
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) (M : SL(2, ℤ)) :
    rep Surface.torusOrientation ∅ A c d
        (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)) = 1 ↔
      ∀ p q : ℤ, IsCoprime p q →
        puncturedSlopeClass A (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) -
            puncturedSlopeClass A p q ∈
          radical (Skein.thickenedOrientation
            (Surface.torusOrientation.restrictOpens
              (punctured (∅ : Set (Circle × Circle))))) A := by
  constructor
  · intro h p q hpq
    have hpq' := isCoprime_specialLinearGroup_apply M hpq
    obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq
      (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨K', hK'⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq'
      (show (-1 : ℝ) < 1 by norm_num)
    have hrep := rep_mk_of_shadow (A := A) (c := c) (preservesColours_empty d _)
      (Torus.slDiffeo Surface.torusOrientation M) rfl
      (show shadow K' = Prod.map ((Torus.slDiffeo Surface.torusOrientation M :
        Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))) :
          Circle × Circle ≃ₜ Circle × Circle) id '' shadow K by
        rw [hK, hK', image_slDiffeo_torusCurve_prod_Icc])
    rw [h] at hrep
    have hq : OperatorSpace.mk Surface.torusOrientation ∅ A c d K' =
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K := hrep.symm
    have hmem := (Submodule.Quotient.eq _).1 hq
    rw [relations_eq_radical, mk_eq_puncturedSlopeClass A hK,
      mk_eq_puncturedSlopeClass A hK'] at hmem
    exact hmem
  · intro h
    have hI : ∀ y ∈ radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A,
        ∀ z, y * z ∈ radical (Skein.thickenedOrientation
            (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A ∧
          z * y ∈ radical (Skein.thickenedOrientation
            (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A :=
      fun _ hy z => ⟨mul_mem_radical_right z hy, mul_mem_radical_left z hy⟩
    have htop : (radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens
          (punctured (∅ : Set (Circle × Circle))))) A).comap
        ((skeinAlgHom (Torus.slDiffeo Surface.torusOrientation M).2 A).toLinearMap -
          LinearMap.id) = ⊤ := by
      refine eq_top_of_pow_puncturedSlopeClass_mem A _ ?_ fun p q hpq g => ?_
      · rw [Submodule.mem_comap, LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_one,
          LinearMap.id_apply, sub_self]
        exact zero_mem _
      · rw [Submodule.mem_comap, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
          LinearMap.id_apply, map_pow, skeinAlgHom_slDiffeo_puncturedSlopeClass A M hpq]
        exact pow_sub_pow_mem_of_sub_mem hI (h p q hpq) g
    refine linearEquiv_operatorSpace_ext fun L => ?_
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image (Torus.slDiffeo Surface.torusOrientation M).2 L
    rw [rep_mk_of_shadow (preservesColours_empty d _) (Torus.slDiffeo Surface.torusOrientation M)
      rfl hL']
    change OperatorSpace.mk Surface.torusOrientation ∅ A c d L' =
      OperatorSpace.mk Surface.torusOrientation ∅ A c d L
    refine (Submodule.Quotient.eq _).2 ?_
    rw [relations_eq_radical, ← skeinMap_mk (Torus.slDiffeo Surface.torusOrientation M).2 A hL',
      ← skeinAlgHom_apply (Torus.slDiffeo Surface.torusOrientation M).2]
    have hmem : Skein.SkeinModule.mk (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) ℂ A L ∈
        (radical (Skein.thickenedOrientation
          (Surface.torusOrientation.restrictOpens
            (punctured (∅ : Set (Circle × Circle))))) A).comap
        ((skeinAlgHom (Torus.slDiffeo Surface.torusOrientation M).2 A).toLinearMap -
          LinearMap.id) := by
      rw [htop]
      exact Submodule.mem_top
    exact hmem

/-- **The elliptic involution acts trivially.**  For every parameter `A`, the quantum
representation of the torus sends the class of the diffeomorphism of the matrix `-1`, the
elliptic involution `(z, w) ↦ (z⁻¹, w⁻¹)`, to the identity: it sends the curve of slope `(p, q)`
to the curve of slope `(-p, -q)`, which is the same curve. -/
theorem rep_torus_slDiffeo_neg_one
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation (-1))) = 1 := by
  rw [rep_torus_slDiffeo_eq_one_iff_forall_sub_mem_radical]
  intro p q _
  have e : puncturedSlopeClass A ((-1 : SL(2, ℤ)).1 0 0 * p + (-1 : SL(2, ℤ)).1 0 1 * q)
      ((-1 : SL(2, ℤ)).1 1 0 * p + (-1 : SL(2, ℤ)).1 1 1 * q) = puncturedSlopeClass A p q := by
    rw [← puncturedSlopeClass_neg A p q]
    congr 1 <;> simp
  rw [e, sub_self]
  exact zero_mem _

/-- **Matrices congruent to `±1` modulo `4` act trivially.**  Let `A² + A⁻² = 1`, so that `A` is
a primitive twelfth root of unity.  Then the quantum representation of the torus sends the class
of the diffeomorphism of every matrix of `SL(2, ℤ)` congruent to `1` or `-1` modulo `4` to the
identity. -/
theorem rep_torus_slDiffeo_eq_one_of_mem_gamma_four
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) {M : SL(2, ℤ)}
    (hM : M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4) :
    rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)) = 1 :=
  (rep_torus_slDiffeo_eq_one_iff_forall_sub_mem_radical A c d M).2 fun _ _ hpq =>
    puncturedSlopeClass_sub_mem_radical A hA hM hpq

/-- **The kernel on the modular group at a primitive twelfth root of unity.**  Let
`A² + A⁻² = 1`.  The quantum representation of the torus sends the class of the diffeomorphism of
a matrix `M` of `SL(2, ℤ)` to the identity exactly when `M` is congruent to `1` or to `-1`
modulo `4`: when `M` or `-M` lies in the principal congruence subgroup `Γ(4)`. -/
theorem rep_torus_slDiffeo_eq_one_iff (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) (M : SL(2, ℤ)) :
    rep Surface.torusOrientation ∅ A c d
        (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)) = 1 ↔
      M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4 := by
  have hA12 := pow_twelve_eq_one_of_sq_add_sq A hA
  have hA6 : (A : ℂ) ^ 6 ≠ 1 := by
    rw [pow_six_eq_neg_one_of_sq_add_sq A hA]
    norm_num
  refine ⟨fun h => ?_, rep_torus_slDiffeo_eq_one_of_mem_gamma_four A hA c d⟩
  by_contra hcon
  rw [not_or] at hcon
  exact rep_torus_slDiffeo_ne_one_of_linkingValue c d (Skein.linkingFunctional ℂ A hA12) hA12 hA6
    (Skein.linkingFunctional_mk ℂ A hA12) hcon.1 hcon.2 h

/-- **The Dehn twist of the torus has order four at a primitive twelfth root of unity.**  Let
`A² + A⁻² = 1`.  Then the quantum representation of the torus sends the class of the Dehn twist
`(z, w) ↦ (z * w, w)` to an automorphism of the operator space of order exactly `4`. -/
theorem orderOf_rep_torus_twist (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    orderOf (rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)))) = 4 := by
  have hA12 := pow_twelve_eq_one_of_sq_add_sq A hA
  have hA6 : (A : ℂ) ^ 6 ≠ 1 := by
    rw [pow_six_eq_neg_one_of_sq_add_sq A hA]
    norm_num
  have hpow : ∀ k : ℕ, rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ k =
      rep Surface.torusOrientation ∅ A c d
        ((QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
          Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ k) := fun k =>
    (map_pow (repHom Surface.torusOrientation ∅ A c d (preservesColours_empty d)) _ k).symm
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm4 hm0 => ?_⟩
  · have e : ((QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ 4) =
        QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation (Torus.twistMatrix ^ 4)) := by
      rw [map_pow]
      rfl
    rw [hpow, e]
    refine rep_torus_slDiffeo_eq_one_of_mem_gamma_four A hA c d (Or.inl ?_)
    rw [CongruenceSubgroup.Gamma_mem, twistMatrix_pow]
    refine ⟨by simp, ?_, by simp, by simp⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Nat.cast_ofNat, Int.cast_ofNat]
    rfl
  · rw [hpow]
    exact rep_torus_twist_pow_ne_one_of_linkingValue hA12 hA6 (by omega) c d
      (Skein.linkingFunctional ℂ A hA12) (Skein.linkingFunctional_mk ℂ A hA12)

end Torus

end QuantumRep
