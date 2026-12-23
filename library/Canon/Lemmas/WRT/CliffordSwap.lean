/-
The exchange of the two solid tori bounded by the Clifford torus.
-/
import Canon.Lemmas.Export.TQFT.CliffordTorus
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.LensSkein.TorusFlip
import Canon.Lemmas.WRT.CliffordLongitude

/-!
# The symmetric pairing of the first solid torus

The map `(z₁, z₂) ↦ (z₂, z₁)` of the 3-sphere exchanges the two solid tori bounded by the Clifford
torus.  So the Hopf pairing gives a symmetric bilinear form on the skein module of the first one and
on the space of the splitting.  On the cores coloured by the Chebyshev polynomials it has the matrix
`(-1)^(i+j) [(i+1)(j+1)]`.

## Main definitions and results

* `WRT.Clifford.swapDiffeomorph`: the diffeomorphism of the two solid tori.
* `WRT.Clifford.swapForm`: the bilinear form on skeins, with `WRT.Clifford.swapForm_comm`.
* `WRT.Clifford.spaceForm`: the form on the space of the splitting, which is not degenerate.
* `WRT.Clifford.smul_spaceForm_colour`: its matrix on the coloured cores.
-/

open scoped Manifold ContDiff
open Metric Module Set Function Polynomial Skein FurtherNotions

noncomputable section

namespace WRT

namespace Clifford

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The exchange of the two complex coordinates on the 3-sphere. -/
def swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨exchange x, exchange_mem_sphere x.2⟩

/-- The exchange is an involution. -/
theorem swap_swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : swap (swap x) = x :=
  Subtype.ext (exchange_exchange _)

/-- The exchange is smooth. -/
theorem contMDiff_swap : ContMDiff (𝓡 3) (𝓡 3) ∞ swap :=
  ContMDiff.codRestrict_sphere (contDiff_exchange.contMDiff.comp (contMDiff_coe_sphere (m := ∞))) _

/-- On the collar the exchange flips the torus and the heights. -/
theorem swap_bicollar (q : (Circle × Circle) × ℝ) :
    swap (bicollar q) = bicollar (torusFlip 0 1 1 0 q) := by
  have h1 : weight (-q.2) = 1 - weight q.2 := by
    rw [weight, weight, neg_sq, neg_div]
    ring
  refine Subtype.ext ?_
  ext i
  fin_cases i <;>
    simp [swap, exchange, bicollar, Complex.spherePair, torusFlip, Torus.linMap, h1]

/-- The exchange preserves an orientation of the sphere that the collar preserves. -/
theorem preserves_swap {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o bicollar) :
    o.Preserves o swap := by
  have hl : ∀ x ∈ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ swap x := fun x _ =>
    (Diffeomorph.isLocalDiffeomorph ⟨⟨swap, swap, swap_swap, swap_swap⟩, contMDiff_swap,
      contMDiff_swap⟩ :) x
  have hc : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (Subtype.preconnectedSpace
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)).isPreconnected_univ
  have hb := isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (n := ∞) (by simp)
  refine fun x => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hc hl (mem_univ (bicollar ((1, 1), 0))) ?_ (mem_univ x)
  refine Manifold.Orientation.PreservesAt.of_comp_right (ho _) ?_
    (contMDiff_swap.mdifferentiable (by simp) _) (hb _)
  rw [show swap ∘ bicollar = bicollar ∘ torusFlip 0 1 1 0 from funext swap_bicollar]
  exact (ho _).comp (preserves_torusFlip (by norm_num) _) (hb _)
    ((contMDiff_torusFlip 0 1 1 0).mdifferentiable (by simp) _)

variable {s : HeegaardSplitting Surface.torusOrientation 1} (hl : s.lower = lower)
  (hb : s.bicollar = bicollar)

/-- The exchange of the two solid tori of a splitting along the Clifford torus. -/
def swapDiffeomorph (hl : s.lower = lower) (hb : s.bicollar = bicollar) :
    s.lower ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ s.upper where
  toFun x := ⟨swap x, (upper_eq s hl hb).symm ▸ (hl ▸ x.2 : (x : sphere _ _) ∈ lower)⟩
  invFun y := ⟨swap y, hl.symm ▸ (upper_eq s hl hb ▸ y.2 : (y : sphere _ _) ∈ upper)⟩
  left_inv x := Subtype.ext (swap_swap x)
  right_inv y := Subtype.ext (swap_swap y)
  contMDiff_toFun := contMDiff_of_coe_eq (fun _ => rfl) (contMDiff_swap.comp contMDiff_subtype_val)
  contMDiff_invFun := contMDiff_of_coe_eq (fun _ => rfl) (contMDiff_swap.comp contMDiff_subtype_val)

/-- The exchange of the two solid tori preserves orientation. -/
theorem preserves_swapDiffeomorph :
    s.lowerOrientation.Preserves s.upperOrientation (swapDiffeomorph hl hb) :=
  preserves_of_coe_eq s.preserves_upper (fun _ => rfl)
    (contMDiff_swap.comp contMDiff_subtype_val) fun x =>
      (preserves_swap (hb ▸ s.preserves) _).comp (s.preserves_lower x)
        (contMDiff_swap.mdifferentiable (by simp) _)
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)

/-- The points of a link moved to the other solid torus. -/
theorem image_val_map_swapDiffeomorph (L : FramedLink (𝓡 3) s.lower) :
    Subtype.val '' ((L.map (swapDiffeomorph hl hb) : FramedLink (𝓡 3) s.upper) : Set s.upper) =
      swap '' (Subtype.val '' (L : Set s.lower)) := by
  have hi : Injective (swapDiffeomorph hl hb) := (swapDiffeomorph hl hb).injective
  rw [FramedLink.coe_map (swapDiffeomorph hl hb).contMDiff hi (preserves_swapDiffeomorph hl hb),
    image_image, image_image]
  rfl

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The pairing of two skeins of the first solid torus, the second moved to the other one. -/
def swapForm : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
    SkeinModule s.orientation R A :=
  (BHMVSpace.hopfPairing s R A).compl₂
    (SkeinModule.map s.lowerOrientation s.upperOrientation R A (swapDiffeomorph hl hb))

/-- The value of the form at a link. -/
theorem swapForm_mk (u : SkeinModule s.lowerOrientation R A) (L : FramedLink (𝓡 3) s.lower) :
    swapForm hl hb R A u (SkeinModule.mk s.lowerOrientation R A L) =
      BHMVSpace.hopfPairing s R A u (SkeinModule.mk s.upperOrientation R A
        (L.map (swapDiffeomorph hl hb))) := by
  have hi : Injective (swapDiffeomorph hl hb) := (swapDiffeomorph hl hb).injective
  exact congrArg (BHMVSpace.hopfPairing s R A u) (SkeinModule.map_mk
    (swapDiffeomorph hl hb).contMDiff hi (preserves_swapDiffeomorph hl hb) L)

/-- A diffeomorphism of the sphere does nothing to its skeins. -/
theorem map_swap (x : SkeinModule s.orientation R A) (hb : s.bicollar = bicollar) :
    SkeinModule.map s.orientation s.orientation R A swap x = x := by
  obtain ⟨f, -, -, hf, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  have hx : f x • SkeinModule.mk s.orientation R A ∅ = x := f.injective (by
    rw [map_smul, hf, smul_eq_mul, mul_one])
  rw [← hx, map_smul, SkeinModule.map_mk contMDiff_swap
    (LeftInverse.injective swap_swap) (preserves_swap (hb ▸ s.preserves)), FramedLink.map_empty]

/-- The pairing is symmetric. -/
theorem swapForm_comm (u w : SkeinModule s.lowerOrientation R A) :
    swapForm hl hb R A u w = swapForm hl hb R A w u := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := swapForm hl hb R A) (g' := (swapForm hl hb R A).flip) fun L =>
      SkeinModule.hom_ext _ R A fun L' => ?_) u) w
  have hd : Disjoint (range (Subtype.val : s.lower → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (range (Subtype.val : s.upper → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact s.isSplittingCollar.disjoint
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
    Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
    s.preserves_upper hd L (L'.map (swapDiffeomorph hl hb))
  rw [LinearMap.flip_apply, swapForm_mk, swapForm_mk, s.isUnionPairing_hopfPairing R A L _ K hK,
    ← map_swap R A (SkeinModule.mk _ R A K) hb, SkeinModule.map_mk contMDiff_swap
      (LeftInverse.injective swap_swap) (preserves_swap (hb ▸ s.preserves))]
  refine (s.isUnionPairing_hopfPairing R A L' _ _ ?_).symm
  rw [FramedLink.coe_map contMDiff_swap (LeftInverse.injective swap_swap)
    (preserves_swap (hb ▸ s.preserves)), hK, image_val_map_swapDiffeomorph,
    image_val_map_swapDiffeomorph, image_union, union_comm]
  congr 1
  rw [image_image]
  simp only [swap_swap, image_id']

/-- The pairing with a skein of the collar is the value of the flipped skein on the other side. -/
theorem swapForm_collarAction
    (y : SkeinModule (thickenedOrientation Surface.torusOrientation) R A)
    (u : SkeinModule s.lowerOrientation R A) :
    swapForm hl hb R A u
        (BHMVSpace.collarAction s R A y (SkeinModule.mk s.lowerOrientation R A ∅)) =
      BHMVSpace.hopfPairing s R A (BHMVSpace.collarAction s R A
        (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (torusFlip 0 1 1 0) y) u)
        (SkeinModule.mk s.upperOrientation R A ∅) := by
  have := s.compactSpace
  have hdet : (0 : ℤ) * 0 - 1 * 1 = -1 := by norm_num
  have hc := contMDiff_torusFlip 0 1 1 0
  have hj := injective_torusFlip hdet
  have hp := preserves_torusFlip hdet
  induction y using SkeinModule.induction_on with
  | hmk K =>
    obtain ⟨M, hM⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
      s.coe_collar K (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
    have h1 := s.isCollarAction_collarAction R A K ∅ M
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hM
    have h2 := SkeinModule.map_mk (R := R) (A := A) hc hj hp K
    have hF := FramedLink.coe_map hc hj hp K
    refine (congrArg (swapForm hl hb R A u) h1).trans ((swapForm_mk hl hb R A u M).trans
      (Eq.trans ?_ (congrArg (fun z => BHMVSpace.hopfPairing s R A
        (BHMVSpace.collarAction s R A z u) (SkeinModule.mk s.upperOrientation R A ∅)) h2.symm)))
    refine (s.isSplittingCollar.isCollarAction_adjoint_empty s.preserves_lower s.preserves_upper
      s.coe_collar (s.isCollarAction_collarAction R A) (s.isUnionPairing_hopfPairing R A) ?_
      u).symm
    rw [image_val_map_swapDiffeomorph, hM, FramedLink.coe_empty, union_empty, hF, image_image,
      image_image, image_image]
    refine image_congr fun q _ => ?_
    show swap (s.collar q) = _
    rw [s.coe_collar, hb, swap_bicollar]
    simp only [torusFlip]
    congr 2
    simp [lowerCollar, upperCollar, neg_div]
  | hadd y z hy hz =>
    simp only [map_add, LinearMap.add_apply, hy, hz]
  | hsmul r y hy =>
    simp only [map_smul, LinearMap.smul_apply, hy]

/-- The kernel of the Hopf pairing is that of the form. -/
theorem ker_swapForm : LinearMap.ker (swapForm hl hb R A) = BHMVSpace.kernel s R A := by
  ext u
  refine ⟨fun h => LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_), fun h => ?_⟩
  · obtain ⟨w, rfl⟩ := (SkeinModule.mapEquiv (R := R) (A := A) (swapDiffeomorph hl hb)
      (preserves_swapDiffeomorph hl hb)).surjective v
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 h) w
  · exact LinearMap.mem_ker.2 (LinearMap.ext fun w => LinearMap.congr_fun (LinearMap.mem_ker.1 h) _)

/-- The form on the space of the splitting. -/
def spaceForm : BHMVSpace s R A →ₗ[R] BHMVSpace s R A →ₗ[R] SkeinModule s.orientation R A :=
  (swapForm hl hb R A).liftQ₂ (BHMVSpace.kernel s R A) (BHMVSpace.kernel s R A)
    (ker_swapForm hl hb R A).ge ((ker_swapForm hl hb R A).ge.trans_eq
      (congrArg LinearMap.ker (LinearMap.ext₂ (swapForm_comm hl hb R A))))

/-- The form on the space is not degenerate. -/
theorem ker_spaceForm : LinearMap.ker (spaceForm hl hb R A) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [← ker_swapForm hl hb]
  exact LinearMap.mem_ker.2 (LinearMap.ext fun w =>
    LinearMap.congr_fun (LinearMap.mem_ker.1 hv) (BHMVSpace.mk s R A w))

open Export.CliffordTorus (colour colour_zero meridian_colour sub_mul_eval_S)

variable {R A}

/-- Two skeins with one vector have the same pairings. -/
theorem hopfPairing_congr {u u' : SkeinModule s.lowerOrientation R A}
    (h : BHMVSpace.mk s R A u = BHMVSpace.mk s R A u') :
    BHMVSpace.hopfPairing s R A u = BHMVSpace.hopfPairing s R A u' := by
  have h1 := LinearMap.mem_ker.1 ((Submodule.Quotient.eq _).1 h)
  rwa [map_sub, sub_eq_zero] at h1

/-- The eigenvalue of the meridian at the colour `n`. -/
def meridianEigenvalue (A : Rˣ) (n : ℤ) : R :=
  -(((A ^ (2 * (n + 1)) : Rˣ) : R) + ((A ^ (-(2 * (n + 1))) : Rˣ) : R))

include hl hb in
/-- The pairing of a polynomial of the meridian at a coloured core with the empty link. -/
theorem hopfPairing_aeval_meridian {n : ℤ} {u : SkeinModule s.lowerOrientation R A}
    (hu : BHMVSpace.mk s R A u = colour s A n) (P : R[X]) :
    BHMVSpace.hopfPairing s R A (BHMVSpace.collarAction s R A
        (aeval (R := R) (A := SkeinAlgebra Surface.torusOrientation R A)
          (curveClass Surface.torusOrientation R A (torusCurve 0 1)) P) u) =
      P.eval (meridianEigenvalue A n) • BHMVSpace.hopfPairing s R A u := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  rw [← map_smul]
  refine hopfPairing_congr ?_
  rw [← s.skeinOperator_mk, map_smul, hu, ← hρ, ← aeval_algHom_apply]
  refine Module.End.aeval_apply_of_mem_apply_eq_smul ?_
  rw [hρ]
  exact meridian_colour s hl hb n

/-- The flip takes polynomials of the longitude to those of the meridian. -/
theorem skeinFlip_aeval_longitude (P : R[X]) :
    skeinFlip R A 0 1 1 0 (aeval (R := R) (A := SkeinAlgebra Surface.torusOrientation R A)
      (curveClass Surface.torusOrientation R A (torusCurve 1 0)) P) =
      aeval (R := R) (A := SkeinAlgebra Surface.torusOrientation R A)
        (curveClass Surface.torusOrientation R A (torusCurve 0 1)) P := by
  rw [map_torusFlip_aeval R A (by norm_num),
    map_torusFlip_curveClass R A (by norm_num) isCoprime_one_left]
  norm_num

/-- The pairing with a coloured core is a polynomial of the meridian. -/
theorem swapForm_eq_of_mk_eq {n : ℤ} {w : SkeinModule s.lowerOrientation R A}
    (hw : BHMVSpace.mk s R A w = colour s A n) (u : SkeinModule s.lowerOrientation R A) :
    swapForm hl hb R A u w = BHMVSpace.hopfPairing s R A (BHMVSpace.collarAction s R A
      (aeval (R := R) (A := SkeinAlgebra Surface.torusOrientation R A)
        (curveClass Surface.torusOrientation R A (torusCurve 0 1)) (Chebyshev.S R n)) u)
      (SkeinModule.mk s.upperOrientation R A ∅) := by
  rw [← skeinFlip_aeval_longitude, ← swapForm_collarAction hl hb, swapForm_comm,
    swapForm_comm hl hb R A u]
  exact LinearMap.congr_fun (hopfPairing_congr hw) _

/-- The eigenvalues in terms of natural powers. -/
theorem meridianEigenvalue_natCast (n : ℕ) : meridianEigenvalue A n =
    -((A : R) ^ (2 * (n + 1)) + ((A⁻¹ : Rˣ) : R) ^ (2 * (n + 1))) := by
  rw [meridianEigenvalue, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, zpow_neg,
    inv_pow, ← zpow_natCast]
  push_cast
  rfl

/-- The matrix of the pairing on the coloured cores. -/
theorem smul_swapForm_colour {i j : ℕ} {u w : SkeinModule s.lowerOrientation R A}
    (hu : BHMVSpace.mk s R A u = colour s A i) (hw : BHMVSpace.mk s R A w = colour s A j) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • swapForm hl hb R A u w =
      ((-1) ^ (i + j) * ((A : R) ^ (2 * ((i + 1) * (j + 1))) -
        ((A⁻¹ : Rˣ) : R) ^ (2 * ((i + 1) * (j + 1))))) •
          SkeinModule.mk s.orientation R A ∅ := by
  have hA : ∀ n : ℕ, (A : R) ^ n * ((A⁻¹ : Rˣ) : R) ^ n = 1 := fun n => by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have h0 : BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) = colour s A (0 : ℕ) :=
    (colour_zero s).symm
  have h1 := LinearMap.congr_fun (hopfPairing_aeval_meridian hl hb hu (Chebyshev.S R j))
    (SkeinModule.mk s.upperOrientation R A ∅)
  have h2 := LinearMap.congr_fun (hopfPairing_aeval_meridian hl hb h0 (Chebyshev.S R i))
    (SkeinModule.mk s.upperOrientation R A ∅)
  have h3 : BHMVSpace.hopfPairing s R A u (SkeinModule.mk s.upperOrientation R A ∅) =
      swapForm hl hb R A (SkeinModule.mk s.lowerOrientation R A ∅) u := by
    rw [swapForm_comm, swapForm_mk, FramedLink.map_empty]
  have h4 := sub_mul_eval_S (hA 2) i
  have h5 := sub_mul_eval_S (hA (2 * (i + 1))) j
  rw [LinearMap.smul_apply] at h1 h2
  rw [swapForm_eq_of_mk_eq hl hb hw, h1, h3, swapForm_eq_of_mk_eq hl hb hu, h2,
    s.hopfPairing_mk_empty_mk_empty, smul_smul, smul_smul, meridianEigenvalue_natCast,
    meridianEigenvalue_natCast]
  simp only [← pow_mul, mul_assoc] at h4 h5
  refine congrArg (· • SkeinModule.mk s.orientation R A ∅) ?_
  rw [zero_add, mul_one, mul_right_comm, h4, mul_assoc, h5, ← mul_assoc, ← pow_add]

/-- The matrix of the form on the space of the splitting. -/
theorem smul_spaceForm_colour (i j : ℕ) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
        spaceForm hl hb R A (colour s A i) (colour s A j) =
      ((-1) ^ (i + j) * ((A : R) ^ (2 * ((i + 1) * (j + 1))) -
        ((A⁻¹ : Rˣ) : R) ^ (2 * ((i + 1) * (j + 1))))) •
          SkeinModule.mk s.orientation R A ∅ := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (colour s A i)
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (colour s A j)
  rw [← hu, ← hw]
  exact smul_swapForm_colour hl hb hu hw

end Clifford

end WRT

end
