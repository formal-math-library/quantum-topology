/-
The skein algebra of a surface at `A = -1` is the skein algebra of its fundamental group.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The skein algebra of a surface at `A = -1` and the skein algebra of its fundamental group

For a connected oriented surface `S`, the Kauffman bracket skein algebra of `S` over `ℂ` at
`A = -1`, with the stacking product, is isomorphic as an algebra to the skein algebra of the group
`π₁(S, x₀)`, and the class of a simple closed curve goes to `-[g]` for every element `g` of the
fundamental group represented by the curve.

The linear isomorphism is that of Przytycki and Sikora for the 3-manifold `S × ℝ`
(`Skein.exists_linearEquiv_groupSkeinAlgebra`), followed by the isomorphism of
`π₁(S × ℝ, (x₀, 0))` with `π₁(S, x₀)` given by the projection.  It respects the stacking product
because it is multiplicative under disjoint union and a stack is the disjoint union of isotopic
copies of its two layers.

## Main results

* `Skein.KCF.map_mul_of_isUnionAlgebra`: a linear isomorphism which is multiplicative under
  disjoint union is multiplicative for the stacking product.
* `Skein.KCF.exists_hasCores_curveClass`: the class of a simple closed curve is the class of a
  framed knot whose core curve is the curve at height `0`.
* `Skein.KCF.exists_algEquiv_groupSkeinAlgebra`: the isomorphism of algebras.
-/

open scoped Manifold ContDiff
open CharacterVariety

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A linear isomorphism from the skein module of a thickened surface onto a commutative algebra
which is multiplicative under disjoint union is multiplicative for the stacking product: the
stack of two framed links is the disjoint union of a copy of the first at positive heights and a
copy of the second at negative heights, each isotopic to its layer. -/
theorem map_mul_of_isUnionAlgebra [T2Space S] {o : Manifold.Orientation I S} {R : Type*}
    [CommRing R]
    {A : Rˣ} {V : Type*} [CommRing V] [Algebra R V]
    {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e)
    (x y : SkeinModule (thickenedOrientation o) R A) : e (x * y) = e x * e y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk]
      have h1 : SkeinModule.mk (thickenedOrientation o) R A (L₁.stack ∅) =
          SkeinModule.mk (thickenedOrientation o) R A L₁ :=
        SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L₁)
      have h2 : SkeinModule.mk (thickenedOrientation o) R A
          ((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)).stack L₂) =
          SkeinModule.mk (thickenedOrientation o) R A L₂ :=
        SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.empty_stack_isotopic L₂)
      rw [← h1, ← h2]
      refine he.2 _ _ _ ?_ ?_
      · rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty, Set.image_empty,
          Set.image_empty, Set.union_empty, Set.empty_union, Set.disjoint_left]
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
        have h3 : Height.down q.2 = Height.up p.2 := congrArg Prod.snd hq
        linarith [Height.up_pos p.2, Height.down_neg q.2]
      · rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_stack,
          FramedLink.coe_empty, Set.image_empty, Set.image_empty, Set.union_empty,
          Set.empty_union]
    | hadd y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | hadd x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- The class of a simple closed curve in the interior of a surface is the class of a framed knot
of the thickened surface whose core curve is the curve at height `0`. -/
theorem exists_hasCores_curveClass [T2Space S] (o : Manifold.Orientation I S) (R : Type*)
    [CommRing R]
    (A : Rˣ) (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      curveClass o R A (Set.range γ) = SkeinModule.mk (thickenedOrientation o) R A K ∧
        K.HasCores fun _ : Fin 1 => (FundamentalGroup.sliceLeft (0 : ℝ)).comp γ := by
  obtain ⟨hc, hper, hcimm, hcinj, hrange⟩ := circle_comp_exp_two_pi_mul γ hinj hsm himm
  have hcint : ∀ t : ℝ, I.IsInteriorPoint (γ (Circle.exp (2 * Real.pi * t))) := fun t => hint _
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hc hper hcimm hcinj hcint
  refine ⟨_, ?_, _, hb, hK, fun i s => ?_⟩
  · rw [← hrange]
    exact curveClass_of_forall_isInteriorPoint o R A (by rintro _ ⟨t, rfl⟩; exact hcint t)
  · simp [verticalBand, FundamentalGroup.sliceLeft]

/-- **The skein algebra of a surface at `A = -1` is the skein algebra of its fundamental group.**
For a connected oriented surface `S` there is an isomorphism of algebras from the skein algebra
of `S` over `ℂ` at `A = -1`, with the stacking product, onto the skein algebra of the group
`π₁(S, x₀)`, which sends the class of every simple closed curve in the interior of `S` to `-[g]`
for every element `g` of the fundamental group represented by the curve. -/
theorem exists_algEquiv_groupSkeinAlgebra [T2Space S] [ConnectedSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (x₀ : S) :
    ∃ e : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
        GroupSkeinAlgebra ℂ (FundamentalGroup S x₀),
      ∀ γ : C(Circle, S), Function.Injective γ →
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ →
          e (curveClass o ℂ (-1) (Set.range γ)) = -GroupSkeinAlgebra.of ℂ g := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨e₀, he₀⟩ :=
    exists_linearEquiv_groupSkeinAlgebra (thickenedOrientation o) hE3 (x₀, (0 : ℝ))
  have hU : SkeinModule.IsUnionAlgebra e₀ :=
    SkeinModule.isUnionAlgebra_of_forall_eq_prod (x₀, (0 : ℝ))
      (fun g => -GroupSkeinAlgebra.of ℂ g) he₀
  let p : FundamentalGroup (S × ℝ) (x₀, 0) ≃* FundamentalGroup S x₀ :=
    FundamentalGroup.fstMulEquiv x₀ (0 : ℝ)
  let e₁ : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup (S × ℝ) (x₀, 0)) :=
    AlgEquiv.ofLinearEquiv e₀ (by rw [SkeinAlgebra.one_def]; exact hU.1)
      (map_mul_of_isUnionAlgebra hU)
  let e₂ : GroupSkeinAlgebra ℂ (FundamentalGroup (S × ℝ) (x₀, 0)) ≃ₐ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup S x₀) :=
    AlgEquiv.ofAlgHom (GroupSkeinAlgebra.map p.toMonoidHom)
      (GroupSkeinAlgebra.map p.symm.toMonoidHom)
      (GroupSkeinAlgebra.algHom_ext fun g => by simp)
      (GroupSkeinAlgebra.algHom_ext fun g => by simp)
  refine ⟨e₁.trans e₂, fun γ hinj hsm himm hint g hg => ?_⟩
  obtain ⟨K, hK, hc⟩ := exists_hasCores_curveClass o ℂ (-1) γ hinj hsm himm hint
  have h1 := he₀ 1 K _ hc (fun _ => p.symm g) fun _ => by
    rw [FundamentalGroup.fstMulEquiv_symm_apply]
    exact hg.map _
  rw [hK, AlgEquiv.trans_apply]
  change e₂ (e₀ _) = _
  rw [h1, Fin.prod_univ_one, map_neg]
  change -(GroupSkeinAlgebra.map p.toMonoidHom (GroupSkeinAlgebra.of ℂ (p.symm g))) = _
  rw [GroupSkeinAlgebra.map_of]
  simp

end Skein.KCF
