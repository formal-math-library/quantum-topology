/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StackLift
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.GluingFinite
import Canon.Lemmas.Skein.JointTransverse
import Canon.Skein.Splitting

/-!
# The cut maps of stated skein algebras are multiplicative

When a surface is cut along walls, the class of a stated tangle in good position with respect to
the walls is sent to the sum of the classes of its pieces, over the states at the cuts.  This
file proves that a linear map with this property is a homomorphism of algebras, in each of the
shapes of cuts in use: the lifts along one map (`Skein.IsSplittingHom.lifts`), the lifts to the
pieces of a cut into copies of one surface (`Skein.IsTriangularDecomposition.lifts`), the pieces
for a surface glued from two (`Skein.StatedTangle.IsGluing`) and the cuts for a surface glued to
itself (`Skein.StatedTangle.IsSelfGluing`).  The pieces of a stack of two tangles are the stacks
of the pieces of the two tangles, and a stack determines its two layers, so the sum over the
pieces of a stack is the product of the two sums.

## Main statements

* `finsum_mem_image2_mul`: a finite sum over the image of a product set.
* `Skein.StatedSkein.exists_algHom_of_stack`: a linear map from the stated skein algebra which
  is multiplicative on good representatives is a homomorphism of algebras.
* `Skein.StatedTangle.IsJointlyVerticallyTransverse.stack`,
  `Skein.StatedTangle.IsVerticallyTransverse.stack`: vertical transversality passes to stacks.
* `Skein.IsTriangularDecomposition.finsum_lifts_stack`, `Skein.IsSplittingHom.finsum_lifts_stack`:
  the sum over the pieces of a stack is the product of the sums; for the empty tangle the sum
  is `1`.
* `Skein.IsSplittingHom.exists_algHom_of_linearMap`,
  `Skein.IsTriangularDecomposition.exists_algHom_of_linearMap`: the cut maps are homomorphisms
  of algebras.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

/-- A finite sum over the image of a product of two finite sets under an operation which is
injective on the product, of a function which turns the operation into a product, is the product
of the two sums. -/
theorem finsum_mem_image2_mul {α β γ M : Type*} [NonUnitalNonAssocSemiring M] {s : Set α}
    {t : Set β} (hs : s.Finite) (ht : t.Finite) {op : α → β → γ}
    (hop : InjOn (Function.uncurry op) (s ×ˢ t)) {φ : γ → M} {f : α → M} {g : β → M}
    (hφ : ∀ a ∈ s, ∀ b ∈ t, φ (op a b) = f a * g b) :
    ∑ᶠ c ∈ image2 op s t, φ c = (∑ᶠ a ∈ s, f a) * ∑ᶠ b ∈ t, g b := by
  rw [← image_uncurry_prod, finsum_mem_image hop,
    finsum_mem_eq_finite_toFinset_sum _ (hs.prod ht), finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ ht, Finset.sum_mul_sum, ← Finite.toFinset_prod hs ht,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    hφ a ((Finite.mem_toFinset hs).1 ha) b ((Finite.mem_toFinset ht).1 hb)

namespace Skein

universe u

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]

/-- A band which crosses `c × ℝ` vertically and transversally at a parameter still does so after
an increasing change of heights. -/
theorem IsVerticalCrossing.comp_height {c : Set S} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I c b p) {g : ℝ → ℝ} (hg : StrictMono g) :
    IsVerticalCrossing I c (Prod.map (id : S → S) g ∘ b) p :=
  ⟨h.1, hg.comp_strictMonoOn h.2.1, h.2.2⟩

namespace StatedTangle

variable [IsManifold I ∞ S] {ι : Type*} {c : ι → Set S} {T T' : StatedSurfaceTangle I S}

/-- **Joint vertical transversality passes to stacks.**  The stack of two stated tangles which
are jointly vertically transverse to a family of subsets of the surface is jointly vertically
transverse to the family: the two layers keep their parametrisations, and no height of the upper
layer is a height of the lower one. -/
theorem IsJointlyVerticallyTransverse.stack (h : T.IsJointlyVerticallyTransverse c)
    (h' : T'.IsJointlyVerticallyTransverse c) : (T.stack T').IsJointlyVerticallyTransverse c := by
  obtain ⟨n₁, m₁, cl₁, a₁, σ₁, hp₁, e₁, hk₁⟩ := h
  obtain ⟨n₂, m₂, cl₂, a₂, σ₂, hp₂, e₂, hk₂⟩ := h'
  have eT1 : T.1.1 = bandSystemSet cl₁ a₁ := congrArg Prod.fst e₁
  have eT2 : T.1.2 = bandEnds a₁ σ₁ := congrArg Prod.snd e₁
  have eU1 : T'.1.1 = bandSystemSet cl₂ a₂ := congrArg Prod.fst e₂
  have eU2 : T'.1.2 = bandEnds a₂ σ₂ := congrArg Prod.snd e₂
  refine ⟨n₁ + n₂, m₁ + m₂,
    Fin.append (fun i => Prod.map (id : S → S) Height.up ∘ cl₁ i)
      (fun i => Prod.map (id : S → S) Height.down ∘ cl₂ i),
    Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
      (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j), Fin.append σ₁ σ₂,
    TangleStack.isTangleParam_layers hp₁ hp₂ Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos (fun p _ q _ => Height.up_ne_down p.2 q.2),
    ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · show (T.stack T').1.1 = bandSystemSet (Fin.append _ _) (Fin.append _ _)
      rw [stack_fst, TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
        TangleStack.bandSystemSet_comp, eT1, eU1]
    · show (T.stack T').1.2 l = bandEnds (Fin.append _ _) (Fin.append σ₁ σ₂) l
      rw [stack_snd, TangleStack.bandEnds_append, TangleStack.bandEnds_comp,
        TangleStack.bandEnds_comp, eT2, eU2]
  · intro i
    induction i using Fin.addCases with
    | left i =>
      intro p hp hc
      rw [Fin.append_left] at hc ⊢
      exact ((hk₁ k).1 i p hp hc).comp_height Height.strictMono_up
    | right i =>
      intro p hp hc
      rw [Fin.append_right] at hc ⊢
      exact ((hk₂ k).1 i p hp hc).comp_height Height.strictMono_down
  · intro j
    induction j using Fin.addCases with
    | left j =>
      intro p hp hc
      rw [Fin.append_left] at hc ⊢
      exact ((hk₁ k).2.1 j p hp hc).comp_height Height.strictMono_up
    | right j =>
      intro p hp hc
      rw [Fin.append_right] at hc ⊢
      exact ((hk₂ k).2.1 j p hp hc).comp_height Height.strictMono_down
  · intro p hp q hq hpc hqc hh
    rw [stack_fst] at hp hq
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [(hk₁ k).2.2 p hp q hq hpc hqc (Height.injective_up hh)]
    · exact absurd hh (Height.up_ne_down p.2 q.2)
    · exact absurd hh.symm (Height.up_ne_down q.2 p.2)
    · rw [(hk₂ k).2.2 p hp q hq hpc hqc (Height.injective_down hh)]

/-- The empty tangle is jointly vertically transverse to every family of subsets of the
surface. -/
theorem isJointlyVerticallyTransverse_empty (c : ι → Set S) :
    (empty I (I.boundary S) ℤˣ).IsJointlyVerticallyTransverse c :=
  isJointlyVerticallyTransverse_of_forall_notMem fun _ _ hp => absurd hp (notMem_empty _)

/-- **Vertical transversality passes to stacks.**  The stack of two stated tangles which are
vertically transverse to a subset of the surface is vertically transverse to it. -/
theorem IsVerticallyTransverse.stack {c : Set S} (h : T.IsVerticallyTransverse c)
    (h' : T'.IsVerticallyTransverse c) : (T.stack T').IsVerticallyTransverse c :=
  (isJointlyVerticallyTransverse_iff_of_forall_eq (ι := Unit) fun _ => rfl).1
    (((isJointlyVerticallyTransverse_iff_of_forall_eq (ι := Unit) fun _ => rfl).2 h).stack
      ((isJointlyVerticallyTransverse_iff_of_forall_eq (ι := Unit) fun _ => rfl).2 h'))

/-- The empty tangle is vertically transverse to every subset of the surface. -/
theorem isVerticallyTransverse_empty (c : Set S) :
    (empty I (I.boundary S) ℤˣ).IsVerticallyTransverse c :=
  (isJointlyVerticallyTransverse_empty fun _ : Unit => c).isVerticallyTransverse ()

end StatedTangle

end Transverse

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- **A linear map which is multiplicative on good representatives is a homomorphism of
algebras.**  Let `θ` be a linear map from the stated skein algebra to an algebra `B`, and `P` a
property of stated tangles which holds for the empty tangle, is kept by stacking, and holds for a
representative of every class.  If on the tangles with `P` the map `θ` is given by a function
`Λ` of the tangle which is `1` on the empty tangle and turns stacks of tangles with `P` into
products, then `θ` is a homomorphism of algebras. -/
theorem StatedSkein.exists_algHom_of_stack {B : Type*} [Semiring B] [Algebra R B]
    (θ : StatedSkein o R r →ₗ[R] B) (P : StatedSurfaceTangle I S → Prop)
    (Λ : StatedSurfaceTangle I S → B)
    (hrep : ∀ T, ∃ T', P T' ∧ StatedSkein.mk o R r T' = StatedSkein.mk o R r T)
    (hθ : ∀ T, P T → θ (StatedSkein.mk o R r T) = Λ T)
    (hP : P (StatedTangle.empty I (I.boundary S) ℤˣ))
    (hPs : ∀ T T', P T → P T' → P (T.stack T'))
    (hΛ : Λ (StatedTangle.empty I (I.boundary S) ℤˣ) = 1)
    (hΛs : ∀ T T', P T → P T' → Λ (T.stack T') = Λ T * Λ T') :
    ∃ θ' : StatedSkein o R r →ₐ[R] B, ∀ x, θ' x = θ x := by
  have hone : θ 1 = 1 := by rw [StatedSkein.one_def, hθ _ hP, hΛ]
  have hmk : ∀ T T', θ (StatedSkein.mk o R r T * StatedSkein.mk o R r T') =
      θ (StatedSkein.mk o R r T) * θ (StatedSkein.mk o R r T') := by
    intro T T'
    obtain ⟨T₁, h₁, e₁⟩ := hrep T
    obtain ⟨T₁', h₁', e₁'⟩ := hrep T'
    rw [← e₁, ← e₁', StatedSkein.mk_mul_mk, hθ _ (hPs _ _ h₁ h₁'), hΛs _ _ h₁ h₁', hθ _ h₁,
      hθ _ h₁']
  have hmul : ∀ x y, θ (x * y) = θ x * θ y := by
    intro x y
    induction x using StatedSkein.induction_on with
    | hmk T =>
      induction y using StatedSkein.induction_on with
      | hmk T' => exact hmk T T'
      | hzero => rw [mul_zero, map_zero, mul_zero]
      | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
      | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => rw [zero_mul, map_zero, zero_mul]
    | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  exact ⟨AlgHom.ofLinearMap θ hone hmul, fun x => rfl⟩

/-! ### The sums over the pieces of a stack -/

/-- **The sum over the lifts of a stack** to the pieces of a cut is the product of the sums over
the lifts of the two tangles. -/
theorem IsTriangularDecomposition.finsum_lifts_stack {F : Type*} [Finite F] (χ : F → S₀ → S)
    (T T' : StatedSurfaceTangle I S) :
    ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ (T.stack T'),
        PiTensorProduct.tprod R (fun f => StatedSkein.mk o₀ R r (T₀ f)) =
      (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)) *
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T',
        PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f) := by
  have hfin : ∀ K : StatedSurfaceTangle I S, (IsTriangularDecomposition.lifts χ K).Finite :=
    fun K => (Finite.pi' fun f =>
      StatedTangle.finite_setOf_fst_eq (Prod.map (χ f) id ⁻¹' K.1.1)).subset fun Q hQ f => hQ.1 f
  have himage : IsTriangularDecomposition.lifts χ (T.stack T') =
      image2 (fun A B f => (A f).stack (B f)) (IsTriangularDecomposition.lifts χ T)
        (IsTriangularDecomposition.lifts χ T') := by
    ext Q
    simp only [IsTriangularDecomposition.lifts, mem_ofPred_eq, mem_image2]
    rw [StatedTangle.isFaceLift_stack_iff]
    exact ⟨fun ⟨Q₁, Q₂, h₁, h₂, h⟩ => ⟨Q₁, h₁, Q₂, h₂, h.symm⟩,
      fun ⟨Q₁, h₁, Q₂, h₂, h⟩ => ⟨Q₁, Q₂, h₁, h₂, h.symm⟩⟩
  rw [himage]
  refine finsum_mem_image2_mul (hfin T) (hfin T') ?_ fun A _ B _ => ?_
  · rintro ⟨A, B⟩ - ⟨A', B'⟩ - h
    have h' : ∀ f, (A f).stack (B f) = (A' f).stack (B' f) := fun f => congrFun h f
    exact Prod.ext (funext fun f => (StatedTangle.stack_injective (h' f)).1)
      (funext fun f => (StatedTangle.stack_injective (h' f)).2)
  · rw [PiTensorProduct.tprod_mul_tprod]
    exact congrArg _ (funext fun f => (StatedSkein.mk_mul_mk o₀ R r (A f) (B f)).symm)

/-- **The sum over the lifts of the empty tangle** to the pieces of a cut is the unit. -/
theorem IsTriangularDecomposition.finsum_lifts_empty {F : Type*} (χ : F → S₀ → S) :
    ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ (StatedTangle.empty I (I.boundary S) ℤˣ),
        PiTensorProduct.tprod R (fun f => StatedSkein.mk o₀ R r (T₀ f)) = 1 := by
  have h : IsTriangularDecomposition.lifts χ (StatedTangle.empty I (I.boundary S) ℤˣ) =
      {fun _ => StatedTangle.empty I (I.boundary S₀) ℤˣ} := by
    ext Q
    exact StatedTangle.isFaceLift_empty_iff χ Q
  rw [h, finsum_mem_singleton]
  rfl

/-- **The sum over the lifts of a stack** along one map is the product of the sums over the
lifts of the two tangles. -/
theorem IsSplittingHom.finsum_lifts_stack (pr : S₀ → S) (T T' : StatedSurfaceTangle I S) :
    ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr (T.stack T'), StatedSkein.mk o₀ R r T₀ =
      (∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀) *
      ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T', StatedSkein.mk o₀ R r T₀ := by
  have hfin : ∀ K : StatedSurfaceTangle I S, (IsSplittingHom.lifts pr K).Finite :=
    fun K => (StatedTangle.finite_setOf_fst_eq (Prod.map pr id ⁻¹' K.1.1)).subset
      fun Q hQ => hQ.1 ()
  have himage : IsSplittingHom.lifts pr (T.stack T') =
      image2 StatedTangle.stack (IsSplittingHom.lifts pr T) (IsSplittingHom.lifts pr T') := by
    ext Q
    simp only [IsSplittingHom.lifts, mem_ofPred_eq, mem_image2]
    rw [StatedTangle.isFaceLift_stack_iff]
    exact ⟨fun ⟨Q₁, Q₂, h₁, h₂, h⟩ => ⟨Q₁ (), h₁, Q₂ (), h₂, (congrFun h ()).symm⟩,
      fun ⟨Q₁, h₁, Q₂, h₂, h⟩ => ⟨fun _ => Q₁, fun _ => Q₂, h₁, h₂, funext fun _ => h.symm⟩⟩
  rw [himage]
  refine finsum_mem_image2_mul (hfin T) (hfin T') ?_ fun A _ B _ => ?_
  · rintro ⟨A, B⟩ - ⟨A', B'⟩ - h
    exact Prod.ext (StatedTangle.stack_injective h).1 (StatedTangle.stack_injective h).2
  · exact (StatedSkein.mk_mul_mk o₀ R r A B).symm

/-- **The sum over the lifts of the empty tangle** along one map is the unit. -/
theorem IsSplittingHom.finsum_lifts_empty (pr : S₀ → S) :
    ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr (StatedTangle.empty I (I.boundary S) ℤˣ),
        StatedSkein.mk o₀ R r T₀ = 1 := by
  have h : IsSplittingHom.lifts pr (StatedTangle.empty I (I.boundary S) ℤˣ) =
      {StatedTangle.empty I (I.boundary S₀) ℤˣ} := by
    ext Q
    exact (StatedTangle.isFaceLift_empty_iff (fun _ : Unit => pr) fun _ => Q).trans
      ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  rw [h, finsum_mem_singleton]
  rfl

/-! ### The cut maps are homomorphisms of algebras -/

/-- **The splitting map is a homomorphism of algebras.**  Let `S` be the surface `S₀` with its
boundary edges `a` and `b` glued by `pr`, and `θ` a linear map from the stated skein algebra of
`S` to that of `S₀` which sends the class of every stated tangle vertically transverse to the arc
`pr '' a` to the sum of the classes of its lifts.  If every class of stated tangles has a
vertically transverse representative, then `θ` is a homomorphism of algebras, and so it is the
splitting homomorphism of the cut. -/
theorem IsSplittingHom.exists_algHom_of_linearMap {a b : Set S₀} {pr : S₀ → S}
    (hglue : Surface.IsEdgeGluing o₀ o a b pr)
    (θ : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r)
    (hrep : ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I S,
      T'.IsVerticallyTransverse (pr '' a) ∧ StatedSkein.mk o R r T' = StatedSkein.mk o R r T)
    (hθ : ∀ T : StatedSurfaceTangle I S, T.IsVerticallyTransverse (pr '' a) →
      θ (StatedSkein.mk o R r T) = ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀) :
    ∃ θ' : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r,
      IsSplittingHom a b pr θ' ∧ ∀ x, θ' x = θ x := by
  obtain ⟨θ', hθ'⟩ := StatedSkein.exists_algHom_of_stack θ
    (fun T => T.IsVerticallyTransverse (pr '' a))
    (fun T => ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀) hrep hθ
    (StatedTangle.isVerticallyTransverse_empty _) (fun _ _ h h' => h.stack h')
    (IsSplittingHom.finsum_lifts_empty pr) fun T T' _ _ => IsSplittingHom.finsum_lifts_stack pr T T'
  exact ⟨θ', ⟨hglue, fun T hT => (hθ' _).trans (hθ T hT)⟩, hθ'⟩

/-- **The cut into pieces is a homomorphism of algebras.**  Let `χ f : S₀ → S` be finitely many
maps and `ρ` a linear map from the stated skein algebra of `S` to the tensor power of that of
`S₀` which sends the class of every stated tangle jointly vertically transverse to a family `c`
of subsets of `S` to the sum, over its lifts to the pieces, of the tensor products of the
classes of the pieces.  If every class of stated tangles has a jointly vertically transverse
representative, then `ρ` is a homomorphism of algebras. -/
theorem IsTriangularDecomposition.exists_algHom_of_linearMap {F ι : Type*} [Finite F]
    (χ : F → S₀ → S) (c : ι → Set S)
    (ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o₀ R r)
    (hrep : ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I S,
      T'.IsJointlyVerticallyTransverse c ∧ StatedSkein.mk o R r T' = StatedSkein.mk o R r T)
    (hρ : ∀ T : StatedSurfaceTangle I S, T.IsJointlyVerticallyTransverse c →
      ρ (StatedSkein.mk o R r T) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)) :
    ∃ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r, ∀ x, ρ' x = ρ x :=
  StatedSkein.exists_algHom_of_stack ρ (fun T => T.IsJointlyVerticallyTransverse c)
    (fun T => ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
      PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)) hrep hρ
    (StatedTangle.isJointlyVerticallyTransverse_empty c) (fun _ _ h h' => h.stack h')
    (IsTriangularDecomposition.finsum_lifts_empty χ)
    fun T T' _ _ => IsTriangularDecomposition.finsum_lifts_stack χ T T'

end Algebra

end Skein
