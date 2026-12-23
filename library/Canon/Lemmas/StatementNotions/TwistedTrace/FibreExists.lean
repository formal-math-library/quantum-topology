/-
The algebra of a loop of the torus over a point exists.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# The algebra of a loop over a point exists

The coefficients of the matrices of the loop on the pull-backs under the Frobenius are central in
the algebra of the loop.  Its quotient in which they have the values of the point is the algebra of
the loop over the point.

* `StatementNotions.TwistedTrace.exists_isFibre`: the algebra exists.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf
open ShortProofs.CharacterVariety.Vacuum (loopEntries)

noncomputable section

namespace StatementNotions.TwistedTrace

/-- A matrix with its entries in a subalgebra is a matrix over the subalgebra. -/
theorem exists_map_val_eq {k E A : Type*} [Field k] [Ring E] [Algebra k E] [Module.Finite k E]
    [Ring A] [Algebra k A] (S : Subalgebra k A) {T : E ⊗[k] A} (hT : ∀ ξ, entriesOf T ξ ∈ S) :
    ∃ Y : E ⊗[k] S, Algebra.TensorProduct.map (AlgHom.id k E) S.val Y = T := by
  let b := Module.finBasis k E
  refine ⟨∑ j, b j ⊗ₜ[k] ⟨entriesOf T (b.coord j), hT _⟩, eq_of_entriesOf fun ξ => ?_⟩
  have hξ : ξ = ∑ j, ξ (b j) • b.coord j := b.ext fun i => by simp
  have h : entriesOf T ξ = ∑ j, ξ (b j) • entriesOf T (b.coord j) := by
    conv_lhs => rw [hξ, map_sum]
    simp only [map_smul]
  rw [h]
  simp [map_sum, entriesOf_tmul, LinearMap.sum_apply]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The laws of a loop hold if they hold in a larger algebra. -/
theorem isLoopFamily_of_map {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {F : B →ₐ[ℂ] B'} (hF : Function.Injective F) {R : RFamily G ℂ q}
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (h : IsLoopFamily R fun V => Algebra.TensorProduct.map (AlgHom.id ℂ _) F (X V)) :
    IsLoopFamily R X where
  natural {V W} f := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := V.obj.V →ₗ[ℂ] W.obj.V)
      F.toLinearMap hF ?_
    rw [lTensor_afterMap, lTensor_beforeMap]
    exact h.natural f
  unit := by
    refine Module.Flat.lTensor_preserves_injective_linearMap
      (M := Module.End ℂ (𝟙_ (FreeLusztigRep G ℂ q)).obj.V) F.toLinearMap hF ?_
    exact h.unit.trans (map_one (Algebra.TensorProduct.map (AlgHom.id ℂ _) F)).symm
  fusion V W := by
    refine Module.Flat.lTensor_preserves_injective_linearMap
      (M := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)) F.toLinearMap hF ?_
    have h1 := h.fusion V W
    rw [← FurtherNotions.ModuliAlgebra.map_sc F, ← map_leftFactor, ← map_rightFactor, ← map_mul,
      ← map_mul] at h1
    exact (map_mul (Algebra.TensorProduct.map (AlgHom.id ℂ _) F) _ _).trans h1

variable {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}

/-- **The quotient over a point** of an algebra with a loop family whose matrices on the pull-backs
have central coefficients. -/
private theorem exists_isFibre_of_family {S : Type 1} [Ring S] [Algebra ℂ S]
    {Y : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] S}
    (hY : IsLoopFamily (rFamily D) Y)
    (htensor : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (W : FreeLusztigRep G ℂ q),
      tensorValue Y (pullFree hq.1 F) W =
        leftFactor W.obj.V (Y (pullFree hq.1 F)) * rightFactor (pullFree hq.1 F).obj.V (Y W))
    (hcomm : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (ξ) (x : S),
      entriesOf (Y (pullFree hq.1 F)) ξ * x = x * entriesOf (Y (pullFree hq.1 F)) ξ)
    (hspan : ⨆ V, LinearMap.range (entriesOf (Y V)) = ⊤)
    (hdual : ∀ Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] ℂ,
      IsPointLinear hq.1 π 1 Z → ∃ ψ : Module.Dual ℂ S,
        (∀ V ξ, ψ (entriesOf (Y V) ξ) = entriesOf (Z V) ξ) ∧
          ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (ξ) (x : S),
            ψ (entriesOf (Y (pullFree hq.1 F)) ξ * x) =
              entriesOf (loopPoint hq.1 π 1 F) ξ * ψ x) :
    ∃ (C : Type 1) (_ : Ring C) (_ : Algebra ℂ C)
      (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C), IsFibre D π X := by
  have hfin : ∀ V : FreeLusztigRep G ℂ q, Module.Finite ℂ V.obj.V := fun V => V.property.1
  let s : Set S := {x | ∃ (F : ClassicalRep G ℂ) (_ : Module.Finite ℂ F.V)
    (ξ : Module.Dual ℂ (Module.End ℂ (pullFree hq.1 F).obj.V)),
    entriesOf (Y (pullFree hq.1 F)) ξ - algebraMap ℂ S (entriesOf (loopPoint hq.1 π 1 F) ξ) = x}
  have hs : ∀ x ∈ s, ∀ y, x * y = y * x := by
    rintro _ ⟨F, _, ξ, rfl⟩ y
    rw [sub_mul, mul_sub, hcomm, Algebra.commutes]
  have hJ : (Ideal.span s).IsTwoSided := ⟨fun {a} b ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => rw [hs x hx]; exact Ideal.mul_mem_left _ b (Ideal.subset_span hx)
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx⟩
  let J := Ideal.span s
  let p : S →ₐ[ℂ] S ⧸ J := Ideal.Quotient.mkₐ ℂ J
  have hX := FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries p hY
  refine ⟨S ⧸ J, inferInstance, inferInstance,
    fun V => Algebra.TensorProduct.map (AlgHom.id ℂ _) p (Y V),
    hX, ⟨hX.natural, fun F _ W => ?_⟩, ?_, fun Z hZ => ?_⟩
  · have h1 : loopPoint hq.1 ((Algebra.ofId ℂ (S ⧸ J)).comp π) 1 F =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) p (Y (pullFree hq.1 F)) := by
      refine eq_of_entriesOf fun ξ => ?_
      rw [loopPoint_comp, entriesOf_map, entriesOf_map]
      exact (sub_eq_zero.1 ((map_sub p _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span ⟨F, inferInstance, ξ, rfl⟩)))).symm
    rw [h1, ← map_leftFactor, ← map_rightFactor, ← map_mul, ← htensor]
    rfl
  · have h1 := congrArg (Submodule.map p.toLinearMap) hspan
    rw [Submodule.map_iSup, Submodule.map_top,
      LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective ℂ J)] at h1
    refine (iSup_congr fun V => ?_).trans h1
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun ξ => entriesOf_map p (Y V) ξ)
  · obtain ⟨ψ, hψ, hψF⟩ := hdual Z hZ
    have hf : ∀ a ∈ J, ∀ r, ψ (r * a) = 0 := fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        intro r
        rw [← hs x hx]
        obtain ⟨F, _, ξ, rfl⟩ := hx
        rw [sub_mul, map_sub, hψF, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_self]
      | zero => simp
      | add x y _ _ hx hy => intro r; rw [mul_add, map_add, hx, hy, add_zero]
      | smul t x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    refine ⟨((J.restrictScalars ℂ).liftQ ψ fun a ha => by simpa using hf a ha 1) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.toLinearMap, fun V ξ => ?_⟩
    rw [entriesOf_map]
    exact hψ V ξ

/-- **The algebra of the loop over a point exists.** -/
theorem exists_isFibre (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
    (hFr : IsFrobeniusMap D 1 Fr) (π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ) :
    ∃ (C : Type 1) (_ : Ring C) (_ : Algebra ℂ C)
      (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C), IsFibre D π X := by
  let l := orderedLoop (g := 1) 1
  have hl : l ∈ ModuliGenerators.positiveLoops 1 := orderedLoop_mem_positiveLoops 1
  let S := loopSubalgebra D 1 l
  have hS : ∀ x : S, (x : moduliAlgebra D 1) ∈ loopEntries D 1 l := fun x =>
    (toSubmodule_loopSubalgebra hl).le x.2
  have hfin : ∀ V : FreeLusztigRep G ℂ q, Module.Finite ℂ V.obj.V := fun V => V.property.1
  choose Y hY using fun V : FreeLusztigRep G ℂ q => exists_map_val_eq S
    (T := loopMatrix D 1 l V) fun ξ => Algebra.subset_adjoin ⟨V, ξ, rfl⟩
  have hYξ : ∀ V ξ, (entriesOf (Y V) ξ : moduliAlgebra D 1) = entriesOf (loopMatrix D 1 l V) ξ :=
    fun V ξ => (entriesOf_map S.val (Y V) ξ).symm.trans (congrArg (fun T => entriesOf T ξ) (hY V))
  refine exists_isFibre_of_family (S := S) (Y := Y) ?_ (fun F _ W => ?_) (fun F _ ξ x => ?_) ?_
    fun Z hZ => ?_
  · exact isLoopFamily_of_map (F := S.val) Subtype.val_injective
      (by simpa only [hY] using isLoopFamily_loopMatrix hl)
  · refine Module.Flat.lTensor_preserves_injective_linearMap
      (M := Module.End ℂ ((pullFree hq.1 F).obj.V ⊗[ℂ] W.obj.V)) S.val.toLinearMap
      Subtype.val_injective ((hY _).trans ((loopMatrix_tensor hq.1 hD l (pullFree hq.1 F) W
        (IsFrobeniusMap.smallInvariants_pullFree hq.1 F)).trans ?_))
    rw [← hY, ← hY, ← map_leftFactor, ← map_rightFactor, ← map_mul]
    rfl
  · have h1 : (entriesOf (Y (pullFree hq.1 F)) ξ : moduliAlgebra D 1) ∈
        Subalgebra.center ℂ (moduliAlgebra D 1) := by
      rw [hYξ]
      exact entrySpan_le_of_coef (S := Subalgebra.toSubmodule (Subalgebra.center ℂ _))
        (fun v φ => coef_loopMatrix_mem_center_of_bicharacter hq.1 hD l (pullFree hq.1 F)
          (IsFrobeniusMap.smallInvariants_pullFree hq.1 F) v φ) ⟨ξ, rfl⟩
    exact Subtype.ext (Subalgebra.mem_center_iff.1 h1 x).symm
  · have h1 : loopEntries D 1 l ≤
        (⨆ V, LinearMap.range (entriesOf (Y V))).map S.val.toLinearMap := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun V => ?_
      rintro _ ⟨ξ, rfl⟩
      exact ⟨entriesOf (Y V) ξ, ⟨ξ, rfl⟩, hYξ V ξ⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := h1 (hS x)
    exact Subtype.val_injective hyx ▸ hy
  · obtain ⟨ψ, hψ⟩ := exists_linearMap_of_natural (D := D) hl (X := Z) fun f => hZ.natural f
    refine ⟨ψ ∘ₗ S.val.toLinearMap, fun V ξ => (congrArg ψ (hYξ V ξ)).trans (hψ V ξ),
      fun F _ ξ x => ?_⟩
    have h1 := (hZ.map_point_mul hD hFr hψ F ξ (hS x)).2
    rw [loopPoint_eq_loopMatrix hq.1 hFr] at h1
    exact (congrArg (fun a => ψ (a * (x : moduliAlgebra D 1))) (hYξ _ ξ)).trans h1

end StatementNotions.TwistedTrace

end
