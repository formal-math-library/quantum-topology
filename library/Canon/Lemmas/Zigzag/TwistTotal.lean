import Canon.Lemmas.Zigzag.TwistBimodule
import Canon.Zigzag.TwistFunctor

/-!
# The twist functor of the zigzag algebra is a total complex

The twist of a complex `K` of graded modules over the zigzag algebra `A` is the tensor product over
`A` of the complex of bimodules `P_i ⊗ₖ ᵢP → A`, in degrees `-1` and `0`, with `K`.

## Main results

* `ZigzagAlgebra.exists_tensor_equiv`: `(P_i ⊗ₖ ᵢP) ⊗_A M` is `P_i ⊗ₖ e_i M`.
* `ZigzagAlgebra.exists_twistComplex_equiv`: the twist is the total complex.
-/

universe u

open CategoryTheory TensorProduct MulOpposite CochainComplex

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule

/-- The bimodule `P_i ⊗ₖ ᵢP`, with the factors in the other order: `A` acts from the right on the
first and from the left on the second. -/
abbrev TwistBimodule (k : Type u) [Field k] {m : ℕ} (i : Fin m) : Type u :=
  @rightIdeal k _ m i ⊗[k] @projectiveIdeal k _ m i

/-- The tensor product over `A` with the bimodule `P_i ⊗ₖ ᵢP` is the functor `P_i ⊗ₖ e_i -`. -/
theorem exists_tensor_equiv (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    ∃ ψ : BalancedTensorProduct (ZigzagAlgebra k m) (TwistBimodule k i) M ≃+
        @projectiveIdeal k _ m i ⊗[k] idemPart i M,
      ∀ (a : @rightIdeal k _ m i) (p : @projectiveIdeal k _ m i) (x : M) (y : idemPart i M),
        (y : M) = (a : ZigzagAlgebra k m) • x →
          ψ (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ p) x) = p ⊗ₜ y := by
  let A := ZigzagAlgebra k m
  have : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass A k M := SMulCommClass.symm k A M
  let act : @rightIdeal k _ m i →ₗ[k] M →ₗ[k] idemPart i M :=
    LinearMap.mk₂ k (fun a x => ⟨(a : A) • x, by
        change (e i : A) • (a : A) • x = (a : A) • x
        rw [smul_smul, a.2]⟩)
      (fun a b x => Subtype.ext (add_smul (a : A) (b : A) x))
      (fun c a x => Subtype.ext (smul_assoc c (a : A) x))
      (fun a x y => Subtype.ext (smul_add (a : A) x y))
      (fun c a x => Subtype.ext (smul_comm (a : A) c x))
  let f : TwistBimodule k i →ₗ[k] M →ₗ[k] @projectiveIdeal k _ m i ⊗[k] idemPart i M :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a p => (TensorProduct.mk k _ _ p).comp (act a))
      (fun a b p => LinearMap.ext fun x => by simp [TensorProduct.tmul_add])
      (fun c a p => LinearMap.ext fun x => by simp)
      (fun a p q => LinearMap.ext fun x => by simp)
      (fun c a p => LinearMap.ext fun x => by simp))
  let F : BalancedTensorProduct A (TwistBimodule k i) M →+
      @projectiveIdeal k _ m i ⊗[k] idemPart i M :=
    BalancedTensorProduct.lift
      (AddMonoidHom.mk' (fun t => (f t).toAddMonoidHom) fun s t => by ext x; simp)
      fun t r x => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a p => exact congrArg (p ⊗ₜ ·) (Subtype.ext (mul_smul (a : A) r x))
        | add s t hs ht =>
          simp only [smul_add, map_add, AddMonoidHom.add_apply, hs, ht]
  have hbal (r : A) (t : TwistBimodule k i) (x : M) :
      BalancedTensorProduct.tmul A (op r • t) x = BalancedTensorProduct.tmul A t (r • x) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨(t, r, x), rfl⟩)
  let o : @rightIdeal k _ m i := ⟨e i, Published2.Zigzag.e_mul_self i⟩
  let G : @projectiveIdeal k _ m i ⊗[k] idemPart i M →+
      BalancedTensorProduct A (TwistBimodule k i) M :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun p => AddMonoidHom.mk'
        (fun x => BalancedTensorProduct.tmul A (o ⊗ₜ p) (x : M)) fun x y =>
          congrArg Submodule.Quotient.mk (TensorProduct.tmul_add (o ⊗ₜ[k] p) (x : M) (y : M)))
        fun p q => AddMonoidHom.ext fun x => congrArg Submodule.Quotient.mk
          ((congrArg (· ⊗ₜ[ℤ] (x : M)) (TensorProduct.tmul_add o p q)).trans
            (TensorProduct.add_tmul (o ⊗ₜ[k] p) (o ⊗ₜ[k] q) (x : M))))
      fun c p x => by
        have h : op (algebraMap k A c) • o ⊗ₜ[k] p = o ⊗ₜ[k] (c • p) :=
          (congrArg (· ⊗ₜ[k] p) (Subtype.ext ((Algebra.commutes c (e i : A)).symm.trans
            (Algebra.smul_def c (e i : A)).symm))).trans (TensorProduct.smul_tmul c o p)
        exact (congrArg (BalancedTensorProduct.tmul A · (x : M)) h).symm.trans (hbal _ _ _)
  have hF (a : @rightIdeal k _ m i) (p : @projectiveIdeal k _ m i) (x : M) :
      F (BalancedTensorProduct.tmul A (a ⊗ₜ p) x) = p ⊗ₜ act a x := rfl
  have hG (t : TwistBimodule k i) (x : M) :
      G (F (BalancedTensorProduct.tmul A t x)) = BalancedTensorProduct.tmul A t x := by
    induction t using TensorProduct.induction_on with
    | zero =>
      have h : BalancedTensorProduct.tmul A (0 : TwistBimodule k i) x = 0 :=
        congrArg Submodule.Quotient.mk (TensorProduct.zero_tmul _ _)
      rw [h, map_zero, map_zero]
    | tmul a p =>
      have h : op (a : A) • o ⊗ₜ[k] p = a ⊗ₜ[k] p := congrArg (· ⊗ₜ[k] p) (Subtype.ext a.2)
      exact (hbal (a : A) (o ⊗ₜ p) x).symm.trans (congrArg (BalancedTensorProduct.tmul A · x) h)
    | add s t hs ht =>
      have h : BalancedTensorProduct.tmul A (s + t) x =
          BalancedTensorProduct.tmul A s x + BalancedTensorProduct.tmul A t x :=
        congrArg Submodule.Quotient.mk (TensorProduct.add_tmul s t x)
      rw [h, map_add, map_add, hs, ht]
  refine ⟨AddMonoidHom.toAddEquiv F G (AddMonoidHom.ext fun z => ?_)
    (AddMonoidHom.ext fun z => ?_), fun a p x y h => congrArg (p ⊗ₜ ·) (Subtype.ext h.symm)⟩
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg G (map_zero F)).trans (map_zero G)
    | tmul a x => exact hG a x
    | add s t hs ht =>
      exact (congrArg G (map_add F _ _)).trans ((map_add G _ _).trans (congrArg₂ (· + ·) hs ht))
  · induction z using TensorProduct.induction_on with
    | zero => exact (congrArg F (map_zero G)).trans (map_zero F)
    | tmul p x => exact congrArg (p ⊗ₜ ·) (Subtype.ext x.2)
    | add s t hs ht =>
      exact (congrArg F (map_add G _ _)).trans ((map_add F _ _).trans (congrArg₂ (· + ·) hs ht))

/-- The twist of a complex `K` is `P_i ⊗ₖ e_i Kⁿ⁺¹ ⊕ Kⁿ` in degree `n`, with the multiplication in
its differential. -/
theorem exists_twistComplex_inl_inr (i : Fin m) (K : CochainComplex (ModuleCat k m) ℤ) :
    ∃ (inl : ∀ n : ℤ, @projectiveIdeal k _ m i ⊗[k] idemPart i (K.X (n + 1)).obj
          →ₗ[ZigzagAlgebra k m] (((twistComplex i).obj K).X n).obj)
      (inr : ∀ n : ℤ, (K.X n).obj →ₗ[ZigzagAlgebra k m] (((twistComplex i).obj K).X n).obj),
      (∀ n, Function.Bijective ((inl n).coprod (inr n))) ∧
        (∀ n t, (((twistComplex i).obj K).d n (n + 1)).hom.1 (inl n t) =
          inr (n + 1) (evaluationMap i _ t) -
            inl (n + 1) (projectiveTensorMap i (K.d (n + 1) (n + 1 + 1)).hom t)) ∧
        ∀ n y, (((twistComplex i).obj K).d n (n + 1)).hom.1 (inr n y) =
          inr (n + 1) ((K.d n (n + 1)).hom.1 y) := by
  have happ {X Y : ModuleCat k m} {g h : X ⟶ Y} (e : g = h) (x : X.obj) :
      g.hom.1 x = h.hom.1 x := by rw [e]
  let f := (complexEvaluation i).app K
  let fst (n : ℤ) := ((mappingCone.fst f).1.v n (n + 1) rfl).hom.1
  let snd (n : ℤ) := ((mappingCone.snd f).v n n (add_zero n)).hom.1
  refine ⟨fun n => ((mappingCone.inl f).v (n + 1) n (by lia)).hom.1,
    fun n => ((mappingCone.inr f).f n).hom.1, fun n => ?_,
    fun n t => happ (mappingCone.inl_v_d f (n + 1) n (n + 1 + 1) (by lia) (by lia)) t,
    fun n y => happ (mappingCone.inr_f_d f n (n + 1)) y⟩
  refine Function.bijective_iff_has_inverse.2 ⟨fun w => (fst n w, snd n w), fun z => Prod.ext ?_ ?_,
    fun w => happ (mappingCone.id_X f n (n + 1) rfl) w⟩
  · exact (map_add (fst n) _ _).trans ((congrArg₂ (· + ·)
      (happ (mappingCone.inl_v_fst_v f (n + 1) n rfl) z.1)
      (happ (mappingCone.inr_f_fst_v f n (n + 1) rfl) z.2)).trans (add_zero _))
  · exact (map_add (snd n) _ _).trans ((congrArg₂ (· + ·)
      (happ (mappingCone.inl_v_snd_v f (n + 1) n (by lia)) z.1)
      (happ (mappingCone.inr_f_snd_v f n) z.2)).trans (zero_add _))

/-- **The twist is the total complex.**  For a complex `K` of graded modules the twist is the tensor
product over `A` of the complex `P_i ⊗ₖ ᵢP → A`, with `A` in degree `0`, and `K`: in degree `n` it
is `(P_i ⊗ₖ ᵢP) ⊗_A Kⁿ⁺¹ ⊕ Kⁿ`, as a module over `A`, with the differential of the total complex:
`d (p ⊗ a ⊗ x, y) = (-p ⊗ a ⊗ d x, p a x + d y)`. -/
theorem exists_twistComplex_equiv (i : Fin m) (K : CochainComplex (ModuleCat k m) ℤ) :
    ∃ φ : ∀ n : ℤ, BalancedTensorProduct (ZigzagAlgebra k m) (TwistBimodule k i) (K.X (n + 1)).obj ×
        (K.X n).obj ≃+ (((twistComplex i).obj K).X n).obj,
      ∀ (n : ℤ) (a : @rightIdeal k _ m i) (p : @projectiveIdeal k _ m i)
        (x : (K.X (n + 1)).obj) (y : (K.X n).obj),
        (((twistComplex i).obj K).d n (n + 1)).hom.1
            (φ n (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ p) x, y)) =
          φ (n + 1) (0, ((p : ZigzagAlgebra k m) * (a : ZigzagAlgebra k m)) • x +
              (K.d n (n + 1)).hom.1 y) -
            φ (n + 1) (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ p)
              ((K.d (n + 1) (n + 1 + 1)).hom.1 x), 0) ∧
        ∀ b : ZigzagAlgebra k m,
          φ n (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ (b • p)) x, b • y) =
            b • φ n (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ p) x, y) := by
  choose ψ hψ using fun n => exists_tensor_equiv i (K.X n).obj
  obtain ⟨inl, inr, hb, hl, hr⟩ := exists_twistComplex_inl_inr i K
  let φ (n : ℤ) := ((ψ (n + 1)).prodCongr (AddEquiv.refl (K.X n).obj)).trans
    (AddEquiv.ofBijective ((inl n).coprod (inr n)) (hb n))
  have hφ (n : ℤ) (z) : φ n z = inl n (ψ (n + 1) z.1) + inr n z.2 := rfl
  refine ⟨φ, fun n a p x y => ?_⟩
  let z : idemPart i (K.X (n + 1)).obj := ⟨(a : ZigzagAlgebra k m) • x, by
    change (e i : ZigzagAlgebra k m) • (a : ZigzagAlgebra k m) • x = _
    rw [smul_smul, a.2]⟩
  have hz (q : @projectiveIdeal k _ m i) := hψ (n + 1) a q x z rfl
  have hw := hψ (n + 1 + 1) a p ((K.d (n + 1) (n + 1 + 1)).hom.1 x)
    (idemPartMap i (K.d (n + 1) (n + 1 + 1)).hom z) (map_smul _ _ _)
  have he : evaluationMap i (K.X (n + 1)).obj (p ⊗ₜ z) =
    ((p : ZigzagAlgebra k m) * (a : ZigzagAlgebra k m)) • x := (mul_smul _ _ _).symm
  have hd : projectiveTensorMap i (K.d (n + 1) (n + 1 + 1)).hom (p ⊗ₜ z) =
    p ⊗ₜ idemPartMap i (K.d (n + 1) (n + 1 + 1)).hom z := rfl
  refine ⟨?_, fun b => ?_⟩
  · refine (congrArg _ (congrArg (inl n · + inr n y) (hz p))).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) (hl n _) (hr n y)).trans ?_))
    have h₀ : φ (n + 1) (BalancedTensorProduct.tmul (ZigzagAlgebra k m) (a ⊗ₜ p)
        ((K.d (n + 1) (n + 1 + 1)).hom.1 x), 0) =
        inl (n + 1) (p ⊗ₜ idemPartMap i (K.d (n + 1) (n + 1 + 1)).hom z) :=
      (congrArg₂ (· + ·) (congrArg (inl (n + 1)) hw) (map_zero (inr (n + 1)))).trans (add_zero _)
    have h₁ (t : (K.X (n + 1)).obj) : φ (n + 1) (0, t) = inr (n + 1) t :=
      (congrArg (· + _) ((congrArg (inl (n + 1)) (map_zero (ψ (n + 1 + 1)))).trans
        (map_zero (inl (n + 1))))).trans (zero_add _)
    rw [h₀, h₁, he, hd, map_add]
    abel
  · rw [hφ, hφ, hz, hz, smul_add, ← map_smul, ← map_smul]
    rfl

end ZigzagAlgebra

end
