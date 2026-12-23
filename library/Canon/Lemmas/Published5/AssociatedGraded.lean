import Canon.Published5.AssociatedGraded
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Calculations in the associated graded algebra, coalgebra and bialgebra

`toGr F n a` is the class, in degree `n`, of an element `a` of the `n`-th subspace of the filtration
`F`.

## Main results

* `Published5.toGr_mul_toGr`, `Published5.counit_toGr_zero`: product and counit of classes.
* `Published5.comul_toGr_of_eq_sum`: the coproduct of a class.
* `Published5.exists_algEquiv_of_graded`, `Published5.exists_coalgEquiv_of_graded`,
  `Published5.exists_bialgEquiv_of_graded`: a graded algebra, coalgebra or bialgebra that agrees
  with a filtered one up to lower terms is its associated graded algebra, coalgebra or bialgebra.
-/

noncomputable section

open DirectSum TensorProduct

universe u v

namespace Published5

variable {K : Type u} {A : Type v} [Field K]

section Space

variable [AddCommGroup A] [Module K A] (F : VectorSpaceFiltration K A)

/-- The associated graded space is generated, as a space, by the classes. -/
theorem toGr_induction {P : Gr F → Prop} (x : Gr F) (zero : P 0) (toGr : ∀ n a, P (toGr F n a))
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  symbol_induction F x zero toGr add

theorem toGr_eq_iff (n : ℕ) (a b : step F n) :
    toGr F n a = toGr F n b ↔ (a - b : A) ∈ nextStep F n :=
  symbol_eq_iff F n a b

theorem toGr_eq_zero_iff (n : ℕ) (a : step F n) : toGr F n a = 0 ↔ (a : A) ∈ nextStep F n :=
  symbol_eq_zero_iff F n a

end Space

section Algebra

variable [Ring A] [Algebra K A] (F : VectorSpaceFiltration K A) [hF : IsFilteredAlgebra F]

theorem toGr_mul_toGr (p q : ℕ) (a : step F p) (b : step F q) :
    toGr F p a * toGr F q b = toGr F (p + q) ⟨a * b, hF.mul_mem_step a.2 b.2⟩ :=
  hF.grMul_symbol p q a b

theorem toGr_one : toGr F 0 ⟨1, hF.one_mem⟩ = 1 := rfl

theorem algebraMap_mem_step (c : K) : algebraMap K A c ∈ step F 0 :=
  Algebra.algebraMap_eq_smul_one (A := A) c ▸ Submodule.smul_mem _ c hF.one_mem

theorem toGr_algebraMap (c : K) :
    toGr F 0 ⟨algebraMap K A c, algebraMap_mem_step F c⟩ = algebraMap K (Gr F) c := by
  refine Eq.trans ?_ (Algebra.algebraMap_eq_smul_one (A := Gr F) c).symm
  rw [← toGr_one, ← map_smul]
  exact congrArg _ (Subtype.ext (Algebra.algebraMap_eq_smul_one c))

end Algebra

section Coalgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A] (F : VectorSpaceFiltration K A)
  [hF : IsFilteredCoalgebra F] [hε : Fact (HasFilteredCounit F)]

theorem counit_toGr_zero (a : step F 0) :
    Coalgebra.counit (R := K) (toGr F 0 a) = Coalgebra.counit (R := K) (a : A) :=
  hε.out.grCounit_symbol_zero a

theorem counit_toGr_of_ne {n : ℕ} (h : n ≠ 0) (a : step F n) :
    Coalgebra.counit (R := K) (toGr F n a) = 0 :=
  hε.out.grCounit_symbol_of_ne h a

/-- The coproduct of a class, from any way to write the coproduct of an element of degree `n` as a
sum of pure tensors of total degree `n`. -/
theorem comul_toGr_of_eq_sum {ι : Type*} (s : Finset ι) (n : ℕ) (p q : ι → ℕ)
    (h : ∀ i, p i + q i = n) (a : ∀ i, step F (p i)) (b : ∀ i, step F (q i)) (c : step F n)
    (hc : Coalgebra.comul (R := K) c.1 = ∑ i ∈ s, (a i).1 ⊗ₜ[K] (b i).1) :
    Coalgebra.comul (R := K) (toGr F n c) = ∑ i ∈ s, toGr F (p i) (a i) ⊗ₜ[K] toGr F (q i) (b i) :=
  hF.grComul_symbol_of_eq_sum s n p q h a b c hc

end Coalgebra

section Comparison

variable {B : Type*}

section Space

variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  (F : VectorSpaceFiltration K A) (ℬ : ℕ → Submodule K B) [Decomposition ℬ] (ψ : B →ₗ[K] A)
  (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ step F n)

/-- The linear map to the associated graded space that sends an element `b` of degree `n` of a
graded space to the class of `ψ b` in degree `n`. -/
def ofGraded : B →ₗ[K] Gr F :=
  DirectSum.toModule K ℕ (Gr F) (fun n => toGr F n ∘ₗ ψ.restrict (hψ n)) ∘ₗ
    (decomposeLinearEquiv ℬ).toLinearMap

theorem ofGraded_of_mem {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    ofGraded F ℬ ψ hψ b = toGr F n ⟨ψ b, hψ n b hb⟩ := by
  rw [ofGraded, LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply,
    decompose_of_mem ℬ hb]
  exact toModule_lof K n _

theorem leadingPart_ofGraded (n : ℕ) (b : B) : leadingPart F n (ofGraded F ℬ ψ hψ b) =
    (nextStep F n).mkQ (ψ (decompose ℬ b n)) := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero =>
    rw [map_zero, decompose_zero, zero_apply, ZeroMemClass.coe_zero, map_zero, map_zero]
    exact map_zero _
  | add a b ha hb =>
    rw [map_add, decompose_add, add_apply, Submodule.coe_add, map_add, map_add, ← ha, ← hb]
    exact map_add _ _ _
  | @homogeneous i b =>
    rw [ofGraded_of_mem _ _ _ _ b.2]
    rcases eq_or_ne i n with rfl | hi
    · rw [decompose_of_mem_same ℬ b.2]
      exact leadingPart_symbol F i _
    · rw [decompose_of_mem_ne ℬ b.2 hi, map_zero, map_zero]
      exact leadingPart_symbol_of_ne F hi _

/-- If a linear map `ψ` from a graded to a filtered vector space induces bijections from the parts
to the factors, it gives an isomorphism with the associated graded space. -/
theorem exists_linearEquiv_of_graded (hinj : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ nextStep F n → b = 0)
    (hsurj : ∀ n, ∀ a ∈ step F n, ∃ b ∈ ℬ n, a - ψ b ∈ nextStep F n) :
    ∃ e : B ≃ₗ[K] Gr F, ∀ n b (hb : b ∈ ℬ n), e b = toGr F n ⟨ψ b, hψ n b hb⟩ := by
  refine ⟨LinearEquiv.ofBijective (ofGraded F ℬ ψ hψ) ⟨(injective_iff_map_eq_zero _).2
    fun b hb => ?_, fun x => ?_⟩, fun n b hb => ofGraded_of_mem F ℬ ψ hψ hb⟩
  · have h0 : ∀ n, decompose ℬ b n = 0 := fun n => by
      have h1 := leadingPart_ofGraded F ℬ ψ hψ n b
      rw [hb] at h1
      exact Subtype.ext (hinj n _ (decompose ℬ b n).2 ((Submodule.Quotient.mk_eq_zero _).1
        (h1.symm.trans (map_zero (leadingPart F n)))))
    exact (decompose ℬ).injective ((DFinsupp.ext h0).trans (decompose_zero ℬ).symm)
  · induction x using toGr_induction F with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | toGr n a =>
      obtain ⟨b, hb, hab⟩ := hsurj n a a.2
      exact ⟨b, (ofGraded_of_mem F ℬ ψ hψ hb).trans ((toGr_eq_iff F n _ _).2 hab).symm⟩

end Space

section Algebra

variable [Ring A] [Algebra K A] [Ring B] [Algebra K B] (F : VectorSpaceFiltration K A)
  [hF : IsFilteredAlgebra F] (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ] (ψ : B →ₗ[K] A)
  (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ step F n)

/-- **Recognition of the associated graded algebra.**  Let `B` be a graded algebra and `ψ` a linear
map from `B` to the filtered algebra `A` that sends elements of degree `n` to the `n`-th subspace,
induces bijections from the parts of `B` to the factors of the filtration, and respects the unit and
products up to elements that the factors divide out.  Then `B` is the associated graded algebra of
`A`. -/
theorem exists_algEquiv_of_graded (hinj : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ nextStep F n → b = 0)
    (hsurj : ∀ n, ∀ a ∈ step F n, ∃ b ∈ ℬ n, a - ψ b ∈ nextStep F n)
    (hone : ψ 1 - 1 ∈ nextStep F 0)
    (hmul : ∀ i j, ∀ a ∈ ℬ i, ∀ b ∈ ℬ j, ψ (a * b) - ψ a * ψ b ∈ nextStep F (i + j)) :
    ∃ e : B ≃ₐ[K] Gr F, ∀ n b (hb : b ∈ ℬ n), e b = toGr F n ⟨ψ b, hψ n b hb⟩ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_graded F ℬ ψ hψ hinj hsurj
  refine ⟨AlgEquiv.ofLinearEquiv e ((he 0 1 SetLike.GradedOne.one_mem).trans
    ((toGr_eq_iff F 0 _ ⟨1, hF.one_mem⟩).2 hone)) fun a b => ?_, he⟩
  induction a using DirectSum.Decomposition.inductionOn ℬ with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a a' ha ha' => rw [add_mul, map_add, map_add, add_mul, ha, ha']
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add b b' hb hb' => rw [mul_add, map_add, map_add, mul_add, hb, hb']
    | homogeneous b =>
      rw [he _ _ a.2, he _ _ b.2, toGr_mul_toGr, he _ _ (SetLike.GradedMul.mul_mem a.2 b.2)]
      exact (toGr_eq_iff F _ _ _).2 (hmul _ _ a a.2 b b.2)

end Algebra

section Coalgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A] [AddCommGroup B] [Module K B] [Coalgebra K B]
  (F : VectorSpaceFiltration K A) [hF : IsFilteredCoalgebra F] [hε : Fact (HasFilteredCounit F)]
  (ℬ : ℕ → Submodule K B) [GradedCoalgebra ℬ] (ψ : B →ₗ[K] A)
  (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ step F n)

/-- **Recognition of the associated graded coalgebra.**  Let `B` be a graded coalgebra and `ψ` a
linear map from `B` to the filtered coalgebra `A` that sends elements of degree `n` to the `n`-th
subspace, induces bijections from the parts of `B` to the factors of the filtration, and respects
the counit and the coproduct up to elements that the factors divide out.  Then `B` is the associated
graded coalgebra of `A`. -/
theorem exists_coalgEquiv_of_graded (hinj : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ nextStep F n → b = 0)
    (hsurj : ∀ n, ∀ a ∈ step F n, ∃ b ∈ ℬ n, a - ψ b ∈ nextStep F n)
    (hcounit : ∀ b ∈ ℬ 0, Coalgebra.counit (R := K) (ψ b) = Coalgebra.counit (R := K) b)
    (hcomul : ∀ n, ∀ b ∈ ℬ n, Coalgebra.comul (R := K) (ψ b) -
      TensorProduct.map ψ ψ (Coalgebra.comul (R := K) b) ∈ nextStep (tensorSquare F) n) :
    ∃ e : B ≃ₗc[K] Gr F, ∀ n b (hb : b ∈ ℬ n), e b = toGr F n ⟨ψ b, hψ n b hb⟩ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_graded F ℬ ψ hψ hinj hsurj
  refine ⟨{ e with
    counit_comp := LinearMap.ext fun b => ?_
    map_comp_comul := LinearMap.ext fun b => ?_ }, he⟩
  · change Coalgebra.counit (R := K) (e b) = Coalgebra.counit (R := K) b
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | @homogeneous i b =>
      rw [he _ _ b.2]
      rcases eq_or_ne i 0 with rfl | hi
      · exact (counit_toGr_zero F _).trans (hcounit b b.2)
      · rw [counit_toGr_of_ne F hi, GradedCoalgebra.counit_eq_zero (𝒜 := ℬ) i hi b b.2]
  · change TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R := K) b) =
      Coalgebra.comul (R := K) (e b)
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | @homogeneous i b =>
      rw [he _ _ b.2]
      obtain ⟨hx, hx'⟩ : IsTensorSymbol F i
          (TensorProduct.map ψ ψ (Coalgebra.comul (R := K) (b : B)))
          (TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R := K) (b : B))) := by
        refine tensorAntidiagonal_induction (P := fun x => IsTensorSymbol F i
          (TensorProduct.map ψ ψ x) (TensorProduct.map e.toLinearMap e.toLinearMap x)) ?_
          (fun x y hx hy => ?_) (fun p q h a ha b hb => ?_)
          (GradedCoalgebra.comul_mem (𝒜 := ℬ) i b b.2)
        · rw [map_zero, map_zero]
          exact isTensorSymbol_zero i
        · rw [map_add, map_add]
          exact hx.add hy
        · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, he _ _ ha,
            he _ _ hb]
          exact isTensorSymbol_tmul (F := F) h ⟨ψ a, hψ p a ha⟩ ⟨ψ b, hψ q b hb⟩
      refine ((hF.isTensorSymbol_comul i ⟨ψ b, hψ i b b.2⟩).unique
        ⟨hF.comul_mem_step i _ (hψ i b b.2), hx'.trans ?_⟩).symm
      exact ((symbol_eq_iff (tensorSquare F) i ⟨_, hF.comul_mem_step i _ (hψ i b b.2)⟩
        ⟨_, hx⟩).2 (hcomul i b b.2)).symm

end Coalgebra

/-- **Recognition of the associated graded bialgebra.**  Let `B` be a graded bialgebra and `ψ` a
linear map from `B` to the filtered bialgebra `A` that sends elements of degree `n` to the `n`-th
subspace, induces bijections from the parts of `B` to the factors of the filtration, and respects
the operations up to elements that the factors divide out.  Then `B` is the associated graded
bialgebra of `A`. -/
theorem exists_bialgEquiv_of_graded [Ring A] [Bialgebra K A] [Ring B] [Bialgebra K B]
    (F : VectorSpaceFiltration K A) [hF : IsFilteredBialgebra F] [hε : Fact (HasFilteredCounit F)]
    (ℬ : ℕ → Submodule K B) [GradedBialgebra ℬ] (ψ : B →ₗ[K] A)
    (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ step F n)
    (hinj : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ nextStep F n → b = 0)
    (hsurj : ∀ n, ∀ a ∈ step F n, ∃ b ∈ ℬ n, a - ψ b ∈ nextStep F n)
    (hone : ψ 1 - 1 ∈ nextStep F 0)
    (hmul : ∀ i j, ∀ a ∈ ℬ i, ∀ b ∈ ℬ j, ψ (a * b) - ψ a * ψ b ∈ nextStep F (i + j))
    (hcounit : ∀ b ∈ ℬ 0, Coalgebra.counit (R := K) (ψ b) = Coalgebra.counit (R := K) b)
    (hcomul : ∀ n, ∀ b ∈ ℬ n, Coalgebra.comul (R := K) (ψ b) -
      TensorProduct.map ψ ψ (Coalgebra.comul (R := K) b) ∈ nextStep (tensorSquare F) n) :
    ∃ e : B ≃ₐc[K] Gr F, ∀ n b (hb : b ∈ ℬ n), e b = toGr F n ⟨ψ b, hψ n b hb⟩ := by
  obtain ⟨f, hf⟩ := exists_algEquiv_of_graded F ℬ ψ hψ hinj hsurj hone hmul
  obtain ⟨e, he⟩ := exists_coalgEquiv_of_graded F ℬ ψ hψ hinj hsurj hcounit hcomul
  have hef : e.toCoalgHom.toLinearMap = f.toLinearMap := LinearMap.ext fun b => by
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | homogeneous b => exact (he _ _ b.2).trans (hf _ _ b.2).symm
  have h1 := e.counit_comp
  have h2 := e.map_comp_comul
  rw [hef] at h1 h2
  exact ⟨.ofAlgEquiv f (AlgHom.toLinearMap_injective h1) (AlgHom.toLinearMap_injective h2), hf⟩

end Comparison

end Published5
