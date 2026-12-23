/-
Étale algebras of completely anisotropic categories.
-/
import Canon.Lemmas.Bimod.CornerAlgebra
import Canon.Lemmas.Bimod.PrimitiveIdempotent
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.EtaleAlgebra

/-!
# Étale algebras of completely anisotropic categories

In a braided fusion category every étale algebra is a product of connected ones.  So the category
is completely anisotropic exactly if it has no étale algebras but the trivial ones, the products of
copies of the unit algebra.

* `TensorCat.isCompletelyAnisotropic_iff_forall_etale`: this criterion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe w v u

namespace TensorCat

section Commutative

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : Mon C}
  [IsCommMonObj A.X]

/-- In a commutative algebra left and right multiplication by an element agree. -/
private theorem mulRightElt_eq_mulLeftElt (e : 𝟙_ C ⟶ A.X) : mulRightElt A e = mulLeftElt A e := by
  have h : A.X ◁ e ≫ μ[A.X] = (β_ A.X (𝟙_ C)).hom ≫ e ▷ A.X ≫ μ[A.X] := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, IsCommMonObj.mul_comm]
  simp [mulRightElt, mulLeftElt, h]

omit [BraidedCategory C] [IsCommMonObj A.X] in
/-- Multiplication of the unit by an element. -/
private theorem one_mulLeftElt (e : 𝟙_ C ⟶ A.X) : η[A.X] ≫ mulLeftElt A e = e := by
  rw [mulLeftElt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

variable (K : Corner A)

/-- The projection onto a corner of a commutative algebra and the inclusion give multiplication by
the idempotent. -/
private theorem Corner.π_ι_eq : K.π ≫ K.ι = mulLeftElt A K.e := by
  rw [K.π_ι, mulRightElt_eq_mulLeftElt, K.mulLeftElt_idem]

/-- The projection onto a corner of a commutative algebra is a homomorphism. -/
private theorem Corner.isMonHom_π : letI := K.monObj; IsMonHom K.π := by
  let _ := K.monObj
  refine ⟨?_, ?_⟩
  · change η[A.X] ≫ K.π = K.e ≫ K.π
    rw [← one_mulLeftElt K.e, ← K.π_ι_eq, Category.assoc, Category.assoc, K.ι_π, Category.comp_id]
  · change μ[A.X] ≫ K.π = (K.π ⊗ₘ K.π) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
    have h : (mulLeftElt A K.e ⊗ₘ mulLeftElt A K.e) ≫ μ[A.X] = μ[A.X] ≫ K.π ≫ K.ι := by
      rw [K.π_ι_eq, MonoidalCategory.tensorHom_def, Category.assoc]
      conv_lhs => rw [← mulRightElt_eq_mulLeftElt, whiskerLeft_mulRightElt_mul,
        mulRightElt_eq_mulLeftElt, ← Category.assoc, mulLeftElt_whiskerRight_mul, Category.assoc,
        K.mulLeftElt_idem]
    rw [tensorHom_comp_tensorHom_assoc, K.π_ι_eq, reassoc_of% h, K.ι_π, Category.comp_id]

/-- A corner of a commutative algebra is commutative. -/
private theorem Corner.isCommMonObj : letI := K.monObj; IsCommMonObj K.X := by
  let _ := K.monObj
  have := K.isMonHom_π
  have : IsSplitEpi (K.π ⊗ₘ K.π) := IsSplitEpi.mk' ⟨K.ι ⊗ₘ K.ι, by
    rw [tensorHom_comp_tensorHom, K.ι_π, id_tensorHom_id]⟩
  refine ⟨?_⟩
  rw [← cancel_epi (K.π ⊗ₘ K.π), BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
    IsCommMonObj.mul_comm_assoc]

variable [Preadditive C] [MonoidalPreadditive C]

omit [BraidedCategory C] [IsCommMonObj A.X] in
private theorem mulLeftElt_one_sub (e : 𝟙_ C ⟶ A.X) :
    mulLeftElt A (η[A.X] - e) = 𝟙 A.X - mulLeftElt A e := by
  have h : (η[A.X] - e) ▷ A.X = η[A.X] ▷ A.X - e ▷ A.X := (tensorRight A.X).map_sub
  rw [mulLeftElt, h, Preadditive.sub_comp, Preadditive.comp_sub, MonObj.one_mul, Iso.inv_hom_id]
  rfl

omit [BraidedCategory C] [IsCommMonObj A.X] in
/-- The complementary element of an idempotent is idempotent. -/
private theorem mul_one_sub : (λ_ (𝟙_ C)).inv ≫ ((η[A.X] - K.e) ⊗ₘ (η[A.X] - K.e)) ≫ μ[A.X] =
    η[A.X] - K.e := by
  rw [← comp_mulLeftElt, mulLeftElt_one_sub, Preadditive.comp_sub, Category.comp_id,
    Preadditive.sub_comp, one_mulLeftElt, K.e_mulLeftElt, sub_self, sub_zero]

end Commutative

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- In a completely anisotropic category étale algebras are sums of unit algebras. -/
private theorem IsCompletelyAnisotropic.exists_isMonHom [IsFusion k C]
    (hC : IsCompletelyAnisotropic k C) {A : C} [MonObj A] (hA : IsEtaleAlgebra A) :
    ∃ (n : ℕ) (p : Fin n → (A ⟶ 𝟙_ C)) (q : Fin n → (𝟙_ C ⟶ A)), (∀ i, IsMonHom (p i)) ∧
      ∑ i, p i ≫ q i = 𝟙 A ∧ ∀ i j, q i ≫ p j = if i = j then 𝟙 _ else 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin (P Q : C) : Module.Finite k (P ⟶ Q) := IsLocallyFinite.finite_hom P Q
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have hreg : ∀ {P Q : C} (f : P ⟶ Q), ∃ g : Q ⟶ P, f ≫ g ≫ f = f :=
    fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f
  induction h : Module.finrank k (𝟙_ C ⟶ A) using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  obtain ⟨hcomm, hsep⟩ := hA
  by_cases hη : η[A] = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    have h0 : (𝟙 A) = 0 := by
      rw [← Iso.inv_hom_id (λ_ A), ← MonObj.one_mul, hη, MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero]
    exact h0.symm
  let B : Mon C := Mon.mk A
  have : IsCommMonObj B.X := hcomm
  obtain ⟨e, he, he0, -, hprim⟩ := exists_primitive_idempotent B k hfin hsep hreg (𝟙 _)
    (Category.id_comp _) (by rwa [Category.id_comp])
  obtain ⟨K, rfl⟩ := Corner.exists_of_idem B e he
  -- the complementary idempotent
  obtain ⟨L, hL⟩ := Corner.exists_of_idem B (η[B.X] - K.e) (mul_one_sub K)
  have hetale (K : Corner B) : letI := K.monObj; IsEtaleAlgebra K.X := by
    let _ := K.monObj
    obtain ⟨c, hc, hfull⟩ := exists_central_full B hsep hreg K.e
    obtain ⟨b, hb, hb'⟩ := K.exists_copairing c hc hfull
    exact ⟨K.isCommMonObj, isSeparableAlgebra_of_central_copairing b hb hb'⟩
  have hK : K.π ≫ K.ι = mulLeftElt B K.e := K.π_ι_eq
  have hL' : L.π ≫ L.ι = 𝟙 A - mulLeftElt B K.e := by
    rw [L.π_ι_eq, hL]
    exact mulLeftElt_one_sub K.e
  have hKL : K.ι ≫ L.π = 0 := by
    have h1 : K.ι ≫ (L.π ≫ L.ι) ≫ L.π = 0 := by
      rw [hL', ← Category.assoc, Preadditive.comp_sub, Category.comp_id, K.ι_mulLeftElt, sub_self,
        zero_comp]
    rwa [Category.assoc, L.ι_π, Category.comp_id] at h1
  have hLE : L.ι ≫ mulLeftElt B K.e = 0 := by
    have h1 := L.ι_mulLeftElt
    rwa [hL, mulLeftElt_one_sub, Preadditive.comp_sub, Category.comp_id, sub_eq_self] at h1
  have hLK : L.ι ≫ K.π = 0 := by
    have h1 : L.ι ≫ (K.π ≫ K.ι) ≫ K.π = 0 := by
      rw [hK, ← Category.assoc, hLE, zero_comp]
    rwa [Category.assoc, K.ι_π, Category.comp_id] at h1
  -- the summand of the idempotent is the unit algebra
  obtain ⟨φ, hφ⟩ : letI := K.monObj; ∃ φ : K.X ≅ 𝟙_ C, IsMonHom φ.hom := by
    let _ := K.monObj
    refine hC K.X ⟨(hetale K).1, (hetale K).2, ?_⟩
    rw [finrank_eq_one_iff_of_nonzero' η[K.X] (K.one_ne_zero he0)]
    exact fun y => (K.exists_eq_smul_one k hprim y).imp fun _ h => h.symm
  -- the other summand has fewer elements
  have hlt : Module.finrank k (𝟙_ C ⟶ L.X) < n := by
    have hinj : Function.Injective (Linear.rightComp k (𝟙_ C) L.ι) := fun x y h => by
      have h1 : (x ≫ L.ι) ≫ L.π = (y ≫ L.ι) ≫ L.π := congrArg (· ≫ L.π) h
      simpa [L.ι_π] using h1
    rw [← LinearMap.finrank_range_of_inj hinj, ← h]
    refine Submodule.finrank_lt fun htop => he0 ?_
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 htop K.e
    have hx : x ≫ L.ι = K.e := hx
    have h1 : (x ≫ L.ι) ≫ mulLeftElt B K.e = 0 := by rw [Category.assoc, hLE, comp_zero]
    rwa [hx, K.e_mulLeftElt] at h1
  let _ := K.monObj
  let _ := L.monObj
  obtain ⟨m, p, q, hp, hpq, hqp⟩ := ih _ hlt (hetale L) rfl
  have := K.isMonHom_π
  have := L.isMonHom_π
  refine ⟨m + 1, Fin.cons (K.π ≫ φ.hom) fun i => L.π ≫ p i,
    Fin.cons (φ.inv ≫ K.ι) fun i => q i ≫ L.ι, fun i => ?_, ?_, fun i j => ?_⟩
  · cases i using Fin.cases with
    | zero => exact inferInstanceAs (IsMonHom (K.π ≫ φ.hom))
    | succ i =>
      have := hp i
      exact inferInstanceAs (IsMonHom (L.π ≫ p i))
  · have h1 : ∑ i, (L.π ≫ p i) ≫ q i ≫ L.ι = L.π ≫ L.ι := by
      have h2 : L.π ≫ (∑ i, p i ≫ q i) ≫ L.ι = L.π ≫ L.ι := by rw [hpq, Category.id_comp]
      rw [← h2, Preadditive.sum_comp, Preadditive.comp_sum]
      simp
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [h1, hL', Category.assoc, Iso.hom_inv_id_assoc, hK, add_sub_cancel]
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [reassoc_of% K.ι_π]
      | succ j => simp [reassoc_of% hKL, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [reassoc_of% hLK, Fin.succ_ne_zero]
      | succ j => simp [reassoc_of% L.ι_π, hqp]

/-- **There are no non-trivial étale algebras in completely anisotropic categories.**  A braided
fusion category is completely anisotropic exactly if every étale algebra is a product of finitely
many copies of the unit algebra. -/
theorem isCompletelyAnisotropic_iff_forall_etale [IsFusion k C] :
    IsCompletelyAnisotropic k C ↔ ∀ (A : C) [MonObj A], IsEtaleAlgebra A →
      ∃ (n : ℕ) (p : Fin n → (A ⟶ 𝟙_ C)), (∀ i, IsMonHom (p i)) ∧
        Nonempty (IsLimit (Fan.mk A p)) := by
  refine ⟨fun hC A _ hA => ?_, fun h A _ hA => ?_⟩
  · obtain ⟨n, p, q, hp, h, hqp⟩ := hC.exists_isMonHom hA
    let b : Bicone fun _ : Fin n => 𝟙_ C :=
      { pt := A, π := p, ι := q, ι_π := fun i j => by rw [hqp]; split_ifs <;> rfl }
    exact ⟨n, p, hp, ⟨(isBilimitOfTotal b h).isLimit⟩⟩
  · obtain ⟨n, p, hp, ⟨hl⟩⟩ := h A ⟨hA.1, hA.2.1⟩
    have hu : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
      (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
        IsFusion.unit_end).finrank_eq.symm.trans (Module.finrank_self k)
    obtain rfl : n = 1 := by
      have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (𝟙_ C)
      let f : (𝟙_ C ⟶ A) →ₗ[k] Fin n → (𝟙_ C ⟶ 𝟙_ C) :=
        LinearMap.pi fun i => Linear.rightComp k (𝟙_ C) (p i)
      have hf : Function.Bijective f := by
        refine ⟨fun x y hxy => ?_, fun x => ?_⟩
        · exact hl.hom_ext fun i => congrFun hxy i.as
        · exact ⟨Fan.IsLimit.lift hl x, funext fun i => Fan.IsLimit.fac hl x i⟩
      have h1 := (LinearEquiv.ofBijective f hf).finrank_eq
      simpa [hA.2.2, Module.finrank_pi_fintype, hu] using h1.symm
    let q : 𝟙_ C ⟶ A := Fan.IsLimit.lift hl fun _ => 𝟙 (𝟙_ C)
    have hq (i : Fin 1) : q ≫ p i = 𝟙 (𝟙_ C) := Fan.IsLimit.fac hl _ i
    refine ⟨⟨p 0, q, hl.hom_ext fun ⟨i⟩ => ?_, hq 0⟩, hp 0⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (p 0 ≫ q) ≫ p 0 = 𝟙 A ≫ p 0
    rw [Category.assoc, hq, Category.comp_id, Category.id_comp]

end TensorCat
