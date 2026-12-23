import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor
import Canon.Lemmas.SatakeCategory.DualGroup.Characters
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Maps of tensor products that act on the factors

A map of a tensor product of vector spaces that can be read in two ways as a map of some of the
factors is a tensor product of maps. If it is an automorphism of the product of two irreducible
representations, then it is a scalar.

## Main results

* `MainEquivalence.exists_eq_map_of_tmul`, `MainEquivalence.exists_eq_rTensor_of_tmul` and
  `MainEquivalence.exists_eq_tmul_of_exchange`: maps read in two ways.
* `MainEquivalence.exists_eq_smul_id_of_eq_map`: irreducible factors.
-/

universe u

open CategoryTheory MonoidalCategory FDComod
open scoped TensorProduct

namespace MainEquivalence

section Linear

variable {k A B C D : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

/-- Some pair of linear forms is not zero on a tensor that is not zero. -/
theorem exists_forms_ne_zero {x : A ⊗[k] B} (hx : x ≠ 0) : ∃ (φ : A →ₗ[k] k) (ψ : B →ₗ[k] k),
    LinearMap.mul' k k (TensorProduct.map φ ψ x) ≠ 0 := by
  let b₁ := Module.Basis.ofVectorSpace k A
  let b₂ := Module.Basis.ofVectorSpace k B
  by_contra! h'
  refine hx ((b₁.tensorProduct b₂).ext_elem fun ⟨i, j⟩ => ?_)
  have h₁ : (b₁.tensorProduct b₂).coord (i, j) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map (b₁.coord i) (b₂.coord j) :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  exact (LinearMap.congr_fun h₁ _).trans ((h' _ _).trans (by simp))

/-- If the product of maps of `A ⊗ B` and of `C ⊗ D` is the product of maps of `B ⊗ C` and of
`A ⊗ D`, then the first one is a tensor product. -/
theorem exists_eq_map_of_tmul {X : A ⊗[k] B →ₗ[k] A ⊗[k] B} {Y : C ⊗[k] D →ₗ[k] C ⊗[k] D}
    {X' : B ⊗[k] C →ₗ[k] B ⊗[k] C} {Y' : A ⊗[k] D →ₗ[k] A ⊗[k] D} (hY : Y ≠ 0)
    (h : ∀ a b c d, TensorProduct.assoc k A B (C ⊗[k] D) (X (a ⊗ₜ b) ⊗ₜ Y (c ⊗ₜ d)) =
      ((TensorProduct.assoc k B C D).toLinearMap ∘ₗ
        TensorProduct.mk k (B ⊗[k] C) D (X' (b ⊗ₜ c))).lTensor A (Y' (a ⊗ₜ d))) :
    ∃ (f : A →ₗ[k] A) (g : B →ₗ[k] B), X = TensorProduct.map f g := by
  obtain ⟨c, d, hcd⟩ : ∃ c d, Y (c ⊗ₜ d) ≠ 0 := by
    by_contra! hY'
    exact hY (TensorProduct.ext' hY')
  obtain ⟨φ, ψ, hφ⟩ := exists_forms_ne_zero hcd
  let K : A ⊗[k] (B ⊗[k] (C ⊗[k] D)) →ₗ[k] A ⊗[k] B := ((TensorProduct.rid k B).toLinearMap ∘ₗ
    (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor B).lTensor A
  have h₁ (x : A ⊗[k] B) (y : C ⊗[k] D) : K (TensorProduct.assoc k A B (C ⊗[k] D) (x ⊗ₜ y)) =
      LinearMap.mul' k k (TensorProduct.map φ ψ y) • x := by
    induction x with
    | zero => simp
    | add x x' h h' => simp [TensorProduct.add_tmul, h, h']
    | tmul a b => simp [K]
  have h₂ (x : B ⊗[k] C) (y : A ⊗[k] D) : K (((TensorProduct.assoc k B C D).toLinearMap ∘ₗ
      TensorProduct.mk k (B ⊗[k] C) D x).lTensor A y) =
        TensorProduct.rid k A (ψ.lTensor A y) ⊗ₜ TensorProduct.rid k B (φ.lTensor B x) := by
    induction y with
    | zero => simp
    | add y y' h h' => simp only [map_add, h, h', TensorProduct.add_tmul]
    | tmul a d =>
      induction x with
      | zero => simp
      | add x x' h h' =>
        simp only [map_add, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_apply, h, h',
          TensorProduct.tmul_add]
      | tmul b c => simp [K, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  refine ⟨(LinearMap.mul' k k (TensorProduct.map φ ψ (Y (c ⊗ₜ d))))⁻¹ •
    (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Y' ∘ₗ (TensorProduct.mk k A D).flip d,
    (TensorProduct.rid k B).toLinearMap ∘ₗ φ.lTensor B ∘ₗ X' ∘ₗ (TensorProduct.mk k B C).flip c,
      TensorProduct.ext' fun a b => ?_⟩
  have h₃ := congrArg K (h a b c d)
  rw [h₁, h₂, ← eq_inv_smul_iff₀ hφ] at h₃
  simpa [TensorProduct.smul_tmul'] using h₃

/-- A map that acts on `A ⊗ B` and on `B ⊗ C` only acts on `B`. -/
theorem exists_eq_rTensor_of_tmul [Nontrivial A] {X : A ⊗[k] B →ₗ[k] A ⊗[k] B}
    {Y : B ⊗[k] C →ₗ[k] B ⊗[k] C}
    (h : ∀ a b c, TensorProduct.assoc k A B C (X (a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ Y (b ⊗ₜ c)) :
    ∃ g : B →ₗ[k] B, Y = g.rTensor C := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[k] k, φ a = 1 := Module.Projective.exists_dual_eq_one k ha
  refine ⟨(TensorProduct.lid k B).toLinearMap ∘ₗ φ.rTensor B ∘ₗ X ∘ₗ TensorProduct.mk k A B a,
    TensorProduct.ext' fun b c => ?_⟩
  have h₁ (x : A ⊗[k] B) : TensorProduct.lid k (B ⊗[k] C)
      (φ.rTensor (B ⊗[k] C) (TensorProduct.assoc k A B C (x ⊗ₜ c))) =
        TensorProduct.lid k B (φ.rTensor B x) ⊗ₜ c := by
    induction x with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | tmul a b => simp [TensorProduct.smul_tmul']
  have h₂ := h₁ (X (a ⊗ₜ b))
  rw [h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, one_smul] at h₂
  exact h₂

/-- Let `C` come to its place between `A` and `B` from the left and from the right. If both ways
agree up to maps of `A ⊗ B`, then `C` passes `A` by the exchange of vectors, up to maps of `A` and
`C`. -/
theorem exists_eq_tmul_of_exchange [FiniteDimensional k A] {s : C ⊗[k] A →ₗ[k] A ⊗[k] C}
    {s' : B ⊗[k] C →ₗ[k] C ⊗[k] B} {X : A ⊗[k] B →ₗ[k] A ⊗[k] B} {Y : A ⊗[k] B ≃ₗ[k] A ⊗[k] B}
    (hs : s' ≠ 0)
    (h : ∀ a b c, s.rTensor B ((TensorProduct.assoc k C A B).symm (c ⊗ₜ X (a ⊗ₜ b))) =
      (TensorProduct.assoc k A C B).symm (s'.lTensor A
        (TensorProduct.assoc k A B C (Y (a ⊗ₜ b) ⊗ₜ c)))) :
    ∃ (f : A ≃ₗ[k] A) (g : C →ₗ[k] C), ∀ c a, s (c ⊗ₜ a) = f a ⊗ₜ g c := by
  obtain ⟨b, c, hbc⟩ : ∃ b c, s' (b ⊗ₜ c) ≠ 0 := by
    by_contra! hs'
    exact hs (TensorProduct.ext' hs')
  obtain ⟨φ, ψ, hφ⟩ := exists_forms_ne_zero hbc
  let K : (A ⊗[k] C) ⊗[k] B →ₗ[k] A ⊗[k] C :=
    (TensorProduct.rid k (A ⊗[k] C)).toLinearMap ∘ₗ ψ.lTensor (A ⊗[k] C)
  have h₁ (c : C) (x : A ⊗[k] B) : K (s.rTensor B ((TensorProduct.assoc k C A B).symm (c ⊗ₜ x))) =
      s (c ⊗ₜ TensorProduct.rid k A (ψ.lTensor A x)) := by
    induction x with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | tmul a b => simp [K, TensorProduct.tmul_smul]
  have h₂ (a : A) (x : C ⊗[k] B) : K ((TensorProduct.assoc k A C B).symm (a ⊗ₜ x)) =
      a ⊗ₜ TensorProduct.rid k C (ψ.lTensor C x) := by
    induction x with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | tmul c b => simp [K, TensorProduct.tmul_smul]
  let p : A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ X ∘ₗ
    Y.symm.toLinearMap ∘ₗ (TensorProduct.mk k A B).flip b
  let g : C →ₗ[k] C := (TensorProduct.rid k C).toLinearMap ∘ₗ ψ.lTensor C ∘ₗ s' ∘ₗ
    TensorProduct.mk k B C b
  have hp (c : C) (a : A) : s (c ⊗ₜ p a) = a ⊗ₜ g c := by
    have h' (t : A ⊗[k] B) : s.rTensor B ((TensorProduct.assoc k C A B).symm (c ⊗ₜ X t)) =
        (TensorProduct.assoc k A C B).symm (s'.lTensor A
          (TensorProduct.assoc k A B C (Y t ⊗ₜ c))) := by
      induction t with
      | zero => simp
      | add x x' h h' => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, h, h']
      | tmul a b => exact h a b c
    refine (h₁ c _).symm.trans ((congrArg K (h' (Y.symm (a ⊗ₜ b)))).trans ?_)
    rw [Y.apply_symm_apply]
    simp [h₂, g]
  have hg : g c ≠ 0 := fun h₀ => hφ (by
    have h₃ (x : C ⊗[k] B) : LinearMap.mul' k k (TensorProduct.map φ ψ x) =
        φ (TensorProduct.rid k C (ψ.lTensor C x)) := by
      induction x with
      | zero => simp
      | add x x' h h' => simp only [map_add, h, h']
      | tmul a b => simp [mul_comm]
    exact (h₃ _).trans ((congrArg φ h₀).trans (map_zero φ)))
  have hp' : Function.Injective p := (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra ha'
    refine SatakeTheory.tmul_ne_zero (k := k) ha' hg ?_
    rw [← hp, ha, TensorProduct.tmul_zero, map_zero]
  refine ⟨(LinearEquiv.ofInjectiveEndo p hp').symm, g, fun c a => ?_⟩
  rw [← hp]
  exact congrArg (fun a => s (c ⊗ₜ a))
    ((LinearEquiv.ofInjectiveEndo p hp').apply_symm_apply a).symm

end Linear

section Representations

variable {k L : Type u} [Field k] [CommRing L] [Bialgebra k L]

/-- Irreducible representations are not zero. -/
theorem nontrivial_irreducible (V : FDComod k L) [Simple V] : Nontrivial V :=
  Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V).bot_lt

instance (V W : FDComod k L) [Nontrivial V] [Nontrivial W] : Nontrivial (V ⊗ W : FDComod k L) :=
  inferInstanceAs (Nontrivial (V ⊗[k] W))

/-- Isomorphisms of representations that are not zero are not zero. -/
theorem toLinearMap_hom_ne_zero {V W : FDComod k L} [Nontrivial V] (e : V ≅ W) :
    Hom.toLinearMap e.hom ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (((isIso_iff_bijective_toLinearMap e.hom).1 inferInstance).1
    (by rw [h, LinearMap.zero_apply, LinearMap.zero_apply]))

/-- Products with a representation that is not zero are faithful. -/
theorem eq_of_whiskerRight_eq {V W S : FDComod k L} [Nontrivial S] {f g : V ⟶ W}
    (h : f ▷ S = g ▷ S) : f = g := by
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  refine hom_ext (LinearMap.ext fun v => ?_)
  have h₁ : Hom.toLinearMap f v ⊗ₜ[k] s = Hom.toLinearMap g v ⊗ₜ s :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap h) (v ⊗ₜ s)
  by_contra h₂
  refine SatakeTheory.tmul_ne_zero (k := k) (sub_ne_zero.2 h₂) hs ?_
  rw [TensorProduct.sub_tmul, h₁, sub_self]

/-- An endomorphism is an isomorphism if its product with a representation that is not zero is. -/
theorem isIso_of_isIso_whiskerLeft {V S : FDComod k L} [Nontrivial S] {f : V ⟶ V}
    (h : IsIso (S ◁ f)) : IsIso f := by
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hf : Function.Injective (Hom.toLinearMap f) := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h₂
    refine SatakeTheory.tmul_ne_zero (k := k) hs h₂ (((isIso_iff_bijective_toLinearMap _).1 h).1 ?_)
    rw [map_zero]
    exact (congrArg (s ⊗ₜ[k] ·) hv).trans (TensorProduct.tmul_zero _ _)
  exact (isIso_iff_bijective_toLinearMap f).2 ⟨hf, LinearMap.injective_iff_surjective.1 hf⟩

/-- Endomorphisms of irreducible representations are scalars. -/
theorem exists_eq_smul_id [IsAlgClosed k] {V : FDComod k L} [Simple V] (f : V ⟶ V) :
    ∃ c : k, f = c • 𝟙 V :=
  have : Module.Finite k (V ⟶ V) := inferInstanceAs (Module.Finite k (homSubmodule V V))
  have ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  ⟨c, hc.symm⟩

/-- Automorphisms of irreducible representations are scalars that are not zero. -/
theorem exists_hom_eq_smul_id [IsAlgClosed k] {V : FDComod k L} [Simple V] (e : V ≅ V) :
    ∃ c : k, c ≠ 0 ∧ e.hom = c • 𝟙 V := by
  have := nontrivial_irreducible V
  obtain ⟨c, hc⟩ := exists_eq_smul_id e.hom
  exact ⟨c, fun h => toLinearMap_hom_ne_zero e (by rw [hc, h, zero_smul, toLinearMap_zero]), hc⟩

/-- The character is the sum of the diagonal coefficients in any basis. -/
theorem character_eq_sum (M : FDComod k L) {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    SatakeCategory.character M = ∑ i, coeffMap M (b.coord i) (b i) := by
  classical
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
  rw [map_sub, sub_eq_zero, SatakeCategory.apply_character, map_sum,
    LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← apply_act, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

variable [CharZero k]

/-- The character of a representation that is not zero is not zero. -/
theorem character_ne_zero (M : FDComod k L) [Nontrivial M] : SatakeCategory.character M ≠ 0 := by
  intro h
  have h₁ := SatakeCategory.apply_character M (Coalgebra.counit (R := k))
  rw [h, map_zero, act_counit, LinearMap.trace_id] at h₁
  exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 h₁.symm)

variable [IsDomain L]

/-- **The factors of a map of tensor products are maps of representations.** -/
theorem mem_homSubmodule_of_eq_map {A B : FDComod k L} [Nontrivial A] (X : A ⊗ B ⟶ A ⊗ B)
    (f : A ≃ₗ[k] A) {g : B →ₗ[k] B}
    (h : Hom.toLinearMap X = TensorProduct.map f.toLinearMap g) : g ∈ homSubmodule B B := by
  have hX : ∀ (ξ : A →ₗ[k] k) (ζ : B →ₗ[k] k) (v : A) (w : B),
      coeffMap A ξ (f v) * coeffMap B ζ (g w) =
        coeffMap A (ξ ∘ₗ f.toLinearMap) v * coeffMap B (ζ ∘ₗ g) w := fun ξ ζ v w => by
    rw [← coeffMap_tensor, ← coeffMap_tensor, TensorProduct.map_comp, ← LinearMap.comp_assoc]
    have h₁ := coeffMap_hom X (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) (v ⊗ₜ[k] w)
    rw [h] at h₁
    exact h₁
  refine mem_homSubmodule_of_forall_act_comm g fun φ => LinearMap.ext fun w => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ζ => ?_)
  rw [map_sub, sub_eq_zero]
  change (ζ ∘ₗ g) (act φ B w) = ζ (act φ B (g w))
  rw [apply_act, apply_act]
  congr 1
  refine mul_left_cancel₀ (character_ne_zero A) ?_
  let b := Module.finBasis k A
  nth_rw 1 [character_eq_sum A b]
  rw [character_eq_sum A (b.map f), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.map_apply, hX, show (b.map f).coord i ∘ₗ f.toLinearMap = b.coord i from
    LinearMap.ext fun v => by simp]

/-- **An automorphism of the product of two irreducible representations that acts on each factor is
a scalar.** -/
theorem exists_eq_smul_id_of_eq_map [IsAlgClosed k] {A B : FDComod k L} [Simple A] [Simple B]
    (X : A ⊗ B ⟶ A ⊗ B) [IsIso X] {f : A →ₗ[k] A} {g : B →ₗ[k] B}
    (h : Hom.toLinearMap X = TensorProduct.map f g) : ∃ r : k, X = r • 𝟙 (A ⊗ B) := by
  have := nontrivial_irreducible A
  have := nontrivial_irreducible B
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra ha'
    refine SatakeTheory.tmul_ne_zero (k := k) ha' hb
      (((isIso_iff_bijective_toLinearMap X).1 inferInstance).1 ?_)
    rw [h, map_zero, TensorProduct.map_tmul, ha, TensorProduct.zero_tmul]
  obtain ⟨c, hc⟩ := exists_eq_smul_id
    (ofHom g (mem_homSubmodule_of_eq_map X (.ofInjectiveEndo f hf) h))
  have hc' (b : B) : g b = c • b := LinearMap.congr_fun (congrArg Hom.toLinearMap hc) b
  have hc₀ : Hom.toLinearMap ((β_ B A).hom ≫ X ≫ (β_ A B).hom) =
      TensorProduct.map (LinearEquiv.refl k B).toLinearMap (c • f) :=
    TensorProduct.ext' fun b a => by
      change TensorProduct.comm k A B (Hom.toLinearMap X (a ⊗ₜ b)) = _
      rw [h]
      refine Eq.trans (b := g b ⊗ₜ[k] f a) rfl ?_
      rw [hc', TensorProduct.smul_tmul]
      rfl
  obtain ⟨d, hd⟩ := exists_eq_smul_id (ofHom (c • f) (mem_homSubmodule_of_eq_map _ _ hc₀))
  have hd' (a : A) : c • f a = d • a := LinearMap.congr_fun (congrArg Hom.toLinearMap hd) a
  refine ⟨d, hom_ext (TensorProduct.ext' fun a b => ?_)⟩
  rw [h, TensorProduct.map_tmul, hc', TensorProduct.tmul_smul, TensorProduct.smul_tmul', hd']
  rfl

end Representations

end MainEquivalence
