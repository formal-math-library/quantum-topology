/-
The Kac–Moody algebra of a root datum and Serre's Lie algebra of its Cartan matrix.
-/
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraSerre
import Canon.QuantumGroup.SymmetricPairClassical
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup

/-!
# Kac–Moody algebras and Serre's presentation

Serre's Lie algebra of a Cartan datum has one element `h_i` for each index, and the Kac–Moody
algebra of a root datum of the same type has an element `h_y` for each coweight `y`.  The first maps
to the second, generator by generator, and when the simple coroots are a basis of the coweights the
two algebras are the same.

* `SharedLemmasB.existsUnique_lieHom_kacMoody`: the homomorphism `h_i ↦ h_(α_i^∨)`.
* `SharedLemmasB.exists_lieEquiv_kacMoody`: it is an isomorphism for a basis of simple coroots.
-/

noncomputable section

open CartanMatrix QuantumGroup QuantumGroup.ReductiveDatum Matrix.RootDatum
open KacMoodyAlgebra (gen)
open lieAlgebra

namespace SharedLemmasB

variable {I X Y : Type*} [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]

section Relations

variable {C : Matrix I I ℤ} (D : C.RootDatum X Y)

/-- The quotient map onto the Kac–Moody algebra of a root datum. -/
def kacMoodyMk : FreeLieAlgebra ℂ (KacMoodyGen I Y) →ₗ⁅ℂ⁆ D.KacMoodyAlgebra ℂ where
  toFun := LieSubmodule.Quotient.mk
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket _ x y

/-- The relations hold in the Kac–Moody algebra. -/
theorem kacMoodyMk_eq_zero {x : FreeLieAlgebra ℂ (KacMoodyGen I Y)}
    (hx : x ∈ D.kacMoodyRelations ℂ) : kacMoodyMk D x = 0 :=
  LieSubmodule.Quotient.mk_eq_zero'.2 (LieSubmodule.subset_lieSpan hx)

/-- The element `h_y` is additive in the coweight `y`. -/
theorem gen_H_add (y y' : Y) : gen D ℂ (.H (y + y')) = gen D ℂ (.H y) + gen D ℂ (.H y') := by
  have h := kacMoodyMk_eq_zero D (Or.inl ⟨y, y', rfl⟩)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- The elements `h_y` commute. -/
theorem lie_gen_H_H (y y' : Y) : ⁅gen D ℂ (.H y), gen D ℂ (.H y')⁆ = 0 :=
  ((kacMoodyMk D).map_lie _ _).symm.trans (kacMoodyMk_eq_zero D (Or.inr (Or.inl ⟨y, y', rfl⟩)))

/-- The relation `[h_y, e_i] = ⟨y, α_i⟩ e_i`. -/
theorem lie_gen_H_E (y : Y) (i : I) :
    ⁅gen D ℂ (.H y), gen D ℂ (.E i)⁆ = D.pairing y (D.simpleRoot i) • gen D ℂ (.E i) := by
  have h := kacMoodyMk_eq_zero D (Or.inr (Or.inr (Or.inl ⟨y, i, rfl⟩)))
  rw [map_sub, LieHom.map_lie, map_zsmul, sub_eq_zero] at h
  exact h

/-- The relation `[h_y, f_i] = -⟨y, α_i⟩ f_i`. -/
theorem lie_gen_H_F (y : Y) (i : I) :
    ⁅gen D ℂ (.H y), gen D ℂ (.F i)⁆ = -(D.pairing y (D.simpleRoot i) • gen D ℂ (.F i)) := by
  have h := kacMoodyMk_eq_zero D (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, i, rfl⟩))))
  rw [map_add, LieHom.map_lie, map_zsmul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The relation `[e_i, f_j] = δ_ij h_(α_i^∨)`. -/
theorem lie_gen_E_F (i j : I) :
    ⁅gen D ℂ (.E i), gen D ℂ (.F j)⁆ = if i = j then gen D ℂ (.H (D.simpleCoroot i)) else 0 := by
  have h := kacMoodyMk_eq_zero D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))))
  rw [map_sub, LieHom.map_lie, sub_eq_zero] at h
  refine h.trans ?_
  split_ifs
  exacts [rfl, map_zero _]

/-- Serre's relation between the elements `e_i` of the Kac–Moody algebra. -/
theorem ad_pow_gen_E {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ _ (gen D ℂ (.E i)) ^ (1 - C i j).toNat) (gen D ℂ (.E j)) = 0 := by
  have h := kacMoodyMk_eq_zero D
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))))
  rw [map_ad_pow] at h
  exact h

/-- Serre's relation between the elements `f_i` of the Kac–Moody algebra. -/
theorem ad_pow_gen_F {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ _ (gen D ℂ (.F i)) ^ (1 - C i j).toNat) (gen D ℂ (.F j)) = 0 := by
  have h := kacMoodyMk_eq_zero D
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))))))
  rw [map_ad_pow] at h
  exact h

end Relations

variable (C : CartanDatum I) (D : C.cartan.RootDatum X Y)

/-- **Serre's Lie algebra maps to the Kac–Moody algebra of every root datum of its type**, in
exactly one way with `e_i`, `f_i` going to `e_i`, `f_i`; the element `h_i` goes to `h_(α_i^∨)`. -/
theorem existsUnique_lieHom_kacMoody :
    ∃! φ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ D.KacMoodyAlgebra ℂ,
      (∀ i, φ (C.serreGenerator (.E i)) = gen D ℂ (.E i)) ∧
        (∀ i, φ (C.serreGenerator (.F i)) = gen D ℂ (.F i)) ∧
          ∀ i, φ (C.serreGenerator (.H i)) = gen D ℂ (.H (D.simpleCoroot i)) := by
  let g : Generators I → D.KacMoodyAlgebra ℂ
    | .H i => gen D ℂ (.H (D.simpleCoroot i))
    | .E i => gen D ℂ (.E i)
    | .F i => gen D ℂ (.F i)
  let G : FreeLieAlgebra ℂ (Generators I) →ₗ⁅ℂ⁆ D.KacMoodyAlgebra ℂ := FreeLieAlgebra.lift ℂ g
  have hG : ∀ x, G (FreeLieAlgebra.of ℂ x) = g x := fun x => FreeLieAlgebra.lift_of_apply _ _
  have hn : ∀ {i j : I}, i ≠ j → (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := by
    intro i j hij
    have := C.cartan_nonpos i j hij
    omega
  refine ⟨lieQuotLift G (Relations.toIdeal ℂ C.cartan) (LieSubmodule.lieSpan_le.2 ?_),
    ⟨fun i => hG _, fun i => hG _, fun i => hG _⟩, fun ψ hψ => serre_hom_ext ℂ C.cartan
      (fun i => (hψ.2.2 i).trans (hG (.H i)).symm) (fun i => (hψ.1 i).trans (hG (.E i)).symm)
      fun i => (hψ.2.1 i).trans (hG (.F i)).symm⟩
  rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
      ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
  · change G ⁅FreeLieAlgebra.of ℂ (Generators.H i), FreeLieAlgebra.of ℂ (Generators.H j)⁆ = 0
    rw [LieHom.map_lie, hG, hG]
    exact lie_gen_H_H D _ _
  · change G (Relations.EF ℂ (i, j)) = 0
    by_cases hij : i = j
    · subst hij
      have h' : Relations.EF ℂ (i, i) = ⁅FreeLieAlgebra.of ℂ (Generators.E i),
          FreeLieAlgebra.of ℂ (Generators.F i)⁆ - FreeLieAlgebra.of ℂ (Generators.H i) :=
        if_pos rfl
      rw [h', map_sub, LieHom.map_lie, hG, hG, hG, sub_eq_zero]
      exact (lie_gen_E_F D i i).trans (if_pos rfl)
    · have h' : Relations.EF ℂ (i, j) = ⁅FreeLieAlgebra.of ℂ (Generators.E i),
          FreeLieAlgebra.of ℂ (Generators.F j)⁆ :=
        if_neg hij
      rw [h', LieHom.map_lie, hG, hG]
      exact (lie_gen_E_F D i j).trans (if_neg hij)
  · change G (⁅FreeLieAlgebra.of ℂ (Generators.H i), FreeLieAlgebra.of ℂ (Generators.E j)⁆ -
      C.cartan i j • FreeLieAlgebra.of ℂ (Generators.E j)) = 0
    rw [map_sub, LieHom.map_lie, map_zsmul, hG, hG, sub_eq_zero,
      ← D.pairing_simpleCoroot_simpleRoot]
    exact lie_gen_H_E D _ j
  · change G (⁅FreeLieAlgebra.of ℂ (Generators.H i), FreeLieAlgebra.of ℂ (Generators.F j)⁆ +
      C.cartan i j • FreeLieAlgebra.of ℂ (Generators.F j)) = 0
    rw [map_add, LieHom.map_lie, map_zsmul, hG, hG, ← D.pairing_simpleCoroot_simpleRoot,
      ← eq_neg_iff_add_eq_zero]
    exact lie_gen_H_F D _ j
  · change G ((LieAlgebra.ad ℂ _ (FreeLieAlgebra.of ℂ (Generators.E i)) ^ (-C.cartan i j).toNat)
      ⁅FreeLieAlgebra.of ℂ (Generators.E i), FreeLieAlgebra.of ℂ (Generators.E j)⁆) = 0
    by_cases hij : i = j
    · rw [hij, lie_self, map_zero, map_zero]
    · rw [map_ad_pow, LieHom.map_lie, hG, hG]
      have h := ad_pow_gen_E D hij
      rw [hn hij, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at h
      exact h
  · change G ((LieAlgebra.ad ℂ _ (FreeLieAlgebra.of ℂ (Generators.F i)) ^ (-C.cartan i j).toNat)
      ⁅FreeLieAlgebra.of ℂ (Generators.F i), FreeLieAlgebra.of ℂ (Generators.F j)⁆) = 0
    by_cases hij : i = j
    · rw [hij, lie_self, map_zero, map_zero]
    · rw [map_ad_pow, LieHom.map_lie, hG, hG]
      have h := ad_pow_gen_F D hij
      rw [hn hij, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at h
      exact h

/-- **For a root datum whose simple coroots are a basis of the coweights the Kac–Moody algebra is
Serre's Lie algebra**, with the same generators `e_i`, `f_i` and with `h_(α_i^∨) = h_i`. -/
theorem exists_lieEquiv_kacMoody (b : Module.Basis I ℤ Y) (hb : ∀ i, b i = D.simpleCoroot i) :
    ∃ θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ D.KacMoodyAlgebra ℂ,
      (∀ i, θ (C.serreGenerator (.E i)) = gen D ℂ (.E i)) ∧
        (∀ i, θ (C.serreGenerator (.F i)) = gen D ℂ (.F i)) ∧
          ∀ i, θ (C.serreGenerator (.H i)) = gen D ℂ (.H (D.simpleCoroot i)) := by
  obtain ⟨φ, ⟨hE, hF, hH⟩, -⟩ := existsUnique_lieHom_kacMoody C D
  let η : Y →ₗ[ℤ] Matrix.ToLieAlgebra ℂ C.cartan := b.constr ℤ fun i => C.serreGenerator (.H i)
  have hη : ∀ i, η (D.simpleCoroot i) = C.serreGenerator (.H i) := fun i => by
    rw [← hb]
    exact b.constr_basis ℤ _ i
  have ind : ∀ P : Y → Prop, (∀ i, P (D.simpleCoroot i)) → P 0 →
      (∀ y y', P y → P y' → P (y + y')) → (∀ y, P y → P (-y)) → ∀ y, P y := by
    intro P h1 h0 hadd hneg y
    have hy : y ∈ AddSubgroup.closure (Set.range b) := by
      have h := b.mem_span y
      rwa [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at h
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact (hb i).symm ▸ h1 i
    | zero => exact h0
    | add y y' _ _ h h' => exact hadd y y' h h'
    | neg y _ h => exact hneg y h
  let g : KacMoodyGen I Y → Matrix.ToLieAlgebra ℂ C.cartan
    | .H y => η y
    | .E i => C.serreGenerator (.E i)
    | .F i => C.serreGenerator (.F i)
  let G : FreeLieAlgebra ℂ (KacMoodyGen I Y) →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
    FreeLieAlgebra.lift ℂ g
  have hG : ∀ x, G (FreeLieAlgebra.of ℂ x) = g x := fun x => FreeLieAlgebra.lift_of_apply _ _
  have hHH : ∀ y y', ⁅η y, η y'⁆ = 0 := fun y y' => by
    refine ind (fun y => ⁅η y, η y'⁆ = 0) (fun i => ?_) (by simp)
      (fun a b ha hb => by simp [add_lie, ha, hb]) (fun a ha => by simp [ha]) y
    refine ind (fun y' => ⁅η (D.simpleCoroot i), η y'⁆ = 0) (fun j => ?_) (by simp)
      (fun a b ha hb => by simp [lie_add, ha, hb]) (fun a ha => by simp [ha]) y'
    rw [hη, hη]
    exact serre_lie_H_H ℂ C.cartan i j
  have hHE : ∀ y j, ⁅η y, C.serreGenerator (.E j)⁆ =
      D.pairing y (D.simpleRoot j) • C.serreGenerator (.E j) := fun y j => by
    refine ind (fun y => ⁅η y, C.serreGenerator (.E j)⁆ =
      D.pairing y (D.simpleRoot j) • C.serreGenerator (.E j)) (fun i => ?_) (by simp)
      (fun a b ha hb => by simp [add_lie, add_smul, ha, hb]) (fun a ha => by simp [ha]) y
    rw [hη, D.pairing_simpleCoroot_simpleRoot, ← Int.cast_smul_eq_zsmul ℂ]
    exact serre_lie_H_E ℂ C.cartan i j
  have hHF : ∀ y j, ⁅η y, C.serreGenerator (.F j)⁆ =
      -(D.pairing y (D.simpleRoot j) • C.serreGenerator (.F j)) := fun y j => by
    refine ind (fun y => ⁅η y, C.serreGenerator (.F j)⁆ =
      -(D.pairing y (D.simpleRoot j) • C.serreGenerator (.F j))) (fun i => ?_) (by simp)
      (fun a b ha hb => by simp [add_lie, add_smul, ha, hb, add_comm])
      (fun a ha => by simp [ha]) y
    rw [hη, D.pairing_simpleCoroot_simpleRoot, ← Int.cast_smul_eq_zsmul ℂ]
    exact serre_lie_H_F ℂ C.cartan i j
  let ψ : D.KacMoodyAlgebra ℂ →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
    lieQuotLift G _ (LieSubmodule.lieSpan_le.2 (by
      rintro x (⟨y, y', rfl⟩ | ⟨y, y', rfl⟩ | ⟨y, i, rfl⟩ | ⟨y, i, rfl⟩ | ⟨i, j, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · change G _ = 0
        rw [map_sub, map_sub, hG, hG, hG, sub_sub, sub_eq_zero]
        exact map_add η y y'
      · change G _ = 0
        rw [LieHom.map_lie, hG, hG]
        exact hHH y y'
      · change G _ = 0
        rw [map_sub, LieHom.map_lie, map_zsmul, hG, hG, sub_eq_zero]
        exact hHE y i
      · change G _ = 0
        rw [map_add, LieHom.map_lie, map_zsmul, hG, hG, ← eq_neg_iff_add_eq_zero]
        exact hHF y i
      · change G _ = 0
        rw [map_sub, LieHom.map_lie, hG, hG, sub_eq_zero]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, hG]
          exact (serre_lie_E_F_self ℂ C.cartan i).trans (hη i).symm
        · rw [if_neg hij, map_zero]
          exact serre_lie_E_F_of_ne ℂ C.cartan hij
      · change G _ = 0
        rw [map_ad_pow, hG, hG]
        have hn : (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := by
          have := C.cartan_nonpos i j hij
          omega
        rw [hn]
        exact serre_ad_E ℂ C.cartan i j
      · change G _ = 0
        rw [map_ad_pow, hG, hG]
        have hn : (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 := by
          have := C.cartan_nonpos i j hij
          omega
        rw [hn]
        exact serre_ad_F ℂ C.cartan i j))
  have h1 : ψ.comp φ = LieHom.id := serre_hom_ext ℂ C.cartan
    (fun i => (congrArg ψ (hH i)).trans ((hG _).trans (hη i)))
    (fun i => (congrArg ψ (hE i)).trans (hG _)) fun i => (congrArg ψ (hF i)).trans (hG _)
  have h2 : (φ.comp ψ).comp (kacMoodyMk D) = kacMoodyMk D := FreeLieAlgebra.hom_ext fun x => by
    change φ (G (FreeLieAlgebra.of ℂ x)) = gen D ℂ x
    rw [hG]
    rcases x with y | i | i
    · let κ : Y →+ D.KacMoodyAlgebra ℂ := AddMonoidHom.mk' (fun y => gen D ℂ (.H y)) (gen_H_add D)
      exact ind (fun y => φ (η y) = κ y) (fun i => (congrArg φ (hη i)).trans (hH i)) (by simp)
        (fun a b ha hb => by simp [ha, hb]) (fun a ha => by simp [ha]) y
    · exact hE i
    · exact hF i
  refine ⟨{ φ with
    invFun := ψ
    left_inv := fun x => congrArg (fun f => f x) h1
    right_inv := fun x => ?_ }, hE, hF, hH⟩
  obtain ⟨x, rfl⟩ := Quot.mk_surjective x
  exact congrArg (fun f => f x) h2

end SharedLemmasB
