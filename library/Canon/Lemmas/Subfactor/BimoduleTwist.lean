import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Lemmas.Subfactor.GradedInclusionDual

/-!
# Twisted bimodules of a crossed product by an automorphism of order two

Let `ι : A → R` be a map of algebras and `u` a unit of `R` whose conjugation maps the image of
`A` into itself, so that `ι (θ a) = u (ι a) u⁻¹` for an endomorphism `θ` of `A`. Write `A_θ` for
the regular bimodule of `A` with the right action twisted by `θ`. This file proves that

* `R` is the direct sum of `A` and `A_θ` as a bimodule over `A` when `R = ι A + (ι A) u` and the
  sum is direct;
* `A_θ` is not isomorphic to `A` when `u` is outside the image of `A` and the centraliser of
  that image consists of the scalars;
* `A_θ ⊗_A A_θ` is isomorphic to `A` when `u²` and its inverse are in the image of `A` and `ι`
  is injective;
* `R` is a Frobenius extension of `A`, so that Frobenius reciprocity holds for bimodules over
  `A` and `R`.

These are the bimodules of the crossed product of `A` by an automorphism of order two.

## Main results

* `Subfactor.conjHom`: the conjugation by a normalising unit, as an endomorphism of a
  subalgebra.
* `Subfactor.algBimod.innerIso`: a bimodule twisted by an inner automorphism is isomorphic to the
  regular bimodule.
* `Subfactor.nonempty_iso_prod_twisted`, `Subfactor.isEmpty_twisted_iso_regular`,
  `Subfactor.nonempty_twisted_tensor_twisted_iso`: the three facts above.
* `Subfactor.exists_frobenius_of_graded`, `Subfactor.nonempty_frobeniusEquiv_of_graded`: the
  Frobenius extension and Frobenius reciprocity.
* `Subfactor.exists_twisted_of_normalizing_unit`,
  `Subfactor.nonempty_frobeniusEquiv_of_normalizing_unit`: all of them for complex subalgebras
  `N ≤ M` of one algebra, with `N` a simple ring with trivial centraliser in `M = N + N u`.
-/

namespace Subfactor

open TensorProduct MulOpposite CategoryTheory ModuleCat.Algebra

universe w u

section Conj

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- Conjugation by a unit `u` of `M` that normalises the subalgebra `N`, as an endomorphism of
the algebra `N`: `n ↦ u n u⁻¹`. -/
def conjHom (N : Subalgebra k M) (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) :
    N →ₐ[k] N where
  toFun n := ⟨↑u * n * ↑u⁻¹, hu n n.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul])
  commutes' c := Subtype.ext (by
    show (↑u : M) * algebraMap k M c * ↑u⁻¹ = algebraMap k M c
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one])

@[simp] theorem coe_conjHom (N : Subalgebra k M) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (n : N) :
    (conjHom N u hu n : M) = ↑u * n * ↑u⁻¹ := rfl

end Conj

section Inner

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The regular bimodule with the right action twisted by an inner automorphism `a ↦ w a w⁻¹`
is isomorphic to the regular bimodule, by `x ↦ x w`. -/
noncomputable def algBimod.innerIso (w : Aˣ) (σ : A →ₐ[k] A) (hσ : ∀ a, σ a = ↑w * a * ↑w⁻¹) :
    algBimod (AlgHom.id k A) σ ≅ regularBimod k A where
  hom := bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun x => regularBimod.equiv k A
        ((algBimod.equiv (AlgHom.id k A) σ).symm x * ↑w))
      (fun x y => by rw [map_add, add_mul, map_add]))
    (fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [algBimod.equiv_symm_smul, regularBimod.smul_equiv, hσ, AlgHom.id_apply]
      simp only [mul_assoc, Units.inv_mul, mul_one])
  inv := bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun x => algBimod.equiv (AlgHom.id k A) σ
        ((regularBimod.equiv k A).symm x * ↑w⁻¹))
      (fun x y => by rw [map_add, add_mul, map_add]))
    (fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [regularBimod.equiv_symm_smul, algBimod.smul_equiv, hσ, AlgHom.id_apply]
      simp only [mul_assoc, Units.inv_mul_cancel_left])
  hom_inv_id := by
    ext x
    obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id k A) σ).surjective x
    simp [bimodTensor.homOfPure, mul_assoc]
  inv_hom_id := by
    ext x
    obtain ⟨x, rfl⟩ := (regularBimod.equiv k A).surjective x
    simp [bimodTensor.homOfPure, mul_assoc]

end Inner

section Graded

variable {k : Type w} [CommRing k] {A R : Type u} [Ring A] [Ring R] [Algebra k A] [Algebra k R]

/-- Let the centraliser of the image of `A` in `R` consist of the scalars and let `u` be a unit
of `R` outside that image, with `ι (θ a) = u (ι a) u⁻¹`. Then the regular bimodule of `A` with
the right action twisted by `θ` is not isomorphic to the regular bimodule. -/
theorem isEmpty_twisted_iso_regular (ι : A →ₐ[k] R) (u : Rˣ) (θ : A →ₐ[k] A)
    (hθ : ∀ a, ι (θ a) = ↑u * ι a * ↑u⁻¹) (hnot : ∀ a, ι a ≠ ↑u)
    (hcent : ∀ m : R, (∀ a, m * ι a = ι a * m) → ∃ c : k, m = c • (1 : R)) :
    IsEmpty (algBimod (AlgHom.id k A) θ ≅ regularBimod k A) := by
  refine ⟨fun e => ?_⟩
  -- the image of `1` under the inverse isomorphism
  set w : A := (algBimod.equiv (AlgHom.id k A) θ).symm (e.inv.hom (regularBimod.equiv k A 1))
    with hw
  have key : ∀ n : A, (algBimod.equiv (AlgHom.id k A) θ).symm
      (e.inv.hom (regularBimod.equiv k A n)) = n * w ∧ n * w = w * θ n := by
    intro n
    have h1 : regularBimod.equiv k A n =
        (n ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • regularBimod.equiv k A 1 := by
      rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one]
    have h2 : regularBimod.equiv k A n =
        ((1 : A) ⊗ₜ[k] op n) • regularBimod.equiv k A 1 := by
      rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_op, one_mul]
    have e1 : (algBimod.equiv (AlgHom.id k A) θ).symm
        (e.inv.hom (regularBimod.equiv k A n)) = n * w := by
      conv_lhs => rw [h1, map_smul, algBimod.equiv_symm_smul]
      rw [MulOpposite.unop_one, map_one θ, mul_one, AlgHom.id_apply]
    have e2 : (algBimod.equiv (AlgHom.id k A) θ).symm
        (e.inv.hom (regularBimod.equiv k A n)) = w * θ n := by
      conv_lhs => rw [h2, map_smul, algBimod.equiv_symm_smul]
      rw [MulOpposite.unop_op, map_one (AlgHom.id k A), one_mul]
    exact ⟨e1, e1.symm.trans e2⟩
  -- `w u` centralises the image of `A`
  have hc : ∀ a, ι w * ↑u * ι a = ι a * (ι w * ↑u) := by
    intro a
    have h := congrArg ι (key a).2
    rw [map_mul, map_mul, hθ] at h
    rw [← mul_assoc, h]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨c, hc'⟩ := hcent _ hc
  -- a preimage of `1`
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : A, n₀ * w = 1 := by
    obtain ⟨n₀, hn₀⟩ := (regularBimod.equiv k A).surjective
      (e.hom.hom (algBimod.equiv (AlgHom.id k A) θ 1))
    refine ⟨n₀, ?_⟩
    rw [← (key n₀).1, hn₀]
    have : e.inv.hom (e.hom.hom (algBimod.equiv (AlgHom.id k A) θ 1)) =
        algBimod.equiv (AlgHom.id k A) θ 1 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id, ModuleCat.hom_id,
        LinearMap.id_apply]
    rw [this, AddEquiv.symm_apply_apply]
  refine hnot (c • n₀) ?_
  have h4 : ι n₀ * ι w = 1 := by rw [← map_mul, hn₀, map_one]
  calc ι (c • n₀) = ι n₀ * (c • (1 : R)) := by rw [map_smul, mul_smul_comm, mul_one]
    _ = ι n₀ * ι w * ↑u := by rw [mul_assoc, hc']
    _ = ↑u := by rw [h4, one_mul]

/-- Let `u` be a unit of `R` with `ι (θ a) = u (ι a) u⁻¹`, and let `R = ι A + (ι A) u` with the
sum direct. Then `R`, as a bimodule over `A`, is the direct sum of the regular bimodule of `A`
and of the regular bimodule with the right action twisted by `θ`: the pair `(a, b)` corresponds
to `ι a + (ι b) u`. -/
theorem nonempty_iso_prod_twisted (ι : A →ₐ[k] R) (u : Rˣ) (θ : A →ₐ[k] A)
    (hθ : ∀ a, ι (θ a) = ↑u * ι a * ↑u⁻¹) (hdec : ∀ m : R, ∃ a b : A, m = ι a + ι b * ↑u)
    (hdir : ∀ a b : A, ι a + ι b * (↑u : R) = 0 → a = 0 ∧ b = 0) :
    Nonempty (algBimod ι ι ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ)
      (regularBimod k A × algBimod (AlgHom.id k A) θ)) := by
  let g : ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (regularBimod k A × algBimod (AlgHom.id k A) θ) ⟶
      algBimod ι ι :=
    bimodTensor.homOfPure
      (AddMonoidHom.mk' (fun p => algBimod.equiv ι ι
          (ι ((regularBimod.equiv k A).symm p.1) +
            ι ((algBimod.equiv (AlgHom.id k A) θ).symm p.2) * ↑u))
        (fun p q => by
          rw [← map_add]
          congr 1
          rw [Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, map_add, add_mul]
          abel))
      (fun a b p => by
        simp only [AddMonoidHom.mk'_apply]
        rw [Prod.smul_fst, Prod.smul_snd, regularBimod.equiv_symm_smul,
          algBimod.equiv_symm_smul, algBimod.smul_equiv, AlgHom.id_apply]
        congr 1
        simp only [map_mul, hθ, mul_add, add_mul, mul_assoc, Units.inv_mul, mul_one])
  have hg : ∀ p, g.hom p = algBimod.equiv ι ι
      (ι ((regularBimod.equiv k A).symm p.1) +
        ι ((algBimod.equiv (AlgHom.id k A) θ).symm p.2) * ↑u) := fun _ => rfl
  have hbij : Function.Bijective g.hom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      rw [hg] at hp
      have hp' := (algBimod.equiv ι ι).injective (hp.trans (map_zero _).symm)
      obtain ⟨h1, h2⟩ := hdir _ _ hp'
      exact Prod.ext ((AddEquiv.map_eq_zero_iff _).1 h1) ((AddEquiv.map_eq_zero_iff _).1 h2)
    · intro m
      obtain ⟨m, rfl⟩ := (algBimod.equiv ι ι).surjective m
      obtain ⟨a, b, rfl⟩ := hdec m
      refine ⟨(regularBimod.equiv k A a, algBimod.equiv (AlgHom.id k A) θ b), ?_⟩
      rw [hg, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact ⟨(LinearEquiv.ofBijective g.hom hbij).toModuleIso.symm⟩

/-- Let `ι` be injective and `u` a unit of `R` with `ι (θ a) = u (ι a) u⁻¹`, such that `u²` and
`u⁻²` are in the image of `A`. Then the tensor square over `A` of the regular bimodule of `A`
with the right action twisted by `θ` is isomorphic to the regular bimodule. -/
theorem nonempty_twisted_tensor_twisted_iso (ι : A →ₐ[k] R) (hι : Function.Injective ι) (u : Rˣ)
    (θ : A →ₐ[k] A) (hθ : ∀ a, ι (θ a) = ↑u * ι a * ↑u⁻¹) (v v' : A) (hv : ι v = ↑u * ↑u)
    (hv' : ι v' = ↑u⁻¹ * ↑u⁻¹) :
    Nonempty (bimodTensor (algBimod (AlgHom.id k A) θ) (algBimod (AlgHom.id k A) θ) ≅
      regularBimod k A) := by
  let w : Aˣ := ⟨v, v', hι (by simp [hv, hv', mul_assoc]), hι (by simp [hv, hv', mul_assoc])⟩
  refine ⟨algBimod.twistIso θ θ ≪≫ algBimod.innerIso w (θ.comp θ) (fun a => hι ?_)⟩
  show ι (θ (θ a)) = ι (v * a * v')
  rw [hθ, hθ, map_mul, map_mul, hv, hv']
  simp only [mul_assoc]

/-- Let `R = ι A + (ι A) u` with the sum direct. Then the first component is a linear map
`E : R → A`, with `E (ι a + (ι b) u) = a`. -/
theorem exists_linearMap_fst (ι : A →ₐ[k] R) (u : Rˣ)
    (hdec : ∀ m : R, ∃ a b : A, m = ι a + ι b * ↑u)
    (hdir : ∀ a b : A, ι a + ι b * (↑u : R) = 0 → a = 0 ∧ b = 0) :
    ∃ E : R →ₗ[k] A, ∀ a b, E (ι a + ι b * ↑u) = a := by
  choose α β hαβ using hdec
  have huniq : ∀ a b a' b' : A, ι a + ι b * ↑u = ι a' + ι b' * ↑u → a = a' := by
    intro a b a' b' h
    have h0 : ι (a - a') + ι (b - b') * ↑u = 0 := by
      rw [map_sub, map_sub, sub_mul, sub_add_sub_comm, h, sub_self]
    exact sub_eq_zero.mp (hdir _ _ h0).1
  have hα : ∀ a b, α (ι a + ι b * ↑u) = a := fun a b => huniq _ _ _ _ (hαβ _).symm
  refine ⟨{ toFun := α, map_add' := fun m m' => ?_, map_smul' := fun c m => ?_ }, hα⟩
  · have h : m + m' = ι (α m + α m') + ι (β m + β m') * ↑u := by
      conv_lhs => rw [hαβ m, hαβ m']
      rw [map_add, map_add, add_mul, add_add_add_comm]
    conv_lhs => rw [h, hα]
  · have h : c • m = ι (c • α m) + ι (c • β m) * ↑u := by
      conv_lhs => rw [hαβ m]
      rw [smul_add, map_smul, map_smul, smul_mul_assoc]
    conv_lhs => rw [h, hα]
    rfl

/-- A crossed product by an automorphism of order two is a Frobenius extension. Let `u` be a
unit of `R` with `ι (θ a) = u (ι a) u⁻¹`, with `u²` and `u⁻²` in the image of `A`, and let
`R = ι A + (ι A) u` with the sum direct. Then the first component `E : R → A` is a map of
bimodules over `A`, and `∑ i, x i * E (y i * m) = m = ∑ i, E (m * x i) * y i` for the families
`x = (1, u)` and `y = (1, u⁻¹)`. -/
theorem exists_frobenius_of_graded (ι : A →ₐ[k] R) (u : Rˣ) (θ : A →ₐ[k] A)
    (hθ : ∀ a, ι (θ a) = ↑u * ι a * ↑u⁻¹) (hdec : ∀ m : R, ∃ a b : A, m = ι a + ι b * ↑u)
    (hdir : ∀ a b : A, ι a + ι b * (↑u : R) = 0 → a = 0 ∧ b = 0) (v v' : A)
    (hv : ι v = ↑u * ↑u) (hv' : ι v' = ↑u⁻¹ * ↑u⁻¹) :
    ∃ (E : R →ₗ[k] A) (x y : Fin 2 → R), (∀ c m, E (ι c * m) = c * E m) ∧
      (∀ m c, E (m * ι c) = E m * c) ∧ (∀ m, ∑ i, x i * ι (E (y i * m)) = m) ∧
      ∀ m, ∑ i, ι (E (m * x i)) * y i = m := by
  obtain ⟨E, hE⟩ := exists_linearMap_fst ι u hdec hdir
  have hcomm : ∀ a, (↑u : R) * ι a = ι (θ a) * ↑u := fun a => by
    rw [hθ, mul_assoc, Units.inv_mul, mul_one]
  have hcomm' : ∀ a r, (↑u : R) * (ι a * r) = ι (θ a) * (↑u * r) := fun a r => by
    rw [← mul_assoc, hcomm, mul_assoc]
  have hinv : (↑u⁻¹ : R) = ι v' * ↑u := by
    rw [hv', mul_assoc, Units.inv_mul, mul_one]
  refine ⟨E, ![1, ↑u], ![1, ↑u⁻¹], fun c m => ?_, fun m c => ?_, fun m => ?_, fun m => ?_⟩
  · obtain ⟨a, b, rfl⟩ := hdec m
    have h : ι c * (ι a + ι b * ↑u) = ι (c * a) + ι (c * b) * ↑u := by
      rw [mul_add, map_mul, map_mul, mul_assoc]
    rw [h, hE, hE]
  · obtain ⟨a, b, rfl⟩ := hdec m
    have h : (ι a + ι b * ↑u) * ι c = ι (a * c) + ι (b * θ c) * ↑u := by
      rw [add_mul, map_mul, map_mul, mul_assoc, hcomm, mul_assoc]
    rw [h, hE, hE]
  · obtain ⟨a, b, rfl⟩ := hdec m
    have h : (↑u⁻¹ : R) * (ι a + ι b * ↑u) = ι (v' * θ b * v) + ι (v' * θ a) * ↑u := by
      rw [hinv]
      simp only [mul_add, mul_assoc, hcomm, hcomm', map_mul, hv]
      rw [add_comm]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [hE, h, hE, map_mul, map_mul, hv, hv', hθ]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  · obtain ⟨a, b, rfl⟩ := hdec m
    have h : (ι a + ι b * ↑u) * (↑u : R) = ι (b * v) + ι a * ↑u := by
      rw [add_mul, map_mul, hv, add_comm, mul_assoc]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [hE, h, hE, map_mul, hv]
    simp only [mul_assoc, Units.mul_inv, mul_one]

/-- Frobenius reciprocity for a crossed product by an automorphism of order two. Let `u` be a
unit of `R` with `ι (θ a) = u (ι a) u⁻¹`, with `u²` and `u⁻²` in the image of `A`, and let
`R = ι A + (ι A) u` with the sum direct. Then, for a bimodule `V` over `A'` and `R` and a
bimodule `W` over `A'` and `A`, the morphisms `V ⊗_R R ⟶ W` correspond to the morphisms
`V ⟶ W ⊗_A R`. -/
theorem nonempty_frobeniusEquiv_of_graded (ι : A →ₐ[k] R) (u : Rˣ) (θ : A →ₐ[k] A)
    (hθ : ∀ a, ι (θ a) = ↑u * ι a * ↑u⁻¹) (hdec : ∀ m : R, ∃ a b : A, m = ι a + ι b * ↑u)
    (hdir : ∀ a b : A, ι a + ι b * (↑u : R) = 0 → a = 0 ∧ b = 0) (v v' : A)
    (hv : ι v = ↑u * ↑u) (hv' : ι v' = ↑u⁻¹ * ↑u⁻¹) {A' : Type u} [Ring A'] [Algebra k A']
    (V : ModuleCat.{u} (A' ⊗[k] Rᵐᵒᵖ)) (W : ModuleCat.{u} (A' ⊗[k] Aᵐᵒᵖ)) :
    Nonempty ((bimodTensor V (algBimod (AlgHom.id k R) ι) ⟶ W) ≃ₗ[k]
      (V ⟶ bimodTensor W (algBimod ι (AlgHom.id k R)))) := by
  obtain ⟨E, x, y, hE₁, hE₂, hx, hy⟩ := exists_frobenius_of_graded ι u θ hθ hdec hdir v v' hv hv'
  exact ⟨bimodTensor.frobeniusEquiv ι E x y V W hE₁ hE₂ hx hy⟩

end Graded

section Complex

variable {B : Type u} [Ring B] [Algebra ℂ B]

/-- The conjugation by a normalising unit, with the decomposition that it gives. Let `N ≤ M` be
subalgebras of a complex algebra, with `N` a simple ring with trivial centraliser in `M`, and
let `u` be a unit of `M` outside `N` that normalises `N`, with `M = N + N u`. Then the
conjugation by `u` is an endomorphism `θ` of `N`, the sum `M = N + N u` is direct, and `u²` and
`u⁻²` are in `N`. -/
theorem exists_conj_of_normalizing_unit {N M : Subalgebra ℂ B} (h : N ≤ M)
    (hN : IsSimpleRing ↥(Subalgebra.comap M.val N)) (u : (↥M)ˣ)
    (hu : ∀ n ∈ Subalgebra.comap M.val N, ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap M.val N)
    (hu' : ∀ n ∈ Subalgebra.comap M.val N, ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap M.val N)
    (hdec : ∀ m : ↥M, ∃ a ∈ Subalgebra.comap M.val N, ∃ b ∈ Subalgebra.comap M.val N,
      m = a + b * ↑u)
    (hnot : (↑u : ↥M) ∉ Subalgebra.comap M.val N)
    (hcent : ∀ m : ↥M, (∀ n ∈ Subalgebra.comap M.val N, m * n = n * m) →
      ∃ c : ℂ, m = c • (1 : ↥M)) :
    ∃ (θ : ↥N →ₐ[ℂ] ↥N) (v v' : ↥N),
      (∀ n : ↥N, (θ n : B) = (↑u : ↥M) * n * (↑u⁻¹ : ↥M)) ∧
      (∀ a, Subalgebra.inclusion h (θ a) = ↑u * Subalgebra.inclusion h a * ↑u⁻¹) ∧
      (∀ m : ↥M, ∃ a b : ↥N, m = Subalgebra.inclusion h a + Subalgebra.inclusion h b * ↑u) ∧
      (∀ a b : ↥N, Subalgebra.inclusion h a + Subalgebra.inclusion h b * (↑u : ↥M) = 0 →
        a = 0 ∧ b = 0) ∧
      Subalgebra.inclusion h v = ↑u * ↑u ∧ Subalgebra.inclusion h v' = ↑u⁻¹ * ↑u⁻¹ := by
  set S := Subalgebra.comap M.val N with hS
  have hι : ∀ m : ↥M, m ∈ S ↔ ∃ a : ↥N, Subalgebra.inclusion h a = m := fun m =>
    ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  have hin : ∀ a : ↥N, Subalgebra.inclusion h a ∈ S := fun a => a.2
  have husq : (↑u : ↥M) * ↑u ∈ S := unit_mul_unit_mem hN u hu hu' hdec hnot hcent
  have hnot' : (↑u⁻¹ : ↥M) ∉ S := fun h' => hnot (by
    have := S.mul_mem husq h'
    rwa [mul_assoc, Units.mul_inv, mul_one] at this)
  have husq' : (↑u⁻¹ : ↥M) * ↑u⁻¹ ∈ S :=
    unit_mul_unit_mem hN u⁻¹ (by simpa using hu') (by simpa using hu)
      (fun m => by
        obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
        exact ⟨a, ha, b * (↑u * ↑u), S.mul_mem hb husq, by
          simp only [mul_assoc, Units.mul_inv, mul_one]⟩)
      hnot' hcent
  -- the conjugation by `u` on `N`
  let θ : ↥N →ₐ[ℂ] ↥N := conjHom N (Units.map (M.val : ↥M →* B) u) (fun n hn => by
    exact hu ⟨n, h hn⟩ hn)
  obtain ⟨v, hv⟩ := (hι _).1 husq
  obtain ⟨v', hv'⟩ := (hι _).1 husq'
  refine ⟨θ, v, v', fun n => rfl, fun a => Subtype.ext rfl, fun m => ?_, fun a b hab => ?_,
    hv, hv'⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_unit_eq_zero hN u hu' hnot (hin a) (hin b) hab
    exact ⟨Subalgebra.inclusion_injective h (h1.trans (map_zero _).symm),
      Subalgebra.inclusion_injective h (h2.trans (map_zero _).symm)⟩

/-- The bimodules of a crossed product by an automorphism of order two, in algebraic form. Let
`N ≤ M` be subalgebras of a complex algebra, with `N` a simple ring with trivial centraliser in
`M`, and let `u` be a unit of `M` outside `N` that normalises `N`, with `M = N + N u`. Write
`N_θ` for the regular bimodule of `N` with the right action twisted by the conjugation `θ` by
`u`. Then `M` is the direct sum of `N` and `N_θ` as a bimodule over `N`, the bimodule `N_θ` is
not isomorphic to `N`, and `N_θ ⊗_N N_θ` is isomorphic to `N`. -/
theorem exists_twisted_of_normalizing_unit {N M : Subalgebra ℂ B} (h : N ≤ M)
    (hN : IsSimpleRing ↥(Subalgebra.comap M.val N)) (u : (↥M)ˣ)
    (hu : ∀ n ∈ Subalgebra.comap M.val N, ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap M.val N)
    (hu' : ∀ n ∈ Subalgebra.comap M.val N, ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap M.val N)
    (hdec : ∀ m : ↥M, ∃ a ∈ Subalgebra.comap M.val N, ∃ b ∈ Subalgebra.comap M.val N,
      m = a + b * ↑u)
    (hnot : (↑u : ↥M) ∉ Subalgebra.comap M.val N)
    (hcent : ∀ m : ↥M, (∀ n ∈ Subalgebra.comap M.val N, m * n = n * m) →
      ∃ c : ℂ, m = c • (1 : ↥M)) :
    ∃ θ : ↥N →ₐ[ℂ] ↥N, (∀ n : ↥N, (θ n : B) = (↑u : ↥M) * n * (↑u⁻¹ : ↥M)) ∧
      Nonempty (algBimod (Subalgebra.inclusion h) (Subalgebra.inclusion h) ≅
        ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (regularBimod ℂ ↥N × algBimod (AlgHom.id ℂ ↥N) θ)) ∧
      IsEmpty (algBimod (AlgHom.id ℂ ↥N) θ ≅ regularBimod ℂ ↥N) ∧
      Nonempty (bimodTensor (algBimod (AlgHom.id ℂ ↥N) θ) (algBimod (AlgHom.id ℂ ↥N) θ) ≅
        regularBimod ℂ ↥N) := by
  obtain ⟨θ, v, v', hθ', hθ, hdec', hdir, hv, hv'⟩ :=
    exists_conj_of_normalizing_unit h hN u hu hu' hdec hnot hcent
  refine ⟨θ, hθ', nonempty_iso_prod_twisted _ u θ hθ hdec' hdir, ?_,
    nonempty_twisted_tensor_twisted_iso _ (Subalgebra.inclusion_injective h) u θ hθ v v' hv hv'⟩
  refine isEmpty_twisted_iso_regular _ u θ hθ (fun a ha => hnot (ha ▸ a.2)) (fun m hm => ?_)
  exact hcent m fun n hn => hm ⟨n, hn⟩

/-- Frobenius reciprocity for a crossed product by an automorphism of order two, in algebraic
form. Let `N ≤ M` be subalgebras of a complex algebra, with `N` a simple ring with trivial
centraliser in `M`, and let `u` be a unit of `M` outside `N` that normalises `N`, with
`M = N + N u`. Then, for a bimodule `V` over `A` and `M` and a bimodule `W` over `A` and `N`,
the morphisms `V ⊗_M M ⟶ W` of bimodules over `A` and `N` correspond to the morphisms
`V ⟶ W ⊗_N M` of bimodules over `A` and `M`. -/
theorem nonempty_frobeniusEquiv_of_normalizing_unit {N M : Subalgebra ℂ B} (h : N ≤ M)
    (hN : IsSimpleRing ↥(Subalgebra.comap M.val N)) (u : (↥M)ˣ)
    (hu : ∀ n ∈ Subalgebra.comap M.val N, ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap M.val N)
    (hu' : ∀ n ∈ Subalgebra.comap M.val N, ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap M.val N)
    (hdec : ∀ m : ↥M, ∃ a ∈ Subalgebra.comap M.val N, ∃ b ∈ Subalgebra.comap M.val N,
      m = a + b * ↑u)
    (hnot : (↑u : ↥M) ∉ Subalgebra.comap M.val N)
    (hcent : ∀ m : ↥M, (∀ n ∈ Subalgebra.comap M.val N, m * n = n * m) →
      ∃ c : ℂ, m = c • (1 : ↥M))
    {A : Type u} [Ring A] [Algebra ℂ A] (V : ModuleCat.{u} (A ⊗[ℂ] (↥M)ᵐᵒᵖ))
    (W : ModuleCat.{u} (A ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    Nonempty ((bimodTensor V (algBimod (AlgHom.id ℂ ↥M) (Subalgebra.inclusion h)) ⟶ W) ≃ₗ[ℂ]
      (V ⟶ bimodTensor W (algBimod (Subalgebra.inclusion h) (AlgHom.id ℂ ↥M)))) := by
  obtain ⟨θ, v, v', -, hθ, hdec', hdir, hv, hv'⟩ :=
    exists_conj_of_normalizing_unit h hN u hu hu' hdec hnot hcent
  exact nonempty_frobeniusEquiv_of_graded _ u θ hθ hdec' hdir v v' hv hv' V W

end Complex

end Subfactor
