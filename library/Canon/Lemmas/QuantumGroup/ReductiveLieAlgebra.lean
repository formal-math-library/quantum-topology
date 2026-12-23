/-
The relations and the universal property of the Lie algebra of a reductive root datum.
-/
import Canon.QuantumGroup.ReductiveLieAlgebra

/-!
# The Lie algebra of a reductive root datum: relations and universal property

For the Lie algebra `QuantumGroup.ReductiveDatum.lieAlgebra G k` of a root datum `G`, presented
by the generators `h_μ`, `e_i`, `f_i`:

* the defining relations, as identities between the generators (`lieAlgebra.h_add`,
  `lieAlgebra.lie_h_h`, `lieAlgebra.lie_h_e`, `lieAlgebra.lie_h_f`, `lieAlgebra.lie_e_f`,
  `lieAlgebra.lie_e_f_of_ne`, `lieAlgebra.serre_e`, `lieAlgebra.serre_f`);
* the universal property: `lieAlgebra.lift` is the homomorphism of Lie algebras with prescribed
  values on the generators, whenever these values satisfy the relations, and two homomorphisms
  that agree on the generators are equal (`lieAlgebra.hom_ext`);
* the generators generate: a Lie subalgebra that contains them is everything
  (`lieAlgebra.mem_of_generators`).
-/

noncomputable section

namespace QuantumGroup

namespace ReductiveDatum

/-- A homomorphism of Lie algebras commutes with iterated brackets `(ad x)^n y`. -/
theorem map_ad_pow {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (φ : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) :
    φ ((LieAlgebra.ad R L x ^ n) y) = (LieAlgebra.ad R L' (φ x) ^ n) (φ y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieHom.map_lie, ih]

/-- The homomorphism of Lie algebras induced on the quotient by an ideal that lies in the
kernel. -/
def lieQuotLift {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (φ : L →ₗ⁅R⁆ L') (J : LieIdeal R L) (hJ : J ≤ φ.ker) :
    L ⧸ J →ₗ⁅R⁆ L' :=
  { (J : Submodule R L).liftQ (φ : L →ₗ[R] L') fun x hx => LieHom.mem_ker.1 (hJ hx) with
    map_lie' := fun {x y} => by
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' J x
      obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' J y
      exact φ.map_lie x y }

/-- A Lie subalgebra of a free Lie algebra that contains the letters is everything. -/
theorem freeLieAlgebra_mem_of_letters {R X : Type*} [CommRing R]
    (S : LieSubalgebra R (FreeLieAlgebra R X)) (hS : ∀ x, FreeLieAlgebra.of R x ∈ S)
    (a : FreeLieAlgebra R X) : a ∈ S := by
  have h : S.incl.comp (FreeLieAlgebra.lift R fun x => (⟨FreeLieAlgebra.of R x, hS x⟩ : S)) =
      LieHom.id :=
    FreeLieAlgebra.hom_ext fun x => by
      rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
      rfl
  have ha : ((FreeLieAlgebra.lift R (fun x => (⟨FreeLieAlgebra.of R x, hS x⟩ : S)) a : S) :
      FreeLieAlgebra R X) = a :=
    congrArg (fun g : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X => g a) h
  rw [← ha]
  exact Subtype.property _

section FreeLift

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {L : Type*} [LieRing L]
  [LieAlgebra k L] (h' : (Λ →+ ℤ) →+ L) (e' f' : I → L)

/-- The homomorphism from the free Lie algebra with prescribed values on the letters. -/
def freeLift : FreeLie I Λ k →ₗ⁅k⁆ L :=
  FreeLieAlgebra.lift k (Sum.elim h' (Sum.elim e' f'))

@[simp]
theorem freeLift_freeH (μ : Λ →+ ℤ) : freeLift h' e' f' (freeH I k μ) = h' μ :=
  FreeLieAlgebra.lift_of_apply _ _

@[simp]
theorem freeLift_freeE (i : I) : freeLift h' e' f' (freeE Λ k i) = e' i :=
  FreeLieAlgebra.lift_of_apply _ _

@[simp]
theorem freeLift_freeF (i : I) : freeLift h' e' f' (freeF Λ k i) = f' i :=
  FreeLieAlgebra.lift_of_apply _ _

end FreeLift

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

namespace lieAlgebra

/-- The quotient map onto the Lie algebra of `G` is surjective. -/
theorem mk_surjective : Function.Surjective (mk G k) :=
  Quot.mk_surjective

/-- The defining relations vanish in the Lie algebra of `G`. -/
theorem mk_eq_zero_of_mem {x : FreeLie I Λ k} (hx : x ∈ lieRelations G k) : mk G k x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero' (N := LieSubmodule.lieSpan k (FreeLie I Λ k)
    (lieRelations G k))).2 (LieSubmodule.subset_lieSpan hx)

/-- `h_(μ + ν) = h_μ + h_ν`. -/
theorem h_add (μ ν : Λ →+ ℤ) : h G k (μ + ν) = h G k μ + h G k ν := by
  have := mk_eq_zero_of_mem G k (x := freeH I k (μ + ν) - freeH I k μ - freeH I k ν)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨μ, ν, rfl⟩)))))))
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
  exact this

/-- The map `μ ↦ h_μ` as an additive map from the coweights to the Lie algebra of `G`. -/
def hHom : (Λ →+ ℤ) →+ G.lieAlgebra k :=
  AddMonoidHom.mk' (h G k) (h_add G k)

@[simp]
theorem hHom_apply (μ : Λ →+ ℤ) : hHom G k μ = h G k μ :=
  rfl

/-- `h_0 = 0`. -/
theorem h_zero : h G k (0 : Λ →+ ℤ) = 0 :=
  map_zero (hHom G k)

/-- `h_(n μ) = n h_μ` for an integer `n`. -/
theorem h_zsmul (n : ℤ) (μ : Λ →+ ℤ) : h G k (n • μ) = (n : k) • h G k μ := by
  rw [← hHom_apply, map_zsmul, hHom_apply, Int.cast_smul_eq_zsmul]

/-- `[h_μ, h_ν] = 0`. -/
theorem lie_h_h (μ ν : Λ →+ ℤ) : ⁅h G k μ, h G k ν⁆ = 0 := by
  have := mk_eq_zero_of_mem G k (x := ⁅freeH I k μ, freeH I k ν⁆)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨μ, ν, rfl⟩)))))))
  rw [LieHom.map_lie] at this
  exact this

/-- `[h_μ, e_i] = ⟨α_i, μ⟩ e_i`. -/
theorem lie_h_e (μ : Λ →+ ℤ) (i : I) : ⁅h G k μ, e G k i⁆ = (μ (G.root i) : k) • e G k i := by
  have := mk_eq_zero_of_mem G k
    (x := ⁅freeH I k μ, freeE Λ k i⁆ - (μ (G.root i) : k) • freeE Λ k i)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨μ, i, rfl⟩))))))
  rw [map_sub, LieHom.map_lie, map_smul, sub_eq_zero] at this
  exact this

/-- `[h_μ, f_i] = -⟨α_i, μ⟩ f_i`. -/
theorem lie_h_f (μ : Λ →+ ℤ) (i : I) :
    ⁅h G k μ, f G k i⁆ = -((μ (G.root i) : k) • f G k i) := by
  have := mk_eq_zero_of_mem G k
    (x := ⁅freeH I k μ, freeF Λ k i⁆ + (μ (G.root i) : k) • freeF Λ k i)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨μ, i, rfl⟩)))))
  rw [map_add, LieHom.map_lie, map_smul] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `[e_i, f_i] = h_(α_i^∨)`. -/
theorem lie_e_f (i : I) : ⁅e G k i, f G k i⁆ = h G k (G.coroot i) := by
  have := mk_eq_zero_of_mem G k (x := ⁅freeE Λ k i, freeF Λ k i⁆ - freeH I k (G.coroot i))
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
  rw [map_sub, LieHom.map_lie, sub_eq_zero] at this
  exact this

/-- `[e_i, f_j] = 0` for `i ≠ j`. -/
theorem lie_e_f_of_ne {i j : I} (hij : i ≠ j) : ⁅e G k i, f G k j⁆ = 0 := by
  have := mk_eq_zero_of_mem G k (x := ⁅freeE Λ k i, freeF Λ k j⁆)
    (Or.inl (Or.inl (Or.inr ⟨i, j, hij, rfl⟩)))
  rw [LieHom.map_lie] at this
  exact this

/-- The Serre relation `(ad e_i)^(1 - a_ij) e_j = 0` for `i ≠ j`. -/
theorem serre_e {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad k (G.lieAlgebra k) (e G k i) ^ G.cartan.serreExp i j) (e G k j) = 0 := by
  have := mk_eq_zero_of_mem G k
    (x := (LieAlgebra.ad k (FreeLie I Λ k) (freeE Λ k i) ^ G.cartan.serreExp i j)
        (freeE Λ k j))
    (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
  rw [map_ad_pow] at this
  exact this

/-- The Serre relation `(ad f_i)^(1 - a_ij) f_j = 0` for `i ≠ j`. -/
theorem serre_f {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad k (G.lieAlgebra k) (f G k i) ^ G.cartan.serreExp i j) (f G k j) = 0 := by
  have := mk_eq_zero_of_mem G k
    (x := (LieAlgebra.ad k (FreeLie I Λ k) (freeF Λ k i) ^ G.cartan.serreExp i j)
        (freeF Λ k j))
    (Or.inr ⟨i, j, hij, rfl⟩)
  rw [map_ad_pow] at this
  exact this

section Lift

variable {G k} {L : Type*} [LieRing L] [LieAlgebra k L] (h' : (Λ →+ ℤ) →+ L) (e' f' : I → L)

variable (G) in
/-- The universal property of the Lie algebra of `G`: the homomorphism of Lie algebras to `L`
with `h_μ ↦ h' μ`, `e_i ↦ e' i`, `f_i ↦ f' i`, for an additive map `h'` and families `e'`, `f'`
in `L` that satisfy the defining relations. -/
def lift (hh : ∀ μ ν, ⁅h' μ, h' ν⁆ = 0)
    (he : ∀ μ i, ⁅h' μ, e' i⁆ = (μ (G.root i) : k) • e' i)
    (hf : ∀ μ i, ⁅h' μ, f' i⁆ = -((μ (G.root i) : k) • f' i))
    (hef : ∀ i, ⁅e' i, f' i⁆ = h' (G.coroot i))
    (hef' : ∀ i j, i ≠ j → ⁅e' i, f' j⁆ = 0)
    (hse : ∀ i j, i ≠ j → (LieAlgebra.ad k L (e' i) ^ G.cartan.serreExp i j) (e' j) = 0)
    (hsf : ∀ i j, i ≠ j → (LieAlgebra.ad k L (f' i) ^ G.cartan.serreExp i j) (f' j) = 0) :
    G.lieAlgebra k →ₗ⁅k⁆ L :=
  lieQuotLift (freeLift h' e' f') (LieSubmodule.lieSpan k (FreeLie I Λ k) (lieRelations G k))
    (LieSubmodule.lieSpan_le.2 (by
      rintro x (((((((⟨μ, ν, rfl⟩ | ⟨μ, ν, rfl⟩) | ⟨μ, i, rfl⟩) | ⟨μ, i, rfl⟩) | ⟨i, rfl⟩) |
        ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
      · change freeLift h' e' f' _ = 0
        rw [map_sub, map_sub, freeLift_freeH, freeLift_freeH, freeLift_freeH, map_add,
          add_sub_cancel_left, sub_self]
      · change freeLift h' e' f' _ = 0
        rw [LieHom.map_lie, freeLift_freeH, freeLift_freeH, hh]
      · change freeLift h' e' f' _ = 0
        rw [map_sub, LieHom.map_lie, map_smul, freeLift_freeH, freeLift_freeE, he, sub_self]
      · change freeLift h' e' f' _ = 0
        rw [map_add, LieHom.map_lie, map_smul, freeLift_freeH, freeLift_freeF, hf,
          neg_add_cancel]
      · change freeLift h' e' f' _ = 0
        rw [map_sub, LieHom.map_lie, freeLift_freeH, freeLift_freeE, freeLift_freeF, hef,
          sub_self]
      · change freeLift h' e' f' _ = 0
        rw [LieHom.map_lie, freeLift_freeE, freeLift_freeF, hef' i j hij]
      · change freeLift h' e' f' _ = 0
        rw [map_ad_pow, freeLift_freeE, freeLift_freeE, hse i j hij]
      · change freeLift h' e' f' _ = 0
        rw [map_ad_pow, freeLift_freeF, freeLift_freeF, hsf i j hij]))

variable (hh : ∀ μ ν, ⁅h' μ, h' ν⁆ = 0)
  (he : ∀ μ i, ⁅h' μ, e' i⁆ = (μ (G.root i) : k) • e' i)
  (hf : ∀ μ i, ⁅h' μ, f' i⁆ = -((μ (G.root i) : k) • f' i))
  (hef : ∀ i, ⁅e' i, f' i⁆ = h' (G.coroot i))
  (hef' : ∀ i j, i ≠ j → ⁅e' i, f' j⁆ = 0)
  (hse : ∀ i j, i ≠ j → (LieAlgebra.ad k L (e' i) ^ G.cartan.serreExp i j) (e' j) = 0)
  (hsf : ∀ i j, i ≠ j → (LieAlgebra.ad k L (f' i) ^ G.cartan.serreExp i j) (f' j) = 0)

@[simp]
theorem lift_h (μ : Λ →+ ℤ) : lift G h' e' f' hh he hf hef hef' hse hsf (h G k μ) = h' μ :=
  freeLift_freeH h' e' f' μ

@[simp]
theorem lift_e (i : I) : lift G h' e' f' hh he hf hef hef' hse hsf (e G k i) = e' i :=
  freeLift_freeE h' e' f' i

@[simp]
theorem lift_f (i : I) : lift G h' e' f' hh he hf hef hef' hse hsf (f G k i) = f' i :=
  freeLift_freeF h' e' f' i

end Lift

/-- Two homomorphisms out of the Lie algebra of `G` that agree on the generators `h_μ`, `e_i`
and `f_i` are equal. -/
theorem hom_ext {L : Type*} [LieRing L] [LieAlgebra k L] {φ ψ : G.lieAlgebra k →ₗ⁅k⁆ L}
    (hh : ∀ μ, φ (h G k μ) = ψ (h G k μ)) (he : ∀ i, φ (e G k i) = ψ (e G k i))
    (hf : ∀ i, φ (f G k i) = ψ (f G k i)) : φ = ψ := by
  have hcomp : φ.comp (mk G k) = ψ.comp (mk G k) :=
    FreeLieAlgebra.hom_ext fun x => by
      rcases x with μ | i | i
      · exact hh μ
      · exact he i
      · exact hf i
  ext x
  obtain ⟨x, rfl⟩ := mk_surjective G k x
  exact congrArg (fun g : FreeLie I Λ k →ₗ⁅k⁆ L => g x) hcomp

/-- The generators generate the Lie algebra of `G`: a Lie subalgebra that contains all `h_μ`,
`e_i` and `f_i` is everything. -/
theorem mem_of_generators (S : LieSubalgebra k (G.lieAlgebra k)) (hh : ∀ μ, h G k μ ∈ S)
    (he : ∀ i, e G k i ∈ S) (hf : ∀ i, f G k i ∈ S) (x : G.lieAlgebra k) : x ∈ S := by
  obtain ⟨x, rfl⟩ := mk_surjective G k x
  have := freeLieAlgebra_mem_of_letters (S.comap (mk G k)) (fun y => by
    rcases y with μ | i | i
    · exact hh μ
    · exact he i
    · exact hf i) x
  exact this

end lieAlgebra

end ReductiveDatum

end QuantumGroup

end
