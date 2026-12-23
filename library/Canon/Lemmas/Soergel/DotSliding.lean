import Canon.Lemmas.Soergel.OperatorAlgebra
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.TwistedRing
import Canon.Soergel.Rouquier

/-!
# Dot-sliding homotopies of crossings

Bidegrees of operators, and the identities between the two maps of a crossing, the multiplication
`B → R` and the map `R → B`, `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`, that make each of them a homotopy between
the left action of a variable and the right action of the exchanged one.

## Main definitions

* `Soergel.BimoduleComplex.HasBidegree`: an operator raises the two degrees by given amounts.
* `Soergel.BimoduleComplex.coneBack`: a map from the second term of a cone back to the first, as
  an operator on the cone.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The operator `f` maps the part of bidegree `(a, b)` into that of bidegree `(a + p, b + q)`. -/
def HasBidegree (M : BimoduleComplex k n) (f : Module.End k M.carrier) (p q : ℤ) : Prop :=
  ∀ a b m, m ∈ M.piece a b → f m ∈ M.piece (a + p) (b + q)

variable {M : BimoduleComplex k n} {f g : Module.End k M.carrier} {p q p' q' : ℤ}

theorem HasBidegree.of_eq (h : M.HasBidegree f p q) (hp : p = p') (hq : q = q') :
    M.HasBidegree f p' q' :=
  hp ▸ hq ▸ h

theorem hasBidegree_zero : M.HasBidegree 0 p q := fun _ _ _ _ => zero_mem _

theorem hasBidegree_one : M.HasBidegree 1 0 0 := fun a b m hm => by simpa using hm

theorem HasBidegree.add (hf : M.HasBidegree f p q) (hg : M.HasBidegree g p q) :
    M.HasBidegree (f + g) p q := fun a b m hm => add_mem (hf a b m hm) (hg a b m hm)

theorem HasBidegree.zsmul (hf : M.HasBidegree f p q) (c : ℤ) : M.HasBidegree (c • f) p q :=
  fun a b m hm => zsmul_mem (hf a b m hm) c

theorem hasBidegree_sum {ι : Type*} {s : Finset ι} {f : ι → Module.End k M.carrier}
    (h : ∀ i ∈ s, M.HasBidegree (f i) p q) : M.HasBidegree (∑ i ∈ s, f i) p q :=
  fun a b m hm => by
    rw [LinearMap.sum_apply]
    exact sum_mem fun i hi => h i hi a b m hm

theorem HasBidegree.mul (hf : M.HasBidegree f p q) (hg : M.HasBidegree g p' q') :
    M.HasBidegree (f * g) (p + p') (q + q') := fun a b m hm => by
  have := hf _ _ _ (hg a b m hm)
  rwa [show a + p' + p = a + (p + p') by ring, show b + q' + q = b + (q + q') by ring] at this

theorem HasBidegree.pow (hf : M.HasBidegree f p q) :
    ∀ l : ℕ, M.HasBidegree (f ^ l) (l * p) (l * q)
  | 0 => hasBidegree_one.of_eq (by simp) (by simp)
  | l + 1 => ((hf.pow l).mul hf).of_eq (by push_cast; ring) (by push_cast; ring)

theorem hasBidegree_xl (i : Fin n) : M.HasBidegree (M.xl i) 2 0 := fun a b m hm => by
  rw [add_zero]
  exact M.xl_mem i a b m hm

theorem hasBidegree_xr (i : Fin n) : M.HasBidegree (M.xr i) 2 0 := fun a b m hm => by
  rw [add_zero]
  exact M.xr_mem i a b m hm

theorem hasBidegree_d : M.HasBidegree M.d 0 1 := fun a b m hm => by
  rw [add_zero]
  exact M.d_mem a b m hm

theorem hasBidegree_sign : M.HasBidegree M.sign 0 0 := fun a b m hm => by
  rw [add_zero, add_zero]
  exact M.sign_mem hm

theorem hasBidegree_hTwo {x y : Module.End k M.carrier} (hx : M.HasBidegree x 2 0)
    (hy : M.HasBidegree y 2 0) : ∀ l : ℕ, M.HasBidegree (hTwo l x y) (2 * l - 2) 0
  | 0 => by rw [hTwo_zero]; exact hasBidegree_zero
  | l + 1 => by
    rw [hTwo_succ]
    exact ((hy.pow l).of_eq (by push_cast; ring) (by ring)).add
      ((hx.mul (hasBidegree_hTwo hx hy l)).of_eq (by push_cast; ring) (by ring))

theorem hasBidegree_hThree {x y z : Module.End k M.carrier} (hx : M.HasBidegree x 2 0)
    (hy : M.HasBidegree y 2 0) (hz : M.HasBidegree z 2 0) :
    ∀ l : ℕ, M.HasBidegree (hThree l x y z) (2 * l - 4) 0
  | 0 => hasBidegree_zero
  | l + 1 => ((hasBidegree_hTwo hy hz l).of_eq (by push_cast; ring) rfl).add
      ((hx.mul (hasBidegree_hThree hx hy hz l)).of_eq (by push_cast; ring) (by ring))

/-- An operator of homological degree `q` commutes with the sign operator up to `(-1) ^ q`. -/
theorem HasBidegree.sign_mul (hf : M.HasBidegree f p q) :
    M.sign * f = ((q.negOnePow : ℤ) : k) • (f * M.sign) := by
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [M.sign_of_mem (hf a b m hm), M.sign_of_mem hm, map_smul, smul_smul, Int.negOnePow_add,
    mul_comm b.negOnePow, Units.val_mul, Int.cast_mul]

theorem HasBidegree.commute_sign (hf : M.HasBidegree f p q) (hq : Even q) :
    Commute M.sign f := by
  change M.sign * f = f * M.sign
  rw [hf.sign_mul, Int.negOnePow_even _ hq]
  simp

theorem HasBidegree.sign_anticomm (hf : M.HasBidegree f p q) (hq : Odd q) :
    M.sign * f = -(f * M.sign) := by
  rw [hf.sign_mul, Int.negOnePow_odd _ hq]
  simp

theorem sign_mul_sign (M : BimoduleComplex k n) : (M.sign * M.sign : Module.End k M.carrier) = 1 :=
  M.sign_comp_sign

section Tensor

variable {N : BimoduleComplex k n}

theorem hasBidegree_tensorLeftEnd {f : M.rightCentralizer}
    (hf : M.HasBidegree (f : Module.End k M.carrier) p q) :
    (M.tensor N).HasBidegree (tensorLeftEnd M N f) p q := by
  intro a b t ht
  refine tensor_piece_induction M N (motive := fun t => tensorLeftEnd M N f t ∈
    (M.tensor N).piece (a + p) (b + q)) ?_ (by simp) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) t ht
  intro r s m m' hm hm'
  rw [tensorLeftEnd_tmul]
  have := tmul_mem_piece M N (hf r s m hm) hm'
  rwa [show r + p + (a - r) = a + p by ring, show s + q + (b - s) = b + q by ring] at this

theorem hasBidegree_tensorRightEnd {g : N.leftCentralizer}
    (hg : N.HasBidegree (g : Module.End k N.carrier) p q) :
    (M.tensor N).HasBidegree (tensorRightEnd M N g) p q := by
  intro a b t ht
  refine tensor_piece_induction M N (motive := fun t => tensorRightEnd M N g t ∈
    (M.tensor N).piece (a + p) (b + q)) ?_ (by simp) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) t ht
  intro r s m m' hm hm'
  rw [tensorRightEnd_tmul]
  have := tmul_mem_piece M N hm (hg _ _ m' hm')
  rwa [show r + (a - r + p) = a + p by ring, show s + (b - s + q) = b + q by ring] at this

end Tensor

section Cone

variable {A B : BimoduleComplex k n} {φ : A.carrier →ₗ[k] B.carrier} {hφ : A.IsHom B 1 φ}
  {hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0}

/-- A map from the second term of a cone back to the first, as an operator on the cone. -/
def coneBack (A B : BimoduleComplex k n) (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 1 φ)
    (hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0) (ψ : B.carrier →ₗ[k] A.carrier) :
    Module.End k (cone A B φ hφ hd).carrier :=
  LinearMap.inl k A.carrier B.carrier ∘ₗ ψ ∘ₗ LinearMap.snd k A.carrier B.carrier

end Cone

end BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The composite `B → R → B` of the two crossing maps is the multiplication by
`x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem unitMap_mulMap
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    unitMap k n i (mulMap k n i t) = t * unitElement k n i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    have h1 : (f * g) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) =
        (f ⊗ₜ[invariants k n i] 1) * (g ⊗ₜ[invariants k n i] 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [mulMap_tmul, unitMap_apply, h1, mul_assoc, tmul_one_mul_unitElement k n i g, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]

/-- The composite `R → B → R` of the two crossing maps is the multiplication by
`x_lo - x_hi`. -/
theorem mulMap_unitMap (f : MvPolynomial (Fin n) k) :
    mulMap k n i (unitMap k n i f) =
      (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) * f := by
  rw [unitMap_apply, unitElement, mulMap_mul, map_sub, mulMap_tmul, mulMap_tmul, mulMap_tmul,
    mul_one, mul_one, one_mul, mul_comm]

/-- The element `x_lo ⊗ 1 - 1 ⊗ x_hi` acts on `B` as the difference of the two actions. -/
theorem soergel_xl_sub_xr_apply
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xl (lo n i) t - (soergel k n i).xr (hi n i) t = t * unitElement k n i := by
  change (_ ⊗ₜ[invariants k n i] _) * t - (_ ⊗ₜ[invariants k n i] _) * t = _
  rw [← sub_mul, mul_comm]
  rfl

/-- A variable that the transposition fixes acts alike on both sides of `B`. -/
theorem soergel_xl_eq_xr {j : Fin n} (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) :
    (soergel k n i).xl j = (soergel k n i).xr j := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
  rw [soergel_xl_ofTensor, soergel_xr_ofTensor,
    tmul_one_eq_one_tmul k n i _ (X_mem_invariants k n i j h1 h2)]

/-- The sum of the two exchanged variables acts alike on both sides of `B`. -/
theorem soergel_xl_add_eq_xr_add :
    (soergel k n i).xl (lo n i) + (soergel k n i).xl (hi n i) =
      (soergel k n i).xr (lo n i) + (soergel k n i).xr (hi n i) := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
  rw [LinearMap.add_apply, LinearMap.add_apply, soergel_xl_ofTensor,
    soergel_xl_ofTensor, soergel_xr_ofTensor,
    soergel_xr_ofTensor, ← map_add, ← map_add, ← add_mul, ← add_mul,
    ← TensorProduct.add_tmul, ← TensorProduct.tmul_add (R := invariants k n i),
    tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)]

end Soergel
