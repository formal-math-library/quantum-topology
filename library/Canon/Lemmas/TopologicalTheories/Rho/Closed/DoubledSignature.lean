/-
The signature of the matrices built from a controlled hermitian homotopy equivalence.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.HermitianPairing
import Canon.Lemmas.TopologicalFour.LTwoSignature.ControlledForm
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureInstance

/-!
# Signatures of chain forms and of their doublings

A hermitian matrix is a pairing on columns, whose signature is that of the matrix.  For a chain
form `[[φ, d⋆], [d, 0]]` it is the signature of `φ` on the cocycles.  For a hermitian pair with
`φ ψ φ ≃ φ` and `ψ φ ψ ≃ ψ` the doubled pairing on the cocycles of the doubled differential has
twice the signature of `φ` on the cocycles; with `d = 0` this is the signature of a dilation.

## Main results

* `FarTopology.Rho.hasPairingSignature_formPairing`: a matrix as a pairing.
* `FarTopology.Rho.hasPairingSignature_kerPairing_chainForm`: the chain form.
* `FarTopology.Rho.hasPairingSignature_kerPairing_doubled`: the doubled pairing.
* `FarTopology.Rho.l2Signature_dilation`: the dilation of a pseudo-inverse pair.
-/

open Matrix GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

attribute [local instance] groupStarRing

variable {Γ : Type} [Group Γ] {J : Type} [Fintype J] [DecidableEq J]

/-- The pairing of two columns through a matrix, conjugate linear in the first. -/
def formPairing (A : Matrix J J (MonoidAlgebra ℂ Γ)) (x y : J → MonoidAlgebra ℂ Γ) :
    MonoidAlgebra ℂ Γ :=
  star x ⬝ᵥ A.mulVec y

/-- The columns that a matrix kills, as a submodule for scalars on the right. -/
def columnKer (d : Matrix J J (MonoidAlgebra ℂ Γ)) :
    Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (J → MonoidAlgebra ℂ Γ) where
  carrier := {x | d.mulVec x = 0}
  zero_mem' := Matrix.mulVec_zero d
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Matrix.mulVec_add, hx, hy, add_zero]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Matrix.mulVec_smul, hx, smul_zero]

/-- The pairing of `A` on the columns killed by `d`. -/
abbrev kerPairing (A d : Matrix J J (MonoidAlgebra ℂ Γ)) (x y : columnKer d) :
    MonoidAlgebra ℂ Γ :=
  formPairing A x.1 y.1

omit [DecidableEq J] in
/-- Two columns are moved across the pairing by the adjoint. -/
theorem dotProduct_mulVec_star (M : Matrix J J (MonoidAlgebra ℂ Γ))
    (x y : J → MonoidAlgebra ℂ Γ) : star x ⬝ᵥ M.mulVec y = star (Mᴴ.mulVec x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, conjTranspose_conjTranspose]

omit [DecidableEq J] in
/-- A hermitian matrix may act on either side of the pairing. -/
theorem dotProduct_mulVec_star' {M : Matrix J J (MonoidAlgebra ℂ Γ)} (hM : M.IsHermitian)
    (x y : J → MonoidAlgebra ℂ Γ) : star x ⬝ᵥ M.mulVec y = star (M.mulVec x) ⬝ᵥ y := by
  rw [dotProduct_mulVec_star, hM.eq]

omit [DecidableEq J] in
/-- A hermitian matrix gives a hermitian pairing. -/
theorem hermitianPairing_formPairing {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : A.IsHermitian) :
    HermitianPairing (formPairing A) where
  symm x y := by
    show _ = star (formPairing A y x)
    rw [formPairing, formPairing, Matrix.star_dotProduct,
      ← dotProduct_mulVec_star' hA]
  add_left x x' y := by rw [formPairing, star_add, add_dotProduct]; rfl
  smul_left r x y := by
    simp only [formPairing, dotProduct, Finset.mul_sum, Pi.star_apply, Pi.smul_apply,
      op_smul_eq_mul, star_mul, mul_assoc]
    rfl

/-- A hermitian matrix is the Gram matrix of the unit columns, which span its pairing. -/
theorem hasPairingSignature_formPairing {A : Matrix J J (MonoidAlgebra ℂ Γ)}
    (hA : A.IsHermitian) : HasPairingSignature (formPairing A) (l2Signature A) := by
  set e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i => Pi.single (e.symm i) 1, fun x => ⟨1, one_ne_zero,
    fun i => star (x (e.symm i)), fun w => ?_⟩, ?_⟩
  · rw [one_mul]
    simp only [formPairing, ← Pi.single_star, star_one, single_dotProduct, one_mul]
    exact (e.symm.sum_comp fun j => star (x j) * A.mulVec w j).symm
  · refine (congrArg (IsL2Signature · _) (Matrix.ext fun i j => ?_)).mpr
      (isL2Signature_l2Signature ((conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq) e)
    simp [formPairing]

omit [DecidableEq J] in
/-- Every restriction of the pairing of a hermitian matrix has a signature. -/
theorem exists_hasPairingSignature_comp [DecidableEq J] [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
    (hΓ : HasFolnerSets Γ) {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : A.IsHermitian) {β : Type*}
    (f : β → J → MonoidAlgebra ℂ Γ) :
    ∃ s, HasPairingSignature (fun x y => formPairing A (f x) (f y)) s := by
  obtain ⟨k, y, hy, -⟩ := hasPairingSignature_formPairing hA
  exact HasPairingSignature.exists_of_rank
    (fun x y => (hermitianPairing_formPairing hA).symm _ _) (N := k) fun x hx =>
      HermitianPairing.not_rowsIndependent_of_isSpanning hΓ hy (Nat.lt_succ_self k)
        (fun i => f (x i)) fun c hc => hx c fun z => hc (f z)

section ChainForm

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
  {φ d : Matrix J J (MonoidAlgebra ℂ Γ)}
include hΓ

/-- **The chain form** has the signature of `φ` on the cocycles. -/
theorem hasPairingSignature_kerPairing_chainForm (hφ : φ.IsHermitian) :
    HasPairingSignature (kerPairing φ d) (l2Signature (chainForm φ d)) := by
  have hA : (chainForm φ d).IsHermitian := hφ.fromBlocks (conjTranspose_conjTranspose d) (by simp)
  let L : Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (J ⊕ J → MonoidAlgebra ℂ Γ) :=
    { carrier := {x | x ∘ Sum.inl = 0}
      zero_mem' := rfl
      add_mem' := fun hx hy => funext fun i => by
        have h1 := congrFun hx i
        have h2 := congrFun hy i
        simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
        simp [h1, h2]
      smul_mem' := fun r x hx => funext fun i => by
        have h1 := congrFun hx i
        simp only [Function.comp_apply, Pi.zero_apply] at h1
        simp [h1] }
  have hval : ∀ (x y : J ⊕ J → MonoidAlgebra ℂ Γ), formPairing (chainForm φ d) x y =
      formPairing φ (x ∘ Sum.inl) (y ∘ Sum.inl) +
        star (d.mulVec (x ∘ Sum.inl)) ⬝ᵥ (y ∘ Sum.inr) +
        star (x ∘ Sum.inr) ⬝ᵥ d.mulVec (y ∘ Sum.inl) := fun x y => by
    rw [formPairing, formPairing, chainForm, fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Function.comp_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib, Matrix.zero_mulVec,
      add_zero]
    congr 2
    have h := dotProduct_mulVec_star dᴴ (x ∘ Sum.inl) (y ∘ Sum.inr)
    rw [conjTranspose_conjTranspose] at h
    exact h
  have hL : ∀ x ∈ L, ∀ y ∈ L, formPairing (chainForm φ d) x y = 0 := fun x hx y hy => by
    rw [hval, show x ∘ Sum.inl = 0 from hx, show y ∘ Sum.inl = 0 from hy]
    simp [formPairing]
  have hs := (hermitianPairing_formPairing hA).hasPairingSignature_orth hΓ
    (hasPairingSignature_formPairing hA) L hL
  have hker : ∀ x : {x : J ⊕ J → MonoidAlgebra ℂ Γ // ∀ l ∈ L, formPairing (chainForm φ d) x l = 0},
      d.mulVec (x.1 ∘ Sum.inl) = 0 := fun x => funext fun i => by
    have h := x.2 (Sum.elim 0 (Pi.single i 1)) rfl
    rw [hval, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
    simp only [formPairing, mulVec_zero, dotProduct_zero, zero_add, add_zero, dotProduct_single,
      mul_one, Pi.star_apply] at h
    exact star_eq_zero.1 h
  let f : {x : J ⊕ J → MonoidAlgebra ℂ Γ // ∀ l ∈ L, formPairing (chainForm φ d) x l = 0} →
      columnKer d := fun x => ⟨x.1 ∘ Sum.inl, hker x⟩
  refine HasPairingSignature.of_map (B' := kerPairing φ d) f (fun x y => ?_)
    (fun x y => (hermitianPairing_formPairing hφ).symm x.1 y.1)
    (fun z => ⟨⟨Sum.elim z.1 0, fun l hl => ?_⟩, fun w => by simp [kerPairing, f]⟩) hs
  · simp [kerPairing, f, hval, hker]
  · rw [hval, show l ∘ Sum.inl = 0 from hl, Sum.elim_comp_inl, show d.mulVec z.1 = 0 from z.2]
    simp [formPairing]

end ChainForm

section Doubled

variable {d φ ψ H G : Matrix J J (MonoidAlgebra ℂ Γ)}

omit [DecidableEq J] in
/-- A coboundary of the dual pairs to zero with a cocycle. -/
theorem star_dotProduct_mulVec_eq_zero {u : J → MonoidAlgebra ℂ Γ} (hu : dᴴ.mulVec u = 0)
    (w : J → MonoidAlgebra ℂ Γ) : star u ⬝ᵥ d.mulVec w = 0 := by
  rw [dotProduct_mulVec_star, hu]
  simp

omit [DecidableEq J] in
/-- A coboundary pairs to zero with a cocycle of the dual. -/
theorem star_dotProduct_conjTranspose_mulVec_eq_zero {u : J → MonoidAlgebra ℂ Γ}
    (hu : d.mulVec u = 0) (w : J → MonoidAlgebra ℂ Γ) : star u ⬝ᵥ dᴴ.mulVec w = 0 :=
  star_dotProduct_mulVec_eq_zero (by rwa [conjTranspose_conjTranspose]) w

omit [DecidableEq J] in
/-- A matrix commuting with the differentials carries cocycles to cocycles. -/
theorem mulVec_mulVec_eq_zero {e : Matrix J J (MonoidAlgebra ℂ Γ)} (he : e * φ = φ * d)
    {u : J → MonoidAlgebra ℂ Γ} (hu : d.mulVec u = 0) : e.mulVec (φ.mulVec u) = 0 := by
  rw [mulVec_mulVec, he, ← mulVec_mulVec, hu, mulVec_zero]

omit [DecidableEq J] in
/-- The pairing carries cocycles to cocycles of the dual. -/
theorem conjTranspose_mulVec_pairing [DecidableEq J] (h : HermitianPair d φ ψ)
    {u : J → MonoidAlgebra ℂ Γ} (hu : d.mulVec u = 0) : dᴴ.mulVec (φ.mulVec u) = 0 :=
  mulVec_mulVec_eq_zero (e := dᴴ) h.chain_φ hu

omit [DecidableEq J] in
/-- The pseudo-inverse carries cocycles of the dual to cocycles. -/
theorem mulVec_pseudoInverse [DecidableEq J] (h : HermitianPair d φ ψ)
    {v : J → MonoidAlgebra ℂ Γ} (hv : dᴴ.mulVec v = 0) : d.mulVec (ψ.mulVec v) = 0 :=
  mulVec_mulVec_eq_zero (d := dᴴ) (e := d) h.chain_ψ hv

omit [DecidableEq J] in
/-- A homotopy from `φ ψ φ` to `φ`, on a cocycle. -/
theorem mulVec_eq_add_of_homotopy {e : Matrix J J (MonoidAlgebra ℂ Γ)}
    (hH : φ * ψ * φ - φ = e * H + H * d) {u : J → MonoidAlgebra ℂ Γ} (hu : d.mulVec u = 0) :
    φ.mulVec (ψ.mulVec (φ.mulVec u)) = φ.mulVec u + e.mulVec (H.mulVec u) := by
  rw [mulVec_mulVec, mulVec_mulVec, sub_eq_iff_eq_add'.1 hH, add_mulVec,
    add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ H d, hu, mulVec_zero, add_zero]

omit [DecidableEq J] in
/-- Membership in the doubled cocycles. -/
theorem mem_columnKer_doubled (d : Matrix J J (MonoidAlgebra ℂ Γ))
    (x : J ⊕ J → MonoidAlgebra ℂ Γ) : x ∈ columnKer (doubledDifferential d) ↔
      d.mulVec (x ∘ Sum.inl) = 0 ∧ dᴴ.mulVec (x ∘ Sum.inr) = 0 := by
  show (doubledDifferential d).mulVec x = 0 ↔ _
  rw [doubledDifferential, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  exact ⟨fun e => ⟨funext fun i => congrFun e (Sum.inl i), funext fun i => congrFun e (Sum.inr i)⟩,
    fun e => funext (Sum.rec (congrFun e.1) (congrFun e.2))⟩

/-- The values of the doubled pairing. -/
theorem formPairing_doubled (hφ : φ.IsHermitian) (hψ : ψ.IsHermitian)
    (x y : J ⊕ J → MonoidAlgebra ℂ Γ) : formPairing (doubledPairing φ ψ) x y =
      formPairing φ (x ∘ Sum.inl) (y ∘ Sum.inl) + formPairing ψ (x ∘ Sum.inr) (y ∘ Sum.inr) +
        (star (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inr - φ.mulVec (ψ.mulVec (y ∘ Sum.inr))) +
          star (x ∘ Sum.inr - φ.mulVec (ψ.mulVec (x ∘ Sum.inr))) ⬝ᵥ (y ∘ Sum.inl)) := by
  have h1 : (1 - φ * ψ).mulVec (y ∘ Sum.inr) =
      y ∘ Sum.inr - φ.mulVec (ψ.mulVec (y ∘ Sum.inr)) := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have h2 : star (x ∘ Sum.inr) ⬝ᵥ (1 - ψ * φ).mulVec (y ∘ Sum.inl) =
      star (x ∘ Sum.inr - φ.mulVec (ψ.mulVec (x ∘ Sum.inr))) ⬝ᵥ (y ∘ Sum.inl) := by
    rw [dotProduct_mulVec_star, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hφ.eq,
      hψ.eq, sub_mulVec, one_mulVec, mulVec_mulVec]
  rw [← h2, ← h1, formPairing, formPairing, formPairing, doubledPairing, fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Function.comp_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
  abel

/-- The doubled cocycles with no first component and second component in the image of
`1 - φ ψ`. -/
def doubledIsotropic (d φ ψ : Matrix J J (MonoidAlgebra ℂ Γ)) :
    Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (columnKer (doubledDifferential d)) where
  carrier := {x | x.1 ∘ Sum.inl = 0 ∧
    ∃ v, dᴴ.mulVec v = 0 ∧ x.1 ∘ Sum.inr = v - φ.mulVec (ψ.mulVec v)}
  zero_mem' := ⟨rfl, 0, mulVec_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, v, hv, hxv⟩ ⟨hy, w, hw, hyw⟩
    refine ⟨funext fun i => ?_, v + w, by rw [mulVec_add, hv, hw, add_zero], funext fun i => ?_⟩
    · simp [show x.1 (Sum.inl i) = 0 from congrFun hx i,
        show y.1 (Sum.inl i) = 0 from congrFun hy i]
    · have h1 := congrFun hxv i
      have h2 := congrFun hyw i
      simp only [Function.comp_apply, Pi.sub_apply] at h1 h2
      simp only [Submodule.coe_add, Function.comp_apply, Pi.add_apply, mulVec_add,
        Pi.sub_apply, h1, h2]
      abel
  smul_mem' := by
    rintro r x ⟨hx, v, hv, hxv⟩
    refine ⟨funext fun i => ?_, r • v, by rw [mulVec_smul, hv, smul_zero], funext fun i => ?_⟩
    · simp [show x.1 (Sum.inl i) = 0 from congrFun hx i]
    · have h1 := congrFun hxv i
      simp only [Function.comp_apply, Pi.sub_apply] at h1
      simp only [Submodule.coe_smul, Function.comp_apply, Pi.smul_apply, mulVec_smul,
        Pi.sub_apply, h1, smul_sub]

/-- The cocycles orthogonal to the image of `1 - φ ψ`. -/
abbrev RoundTripPart (d φ ψ : Matrix J J (MonoidAlgebra ℂ Γ)) : Type :=
  {u : J → MonoidAlgebra ℂ Γ // d.mulVec u = 0 ∧
    ∀ v, dᴴ.mulVec v = 0 → star u ⬝ᵥ (v - φ.mulVec (ψ.mulVec v)) = 0}

omit [DecidableEq J] in
/-- The image of `1 - φ ψ` goes to coboundaries under `ψ`. -/
theorem mulVec_sub_roundTrip (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ)
    {v : J → MonoidAlgebra ℂ Γ} (hv : dᴴ.mulVec v = 0) :
    ψ.mulVec (v - φ.mulVec (ψ.mulVec v)) = -d.mulVec (G.mulVec v) := by
  rw [mulVec_sub, mulVec_eq_add_of_homotopy (d := dᴴ) hG hv]
  abel

omit [DecidableEq J] in
/-- On doubled cocycles the isotropic part sees only the first component. -/
theorem formPairing_doubled_isotropic [DecidableEq J] (h : HermitianPair d φ ψ)
    (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ) {x : J ⊕ J → MonoidAlgebra ℂ Γ}
    (hx : x ∈ columnKer (doubledDifferential d)) {l : J ⊕ J → MonoidAlgebra ℂ Γ}
    {v : J → MonoidAlgebra ℂ Γ} (hv : dᴴ.mulVec v = 0) (hl : l ∘ Sum.inl = 0)
    (hlv : l ∘ Sum.inr = v - φ.mulVec (ψ.mulVec v)) :
    formPairing (doubledPairing φ ψ) x l =
      star (x ∘ Sum.inl) ⬝ᵥ (v - φ.mulVec (ψ.mulVec v)) := by
  obtain ⟨hxu, hxv⟩ := (mem_columnKer_doubled d x).1 hx
  rw [formPairing_doubled h.star_φ h.star_ψ, hl, hlv]
  simp only [formPairing, mulVec_zero, dotProduct_zero, zero_add, add_zero,
    mulVec_sub_roundTrip hG hv, dotProduct_neg, star_dotProduct_mulVec_eq_zero hxv, neg_zero,
    mulVec_neg, dotProduct_sub]
  rw [mulVec_mulVec _ φ d, ← show dᴴ * φ = φ * d from h.chain_φ, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec_eq_zero hxu]
  abel

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ) {t : ℝ}
include hΓ

/-- The round trip part carries the signature of `φ` on the cocycles. -/
theorem hasPairingSignature_roundTripPart (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ)
    (ht : HasPairingSignature (kerPairing φ d) t) :
    HasPairingSignature (fun u u' : RoundTripPart d φ ψ => formPairing φ u.1 u'.1) t := by
  have hφ : φ.IsHermitian := h.star_φ
  have hψ : ψ.IsHermitian := h.star_ψ
  obtain ⟨t₁, ht₁⟩ := exists_hasPairingSignature_comp hΓ hφ
    (Subtype.val : RoundTripPart d φ ψ → _)
  let f : RoundTripPart d φ ψ → columnKer d := fun u => ⟨u.1, u.2.1⟩
  have hmap : HasPairingSignature (kerPairing φ d) t₁ := by
    refine HasPairingSignature.of_map (B' := kerPairing φ d) f (fun _ _ => rfl)
      (fun x y => (hermitianPairing_formPairing hφ).symm x.1 y.1) (fun z =>
        ⟨⟨ψ.mulVec (φ.mulVec z.1), mulVec_pseudoInverse h
          (conjTranspose_mulVec_pairing h z.2), fun v hv => ?_⟩, fun w => ?_⟩) ht₁
    · rw [← dotProduct_mulVec_star' hψ, mulVec_sub_roundTrip hG hv, dotProduct_neg,
        star_dotProduct_mulVec_eq_zero (conjTranspose_mulVec_pairing h z.2), neg_zero]
    · show formPairing φ z.1 w.1 = formPairing φ (ψ.mulVec (φ.mulVec z.1)) w.1
      rw [formPairing, formPairing, ← dotProduct_mulVec_star' hψ, ← dotProduct_mulVec_star' hφ,
        mulVec_eq_add_of_homotopy hH w.2, dotProduct_add,
        star_dotProduct_conjTranspose_mulVec_eq_zero z.2, add_zero]
  rwa [← HasPairingSignature.unique (B := kerPairing φ d) hΓ
    (fun x y => (hermitianPairing_formPairing hφ).symm x.1 y.1) hmap ht]

omit hΓ [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- The cocycles of the dual carry the signature of `φ` on the cocycles. -/
theorem hasPairingSignature_dualPart (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ)
    (ht : HasPairingSignature (kerPairing φ d) t) : HasPairingSignature (kerPairing ψ dᴴ) t := by
  have hφ : φ.IsHermitian := h.star_φ
  have hψ : ψ.IsHermitian := h.star_ψ
  refine ht.of_map (B' := kerPairing ψ dᴴ)
    (fun u : columnKer d => (⟨φ.mulVec u.1, conjTranspose_mulVec_pairing h u.2⟩ : columnKer dᴴ))
    (fun u u' => ?_)
    (fun x y => (hermitianPairing_formPairing hψ).symm x.1 y.1)
    fun v : columnKer dᴴ =>
      ⟨(⟨ψ.mulVec v.1, mulVec_pseudoInverse h v.2⟩ : columnKer d), fun w => ?_⟩
  · show formPairing ψ (φ.mulVec u.1) (φ.mulVec u'.1) = formPairing φ u.1 u'.1
    rw [formPairing, formPairing, ← dotProduct_mulVec_star' hφ, mulVec_eq_add_of_homotopy hH u'.2,
      dotProduct_add, star_dotProduct_conjTranspose_mulVec_eq_zero u.2, add_zero]
  · show formPairing ψ v.1 w.1 = formPairing ψ (φ.mulVec (ψ.mulVec v.1)) w.1
    rw [formPairing, formPairing, ← dotProduct_mulVec_star' hφ, ← dotProduct_mulVec_star' hψ,
      mulVec_eq_add_of_homotopy hG w.2, dotProduct_add, star_dotProduct_mulVec_eq_zero v.2,
      add_zero]

/-- **The doubled pairing** has on the doubled cocycles twice the signature of `φ` on the
cocycles. -/
theorem hasPairingSignature_kerPairing_doubled (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ)
    (ht : HasPairingSignature (kerPairing φ d) t) :
    HasPairingSignature (kerPairing (doubledPairing φ ψ) (doubledDifferential d)) (2 * t) := by
  have hA : (doubledPairing φ ψ).IsHermitian := (hermitianPair_doubled h).star_φ
  have hBA := hermitianPairing_formPairing hA
  set B := kerPairing (doubledPairing φ ψ) (doubledDifferential d) with hBdef
  set L := doubledIsotropic d φ ψ
  have hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0 := by
    rintro x ⟨hx, -⟩ y ⟨hy, v, hv, hyv⟩
    rw [hBdef, kerPairing, formPairing_doubled_isotropic h hG x.2 hv hy hyv, hx]
    simp
  have hB : HermitianPairing B := ⟨fun x y => hBA.symm x.1 y.1,
    fun x x' y => hBA.add_left x.1 x'.1 y.1, fun r x y => hBA.smul_left r x.1 y.1⟩
  obtain ⟨s, hs⟩ : ∃ s, HasPairingSignature B s :=
    exists_hasPairingSignature_comp hΓ hA (Subtype.val : columnKer (doubledDifferential d) → _)
  have hs' := hB.hasPairingSignature_orth hΓ hs L hL
  have hBU : ∀ x y : RoundTripPart d φ ψ, formPairing φ x.1 y.1 =
      adjointElement (formPairing φ y.1 x.1) :=
    fun x y => (hermitianPairing_formPairing h.star_φ).symm _ _
  have hprod := HasPairingSignature.prod hΓ
    (a := (⟨0, mulVec_zero _, fun v _ => by simp⟩ : RoundTripPart d φ ψ))
    (fun w => by simp [formPairing]) (fun w => by simp [formPairing])
    (b := (0 : columnKer dᴴ)) (fun w => by simp [formPairing]) (fun w => by simp [formPairing])
    (hasPairingSignature_roundTripPart hΓ h hH hG ht) (hasPairingSignature_dualPart h hH hG ht)
  let f : RoundTripPart d φ ψ × columnKer dᴴ → {x // ∀ l ∈ L, B x l = 0} := fun p =>
    ⟨⟨Sum.elim p.1.1 p.2.1, (mem_columnKer_doubled d (Sum.elim p.1.1 p.2.1)).2 ⟨p.1.2.1, p.2.2⟩⟩, by
      rintro l ⟨hl, v, hv, hlv⟩
      show formPairing (doubledPairing φ ψ) (Sum.elim p.1.1 p.2.1) l.1 = 0
      have hmem : Sum.elim p.1.1 p.2.1 ∈ columnKer (doubledDifferential d) :=
        (mem_columnKer_doubled d (Sum.elim p.1.1 p.2.1)).2 ⟨p.1.2.1, p.2.2⟩
      rw [formPairing_doubled_isotropic h hG hmem hv hl hlv, Sum.elim_comp_inl]
      exact p.1.2.2 v hv⟩
  have hf : ∀ p q, B (f p).1 (f q).1 =
      formPairing φ p.1.1 q.1.1 + formPairing ψ p.2.1 q.2.1 := fun p q => by
    show formPairing _ (Sum.elim p.1.1 p.2.1) (Sum.elim q.1.1 q.2.1) = _
    rw [formPairing_doubled h.star_φ h.star_ψ]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Matrix.star_dotProduct (_ - _), p.1.2.2 _ q.2.2, q.1.2.2 _ p.2.2]
    simp
  have horth : ∀ x y : {x // ∀ l ∈ L, B x l = 0}, B x.1 y.1 = adjointElement (B y.1 x.1) :=
    fun x y => hB.symm x.1 y.1
  have hfinal := HasPairingSignature.of_map
    (B' := fun p q : {x // ∀ l ∈ L, B x l = 0} => B p.1 q.1) f hf horth (fun z => ?_) hprod
  · rw [two_mul, ← HasPairingSignature.unique
      (B := fun p q : {x // ∀ l ∈ L, B x l = 0} => B p.1 q.1) hΓ horth hs' hfinal]
    exact hs
  · obtain ⟨hzu, hzv⟩ := (mem_columnKer_doubled d _).1 z.1.2
    refine ⟨((⟨z.1.1 ∘ Sum.inl, hzu, fun v hv => ?_⟩ : RoundTripPart d φ ψ),
      (⟨z.1.1 ∘ Sum.inr, hzv⟩ : columnKer dᴴ)), fun w => ?_⟩
    · have hv₁ : dᴴ.mulVec (v - φ.mulVec (ψ.mulVec v)) = 0 := by
        rw [mulVec_sub, hv, conjTranspose_mulVec_pairing h (mulVec_pseudoInverse h hv),
          sub_zero]
      set l : J ⊕ J → MonoidAlgebra ℂ Γ :=
        Sum.elim (0 : J → MonoidAlgebra ℂ Γ) (v - φ.mulVec (ψ.mulVec v))
      have hl : l ∈ columnKer (doubledDifferential d) :=
        (mem_columnKer_doubled d l).2 ⟨mulVec_zero _, hv₁⟩
      exact (formPairing_doubled_isotropic h hG z.1.2 hv (l := l) rfl rfl).symm.trans
        (z.2 ⟨l, hl⟩ ⟨rfl, v, hv, rfl⟩)
    · simp [f, hBdef]

/-- **The dilation** of a hermitian pseudo-inverse pair has twice the signature. -/
theorem l2Signature_dilation {A B : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h1 : A * B * A = A) (h2 : B * A * B = B) :
    l2Signature (Matrix.fromBlocks A (1 - A * B) (1 - B * A) B) = 2 * l2Signature A := by
  have hp : HermitianPair (0 : Matrix J J (MonoidAlgebra ℂ Γ)) A B :=
    ⟨zero_mul _, hA, hB, by simp, by simp⟩
  have hh : (doubledPairing A B).IsHermitian := (hermitianPair_doubled hp).star_φ
  let f₁ : (J → MonoidAlgebra ℂ Γ) → columnKer (0 : Matrix J J (MonoidAlgebra ℂ Γ)) :=
    fun x => ⟨x, zero_mulVec x⟩
  have hone := HasPairingSignature.of_map (B' := kerPairing A 0) f₁ (fun _ _ => rfl)
    (fun x y => (hermitianPairing_formPairing hA).symm x.1 y.1)
    (fun z => ⟨z.1, fun _ => rfl⟩) (hasPairingSignature_formPairing hA)
  have htwo := hasPairingSignature_kerPairing_doubled hΓ hp (H := 0) (G := 0)
    (by simp [h1]) (by simp [h2]) hone
  let f₂ : columnKer (doubledDifferential (0 : Matrix J J (MonoidAlgebra ℂ Γ))) →
      (J ⊕ J → MonoidAlgebra ℂ Γ) := fun x => x.1
  have hmap := HasPairingSignature.of_map (B' := formPairing (doubledPairing A B)) f₂
    (fun _ _ => rfl) (hermitianPairing_formPairing hh).symm
    (fun z => ⟨⟨z, by
      show (doubledDifferential 0).mulVec z = 0
      rw [doubledDifferential, conjTranspose_zero, fromBlocks_zero, zero_mulVec]⟩, fun _ => rfl⟩)
    htwo
  exact HasPairingSignature.unique hΓ (hermitianPairing_formPairing hh).symm
    (hasPairingSignature_formPairing hh) hmap

end Doubled

end FarTopology.Rho

end
