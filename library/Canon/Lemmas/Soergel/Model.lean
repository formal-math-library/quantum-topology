import Canon.Lemmas.Soergel.Model.TwistMap
import Canon.Lemmas.Soergel.Monoidal

/-!
# Explicit models for tensoring with a Rouquier complex

For a complex `X` of graded bimodules over the polynomial ring and two variables `x_i`, `x_j`,
the tensor product of the Soergel bimodule `R ⊗_{R^s} R` (`s` the transposition of `i` and `j`)
with `X` is free of rank two over `X`, with basis `1 ⊗ 1` and `x_i ⊗ 1`.  This file builds the
corresponding explicit complexes:

* `twist M N φ`: the twisted direct sum of two complexes (the cone construction);
* `Bfun i j X`: the model of `(R ⊗_{R^s} R)(1) ⊗ X` on `X × X`;
* `Fp i j X`, `Fm i j X`: the models of `F(σ) ⊗ X` and `F(σ⁻¹) ⊗ X`,

and proves the relations between these models on the regular bimodule by explicit formulas.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The linear map `f` commutes with the right multiplications and is homogeneous of bidegree
`(a, b)`. -/
structure IsRHom (M N : BimoduleComplex k n) (a b : ℤ) (f : M.carrier →ₗ[k] N.carrier) :
    Prop where
  xr : ∀ i m, f (M.xr i m) = N.xr i (f m)
  mem : ∀ p q m, m ∈ M.piece p q → f m ∈ N.piece (p + a) (q + b)

namespace IsRHom

variable {M N P : BimoduleComplex k n}

/-- The identity commutes with the right multiplications and has bidegree `(0, 0)`. -/
theorem id (M : BimoduleComplex k n) : IsRHom M M 0 0 LinearMap.id where
  xr _ _ := rfl
  mem p q m hm := by simpa using hm

/-- The zero map commutes with the right multiplications and is homogeneous of every bidegree. -/
theorem zero (M N : BimoduleComplex k n) (a b : ℤ) : IsRHom M N a b 0 where
  xr _ _ := by simp
  mem _ _ _ _ := by simp

/-- The bidegree of a map of right modules can be rewritten along equalities. -/
theorem congr_deg {a b a' b' : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f)
    (ha : a = a') (hb : b = b') : IsRHom M N a' b' f := by
  subst ha hb; exact hf

/-- The composite of two homogeneous maps of right modules is one, and the bidegrees add. -/
theorem comp {a b a' b' : ℤ} {g : N.carrier →ₗ[k] P.carrier} {f : M.carrier →ₗ[k] N.carrier}
    (hg : IsRHom N P a' b' g) (hf : IsRHom M N a b f) :
    IsRHom M P (a + a') (b + b') (g ∘ₗ f) where
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := by
    have := hg.mem _ _ _ (hf.mem p q m hm)
    rwa [add_assoc, add_assoc] at this

/-- The sum of two maps of right modules of the same bidegree is one of that bidegree. -/
theorem add {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f)
    (hg : IsRHom M N a b g) : IsRHom M N a b (f + g) where
  xr i m := by simp [hf.xr, hg.xr]
  mem p q m hm := add_mem (hf.mem p q m hm) (hg.mem p q m hm)

/-- The negative of a homogeneous map of right modules is one of the same bidegree. -/
theorem neg {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f) :
    IsRHom M N a b (-f) where
  xr i m := by simp [hf.xr]
  mem p q m hm := neg_mem (hf.mem p q m hm)

/-- The difference of two maps of right modules of the same bidegree is one of that bidegree. -/
theorem sub {a b : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f)
    (hg : IsRHom M N a b g) : IsRHom M N a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- A multiple of a homogeneous map of right modules by a scalar of the ground ring is one of the
same bidegree. -/
theorem smul {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (c : k) (hf : IsRHom M N a b f) :
    IsRHom M N a b (c • f) where
  xr i m := by simp [hf.xr]
  mem p q m hm := Submodule.smul_mem _ c (hf.mem p q m hm)

/-- Left multiplication by a variable commutes with the right multiplications and has
bidegree `(2, 0)`. -/
theorem xl (M : BimoduleComplex k n) (i : Fin n) : IsRHom M M 2 0 (M.xl i) where
  xr j m := M.xl_xr_comm_apply i j m
  mem p q m hm := by simpa using M.xl_mem i p q m hm

/-- The differential commutes with the right multiplications and has bidegree `(0, 1)`. -/
theorem d (M : BimoduleComplex k n) : IsRHom M M 0 1 M.d where
  xr j m := M.d_xr_apply j m
  mem p q m hm := by simpa using M.d_mem p q m hm

/-- A homogeneous right-linear map that commutes with the left multiplications is a
homogeneous bimodule map. -/
theorem isBimodHom {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f)
    (hxl : ∀ i m, f (M.xl i m) = N.xl i (f m)) : IsBimodHom M N a b f where
  xl := hxl
  xr := hf.xr
  mem := hf.mem

end IsRHom

/-- A homogeneous bimodule map is in particular a homogeneous map of right modules. -/
theorem IsBimodHom.isRHom {M N : BimoduleComplex k n} {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) : IsRHom M N a b f where
  xr := hf.xr
  mem := hf.mem

section Shift

variable (a b : ℤ) (X : BimoduleComplex k n)

/-- The identity map, from a complex to its shift. -/
def shiftIn : X.carrier →ₗ[k] (shift a b X).carrier := LinearMap.id

/-- The identity map, from the shift of a complex to the complex. -/
def shiftOut : (shift a b X).carrier →ₗ[k] X.carrier := LinearMap.id

/-- Passing to the shift and back is the identity. -/
@[simp]
theorem shiftOut_shiftIn (x : X.carrier) : shiftOut a b X (shiftIn a b X x) = x := rfl

/-- Passing from the shift to the complex and back is the identity. -/
@[simp]
theorem shiftIn_shiftOut (x : (shift a b X).carrier) : shiftIn a b X (shiftOut a b X x) = x := rfl

/-- The left multiplications of a shifted complex are those of the complex. -/
theorem shiftOut_xl (i : Fin n) (x : (shift a b X).carrier) :
    shiftOut a b X ((shift a b X).xl i x) = X.xl i (shiftOut a b X x) := rfl

/-- The differential of the complex shifted by `b` in homological degree is `(-1)^b` times the
differential of the complex. -/
theorem shiftOut_d (x : (shift a b X).carrier) :
    shiftOut a b X ((shift a b X).d x) = ((b.negOnePow : ℤ) : k) • X.d (shiftOut a b X x) := rfl

/-- The differential of the complex shifted by `b` in homological degree, written through the two
identity maps: it is `(-1)^b` times the differential of the complex. -/
theorem shift_d_apply (x : (shift a b X).carrier) :
    (shift a b X).d x = shiftIn a b X (((b.negOnePow : ℤ) : k) • X.d (shiftOut a b X x)) := rfl

/-- The identity map from a complex to its shift by `(a, b)` is a map of right modules of
bidegree `(a, b)`. -/
theorem shiftIn_isRHom : IsRHom X (shift a b X) a b (shiftIn a b X) where
  xr _ _ := rfl
  mem p q m hm := by
    show m ∈ X.piece (p + a - a) (q + b - b)
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact hm

/-- The identity map from the shift by `(a, b)` to the complex is a map of right modules of
bidegree `(-a, -b)`. -/
theorem shiftOut_isRHom : IsRHom (shift a b X) X (-a) (-b) (shiftOut a b X) where
  xr _ _ := rfl
  mem p q m hm := by
    have h : m ∈ X.piece (p - a) (q - b) := hm
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact h

end Shift

section Twist

/-- The twisted direct sum of two complexes of graded bimodules: the direct sum `M ⊕ N` with
the differential `(m, n) ↦ (d m, φ m + d n)`. -/
def twist (M N : BimoduleComplex k n) (φ : TwistMap M N) : BimoduleComplex k n where
  carrier := M.carrier × N.carrier
  xl i := (M.xl i).prodMap (N.xl i)
  xr i := (M.xr i).prodMap (N.xr i)
  xl_comm i j := by
    ext x <;> simp [M.xl_comm_apply i j, N.xl_comm_apply i j]
  xr_comm i j := by
    ext x <;> simp [M.xr_comm_apply i j, N.xr_comm_apply i j]
  xl_xr_comm i j := by
    ext x <;> simp [M.xl_xr_comm_apply i j, N.xl_xr_comm_apply i j]
  piece a b := (M.piece a b).prod (N.piece a b)
  isInternal := Internal.isInternal_prod (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => N.piece p.1 p.2) M.isInternal N.isInternal
  xl_mem i a b m hm := ⟨M.xl_mem i a b m.1 hm.1, N.xl_mem i a b m.2 hm.2⟩
  xr_mem i a b m hm := ⟨M.xr_mem i a b m.1 hm.1, N.xr_mem i a b m.2 hm.2⟩
  d := LinearMap.prod (M.d ∘ₗ LinearMap.fst k M.carrier N.carrier)
    (φ.toFun ∘ₗ LinearMap.fst k M.carrier N.carrier + N.d ∘ₗ LinearMap.snd k M.carrier N.carrier)
  d_xl i := by
    ext x <;> simp [M.d_xl_apply, N.d_xl_apply, φ.isBimodHom.xl]
  d_xr i := by
    ext x <;> simp [M.d_xr_apply, N.d_xr_apply, φ.isBimodHom.xr]
  d_mem a b m hm := by
    refine ⟨M.d_mem a b m.1 hm.1, add_mem ?_ (N.d_mem a b m.2 hm.2)⟩
    have h := φ.isBimodHom.mem a b m.1 hm.1
    rw [add_zero] at h
    exact h
  d_comp_d := by
    ext x <;> simp [M.d_d_apply, N.d_d_apply, φ.anti]

namespace twist

variable {M N : BimoduleComplex k n} {φ : TwistMap M N}

/-- The projection of a twisted direct sum onto its first summand. -/
def fst : (twist M N φ).carrier →ₗ[k] M.carrier := LinearMap.fst k M.carrier N.carrier

/-- The projection of a twisted direct sum onto its second summand. -/
def snd : (twist M N φ).carrier →ₗ[k] N.carrier := LinearMap.snd k M.carrier N.carrier

/-- The inclusion of the first summand into a twisted direct sum. -/
def inl : M.carrier →ₗ[k] (twist M N φ).carrier := LinearMap.inl k M.carrier N.carrier

/-- The inclusion of the second summand into a twisted direct sum. -/
def inr : N.carrier →ₗ[k] (twist M N φ).carrier := LinearMap.inr k M.carrier N.carrier

/-- Two elements of a twisted direct sum with the same two components are equal. -/
theorem ext {u v : (twist M N φ).carrier} (h1 : fst u = fst v) (h2 : snd u = snd v) : u = v :=
  Prod.ext h1 h2

/-- The first component of an element of the first summand is that element. -/
@[simp]
theorem fst_inl (m : M.carrier) : fst (inl m : (twist M N φ).carrier) = m := rfl

/-- The first component of an element of the second summand is zero. -/
@[simp]
theorem fst_inr (x : N.carrier) : fst (inr x : (twist M N φ).carrier) = 0 := rfl

/-- The second component of an element of the first summand is zero. -/
@[simp]
theorem snd_inl (m : M.carrier) : snd (inl m : (twist M N φ).carrier) = 0 := rfl

/-- The second component of an element of the second summand is that element. -/
@[simp]
theorem snd_inr (x : N.carrier) : snd (inr x : (twist M N φ).carrier) = x := rfl

/-- The left multiplications of a twisted direct sum act on the first component through those of
`M`. -/
theorem fst_xl (i : Fin n) (u : (twist M N φ).carrier) :
    fst ((twist M N φ).xl i u) = M.xl i (fst u) := rfl

/-- The left multiplications of a twisted direct sum act on the second component through those of
`N`. -/
theorem snd_xl (i : Fin n) (u : (twist M N φ).carrier) :
    snd ((twist M N φ).xl i u) = N.xl i (snd u) := rfl

/-- The right multiplications of a twisted direct sum act on the first component through those of
`M`. -/
theorem fst_xr (i : Fin n) (u : (twist M N φ).carrier) :
    fst ((twist M N φ).xr i u) = M.xr i (fst u) := rfl

/-- The right multiplications of a twisted direct sum act on the second component through those
of `N`. -/
theorem snd_xr (i : Fin n) (u : (twist M N φ).carrier) :
    snd ((twist M N φ).xr i u) = N.xr i (snd u) := rfl

/-- The first component of the differential of a twisted direct sum is the differential of `M`. -/
theorem fst_d (u : (twist M N φ).carrier) : fst ((twist M N φ).d u) = M.d (fst u) := rfl

/-- The second component of the differential of a twisted direct sum is `φ m + d n`. -/
theorem snd_d (u : (twist M N φ).carrier) :
    snd ((twist M N φ).d u) = φ.toFun (fst u) + N.d (snd u) := rfl

/-- An element of a twisted direct sum has bidegree `(a, b)` exactly when both its components do. -/
theorem mem_piece_iff (a b : ℤ) (u : (twist M N φ).carrier) :
    u ∈ (twist M N φ).piece a b ↔ fst u ∈ M.piece a b ∧ snd u ∈ N.piece a b := Iff.rfl

/-- The first projection of a twisted direct sum is a map of right modules of bidegree `(0, 0)`. -/
theorem fst_isRHom : IsRHom (twist M N φ) M 0 0 fst where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero, add_zero]
    exact hu.1

/-- The second projection of a twisted direct sum is a map of right modules of bidegree `(0, 0)`. -/
theorem snd_isRHom : IsRHom (twist M N φ) N 0 0 snd where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero, add_zero]
    exact hu.2

/-- The inclusion of the first summand of a twisted direct sum is a map of right modules of
bidegree `(0, 0)`. -/
theorem inl_isRHom : IsRHom M (twist M N φ) 0 0 inl where
  xr i m := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inl, fst_inl]
    · rw [snd_xr, snd_inl, snd_inl, map_zero]
  mem p q m hm := by
    rw [add_zero, add_zero, mem_piece_iff, fst_inl, snd_inl]
    exact ⟨hm, zero_mem _⟩

/-- The inclusion of the second summand of a twisted direct sum is a map of right modules of
bidegree `(0, 0)`. -/
theorem inr_isRHom : IsRHom N (twist M N φ) 0 0 inr where
  xr i m := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inr, fst_inr, map_zero]
    · rw [snd_xr, snd_inr, snd_inr]
  mem p q m hm := by
    rw [add_zero, add_zero, mem_piece_iff, fst_inr, snd_inr]
    exact ⟨zero_mem _, hm⟩

end twist

end Twist

section Bfun

variable (k) in
/-- The coefficient `∂(x_p)` of the Demazure operator of the transposition of `i` and `j` on the
variable `x_p`: it is `1` for `p = i`, `-1` for `p = j` and `0` otherwise. -/
def eps (i j p : Fin n) : k := (if p = i then 1 else 0) - (if p = j then 1 else 0)

/-- The coefficient at `p = i` is `1`, for `i ≠ j`. -/
theorem eps_left {i j : Fin n} (h : i ≠ j) : eps k i j i = 1 := by
  simp [eps, h]

/-- The coefficient at `p = j` is `-1`, for `i ≠ j`. -/
theorem eps_right {i j : Fin n} (h : i ≠ j) : eps k i j j = -1 := by
  simp [eps, h.symm]

/-- The coefficient at an index different from `i` and `j` is `0`. -/
theorem eps_of_ne {i j p : Fin n} (hi : p ≠ i) (hj : p ≠ j) : eps k i j p = 0 := by
  simp [eps, hi, hj]

/-- The operator on `X × X` which models the difference between the left multiplication by
`x_i` on `(R ⊗_{R^s} R) ⊗ X` and the multiplication by `x_i` on the factor `X`, in the basis
`1 ⊗ 1`, `x_i ⊗ 1`. -/
def bfunOp (i j : Fin n) (X : BimoduleComplex k n) :
    X.carrier × X.carrier →ₗ[k] X.carrier × X.carrier :=
  LinearMap.prod
    (-(X.xl i ∘ₗ LinearMap.fst k X.carrier X.carrier) -
      X.xl i ∘ₗ X.xl j ∘ₗ LinearMap.snd k X.carrier X.carrier)
    (LinearMap.fst k X.carrier X.carrier + X.xl j ∘ₗ LinearMap.snd k X.carrier X.carrier)

/-- The operator `bfunOp i j X` commutes with the left multiplication by every variable on both
components. -/
theorem bfunOp_commute (i j p : Fin n) (X : BimoduleComplex k n) :
    Commute ((X.xl p).prodMap (X.xl p)) (bfunOp i j X) := by
  show (X.xl p).prodMap (X.xl p) ∘ₗ bfunOp i j X = bfunOp i j X ∘ₗ (X.xl p).prodMap (X.xl p)
  ext x <;>
    simp [bfunOp, X.xl_comm_apply p i, X.xl_comm_apply p j]

/-- The componentwise left multiplications by two variables commute. -/
theorem prodMap_xl_commute (p q : Fin n) (X : BimoduleComplex k n) :
    Commute ((X.xl p).prodMap (X.xl p)) ((X.xl q).prodMap (X.xl q)) := by
  show (X.xl p).prodMap (X.xl p) ∘ₗ (X.xl q).prodMap (X.xl q) =
    (X.xl q).prodMap (X.xl q) ∘ₗ (X.xl p).prodMap (X.xl p)
  ext x <;> simp [X.xl_comm_apply p q]

/-- The explicit model of `(R ⊗_{R^s} R)(1) ⊗ X`, for the transposition `s` of `i` and `j`:
the pair `(x₀, x₁)` stands for `(1 ⊗ 1) ⊗ x₀ + (x_i ⊗ 1) ⊗ x₁`. -/
def Bfun (i j : Fin n) (X : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := X.carrier × X.carrier
  xl p := (X.xl p).prodMap (X.xl p) + eps k i j p • bfunOp i j X
  xr p := (X.xr p).prodMap (X.xr p)
  xl_comm p q := by
    have h : Commute ((X.xl p).prodMap (X.xl p) + eps k i j p • bfunOp i j X)
        ((X.xl q).prodMap (X.xl q) + eps k i j q • bfunOp i j X) := by
      refine Commute.add_left (Commute.add_right (prodMap_xl_commute p q X) ?_)
        (Commute.add_right ?_ ?_)
      · exact (bfunOp_commute i j p X).smul_right _
      · exact ((bfunOp_commute i j q X).symm).smul_left _
      · exact ((Commute.refl (bfunOp i j X)).smul_right _).smul_left _
    exact h
  xr_comm p q := by
    ext x <;> simp [X.xr_comm_apply p q]
  xl_xr_comm p q := by
    ext x <;> simp [bfunOp, X.xl_xr_comm_apply]
  piece a b := (X.piece (a + 1) b).prod (X.piece (a - 1) b)
  isInternal := Internal.isInternal_prod (fun p : ℤ × ℤ => X.piece (p.1 + 1) p.2)
    (fun p : ℤ × ℤ => X.piece (p.1 - 1) p.2)
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => X.piece p.1 p.2) X.isInternal
      ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), fun p => by simp, fun p => by simp⟩)
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => X.piece p.1 p.2) X.isInternal
      ⟨fun p => (p.1 - 1, p.2), fun p => (p.1 + 1, p.2), fun p => by simp, fun p => by simp⟩)
  xl_mem p a b m hm := by
    obtain ⟨h1, h2⟩ := hm
    have e1 : a + 1 + 2 = a + 2 + 1 := by ring
    have e2 : a - 1 + 2 = a + 2 - 1 := by ring
    have e3 : a - 1 + 2 + 2 = a + 2 + 1 := by ring
    have e4 : a + 1 = a + 2 - 1 := by ring
    have h3 := X.xl_mem p _ _ _ h1
    have h4 := X.xl_mem i _ _ _ h1
    have h5 := X.xl_mem i _ _ _ (X.xl_mem j _ _ _ h2)
    have h6 := X.xl_mem p _ _ _ h2
    have h7 := X.xl_mem j _ _ _ h2
    rw [e1] at h3 h4
    rw [e3] at h5
    rw [e2] at h6 h7
    rw [e4] at h1
    refine ⟨?_, ?_⟩
    · simp only [bfunOp, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.prod_apply, Prod.fst_add, Prod.smul_fst]
      exact add_mem h3 (Submodule.smul_mem _ _ (sub_mem (neg_mem h4) h5))
    · simp only [bfunOp, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.prod_apply, Prod.snd_add, Prod.smul_snd]
      exact add_mem h6 (Submodule.smul_mem _ _ (add_mem h1 h7))
  xr_mem p a b m hm := by
    obtain ⟨h1, h2⟩ := hm
    have e1 : a + 1 + 2 = a + 2 + 1 := by ring
    have e2 : a - 1 + 2 = a + 2 - 1 := by ring
    have h3 := X.xr_mem p _ _ _ h1
    have h4 := X.xr_mem p _ _ _ h2
    rw [e1] at h3
    rw [e2] at h4
    exact ⟨h3, h4⟩
  d := X.d.prodMap X.d
  d_xl p := by
    ext x <;> simp [bfunOp, X.d_xl_apply]
  d_xr p := by
    ext x <;> simp [X.d_xr_apply]
  d_mem a b m hm := ⟨X.d_mem _ _ _ hm.1, X.d_mem _ _ _ hm.2⟩
  d_comp_d := by
    ext x <;> simp [X.d_d_apply]

namespace Bfun

variable {i j : Fin n} {X : BimoduleComplex k n}

/-- The coefficient of `1 ⊗ 1`. -/
def fst : (Bfun i j X).carrier →ₗ[k] X.carrier := LinearMap.fst k X.carrier X.carrier

/-- The coefficient of `x_i ⊗ 1`. -/
def snd : (Bfun i j X).carrier →ₗ[k] X.carrier := LinearMap.snd k X.carrier X.carrier

/-- The map `x ↦ (1 ⊗ 1) ⊗ x`. -/
def inl : X.carrier →ₗ[k] (Bfun i j X).carrier := LinearMap.inl k X.carrier X.carrier

/-- The map `x ↦ (x_i ⊗ 1) ⊗ x`. -/
def inr : X.carrier →ₗ[k] (Bfun i j X).carrier := LinearMap.inr k X.carrier X.carrier

/-- Two elements of `Bfun i j X` with the same two coefficients are equal. -/
theorem ext {u v : (Bfun i j X).carrier} (h1 : fst u = fst v) (h2 : snd u = snd v) : u = v :=
  Prod.ext h1 h2

/-- The coefficient of `1 ⊗ 1` in `(1 ⊗ 1) ⊗ x` is `x`. -/
@[simp]
theorem fst_inl (x : X.carrier) : fst (inl x : (Bfun i j X).carrier) = x := rfl

/-- The coefficient of `1 ⊗ 1` in `(x_i ⊗ 1) ⊗ x` is zero. -/
@[simp]
theorem fst_inr (x : X.carrier) : fst (inr x : (Bfun i j X).carrier) = 0 := rfl

/-- The coefficient of `x_i ⊗ 1` in `(1 ⊗ 1) ⊗ x` is zero. -/
@[simp]
theorem snd_inl (x : X.carrier) : snd (inl x : (Bfun i j X).carrier) = 0 := rfl

/-- The coefficient of `x_i ⊗ 1` in `(x_i ⊗ 1) ⊗ x` is `x`. -/
@[simp]
theorem snd_inr (x : X.carrier) : snd (inr x : (Bfun i j X).carrier) = x := rfl

/-- The coefficient of `1 ⊗ 1` after left multiplication by the `p`-th variable on `Bfun i j X`. -/
theorem fst_xl (p : Fin n) (u : (Bfun i j X).carrier) :
    fst ((Bfun i j X).xl p u) =
      X.xl p (fst u) + eps k i j p • (-X.xl i (fst u) - X.xl i (X.xl j (snd u))) := rfl

/-- The coefficient of `x_i ⊗ 1` after left multiplication by the `p`-th variable on `Bfun i j
X`. -/
theorem snd_xl (p : Fin n) (u : (Bfun i j X).carrier) :
    snd ((Bfun i j X).xl p u) = X.xl p (snd u) + eps k i j p • (fst u + X.xl j (snd u)) := rfl

/-- The right multiplications of `Bfun i j X` act on the coefficient of `1 ⊗ 1` through those of
`X`. -/
theorem fst_xr (p : Fin n) (u : (Bfun i j X).carrier) :
    fst ((Bfun i j X).xr p u) = X.xr p (fst u) := rfl

/-- The right multiplications of `Bfun i j X` act on the coefficient of `x_i ⊗ 1` through those
of `X`. -/
theorem snd_xr (p : Fin n) (u : (Bfun i j X).carrier) :
    snd ((Bfun i j X).xr p u) = X.xr p (snd u) := rfl

/-- The differential of `Bfun i j X` acts on the coefficient of `1 ⊗ 1` through that of `X`. -/
theorem fst_d (u : (Bfun i j X).carrier) : fst ((Bfun i j X).d u) = X.d (fst u) := rfl

/-- The differential of `Bfun i j X` acts on the coefficient of `x_i ⊗ 1` through that of `X`. -/
theorem snd_d (u : (Bfun i j X).carrier) : snd ((Bfun i j X).d u) = X.d (snd u) := rfl

/-- An element of `Bfun i j X` has bidegree `(a, b)` exactly when its coefficient of `1 ⊗ 1` has
bidegree `(a + 1, b)` and its coefficient of `x_i ⊗ 1` has bidegree `(a - 1, b)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (Bfun i j X).carrier) :
    u ∈ (Bfun i j X).piece a b ↔ fst u ∈ X.piece (a + 1) b ∧ snd u ∈ X.piece (a - 1) b :=
  Iff.rfl

/-- The coefficient of `1 ⊗ 1` is a map of right modules of bidegree `(1, 0)`. -/
theorem fst_isRHom : IsRHom (Bfun i j X) X 1 0 (fst : (Bfun i j X).carrier →ₗ[k] X.carrier) where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero]
    exact hu.1

/-- The coefficient of `x_i ⊗ 1` is a map of right modules of bidegree `(-1, 0)`. -/
theorem snd_isRHom :
    IsRHom (Bfun i j X) X (-1) 0 (snd : (Bfun i j X).carrier →ₗ[k] X.carrier) where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero, ← sub_eq_add_neg]
    exact hu.2

/-- The map `x ↦ (1 ⊗ 1) ⊗ x` is a map of right modules of bidegree `(-1, 0)`. -/
theorem inl_isRHom :
    IsRHom X (Bfun i j X) (-1) 0 (inl : X.carrier →ₗ[k] (Bfun i j X).carrier) where
  xr p x := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inl, fst_inl]
    · rw [snd_xr, snd_inl, snd_inl, map_zero]
  mem p q x hx := by
    rw [add_zero, mem_piece_iff, fst_inl, snd_inl]
    refine ⟨?_, zero_mem _⟩
    have e : p + -1 + 1 = p := by ring
    rw [e]
    exact hx

/-- The map `x ↦ (x_i ⊗ 1) ⊗ x` is a map of right modules of bidegree `(1, 0)`. -/
theorem inr_isRHom :
    IsRHom X (Bfun i j X) 1 0 (inr : X.carrier →ₗ[k] (Bfun i j X).carrier) where
  xr p x := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inr, fst_inr, map_zero]
    · rw [snd_xr, snd_inr, snd_inr]
  mem p q x hx := by
    rw [add_zero, mem_piece_iff, fst_inr, snd_inr]
    refine ⟨zero_mem _, ?_⟩
    have e : p + 1 - 1 = p := by ring
    rw [e]
    exact hx

end Bfun

end Bfun

section Rouquier

variable (i j : Fin n) (X : BimoduleComplex k n)

/-- The model of the multiplication map `(R ⊗_{R^s} R)(1) ⊗ X → X(1)` is a map of right modules
of bidegree `(0, 1)`. -/
theorem fpMap_isRHom : IsRHom (Bfun i j X) (shift (-1) 1 X) 0 1
    (shiftIn (-1) 1 X ∘ₗ (Bfun.fst + X.xl i ∘ₗ Bfun.snd)) :=
  ((shiftIn_isRHom (-1) 1 X).comp (Bfun.fst_isRHom.add
    (((IsRHom.xl X i).comp Bfun.snd_isRHom).congr_deg (by norm_num) (by norm_num)))).congr_deg
    (by norm_num) (by norm_num)

/-- The model of the multiplication map `(R ⊗_{R^s} R)(1) ⊗ X → X(1)`. -/
def fpMap : TwistMap (Bfun i j X) (shift (-1) 1 X) where
  toFun := shiftIn (-1) 1 X ∘ₗ (Bfun.fst + X.xl i ∘ₗ Bfun.snd)
  isBimodHom := (fpMap_isRHom i j X).isBimodHom (fun p u => by
    show shiftIn (-1) 1 X (Bfun.fst ((Bfun i j X).xl p u) +
        X.xl i (Bfun.snd ((Bfun i j X).xl p u))) =
      shiftIn (-1) 1 X (X.xl p (Bfun.fst u + X.xl i (Bfun.snd u)))
    rw [Bfun.fst_xl, Bfun.snd_xl]
    congr 1
    simp only [map_add, map_smul, X.xl_comm_apply i p, smul_add, smul_sub, smul_neg]
    abel)
  anti u := by
    show shiftIn (-1) 1 X (Bfun.fst ((Bfun i j X).d u) + X.xl i (Bfun.snd ((Bfun i j X).d u))) +
      shiftIn (-1) 1 X ((((1 : ℤ).negOnePow : ℤ) : k) • X.d (Bfun.fst u + X.xl i (Bfun.snd u))) = 0
    rw [Bfun.fst_d, Bfun.snd_d, ← map_add]
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, map_add, map_neg, X.d_xl_apply]
    abel

/-- The model of the map `X(-1) → (R ⊗_{R^s} R)(1) ⊗ X` is a map of right modules of bidegree
`(0, 1)`. -/
theorem fmMap_isRHom : IsRHom (shift 1 (-1) X) (Bfun i j X) 0 1
    ((-(Bfun.inl ∘ₗ X.xl j) + Bfun.inr) ∘ₗ shiftOut 1 (-1) X) :=
  (((((Bfun.inl_isRHom (i := i) (j := j)).comp (IsRHom.xl X j)).congr_deg (by norm_num)
    (by norm_num)).neg.add Bfun.inr_isRHom).comp (shiftOut_isRHom 1 (-1) X)).congr_deg
    (by norm_num) (by norm_num)

/-- The model of the map `X(-1) → (R ⊗_{R^s} R)(1) ⊗ X`, `x ↦ (x_i ⊗ 1 - 1 ⊗ x_j) ⊗ x`. -/
def fmMap : TwistMap (shift 1 (-1) X) (Bfun i j X) where
  toFun := (-(Bfun.inl ∘ₗ X.xl j) + Bfun.inr) ∘ₗ shiftOut 1 (-1) X
  isBimodHom := (fmMap_isRHom i j X).isBimodHom (fun p u => by
    refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_xl]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.neg_apply, map_add, map_neg, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl,
        Bfun.snd_inr, shiftOut_xl, X.xl_comm_apply j p]
      simp
    · rw [Bfun.snd_xl]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.neg_apply, map_add, map_neg, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl,
        Bfun.snd_inr, shiftOut_xl]
      simp)
  anti u := by
    refine Bfun.ext ?_ ?_
    · simp only [map_add, Bfun.fst_d]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.neg_apply, map_add, map_neg, Bfun.fst_inl, Bfun.fst_inr, shiftOut_d]
      simp [X.d_xl_apply]
    · simp only [map_add, Bfun.snd_d]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.neg_apply, map_add, map_neg, Bfun.snd_inl, Bfun.snd_inr, shiftOut_d]
      simp

/-- The explicit model of `F(σ) ⊗ X`, where `F(σ) = (B → R(1))` is the Rouquier complex of the
positive crossing for the transposition of `i` and `j`. -/
def Fp : BimoduleComplex k n := twist (Bfun i j X) (shift (-1) 1 X) (fpMap i j X)

/-- The explicit model of `F(σ⁻¹) ⊗ X`, where `F(σ⁻¹) = (R(-1) → B)` is the Rouquier complex of
the negative crossing for the transposition of `i` and `j`. -/
def Fm : BimoduleComplex k n := twist (shift 1 (-1) X) (Bfun i j X) (fmMap i j X)

end Rouquier

namespace Fp

variable (i j : Fin n) {X : BimoduleComplex k n}

/-- The coefficient of `1 ⊗ 1` in the first term of `Fp i j X`. -/
def p0 : (Fp i j X).carrier →ₗ[k] X.carrier := Bfun.fst ∘ₗ twist.fst

/-- The coefficient of `x_i ⊗ 1` in the first term of `Fp i j X`. -/
def p1 : (Fp i j X).carrier →ₗ[k] X.carrier := Bfun.snd ∘ₗ twist.fst

/-- The component in the second term of `Fp i j X`. -/
def p2 : (Fp i j X).carrier →ₗ[k] X.carrier := shiftOut (-1) 1 X ∘ₗ twist.snd

/-- The inclusion of the coefficients of `1 ⊗ 1` in the first term of `Fp i j X`. -/
def i0 : X.carrier →ₗ[k] (Fp i j X).carrier := twist.inl ∘ₗ Bfun.inl

/-- The inclusion of the coefficients of `x_i ⊗ 1` in the first term of `Fp i j X`. -/
def i1 : X.carrier →ₗ[k] (Fp i j X).carrier := twist.inl ∘ₗ Bfun.inr

/-- The inclusion of the second term of `Fp i j X`. -/
def i2 : X.carrier →ₗ[k] (Fp i j X).carrier := twist.inr ∘ₗ shiftIn (-1) 1 X

variable {i j}

/-- Two elements of `Fp i j X` with the same three components are equal. -/
theorem ext {u v : (Fp i j X).carrier} (h0 : p0 i j u = p0 i j v) (h1 : p1 i j u = p1 i j v)
    (h2 : p2 i j u = p2 i j v) : u = v :=
  twist.ext (Bfun.ext h0 h1) h2

variable (i j)

/-- The component `p0` of the inclusion `i0` into `Fp i j X` is the identity. -/
theorem p0_i0 (x : X.carrier) : p0 i j (i0 i j x) = x := by rfl

/-- The component `p0` of the inclusion `i1` into `Fp i j X` is zero. -/
theorem p0_i1 (x : X.carrier) : p0 i j (i1 i j x) = 0 := by rfl

/-- The component `p0` of the inclusion `i2` into `Fp i j X` is zero. -/
theorem p0_i2 (x : X.carrier) : p0 i j (i2 i j x) = 0 := by rfl

/-- The component `p1` of the inclusion `i0` into `Fp i j X` is zero. -/
theorem p1_i0 (x : X.carrier) : p1 i j (i0 i j x) = 0 := by rfl

/-- The component `p1` of the inclusion `i1` into `Fp i j X` is the identity. -/
theorem p1_i1 (x : X.carrier) : p1 i j (i1 i j x) = x := by rfl

/-- The component `p1` of the inclusion `i2` into `Fp i j X` is zero. -/
theorem p1_i2 (x : X.carrier) : p1 i j (i2 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i0` into `Fp i j X` is zero. -/
theorem p2_i0 (x : X.carrier) : p2 i j (i0 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i1` into `Fp i j X` is zero. -/
theorem p2_i1 (x : X.carrier) : p2 i j (i1 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i2` into `Fp i j X` is the identity. -/
theorem p2_i2 (x : X.carrier) : p2 i j (i2 i j x) = x := by rfl

/-- The component `p0` after left multiplication by the `p`-th variable on `Fp i j X`. -/
theorem p0_xl (p : Fin n) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).xl p u) = X.xl p (p0 i j u) +
      eps k i j p • (-X.xl i (p0 i j u) - X.xl i (X.xl j (p1 i j u))) := by rfl

/-- The component `p1` after left multiplication by the `p`-th variable on `Fp i j X`. -/
theorem p1_xl (p : Fin n) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).xl p u) = X.xl p (p1 i j u) +
      eps k i j p • (p0 i j u + X.xl j (p1 i j u)) := by rfl

/-- On the component `p2` of `Fp i j X` the left multiplications are those of `X`. -/
theorem p2_xl (p : Fin n) (u : (Fp i j X).carrier) :
    p2 i j ((Fp i j X).xl p u) = X.xl p (p2 i j u) := by rfl

variable {i j}

/-- The component `p0` after left multiplication by the `i`-th variable on `Fp i j X`, for `i ≠
j`. -/
theorem p0_xl_left (h : i ≠ j) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).xl i u) = -X.xl i (X.xl j (p1 i j u)) := by
  rw [p0_xl, eps_left h, one_smul]
  abel

/-- The component `p1` after left multiplication by the `i`-th variable on `Fp i j X`, for `i ≠
j`. -/
theorem p1_xl_left (h : i ≠ j) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).xl i u) = X.xl i (p1 i j u) + p0 i j u + X.xl j (p1 i j u) := by
  rw [p1_xl, eps_left h, one_smul]
  abel

/-- The component `p0` after left multiplication by the `j`-th variable on `Fp i j X`, for `i ≠
j`. -/
theorem p0_xl_right (h : i ≠ j) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).xl j u) =
      X.xl j (p0 i j u) + X.xl i (p0 i j u) + X.xl i (X.xl j (p1 i j u)) := by
  rw [p0_xl, eps_right h, neg_smul, one_smul]
  abel

/-- The component `p1` after left multiplication by the `j`-th variable on `Fp i j X`, for `i ≠
j`. -/
theorem p1_xl_right (h : i ≠ j) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).xl j u) = -p0 i j u := by
  rw [p1_xl, eps_right h, neg_smul, one_smul]
  abel

/-- On the component `p0` of `Fp i j X`, a variable other than the `i`-th and the `j`-th acts on
the left as on `X`. -/
theorem p0_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).xl p u) = X.xl p (p0 i j u) := by
  rw [p0_xl, eps_of_ne hi hj, zero_smul, add_zero]

/-- On the component `p1` of `Fp i j X`, a variable other than the `i`-th and the `j`-th acts on
the left as on `X`. -/
theorem p1_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).xl p u) = X.xl p (p1 i j u) := by
  rw [p1_xl, eps_of_ne hi hj, zero_smul, add_zero]

variable (i j)

/-- The differential of `Fp i j X` acts on the component `p0` through that of `X`. -/
theorem p0_d (u : (Fp i j X).carrier) : p0 i j ((Fp i j X).d u) = X.d (p0 i j u) := by rfl

/-- The differential of `Fp i j X` acts on the component `p1` through that of `X`. -/
theorem p1_d (u : (Fp i j X).carrier) : p1 i j ((Fp i j X).d u) = X.d (p1 i j u) := by rfl

/-- The component `p2` of the differential of `Fp i j X`: the multiplication map applied to the
first term, minus the differential of `X`. -/
theorem p2_d (u : (Fp i j X).carrier) :
    p2 i j ((Fp i j X).d u) = p0 i j u + X.xl i (p1 i j u) - X.d (p2 i j u) := by
  show (p0 i j u + X.xl i (p1 i j u)) + (((1 : ℤ).negOnePow : ℤ) : k) • X.d (p2 i j u) = _
  simp [sub_eq_add_neg]

/-- The right multiplications of `Fp i j X` act on the component `p0` through those of `X`. -/
theorem p0_xr (p : Fin n) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).xr p u) = X.xr p (p0 i j u) := by rfl

/-- The right multiplications of `Fp i j X` act on the component `p1` through those of `X`. -/
theorem p1_xr (p : Fin n) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).xr p u) = X.xr p (p1 i j u) := by rfl

/-- The right multiplications of `Fp i j X` act on the component `p2` through those of `X`. -/
theorem p2_xr (p : Fin n) (u : (Fp i j X).carrier) :
    p2 i j ((Fp i j X).xr p u) = X.xr p (p2 i j u) := by rfl

/-- An element of `Fp i j X` has bidegree `(a, b)` exactly when its three components have
bidegrees `(a + 1, b)`, `(a - 1, b)` and `(a + 1, b - 1)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (Fp i j X).carrier) :
    u ∈ (Fp i j X).piece a b ↔ p0 i j u ∈ X.piece (a + 1) b ∧ p1 i j u ∈ X.piece (a - 1) b ∧
      p2 i j u ∈ X.piece (a - -1) (b - 1) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map into `Fp i j X` with the given three components. -/
def lift (a b c : V →ₗ[k] X.carrier) : V →ₗ[k] (Fp i j X).carrier :=
  LinearMap.prod (LinearMap.prod a b) (shiftIn (-1) 1 X ∘ₗ c)

/-- The component `p0` of the map into `Fp i j X` with three given components is the first of
them. -/
theorem p0_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p0 i j (lift i j a b c v) = a v := by rfl

/-- The component `p1` of the map into `Fp i j X` with three given components is the second of
them. -/
theorem p1_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p1 i j (lift i j a b c v) = b v := by rfl

/-- The component `p2` of the map into `Fp i j X` with three given components is the third of
them. -/
theorem p2_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p2 i j (lift i j a b c v) = c v := by rfl

end Lift

/-- The map into `Fp i j X` with three given components is a map of right modules of bidegree
`(α, β)` when the components are maps of right modules of bidegrees `(α + 1, β)`, `(α - 1, β)`
and `(α + 1, β - 1)`. -/
theorem lift_isRHom {M : BimoduleComplex k n} {α β : ℤ} {a b c : M.carrier →ₗ[k] X.carrier}
    (ha : IsRHom M X (α + 1) β a) (hb : IsRHom M X (α - 1) β b)
    (hc : IsRHom M X (α + 1) (β - 1) c) : IsRHom M (Fp i j X) α β (lift i j a b c) where
  xr p m := by
    refine ext ?_ ?_ ?_
    · rw [p0_xr, p0_lift, p0_lift, ha.xr]
    · rw [p1_xr, p1_lift, p1_lift, hb.xr]
    · rw [p2_xr, p2_lift, p2_lift, hc.xr]
  mem p q m hm := by
    rw [mem_piece_iff, p0_lift, p1_lift, p2_lift]
    refine ⟨?_, ?_, ?_⟩
    · have h := ha.mem p q m hm
      rw [← add_assoc] at h
      exact h
    · have h := hb.mem p q m hm
      rw [← add_sub_assoc] at h
      exact h
    · have h := hc.mem p q m hm
      have e1 : p + α - -1 = p + (α + 1) := by ring
      have e2 : q + β - 1 = q + (β - 1) := by ring
      rw [e1, e2]
      exact h

/-- The component `p0` of `Fp i j X` is a map of right modules of bidegree `(1, 0)`. -/
theorem p0_isRHom : IsRHom (Fp i j X) X 1 0 (p0 i j) :=
  (Bfun.fst_isRHom.comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p1` of `Fp i j X` is a map of right modules of bidegree `(-1, 0)`. -/
theorem p1_isRHom : IsRHom (Fp i j X) X (-1) 0 (p1 i j) :=
  (Bfun.snd_isRHom.comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p2` of `Fp i j X` is a map of right modules of bidegree `(1, -1)`. -/
theorem p2_isRHom : IsRHom (Fp i j X) X 1 (-1) (p2 i j) :=
  ((shiftOut_isRHom (-1) 1 X).comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

end Fp

namespace Fm

variable (i j : Fin n) {X : BimoduleComplex k n}

/-- The component in the first term of `Fm i j X`. -/
def p0 : (Fm i j X).carrier →ₗ[k] X.carrier := shiftOut 1 (-1) X ∘ₗ twist.fst

/-- The coefficient of `1 ⊗ 1` in the second term of `Fm i j X`. -/
def p1 : (Fm i j X).carrier →ₗ[k] X.carrier := Bfun.fst ∘ₗ twist.snd

/-- The coefficient of `x_i ⊗ 1` in the second term of `Fm i j X`. -/
def p2 : (Fm i j X).carrier →ₗ[k] X.carrier := Bfun.snd ∘ₗ twist.snd

/-- The inclusion of the first term of `Fm i j X`. -/
def i0 : X.carrier →ₗ[k] (Fm i j X).carrier := twist.inl ∘ₗ shiftIn 1 (-1) X

/-- The inclusion of the coefficients of `1 ⊗ 1` in the second term of `Fm i j X`. -/
def i1 : X.carrier →ₗ[k] (Fm i j X).carrier := twist.inr ∘ₗ Bfun.inl

/-- The inclusion of the coefficients of `x_i ⊗ 1` in the second term of `Fm i j X`. -/
def i2 : X.carrier →ₗ[k] (Fm i j X).carrier := twist.inr ∘ₗ Bfun.inr

variable {i j}

/-- Two elements of `Fm i j X` with the same three components are equal. -/
theorem ext {u v : (Fm i j X).carrier} (h0 : p0 i j u = p0 i j v) (h1 : p1 i j u = p1 i j v)
    (h2 : p2 i j u = p2 i j v) : u = v :=
  twist.ext h0 (Bfun.ext h1 h2)

variable (i j)

/-- The component `p0` of the inclusion `i0` into `Fm i j X` is the identity. -/
theorem p0_i0 (x : X.carrier) : p0 i j (i0 i j x) = x := by rfl

/-- The component `p0` of the inclusion `i1` into `Fm i j X` is zero. -/
theorem p0_i1 (x : X.carrier) : p0 i j (i1 i j x) = 0 := by rfl

/-- The component `p0` of the inclusion `i2` into `Fm i j X` is zero. -/
theorem p0_i2 (x : X.carrier) : p0 i j (i2 i j x) = 0 := by rfl

/-- The component `p1` of the inclusion `i0` into `Fm i j X` is zero. -/
theorem p1_i0 (x : X.carrier) : p1 i j (i0 i j x) = 0 := by rfl

/-- The component `p1` of the inclusion `i1` into `Fm i j X` is the identity. -/
theorem p1_i1 (x : X.carrier) : p1 i j (i1 i j x) = x := by rfl

/-- The component `p1` of the inclusion `i2` into `Fm i j X` is zero. -/
theorem p1_i2 (x : X.carrier) : p1 i j (i2 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i0` into `Fm i j X` is zero. -/
theorem p2_i0 (x : X.carrier) : p2 i j (i0 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i1` into `Fm i j X` is zero. -/
theorem p2_i1 (x : X.carrier) : p2 i j (i1 i j x) = 0 := by rfl

/-- The component `p2` of the inclusion `i2` into `Fm i j X` is the identity. -/
theorem p2_i2 (x : X.carrier) : p2 i j (i2 i j x) = x := by rfl

/-- On the component `p0` of `Fm i j X` the left multiplications are those of `X`. -/
theorem p0_xl (p : Fin n) (u : (Fm i j X).carrier) :
    p0 i j ((Fm i j X).xl p u) = X.xl p (p0 i j u) := by rfl

/-- The component `p1` after left multiplication by the `p`-th variable on `Fm i j X`. -/
theorem p1_xl (p : Fin n) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).xl p u) = X.xl p (p1 i j u) +
      eps k i j p • (-X.xl i (p1 i j u) - X.xl i (X.xl j (p2 i j u))) := by rfl

/-- The component `p2` after left multiplication by the `p`-th variable on `Fm i j X`. -/
theorem p2_xl (p : Fin n) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).xl p u) = X.xl p (p2 i j u) +
      eps k i j p • (p1 i j u + X.xl j (p2 i j u)) := by rfl

variable {i j}

/-- The component `p1` after left multiplication by the `i`-th variable on `Fm i j X`, for `i ≠
j`. -/
theorem p1_xl_left (h : i ≠ j) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).xl i u) = -X.xl i (X.xl j (p2 i j u)) := by
  rw [p1_xl, eps_left h, one_smul]
  abel

/-- The component `p2` after left multiplication by the `i`-th variable on `Fm i j X`, for `i ≠
j`. -/
theorem p2_xl_left (h : i ≠ j) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).xl i u) = X.xl i (p2 i j u) + p1 i j u + X.xl j (p2 i j u) := by
  rw [p2_xl, eps_left h, one_smul]
  abel

/-- The component `p1` after left multiplication by the `j`-th variable on `Fm i j X`, for `i ≠
j`. -/
theorem p1_xl_right (h : i ≠ j) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).xl j u) =
      X.xl j (p1 i j u) + X.xl i (p1 i j u) + X.xl i (X.xl j (p2 i j u)) := by
  rw [p1_xl, eps_right h, neg_smul, one_smul]
  abel

/-- The component `p2` after left multiplication by the `j`-th variable on `Fm i j X`, for `i ≠
j`. -/
theorem p2_xl_right (h : i ≠ j) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).xl j u) = -p1 i j u := by
  rw [p2_xl, eps_right h, neg_smul, one_smul]
  abel

/-- On the component `p1` of `Fm i j X`, a variable other than the `i`-th and the `j`-th acts on
the left as on `X`. -/
theorem p1_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).xl p u) = X.xl p (p1 i j u) := by
  rw [p1_xl, eps_of_ne hi hj, zero_smul, add_zero]

/-- On the component `p2` of `Fm i j X`, a variable other than the `i`-th and the `j`-th acts on
the left as on `X`. -/
theorem p2_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).xl p u) = X.xl p (p2 i j u) := by
  rw [p2_xl, eps_of_ne hi hj, zero_smul, add_zero]

variable (i j)

/-- The component `p0` of the differential of `Fm i j X` is minus the differential of `X`. -/
theorem p0_d (u : (Fm i j X).carrier) : p0 i j ((Fm i j X).d u) = -X.d (p0 i j u) := by
  show (((-1 : ℤ).negOnePow : ℤ) : k) • X.d (p0 i j u) = _
  simp

/-- The component `p1` of the differential of `Fm i j X`: the differential of `X` minus the left
multiplication by the `j`-th variable applied to the first term. -/
theorem p1_d (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).d u) = -X.xl j (p0 i j u) + X.d (p1 i j u) := by
  show (-X.xl j (p0 i j u) + 0) + X.d (p1 i j u) = _
  rw [add_zero]

/-- The component `p2` of the differential of `Fm i j X`: the differential of `X` plus the first
term. -/
theorem p2_d (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).d u) = p0 i j u + X.d (p2 i j u) := by
  show (-(0 : X.carrier) + p0 i j u) + X.d (p2 i j u) = _
  rw [neg_zero, zero_add]

/-- The right multiplications of `Fm i j X` act on the component `p0` through those of `X`. -/
theorem p0_xr (p : Fin n) (u : (Fm i j X).carrier) :
    p0 i j ((Fm i j X).xr p u) = X.xr p (p0 i j u) := by rfl

/-- The right multiplications of `Fm i j X` act on the component `p1` through those of `X`. -/
theorem p1_xr (p : Fin n) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).xr p u) = X.xr p (p1 i j u) := by rfl

/-- The right multiplications of `Fm i j X` act on the component `p2` through those of `X`. -/
theorem p2_xr (p : Fin n) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).xr p u) = X.xr p (p2 i j u) := by rfl

/-- An element of `Fm i j X` has bidegree `(a, b)` exactly when its three components have
bidegrees `(a - 1, b + 1)`, `(a + 1, b)` and `(a - 1, b)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (Fm i j X).carrier) :
    u ∈ (Fm i j X).piece a b ↔ p0 i j u ∈ X.piece (a - 1) (b - -1) ∧
      p1 i j u ∈ X.piece (a + 1) b ∧ p2 i j u ∈ X.piece (a - 1) b :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map into `Fm i j X` with the given three components. -/
def lift (a b c : V →ₗ[k] X.carrier) : V →ₗ[k] (Fm i j X).carrier :=
  LinearMap.prod (shiftIn 1 (-1) X ∘ₗ a) (LinearMap.prod b c)

/-- The component `p0` of the map into `Fm i j X` with three given components is the first of
them. -/
theorem p0_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p0 i j (lift i j a b c v) = a v := by rfl

/-- The component `p1` of the map into `Fm i j X` with three given components is the second of
them. -/
theorem p1_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p1 i j (lift i j a b c v) = b v := by rfl

/-- The component `p2` of the map into `Fm i j X` with three given components is the third of
them. -/
theorem p2_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p2 i j (lift i j a b c v) = c v := by rfl

end Lift

/-- The map into `Fm i j X` with three given components is a map of right modules of bidegree
`(α, β)` when the components are maps of right modules of bidegrees `(α - 1, β + 1)`, `(α + 1,
β)` and `(α - 1, β)`. -/
theorem lift_isRHom {M : BimoduleComplex k n} {α β : ℤ} {a b c : M.carrier →ₗ[k] X.carrier}
    (ha : IsRHom M X (α - 1) (β + 1) a) (hb : IsRHom M X (α + 1) β b)
    (hc : IsRHom M X (α - 1) β c) : IsRHom M (Fm i j X) α β (lift i j a b c) where
  xr p m := by
    refine ext ?_ ?_ ?_
    · rw [p0_xr, p0_lift, p0_lift, ha.xr]
    · rw [p1_xr, p1_lift, p1_lift, hb.xr]
    · rw [p2_xr, p2_lift, p2_lift, hc.xr]
  mem p q m hm := by
    rw [mem_piece_iff, p0_lift, p1_lift, p2_lift]
    refine ⟨?_, ?_, ?_⟩
    · have h := ha.mem p q m hm
      have e1 : p + α - 1 = p + (α - 1) := by ring
      have e2 : q + β - -1 = q + (β + 1) := by ring
      rw [e1, e2]
      exact h
    · have h := hb.mem p q m hm
      rw [← add_assoc] at h
      exact h
    · have h := hc.mem p q m hm
      rw [← add_sub_assoc] at h
      exact h

/-- The component `p0` of `Fm i j X` is a map of right modules of bidegree `(-1, 1)`. -/
theorem p0_isRHom : IsRHom (Fm i j X) X (-1) 1 (p0 i j) :=
  ((shiftOut_isRHom 1 (-1) X).comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p1` of `Fm i j X` is a map of right modules of bidegree `(1, 0)`. -/
theorem p1_isRHom : IsRHom (Fm i j X) X 1 0 (p1 i j) :=
  (Bfun.fst_isRHom.comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p2` of `Fm i j X` is a map of right modules of bidegree `(-1, 0)`. -/
theorem p2_isRHom : IsRHom (Fm i j X) X (-1) 0 (p2 i j) :=
  (Bfun.snd_isRHom.comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

end Fm

section Regular

/-- An element of the regular bimodule, as a polynomial. -/
def toPoly : (regular k n).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  (ofPoly (k := k) (n := n)).symm.toLinearMap

/-- An element of the regular bimodule is determined by its polynomial. -/
theorem toPoly_injective : Function.Injective (toPoly (k := k) (n := n)) :=
  (ofPoly (k := k) (n := n)).symm.injective

/-- On the regular bimodule, left multiplication by the `p`-th variable is multiplication by `X
p`. -/
theorem toPoly_xl (p : Fin n) (f : (regular k n).carrier) :
    toPoly ((regular k n).xl p f) = MvPolynomial.X p * toPoly f := by rfl

/-- The differential of the regular bimodule is zero. -/
theorem toPoly_d (f : (regular k n).carrier) :
    toPoly ((regular k n).d f) = (0 : MvPolynomial (Fin n) k) := by rfl

end Regular

end BimoduleComplex

end Soergel
