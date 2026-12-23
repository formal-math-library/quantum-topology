import Canon.Lemmas.ModularData.FormalCodegree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The numerical data of a braided spherical fusion category and of its centre

The theorems of `Canon.Lemmas.ModularData.FormalCodegree` take a long list of hypotheses: a
commutative fusion rule `N` on a label set `I` (the classes of simple objects of a braided
spherical fusion category), the modular data `M`, `S`, `dJ` of its Drinfeld centre on a second
label set `J`, the multiplicities `Fm` of the forgetful functor and the embedding `g : I → J`
given by the braiding.  This file bundles them, together with the dimension function `d` of the
category, in one proposition `ModularData.IsCenterData`, and moves such data along homomorphisms
of fields:

* `IsCenterData.map`: the image of centre data under a homomorphism of fields;
* `IsCenterData.of_map`: data whose image under a homomorphism of fields is centre data is
  centre data;
* `IsCenterData.exists_complex`: centre data over a field of characteristic zero have algebraic
  entries, hence come from centre data over a subfield that embeds in the complex numbers.
-/

namespace ModularData

open Finset

/-- Numerical data of a braided spherical fusion category with classes of simple objects `I`
and of its Drinfeld centre with classes `J`: the fusion rule `N`, duality `dual`, unit `one` and
dimension function `d` of the category; the fusion rule `M`, duality `dualJ`, unit `oneJ`,
`S`-matrix `S` and dimension function `dJ` of the centre; the multiplicities `Fm z x` of the
simple object `x` in the underlying object of the simple object `z` of the centre; the
embedding `g` of the classes of the category in those of the centre. -/
structure IsCenterData {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field k] (N : I → I → I → ℕ) (dual : I → I) (one : I) (d : I → k)
    (M : J → J → J → ℕ) (dualJ : J → J) (oneJ : J) (S : Matrix J J k) (dJ : J → k)
    (Fm : J → I → ℕ) (g : I → J) : Prop where
  /-- The duality of the category is an involution. -/
  hdual : Function.Involutive dual
  /-- The unit occurs once in the product of a label with its dual. -/
  hN1 : ∀ y, N y (dual y) one = 1
  /-- Frobenius reciprocity. -/
  hfrob : ∀ x y z, N x y z = N z (dual y) x
  /-- The fusion rule is commutative. -/
  hcomm : ∀ x y z, N x y z = N y x z
  /-- The dimension function is multiplicative. -/
  hd : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z
  /-- The unit has dimension one. -/
  hd1 : d one = 1
  /-- Dual labels have the same dimension. -/
  hddual : ∀ x, d (dual x) = d x
  /-- The `S`-matrix of the centre is invertible. -/
  hdet : IsUnit S.det
  /-- The duality of the centre is an involution. -/
  hdualJ : Function.Involutive dualJ
  /-- The unit of the centre occurs once in the product of a label with its dual. -/
  hM1 : ∀ y, M y (dualJ y) oneJ = 1
  /-- Frobenius reciprocity in the centre. -/
  hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x
  /-- The fusion rule of the centre is commutative. -/
  hcommJ : ∀ x y z, M x y z = M y x z
  /-- The rows of the `S`-matrix are multiplicative, up to the dimension. -/
  hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w
  /-- The `S`-matrix is symmetric. -/
  hsymm : ∀ x y, S x y = S y x
  /-- The column of the unit is the dimension function. -/
  hone : ∀ x, S x oneJ = dJ x
  /-- The `S`-matrix is invariant under the duality. -/
  hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y
  /-- The dimensions of the centre are not zero. -/
  hdJ : ∀ x, dJ x ≠ 0
  /-- Dual labels of the centre have the same dimension. -/
  hdJdual : ∀ x, dJ (dualJ x) = dJ x
  /-- The unit of the centre has dimension one. -/
  hdJ1 : dJ oneJ = 1
  /-- The unit of the centre lies over the unit. -/
  hFone : Fm oneJ one = 1
  /-- The unit of the centre lies over the unit only. -/
  hFone' : ∀ x, x ≠ one → Fm oneJ x = 0
  /-- The forgetful functor commutes with the dualities. -/
  hFdual : ∀ z x, Fm (dualJ z) (dual x) = Fm z x
  /-- The forgetful functor is monoidal. -/
  hFmul : ∀ z z' x, ∑ w, M z z' w * Fm w x = ∑ x₁, ∑ x₂, Fm z x₁ * Fm z' x₂ * N x₁ x₂ x
  /-- The underlying object of the induction of `x` is the sum of the `t* ⊗ x ⊗ t`. -/
  hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y
  /-- The embedding is injective. -/
  hg : Function.Injective g
  /-- The embedding preserves the unit. -/
  hg1 : g one = oneJ
  /-- The embedding commutes with the dualities. -/
  hgdual : ∀ x, g (dual x) = dualJ (g x)
  /-- The embedding preserves the fusion rule. -/
  hgmul : ∀ x y c, M (g x) (g y) (g c) = N x y c
  /-- The image of the embedding is closed under fusion. -/
  hgmul' : ∀ x y w, w ∉ Set.range g → M (g x) (g y) w = 0
  /-- The underlying object of the image of `x` is `x`. -/
  hFg : ∀ x y, Fm (g x) y = if x = y then 1 else 0
  /-- The forgetful functor preserves dimensions. -/
  hdJF : ∀ z, dJ z = ∑ x, (Fm z x : k) * d x

namespace IsCenterData

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {d : I → k}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J k} {dJ : J → k}
variable {Fm : J → I → ℕ} {g : I → J}

/-- The image of an embedded label has the dimension of the label. -/
theorem dJ_g (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) (x : I) :
    dJ (g x) = d x := by
  rw [h.hdJF, sum_eq_single x (fun y _ hy => by rw [h.hFg, if_neg (Ne.symm hy)]; simp)
    (fun hx => absurd (mem_univ x) hx), h.hFg, if_pos rfl, Nat.cast_one, one_mul]

/-- The dimensions of the category are not zero. -/
theorem d_ne_zero (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) (x : I) : d x ≠ 0 := by
  rw [← h.dJ_g]
  exact h.hdJ _

/-- The dimension of the centre is the square of the dimension of the category. -/
theorem sum_dJ_sq (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) :
    ∑ z, dJ z ^ 2 = (∑ x, d x ^ 2) ^ 2 := by
  have h1 := sum_pushforward_mul_pushforward_dual (k := k) (dualJ := dualJ) h.hdual h.hfrob
    h.hcomm h.hFdual h.hFind h.hd
  have h2 : ∑ x, d x * d (dual x) = ∑ x, d x ^ 2 :=
    sum_congr rfl fun x _ => by rw [h.hddual, sq]
  rw [← h2, ← h1]
  refine sum_congr rfl fun z _ => ?_
  rw [← h.hdJF, ← h.hdJF, h.hdJdual, sq]

/-- **The row of a character.** For centre data and a character `χ` of the fusion rule, the
push-forward of `χ` to the centre is a row `z ↦ S j z / dJ j` of the `S`-matrix of the centre,
and the codegree `∑ x, χ x * χ (dual x)` of `χ` times the dimension of `j` is, up to sign, the
sum of the squares of the dimensions of the category. -/
theorem exists_pushforward_eq_S_div (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    {χ : I → k} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hχ1 : χ one = 1) :
    ∃ j : J, (∀ z, ∑ x, (Fm z x : k) * χ x = S j z / dJ j) ∧
      (∑ x, χ x * χ (dual x)) ^ 2 * dJ j ^ 2 = (∑ x, d x ^ 2) ^ 2 := by
  -- the push-forward of `χ` is a nonzero multiplicative function on the centre
  have hψ1 : ∑ x, (Fm oneJ x : k) * χ x = 1 := by
    rw [sum_eq_single one (fun x _ hx => by rw [h.hFone' x hx, Nat.cast_zero, zero_mul])
      (fun h' => absurd (mem_univ one) h'), h.hFone, Nat.cast_one, one_mul, hχ1]
  have hψ0 : (fun z => ∑ x, (Fm z x : k) * χ x) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 oneJ
    simp only [Pi.zero_apply] at h1
    rw [hψ1] at h1
    exact one_ne_zero h1
  obtain ⟨j, hj⟩ := exists_eq_S_div_of_mul_eq_sum h.hdet h.hdualJ h.hfrobJ h.hcommJ h.hS h.hdJ
    (pushforward_mul_eq_sum h.hFmul hχ) hψ0
  -- the codegree of the row, computed in two ways
  have hcount := sum_pushforward_mul_pushforward_dual (dualJ := dualJ) h.hdual h.hfrob h.hcomm
    h.hFdual h.hFind hχ
  have hrow := sum_S_div_mul_S_dual_div h.hdet h.hdualJ h.hM1 h.hfrobJ h.hcommJ h.hS h.hsymm
    h.hone h.hSdual h.hdJ h.hdJdual h.hdJ1 j
  refine ⟨j, hj, ?_⟩
  rw [← hcount, ← h.sum_dJ_sq, ← eq_div_iff (pow_ne_zero 2 (h.hdJ j)), ← hrow]
  exact sum_congr rfl fun z _ => by rw [hj z, hj (dualJ z)]

/-- The image of centre data under a homomorphism of fields. -/
theorem map {k' : Type*} [Field k'] (f : k →+* k')
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) :
    IsCenterData N dual one (fun x => f (d x)) M dualJ oneJ (S.map f) (fun z => f (dJ z))
      Fm g where
  hdual := h.hdual
  hN1 := h.hN1
  hfrob := h.hfrob
  hcomm := h.hcomm
  hd x y := by
    have := congrArg f (h.hd x y)
    simpa [map_sum, map_mul] using this
  hd1 := by simp [h.hd1]
  hddual x := by simp [h.hddual]
  hdet := by
    have := h.hdet.map f
    rwa [RingHom.map_det] at this
  hdualJ := h.hdualJ
  hM1 := h.hM1
  hfrobJ := h.hfrobJ
  hcommJ := h.hcommJ
  hS x y z := by
    have := congrArg f (h.hS x y z)
    simpa [map_sum, map_mul] using this
  hsymm x y := by simp [h.hsymm x y]
  hone x := by simp [h.hone]
  hSdual x y := by simp [h.hSdual]
  hdJ x := by simpa using h.hdJ x
  hdJdual x := by simp [h.hdJdual]
  hdJ1 := by simp [h.hdJ1]
  hFone := h.hFone
  hFone' := h.hFone'
  hFdual := h.hFdual
  hFmul := h.hFmul
  hFind := h.hFind
  hg := h.hg
  hg1 := h.hg1
  hgdual := h.hgdual
  hgmul := h.hgmul
  hgmul' := h.hgmul'
  hFg := h.hFg
  hdJF z := by
    have := congrArg f (h.hdJF z)
    simpa [map_sum, map_mul] using this

/-- Data whose image under a homomorphism of fields is centre data is centre data. -/
theorem of_map {K : Type*} [Field K] (f : K →+* k) {d₀ : I → K} {S₀ : Matrix J J K}
    {dJ₀ : J → K}
    (h : IsCenterData N dual one (fun x => f (d₀ x)) M dualJ oneJ (S₀.map f)
      (fun z => f (dJ₀ z)) Fm g) :
    IsCenterData N dual one d₀ M dualJ oneJ S₀ dJ₀ Fm g where
  hdual := h.hdual
  hN1 := h.hN1
  hfrob := h.hfrob
  hcomm := h.hcomm
  hd x y := by
    apply f.injective
    have := h.hd x y
    simpa [map_sum, map_mul] using this
  hd1 := by
    apply f.injective
    simpa using h.hd1
  hddual x := by
    apply f.injective
    simpa using h.hddual x
  hdet := by
    have h1 := h.hdet
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero] at h1
    rw [isUnit_iff_ne_zero]
    intro h0
    exact h1 (by rw [h0, map_zero])
  hdualJ := h.hdualJ
  hM1 := h.hM1
  hfrobJ := h.hfrobJ
  hcommJ := h.hcommJ
  hS x y z := by
    apply f.injective
    have := h.hS x y z
    simpa [map_sum, map_mul] using this
  hsymm x y := by
    apply f.injective
    simpa using h.hsymm x y
  hone x := by
    apply f.injective
    simpa using h.hone x
  hSdual x y := by
    apply f.injective
    simpa using h.hSdual x y
  hdJ x := by
    have := h.hdJ x
    intro h0
    exact this (by simp [h0])
  hdJdual x := by
    apply f.injective
    simpa using h.hdJdual x
  hdJ1 := by
    apply f.injective
    simpa using h.hdJ1
  hFone := h.hFone
  hFone' := h.hFone'
  hFdual := h.hFdual
  hFmul := h.hFmul
  hFind := h.hFind
  hg := h.hg
  hg1 := h.hg1
  hgdual := h.hgdual
  hgmul := h.hgmul
  hgmul' := h.hgmul'
  hFg := h.hFg
  hdJF z := by
    apply f.injective
    have := h.hdJF z
    simpa [map_sum, map_mul] using this

/-- The entries of centre data are integral over `ℤ`, up to the dimensions. -/
theorem isIntegral_d (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) (x : I) :
    IsIntegral ℤ (d x) := by
  refine isIntegral_of_mul_eq_sum h.hd ?_ x
  intro h0
  have h1 := congrFun h0 one
  rw [h.hd1] at h1
  exact one_ne_zero h1

/-- The dimensions of the centre are integral over `ℤ`. -/
theorem isIntegral_dJ (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) (z : J) :
    IsIntegral ℤ (dJ z) :=
  isIntegral_dim h.hS h.hsymm h.hone h.hdJ1 z

/-- The entries of the `S`-matrix of the centre are integral over `ℤ`. -/
theorem isIntegral_S (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) (z w : J) :
    IsIntegral ℤ (S z w) := by
  have h1 := (isIntegral_S_div_dim h.hS h.hone h.hdJ z w).mul (h.isIntegral_dJ z)
  rwa [div_mul_cancel₀ _ (h.hdJ z)] at h1

/-- Centre data over a field of characteristic zero come from centre data over the subfield
of algebraic elements, which embeds in the complex numbers. -/
theorem exists_complex [CharZero k] (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) :
    ∃ (K : IntermediateField ℚ k) (φ : K →+* ℂ) (d₀ : I → K) (S₀ : Matrix J J K)
      (dJ₀ : J → K), (∀ x, (d₀ x : k) = d x) ∧ (∀ z, (dJ₀ z : k) = dJ z) ∧
        (∀ z w, (S₀ z w : k) = S z w) ∧
        IsCenterData N dual one (fun x => φ (d₀ x)) M dualJ oneJ (S₀.map φ)
          (fun z => φ (dJ₀ z)) Fm g := by
  have halg : ∀ a : k, IsIntegral ℤ a → a ∈ algebraicClosure ℚ k := fun a ha =>
    mem_algebraicClosure_iff'.mpr ha.tower_top
  let K : IntermediateField ℚ k := algebraicClosure ℚ k
  have hK : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ k
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let d₀ : I → K := fun x => ⟨d x, halg _ (h.isIntegral_d x)⟩
  let dJ₀ : J → K := fun z => ⟨dJ z, halg _ (h.isIntegral_dJ z)⟩
  let S₀ : Matrix J J K := fun z w => ⟨S z w, halg _ (h.isIntegral_S z w)⟩
  refine ⟨K, φ.toRingHom, d₀, S₀, dJ₀, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  have h0 : IsCenterData N dual one d₀ M dualJ oneJ S₀ dJ₀ Fm g := by
    apply of_map (algebraMap K k)
    exact h
  exact h0.map φ.toRingHom

end IsCenterData

end ModularData
