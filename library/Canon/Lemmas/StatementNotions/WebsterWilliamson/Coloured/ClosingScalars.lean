import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ClosingMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology

/-!
# The Frobenius automorphism on the zeros of coordinates

Let a quotient stack be an affine bundle over the one of an open web. Then the Frobenius
automorphism acts on its cohomology by a scalar in every degree. By the Thom isomorphism, the same
holds for the sheaves that are supported on the common zeros of coordinates of a sum of line
bundles.

## Main definitions

* `WebsterWilliamson.QuotientStack.zeroCube`: the cube of these sheaves.
* `WebsterWilliamson.QuotientStack.cubeThom`: the Thom isomorphisms of its vertices.

## Main results

* `WebsterWilliamson.QuotientStack.extRestrict_zeroCubeEnd`: the Frobenius automorphism is a scalar.
* `WebsterWilliamson.QuotientStack.zeroCube_map_comp_cubeThom`: the edges are products with the
  Chern classes.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct


noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} (hS : S.IsOverOpenWeb) {b b' : ℤ} {n m : ℕ}

include c hS

theorem frobeniusPiece_eq_smul (x : Piece F ℓ S b 0 n) :
    frobeniusPiece x = (twistUnit k ℓ b : ℤ_[ℓ]) • x := by
  obtain ⟨M, W, _, _, ι, _, φ, hW, hφ⟩ := hS
  have := Fintype.ofFinite W.Edge
  obtain ⟨y, hy⟩ := ((c.flagTheory b (Nat.zero_le 1)).bijective_pull hφ).2
    (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b 0) n x)
  have h := (c.frobenius b (Nat.zero_le 1)).app_pull hφ.isSmooth y
  rw [(c.unitClass b).apply_eq_smul (c.frobenius b (Nat.zero_le 1)).app_pull
    (c.frobenius b (Nat.zero_le 1)).commute (c.frobenius_app_one b) hW, map_smul, hy] at h
  have h' := congrArg (fun y : ⨁ n, Piece F ℓ S b 0 n ↦ y n) h
  have h₁ : DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b 0) n x n = x := DirectSum.lof_apply ..
  refine (congrArg frobeniusPiece h₁.symm).trans (h'.trans ?_)
  exact congrArg ((twistUnit k ℓ b : ℤ_[ℓ]) • ·) h₁

theorem subsingleton_piece : Subsingleton (Piece F ℓ S b 1 n) := by
  obtain ⟨M, W, _, _, ι, _, φ, hW, hφ⟩ := hS
  have := Fintype.ofFinite W.Edge
  have h : Subsingleton ((c.flagTheory b le_rfl).H (W.stack k)) :=
    FlagTheory.subsingleton_of_isOpen (fun V _ _ ↦ c.subsingleton_flagTheory b V) hW
  have : Subsingleton (⨁ n, Piece F ℓ S b 1 n) :=
    ((c.flagTheory b le_rfl).bijective_pull hφ).2.subsingleton
  exact (DirectSum.of_injective (β := Piece F ℓ S b 1) n).subsingleton

/-- The Frobenius automorphism acts on the extensions in an even degree by a power of `q`. -/
theorem regularEnd_comp_eq_smul (hb : b + n = b') (hm : 2 * n = m)
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b') m) :
    (Ext.mk₀ (regularEnd F ℓ S)).comp x (zero_add m) = (twistUnit k ℓ b : ℤ_[ℓ]) • x := by
  subst hb hm
  exact frobeniusPiece_eq_smul c hS x

/-- There are no extensions in odd degrees. -/
theorem ext_eq_zero_of_odd (hm : Odd m)
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m) : x = 0 := by
  obtain ⟨n, rfl⟩ := hm
  obtain ⟨b, rfl⟩ : ∃ a, b = a + n := ⟨b - n, by ring⟩
  exact (subsingleton_piece c hS (b := b) (n := n)).elim x 0

section Cube

variable {N : ℕ} (θ : Fin N → Character S)

omit [IsAlgClosed F] [NeZero (ℓ : k)] c hS
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

variable (F ℓ)

/-- The restrictions of the regular sheaf to the zeros of coordinates. -/
def zeroCube : Finset (Fin N) ⥤ Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ]) :=
  (zeroParts F ℤ_[ℓ] (lineSum.coordinate θ)).flip.obj
    ((inverseImage (lineSum.isAffineBundle_projection θ).isSmooth ℤ_[ℓ]).obj (regularSheaf S F ℓ))

/-- The Frobenius automorphism on the restrictions of the regular sheaf. -/
def zeroCubeEnd : zeroCube F ℓ θ ⟶ zeroCube F ℓ θ :=
  (zeroParts F ℤ_[ℓ] (lineSum.coordinate θ)).flip.map
    ((inverseImage (lineSum.isAffineBundle_projection θ).isSmooth ℤ_[ℓ]).map (regularEnd F ℓ S))

end Cube

section Thom

variable {N : ℕ} (θ : Fin N → Character S) {I : Finset (Fin N)} {b₁ b₁' : ℤ} {m' m₁ m₁' : ℕ}

omit hS

variable (I) in
/-- The Thom isomorphism for the zeros of some coordinates. -/
def cubeThom (hb : b + I.card = b') (hm : m + 2 * I.card = m') :
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ])) ((zeroCube F ℓ θ).obj I)
      (constantSheaf F ℓ ∅ b') m' :=
  lineSum.thomAt c (lineSum.isAffineBundle_projection θ).isSmooth I (regularSheaf S F ℓ)
    (lineSum.smoothGerbe θ) hb hm

variable {θ}

theorem bijective_cubeThom (hb : b + I.card = b') (hm : m + 2 * I.card = m') :
    Function.Bijective (cubeThom c θ I hb hm) :=
  lineSum.bijective_thomAt c (lineSum.isAffineBundle_projection θ).isSmooth I _ hb hm

theorem cube_eq_zero_of_lt (hm : m < 2 * I.card)
    (y : Ext ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ b) m) : y = 0 :=
  lineSum.eq_zero_of_lt c (lineSum.isAffineBundle_projection θ).isSmooth (lineSum.smoothGerbe θ)
    hm y

theorem zeroCubeEnd_comp_cubeThom (hb : b + I.card = b') (hm : m + 2 * I.card = m')
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m) :
    (Ext.mk₀ ((zeroCubeEnd F ℓ θ).app I)).comp (cubeThom c θ I hb hm y) (zero_add m') =
      cubeThom c θ I hb hm ((Ext.mk₀ (regularEnd F ℓ S)).comp y (zero_add m)) :=
  (lineSum.thomAt_mk₀_comp (lineSum.isAffineBundle_projection θ).isSmooth I c
    (lineSum.smoothGerbe θ) (regularEnd F ℓ S) hb hm y).symm

theorem zeroCube_map_comp_cubeThom {s : Fin N} (hs : s ∉ I)
    (hb : b + (insert s I).card = b') (hm : m + 2 * (insert s I).card = m') (hb₁ : b + 1 = b₁)
    (hm₁ : m + 2 = m₁) (hb₁' : b₁ + I.card = b') (hm₁' : m₁ + 2 * I.card = m')
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m) :
    (Ext.mk₀ ((zeroCube F ℓ θ).map (homOfLE (Finset.subset_insert s I)))).comp
      (cubeThom c θ (insert s I) hb hm y) (zero_add m') =
        cubeThom c θ I hb₁' hm₁' (y.comp (c.chern (θ s) hb₁) hm₁) :=
  lineSum.zerosMap_comp_thomAt c (lineSum.isAffineBundle_projection θ).isSmooth I _ hs
    (homOfLE (Finset.subset_insert s I)) hb hm hb₁ hm₁ hb₁' hm₁' y

theorem cubeThom_comp_chern (ξ : Character S) (hb : b + I.card = b') (hm : m + 2 * I.card = m')
    (hb₁ : b + 1 = b₁) (hm₁ : m + 2 = m₁) (hb₁' : b₁ + I.card = b₁') (hm₁' : m₁ + 2 * I.card = m₁')
    (hb' : b' + 1 = b₁') (hm' : m' + 2 = m₁')
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m) :
    cubeThom c θ I hb₁' hm₁' (y.comp (c.chern ξ hb₁) hm₁) =
      (cubeThom c θ I hb hm y).comp (c.chern (ξ.pullback (lineSum.projection θ)) hb') hm' :=
  lineSum.thomAt_comp_chern c (lineSum.isAffineBundle_projection θ).isSmooth I _ ξ hb hm hb₁ hm₁
    hb₁' hm₁' hb' hm' y

end Thom

variable {N : ℕ} {θ : Fin N → Character S} {I : Finset (Fin N)}

theorem zeroCubeEnd_comp_eq_smul (hb : b + n = b') (hm : 2 * n = m)
    (y : Ext ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ b') m) :
    (Ext.mk₀ ((zeroCubeEnd F ℓ θ).app I)).comp y (zero_add m) = (twistUnit k ℓ b : ℤ_[ℓ]) • y := by
  obtain h | h := lt_or_ge m (2 * I.card)
  · rw [cube_eq_zero_of_lt c h y, Ext.comp_zero, smul_zero]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨x, rfl⟩ := (bijective_cubeThom c (sub_add_cancel b' I.card) hr.symm).2 y
    rw [zeroCubeEnd_comp_cubeThom,
      regularEnd_comp_eq_smul c hS (n := n - I.card) (b := b) (by omega) (by omega), map_smul]

theorem cube_eq_zero_of_odd (hm : Odd m)
    (y : Ext ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ b) m) : y = 0 := by
  obtain h | h := lt_or_ge m (2 * I.card)
  · exact cube_eq_zero_of_lt c h y
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨x, rfl⟩ :=
      (bijective_cubeThom c (sub_add_cancel b I.card) (rfl : r + 2 * I.card = _)).2 y
    rw [ext_eq_zero_of_odd c hS (by simpa [Nat.odd_add] using hm) x, map_zero]

variable {K : Type} [Field K] [Algebra ℤ_[ℓ] K]

/-- The Frobenius automorphism acts on the extensions in one degree by one scalar. -/
theorem extRestrict_zeroCubeEnd (x : K ⊗[ℤ_[ℓ]] Ext ((zeroCube F ℓ θ).obj I)
    (constantSheaf F ℓ ∅ b) m) : extRestrict ℤ_[ℓ] K ((zeroCubeEnd F ℓ θ).app I) _ m x =
      degreeScalar K (Nat.card k) (m - 2 * b) • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, smul_add, hx, hy]
  | tmul r x =>
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine (congrArg (r ⊗ₜ[ℤ_[ℓ]] ·) (zeroCubeEnd_comp_eq_smul c hS (sub_add_cancel b (n : ℤ)) rfl
        x)).trans ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K, algebraMap_twistUnit,
        ← degreeScalar_two_mul]
      congr 2
      push_cast
      ring
    · rw [cube_eq_zero_of_odd c hS (odd_two_mul_add_one n) x, TensorProduct.tmul_zero, map_zero,
        smul_zero]

end WebsterWilliamson.QuotientStack
