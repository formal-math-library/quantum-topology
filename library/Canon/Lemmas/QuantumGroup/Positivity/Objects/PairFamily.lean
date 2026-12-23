/-
The juxtapositions of two indecomposable pieces form a basic family of pairs.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.WordData
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Positive

/-!
# The basic family of pairs

The endomorphisms of degree `0` of an indecomposable piece are the real multiples of its
idempotent, by the square lengths of the canonical basis, so the pairs of two indecomposable
pieces form a basic family in the pairs of words.

* `QuantumGroup.PositivityRoute.Indecomposables.exists_smul_idem`: one-dimensional endomorphisms.
* `QuantumGroup.PositivityRoute.Indecomposables.isBasicFamily_pair`: the basic family.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type}

/-- An element compressed by two idempotents is fixed by them. -/
theorem compress_fixed {A : Type*} [Ring A] {e f : A} (he : e * e = e) (hf : f * f = f) (a : A) :
    e * (e * a * f) = e * a * f ∧ e * a * f * f = e * a * f := by
  constructor
  · rw [← mul_assoc, ← mul_assoc, he]
  · rw [mul_assoc, hf]

/-- The juxtaposition of two non-zero operators is not zero. -/
theorem juxt_ne_zero {ν' ν'' : I → ℕ} {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')}
    (hf : f ≠ 0) (hg : g ≠ 0) : juxt ν' ν'' f g ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! hno
    exact hf (LinearMap.ext hno)
  obtain ⟨b, hb⟩ : ∃ b, g b ≠ 0 := by
    by_contra! hno
    exact hg (LinearMap.ext hno)
  have hl : Function.Injective (leftInj ν' ν'') := MvPolynomial.rename_injective _
    ((levelEquiv ν' ν'').injective.comp Sum.inl_injective)
  have hr : Function.Injective (rightInj ν' ν'') := MvPolynomial.rename_injective _
    ((levelEquiv ν' ν'').injective.comp Sum.inr_injective)
  have h2 := juxt_apply_mul ν' ν'' f g a b
  rw [h, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact ha (hl (h2.trans (map_zero _).symm))
  · exact hb (hr (h2.trans (map_zero _).symm))

variable [Fintype I] [LinearOrder I] {C : CartanDatum I}

/-- The compression of an operator between two pieces is a homomorphism of the pieces. -/
theorem toMatrix_compress_mem_corner {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A}
    (P Q : Piece H) {a : A} {n : ℤ} (ha : a ∈ H.hom P.obj Q.obj n) :
    Piece.toMatrix (Q.idem * a * P.idem) ∈
      P.toSummand.corner Q.toSummand (n - P.shift + Q.shift) :=
  Piece.toMatrix_mem_corner_iff.mpr
    ⟨H.mem_of_eq (H.mul_mem P.idem_mem (H.mul_mem ha Q.idem_mem)) (by ring),
      compress_fixed Q.idem_mul_idem P.idem_mul_idem a⟩

namespace Indecomposables

variable {L : OperatorLaws C} (X : Indecomposables L)

/-- An endomorphism of degree `0` of an indecomposable piece is a multiple of its idempotent. -/
theorem exists_smul_idem {ν : I → ℕ} (i : X.Index ν)
    {f : Matrix Unit Unit (Module.End ℝ (Pol ν))}
    (hf : f ∈ (X.family ν i).corner (X.family ν i) 0) :
    ∃ c : ℝ, f = c • (X.family ν i).idem := by
  have h1 := X.summandData.constantCoeff_pairing_self ⟨ν, i⟩
  rw [show X.summandData.pairing ⟨ν, i⟩ ⟨ν, i⟩ = X.pairingOn ν i i from X.pairing_mk ν i i,
    X.constantCoeff_pairingOn, Nat.cast_eq_one] at h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨(X.family ν i).idem, (X.family ν i).idem_mem_corner⟩ :
      (X.family ν i).corner (X.family ν i) 0)
    fun h => (X.basic ν).idem_ne_zero i (congrArg Subtype.val h)).mp h1 ⟨f, hf⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

variable {ν' ν'' : I → ℕ}

/-- The pairs of indecomposable pieces. -/
noncomputable abbrev pairFamily (ν' ν'' : I → ℕ) :
    X.Index ν' × X.Index ν'' → Summand (L.pairHoms ν' ν'') :=
  fun p => (L.pairPiece (X.piece ν' p.1) (X.piece ν'' p.2)).toSummand

/-- A homomorphism of degree `≤ 0` between two pairs is zero, unless the degree is `0` and the
pairs are equal, and then it is a multiple of the idempotent. -/
theorem mem_span_of_nonpos {p q : X.Index ν' × X.Index ν''} {N : ℤ} (hN : N ≤ 0)
    {f : Matrix Unit Unit (Module.End ℝ (Pol (ν' + ν'')))}
    (hf : f ∈ (X.pairFamily ν' ν'' p).corner (X.pairFamily ν' ν'' q) N) :
    f = 0 ∨ (N = 0 ∧ p = q ∧ ∃ c : ℝ, f = c • (X.pairFamily ν' ν'' p).idem) := by
  classical
  obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.mp hf
  set P := X.piece ν' p.1
  set P₂ := X.piece ν'' p.2
  set Q := X.piece ν' q.1
  set Q₂ := X.piece ν'' q.2
  let eP := juxt ν' ν'' P.idem P₂.idem
  let eQ := juxt ν' ν'' Q.idem Q₂.idem
  let S : Submodule ℝ (Module.End ℝ (Pol (ν' + ν''))) :=
    if N = 0 ∧ p = q then Submodule.span ℝ {eP} else ⊥
  have hgen : ∀ r : ℤ × ℤ, r.1 + r.2 = N + (P.shift + P₂.shift) - (Q.shift + Q₂.shift) →
      ∀ a ∈ gradedOperators C ν' P.obj Q.obj r.1, ∀ b ∈ gradedOperators C ν'' P₂.obj Q₂.obj r.2,
        juxt ν' ν'' (Q.idem * a * P.idem) (Q₂.idem * b * P₂.idem) ∈ S := by
    intro r hr a ha b hb
    have hx := toMatrix_compress_mem_corner (H := L.wordHoms ν') P Q ha
    have hy := toMatrix_compress_mem_corner (H := L.wordHoms ν'') P₂ Q₂ hb
    by_cases hxz : Q.idem * a * P.idem = 0
    · rw [hxz, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    by_cases hyz : Q₂.idem * b * P₂.idem = 0
    · rw [hyz, map_zero]
      exact zero_mem _
    have hn₁ : 0 ≤ r.1 - P.shift + Q.shift := by
      by_contra hlt
      exact hxz (congrFun (congrFun ((X.basic ν').eq_zero_of_neg _ _ _ (not_le.mp hlt) _ hx) ()) ())
    have hn₂ : 0 ≤ r.2 - P₂.shift + Q₂.shift := by
      by_contra hlt
      exact hyz (congrFun (congrFun
        ((X.basic ν'').eq_zero_of_neg _ _ _ (not_le.mp hlt) _ hy) ()) ())
    have hx0 := Summand.mem_corner_of_eq hx (show r.1 - P.shift + Q.shift = 0 by omega)
    have hy0 := Summand.mem_corner_of_eq hy (show r.2 - P₂.shift + Q₂.shift = 0 by omega)
    have hp1 : p.1 = q.1 := (X.basic ν').eq_of_ne_zero _ _ _ hx0
      fun h => hxz (congrFun (congrFun h ()) ())
    have hp2 : p.2 = q.2 := (X.basic ν'').eq_of_ne_zero _ _ _ hy0
      fun h => hyz (congrFun (congrFun h ()) ())
    obtain rfl : p = q := Prod.ext hp1 hp2
    obtain ⟨c, hc⟩ := X.exists_smul_idem p.1 hx0
    obtain ⟨c', hc'⟩ := X.exists_smul_idem p.2 hy0
    rw [show Q.idem * a * P.idem = c • P.idem from congrFun (congrFun hc ()) (),
      show Q₂.idem * b * P₂.idem = c' • P₂.idem from congrFun (congrFun hc' ()) (),
      LinearMap.map_smul₂, map_smul]
    simp only [S, show N = 0 by omega, true_and, if_true]
    exact Submodule.smul_mem _ c (Submodule.smul_mem _ c' (Submodule.mem_span_singleton_self _))
  have hS : f () () ∈ S := by
    have h4 : f () () = eQ * f () () * eP := by
      rw [show eQ * f () () = f () () from h2]
      exact h3.symm
    rw [h4]
    change f () () ∈ juxtHom C ν' ν'' (P.obj, P₂.obj) (Q.obj, Q₂.obj) _ at h1
    refine (Submodule.span_le.mpr fun x hx => ?_ :
      _ ≤ Submodule.comap ((LinearMap.mulRight ℝ eP).comp (LinearMap.mulLeft ℝ eQ)) S) h1
    obtain ⟨m, m', a, b, hr, ha, hb, rfl⟩ := hx
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, eP, eQ, juxt_mul_juxt]
    exact hgen (m, m') hr a ha b hb
  by_cases hc : N = 0 ∧ p = q
  · right
    simp only [S, if_pos hc] at hS
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hS
    exact ⟨hc.1, hc.2, c, Matrix.ext fun _ _ => hc'.symm⟩
  · left
    simp only [S, if_neg hc, Submodule.mem_bot] at hS
    exact Matrix.ext fun _ _ => hS

/-- The pairs of indecomposable pieces form a basic family. -/
theorem isBasicFamily_pair (ν' ν'' : I → ℕ) : IsBasicFamily (X.pairFamily ν' ν'') where
  eq_zero_of_neg p q N hN f hf := by
    rcases X.mem_span_of_nonpos hN.le hf with h | ⟨h, -⟩
    · exact h
    · exact absurd h hN.ne
  eq_of_ne_zero p q f hf h := by
    rcases X.mem_span_of_nonpos le_rfl hf with h' | ⟨-, h', -⟩
    · exact absurd h' h
    · exact h'
  exists_left_inverse p f hf h := by
    rcases X.mem_span_of_nonpos le_rfl hf with h' | ⟨-, -, c, h'⟩
    · exact absurd h' h
    · refine ⟨c⁻¹ • (X.pairFamily ν' ν'' p).idem,
        Submodule.smul_mem _ _ (X.pairFamily ν' ν'' p).idem_mem_corner, ?_⟩
      have hc : c ≠ 0 := fun hc => h (by rw [h', hc, zero_smul])
      rw [h', Matrix.smul_mul, Matrix.mul_smul, (X.pairFamily ν' ν'' p).idem_mul_idem, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
  idem_ne_zero p h := by
    refine juxt_ne_zero (f := (X.piece ν' p.1).idem) (g := (X.piece ν'' p.2).idem) ?_ ?_
      (congrFun (congrFun h ()) ())
    · exact fun h1 => (X.basic ν').idem_ne_zero p.1 (Matrix.ext fun _ _ => h1)
    · exact fun h1 => (X.basic ν'').idem_ne_zero p.2 (Matrix.ext fun _ _ => h1)

end Indecomposables

end PositivityRoute

end QuantumGroup
