/-
The conditions that determine Lusztig's form on the idempotented quantum group.
-/
import Canon.QuantumGroup.Idempotented
import Canon.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# The adjunction and normalisation conditions on a form of `U̇`

A family of bilinear forms on the weight spaces `1_mu U̇ 1_lam` of the idempotented quantum group
is determined by two adjunctions, which exchange `E_i` and `F_i` up to powers of `q`, and by its
values on the products of the `E_i`: the weight spaces are spanned by the sorted words
`F_{j₁} ⋯ F_{jₙ} E_{i₁} ⋯ E_{iₘ} 1_lam`, the adjunctions move every `F` of either argument to an
`E` in the other argument, and what is left is a value on two products of `E`s.

## Main definitions and results

* `QuantumGroup.Udot.wordClass C α h lam mu w hw`: the element `E_{±i₁} ⋯ E_{±iₘ} 1_lam` of
  `1_mu U̇ 1_lam` of a word `w` in the letters `(1, i) = E_i`, `(-1, i) = F_i`.
* `QuantumGroup.Udot.wordClass_cons`: `E_{s} (E_w 1_lam) = E_{s w} 1_lam`.
* `QuantumGroup.Udot.span_wordClass_sortedWord`: the sorted words span `1_mu U̇ 1_lam`.
* `QuantumGroup.Udot.IsLusztigFormCore`: the two adjunctions and the normalisation on the
  products of the `E_i`.
* `QuantumGroup.Udot.IsLusztigFormCore.adjoint`, `QuantumGroup.Udot.IsLusztigFormCore.of_adjoint`:
  the two adjunctions as one, `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for a
  sign `e`.
* `QuantumGroup.Udot.IsLusztigFormCore.cartan`: the conditions hold only when the simple coroots
  and the simple roots pair to the Cartan matrix.
* `QuantumGroup.Udot.IsLusztigFormCore.eq`: two families of forms that satisfy the conditions are
  equal.
* `QuantumGroup.Udot.IsLusztigFormCore.flip`: the conditions pass to the family with the two
  arguments exchanged.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The element `E_{e₁ i₁} ⋯ E_{eₘ iₘ} 1_lam` of the weight space `1_mu U̇ 1_lam` attached to a
word `w = [(e₁, i₁), …, (eₘ, iₘ)]` in the letters `(1, i) = E_i` and `(-1, i) = F_i` whose weight
`wt α w = e₁ α i₁ + ⋯ + eₘ α iₘ` is `mu - lam`: the class of the monomial of `w`. -/
noncomputable def wordClass (lam mu : X) (w : List (ℤˣ × I)) (hw : lam + wt α w = mu) :
    Hom C α h lam mu :=
  ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) w),
    Submodule.subset_span ⟨w, hw, rfl⟩⟩

/-- The element of a word does not depend on how the word is written. -/
theorem wordClass_congr (lam mu : X) {w w' : List (ℤˣ × I)} (hww' : w = w')
    (hw : lam + wt α w = mu) (hw' : lam + wt α w' = mu) :
    wordClass C α h lam mu w hw = wordClass C α h lam mu w' hw' := by
  subst hww'
  rfl

/-- The element of a word that begins with the letter `s` is the product of the element of the
letter `s` with the element of the rest of the word. -/
theorem wordClass_cons (lam mu mu' : X) (s : ℤˣ × I) (w : List (ℤˣ × I))
    (hw : lam + wt α w = mu) (hs : mu + wt α [s] = mu') (hsw : lam + wt α (s :: w) = mu') :
    wordClass C α h lam mu' (s :: w) hsw =
      comp C α h (RatFunc ℚ) indeterminate lam mu mu' (wordClass C α h mu mu' [s] hs)
        (wordClass C α h lam mu w hw) := by
  apply Subtype.ext
  change mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) (s :: w)) =
    word (RatFunc ℚ) [s] • mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) w)
  rw [smul_mkFrom, word_cons, word_cons, word_nil, mul_one]

/-- Where the simple coroots and the simple roots do not pair to the Cartan matrix, `U̇` is zero,
and so is the element of every word. -/
theorem wordClass_eq_zero (hroot : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (w : List (ℤˣ × I)) (hw : lam + wt α w = mu) : wordClass C α h lam mu w hw = 0 :=
  Subtype.ext ((mkFrom_eq_zero_iff C α h (RatFunc ℚ) indeterminate lam _).2
    (Submodule.subset_span (Or.inr hroot)))

/-- The elements of the sorted words of sign `e` span the weight space `1_mu U̇ 1_lam`. -/
theorem span_wordClass_sortedWord (lam mu : X) (e : ℤˣ) :
    Submodule.span (RatFunc ℚ) {y : Hom C α h lam mu | ∃ (u v : List I)
      (hw : lam + wt α (sortedWord e u v) = mu),
        y = wordClass C α h lam mu (sortedWord e u v) hw} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have key : ∃ hy' : y ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu,
      (⟨y, hy'⟩ : Hom C α h lam mu) ∈ Submodule.span (RatFunc ℚ)
        {y : Hom C α h lam mu | ∃ (u v : List I) (hw : lam + wt α (sortedWord e u v) = mu),
          y = wordClass C α h lam mu (sortedWord e u v) hw} := by
    refine sortedWord_induction C α h (RatFunc ℚ) indeterminate lam mu e
      (P := fun y => ∃ hy' : y ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu,
        (⟨y, hy'⟩ : Hom C α h lam mu) ∈ Submodule.span (RatFunc ℚ)
          {y : Hom C α h lam mu | ∃ (u v : List I) (hw : lam + wt α (sortedWord e u v) = mu),
            y = wordClass C α h lam mu (sortedWord e u v) hw}) ?_ ?_ ?_ ?_ hy
    · intro u v hw
      exact ⟨Submodule.subset_span ⟨_, hw, rfl⟩, Submodule.subset_span ⟨u, v, hw, rfl⟩⟩
    · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨Submodule.add_mem _ hx hy, Submodule.add_mem _ hx' hy'⟩
    · rintro c x ⟨hx, hx'⟩
      exact ⟨Submodule.smul_mem _ c hx, Submodule.smul_mem _ c hx'⟩
  exact key.2

/-- The adjunction and normalisation conditions on a family `B` of bilinear forms on the weight
spaces of `U̇`: for `x` of left weight `mu`, `(E_i x, y) = q_i ^ (-1 - ⟨h_i, mu⟩) (x, F_i y)` and
`(F_i x, y) = q_i ^ (-1 + ⟨h_i, mu⟩) (x, E_i y)`, and `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})`
for words `w`, `w'` in the indices.  These conditions determine the family, see
`IsLusztigFormCore.eq`. -/
structure IsLusztigFormCore (B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ) : Prop where
  /-- `(E_i x, y) = q_i ^ (-1 - ⟨h_i, mu⟩) (x, F_i y)` for `x` of left weight `mu`. -/
  adjoint_E : ∀ (i : I) (lam mu mu' : X) (hE : mu + wt α [((1 : ℤˣ), i)] = mu')
    (hF : mu' + wt α [((-1 : ℤˣ), i)] = mu) (x : Hom C α h lam mu) (y : Hom C α h lam mu'),
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(1, i)] hE) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-1, i)] hF) y)
  /-- `(F_i x, y) = q_i ^ (-1 + ⟨h_i, mu⟩) (x, E_i y)` for `x` of left weight `mu`. -/
  adjoint_F : ∀ (i : I) (lam mu mu' : X) (hF : mu + wt α [((-1 : ℤˣ), i)] = mu')
    (hE : mu' + wt α [((1 : ℤˣ), i)] = mu) (x : Hom C α h lam mu) (y : Hom C α h lam mu'),
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(-1, i)] hF) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(1, i)] hE) y)
  /-- `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})` for words `w`, `w'` in the indices. -/
  restrict_pos : ∀ (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((1 : ℤˣ), i)) = mu),
    B lam mu (wordClass C α h lam mu (w.map fun i => ((1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w')

variable {C α h}

/-- The adjunction and normalisation conditions can hold only when the simple coroots and the
simple roots pair to the Cartan matrix: otherwise `U̇` is zero, while the normalisation asks
for `(1_0, 1_0) = 1`. -/
theorem IsLusztigFormCore.cartan {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) : ∀ i j, h i (α j) = C.cartan i j := by
  by_contra hroot
  have hw : (0 : X) + wt α (([] : List I).map fun i => ((1 : ℤˣ), i)) = 0 := by simp [wt]
  have h1 := hB.restrict_pos 0 0 [] [] hw hw
  rw [wordClass_eq_zero C α h hroot, map_zero, LusztigFree.word_nil, LusztigFree.form_one,
    map_one] at h1
  exact zero_ne_one h1

/-- The two adjunctions as one: `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for a
sign `e` and `x` of left weight `mu`, where `E_{1 i} = E_i` and `E_{-1 i} = F_i`. -/
theorem IsLusztigFormCore.adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [Units.val_one, one_mul]
    exact hB.adjoint_E i lam mu mu' hs hs' x y
  · have e : [((-(-1) : ℤˣ), i)] = [((1 : ℤˣ), i)] := by rw [neg_neg]
    have hE : mu' + wt α [((1 : ℤˣ), i)] = mu := e ▸ hs'
    rw [wordClass_congr C α h mu' mu e hs' hE, Units.val_neg, Units.val_one, neg_one_mul,
      ← sub_eq_add_neg]
    exact hB.adjoint_F i lam mu mu' hs hE x y

/-- A family of forms with the adjunction
`(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for both signs `e`, and with the
normalisation on the products of the `E_i`, satisfies the adjunction and normalisation
conditions. -/
theorem IsLusztigFormCore.of_adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hadj : ∀ (e : ℤˣ) (i : I) (lam mu mu' : X) (hs : mu + wt α [(e, i)] = mu')
      (hs' : mu' + wt α [(-e, i)] = mu) (x : Hom C α h lam mu) (y : Hom C α h lam mu'),
      B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
          (wordClass C α h mu mu' [(e, i)] hs) x) y =
        (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
          B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
            (wordClass C α h mu' mu [(-e, i)] hs') y))
    (hpos : ∀ (lam mu : X) (w w' : List I)
      (hw : lam + wt α (w.map fun i => ((1 : ℤˣ), i)) = mu)
      (hw' : lam + wt α (w'.map fun i => ((1 : ℤˣ), i)) = mu),
      B lam mu (wordClass C α h lam mu (w.map fun i => ((1 : ℤˣ), i)) hw)
          (wordClass C α h lam mu (w'.map fun i => ((1 : ℤˣ), i)) hw') =
        LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w')) :
    IsLusztigFormCore C α h B where
  adjoint_E i lam mu mu' hE hF x y := by
    have h1 := hadj 1 i lam mu mu' hE hF x y
    rw [Units.val_one, one_mul] at h1
    exact h1
  adjoint_F i lam mu mu' hF hE x y := by
    have e : [((-(-1) : ℤˣ), i)] = [((1 : ℤˣ), i)] := by rw [neg_neg]
    have hE' : mu' + wt α [((-(-1) : ℤˣ), i)] = mu := e ▸ hE
    have h1 := hadj (-1) i lam mu mu' hF hE' x y
    rw [wordClass_congr C α h mu' mu e hE' hE, Units.val_neg, Units.val_one, neg_one_mul,
      ← sub_eq_add_neg] at h1
    exact h1
  restrict_pos := hpos

/-- Two families of forms with the adjunction and normalisation conditions agree on a product
of `E`s against a sorted word `F_{j₁} ⋯ F_{jₙ} E_{i₁} ⋯ E_{iₘ} 1_lam`. -/
theorem IsLusztigFormCore.eq_on_posWord {B B' : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) (hB' : IsLusztigFormCore C α h B') :
    ∀ (b : List I) (lam mu : X) (v a : List I)
      (hv : lam + wt α (v.map fun i => ((1 : ℤˣ), i)) = mu)
      (hba : lam + wt α (sortedWord (-1) b a) = mu),
      B lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv)
          (wordClass C α h lam mu (sortedWord (-1) b a) hba) =
        B' lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv)
          (wordClass C α h lam mu (sortedWord (-1) b a) hba) := by
  intro b
  induction b with
  | nil =>
    intro lam mu v a hv hba
    have ha : sortedWord (-1) [] a = a.map fun i => ((1 : ℤˣ), i) := by
      simp [sortedWord]
    have hba' : lam + wt α (a.map fun i => ((1 : ℤˣ), i)) = mu := ha ▸ hba
    rw [wordClass_congr C α h lam mu ha hba hba']
    exact (hB.restrict_pos lam mu v a hv hba').trans (hB'.restrict_pos lam mu v a hv hba').symm
  | cons i b ih =>
    intro lam mu v a hv hba
    have hba' : lam + (-α i + wt α (sortedWord (-1) b a)) = mu := by
      simpa [sortedWord_cons, wt_cons] using hba
    have hrest : lam + wt α (sortedWord (-1) b a) = mu + α i := by
      rw [← hba']; abel
    have hF : (mu + α i) + wt α [((-1 : ℤˣ), i)] = mu := by simp [wt]
    have hE : mu + wt α [((1 : ℤˣ), i)] = mu + α i := by simp [wt]
    have hiv : lam + wt α (((1 : ℤˣ), i) :: v.map fun i => ((1 : ℤˣ), i)) = mu + α i := by
      rw [wt_cons, ← hv]
      simp only [Units.val_one, one_smul]
      abel
    have hc : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i mu)) ≠ 0 :=
      zpow_ne_zero _ RatFunc.X_ne_zero
    have hword := wordClass_cons C α h lam (mu + α i) mu (-1, i) (sortedWord (-1) b a) hrest hF hba
    have hEv := wordClass_cons C α h lam mu (mu + α i) (1, i)
      (v.map fun i => ((1 : ℤˣ), i)) hv hE hiv
    have h1 := hB.adjoint_E i lam mu (mu + α i) hE hF
      (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv)
      (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest)
    have h2 := hB'.adjoint_E i lam mu (mu + α i) hE hF
      (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv)
      (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest)
    have h3 : B lam (mu + α i)
          (wordClass C α h lam (mu + α i) (((1 : ℤˣ), i) :: v.map fun i => ((1 : ℤˣ), i)) hiv)
          (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest) =
        B' lam (mu + α i)
          (wordClass C α h lam (mu + α i) (((1 : ℤˣ), i) :: v.map fun i => ((1 : ℤˣ), i)) hiv)
          (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest) :=
      ih lam (mu + α i) (i :: v) a hiv hrest
    have h1' := (congrArg (fun z => B lam (mu + α i) z
      (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest)) hEv).trans h1
    have h2' := (congrArg (fun z => B' lam (mu + α i) z
      (wordClass C α h lam (mu + α i) (sortedWord (-1) b a) hrest)) hEv).trans h2
    have e1 := h1'.symm.trans (h3.trans h2')
    exact (congrArg (fun z => B lam mu
        (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv) z) hword).trans
      ((mul_left_cancel₀ hc e1).trans (congrArg (fun z => B' lam mu
        (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv) z) hword).symm)

/-- The adjunction and normalisation conditions determine the form: two families of bilinear
forms on the weight spaces of `U̇` that satisfy them are equal. -/
theorem IsLusztigFormCore.eq {B B' : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) (hB' : IsLusztigFormCore C α h B') : B = B' := by
  -- first argument a product of `E`s
  have step1 : ∀ (lam mu : X) (v : List I)
      (hv : lam + wt α (v.map fun i => ((1 : ℤˣ), i)) = mu),
      B lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv) =
        B' lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv) := by
    intro lam mu v hv
    have htop : LinearMap.eqLocus
        (B lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv))
        (B' lam mu (wordClass C α h lam mu (v.map fun i => ((1 : ℤˣ), i)) hv)) = ⊤ := by
      rw [eq_top_iff, ← span_wordClass_sortedWord C α h lam mu (-1), Submodule.span_le]
      rintro y ⟨b, a, hba, rfl⟩
      exact hB.eq_on_posWord hB' b lam mu v a hv hba
    exact LinearMap.eqLocus_eq_top.1 htop
  -- first argument a sorted word `F ⋯ F E ⋯ E`
  have step2 : ∀ (u : List I) (lam mu : X) (v : List I)
      (huv : lam + wt α (sortedWord (-1) u v) = mu),
      B lam mu (wordClass C α h lam mu (sortedWord (-1) u v) huv) =
        B' lam mu (wordClass C α h lam mu (sortedWord (-1) u v) huv) := by
    intro u
    induction u with
    | nil =>
      intro lam mu v huv
      have hv : sortedWord (-1) [] v = v.map fun i => ((1 : ℤˣ), i) := by
        simp [sortedWord]
      have huv' : lam + wt α (v.map fun i => ((1 : ℤˣ), i)) = mu := hv ▸ huv
      rw [wordClass_congr C α h lam mu hv huv huv']
      exact step1 lam mu v huv'
    | cons i u ih =>
      intro lam mu v huv
      have huv' : lam + (-α i + wt α (sortedWord (-1) u v)) = mu := by
        simpa [sortedWord_cons, wt_cons] using huv
      have hrest : lam + wt α (sortedWord (-1) u v) = mu + α i := by
        rw [← huv']; abel
      have hF : (mu + α i) + wt α [((-1 : ℤˣ), i)] = mu := by simp [wt]
      have hE : mu + wt α [((1 : ℤˣ), i)] = mu + α i := by simp [wt]
      have hword := wordClass_cons C α h lam (mu + α i) mu (-1, i) (sortedWord (-1) u v)
        hrest hF huv
      apply LinearMap.ext
      intro y
      have h1 := hB.adjoint_F i lam (mu + α i) mu hF hE
        (wordClass C α h lam (mu + α i) (sortedWord (-1) u v) hrest) y
      have h2 := hB'.adjoint_F i lam (mu + α i) mu hF hE
        (wordClass C α h lam (mu + α i) (sortedWord (-1) u v) hrest) y
      rw [ih lam (mu + α i) v hrest] at h1
      exact (congrArg (fun z => B lam mu z y) hword).trans
        (h1.trans (h2.symm.trans (congrArg (fun z => B' lam mu z y) hword).symm))
  funext lam mu
  have htop : LinearMap.eqLocus (B lam mu) (B' lam mu) = ⊤ := by
    rw [eq_top_iff, ← span_wordClass_sortedWord C α h lam mu (-1), Submodule.span_le]
    rintro x ⟨u, v, huv, rfl⟩
    exact step2 u lam mu v huv
  exact LinearMap.eqLocus_eq_top.1 htop

/-- The adjunction and normalisation conditions pass to the family of forms with the two
arguments exchanged, when every simple coroot pairs to `2` with its simple root. -/
theorem IsLusztigFormCore.flip (hα : ∀ i, h i (α i) = 2) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) :
    IsLusztigFormCore C α h (fun lam mu => (B lam mu).flip) where
  adjoint_E := by
    intro i lam mu mu' hE hF x y
    have h1 := hB.adjoint_F i lam mu' mu hF hE y x
    have hmu' : h i mu' = h i mu + 2 := by
      rw [← hE]
      simp [wt, hα]
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    change B lam mu' y _ = _ * B lam mu _ x
    rw [h1, ← mul_assoc, ← zpow_add₀ hX, hmu']
    have hexp : -(C.d i : ℤ) * (1 + h i mu) + -(C.d i : ℤ) * (1 - (h i mu + 2)) = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  adjoint_F := by
    intro i lam mu mu' hF hE x y
    have h1 := hB.adjoint_E i lam mu' mu hE hF y x
    have hmu' : h i mu' = h i mu - 2 := by
      rw [← hF]
      simp [wt, hα, sub_eq_add_neg]
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    change B lam mu' y _ = _ * B lam mu _ x
    rw [h1, ← mul_assoc, ← zpow_add₀ hX, hmu']
    have hexp : -(C.d i : ℤ) * (1 - h i mu) + -(C.d i : ℤ) * (1 + (h i mu - 2)) = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  restrict_pos := by
    intro lam mu w w' hw hw'
    change B lam mu _ _ = _
    rw [hB.restrict_pos lam mu w' w hw' hw, LusztigFree.form_symm]

end Udot

end QuantumGroup
