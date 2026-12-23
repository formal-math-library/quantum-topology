/-
The entries of one resting part of a way in two copies, seen from signs over a disc.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.MonopoleFloer.Levels.LegPairs
import Canon.Lemmas.MonopoleFloer.Levels.MovingOperators
import Canon.Lemmas.MonopoleFloer.Lines.LegReferences
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorOperators
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# One leg in both copies

Two families of data, the copies, have ways with a resting part. There the entry of normal maps is a
product of two signs, one for each end, and these are seen from references. On both copies together
there are signs of operators which agree with complex ones. So the product of the entries of both
copies is a product of two numbers, and each of them belongs to a pair of ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialRatio`: the number of a pair of ends.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.AreSignsOver.exists_hasEntry_mul_eq`: **the entries of one
  leg in both copies**.
-/

open ContinuousLinearMap (adjoint)
open Manifold MonopoleFloer UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {D D' : SliceDatum} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- The number `F` compares the signs `f` of operators on both copies with the official signs of
operators from the references `t` and `t'` to the limits `x` and `x'`, and with the signs `υ` and
`υ'` of operators on the strips from zero to `a` and `a'`. -/
def IsOfficialRatio (O : OfficialLines) (R : PathOperator H) (a a' : H →L[ℝ] H)
    (υ υ' : BorderFunction (SquarePaths H) (SquarePaths H)) (t x : D.Limit) (t' x' : D'.Limit)
    (f : BorderFunction
      (SquarePaths (Copies H (Completion (SmoothSection D.pairs)) H
        (Completion (SmoothSection D'.pairs))))
      (SquarePaths (Copies H (Completion (SmoothSection D.pairs)) H
        (Completion (SmoothSection D'.pairs))))) (F : ℤ) : Prop :=
  ∀ ⦃σ σ'⦄, IsPathLine t.term (O.line D) σ → IsPathLine t'.term (O.line D') σ' →
    IsCopiesRatio 1 R (oppositeOperator (D.green t.term)) R (oppositeOperator (D'.green t'.term)) a
      (t.term - x.term) a' (t'.term - x'.term) υ (oppositeSigns σ t x) υ' (oppositeSigns σ' t' x')
        f F

/-- The limits of the linearised equations at a pair are symmetric. -/
private theorem IsLimitAt.isSymmetric {v : D.Slice → Fin 3 → ℝ}
    {z : MonopoleFloer.Field D.Slice} {x : D.Limit} (h : D.IsLimitAt v z x) :
    x.term.toLinearMap.IsSymmetric := by
  obtain ⟨h, hx, y, hy, rfl⟩ := h
  have h1 : Limit.term (.inl y : D.Limit) = (D.perturb h).limitTerm hx := congrArg Prod.snd hy
  rw [h1]
  exact isSymmetric_limitTerm (D := D.perturb h) hx

end SliceDatum

namespace DataPath

open SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Signs beside nearer monopoles. -/
theorem HasEntry.of_signs_le {P : DataPath Y V} {C : Set V} {h : ℝ} {l : Λ} {O : OfficialLines}
    {p p' : V} {c : ℤ} {r r' : ℝ} (h1 : P.HasEntry C h lab l (O.signs r' A a) p p' c)
    (hr : r ≤ r') : P.HasEntry C h lab l (O.signs r A a) p p' c := by
  have h2 {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
      {X : D.LabelledDatum lab a} {g μ} (hμ : O.signs r A a D lab X g μ) :
      O.signs r' A a D lab X g μ :=
    let ⟨v, hv, x, s, e, h1, h2, h3, h4, h5⟩ := hμ
    ⟨v, hv, x, s, e, h1, h2, h3, h4, h5.mono hr⟩
  exact fun N _ _ hq hq' => (h1 N hq hq').mono fun _ h X X' g g' μ μ' hX hX' hg hg' hμ hμ' =>
    h X X' g g' μ μ' hX hX' hg hg' (h2 hμ) (h2 hμ')

private theorem mul_self_signs {a b c d : ℤ} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hd : d * d = 1) : a * b * (c * d) * (a * b * (c * d)) = 1 := by
  linear_combination b * b * c * c * d * d * ha + c * c * d * d * hb + d * d * hc + hd

private theorem mul_eq_of_mul_self {a b m n : ℤ} (ha : a * a = 1) (hb : b * b = 1) :
    a * m * a * (b * n * b) = m * n := by
  linear_combination m * n * b * b * ha + m * n * hb

private theorem mul_self_mul {a b c d e f : ℤ} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hd : d * d = 1) (he : e * e = 1) (hf : f * f = 1) :
    a * b * c * (d * e * f) * (a * b * c * (d * e * f)) = 1 := by
  have h1 {x y : ℤ} (hx : x * x = 1) (hy : y * y = 1) : x * y * (x * y) = 1 := by
    rw [mul_mul_mul_comm, hx, hy, one_mul]
  exact h1 (h1 (h1 ha hb) hc) (h1 (h1 hd he) hf)

/-- The entries of one leg in both copies. If `F₀ * F₁` is the product of the signs of operators
which lead from the references to the limits of the monopoles, then the product of the entries is a
product of two numbers, one for each end. -/
private theorem exists_hasEntry_mul_eq {X X' : DataPath Y V} {Q Q' : DataPath Y W} {C C' : Set V}
    {h h' : ℝ} {l l' : Λ} {O : OfficialLines} {τ : ℝ → V} {γ : ℝ → W}
    (hX : X.HasLegEntry C h lab a l O τ)
    (hX' : X'.HasLegEntry C' h' lab a l' O τ) (hτ : ContDiff ℝ ∞ τ) (hγ : ContDiff ℝ ∞ γ)
    (hfr : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hfr' : ∀ t, X'.frame (τ t) = Q'.frame (γ t))
    (hd : X.direction = Q.direction) (hd' : X'.direction = Q'.direction) {s : unitInterval → W}
    (hs : ∀ v, s v = γ v)
    -- the monopoles
    {z z' : ℝ → MonopoleFloer.Field Y} (hz : X.IsMonopolePath τ (⋃ d, lab ⟨l, d⟩) z)
    (hz' : X'.IsMonopolePath τ (⋃ d, lab ⟨l', d⟩) z') {x r : ∀ v, (Q.datum (s v)).Limit}
    {x' r' : ∀ v, (Q'.datum (s v)).Limit}
    (hxz : ∀ v, (Q.datum (s v)).IsLimitAt (X.form (τ v)) (z v) (x v))
    (hxz' : ∀ v, (Q'.datum (s v)).IsLimitAt (X'.form (τ v)) (z' v) (x' v))
    (hx : Q.IsMovingLimit s x) (hx' : Q'.IsMovingLimit s x')
    -- the references
    (hr : Q.IsMovingLimit s r) (hr' : Q'.IsMovingLimit s r')
    {u : ∀ v, (Q.datum (s v)).LimitSigns → ℤ} {u' : ∀ v, (Q'.datum (s v)).LimitSigns → ℤ}
    (hu : Q.IsReferenceSign s r u) (hu' : Q'.IsReferenceSign s r' u')
    -- the numbers of both ends
    {σ₀ : (Q.datum (s 0)).PathSigns} {σ₁ : (Q.datum (s 1)).PathSigns}
    {σ₀' : (Q'.datum (s 0)).PathSigns} {σ₁' : (Q'.datum (s 1)).PathSigns}
    (hσ₀ : IsPathLine (r 0).term (O.line _) σ₀) (hσ₁ : IsPathLine (r 1).term (O.line _) σ₁)
    (hσ₀' : IsPathLine (r' 0).term (O.line _) σ₀') (hσ₁' : IsPathLine (r' 1).term (O.line _) σ₁')
    {F₀ F₁ : ℤ} (hF : ∀ {m n m' n' : ℕ} {T T'}, Q.IsMovingOperator s r x (m := m) (n := n) T →
      Q'.IsMovingOperator s r' x' (m := m') (n := n') T' →
        F₀ * F₁ = σ₀ (r 0) (x 0) (T 0) * σ₁ (r 1) (x 1) (T 1) *
          (σ₀' (r' 0) (x' 0) (T' 0) * σ₁' (r' 1) (x' 1) (T' 1))) :
    ∃ r₁ > 0, ∃ c c' : ℤˣ, X.HasEntry C h lab l (O.signs r₁ A a) (τ 0) (τ 1) c ∧
      X'.HasEntry C' h' lab l' (O.signs r₁ A a) (τ 0) (τ 1) c' ∧ (c * c' : ℤ) =
        F₀ * (u 0 (O.line _) * O.path _ (.const (r 0)) *
          (u' 0 (O.line _) * O.path _ (.const (r' 0)))) *
        (F₁ * (u 1 (O.line _) * O.path _ (.const (r 1)) *
          (u' 1 (O.line _) * O.path _ (.const (r' 1))))) := by
  have hγ' : Continuous s :=
    (hγ.continuous.comp continuous_subtype_val).congr fun v => (hs v).symm
  obtain ⟨m, n, T, hT⟩ := Q.exists_isMovingOperator hγ' hr hx
  obtain ⟨m', n', T', hT'⟩ := Q'.exists_isMovingOperator hγ' hr' hx'
  obtain ⟨r₁, hr₁, h1⟩ := hX.exists_hasEntry_of_frame_eq hτ hγ hfr hd hs hz hxz hr hu hT hσ₀ hσ₁
  obtain ⟨r₂, hr₂, h2⟩ := hX'.exists_hasEntry_of_frame_eq hτ hγ hfr' hd' hs hz' hxz' hr' hu' hT'
    hσ₀' hσ₁'
  have h3 := (hσ₀.isGreenLine.isSignedLine.orients (r 0) (x 0)).mul_self
    (by simpa using hT.corner_mem 0) (hT.isInvertible 0)
  have h4 := (hσ₁.isGreenLine.isSignedLine.orients (r 1) (x 1)).mul_self
    (by simpa using hT.corner_mem 1) (hT.isInvertible 1)
  have h3' := (hσ₀'.isGreenLine.isSignedLine.orients (r' 0) (x' 0)).mul_self
    (by simpa using hT'.corner_mem 0) (hT'.isInvertible 0)
  have h4' := (hσ₁'.isGreenLine.isSignedLine.orients (r' 1) (x' 1)).mul_self
    (by simpa using hT'.corner_mem 1) (hT'.isInvertible 1)
  have hk (D : SliceDatum) (s t : D.Limit) := (O.isPathSign D).const_eq_const (O.isLimitLine D) s t
  have hk' (D : SliceDatum) (s : D.Limit) := (O.isPathSign D).mul_self (.const s)
  have hu₀ (v) := hu.mul_self (w := v) (O.isLimitLine _)
  have hu₀' (v) := hu'.mul_self (w := v) (O.isLimitLine _)
  obtain ⟨c, hc⟩ := IsUnit.of_mul_eq_one _
    (mul_self_mul h3 (hu₀ 0) (hk' _ (x 0)) h4 (hu₀ 1) (hk' _ (x 1)))
  obtain ⟨c', hc'⟩ := IsUnit.of_mul_eq_one _
    (mul_self_mul h3' (hu₀' 0) (hk' _ (x' 0)) h4' (hu₀' 1) (hk' _ (x' 1)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, c, c', ?_, ?_, ?_⟩
  · rw [hc]
    exact h1.of_signs_le (min_le_left _ _)
  · rw [hc']
    exact h2.of_signs_le (min_le_right _ _)
  · rw [hc, hc', hk _ (x 0) (r 0), hk _ (x 1) (r 1), hk _ (x' 0) (r' 0), hk _ (x' 1) (r' 1)]
    linear_combination -(u 0 (O.line _) * O.path _ (.const (r 0)) *
      (u' 0 (O.line _) * O.path _ (.const (r' 0))) * (u 1 (O.line _) * O.path _ (.const (r 1)) *
        (u' 1 (O.line _) * O.path _ (.const (r' 1))))) * hF hT hT'

/-- **The entries of one leg in both copies**, over a disc with signs. The leg carries a pair of
ends with the number `n₀` to a pair with the number `n₁`. -/
theorem AreSignsOver.exists_hasEntry_mul_eq {X X' : DataPath Y V} {Q Q' : DataPath Y W} {S : Set W}
    {R : PathOperator H} {t t' u u' J C f} (h : Q.AreSignsOver Q' S R t t' u u' J C f)
    (hR : IsGreen R) {C₀ C₀' : Set V} {i i' : ℝ} {l l' : Λ} {O : OfficialLines} {τ : ℝ → V}
    {γ : ℝ → W} (hX : X.HasLegEntry C₀ i lab a l O τ) (hX' : X'.HasLegEntry C₀' i' lab a l' O τ)
    (hτ : ContDiff ℝ ∞ τ) (hγ : ContDiff ℝ ∞ γ) {ℓ : unitInterval → S} (hℓ : ∀ v, (ℓ v : W) = γ v)
    (hfr : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hfr' : ∀ t, X'.frame (τ t) = Q'.frame (γ t))
    (hd : X.direction = Q.direction) (hd' : X'.direction = Q'.direction)
    -- the monopoles
    {z z' : ℝ → MonopoleFloer.Field Y} (hz : X.IsMonopolePath τ (⋃ d, lab ⟨l, d⟩) z)
    (hz' : X'.IsMonopolePath τ (⋃ d, lab ⟨l', d⟩) z') {x : ∀ v, (Q.datum (ℓ v)).Limit}
    {x' : ∀ v, (Q'.datum (ℓ v)).Limit}
    (hxz : ∀ v, (Q.datum (ℓ v)).IsLimitAt (X.form (τ v)) (z v) (x v))
    (hxz' : ∀ v, (Q'.datum (ℓ v)).IsLimitAt (X'.form (τ v)) (z' v) (x' v))
    (hx : Q.IsMovingLimit (fun v => ℓ v) x) (hx' : Q'.IsMovingLimit (fun v => ℓ v) x')
    -- the pairs of ends
    {b b' : H →L[ℝ] H} (hb : (greenOperator R (.const ℝ b)).IsInvertible)
    (hb' : (greenOperator R (.const ℝ b')).IsInvertible) {υ υ' f₀ f₁}
    (hυ : Orients (greenHull 1 R 0 b) υ) (hυ' : Orients (greenHull 1 R 0 b') υ')
    (hf : AgreeAlong (fun v => copiesEquiv H H (Q.sliceChange (ℓ v) 0) (Q'.sliceChange (ℓ v) 0)) 1
      (fun v => copiesGreen R (-(Q.datum (ℓ v)).green (t (ℓ v)).term) R
        (-(Q'.datum (ℓ v)).green (t' (ℓ v)).term))
      (fun v => termSum (termSum b (adjoint ((t (ℓ v)).term - (x v).term)))
        (termSum b' (adjoint ((t' (ℓ v)).term - (x' v).term)))) f₀ f₁) {n₀ n₁ : ℤ}
    (h₀ : IsOfficialRatio O R b b' υ υ' (t (ℓ 0)) (x 0) (t' (ℓ 0)) (x' 0) f₀
      (u (ℓ 0) (O.line _) * O.path _ (.const (t (ℓ 0))) *
        (u' (ℓ 0) (O.line _) * O.path _ (.const (t' (ℓ 0)))) * n₀))
    (h₁ : IsOfficialRatio O R b b' υ υ' (t (ℓ 1)) (x 1) (t' (ℓ 1)) (x' 1) f₁
      (u (ℓ 1) (O.line _) * O.path _ (.const (t (ℓ 1))) *
        (u' (ℓ 1) (O.line _) * O.path _ (.const (t' (ℓ 1)))) * n₁)) :
    ∃ r₁ > 0, ∃ c c' : ℤˣ, X.HasEntry C₀ i lab l (O.signs r₁ A a) (τ 0) (τ 1) c ∧
      X'.HasEntry C₀' i' lab l' (O.signs r₁ A a) (τ 0) (τ 1) c' ∧ (c * c' : ℤ) = n₀ * n₁ := by
  have hℓ' : Continuous ℓ := continuous_induced_rng.2
    ((hγ.continuous.comp continuous_subtype_val).congr fun v => (hℓ v).symm)
  have hl (D : SliceDatum) (s : D.Limit) := (O.isLimitLine D).exists_isPathLine s.isInvertible_line
  obtain ⟨σ₀, hσ₀⟩ := hl _ (t (ℓ 0))
  obtain ⟨σ₁, hσ₁⟩ := hl _ (t (ℓ 1))
  obtain ⟨σ₀', hσ₀'⟩ := hl _ (t' (ℓ 0))
  obtain ⟨σ₁', hσ₁'⟩ := hl _ (t' (ℓ 1))
  have ht : Q.IsMovingLimit (fun v => (ℓ v : W)) fun v => t (ℓ v) := h.isMovingLimit.comp hℓ'
  have ht' : Q'.IsMovingLimit (fun v => (ℓ v : W)) fun v => t' (ℓ v) := h.isMovingLimit'.comp hℓ'
  obtain ⟨r₁, hr₁, c, c', hc, hc', h4⟩ := DataPath.exists_hasEntry_mul_eq hX hX' hτ hγ hfr hfr' hd
    hd' hℓ hz hz' hxz hxz' hx hx' ht ht' (h.isReferenceSign.comp hℓ') (h.isReferenceSign'.comp hℓ')
    hσ₀ hσ₁ hσ₀' hσ₁'
    fun hT hT' => mul_eq_of_isCopiesRatio (s := fun v => (ℓ v : W))
      (continuous_subtype_val.comp hℓ') ht hx ht' hx' (fun _ => h.isSymmetric _)
      (fun v => (hxz v).isSymmetric) (fun _ => h.isSymmetric' _) (fun v => (hxz' v).isSymmetric) hT
      hT' hR hR hb hb' hf hυ hυ' (h₀ hσ₀ hσ₀') (h₁ hσ₁ hσ₁')
  have h5 (v : unitInterval) := mul_self_signs
    (h.isReferenceSign.mul_self (w := ℓ v) (O.isLimitLine _))
    ((O.isPathSign _).mul_self (.const (t (ℓ v))))
    (h.isReferenceSign'.mul_self (w := ℓ v) (O.isLimitLine _))
    ((O.isPathSign _).mul_self (.const (t' (ℓ v))))
  exact ⟨r₁, hr₁, c, c', hc, hc', h4.trans (mul_eq_of_mul_self (h5 0) (h5 1))⟩

end DataPath

end FurtherProofs.MonopoleKnot
