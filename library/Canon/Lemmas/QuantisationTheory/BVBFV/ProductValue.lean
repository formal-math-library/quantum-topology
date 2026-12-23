/-
The product of two states on variables separated between the two pieces.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Products of states on separated variables

A product of two formal functions, the first of which sees nothing of a list `l₂` and the second
nothing of a list `l₁`, has on `l₁ ++ l₂` the product of the two values, and in the other order
that with the Koszul sign.  For the product of states on a disjoint union these lists are the
variables of one piece and those of the other: composite fields that vanish on the boundary of
the other piece and residual coordinates of the piece itself.

## Main definitions

* `QuantisationTheory.BVBFV.ProductValue.IsUnseen`: a variable with zero images under a map.
* `QuantisationTheory.BVBFV.ProductValue.IsOfPiece`: a variable of one piece of a union.

## Main results

* `QuantisationTheory.BVBFV.ProductValue.mul_append`, `mul_append_swap`: separated products.
* `QuantisationTheory.BVBFV.ProductValue.mul_comap_append`: separated products of restrictions.
* `QuantisationTheory.BVBFV.ProductValue.isUnseen_field`, `isUnseen_residual`: what one restriction
  does not see.
* `QuantisationTheory.BVBFV.ProductValue.isProductState_eq`, `isProductState_append`: the product
  of states on a union is unique and multiplies the values on the pieces.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ProductValue

/-! ### Formal functions -/

variable {W W' : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]

omit [Algebra ℝ R] in
/-- A product is the product of the values when the first factor sees nothing of the second list
and the second nothing of the first. -/
theorem mul_append {f g : List W.Point → R} {l₁ l₂ : List W.Point}
    (hf : ∀ m, (∃ x ∈ m, x ∈ l₂) → f m = 0) (hg : ∀ m, (∃ x ∈ m, x ∈ l₁) → g m = 0) :
    mul f g (l₁ ++ l₂) = f l₁ * g l₂ := by
  induction l₁ generalizing f g with
  | nil =>
    induction l₂ generalizing f g with
    | nil => simp
    | cons x l ih =>
      have h0 : insertion x f = 0 :=
        funext fun m => hf _ ⟨x, List.mem_cons_self, List.mem_cons_self⟩
      rw [List.nil_append, mul_cons, h0, zero_mul', Pi.zero_apply, zero_add]
      refine (ih (f := twist (W.degree x.1) f) (g := insertion x g) (fun m hm => ?_)
        fun m hm => absurd hm (by simp)).trans ?_
      · obtain ⟨y, hy, hy'⟩ := hm
        exact mul_eq_zero_of_right _ (hf m ⟨y, hy, List.mem_cons_of_mem _ hy'⟩)
      · simp [twist, insertion, GradedSpace.listDegree]
  | cons x l ih =>
    have h0 : insertion x g = 0 :=
      funext fun m => hg _ ⟨x, List.mem_cons_self, List.mem_cons_self⟩
    rw [List.cons_append, mul_cons, h0, mul_zero', Pi.zero_apply, add_zero]
    exact ih (f := insertion x f) (g := g)
      (fun m ⟨y, hy, hy'⟩ => hf _ ⟨y, List.mem_cons_of_mem _ hy, hy'⟩)
      (fun m ⟨y, hy, hy'⟩ => hg m ⟨y, hy, List.mem_cons_of_mem _ hy'⟩)

omit [Algebra ℝ R] in
/-- In the other order the product of the values has the Koszul sign. -/
theorem mul_append_swap {f g : List W.Point → R} {l₁ l₂ : List W.Point}
    (hf : ∀ m, (∃ x ∈ m, x ∈ l₂) → f m = 0) (hg : ∀ m, (∃ x ∈ m, x ∈ l₁) → g m = 0) :
    mul f g (l₂ ++ l₁) =
      koszulSign R (W.listDegree l₁) (W.listDegree l₂) * (f l₁ * g l₂) := by
  induction l₂ generalizing f g with
  | nil =>
    have h := mul_append (f := f) (g := g) (l₁ := l₁) (l₂ := [])
      (fun m ⟨_, _, hy⟩ => absurd hy List.not_mem_nil) hg
    simpa [GradedSpace.listDegree] using h
  | cons x l ih =>
    have h0 : insertion x f = 0 :=
      funext fun m => hf _ ⟨x, List.mem_cons_self, List.mem_cons_self⟩
    rw [List.cons_append, mul_cons, h0, zero_mul', Pi.zero_apply, zero_add,
      ih (f := twist (W.degree x.1) f) (g := insertion x g) (fun m ⟨y, hy, hy'⟩ =>
        mul_eq_zero_of_right _ (hf m ⟨y, hy, List.mem_cons_of_mem _ hy'⟩))
        (fun m ⟨y, hy, hy'⟩ => hg _ ⟨y, List.mem_cons_of_mem _ hy, hy'⟩)]
    simp only [twist, insertion, listDegree_cons, koszulSign_add_right]
    rw [koszulSign_comm (W.degree x.1)]
    ring

/-- A variable is unseen by a linear map when all its images are zero. -/
def IsUnseen (L : GradedMap W' W 0) (x : W'.Point) : Prop :=
  ∀ y ∈ L.apply x, y.2 = 0

/-- A formal function composed with a map vanishes on lists with an unseen variable. -/
theorem comap_eq_zero_of_isUnseen (L : GradedMap W' W 0) {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) {m : List W'.Point} (hm : ∃ x ∈ m, IsUnseen L x) :
    comap L f m = 0 := by
  induction m generalizing f with
  | nil => simp at hm
  | cons x l ih =>
    rw [comap_cons]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x', hx', hu⟩ := hm
    rcases List.mem_cons.1 hx' with rfl | hx'
    · have h0 : insertion y f = 0 := by
        funext k
        have h := hf.2.1 [] k y.1 0 0
        simp only [smul_zero, zero_smul, List.nil_append] at h
        show f (y :: k) = 0
        rw [show y = ⟨y.1, 0⟩ from Sigma.ext rfl (heq_of_eq (hu y hy))]
        exact h
      rw [h0]
      exact List.sum_eq_zero fun z hz => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
        rfl
    · exact ih (insertion_mem hf y) ⟨x', hx', hu⟩

/-- Composed with two maps, two formal functions multiply on separated variables. -/
theorem mul_comap_append {W₁ W₂ : GradedSpace.{0}} (L₁ : GradedMap W W₁ 0)
    (L₂ : GradedMap W W₂ 0) {f : List W₁.Point → R} {g : List W₂.Point → R}
    (hf : f ∈ formalFunctionals W₁ R) (hg : g ∈ formalFunctionals W₂ R) {l₁ l₂ : List W.Point}
    (h₁ : ∀ x ∈ l₁, IsUnseen L₂ x) (h₂ : ∀ x ∈ l₂, IsUnseen L₁ x) :
    mul (comap L₁ f) (comap L₂ g) (l₁ ++ l₂) = comap L₁ f l₁ * comap L₂ g l₂ ∧
      mul (comap L₁ f) (comap L₂ g) (l₂ ++ l₁) =
        koszulSign R (W.listDegree l₁) (W.listDegree l₂) * (comap L₁ f l₁ * comap L₂ g l₂) :=
  have hf' : ∀ m, (∃ x ∈ m, x ∈ l₂) → comap L₁ f m = 0 := fun _ ⟨x, hx, hx'⟩ =>
    comap_eq_zero_of_isUnseen L₁ hf ⟨x, hx, h₂ x hx'⟩
  have hg' : ∀ m, (∃ x ∈ m, x ∈ l₁) → comap L₂ g m = 0 := fun _ ⟨x, hx, hx'⟩ =>
    comap_eq_zero_of_isUnseen L₂ hg ⟨x, hx, h₁ x hx'⟩
  ⟨mul_append hf' hg', mul_append_swap hf' hg'⟩

/-! ### States -/

variable {n : ℕ} {N N' : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N']
  {ι ρ ρ' : Type} {aPart : Set N} {aPart' : Set N'} {deg : ρ → ℕ} {deg' : ρ' → ℕ}

/-- A composite field that vanishes on the image of `j` is unseen by the restriction along `j`. -/
theorem isUnseen_field {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j)
    (ha : aPart' = j ⁻¹' aPart) (res : ρ → Option ρ')
    (hres : ∀ r r', res r = some r' → deg' r' = deg r) {inA : Bool} {I : {I : List ι // I ≠ []}}
    {q : ℕ} (α : sideForms n N (bif inA then aPart else aPartᶜ) q) (hα : ∀ y, α.1 (j y) = 0) :
    IsUnseen (restrictionParts j hj ha res hres)
      (⟨Sum.inr (inA, I, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) := by
  intro y hy
  obtain rfl := List.mem_singleton.1 hy
  refine Subtype.ext (funext fun z => ?_)
  ext v
  show Manifold.pullback (𝓡 n) (𝓡 n) j α.1 z v = 0
  rw [Manifold.pullback_apply, hα]
  rfl

/-- A residual coordinate outside the domain of `res` is unseen. -/
theorem isUnseen_residual {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j)
    (ha : aPart' = j ⁻¹' aPart) {res : ρ → Option ρ'}
    (hres : ∀ r r', res r = some r' → deg' r' = deg r) {b : Bool} {i : ι} {r : ρ}
    (hr : res r = none) (v : ℝ) :
    IsUnseen (restrictionParts j hj ha res hres)
      (⟨Sum.inl (b, i, r), v⟩ : (compositeSpace n N ι ρ aPart deg).Point) := by
  intro y hy
  simp [GradedMap.apply, restrictionParts, hr] at hy

/-! ### Disjoint unions -/

variable {P₁ P₂ P : PolarisedManifold n}

/-- A variable **of one piece**, the one where `side` and `resSide` are true: a composite field
vanishing on the boundary of the other piece or a residual coordinate of the piece itself. -/
def IsOfPiece (side : (P₁.N ⊕ P₂.N) → Bool) {W : ResidualSpace P} (resSide : W.Res → Bool)
    (G : BoundaryGluing P₁ P₂ P) :
    (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → Prop
  | ⟨Sum.inl (_, _, r), _⟩ => resSide r = true
  | ⟨Sum.inr _, α⟩ => ∀ z, side (G.outer z) = false → α.1 z = 0

variable {G : BoundaryGluing P₁ P₂ P} {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
  {W : ResidualSpace P} {res : W.Res ≃ W₁.Res ⊕ W₂.Res}
  {ψ₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → LaurentSeries ℂ}
  {ψ₂ : List (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg).Point → LaurentSeries ℂ}
  {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
  {j₁ : P₁.N → P.N} {j₂ : P₂.N → P.N} {hj₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₁}
  {hj₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₂} {ha₁ : P₁.aPart = j₁ ⁻¹' P.aPart}
  {ha₂ : P₂.aPart = j₂ ⁻¹' P.aPart}
  {h₁ : ∀ r r', (res r).getLeft? = some r' → W₁.deg r' = W.deg r}
  {h₂ : ∀ r r', (res r).getRight? = some r' → W₂.deg r' = W.deg r}

/-- The product on a disjoint union is unique: the product of the states restricted along the
inclusions over the two summands. -/
theorem isProductState_eq (h : IsProductState G res ψ₁ ψ₂ ψ)
    (ho₁ : ∀ y, G.outer (j₁ y) = Sum.inl y) (ho₂ : ∀ y, G.outer (j₂ y) = Sum.inr y) :
    ψ = mul (comap (restrictionParts j₁ hj₁ ha₁ (fun r => (res r).getLeft?) h₁) ψ₁)
      (comap (restrictionParts j₂ hj₂ ha₂ (fun r => (res r).getRight?) h₂) ψ₂) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hb₁, hb₂, g₁, g₂, hp₁, hp₂, rfl⟩ := h
  obtain rfl : k₁ = j₁ := funext fun y => G.outer_spec.2.1 ((hp₁ y).trans (ho₁ y).symm)
  obtain rfl : k₂ = j₂ := funext fun y => G.outer_spec.2.1 ((hp₂ y).trans (ho₂ y).symm)
  rfl

/-- **The product on a disjoint union**: on variables of the first piece followed by variables of
the second it is the product of the two states on the restrictions, and in the other order that
with the Koszul sign. -/
theorem isProductState_append (h : IsProductState G res ψ₁ ψ₂ ψ)
    (ho₁ : ∀ y, G.outer (j₁ y) = Sum.inl y) (ho₂ : ∀ y, G.outer (j₂ y) = Sum.inr y)
    (hψ₁ : ψ₁ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (hψ₂ : ψ₂ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (l₁ l₂ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point)
    (hl₁ : ∀ x ∈ l₁, IsOfPiece Sum.isLeft (fun r => (res r).isLeft) G x)
    (hl₂ : ∀ x ∈ l₂, IsOfPiece Sum.isRight (fun r => (res r).isRight) G x) :
    ψ (l₁ ++ l₂) =
        comap (restrictionParts j₁ hj₁ ha₁ (fun r => (res r).getLeft?) h₁) ψ₁ l₁ *
          comap (restrictionParts j₂ hj₂ ha₂ (fun r => (res r).getRight?) h₂) ψ₂ l₂ ∧
      ψ (l₂ ++ l₁) = koszulSign (LaurentSeries ℂ)
        ((compositeSpace n P.N ι W.Res P.aPart W.deg).listDegree l₁)
        ((compositeSpace n P.N ι W.Res P.aPart W.deg).listDegree l₂) *
          (comap (restrictionParts j₁ hj₁ ha₁ (fun r => (res r).getLeft?) h₁) ψ₁ l₁ *
            comap (restrictionParts j₂ hj₂ ha₂ (fun r => (res r).getRight?) h₂) ψ₂ l₂) := by
  rw [isProductState_eq h ho₁ ho₂ (hj₁ := hj₁) (hj₂ := hj₂) (ha₁ := ha₁) (ha₂ := ha₂) (h₁ := h₁)
    (h₂ := h₂)]
  refine mul_comap_append _ _ hψ₁ hψ₂ (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩ := x
    · refine isUnseen_residual hj₂ ha₂ h₂ ?_ α
      have hr : (res r).isLeft = true := hl₁ _ hx
      cases hres : res r <;> simp_all
    · exact isUnseen_field hj₂ ha₂ _ h₂ α fun y => hl₁ _ hx (j₂ y) (by rw [ho₂]; rfl)
  · obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩ := x
    · refine isUnseen_residual hj₁ ha₁ h₁ ?_ α
      have hr : (res r).isRight = true := hl₂ _ hx
      cases hres : res r <;> simp_all
    · exact isUnseen_field hj₁ ha₁ _ h₁ α fun y => hl₂ _ hx (j₁ y) (by rw [ho₁]; rfl)

end QuantisationTheory.BVBFV.ProductValue

end
