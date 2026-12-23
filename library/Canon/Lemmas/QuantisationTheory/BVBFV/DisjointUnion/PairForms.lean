/-
Forms on pairs of points of a disjoint union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.FormValues
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Transport
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionForms

/-!
# Forms on pairs of points of a disjoint union

A form on the pairs of each piece gives one on the pairs of the union, zero between the pieces.

## Main definitions

* `QuantisationTheory.BVBFV.Union.unionPairForm`: the form.

## Main results

* `QuantisationTheory.BVBFV.Union.isSmoothOnTwoPoints_unionPairForm`: it is smooth on blown-up
  pairs if both forms are.
* `QuantisationTheory.BVBFV.Union.forall_pairs`: the pairs of the union are those of the pieces and
  the mixed ones.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}

section Inclusions

variable {Q R P : PolarisedManifold n} {f : Q.M → P.M} {g : R.M → P.M}

/-- The differential of a product of two maps with bijective differentials is surjective. -/
theorem surjective_mfderiv_prodMap
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g)
    {z : Q.M × R.M} (h₁ : Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f z.1))
    (h₂ : Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g z.2)) :
    Surjective (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f g) z) := by
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)]
  exact h₁.prodMap h₂

variable (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
  (hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g) {η : P.PairForm n}

include hf hg in
/-- **The boundary condition at the first point, over a part of the boundary.** -/
theorem apply_boundary_fst {z : Q.N} {b : R.M} {j : Q.N → P.N}
    (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hjs : Surjective (mfderiv (𝓡 n) (𝓡 n) j z))
    (hji : P.incl ∘ j = f ∘ Q.incl)
    (hgs : Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g b))
    (h : ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) b),
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) η (Q.incl z, b)
        (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z (u i), w i)) = 0)
    (u : Fin n → TangentSpace (𝓡 n) (j z)) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) (g b)) :
    η (P.incl (j z), g b)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z) (u i), w i)) = 0 := by
  choose u' hu using fun i => hjs (u i)
  choose w' hw using fun i => hgs (w i)
  have e : η (Prod.map f g (Q.incl z, b)) (fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) (Q.incl z, b)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z (u' i), w' i)) = 0 := h u' w'
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)] at e
  have hp : P.incl (j z) = f (Q.incl z) := congrFun hji z
  have hD : ∀ v, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z) (mfderiv (𝓡 n) (𝓡 n) j z v) =
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (Q.incl z)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z v) := fun v => by
    have e₁ := DFunLike.congr_fun (mfderiv_comp z (P.smooth_incl.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)) v
    have e₂ := DFunLike.congr_fun (mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (Q.smooth_incl.mdifferentiable (by simp) z)) v
    rw [hji] at e₁
    exact e₁.symm.trans e₂
  have key : ∀ (x : P.M) (V V' : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))), x = f (Q.incl z) → V = V' →
      η (x, g b) V = η (f (Q.incl z), g b) V' := by rintro x V _ rfl rfl; rfl
  refine (key _ _ _ hp (funext fun i => Prod.ext ?_ (hw i).symm)).trans e
  exact ((congrArg (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z)) (hu i)).symm).trans (hD (u' i))

include hf hg in
/-- **The boundary condition at the second point, over a part of the boundary.** -/
theorem apply_boundary_snd {z : R.N} {a : Q.M} {j : R.N → P.N}
    (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hjs : Surjective (mfderiv (𝓡 n) (𝓡 n) j z))
    (hji : P.incl ∘ j = g ∘ R.incl)
    (hfs : Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a))
    (h : ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) a),
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) η (a, R.incl z)
        (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) R.incl z (u i))) = 0)
    (u : Fin n → TangentSpace (𝓡 n) (j z)) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) (f a)) :
    η (f a, P.incl (j z))
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z) (u i))) = 0 := by
  choose u' hu using fun i => hjs (u i)
  choose w' hw using fun i => hfs (w i)
  have e : η (Prod.map f g (a, R.incl z)) (fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) (a, R.incl z)
        (w' i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) R.incl z (u' i))) = 0 := h u' w'
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)] at e
  have hp : P.incl (j z) = g (R.incl z) := congrFun hji z
  have hD : ∀ v, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z) (mfderiv (𝓡 n) (𝓡 n) j z v) =
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g (R.incl z)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) R.incl z v) := fun v => by
    have e₁ := DFunLike.congr_fun (mfderiv_comp z (P.smooth_incl.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)) v
    have e₂ := DFunLike.congr_fun (mfderiv_comp z (hg.mdifferentiable (by simp) _)
      (R.smooth_incl.mdifferentiable (by simp) z)) v
    rw [hji] at e₁
    exact e₁.symm.trans e₂
  have key : ∀ (x : P.M) (V V' : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))), x = g (R.incl z) → V = V' →
      η (f a, x) V = η (f a, g (R.incl z)) V' := by rintro x V _ rfl rfl; rfl
  refine (key _ _ _ hp (funext fun i => Prod.ext (hw i).symm ?_)).trans e
  exact ((congrArg (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (j z)) (hu i)).symm).trans (hD (u' i))

end Inclusions

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S] {q : ℕ}

omit [IsEmpty G.S] in
/-- **A pair of the union** is one of a piece or a mixed one. -/
theorem forall_pairs {p : P.M × P.M → Prop} :
    (∀ z, p z) ↔ (∀ z, p (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) z)) ∧
      (∀ z, p (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr) z)) ∧
      (∀ z, p (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl) z)) ∧
      ∀ z, p (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) z) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, fun _ => h _⟩, fun h => ?_⟩
  rintro ⟨x, y⟩
  revert x y
  refine (forall_pieces G).2 ⟨fun a => (forall_pieces G).2 ⟨fun b => h.1 (a, b),
    fun b => h.2.1 (a, b)⟩, fun a => (forall_pieces G).2 ⟨fun b => h.2.2.1 (a, b),
    fun b => h.2.2.2 (a, b)⟩⟩

/-- A form on the pairs of each piece, as one on the pairs of their disjoint union. -/
def sumPairs (η₁ : P₁.PairForm q) (η₂ : P₂.PairForm q) :
    (z : (P₁.M ⊕ P₂.M) × (P₁.M ⊕ P₂.M)) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin q]→L[ℝ] ℝ
  | (Sum.inl a, Sum.inl b) => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ from η₁ (a, b))
  | (Sum.inr a, Sum.inr b) => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ from η₂ (a, b))
  | _ => 0

variable (η₁ : P₁.PairForm q) (η₂ : P₂.PairForm q)

/-- **The form on the pairs of the union** given by one on the pairs of each piece and zero
between the pieces. -/
def unionPairForm : P.PairForm q :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map (foldDiffeomorph G).symm (foldDiffeomorph G).symm) (sumPairs η₁ η₂)

omit [IsEmpty G.S] in
/-- The differential of a pair of inclusions of summands does nothing. -/
theorem mfderiv_prodMap_inl_inr {A B : PolarisedManifold n} {ι : A.M → P₁.M ⊕ P₂.M}
    {κ : B.M → P₁.M ⊕ P₂.M} (hι : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ι)
    (hκ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ κ)
    (hι' : ∀ a v, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ι a v = v)
    (hκ' : ∀ b v, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) κ b v = v) (z : A.M × B.M)
    (v : TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z) :
    mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map ι κ) z v = v := by
  rw [mfderiv_prodMap (hι.mdifferentiable (by simp) _) (hκ.mdifferentiable (by simp) _)]
  exact Prod.ext (hι' _ _) (hκ' _ _)

/-- The pull-back to a pair of summands. -/
theorem pullback_unionPairForm {A B : PolarisedManifold n} {ι : A.M → P₁.M ⊕ P₂.M}
    {κ : B.M → P₁.M ⊕ P₂.M} (hι : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ι)
    (hκ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ κ)
    (hι' : ∀ a v, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ι a v = v)
    (hκ' : ∀ b v, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) κ b v = v) (z : A.M × B.M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ ι) (G.fold ∘ κ)) (unionPairForm G η₁ η₂) z v =
      sumPairs η₁ η₂ (ι z.1, κ z.2) v := by
  have hΦ := (foldDiffeomorph G).symm.contMDiff
  have hf : ∀ {A : PolarisedManifold n} {ι : A.M → P₁.M ⊕ P₂.M},
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ι → ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ ι) :=
    fun h => G.contMDiff_fold.comp h
  rw [unionPairForm, ← Manifold.pullback_comp ((hΦ.prodMap hΦ).mdifferentiable (by simp))
    (((hf hι).prodMap (hf hκ)).mdifferentiable (by simp))]
  rw [show Prod.map ⇑(foldDiffeomorph G).symm ⇑(foldDiffeomorph G).symm ∘
      Prod.map (G.fold ∘ ι) (G.fold ∘ κ) = Prod.map ι κ from funext fun z =>
    Prod.ext ((foldDiffeomorph G).symm_apply_apply _) ((foldDiffeomorph G).symm_apply_apply _)]
  show sumPairs η₁ η₂ (Prod.map ι κ z) (fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map ι κ) z (v i)) = _
  exact congrArg (sumPairs η₁ η₂ _) (funext fun i => mfderiv_prodMap_inl_inr hι hκ hι' hκ' z (v i))

/-- It is the first form on the first piece. -/
theorem pullback_left_left :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) (unionPairForm G η₁ η₂) = η₁ :=
  funext fun z => ContinuousAlternatingMap.ext fun v =>
    pullback_unionPairForm G η₁ η₂ ContMDiff.inl ContMDiff.inl
      (fun a => DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl a)))
      (fun a => DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl a))) z v

/-- It is the second form on the second piece. -/
theorem pullback_right_right :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) (unionPairForm G η₁ η₂) = η₂ :=
  funext fun z => ContinuousAlternatingMap.ext fun v =>
    pullback_unionPairForm G η₁ η₂ ContMDiff.inr ContMDiff.inr
      (fun a => DFunLike.congr_fun (mfderiv_sumInr (q' := a)))
      (fun a => DFunLike.congr_fun (mfderiv_sumInr (q' := a))) z v

/-- It vanishes between the pieces. -/
theorem pullback_left_right :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr)) (unionPairForm G η₁ η₂) = 0 :=
  funext fun z => ContinuousAlternatingMap.ext fun v =>
    pullback_unionPairForm G η₁ η₂ ContMDiff.inl ContMDiff.inr
      (fun a => DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl a)))
      (fun a => DFunLike.congr_fun (mfderiv_sumInr (q' := a))) z v

/-- It vanishes between the pieces, in either order. -/
theorem pullback_right_left :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) (unionPairForm G η₁ η₂) = 0 :=
  funext fun z => ContinuousAlternatingMap.ext fun v =>
    pullback_unionPairForm G η₁ η₂ ContMDiff.inr ContMDiff.inl
      (fun a => DFunLike.congr_fun (mfderiv_sumInr (q' := a)))
      (fun a => DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl a))) z v

variable {η₁ η₂}

/-- **It is smooth on blown-up pairs** if both forms are. -/
theorem isSmoothOnTwoPoints_unionPairForm (h₁ : IsSmoothOnTwoPoints P₁ η₁)
    (h₂ : IsSmoothOnTwoPoints P₂ η₂) : IsSmoothOnTwoPoints P (unionPairForm G η₁ η₂) := by
  set η := unionPairForm G η₁ η₂
  have hl := isLocalDiffeomorph_left G
  have hr := isLocalDiffeomorph_right G
  have hzero : ∀ {A B : PolarisedManifold n} {f : A.M → P.M} {g : B.M → P.M},
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f →
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g →
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) η = 0 → IsSmoothOnTwoPointsIn P (range f ×ˢ range g) η := by
    intro A B f g hf hg h
    refine (isSmoothOnTwoPointsIn_of_isSmoothFormOn (η := (0 : P.PairForm q))
      Manifold.isSmoothFormOn_zero).congr
      (hf.isLocalHomeomorph.isOpenMap.isOpen_range.prod
        hg.isLocalHomeomorph.isOpenMap.isOpen_range) ?_
    rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ -
    exact eq_zero_of_pullback_apply_eq_zero (x := (a, b))
      (surjective_mfderiv_prodMap hf.contMDiff hg.contMDiff
        ((hf a).mfderivToContinuousLinearEquiv (by simp)).surjective
        ((hg b).mfderivToContinuousLinearEquiv (by simp)).surjective) (congrFun h (a, b))
  refine isSmoothOnTwoPointsIn_univ_iff.1 (isSmoothOnTwoPointsIn_of_local isOpen_univ ?_)
  have ho : ∀ {A : PolarisedManifold n} {f : A.M → P.M},
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f → IsOpen (range f) := fun hf =>
    hf.isLocalHomeomorph.isOpenMap.isOpen_range
  refine fun z _ => (forall_pairs G (p := fun z => ∃ O, IsOpen O ∧ z ∈ O ∧
    IsSmoothOnTwoPointsIn P O η)).2 ⟨fun z => ⟨_, (ho hl).prod (ho hl),
      ⟨mem_range_self _, mem_range_self _⟩,
      isSmoothOnTwoPointsIn_range hl (by rwa [pullback_left_left])⟩,
    fun z => ⟨_, (ho hl).prod (ho hr), ⟨mem_range_self _, mem_range_self _⟩,
      hzero hl hr (pullback_left_right G _ _)⟩,
    fun z => ⟨_, (ho hr).prod (ho hl), ⟨mem_range_self _, mem_range_self _⟩,
      hzero hr hl (pullback_right_left G _ _)⟩,
    fun z => ⟨_, (ho hr).prod (ho hr), ⟨mem_range_self _, mem_range_self _⟩,
      isSmoothOnTwoPointsIn_range hr (by rwa [pullback_right_right])⟩⟩ z

end QuantisationTheory.BVBFV.Union
