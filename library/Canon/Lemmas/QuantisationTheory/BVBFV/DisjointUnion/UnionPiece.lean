/-
The pieces of a manifold with residual fields as pieces for the Feynman rules.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PieceTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductValue

/-!
# Pieces of manifolds for the two models

The interactions of the two models have constant coefficients, so they pull back along any map.
The restriction of fields to a piece sends a list of variables of the piece to one list, whose
forms are the pull-backs.

## Main results

* `QuantisationTheory.BVBFV.Union.exists_pieceMap`: the piece of a model.
* `QuantisationTheory.BVBFV.Union.comap_eq_of_forall₂`: a functional on lists with one image.
* `QuantisationTheory.BVBFV.Union.havePulledForms_of_forall₂`: those lists have pulled-back forms.
* `QuantisationTheory.BVBFV.Union.eta_compContinuousLinearMap`: the propagators at distinct points.
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {Q P : PolarisedManifold n}

/-- **A piece of one of the two models**: any compatible maps of points carry the interaction. -/
theorem exists_pieceMap {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
    {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons V S Z) (W₁ : ResidualSpace Q) (W : ResidualSpace P) {f : Q.M → P.M}
    {g : Q.N → P.N} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g) (hc : ∀ y, P.incl (g y) = f (Q.incl y)) :
    ∃ φ : PieceMap (V Q) W₁.gaugeData (V P) W.gaugeData, φ.bulk = f ∧ φ.bdry = g ∧
      φ.bulkDeriv = (fun x => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x) ∧
      φ.bdryDeriv = (fun y => mfderiv (𝓡 n) (𝓡 n) g y) ∧ Bijective φ.monomial := by
  have hd : ∀ y, (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (g y)).comp
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) g y) =
      (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (Q.incl y)).comp
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl y) := fun y => by
    have e₁ := mfderiv_comp y (P.smooth_incl.mdifferentiableAt (x := g y) (by simp))
      (hg.mdifferentiableAt (x := y) (by simp))
    have e₂ := mfderiv_comp y (hf.mdifferentiableAt (x := Q.incl y) (by simp))
      (Q.smooth_incl.mdifferentiableAt (x := y) (by simp))
    rw [show P.incl ∘ g = f ∘ Q.incl from funext hc] at e₁
    exact e₁.symm.trans e₂
  cases h with
  | @bf _ _ _ hn 𝔤 _ _ b htr =>
    exact ⟨{
      bulk := f
      bulkDeriv := fun x => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x
      bdry := g
      bdryDeriv := fun y => mfderiv (𝓡 n) (𝓡 n) g y
      monomial := id
      arity_eq := fun _ => rfl
      field_eq := fun _ _ => rfl
      coeff_eq := fun t x => congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)
      incl_eq := hc
      incl_deriv := hd }, rfl, rfl, rfl, rfl, bijective_id⟩
  | @splitChernSimons _ _ _ 𝔤 _ _ B e hB he htr =>
    exact ⟨{
      bulk := f
      bulkDeriv := fun x => mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x
      bdry := g
      bdryDeriv := fun y => mfderiv (𝓡 2) (𝓡 2) g y
      monomial := id
      arity_eq := fun _ => rfl
      field_eq := fun _ _ => rfl
      coeff_eq := fun t x => congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)
      incl_eq := hc
      incl_deriv := hd }, rfl, rfl, rfl, rfl, bijective_id⟩

/-- A functional composed with a map, on a list whose variables have one image each. -/
theorem comap_eq_of_forall₂ {W W' : GradedSpace.{0}} {R : Type*} [CommRing R] (L : GradedMap W' W 0)
    (F : List W.Point → R) {l : List W'.Point} {l' : List W.Point}
    (h : List.Forall₂ (fun x x' => L.apply x = [x']) l l') : comap L F l = F l' := by
  induction h generalizing F with
  | nil => rw [comap_nil]
  | cons hx _ ih =>
    rw [comap_cons, hx, List.map_singleton, List.sum_singleton, ih]
    rfl

/-- A form scaled and pulled back. -/
theorem smul_pulled_eq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p q : ℕ} {α : E [⋀^Fin p]→L[ℝ] ℝ}
    {β : E' [⋀^Fin q]→L[ℝ] ℝ} {D : E' →L[ℝ] E}
    (h : (⟨p, α.compContinuousLinearMap D⟩ : HomForm E') = ⟨q, β⟩) (c : ℝ) :
    HomForm.comp ⟨p, c • α⟩ D = (⟨q, c • β⟩ : HomForm E') := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  rw [← eq_of_heq h]
  exact congrArg (Sigma.mk p) (ContinuousAlternatingMap.ext fun v => rfl)

variable {W₁ : ResidualSpace Q} {W : ResidualSpace P} {V₁ : Interaction n Q.M ι}
  {V : Interaction n P.M ι} (φ : PieceMap V₁ W₁.gaugeData V W.gaugeData)
  {g : Q.N → P.N} (hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g) (ha : Q.aPart = g ⁻¹' P.aPart)
  {res : W.Res → Option W₁.Res} (hres : ∀ r r', res r = some r' → W₁.deg r' = W.deg r)

/-- A variable and its only image: a coordinate in the domain or a composite field. -/
theorem eq_of_apply_eq_singleton {x : (W.gaugeData.variables ι).Point}
    {x' : (W₁.gaugeData.variables ι).Point}
    (hx : (restrictionParts g hg ha res hres).apply x = [x']) :
    (∃ b i r r' v, res r = some r' ∧ x = ⟨Sum.inl (b, i, r), v⟩ ∧ x' = ⟨Sum.inl (b, i, r'), v⟩) ∨
      ∃ b I q α, x = ⟨Sum.inr (b, I, q), α⟩ ∧
        x' = ⟨Sum.inr (b, I, q), sidePullback g hg (preimage_side ha b) q α⟩ := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, v⟩ := x
  · rcases hr : res r with _ | r'
    · simp [GradedMap.apply, restrictionParts, hr] at hx
    · simp only [GradedMap.apply, restrictionParts, hr, Option.toList_some, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at hx
      exact Or.inl ⟨b, i, r, r', v, hr, rfl, hx.symm⟩
  · simp only [GradedMap.apply, restrictionParts, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at hx
    exact Or.inr ⟨b, I, q, v, rfl, hx.symm⟩

/-- **The one list of images has the pulled-back forms.** -/
theorem havePulledForms_of_forall₂ (hφ : φ.bdry = g)
    (hφd : φ.bdryDeriv = fun y => mfderiv (𝓡 n) (𝓡 n) g y)
    (hchi : ∀ r r', res r = some r' → ∀ x,
      (⟨W.deg r, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg r)]→L[ℝ] ℝ from
        (W.chi r).1 (φ.bulk x)).compContinuousLinearMap (φ.bulkDeriv x)⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨W₁.deg r', (W₁.chi r').1 x⟩)
    (hdual : ∀ r r', res r = some r' → ∀ x,
      (⟨n + 1 - W.deg r, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ from
        (W.chiDual r).1 (φ.bulk x)).compContinuousLinearMap (φ.bulkDeriv x)⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨n + 1 - W₁.deg r', (W₁.chiDual r').1 x⟩)
    {l : List (W.gaugeData.variables ι).Point} {l₁ : List (W₁.gaugeData.variables ι).Point}
    (h : List.Forall₂ (fun x x' => (restrictionParts g hg ha res hres).apply x = [x']) l l₁) :
    HavePulledForms φ l₁ l := by
  have hlen := h.length_eq
  have key : ∀ a : Fin l₁.length,
      (∃ b i r r' v, res r = some r' ∧ l.get (Fin.cast hlen.symm a) = ⟨Sum.inl (b, i, r), v⟩ ∧
        l₁.get a = ⟨Sum.inl (b, i, r'), v⟩) ∨
      ∃ b I q α, l.get (Fin.cast hlen.symm a) = ⟨Sum.inr (b, I, q), α⟩ ∧
        l₁.get a = ⟨Sum.inr (b, I, q), sidePullback g hg (preimage_side ha b) q α⟩ := fun a =>
    eq_of_apply_eq_singleton hg ha hres (List.forall₂_iff_get.1 h |>.2 a.1
      (by rw [hlen]; exact a.2) a.2)
  refine ⟨hlen.symm, fun a => ?_, fun a => ?_, fun a b i => ?_, fun a x => ?_, fun a y => ?_⟩
  · rcases key a with ⟨_, _, _, _, _, -, e, e₁⟩ | ⟨_, _, _, _, e, e₁⟩ <;> rw [e, e₁] <;> rfl
  · rcases key a with ⟨c, j, r, r', _, hr, e, e₁⟩ | ⟨_, _, _, _, e, e₁⟩ <;> rw [e, e₁]
    · cases c
      · show (W.deg r : ℤ) - 2 = (W₁.deg r' : ℤ) - 2
        rw [hres r r' hr]
      · show 1 - (W.deg r : ℤ) = 1 - (W₁.deg r' : ℤ)
        rw [hres r r' hr]
    · rfl
  · rcases key a with ⟨c, j, r, r', _, -, e, e₁⟩ | ⟨_, _, _, _, e, e₁⟩ <;> rw [e, e₁]
    · constructor <;> rintro ⟨s, hs⟩ <;> cases hs <;> exact ⟨_, rfl⟩
    · constructor <;> rintro ⟨s, hs⟩ <;> cases hs
  · rcases key a with ⟨c, j, r, r', v, hr, e, e₁⟩ | ⟨_, _, _, _, e, e₁⟩ <;>
      unfold residualForm <;> rw [e, e₁]
    · cases c
      · exact smul_pulled_eq (hdual r r' hr x) _
      · exact smul_pulled_eq (hchi r r' hr x) _
    · exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
  · rcases key a with ⟨c, j, r, r', v, hr, e, e₁⟩ | ⟨c, I, q, α, e, e₁⟩ <;>
      unfold boundaryForm <;> rw [e, e₁]
    · exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
    · rw [hφ, hφd]
      rfl

/-- **The propagator of a piece** at distinct points is the one pulled back. -/
theorem eta_compContinuousLinearMap {f f' : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hf' : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f')
    (η : (p : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (x x' : Q.M) :
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from η (f x, f' x')).compContinuousLinearMap
      (ContinuousLinearMap.prodMap
        (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)
        (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f' x')) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f') η (x, x') := by
  unfold Manifold.pullback
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) (hf'.mdifferentiable (by simp) _)]
  rfl

end QuantisationTheory.BVBFV.Union
