import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.UniversalLinkInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# The value of the states of the bead calculus

`Canon.BeadCalculus.value` carries a state of beads up through a path of directed slices and
multiplies the values of the circles under a linear form `μ`. For a closed diagram and a form that
does not see cyclic permutations this is the form `μ ⊗ ⋯ ⊗ μ` on the tensor of the products of the
beads along the components, `Published3.Links.BeadDecoration.componentProducts`.

## Main results

* `Published3.Links.BeadStateValue.value_eq_of_draws`: the value of a closed diagram.
-/

noncomputable section

namespace Published3.Links.BeadStateValue

open Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open Diagram Diagram.Sliced LinkBeads UniversalLinkInvariant
open scoped TensorProduct

universe u₁ u₂

/-- The value of a closed diagram, from the products of the letters on its circles. -/
private theorem value_eq_piTensorForm {κ : Type*} (d : Canon.SlicedTangle κ (NoCoupon κ) [] [])
    {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
    (hv : Canon.IsRibbonElement R v) {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (st : BeadState k H) :
    value hv μ d.slices [] st = st.scalar * Hopf.piTensorForm k (fun _ => μ)
      (PiTensorProduct.map (fun _ => readFrom 0) (wordTensor hv d)) := by
  have hm : Models μ (fun _ => 0) (lineEnds (StrandTrace.initial ([] : List (Canon.TangleEnd κ))) ++
      lineBottom (StrandTrace.initial ([] : List (Canon.TangleEnd κ))))
      (fun _ => 1) ([] ++ pairsLine []) ({ st with scalar := 1 } : BeadState k H) := by
    refine ⟨by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom],
      by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom],
      by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom], ?_⟩
    exact (Finset.prod_eq_one fun i _ => i.elim0).symm
  have h₁ : value hv μ d.slices [] { st with scalar := 1 } =
      piecesValue μ d.numComponents (wordTensor hv d) := by
    refine (value_closePairs_eq hv hμ 1 [] d.slices d.isPath _ _ (piecesValue μ _)
      (fun g _ _ hg => ?_) rfl hm).trans ?_
    · simp [BeadState.closePairs, hg.scalar, piecesValue, lineBottom]
    rw [← addWord_tprod hv (crossingLegs hv) (fun _ e => e.1) (fun _ e => e.2)
      (crossingElement_eq_sum hv)]
    rfl
  have h₂ := value_smul_scalar hv μ d.slices [] { st with scalar := 1 } st.scalar
  rw [h₁] at h₂
  refine Eq.trans (by simp) (h₂.trans (congrArg _ ?_))
  refine LinearMap.congr_fun (g := Hopf.piTensorForm k (fun _ => μ) ∘ₗ
    PiTensorProduct.map fun _ => readFrom 0)
      (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)) _
  simp [piecesValue, readFrom_zero, letterProduct, Hopf.piTensorForm_tprod]

/-- Other starting points on the same components, in any order, do not change the value of a
linear form that does not see cyclic permutations. -/
theorem piTensorForm_componentProducts_eq {w : List (List Elementary)} {m n : ℕ}
    {g : Fin m → ℕ × Bool × ℕ} {g' : Fin n → ℕ × Bool × ℕ} {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] (R : H ⊗[k] H) (v : H) {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (hw : IsSliced w 0 0) (hg : IsStart w g) (ord : Fin n ≃ Fin m)
    (h : ∀ i, g' i ∈ orbit w (g (ord i))) :
    Hopf.piTensorForm k (fun _ => μ) (BeadDecoration.componentProducts k R v w g') =
      Hopf.piTensorForm k (fun _ => μ) (BeadDecoration.componentProducts k R v w g) := by
  have key : ∀ {l : ℕ} (x : ⨂[k] _ : Fin l, H), Hopf.piTensorForm k (fun _ => μ) x =
      Hopf.piTensorForm k (fun _ => LinearMap.id) (PiTensorProduct.map (fun _ => μ) x) := by
    intro l x
    refine LinearMap.congr_fun (g := Hopf.piTensorForm k (fun _ => LinearMap.id) ∘ₗ
      PiTensorProduct.map fun _ => μ) (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)) x
    simp [Hopf.piTensorForm_tprod]
  rw [key, map_componentProducts_eq_reindex R v hμ hw hg ord h, piTensorForm_reindex, ← key]

/-- **Values of closed diagrams agree.** Let the word `w` draw the closed sliced diagram `d`. Then
there is one starting point on each component of `w`, numbered as the circles of `d`, such that for
all starting points on the circles, taken in any order, the value of `d` under a linear form `μ`
with `μ (x y) = μ (y x)` is that of `μ ⊗ ⋯ ⊗ μ` on the products of the beads along the components.
-/
theorem value_eq_of_draws {w : List (List Elementary)} {κ : Type*}
    (d : Canon.SlicedTangle κ (NoCoupon κ) [] []) (h : Draws w (d.colourStrands fun _ => ())) :
    ∃ g : Fin d.numComponents → ℕ × Bool × ℕ, IsStart w g ∧
      ∀ {n : ℕ} (ord : Fin n ≃ Fin d.numComponents) (g' : Fin n → ℕ × Bool × ℕ),
        (∀ i, g' i ∈ orbit w (g (ord i))) → ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H]
          [HopfAlgebra k H] {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v) {μ : H →ₗ[k] k}
          (_ : ∀ x y, μ (x * y) = μ (y * x)) (st : BeadState k H),
          Canon.BeadCalculus.value hv μ d.slices [] st =
            st.scalar *
              Hopf.piTensorForm k (fun _ => μ) (BeadDecoration.componentProducts k R v w g') := by
  obtain ⟨g, hg, hf⟩ := exists_componentProducts_eq.{u₁, u₂} d h
  refine ⟨g, hg, fun {n} ord g' hg' {k H} _ _ _ {R v} hv {μ} hμ st => ?_⟩
  refine (value_eq_piTensorForm d hv hμ st).trans (congrArg (st.scalar * ·) ?_)
  exact (congrArg (Hopf.piTensorForm k fun _ => μ) (hf hv)).trans
    (piTensorForm_componentProducts_eq R v hμ h.1 hg ord hg').symm

/-- **The same value from the universal invariant.** A linear form `μ` with `μ (x y) = μ (y x)` on a
ribbon Hopf algebra with balancing element `κ` gives a form on the coinvariants, with the value
`μ (κ x)` at the class of `x`. Its value on the universal invariant of a link is that of
`μ ⊗ ⋯ ⊗ μ` on the products of the beads along the components. -/
theorem exists_form {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
    (hv : Hopf.IsRibbonElement k R v) {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x)) :
    ∃ f : (H ⧸ adjointRelations k H) →ₗ[k] k,
      (∀ x, f (universalQuantumTrace k H x) = μ (Hopf.balancingElement k R v * x)) ∧
        ∀ {w : List (List Elementary)} {b t n : ℕ} {g : Fin n → ℕ × Bool × ℕ}, IsSliced w b t →
          IsStart w g → Hopf.piTensorForm k (fun _ => f) (universalLinkInvariant k R v w g) =
            Hopf.piTensorForm k (fun _ => μ) (BeadDecoration.componentProducts k R v w g) := by
  have hκ := hv.isPivotalElem_balancingElement
  have h : adjointRelations k H ≤
      LinearMap.ker (μ ∘ₗ LinearMap.mulLeft k (Hopf.balancingElement k R v)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    refine (Hopf.map_adjoint_eq_counit_smul_iff _).2 (fun a b => ?_) x y
    have e : Hopf.balancingElement k R v * (b * HopfAlgebra.antipode k (HopfAlgebra.antipode k a)) =
        Hopf.balancingElement k R v * b * Hopf.balancingElement k R v * a *
          HopfAlgebra.antipode k (Hopf.balancingElement k R v) := by
      rw [hκ.antipode_antipode]
      simp only [mul_assoc]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, e, hμ _ (HopfAlgebra.antipode k _), ← mul_assoc, hμ _ b]
    simp only [← mul_assoc, hκ.antipode_mul_cancel, one_mul]
  refine ⟨(adjointRelations k H).liftQ _ h, fun x => rfl, fun hw hg => ?_⟩
  rw [universalLinkInvariant_eq_of_isStart R v hw hg]
  refine LinearMap.congr_fun
    (f := Hopf.piTensorForm k (fun _ => (adjointRelations k H).liftQ _ h) ∘ₗ PiTensorProduct.map _)
    (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)) _
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    Hopf.piTensorForm_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change μ (Hopf.balancingElement k R v * (Ring.inverse (Hopf.balancingElement k R v) * x i)) = _
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hκ.isUnit, one_mul]

end Published3.Links.BeadStateValue

end
