/-
The field theory of Blanchet, Habegger, Masbaum and Vogel on bordisms with p₁-structure.
-/
import Canon.Lemmas.WRT.P1.Proofs.Form

/-!
# The field theory on bordisms with `p₁`-structure

The vector spaces of the surfaces with `p₁`-structure carry a topological quantum field theory with
framed links.  It comes from the one on surfaces with Lagrangian subspaces and bordisms with
weights, and the vectors of 3-manifolds show that it does not depend on the subspaces.

## Main definitions

* `WRT.p1Theory`: the theory.

## Main results

* `WRT.exists_p1TQFT`: the theorem of Blanchet, Habegger, Masbaum and Vogel.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB Manifold BordismB.ClosedOrientedManifold

noncomputable section

namespace WRT

open FurtherNotions.QuantumAction (theory theory_linkMap_mk theory_unit_mk stateSpace_induction)

variable {p : ℕ} {A κ : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

include hp hA

/-- The weights act by the powers of `κ`. -/
theorem theory_isWeightScalar : (theory hp hA).IsWeightScalar (kappa p A) := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  intro S T W K
  refine LinearMap.ext fun x => ?_
  induction x using stateSpace_induction with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | smul a v hv => rw [map_smul, map_smul, hv]
  | mk E M L =>
    obtain ⟨X, LX, j₁, j₂, hg, hL⟩ := ExtendedBordismB.exists_gluing_links M W L K
    have hg' : M.IsGluing ⟨W.toBordismB, 0⟩ ⟨X.toBordismB, X.weight + -W.weight⟩ j₁ j₂ := by
      obtain ⟨h, β, hβ, hw⟩ := hg
      refine ⟨h, β, hβ, ?_⟩
      change X.weight + -W.weight = M.weight + 0 - _
      rw [hw]
      ring
    rw [theory_linkMap_mk hp hA hg hL, LinearMap.smul_apply, theory_linkMap_mk hp hA hg' hL,
      Checks.WRT.mk_weight_add hp hA' X LX, smul_smul,
      ← zpow_add₀ (Checks.WRT.kappa_ne_zero hp hA'), add_neg_cancel, zpow_zero, one_smul]

variable (C : P1Scalars (kappa p A)) {S T : P1Surface}

/-- **Gluing on a bordism** acts on the vectors of fillings. -/
theorem linkPhi_weightedVector {M : P1Cobordism P1Surface.empty S} {W : P1Cobordism S T}
    {X : P1Cobordism P1Surface.empty T} {j₁ j₂} (h : M.IsGluing W X j₁ j₂)
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier}
    {J : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier}
    (hJ : (J : Set X.bordism.carrier) =
      j₁ '' (L : Set M.bordism.carrier) ∪ j₂ '' (K : Set W.bordism.carrier))
    (Λ : S.manifold.Lagr) (Λ' : T.manifold.Lagr) :
    C.linkPhi (theory hp hA) W K Λ Λ' (weightedVector C Λ ⟨M, L⟩) =
      weightedVector C Λ' ⟨X, J⟩ := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨β, hβ, -⟩ := Λ.2
  let n : ℤ := 0 + 0 - β.maslovIndexB (M.bordism.pushLagrangian emptyLagr.1) Λ.1
    (W.bordism.pullLagrangian Λ'.1)
  have hg : (M.ext emptyLagr Λ 0).IsGluing (W.ext Λ Λ' 0) (X.ext emptyLagr Λ' n) j₁ j₂ :=
    ⟨h.1, β, hβ, rfl⟩
  have e := (theory_linkMap_mk hp hA hg hJ).trans ((congrArg (fun k => StateSpace.mk p A
    (X.ext emptyLagr Λ' k) J) (zero_add n).symm).trans
      (Checks.WRT.mk_weight_add hp hA' (X.ext emptyLagr Λ' 0) J n))
  refine (LinearMap.map_smul (C.linkPhi (theory hp hA) W K Λ Λ') _ _).trans ?_
  refine (congrArg (C.c M emptyLagr Λ • C.c W Λ Λ' • ·) e).trans ?_
  rw [smul_smul, smul_smul, ← C.gluing ⟨j₁, j₂, h, hg⟩]
  rfl

omit hp hA in
/-- Linear maps that agree on the vectors of fillings are equal. -/
theorem P1StateSpace.hom_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : P1StateSpace p A κ S →ₗ[ℂ] V}
    (h : ∀ (M : P1Cobordism P1Surface.empty S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier),
      f (P1StateSpace.mk p A κ M L) = g (P1StateSpace.mk p A κ M L)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring (h M.1 M.2))

variable {C} (hC : ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty) (h : ℤ),
  X.defect = h → C.c X emptyLagr emptyLagr = (κ ^ (-h) : ℂˣ))

include hC

/-- The spaces of surfaces with `p₁`-structure and those of surfaces with Lagrangian subspaces. -/
def p1Marking : C.Marking (theory hp hA) (P1StateSpace p A κ) where
  equiv _ Λ := P1StateSpace.equiv hp (IsPrimitiveRoot.coe_units_iff.2
    (hA ▸ IsPrimitiveRoot.orderOf A)) hC Λ
  equiv_eq S Λ Λ' := by
    have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
    refine LinearMap.congr_fun (f := (P1StateSpace.equiv hp hA' hC Λ').toLinearMap)
      (g := C.linkPhi (theory hp hA) (P1Cobordism.cylinder S) ∅ Λ Λ' ∘ₗ
        (P1StateSpace.equiv hp hA' hC Λ).toLinearMap) (P1StateSpace.hom_ext fun M L => ?_)
    obtain ⟨X, j₁, j₂, h⟩ := P1CobordismClass.exists_isGluing M (P1Cobordism.cylinder S)
    obtain ⟨J, hJ⟩ := h.1.exists_framedLink L ∅
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, P1StateSpace.equiv_mk,
      P1StateSpace.equiv_mk, linkPhi_weightedVector hp hA C h hJ Λ Λ',
      ← linkPhi_weightedVector hp hA C h hJ Λ' Λ', P1Scalars.linkPhi_cylinder]
    rfl

/-- The vector of a filling, read in a Lagrangian subspace. -/
theorem p1Marking_equiv_mk (Λ : S.manifold.Lagr) (M : P1Cobordism P1Surface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier) :
    (p1Marking hp hA hC).equiv S Λ (P1StateSpace.mk p A κ M L) = weightedVector C Λ ⟨M, L⟩ :=
  P1StateSpace.equiv_mk hp (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) hC Λ
    M L

/-- The field theory on bordisms with `p₁`-structure. -/
def p1Theory : P1LinkTQFT (P1StateSpace p A κ) :=
  (p1Marking hp hA hC).theory (theory_isWeightScalar hp hA)

/-- The map of a bordism glues it on. -/
theorem p1Theory_map_mk {M : P1Cobordism P1Surface.empty S} {W : P1Cobordism S T}
    {X : P1Cobordism P1Surface.empty T} {j₁ j₂} (h : M.IsGluing W X j₁ j₂)
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier}
    {J : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier}
    (hJ : (J : Set X.bordism.carrier) =
      j₁ '' (L : Set M.bordism.carrier) ∪ j₂ '' (K : Set W.bordism.carrier)) :
    (p1Theory hp hA hC).map W K (P1StateSpace.mk p A κ M L) = P1StateSpace.mk p A κ X J := by
  let Λ := P1Scalars.Marking.lagr S
  let Λ' := P1Scalars.Marking.lagr T
  refine ((p1Marking hp hA hC).equiv T Λ').injective ?_
  refine ((p1Marking hp hA hC).equiv_map (theory_isWeightScalar hp hA) W K Λ Λ' _).trans ?_
  rw [p1Marking_equiv_mk, p1Marking_equiv_mk]
  exact linkPhi_weightedVector hp hA C h hJ Λ Λ'

/-- The vector of a closed manifold is the value of its invariant. -/
theorem p1Theory_unit_mk {X : P1Cobordism P1Surface.empty P1Surface.empty}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier} {z : ℂ} (h : IsP1Value p A κ X L z) :
    (p1Theory hp hA hC).unit (P1StateSpace.mk p A κ X L) = z := by
  obtain ⟨n, w, hn, hw, rfl⟩ := h
  refine (congrArg (theory hp hA).unit (p1Marking_equiv_mk hp hA hC emptyLagr X L)).trans ?_
  refine (LinearEquiv.map_smul (theory hp hA).unit _ _).trans ?_
  rw [hC X n hn]
  exact congrArg _ (theory_unit_mk hp hA hw)

omit hp hA hC in
/-- The scalar of a disjoint union of two fillings. -/
theorem c_sum_relabelIn (C : P1Scalars (kappa p A)) (M : P1Cobordism P1Surface.empty S)
    (M' : P1Cobordism P1Surface.empty T)
    (Λ : S.manifold.Lagr) (Λ' : T.manifold.Lagr) :
    C.c ((M.sum M').relabelIn _ (P1Surface.preserves_emptySum P1Surface.empty).symm) emptyLagr
      (P1Surface.lagrSum Λ Λ') = C.c M emptyLagr Λ * C.c M' emptyLagr Λ' * C.v S T Λ Λ' := by
  let E := P1Surface.empty
  let N := (M.sum M').relabelIn _ (P1Surface.preserves_emptySum E).symm
  have h₀ : (N.relabelIn _ (P1Surface.preserves_emptySum E)).Equiv (M.sum M') :=
    P1Cobordism.Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun p => isEmptyElim p.2) (fun _ => rfl) fun x u => by
        change _ = (M.sum M').p1Structure.toFun x (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) id x u.2)
        rw [mfderiv_id]
        rfl
  have := subsingleton_cohomology_of_isEmpty E.manifold
  have h₁ := C.gluing (P1Cobordism.glues_relabelIn N _ (P1Surface.preserves_emptySum E)
    (L' := emptyLagr.sum emptyLagr) (L := emptyLagr) (Subsingleton.elim _ _)
    (P1Surface.lagrSum Λ Λ'))
  have h₂ := C.emptySum E emptyLagr
  have h₃ := C.sum M M' emptyLagr emptyLagr Λ Λ'
  have h₄ := (C.congr h₀ (emptyLagr.sum emptyLagr) (P1Surface.lagrSum Λ Λ')).symm.trans h₁
  rw [zpow_zero, mul_one] at h₄
  have h₅ : C.c N emptyLagr (P1Surface.lagrSum Λ Λ') =
      C.c (M.sum M') (emptyLagr.sum emptyLagr) (Λ.sum Λ') * C.v E E emptyLagr emptyLagr := by
    refine Eq.trans ?_ (congrArg (· * C.v E E emptyLagr emptyLagr) h₄.symm)
    linear_combination -C.c N emptyLagr (P1Surface.lagrSum Λ Λ') * h₂
  exact h₅.trans h₃

omit hC in
/-- The vector of a disjoint union of two fillings. -/
theorem weightedVector_sum (M : P1Cobordism P1Surface.empty S) (M' : P1Cobordism P1Surface.empty T)
    (J : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').bordism.carrier)
    (Λ : S.manifold.Lagr) (Λ' : T.manifold.Lagr) :
    weightedVector C (p := p) (A := A) (P1Surface.lagrSum Λ Λ') ⟨(M.sum M').relabelIn _
      (P1Surface.preserves_emptySum P1Surface.empty).symm, J⟩ =
    (C.c M emptyLagr Λ * C.c M' emptyLagr Λ' * C.v S T Λ Λ') •
      StateSpace.mk p A ((M.ext emptyLagr Λ 0).sum (M'.ext emptyLagr Λ' 0)) J := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have h' := StateSpace.mk_relabelIn hp hA' (E₀ := P1Surface.empty.ext emptyLagr)
    ((M.ext emptyLagr Λ 0).sum (M'.ext emptyLagr Λ' 0)) J _
    (P1Surface.preserves_emptySum P1Surface.empty).symm.orientation 0
  rw [show (0 : ℤ) - ((M.ext emptyLagr Λ 0).sum (M'.ext emptyLagr Λ' 0)).weight = 0 from rfl,
    zpow_zero, one_smul] at h'
  rw [← c_sum_relabelIn, ← h']
  rfl

/-- The isomorphism for a disjoint union takes disjoint unions of fillings. -/
theorem p1Theory_tensor_mk (M : P1Cobordism P1Surface.empty S) (M' : P1Cobordism P1Surface.empty T)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.bordism.carrier)
    (J : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').bordism.carrier)
    (hJ : (J : Set (M.sum M').bordism.carrier) =
      Sum.inl '' (L : Set M.bordism.carrier) ∪ Sum.inr '' (L' : Set M'.bordism.carrier)) :
    (p1Theory hp hA hC).tensor S T (P1StateSpace.mk p A κ M L ⊗ₜ[ℂ] P1StateSpace.mk p A κ M' L') =
      P1StateSpace.mk p A κ
        ((M.sum M').relabelIn _ (P1Surface.preserves_emptySum P1Surface.empty).symm) J := by
  let Λ := P1Scalars.Marking.lagr S
  let Λ' := P1Scalars.Marking.lagr T
  refine ((p1Marking hp hA hC).equiv (S.sum T) (P1Surface.lagrSum Λ Λ')).injective ?_
  refine ((p1Marking hp hA hC).equiv_tensor Λ Λ' _ _).trans ?_
  refine Eq.trans ?_ (p1Marking_equiv_mk hp hA hC (P1Surface.lagrSum Λ Λ') ((M.sum M').relabelIn _
    (P1Surface.preserves_emptySum P1Surface.empty).symm) J).symm
  refine Eq.trans ?_ (weightedVector_sum hp hA M M' J Λ Λ').symm
  rw [p1Marking_equiv_mk, p1Marking_equiv_mk, weightedVector, weightedVector,
    TensorProduct.smul_tmul_smul, map_smul, P1Scalars.linkUnion_apply]
  exact (smul_smul _ _ _).trans (congrArg _ ((exists_tqft_proved p hp A hA).2.2.1.choose_spec.2.1
    (S.ext Λ) (T.ext Λ') _ _ (M.ext emptyLagr Λ 0) L (M'.ext emptyLagr Λ' 0) L' J hJ))

/-- The skeins of a handlebody span the space of its boundary. -/
theorem exists_skeinModule_toP1StateSpace (H : P1Cobordism P1Surface.empty S) {g : ℕ}
    (hg : Nonempty (H.bordism.carrier ≃ₜ Manifold3.handlebody g)) :
    ∃ f : Skein.SkeinModule H.bordism.orientation ℂ A →ₗ[ℂ] P1StateSpace p A κ S,
      Function.Surjective f ∧ ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.bordism.carrier,
        f (Skein.SkeinModule.mk H.bordism.orientation ℂ A L) = P1StateSpace.mk p A κ H L := by
  let Λ := P1Scalars.Marking.lagr S
  let e := (p1Marking hp hA hC).equiv S Λ
  obtain ⟨f, hf, h⟩ : ∃ f : Skein.SkeinModule H.bordism.orientation ℂ A →ₗ[ℂ]
      StateSpace p A (S.ext Λ), Function.Surjective f ∧
        ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.bordism.carrier,
          f (Skein.SkeinModule.mk H.bordism.orientation ℂ A L) =
            StateSpace.mk p A (H.ext emptyLagr Λ 0) L :=
    (exists_tqft_proved p hp A hA).2.2.2.1 (S.ext Λ) _ (H.ext emptyLagr Λ 0) g hg
  refine ⟨C.c H emptyLagr Λ • e.symm.toLinearMap ∘ₗ f, fun y => ?_, fun L => e.injective ?_⟩
  · obtain ⟨x, hx⟩ := hf ((C.c H emptyLagr Λ)⁻¹ • e y)
    refine ⟨x, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hx, map_smul, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, smul_inv_smul₀ (C.c_ne_zero _ _ _)]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, h, map_smul, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact (p1Marking_equiv_mk hp hA hC Λ H L).symm

omit hp hA hC in
/-- **The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel** on surfaces
and 3-manifolds with `p₁`-structure: the theorem `WRT.exists_tqft` with these structures in the
place of Lagrangian subspaces and weights.

Let `A` be a root of unity of order `2p`, `p ≥ 3`, and `κ` a cube root of `WRT.kappa p A`.

* The invariant `θ_p` has exactly one value on every closed 3-manifold with a framed link.
* The vector spaces of the universal construction have finite dimension.
* They carry a symmetric monoidal functor on bordisms with framed links.  A bordism is glued on, a
  disjoint union gives the tensor product, and a closed 3-manifold gives the value of `θ_p`.
* For a handlebody `H` the vectors `[H, L]` give a surjective map from its skein module.
* There is a sesquilinear form with `⟨[M₁, L₁], [M₂, L₂]⟩ = κ ^ h θ_p(M₁ ∪ (-M₂), L₁ ∪ L₂)`, for
  every `p₁`-structure on `-M₂` with the given restriction to the boundary, where `h` is the
  Hirzebruch defect of the double `M₂ ∪ (-M₂)`.  So it is the value of `θ_p` if `h = 0`. -/
theorem exists_p1TQFT (p : ℕ) (hp : 3 ≤ p) (A κ : ℂˣ) (hA : orderOf A = 2 * p)
    (hκ : (κ : ℂ) ^ 3 = kappa p A) :
    (∀ (X : P1Cobordism P1Surface.empty P1Surface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier), ∃! z, IsP1Value p A κ X L z) ∧
    (∀ S, Module.Finite ℂ (P1StateSpace p A κ S)) ∧
    (∃ Z : P1LinkTQFT (P1StateSpace p A κ),
      (∀ (S T : P1Surface) (M : P1Cobordism P1Surface.empty S) (W : P1Cobordism S T)
          (X : P1Cobordism P1Surface.empty T) (j₁ j₂)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier)
          (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier)
          (J : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier), M.IsGluing W X j₁ j₂ →
          (J : Set X.bordism.carrier) =
            j₁ '' (L : Set M.bordism.carrier) ∪ j₂ '' (K : Set W.bordism.carrier) →
          Z.map W K (P1StateSpace.mk p A κ M L) = P1StateSpace.mk p A κ X J) ∧
      (∀ (S T : P1Surface) (M : P1Cobordism P1Surface.empty S)
          (M' : P1Cobordism P1Surface.empty T)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier)
          (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.bordism.carrier)
          (J : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').bordism.carrier),
          (J : Set (M.sum M').bordism.carrier) =
            Sum.inl '' (L : Set M.bordism.carrier) ∪ Sum.inr '' (L' : Set M'.bordism.carrier) →
          Z.tensor S T (P1StateSpace.mk p A κ M L ⊗ₜ[ℂ] P1StateSpace.mk p A κ M' L') =
            P1StateSpace.mk p A κ
              ((M.sum M').relabelIn _ (P1Surface.preserves_emptySum P1Surface.empty).symm) J) ∧
      ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier) (z : ℂ), IsP1Value p A κ X L z →
        Z.unit (P1StateSpace.mk p A κ X L) = z) ∧
    (∀ (S : P1Surface) (H : P1Cobordism P1Surface.empty S) (g : ℕ),
      Nonempty (H.bordism.carrier ≃ₜ Manifold3.handlebody g) →
      ∃ f : Skein.SkeinModule H.bordism.orientation ℂ A →ₗ[ℂ] P1StateSpace p A κ S,
        Function.Surjective f ∧ ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.bordism.carrier,
          f (Skein.SkeinModule.mk H.bordism.orientation ℂ A L) = P1StateSpace.mk p A κ H L) ∧
    ∀ S : P1Surface, ∃ B : P1StateSpace p A κ S →ₗ[ℂ] P1StateSpace p A κ S →ₗ⋆[ℂ] ℂ,
      ∀ (M₁ : P1Cobordism P1Surface.empty S)
        (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.bordism.carrier)
        (M₂ : P1Cobordism P1Surface.empty S)
        (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.bordism.carrier) (γ h₁ h₂)
        (D : P1Cobordism P1Surface.empty P1Surface.empty) (i₁ i₂) (h : ℤ),
        M₂.IsGluing (⟨M₂.bordism.reverse, γ, h₁, h₂⟩ : P1Cobordism S P1Surface.empty) D i₁ i₂ →
        D.defect = h →
        ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier) (j₁ j₂) (z : ℂ),
          M₁.IsGluing (⟨M₂.bordism.reverse, γ, h₁, h₂⟩ : P1Cobordism S P1Surface.empty) X j₁ j₂ →
          (L : Set X.bordism.carrier) =
            j₁ '' (L₁ : Set M₁.bordism.carrier) ∪ j₂ '' (L₂ : Set M₂.bordism.carrier) →
          IsP1Value p A κ X L z →
          B (P1StateSpace.mk p A κ M₁ L₁) (P1StateSpace.mk p A κ M₂ L₂) = κ ^ h * z := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨C, hC⟩ := exists_p1Scalars_kappa (p := p) (A := A) hκ
  refine ⟨fun X L => existsUnique_isP1Value hp hA' X L, fun S => ?_, ⟨p1Theory hp hA hC,
    fun S T M W X j₁ j₂ L K J h hJ => p1Theory_map_mk hp hA hC h hJ,
    fun S T M M' L L' J hJ => p1Theory_tensor_mk hp hA hC M M' L L' J hJ,
    fun X L z hz => p1Theory_unit_mk hp hA hC hz⟩,
    fun S H g hg => exists_skeinModule_toP1StateSpace hp hA hC H hg,
    exists_p1Form hp hA hκ hC⟩
  let Λ := P1Scalars.Marking.lagr S
  have := (exists_tqft_proved p hp A hA).2.1 (S.ext Λ)
  exact Module.Finite.equiv ((p1Marking hp hA hC).equiv S Λ).symm

end WRT

end
