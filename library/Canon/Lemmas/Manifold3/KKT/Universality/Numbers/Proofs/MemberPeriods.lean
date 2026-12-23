/-
The signature across the handles of the surgery along a subfamily of Y-graphs.
-/
import Canon.Bridge.Proofs.Manifold.SurgeryCircleMaps
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModel
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleReverse
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.HandleSignature
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.MemberWindings
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.StepData

/-!
# The handles of a subfamily of Y-graphs

The surgery along a subfamily is done in two stages, first on the components at the slots of the
nodes.  The winding functions of the slots extend to the middle manifold, where they detect the
new cores of the first stage and the carried cores of the second.  So the bounding manifolds at
the two sides of the handles differ by a class whose signature is the difference of theirs.

## Main results

* `Manifold3.KKT.exists_middle_circleMaps`: two stages and the maps detecting their circles.
* `Manifold3.KKT.hasSignatureDifference_memberSet`: the signature.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open BordismPresentation.Signature
open Canon (coreCircle IsFramedSurgeryGluing)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- A handle model is one of the renumbered surgery. -/
theorem isHandleModel_reindex {N N' : BordismB.ClosedOrientedManifold 3} {ρ : ℝ → ℝ}
    {ι ι' : Type*} {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
    {ψ : N.carrier → N'.carrier} {H : EndCobordism N N'} {left : ℝ × N.carrier → H.carrier}
    {handle : ι → ℂ × ℂ → H.carrier} (h : IsHandleModel ρ τ σ ψ H left handle) (e : ι' ≃ ι) :
    IsHandleModel ρ (τ ∘ e) (σ ∘ e) ψ H left (handle ∘ e) := by
  have hU : (⋃ i, coreCircle ((τ ∘ e) i)) = ⋃ i, coreCircle (τ i) :=
    e.surjective.iUnion_comp fun i => coreCircle (τ i)
  exact
    { profile := h.profile
      gluing := h.gluing.reindex e
      isLocalDiffeomorphAt_left := fun v p hp => h.isLocalDiffeomorphAt_left v p (hU ▸ hp)
      injOn_left := by rw [hU]; exact h.injOn_left
      preservesAt_left := fun v p hp => h.preservesAt_left v p (hU ▸ hp)
      isLocalDiffeomorph_handle := fun i => h.isLocalDiffeomorph_handle (e i)
      handle_eq_left := fun i => h.handle_eq_left (e i)
      handle_eq_handle := fun i j x y hx he =>
        (h.handle_eq_handle (e i) (e j) x y hx he).imp (fun hij => e.injective hij) id
      handle_ne_left := fun i x v p hx hp => h.handle_ne_left (e i) x v p hx (hU ▸ hp)
      cover := fun z => by
        rcases h.cover z with ⟨v, p, hp, hz⟩ | ⟨i, x, hx, hz⟩
        · exact .inl ⟨v, p, by rwa [hU], hz⟩
        · exact .inr ⟨e.symm i, x, hx, by simpa using hz⟩
      inMap_eq := fun t p hp => h.inMap_eq t p (hU ▸ hp)
      outMap_eq := fun t p hp => h.outMap_eq t p (hU ▸ hp)
      inMap_core := fun i => h.inMap_core (e i)
      outMap_core := fun i => h.outMap_core (e i) }

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U : Fin d → Set M.carrier}
  {s : Finset (Fin d)} {N : BordismB.ClosedOrientedManifold 3}

/-- **The middle surgery**: on the components at the slots of the nodes, with maps to the circle
detecting its new cores and the carried cores of their partners. -/
theorem exists_middle_circleMaps [Nonempty M.carrier]
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation) :
    ∃ (ι : Type) (e : ι ⊕ ι ≃ memberSet S s) (X : BordismB.ClosedOrientedManifold 3)
      (σ : ι → Circle × ℂ → X.carrier) (ψ : M.carrier → X.carrier)
      (_ : IsFramedSurgeryGluing M.toOther.orientation X.toOther.orientation
        (fun a => Clasper.tubeCircleForm (fun p : memberSet S s => memberTubes κ p) (e (.inl a)))
        σ ψ)
      (γ γ' : ι → C(Circle, X.carrier)) (F : ι → C(X.carrier, Circle)),
      (∀ a z, γ a z = σ a (z, 0)) ∧
      (∀ a z, γ' a z = ψ (Clasper.tubeCircleForm (fun p : memberSet S s => memberTubes κ p)
        (e (.inr a)) (z, 0))) ∧
      ∀ a q, (Circle.degree ((F q).comp (γ a)) ≠ 0 ↔ a = q) ∧
        (Circle.degree ((F q).comp (γ' a)) ≠ 0 ↔ a = q) := by
  classical
  obtain ⟨ι, e, Φ, hΦ, hpar, hmer, hpart⟩ := exists_memberWindings hS hU hsurg
  have hlink := isFramedLinkTubes_memberTubes hsurg
  set T := Clasper.tubeCircleForm fun p : memberSet S s => memberTubes κ p
  have hτ : Canon.IsFramedLinkTubes M.orientation.toOther fun a => T (e (.inl a)) :=
    { tube := fun a => hlink.tube _
      disjoint := fun a b hab => hlink.disjoint ((e.injective.comp Sum.inl_injective).ne hab)
      finite :=
        have := hlink.finite
        Finite.of_injective _ (e.injective.comp Sum.inl_injective) }
  obtain ⟨X, σ, ψ, g'⟩ := M.exists_surgeryGluing hτ
  choose F hF hFdeg using fun q => g'.exists_circleMap (hΦ q) (hpar q)
  -- the partners miss the node components
  have hmiss : ∀ a (r : Circle × ℂ),
      T (e (.inr a)) r ∈ (⋃ b, coreCircle (T (e (.inl b))))ᶜ := fun a r hm => by
    obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hlink.disjoint (e.injective.ne (Sum.inl_ne_inr (a := b) (b := a))))
      ⟨_, hz⟩ (mem_range_self r)
  have hψc : ∀ a, Continuous fun z : Circle => ψ (T (e (.inr a)) (z, 0)) := fun a =>
    g'.contMDiffOn.continuousOn.comp_continuous ((hlink.tube _).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)) fun z => hmiss a (z, 0)
  let γ : ι → C(Circle, X.carrier) := fun a => ⟨fun z => σ a (z, 0),
    (g'.newTube_isOpenEmbedding a).continuous.comp (continuous_id.prodMk continuous_const)⟩
  let γ' : ι → C(Circle, X.carrier) := fun a => ⟨fun z => ψ (T (e (.inr a)) (z, 0)), hψc a⟩
  refine ⟨ι, e, X, σ, ψ, g', γ, γ', F, fun a z => rfl, fun a z => rfl, fun a q => ⟨?_, ?_⟩⟩
  · let b : C(Circle, Circle) := ⟨fun z => Φ q (T (e (.inl a)) (1, (z : ℂ))),
      (hΦ q).comp_continuous ((hlink.tube _).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) fun z hm => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 hm
        exact g'.notMem_core a c (q := (1, (z : ℂ))) (Circle.coe_ne_zero z) hc⟩
    rw [hFdeg q a ((F q).comp (γ a)) b (fun z => rfl) fun z => rfl]
    exact hmer q a b fun z => rfl
  · have hcont : Continuous fun r : unitInterval × Circle =>
        Φ q (T (e (.inr a)) (r.2, ((r.1 : ℝ) : ℂ))) :=
      (hΦ q).comp_continuous ((hlink.tube _).isOpenEmbedding.continuous.comp (by fun_prop))
        fun r => hmiss a _
    let b : C(Circle, Circle) := ⟨fun z => Φ q (T (e (.inr a)) (z, 1)),
      (hΦ q).comp_continuous ((hlink.tube _).isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)) fun z => hmiss a (z, 1)⟩
    rw [Circle.degree_eq_of_homotopic (f := (F q).comp (γ' a)) (g := b) ⟨{
      toFun := fun r => Φ q (T (e (.inr a)) (r.2, ((r.1 : ℝ) : ℂ)))
      continuous_toFun := hcont
      map_zero_left := fun z => ?_
      map_one_left := fun z => by simp [b] }⟩]
    · exact hpart q a b fun z => rfl
    · refine Eq.trans ?_ (hF q _ (hmiss a (z, 0)) fun c r _ he => ?_).symm
      · simp
      · exact disjoint_left.1
          (hlink.disjoint (e.injective.ne (Sum.inl_ne_inr (a := c) (b := a)))) ⟨r, he⟩
          (mem_range_self _)

/-- **The signature across the handles of a subfamily** is the difference of those of the bounding
manifolds at the two sides. -/
theorem hasSignatureDifference_memberSet [Nonempty M.carrier]
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation)
    (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation) :
    HandleCobordism.HasSignatureDifference (G.isFramedSurgeryGluing_memberSet hsurg) := by
  intro W W' A B j j' _ sA sB hA hB hsA hsB
  obtain ⟨ι, e, X, σ₁, ψ₁, g₁, γ, γ', F, hγ, hγ', hdeg⟩ := exists_middle_circleMaps hS hU hsurg
  set T := Clasper.tubeCircleForm fun p : memberSet S s => memberTubes κ p
  have : Nonempty X.carrier := ⟨ψ₁ (Classical.arbitrary _)⟩
  have hTe : T ∘ e = Sum.elim (fun a => T (e (.inl a))) fun a => T (e (.inr a)) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hm := isHandleModel_reindex
    (isHandleModel_handleCobordism (G.isFramedSurgeryGluing_memberSet hsurg)) e
  rw [hTe] at hm
  obtain ⟨φ, g₂, hφ⟩ := g₁.exists_sublink_map hm.gluing
  exact signatureHom_delta_extend_handleCobordism_eq_sub g₁ g₂ hm (fun _ => rfl)
    (fun p hp => (hφ p hp).symm) γ hγ F (fun a => (hdeg a a).1.2 rfl)
    (fun a b hab => not_not.1 fun h => hab ((hdeg a b).1.1 h)) γ' hγ' F (fun a => (hdeg a a).2.2 rfl)
    (fun a b hab => not_not.1 fun h => hab ((hdeg a b).2.1 h)) hA hB hsA hsB

end Manifold3.KKT

end
