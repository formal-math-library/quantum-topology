/-
Propagation of vacua to several new points at once, and holomorphic maps of pointed surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Propagation
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# Inserting several points

On a compact Riemann surface any number of points of weight zero may be forgotten, as long as
every component keeps a point: the forms at all the points are those at the points kept, by the
values at highest vectors.  The forms depend on the pointed surface only up to holomorphic
bijections that respect the germs of the coordinates.

## Main definitions

* `FarTopology.ConformalBlocks.pullPoints`: some of the marked points.

## Main results

* `FarTopology.ConformalBlocks.expansions_eq_of_holomorphic`: invariance.
* `FarTopology.ConformalBlocks.exists_dualAnnihilator_equiv_insert`: propagation to several points.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open CFT CFT.Propagation LieAlgebra QuantumGroup

section Maps

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {ι : Type*}

/-- A holomorphic injection respecting points and germs of coordinates pulls expansions back. -/
theorem expansions_le_of_holomorphic (P : InsertionData X ι) (Q : InsertionData Y ι) {h : Y → X}
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Injective h)
    (hpt : ∀ i, h (Q.point i) = P.point i)
    (hco : ∀ i, (fun y => P.coord i (h y)) =ᶠ[𝓝 (Q.point i)] Q.coord i) :
    P.expansions ≤ Q.expansions := by
  rintro c ⟨f, hf, hc⟩
  refine ⟨f ∘ h, fun p hp => (hf (h p) ?_).comp p (hd p), fun i => (hc i).of_eventuallyEq ?_⟩
  · rintro ⟨i, hi⟩
    exact hp ⟨i, hinj ((hpt i).trans hi)⟩
  obtain ⟨-, hsrc, hzero⟩ := Q.2 i
  have h0 : (0 : ℂ) ∈ (Q.coord i).target := hzero ▸ (Q.coord i).map_source hsrc
  have hsymm : Tendsto (Q.coord i).symm (𝓝 0) (𝓝 (Q.point i)) := by
    have hs := ((Q.coord i).continuousAt_symm h0).tendsto
    rwa [show (Q.coord i).symm 0 = Q.point i by rw [← hzero]; exact (Q.coord i).left_inv hsrc] at hs
  have hin : ∀ᶠ y in 𝓝 (Q.point i), h y ∈ (P.coord i).source :=
    hd.continuous.continuousAt.preimage_mem_nhds
      (by rw [hpt]; exact (P.coord i).open_source.mem_nhds (P.2 i).2.1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((Q.coord i).open_target.mem_nhds h0),
    mem_nhdsWithin_of_mem_nhds (hsymm.eventually (hin.and (hco i)))] with s hs hy
  obtain ⟨hy, hy'⟩ := hy
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply]
  rw [(Q.coord i).right_inv hs] at hy'
  exact congrArg f ((congrArg (P.coord i).symm hy').symm.trans ((P.coord i).left_inv hy))

/-- **Holomorphic bijections keep the expansions.** -/
theorem expansions_eq_of_holomorphic (P : InsertionData X ι) (Q : InsertionData Y ι) (h : Y ≃ₜ X)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hpt : ∀ i, h (Q.point i) = P.point i)
    (hco : ∀ i, (fun y => P.coord i (h y)) =ᶠ[𝓝 (Q.point i)] Q.coord i) :
    P.expansions = Q.expansions := by
  have hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm :=
    mdifferentiableOn_univ.1 (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ
      isOpen_univ (mdifferentiableOn_univ.2 hd) (bijOn_univ.2 h.bijective)
      ⟨fun y _ => h.symm_apply_apply y, fun x _ => h.apply_symm_apply x⟩
      h.symm.continuous.continuousOn)
  have hpt' : ∀ i, h.symm (P.point i) = Q.point i := fun i => by
    rw [← hpt i, h.symm_apply_apply]
  refine le_antisymm (expansions_le_of_holomorphic P Q hd h.injective hpt hco)
    (expansions_le_of_holomorphic Q P hd' h.symm.injective hpt' fun i => ?_)
  have ht : Tendsto h.symm (𝓝 (P.point i)) (𝓝 (Q.point i)) := by
    rw [← hpt' i]; exact h.symm.continuous.continuousAt
  filter_upwards [ht.eventually (hco i)] with x hx
  rw [← hx, h.apply_symm_apply]

/-- The marked points with some of the labels. -/
def pullPoints {ι' : Type*} (P : InsertionData X ι') (f : ι ↪ ι') : InsertionData X ι :=
  ⟨(f.trans P.1.1, fun i => P.coord (f i)), fun i => P.2 (f i)⟩

end Maps

section Insert

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- Relabelling identifies the forms killed by the functions regular off the points. -/
theorem exists_dualAnnihilator_equiv_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : InsertionData X ι) (u : ι' ≃ ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    ∃ e : (conformalRelations P fun i => slRep hN (lab i)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations (P.reindex u) fun k => slRep hN (lab (u k))).dualAnnihilator,
      ∀ ψ (v : ∀ i, slModule hN (lab i)),
        (e ψ).1 (PiTensorProduct.tprod ℂ fun k => v (u k)) = ψ.1 (PiTensorProduct.tprod ℂ v) := by
  set R := PiTensorProduct.reindex ℂ (fun i => slModule hN (lab i)) u.symm
  have hmap : (conformalRelations (P.reindex u) fun k => slRep hN (lab (u k))).map
      R.symm.toLinearMap = conformalRelations P fun i => slRep hN (lab i) := by
    have h := map_reindex_tupleRelations (fun i => slRep hN (lab i)) u
      (E := P.expansions) (E' := (P.reindex u).expansions) fun c => P.mem_expansions_reindex u
    rw [conformalRelations_eq_tupleRelations, conformalRelations_eq_tupleRelations, ← h,
      ← Submodule.map_comp]
    refine (congrArg (fun F => Submodule.map F _) ?_).trans (Submodule.map_id _)
    exact LinearMap.ext fun t => R.symm_apply_apply t
  obtain ⟨e, he⟩ := exists_equiv_of_mapQ_bijective R.symm.toLinearMap
    (Submodule.map_le_iff_le_comap.1 hmap.le)
    (Submodule.Quotient.equiv _ _ R.symm hmap).bijective
  refine ⟨e, fun ψ v => (he ψ _).trans (congrArg ψ.1 ?_)⟩
  rw [LinearEquiv.coe_coe, R.symm_apply_eq]
  exact (PiTensorProduct.reindex_tprod (R := ℂ) (s := fun i => slModule hN (lab i)) u.symm v).symm

/-- **Propagation of vacua to several points.**  The points kept meet every component; the others
have weight zero.  Forms at all the points are then the same as forms at the points kept, by the
values on the tensors with highest vectors at the others. -/
theorem exists_dualAnnihilator_equiv_insert {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : InsertionData X ι') (f : ι ↪ ι')
    (lab : ι' → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (h0 : ∀ k ∉ range f, (lab k).1 = 0)
    (hcov : ∀ k, ∃ i, P.point (f i) ∈ connectedComponent (P.point k)) :
    ∃ e : (conformalRelations P fun k => slRep hN (lab k)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations (pullPoints P f) fun i => slRep hN (lab (f i))).dualAnnihilator,
      ∀ ψ (u : ∀ i, slModule hN (lab (f i))) (u' : ∀ k, slModule hN (lab k)),
        (∀ i, u' (f i) = u i) → (∀ k ∉ range f, u' k = slHighestVector hN (lab k)) →
          (e ψ).1 (PiTensorProduct.tprod ℂ u) = ψ.1 (PiTensorProduct.tprod ℂ u') := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι' = Fintype.card ι + n :=
    Nat.exists_eq_add_of_le (Fintype.card_le_of_embedding f)
  induction n generalizing ι' with
  | zero =>
    have hb : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, hn.symm⟩
    obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_reindex hN P (Equiv.ofBijective f hb) lab
    refine ⟨e, fun ψ u u' hu _ => ?_⟩
    obtain rfl : (fun i => u' (f i)) = u := funext hu
    exact he ψ u'
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, a ∉ range f := by
      by_contra h
      push Not at h
      have := Fintype.card_le_of_surjective f h
      omega
    let o : Option {k // k ≠ a} ≃ ι' := Equiv.optionSubtypeNe a
    let f₀ : ι ↪ {k // k ≠ a} :=
      ⟨fun i => ⟨f i, fun h => ha ⟨i, h⟩⟩, fun i i' h => f.injective (congrArg Subtype.val h)⟩
    have hcard : Fintype.card {k // k ≠ a} = Fintype.card ι + n := by
      have := Fintype.card_congr o
      rw [Fintype.card_option] at this
      omega
    obtain ⟨e₂, he₂⟩ := exists_dualAnnihilator_equiv_reindex hN P o lab
    obtain ⟨e₁, he₁⟩ := exists_dualAnnihilator_equiv_forgetNone hN (P.reindex o)
      (fun k => lab (o k)) (h0 a ha) ((hcov a).imp' f₀ fun i hi => hi)
    obtain ⟨e₀, he₀⟩ := ih (P.reindex o).forgetNone f₀ (fun k => lab (o (some k)))
      (fun k hk => h0 k.1 fun ⟨i, hi⟩ => hk ⟨i, Subtype.ext hi⟩) (fun k => hcov k.1) hcard
    refine ⟨e₂.trans (e₁.trans e₀), fun ψ u u' hu hnew => ?_⟩
    refine (he₀ (e₁ (e₂ ψ)) u (fun k => u' (o (some k))) hu
      fun k hk => hnew k.1 fun ⟨i, hi⟩ => hk ⟨i, Subtype.ext hi⟩).trans ((he₁ (e₂ ψ) _).trans ?_)
    refine (congrArg (e₂ ψ).1 (insertNone_tprod _ _)).trans ?_
    refine Eq.trans (congrArg (fun v => (e₂ ψ).1 (PiTensorProduct.tprod ℂ v)) (funext fun k => ?_))
      (he₂ ψ u')
    cases k with
    | none => exact (hnew a ha).symm
    | some k => rfl

end Insert

end FarTopology.ConformalBlocks

end
