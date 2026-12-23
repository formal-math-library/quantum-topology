/-
The boundary of a branched cover of a filling of the sphere.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.Degree
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionEmbedding
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.MonodromyCyclic
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.TubePropagation
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The boundary of a branched cover

Let the sphere bound a four-manifold `X` and let the surface `Z` meet it in the knot `K`.  The
completion of a connected cyclic covering with `n` sheets of the complement of `Z`, totally
branched over `Z`, contains over the sphere the `n`-fold cyclic cover branched along `K`.

## Main results

* `FarTopology.CG.IsTotallyBranched.exists_boundary_cover`.
-/

open scoped Manifold ContDiff
open Metric Set Topology CassonGordon TopManifold
open Knot (IsSmoothCyclicBranchedCover)

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] [T2Space X] {Z : Set X} {E : Type} [TopologicalSpace E]
  [PathConnectedSpace E] {p : E → ↥Zᶜ} {T : E ≃ₜ E} {n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The boundary of the branched cover.**  Over the bounding sphere the completion is the
branched cover of the knot. -/
theorem IsTotallyBranched.exists_boundary_cover (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (hZ : IsClosed Z)
    {e : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} (he : IsEmbedding e)
    (hrange : range e = boundary 4 X) (hZK : e ⁻¹' Z = K.carrier)
    (hb : ∃ y ∈ K.carrier, HasBoundaryChartAt 4 2 Z (e y))
    (hc : IsSmoothCyclicBranchedCover n K o p₀) :
    ∃ Φ : C(M, Completion p), IsEmbedding Φ ∧
      range Φ = Completion.proj ⁻¹' boundary 4 X ∧ ∀ m, Completion.proj (Φ m) = e (p₀ m) := by
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have : T2Space E := hp.t2Space
  have := hc.pathConnectedSpace_preimage_compl
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace ↥((p₀ ⁻¹' K.carrier)ᶜ) :=
    (K.isClosed_carrier.preimage hc.1.continuous).isOpen_compl.locallyPathConnectedSpace
  have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  let f : C(↥K.carrierᶜ, ↥Zᶜ) := ⟨fun y => ⟨e y.1, fun hy => y.2 ((Set.ext_iff.1 hZK y.1).1 hy)⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfinj : Function.Injective f := fun y y' hy =>
    Subtype.ext (he.injective (congrArg Subtype.val hy))
  let cov := hc.coverMap
  have hcov : IsCoveringMap cov := hc.1.isCoveringMapOn.isCoveringMap_restrictPreimage
  obtain ⟨a₀⟩ := (inferInstance : Nonempty ↥((p₀ ⁻¹' K.carrier)ᶜ))
  have : Nonempty ↥(p ⁻¹' {f (cov a₀)}) := (Nat.card_pos_iff.1 ((hcard _).symm ▸ hn)).1
  obtain ⟨e₀⟩ := this
  -- the lift
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := f.comp cov)
    (a₀ := a₀) (e₀ := e₀.1) e₀.2 (by
      rintro _ ⟨δ, rfl⟩
      rw [IsCoveringMap.mem_range_mapOfEq_iff hp e₀, FundamentalGroup.map_comp_apply]
      exact monodromy_map_eq_self_of_mem_kerModPow hp h.1 h.2.1 f (hcard _) e₀
        ((hc.1.range_map a₀).le ⟨δ, rfl⟩))
  have hgp : ∀ m, p (g m) = f (cov m) := fun m => congrFun hg m
  -- over the sphere the covering is connected, so the lift is onto
  have hcon : IsPathConnected (p ⁻¹' range f) := by
    obtain ⟨y, hy, hby⟩ := hb
    obtain ⟨b, hbJ⟩ := h.exists_joinedIn_boundary hp
      (show e y ∈ Z from (Set.ext_iff.1 hZK y).2 hy) hby Filter.univ_mem
    refine h.isPathConnected_preimage hp (isPathConnected_range f.continuous) (e := b)
      (hbJ.mono (preimage_mono fun v hv => ?_))
    obtain ⟨y', hy'⟩ := hrange.symm ▸ hv.2
    exact ⟨⟨y', fun hK => v.2 (hy' ▸ (Set.ext_iff.1 hZK y').2 hK)⟩, Subtype.ext hy'⟩
  have honto : ∀ a y, p a = f y → ∃ m, g m = a := fun a y ha => by
    obtain ⟨γ, hγ⟩ := hcon.joinedIn (g a₀) ⟨cov a₀, (hgp a₀).symm⟩ a ⟨y, ha.symm⟩
    choose δ hδ using hγ
    have hfe : IsEmbedding f :=
      IsEmbedding.of_comp f.continuous continuous_subtype_val (he.comp IsEmbedding.subtypeVal)
    have hδc : Continuous δ := by
      rw [hfe.continuous_iff]
      exact (hp.continuous.comp γ.continuous).congr fun t => (hδ t).symm
    have hδ0 : δ 0 = cov a₀ := hfinj ((hδ 0).trans (by rw [γ.source, hgp]))
    obtain ⟨Γ, hΓ, hΓ0⟩ := hcov.exists_path_lifts ⟨δ, hδc⟩ a₀ hδ0
    have h1 : (fun t => g (Γ t)) = fun t => γ t := by
      refine hp.eq_of_comp_eq (g.continuous.comp Γ.continuous) γ.continuous
        (funext fun t => ?_) 0 ?_
      · show p (g (Γ t)) = p (γ t)
        rw [hgp, show cov (Γ t) = δ t from congrFun hΓ t, hδ]
      · show g (Γ 0) = γ 0
        rw [hΓ0, γ.source]
    exact ⟨Γ 1, (congrFun h1 1).trans γ.target⟩
  -- so it is one-to-one
  have hinj : Function.Injective g := fun m m' hm => by
    have hmm : cov m' = cov m := hfinj (by rw [← hgp, ← hgp, hm])
    let r : ↥(cov ⁻¹' {cov m}) → ↥(p ⁻¹' {f (cov m)}) := fun x => ⟨g x.1, by
      rw [mem_preimage, hgp, show cov x.1 = cov m from x.2]
      exact mem_singleton _⟩
    have hrsurj : Function.Surjective r := fun a => by
      obtain ⟨x, hx⟩ := honto a.1 (cov m) a.2
      exact ⟨⟨x, hfinj (by rw [← hgp, hx]; exact a.2)⟩, Subtype.ext hx⟩
    have hcard₀ : Nat.card ↥(cov ⁻¹' {cov m}) = n := by
      rw [← hc.ncard_fiber (x := m.1) m.2, ← Nat.card_coe_set_eq]
      exact Nat.card_congr ⟨fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩,
        fun x => ⟨⟨x.1, fun hK => m.2 (show p₀ m.1 ∈ K.carrier from x.2 ▸ hK)⟩,
          Subtype.ext x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have : Finite ↥(cov ⁻¹' {cov m}) := (Nat.card_pos_iff.1 (hcard₀.symm ▸ hn)).2
    exact congrArg (fun x : ↥(cov ⁻¹' {cov m}) => x.1)
      ((hrsurj.bijective_of_nat_card_le (by rw [hcard₀, hcard])).1
        (a₁ := ⟨m, rfl⟩) (a₂ := ⟨m', hmm⟩) (Subtype.ext hm))
  obtain ⟨Φ, hΦ, hΦr, hΦp⟩ := exists_embedding_completion hZ he.injective hZK
    (q := ⟨p₀, hc.1.continuous⟩) g (fun m => congrArg Subtype.val (hgp m)) hinj
    (fun a y ha => honto a ⟨y, fun hy => (p a).2 (ha ▸ (Set.ext_iff.1 hZK y).2 hy)⟩
      (Subtype.ext ha))
    hc.injOn_preimage_carrier (fun y _ => hc.surjective y)
  exact ⟨Φ, hΦ, by rw [hΦr, hrange], hΦp⟩

end FarTopology.CG
