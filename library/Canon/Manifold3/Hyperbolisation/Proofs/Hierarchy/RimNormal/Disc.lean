/-
Surfaces without shortcuts meet lifted frontiers once at most.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Lifts

/-!
# Surfaces without shortcuts

Let a two-sided surface of a manifold cross a union of circles of the boundary, the frontier of the
cusp part, at finitely many points. Suppose that no stretch of a lifted frontier that is free of
lifts of the surface joins two points of one of them. Then each lifted frontier meets a lifted
surface once at most and a closed one never. So the surface crosses the frontier at sides only.

## Main definitions

* `Manifold3.Hyperbolisation.IsFrontierCrossing`: how the frontier crosses the surface.
* `Manifold3.Hyperbolisation.HasNoShortcut`: no stretch between two points of one lifted surface.

## Main results

* `Manifold3.Hyperbolisation.eq_of_component_eq`: one crossing with each lifted frontier.
* `Manifold3.Hyperbolisation.inter_subset_sides`: crossings at sides.
-/

noncomputable section

open Set Function Topology Filter

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- The set `Q` is a union of circles, each open in it, which crosses the collared set at finitely
many points, each reached along the circles from both sides. -/
structure IsFrontierCrossing (C : Canon.TwoSidedCut M) (Q : Set M) : Prop where
  circle : ∀ z ∈ Q, ∃ e : Circle → M, IsEmbedding e ∧ range e = connectedComponentIn Q z ∧
    ∃ U, IsOpen U ∧ range e = Q ∩ U
  finite : (Q ∩ C.surface).Finite
  both_sides : ∀ z ∈ Q ∩ C.surface, z ∈ closure (Q ∩ C.collar '' {q | 0 < q.2}) ∧
    z ∈ closure (Q ∩ C.collar '' {q | q.2 < 0})

/-- In every universal cover no injective stretch over `Q` that is free of the lifts of `S` inside
joins two points of one lifted component of `S`. -/
def HasNoShortcut (S Q : Set M) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (p : W → M), Canon.IsUniversalCover p →
    ∀ Γ : ℝ → W, Continuous Γ → ∀ t t', t < t' → InjOn Γ (Icc t t') →
      MapsTo Γ (Icc t t') (p ⁻¹' Q) → (∀ u ∈ Ioo t t', p (Γ u) ∉ S) → p (Γ t) ∈ S →
        Γ t' ∉ connectedComponentIn (p ⁻¹' S) (Γ t)

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  {C : Canon.TwoSidedCut M} {Q L : Set M} (hF : IsFrontierCrossing C Q)
  (hshort : HasNoShortcut C.surface Q)

include hloc hF hshort

variable {W : Type} [TopologicalSpace W] {p : W → M} (hp : Canon.IsUniversalCover p)

include hp

/-- **One crossing with each lifted frontier**, and none with a closed one. -/
theorem eq_of_component_eq {x y : W} (hx : x ∈ p ⁻¹' (Q ∩ C.surface))
    (hy : y ∈ connectedComponentIn (p ⁻¹' C.surface) x)
    (hyQ : y ∈ connectedComponentIn (p ⁻¹' Q) x) :
    y = x ∧ ¬ IsCompact (connectedComponentIn (p ⁻¹' Q) x) := by
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨e, he, her, U, hU, hQU⟩ := hF.circle (p x) hx.1
  obtain ⟨Γ, hΓc, hΓe, hΓr, hΓ⟩ := exists_lifted_circle hp.isCoveringMap he hx.1 her
  have hmemQ : ∀ t, p (Γ t) ∈ Q := fun t => connectedComponentIn_subset Q (p x)
    (her.le (hΓe t ▸ mem_range_self _))
  set X : Set W := p ⁻¹' C.surface
  have hfin : ∀ a b, (Icc a b ∩ Γ ⁻¹' X).Finite := fun a b => by
    refine ((finite_icc_inter_exp_preimage he.injective a b hF.finite).subset ?_)
    exact fun t ht => ⟨ht.1, show e (Circle.exp t) ∈ Q ∩ C.surface from
      hΓe t ▸ (⟨hmemQ t, ht.2⟩ : p (Γ t) ∈ Q ∩ C.surface)⟩
  have hsides : ∀ z ∈ X, ∃ σ : W → Prop,
      (∀ w ∉ connectedComponentIn X z, ∀ᶠ y in 𝓝 w, σ y ↔ σ w) ∧
      ∀ u, Γ u ∈ connectedComponentIn X z →
        ∀ᶠ s in 𝓝[<] u, ∀ᶠ t in 𝓝[>] u, ¬ (σ (Γ s) ↔ σ (Γ t)) := fun z hz => by
    obtain ⟨σ, hσ, hnear⟩ := C.exists_lifted_sides hp z hloc
      (hp.pieceAt z C.surface z hz)
    have hT := C.connectedComponentIn_preimage_surface hp z hz
    refine ⟨σ, fun w hw => hσ w (hT ▸ hw), fun u hu => ?_⟩
    have huS : p (Γ u) ∈ C.surface := connectedComponentIn_subset X z hu
    exact C.sides_of_both_sides hp.isCoveringMap.continuous (hnear _ (hT ▸ hu)) hΓc he hΓe hU hQU
      huS hF.finite (hF.both_sides _ ⟨hmemQ u, huS⟩)
  have hsh : ∀ t t', t < t' → InjOn Γ (Icc t t') → (∀ u ∈ Ioo t t', Γ u ∉ X) → Γ t ∈ X →
      Γ t' ∉ connectedComponentIn X (Γ t) := fun t t' htt' hinj hfree ht =>
    hshort W p hp Γ hΓc t t' htt' hinj (fun u _ => hmemQ u) hfree ht
  rcases hΓ with ⟨hinj, hncpt⟩ | ⟨⟨l, hl, hper, hinj⟩, -⟩
  · refine ⟨?_, hΓr ▸ hncpt⟩
    obtain ⟨t, rfl⟩ := hΓr.ge (mem_connectedComponentIn (F := p ⁻¹' Q) hx.1)
    obtain ⟨t', rfl⟩ := hΓr.ge hyQ
    by_contra hne
    have hne' : t' ≠ t := fun h' => hne (congrArg Γ h')
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact injOn_crossings hfin hΓc hsides hsh hlt hinj.injOn
        (connectedComponentIn_subset _ _ hy)
        (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hx.2)
    · exact injOn_crossings hfin hΓc hsides hsh hlt hinj.injOn hx.2 hy
  · obtain ⟨t, rfl⟩ := hΓr.ge (mem_connectedComponentIn (F := p ⁻¹' Q) hx.1)
    exact absurd hx.2 (notMem_of_periodic hfin hΓc hsides hsh hl hper hinj t)

omit hp in
/-- **The rim crosses the frontier at sides only.** -/
theorem inter_subset_sides (hW : ∃ (W : Type) (_ : TopologicalSpace W) (p : W → M),
      Canon.IsUniversalCover p)
    (hQL : ∀ z ∈ Q, z ∈ L ∨ ∀ (W : Type) [TopologicalSpace W] (p : W → M),
      Canon.IsUniversalCover p → ∀ w, p w = z → IsCompact (connectedComponentIn (p ⁻¹' Q) w)) :
    Q ∩ C.surface ⊆ L := by
  obtain ⟨W, _, p, hp⟩ := hW
  intro z hz
  refine (hQL z hz.1).resolve_right fun hc => ?_
  obtain ⟨w, rfl⟩ := hp.surjective z
  exact (eq_of_component_eq hloc hF hshort hp hz (mem_connectedComponentIn hz.2)
    (mem_connectedComponentIn hz.1)).2 (hc W p hp w rfl)

end Manifold3.Hyperbolisation

end
