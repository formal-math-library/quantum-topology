import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.LoopClass

/-!
# Pieces with a class in each component outside

When each component outside the interior of a piece of an irreducible manifold carries a class,
spheres in the piece bound balls. This passes to the children along a sheet whose components
without edge carry classes, as they do when a loop crosses the sheet only upwards and meets them.

## Main definitions

* `Canon.Sutured.Piece.HasClassOutside`

## Main results

* `Canon.Sutured.Piece.HasClassOutside.spheresBoundBalls`
* `Canon.Sutured.Piece.HasClassOutside.child`
* `Canon.Sutured.Piece.IsSheet.carriesClass_component`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Each component of the complement of the interior of the piece carries a class. -/
def HasClassOutside (Q : Piece M) : Prop :=
  ∀ y, Q.height y ≤ 0 → Chartwise.CarriesClass (connectedComponentIn {x | Q.height x ≤ 0} y)

variable {Q Q' : Piece M} {φ : M → ℂ}

/-- In an irreducible manifold spheres in such a piece bound balls. -/
theorem HasClassOutside.spheresBoundBalls [T2Space M] (h : Q.HasClassOutside)
    (hb : Chartwise.SpheresBoundBalls (univ : Set M)) :
    Chartwise.SpheresBoundBalls {x | 0 < Q.height x} :=
  hb.of_carriesClass (subset_univ _) fun y hy => by
    simpa [compl_ofPred, not_lt] using h y (not_lt.1 hy)

/-- A piece inside keeps the classes when each point between is joined outwards or carries one. -/
theorem HasClassOutside.mono (h : Q.HasClassOutside)
    (hsub : {x | 0 < Q'.height x} ⊆ {x | 0 < Q.height x})
    (hjoin : ∀ y, 0 < Q.height y → Q'.height y ≤ 0 →
      (connectedComponentIn {x | Q'.height x ≤ 0} y ∩ {x | Q.height x ≤ 0}).Nonempty ∨
        Chartwise.CarriesClass (connectedComponentIn {x | Q'.height x ≤ 0} y)) :
    Q'.HasClassOutside := fun y hy => by
  have key := Chartwise.carriesClass_component_of_subset hsub
    (fun z hz => by simpa [compl_ofPred, not_lt] using h z (not_lt.1 hz))
    (fun z hz hz' => by simpa [compl_ofPred, not_lt] using hjoin z hz (not_lt.1 hz'))
    y (show y ∉ {x | 0 < Q'.height x} from not_lt.2 hy)
  simpa [compl_ofPred, not_lt] using key

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- A child keeps the classes when each component of the sheet meets the edge or carries one. -/
theorem HasClassOutside.child [ConnectedSpace M] (h : Q.HasClassOutside) (hφ : Q.IsSheet φ)
    (hc : Q.IsChild φ Q')
    (hS : ∀ x ∈ Q.sheet φ, (connectedComponentIn (Q.sheet φ) x ∩ Q.edge).Nonempty ∨
      Chartwise.CarriesClass (connectedComponentIn (Q.sheet φ) x)) : Q'.HasClassOutside := by
  obtain ⟨ε, hc⟩ := hc
  set f := Q.cutHeight φ ε
  obtain ⟨x₀, -, hside⟩ := hc.2.1
  have hpos : ∀ x, 0 < Q'.height x → 0 < f x ∧ 0 < Q.height x := fun x hx =>
    have hs : x ∈ Q'.side := show 0 ≤ Q'.height x from hx.le
    ⟨lt_of_lt_of_eq hx (hc.height_eq hs), (hc.side_subset hs).1⟩
  -- a point under the cut is joined to the edge or to a sheet
  have hdown : ∀ w, 0 ≤ Q.height w → f w ≤ 0 →
      (connectedComponentIn {x | Q'.height x ≤ 0} w ∩ {x | Q.height x ≤ 0}).Nonempty ∨
        Chartwise.CarriesClass (connectedComponentIn {x | Q'.height x ≤ 0} w) := fun w hw hfw => by
    obtain ⟨z, hz, hze⟩ := hc.1.inter_nonempty hφ hw hfw
    have hsub : {y | 0 ≤ Q.height y ∧ f y ≤ 0} ⊆ {x | Q'.height x ≤ 0} := fun y hy =>
      not_lt.1 fun h' => (hpos y h').1.not_ge hy.2
    have hzC := connectedComponentIn_mono w hsub hz
    rcases hze with hze | hze
    · exact .inl ⟨z, hzC, le_of_eq hze⟩
    have hsheet : Q.sheet φ ⊆ {x | Q'.height x ≤ 0} := fun y hy =>
      not_lt.1 fun h' => (hc.side_subset (show 0 ≤ Q'.height y from h'.le)).2 hy
    have hS' : connectedComponentIn (Q.sheet φ) z ⊆
        connectedComponentIn {x | Q'.height x ≤ 0} w := by
      rw [connectedComponentIn_eq hzC]
      exact connectedComponentIn_mono z hsheet
    exact (hS z hze).imp (fun ⟨u, hu, hue⟩ => ⟨u, hS' hu, le_of_eq hue⟩) fun hcl => hcl.mono hS'
  refine h.mono (fun x hx => (hpos x hx).2) fun y hy hy' => ?_
  rcases le_or_gt (f y) 0 with hfy | hfy
  · exact hdown y hy.le hfy
  -- another component of the cut, which reaches its edge
  set X := {x | 0 ≤ f x}
  set D := connectedComponentIn X y
  have hnot : y ∉ Q'.side := fun hs => (lt_of_lt_of_eq hfy (hc.height_eq hs).symm).not_ge hy'
  have hDside : ∀ z ∈ D, z ∉ Q'.side := fun z hz hs => hnot <| by
    rw [hside, connectedComponentIn_eq (hside.subset hs), ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (show y ∈ X from hfy.le)
  have hD : D ⊆ {x | Q'.height x ≤ 0} := fun z hz =>
    not_lt.1 fun h' => hDside z hz (show 0 ≤ Q'.height z from h'.le)
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ D, f w ≤ 0 := by
    by_contra! hDpos
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have hfc : Continuous f := continuous_cutHeight hφ.contMDiff.continuous ε
    have hDo : D = connectedComponentIn {x | 0 < f x} y :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show y ∈ X from hfy.le)) hDpos).antisymm
        (connectedComponentIn_mono y fun x hx => show 0 ≤ f x from le_of_lt hx)
    have hclosed : IsClosed D := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn (show y ∈ X from hfy.le)))
        (closure_minimal (connectedComponentIn_subset _ _) (isClosed_le continuous_const hfc)))
    have huniv : D = univ := IsClopen.eq_univ
      ⟨hclosed, hDo ▸ (isOpen_lt continuous_const hfc).connectedComponentIn⟩
      ⟨y, mem_connectedComponentIn (show y ∈ X from hfy.le)⟩
    obtain ⟨z, hz⟩ := Q'.isConnected.nonempty
    exact hDside z (huniv.ge (mem_univ z)) hz
  have hwC : connectedComponentIn {x | Q'.height x ≤ 0} y =
      connectedComponentIn {x | Q'.height x ≤ 0} w :=
    connectedComponentIn_eq (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show y ∈ X from hfy.le)) hD hw)
  rw [hwC]
  exact hdown w (Q.cutHeight_nonneg_subset hc.1.1 (connectedComponentIn_subset X y hw)).1.le hfw

omit [IsManifold (𝓡 3) ∞ M] in
/-- A component of the sheet without edge carries a class when a loop meets the sheet only upwards
and meets that component without resting in the sheet. -/
theorem IsSheet.carriesClass_component [LocallyCompactSpace M] (hφ : Q.IsSheet φ) {x : M}
    (hx : x ∈ Q.sheet φ) (hd : Disjoint (connectedComponentIn (Q.sheet φ) x) Q.edge)
    {γ : ℝ → M} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hmono : ∀ t, γ t ∈ Q.sheet φ → ∃ V ∈ 𝓝 t, MonotoneOn (fun s => (φ (γ s)).im) V)
    (hmeet : ∃ t, γ t ∈ connectedComponentIn (Q.sheet φ) x ∧
      ∃ᶠ s in 𝓝 t, γ s ∉ Q.sheet φ) :
    Chartwise.CarriesClass (connectedComponentIn (Q.sheet φ) x) :=
  Chartwise.carriesClass_connectedComponentIn_of_loop
    (Q.isCompact_side.inter_right (isClosed_eq hφ.contMDiff.continuous continuous_const))
    ((isOpen_lt continuous_const Q.continuous_height).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)))
    hx
    (fun y hy => ⟨lt_of_le_of_ne (connectedComponentIn_subset _ x hy).1
        fun h0 => disjoint_left.1 hd hy h0.symm,
      show 0 < (φ y).re by rw [(connectedComponentIn_subset _ x hy).2]; norm_num⟩)
    (f := fun y => (φ y).im)
    (Complex.continuous_im.comp hφ.contMDiff.continuous).continuousOn
    (fun y hy => ⟨fun h0 => ⟨(show 0 < Q.height y from hy.1).le, by
        have h2 : Complex.normSq (φ y) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one y (show 0 < Q.height y from hy.1).le,
            one_pow]
        simp only [Complex.normSq_apply, h0, mul_zero, add_zero] at h2
        exact Complex.ext (by nlinarith [show 0 < (φ y).re from hy.2] : (φ y).re = 1) h0⟩,
      fun hyS => show (φ y).im = 0 by rw [hyS.2]; rfl⟩)
    hγ hper (fun t ht _ => hmono t ht) hmeet

end Canon.Sutured.Piece

end
