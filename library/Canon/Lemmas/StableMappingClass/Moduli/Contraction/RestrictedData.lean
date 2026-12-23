/-
Nodal data without a sphere: connectedness and genus.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Step

/-!
# Data without a sphere

When a component of genus zero is left out with one node, the rest has one component fewer and
the same genus, and it is connected as soon as the functions on it that agree on its nodes extend
by a constant on the sphere to functions that agree on all nodes.

## Main results

* `StableMappingClass.Moduli.NodalCurve.genus_restrict`,
  `StableMappingClass.Moduli.NodalCurve.connected_restrict`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace NodalCurve

variable {g n m : ℕ} {C : NodalCurve n} {U : TopologicalSpace.Opens C.carrier}
  {e : (Fin m × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n} {he : Injective e}
  {hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U}

/-- **A sphere left out with one node keeps the genus** and takes away one component. -/
theorem genus_restrict (hUc : IsClopen (U : Set C.carrier))
    (hconn : IsConnected ((U : Set C.carrier))ᶜ)
    (hgen : Surface.genus ↥(((U : Set C.carrier))ᶜ) = 0) (hm : m + 1 = C.nodes)
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) :
    let C₁ := C.restrict U hUc.1 e he hin
    (∑ᶠ K : ConnectedComponents C₁.carrier, Surface.genus {x // ConnectedComponents.mk x = K}) +
        C₁.nodes + 1 = g + Nat.card (ConnectedComponents C₁.carrier) ∧
      Nat.card (ConnectedComponents C₁.carrier) + 1 = Nat.card (ConnectedComponents C.carrier) := by
  let V : Bool → TopologicalSpace.Opens C.carrier := fun v =>
    cond v ⟨(U : Set C.carrier)ᶜ, hUc.compl.isOpen⟩ U
  have : ∀ v, CompactSpace (V v) := fun v => by
    cases v
    · exact isCompact_iff_compactSpace.1 hUc.1.isCompact
    · exact isCompact_iff_compactSpace.1 hUc.compl.1.isCompact
  have : ∀ v, LocallyConnectedSpace (V v) := fun v => ChartedSpace.locallyConnectedSpace ℂ (V v)
  set i : ∀ v, V v → C.carrier := fun v => Subtype.val
  have hi : ∀ v, IsOpenEmbedding (i v) := fun v => (V v).isOpen.isOpenEmbedding_subtypeVal
  have hb : Bijective fun p : Σ v, V v => i p.1 p.2 := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨_ | _, x, hx⟩ ⟨_ | _, y, hy⟩ hxy
      all_goals obtain rfl : x = y := hxy
      exacts [rfl, absurd hx hy, absurd hy hx, rfl]
    · by_cases hy : y ∈ U
      exacts [⟨⟨false, y, hy⟩, rfl⟩, ⟨⟨true, y, hy⟩, rfl⟩]
  obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition hi hb
  rw [Fintype.sum_bool] at hsum hcc
  have : ConnectedSpace (V true) := Subtype.connectedSpace hconn
  obtain ⟨hs, hc⟩ := sum_genus_of_connected (X := V true)
  rw [hs, show Surface.genus (V true) = 0 from hgen, zero_add] at hsum
  rw [hc] at hcc
  rw [hsum, hcc] at hgenus
  have key : (∑ᶠ K : ConnectedComponents (V false),
      Surface.genus {x // ConnectedComponents.mk x = K}) + m + 1 =
        g + Nat.card (ConnectedComponents (V false)) ∧
      Nat.card (ConnectedComponents (V false)) + 1 =
        Nat.card (ConnectedComponents C.carrier) := ⟨by omega, by omega⟩
  exact key

/-- A function on `U`, continued by a constant. -/
abbrev extendBy (U : TopologicalSpace.Opens C.carrier) (F : U → Bool) (c : Bool) (y : C.carrier) :
    Bool :=
  haveI := Classical.dec (y ∈ U)
  if h : y ∈ U then F ⟨y, h⟩ else c

/-- **The rest stays connected** if functions that agree on its nodes extend to such functions. -/
theorem connected_restrict (hUc : IsClopen (U : Set C.carrier)) [ConnectedSpace C.Glued]
    [Nonempty U]
    (hext : ∀ F : U → Bool,
      (∀ j, F ((C.restrict U hUc.1 e he hin).node j).1 =
        F ((C.restrict U hUc.1 e he hin).node j).2) →
      ∃ c, ∀ k, extendBy U F c (C.node k).1 = extendBy U F c (C.node k).2) :
    ConnectedSpace (C.restrict U hUc.1 e he hin).Glued := by
  refine { toPreconnectedSpace := preconnectedSpace_of_forall_constant fun f hf p q => ?_,
           toNonempty := ⟨Quot.mk _ (Classical.arbitrary U)⟩ }
  obtain ⟨x, rfl⟩ := Quot.exists_rep p
  obtain ⟨y, rfl⟩ := Quot.exists_rep q
  let F : U → Bool := fun x => f (Quot.mk _ x)
  have hFc : Continuous F := hf.comp continuous_quot_mk
  obtain ⟨c, hc⟩ := hext F fun j => congrArg f (Quot.sound ⟨j, rfl⟩)
  have hG : Continuous (extendBy U F c) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ U
    · refine ContinuousWithinAt.continuousAt ?_ (U.isOpen.mem_nhds hw)
      refine (continuousWithinAt_iff_continuousAt_domRestrict _ hw).2 ?_
      exact hFc.continuousAt.congr (Filter.Eventually.of_forall fun v => by
        simp [extendBy, show (v : C.carrier) ∈ U from v.2])
    · exact (continuousAt_const (y := c)).congr (Filter.mem_of_superset
        (hUc.compl.isOpen.mem_nhds hw) fun v (hv : v ∉ U) => by simp [extendBy, hv])
  have key : ∀ a b : U, F a = F b := fun a b => by
    simpa [extendBy] using C.constant_of_eq_on_nodes hG hc (a : C.carrier) b
  exact key x y

end NodalCurve

end StableMappingClass.Moduli
