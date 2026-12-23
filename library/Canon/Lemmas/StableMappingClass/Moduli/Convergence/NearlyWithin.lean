/-
Stable curves nearly within given nodal data.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing

/-!
# Curves nearly within nodal data

The data are a surface `X` with one coordinate at each branch of `ι` pairs of points and at each
of `n` marked points: the normalisation of a nodal marked curve, which need not be stable.  A
stable curve `D` is nearly within it, up to `ε`, outside the discs of radius `r`, when an almost
conformal embedding of the rest of `X` into `D` leaves out, for each pair, an annulus or two discs
meeting in a node, and for each mark a disc round that mark.  So it is what convergence of curves
means away from the special points, without a map of the nodal curves.

## Main definitions

* `StableMappingClass.Moduli.HasDilatationLE`: the derivative is invertible, of dilatation at
  most `ε`, on a set.
* `StableMappingClass.Moduli.IsMarkedDisc`, `StableMappingClass.Moduli.IsNeck`: the pieces left
  out.
* `StableMappingClass.Moduli.IsNearlyWithinBy`, `StableMappingClass.Moduli.IsNearlyWithin`: the
  predicate, with the map given and not.
* `StableMappingClass.Moduli.IsCoordinateSystem`: coordinates with disjoint closed unit discs.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι σ : Type*} {g n : ℕ}

/-- At the points of `K` the derivative `L` of `h` is invertible and satisfies `|∂̄h| ≤ ε |∂h|`,
in the form used for deformations of stable curves. -/
def HasDilatationLE {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (h : X → Y) (K : Set X)
    (ε : ℝ) : Prop :=
  ∀ x ∈ K, ∀ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x →
    Bijective L ∧ ‖L 1 + Complex.I * L Complex.I‖ ≤ ε * ‖L 1 - Complex.I * L Complex.I‖

/-- A smaller set and a larger bound keep the dilatation bound. -/
theorem HasDilatationLE.mono {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {h : X → Y}
    {K K' : Set X} {ε ε' : ℝ} (hh : HasDilatationLE h K ε) (hK : K' ⊆ K) (hε : ε ≤ ε') :
    HasDilatationLE h K' ε' := fun x hx L hL =>
  ⟨(hh x (hK hx) L hL).1,
    (hh x (hK hx) L hL).2.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩

/-- What is left of `X` outside the open discs of radius `r` of the coordinates. -/
def core (z : σ → OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  {x | ∀ s, x ∉ (z s).symm '' ball 0 r}

/-- The circle of radius `r` of a coordinate. -/
def rim (z : OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  z.symm '' sphere 0 r

/-- The set `N` is a closed disc of `D` bounded by `A`, with the one special point `p`, at its
centre. -/
def IsMarkedDisc (D : StableNodalCurve g n) (A : Set D.carrier) (p : D.carrier)
    (N : Set D.carrier) : Prop :=
  ∃ a : C(closedBall (0 : ℂ) 1, D.carrier), Injective a ∧ range a = N ∧
    a '' {w | ‖(w : ℂ)‖ = 1} = A ∧ a ⟨0, mem_closedBall_self zero_le_one⟩ = p ∧
    N ∩ (D.branchSet ∪ range D.mark) = {p}

/-- The set `N` is a neck of `D` between `A` and `B`: an annulus free of special points with these
boundary circles, or two discs bounded by them and centred at the two branches of one node. -/
def IsNeck (D : StableNodalCurve g n) (A B : Set D.carrier) (N : Set D.carrier) : Prop :=
  (∃ a : C(Circle × unitInterval, D.carrier), Injective a ∧ range a = N ∧
      a '' {w | w.2 = 0} = A ∧ a '' {w | w.2 = 1} = B ∧
      Disjoint N (D.branchSet ∪ range D.mark)) ∨
    ∃ (p q : D.carrier) (P Q : Set D.carrier), s(p, q) ∈ D.nodePairs ∧ Disjoint P Q ∧
      P ∪ Q = N ∧ IsMarkedDisc D A p P ∧ IsMarkedDisc D B q Q

/-- A marked disc is compact. -/
theorem IsMarkedDisc.isCompact {D : StableNodalCurve g n} {A N : Set D.carrier} {p : D.carrier}
    (hN : IsMarkedDisc D A p N) : IsCompact N := by
  obtain ⟨a, -, rfl, -⟩ := hN
  exact isCompact_range a.continuous

/-- A marked disc is preconnected. -/
theorem IsMarkedDisc.isPreconnected {D : StableNodalCurve g n} {A N : Set D.carrier} {p : D.carrier}
    (hN : IsMarkedDisc D A p N) : IsPreconnected N := by
  obtain ⟨a, -, rfl, -⟩ := hN
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact isPreconnected_range a.continuous

/-- A neck is compact. -/
theorem IsNeck.isCompact {D : StableNodalCurve g n} {A B N : Set D.carrier}
    (hN : IsNeck D A B N) : IsCompact N := by
  obtain ⟨a, -, rfl, -⟩ | ⟨p, q, P, Q, -, -, rfl, hP, hQ⟩ := hN
  exacts [isCompact_range a.continuous, hP.isCompact.union hQ.isCompact]

/-- The maps `z` are holomorphic coordinates, vanishing at the points `p`, whose closed unit
discs are pairwise disjoint. -/
def IsCoordinateSystem (p : σ → X) (z : σ → OpenPartialHomeomorph X ℂ) : Prop :=
  (∀ s, z s ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω X ∧ p s ∈ (z s).source ∧ z s (p s) = 0 ∧
      closedBall 0 1 ⊆ (z s).target) ∧
    Pairwise (Disjoint on fun s => (z s).symm '' closedBall 0 1)

omit [ChartedSpace ℂ X] in
/-- A core is closed. -/
theorem isClosed_core {z : σ → OpenPartialHomeomorph X ℂ} {r : ℝ}
    (h : ∀ s, ball 0 r ⊆ (z s).target) : IsClosed (core z r) := by
  simp only [core, ofPred_forall]
  exact isClosed_iInter fun s =>
    ((z s).isOpen_image_symm_of_subset_target isOpen_ball (h s)).isClosed_compl

namespace IsCoordinateSystem

variable {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ}

/-- The closed discs of a coordinate system are compact. -/
theorem isCompact_closedDisc (hz : IsCoordinateSystem p z) {r : ℝ} (hr : r ≤ 1) (s : σ) :
    IsCompact ((z s).symm '' closedBall 0 r) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((z s).continuousOn_symm.mono
    ((closedBall_subset_closedBall hr).trans (hz.1 s).2.2.2))

/-- The open discs of a coordinate system are open. -/
theorem isOpen_disc (hz : IsCoordinateSystem p z) {r : ℝ} (hr : r ≤ 1) (s : σ) :
    IsOpen ((z s).symm '' ball 0 r) :=
  (z s).isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr)).trans (hz.1 s).2.2.2)

/-- The cores of a coordinate system are closed. -/
theorem isClosed_core (hz : IsCoordinateSystem p z) {r : ℝ} (hr : r ≤ 1) :
    IsClosed (core z r) :=
  Moduli.isClosed_core fun s =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)).trans (hz.1 s).2.2.2

end IsCoordinateSystem

/-- The stable curve `D` is **nearly within** the nodal marked data with coordinates `z` (two at
each of the pairs `ι`, one at each of the `n` marks) **by** `h`, up to `ε` outside the discs of
radius `r`: on a neighbourhood of the core `h` is injective and `C¹`, it has dilatation at most
`ε` on the core, misses the special points of `D` there, and leaves out a neck for each pair and a
marked disc for each mark. -/
def IsNearlyWithinBy (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ) (r ε : ℝ)
    (D : StableNodalCurve g n) (h : X → D.carrier) : Prop :=
  ∃ (U : Set X) (neck : ι → Set D.carrier) (cap : Fin n → Set D.carrier),
    IsOpen U ∧ core z r ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U ∧
    HasDilatationLE h (core z r) ε ∧
    Disjoint (h '' core z r) (D.branchSet ∪ range D.mark) ∧
    (∀ k, IsNeck D (h '' rim (z (.inl (k, false))) r) (h '' rim (z (.inl (k, true))) r) (neck k) ∧
      neck k ∩ h '' core z r = h '' rim (z (.inl (k, false))) r ∪ h '' rim (z (.inl (k, true))) r) ∧
    (∀ i, IsMarkedDisc D (h '' rim (z (.inr i)) r) (D.mark i) (cap i) ∧
      cap i ∩ h '' core z r = h '' rim (z (.inr i)) r) ∧
    Pairwise (Disjoint on Sum.elim neck cap) ∧
    h '' core z r ∪ (⋃ k, neck k) ∪ (⋃ i, cap i) = univ

/-- The stable curve `D` is **nearly within** the nodal marked data with coordinates `z`, up to
`ε` outside the discs of radius `r`, when it is so by some map. -/
def IsNearlyWithin (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ) (r ε : ℝ)
    (D : StableNodalCurve g n) : Prop :=
  ∃ h : X → D.carrier, IsNearlyWithinBy z r ε D h

/-- A larger bound keeps a curve nearly within by the same map. -/
theorem IsNearlyWithinBy.mono {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε ε' : ℝ}
    {D : StableNodalCurve g n} {h : X → D.carrier} (hD : IsNearlyWithinBy z r ε D h) (hε : ε ≤ ε') :
    IsNearlyWithinBy z r ε' D h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hrest⟩ := hD
  exact ⟨U, neck, cap, hU, hKU, hh, hinj, hdil.mono Subset.rfl hε, hrest⟩

end StableMappingClass.Moduli
