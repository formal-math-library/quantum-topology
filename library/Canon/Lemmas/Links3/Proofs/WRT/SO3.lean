import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Bridge.Proofs.WRT.SO3Value

/-!
# The `SO(3)` invariant of Reshetikhin and Turaev: two versions that agree

For odd `r ≥ 3` a proof in the library reads the `SO(3)` invariant `⟨M⟩'_r` of a closed oriented
3-manifold from a blackboard diagram of a framed link on which surgery gives the manifold, with the
even colours (`Canon.LinkDiagram.so3RTValue`), at any primitive `2r`-th root of unity. The official
invariant `WRT.IsSO3Value` is taken at `A = exp (πi/r)`, with all colours. At this root they agree.

## Main results

In the namespace `Published3.Links.SO3`:

* `isSO3Value_iff_isSO3RTInvariant`: the two invariants of a manifold have the same values.
* `isSO3Value_iff_eq_so3RTValue`: the official value is the number of any diagram of the proof.
* `diagramValue_eq_so3RTValue`: the two numbers of a diagram are equal.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Diagram WRT

namespace Published3.Links.SO3

variable {M : BordismB.ClosedOrientedManifold 3} {r : ℕ} {t : ℂ}

/-- **The invariant of a manifold.** For odd `r ≥ 3` the official values of the `SO(3)` invariant of
a closed oriented 3-manifold, which are taken at `A = exp (πi/r)`, are the values of the proof's
invariant at that root of unity. For other `r` neither has a value. -/
theorem isSO3Value_iff_isSO3RTInvariant :
    IsSO3Value r M.carrier M.orientation t ↔
      M.toOther.IsSO3RTInvariant r (IsSO3Value.root r) t := by
  refine ⟨fun h => h.isSO3RTInvariant (.refl _), fun h => ?_⟩
  have : ConnectedSpace M.carrier := h.connectedSpace
  obtain ⟨-, ⟨n, L, hL, -⟩, -⟩ := existsUnique_isValue (r := 1) (a := 1) (Or.inl rfl) M
  obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
  have hs : IsSO3Value r M.carrier M.orientation (IsSO3Value.diagramValue r P o f) :=
    ⟨h.1.2.1, h.1.1, P, o, f, ⟨n, L, hP, hL⟩, rfl⟩
  rwa [h.eq (hs.isSO3RTInvariant (.refl _))]

/-- **The value from a diagram.** For odd `r ≥ 3` the official value of the `SO(3)` invariant of a
closed oriented 3-manifold is the number `⟨·⟩'_r` that the proof reads, at `A = exp (πi/r)`, from
any blackboard diagram of a framed link on which surgery gives the manifold. -/
theorem isSO3Value_iff_eq_so3RTValue (hr : Odd r) (h3 : 3 ≤ r) {F : SpatialFramedLink}
    (hM : M.toOther.IsPresentedBy F) {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    IsSO3Value r M.carrier M.orientation t ↔ t = D.so3RTValue r (IsSO3Value.root r) := by
  have hv : M.toOther.IsSO3RTInvariant r (IsSO3Value.root r)
      (D.so3RTValue r (IsSO3Value.root r)) :=
    ⟨⟨h3, hr, IsSO3Value.isPrimitiveRoot_root h3⟩, F, hM, D, hD, rfl⟩
  rw [isSO3Value_iff_isSO3RTInvariant]
  exact ⟨fun h => h.eq hv, fun h => h ▸ hv⟩

/-- **The number of a diagram.** Let `D` be a diagram of the proof whose blackboard framing is that
of the framed link `F` in space, and let `(P, o)` with the integers `f` be an official diagram of
the same framed link, moved to the 3-sphere. For odd `r ≥ 3` the two numbers `⟨·⟩'_r` at
`A = exp (πi/r)` are equal. -/
theorem diagramValue_eq_so3RTValue (hr : Odd r) (h3 : 3 ≤ r) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {P : PD}
    {o : P.Orientation} {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L)
    {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) {D : LinkDiagram}
    (hD : D.RepresentsFramed F) :
    IsSO3Value.diagramValue r P o f = D.so3RTValue r (IsSO3Value.root r) := by
  obtain ⟨N, hN, hS⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hL
  exact (isSO3Value_iff_eq_so3RTValue (M := .ofOther N) hr h3 ⟨N, hN, .refl _⟩ hD).1
    ⟨hr, h3, P, o, f, ⟨n, L, hP, hS⟩, rfl⟩

end Published3.Links.SO3
