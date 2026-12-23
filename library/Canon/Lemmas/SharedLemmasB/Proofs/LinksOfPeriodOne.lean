import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.Complement

/-!
# Complements and linking numbers of links of period one

A link in space with components of period `2π` becomes a link of period one by the change of
parameter `t ↦ 2πt`. The complement stays the same set
(`SharedLemmasB.LinksOfPeriodOne.complement_toPeriodOne`), and so does the sum of the linking numbers
over the pairs of components (`SharedLemmasB.LinksOfPeriodOne.totalLinkingNumber_toPeriodOne`).
-/

open scoped Manifold

namespace SharedLemmasB.LinksOfPeriodOne

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement of a link does not change when the link is read in period one. -/
theorem complement_toPeriodOne : L.toPeriodOne.complement = L.complement :=
  congrArg compl L.image_toPeriodOne

/-- The total linking number does not change when the link is read in period one. -/
theorem totalLinkingNumber_toPeriodOne :
    L.toPeriodOne.totalLinkingNumber = L.totalLinkingNumber := by
  calc L.toPeriodOne.totalLinkingNumber
      = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, L.linkingNumber p.1.1 p.1.2 :=
        Finset.sum_congr rfl fun p _ => L.linkingNumber_toPeriodOne p.2.ne
    _ = ∑ p : Fin n × Fin n with p.1 < p.2, L.linkingNumber p.1 p.2 :=
        (Finset.sum_subtype _ (by simp) fun p : Fin n × Fin n => L.linkingNumber p.1 p.2).symm
    _ = L.totalLinkingNumber := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Knot.Link.totalLinkingNumber]

end SharedLemmasB.LinksOfPeriodOne
