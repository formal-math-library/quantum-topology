import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Zorn

/-!
# Maximal isotropic subgroups exist

By Zorn's lemma, every quadratic map on an abelian group has a subgroup that is maximal among
those on which it vanishes. No finiteness is needed.
-/

/-- A quadratic map `Q` on an abelian group has a subgroup that is maximal among the subgroups on
which `Q` vanishes: the union of a chain of such subgroups is one. -/
theorem QuadraticMap.nonempty_maximal_isotropic {G N : Type*} [AddCommGroup G] [AddCommGroup N]
    (Q : QuadraticMap ℤ G N) :
    Nonempty {H : Submodule ℤ G // Maximal (fun K : Submodule ℤ G => ∀ x ∈ K, Q x = 0) H} := by
  obtain ⟨H, -, hH⟩ := zorn_le_nonempty₀ {K : Submodule ℤ G | ∀ x ∈ K, Q x = 0}
    (fun c hc hchain y hy => ⟨sSup c, fun x hx => by
      obtain ⟨K, hK, hxK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hx
      exact hc hK x hxK, fun z hz => le_sSup hz⟩) ⊥
    (fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero])
  exact ⟨⟨H, hH⟩⟩
