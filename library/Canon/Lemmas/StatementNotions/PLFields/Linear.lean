/-
Linear combinations of fields: disjoint unions are tensor products, gluing is injective.
-/
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Linear combinations of fields

Taking linear combinations of the fields with a given boundary value turns a system of fields of
sets into one enriched in `K`-modules: the module of a disjoint union is the tensor product of the
modules of the summands, and gluing is an injective linear map.
-/

open Set TensorProduct

universe w

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k : ℕ} (S : SystemOfFields n) (K : Type w) [CommRing K]

/-- The linear combinations of the fields with boundary value `c`. -/
abbrev Combinations {X : Manifold (k + 1)} (c : S.Field X.boundary) : Type w :=
  {x : S.Field X // S.bd x = c} →₀ K

section sum

variable {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} {i' : X.boundary → Z.boundary}
  {j' : Y.boundary → Z.boundary} {b : S.Field Z.boundary} {c : S.Field X.boundary}
  {d : S.Field Y.boundary}

/-- The fields on a disjoint union with given boundary value are the pairs of fields with the
boundary values on the summands. -/
def boundarySumEquiv (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j')
    (hi : ∀ p, Z.incl (i' p) = i (X.incl p)) (hj : ∀ p, Z.incl (j' p) = j (Y.incl p))
    (hc : S.Restricts i' b c) (hd : S.Restricts j' b d) :
    {z // S.bd z = b} ≃ {x // S.bd x = c} × {y // S.bd y = d} :=
  ((S.sumEquiv h).subtypeEquiv fun z => by
    have hx := S.restricts_comp (S.restricts_left h z) (S.restricts_bd _)
    have hy := S.restricts_comp (S.restricts_right h z) (S.restricts_bd _)
    rw [show i ∘ X.incl = Z.incl ∘ i' from (funext hi).symm] at hx
    rw [show j ∘ Y.incl = Z.incl ∘ j' from (funext hj).symm] at hy
    have hx := S.restricts_of_comp h'.isPL_left (S.restricts_bd z) hx
    have hy := S.restricts_of_comp h'.isPL_right (S.restricts_bd z) hy
    exact ⟨fun hz => ⟨S.restricts_unique (hz ▸ hx) hc, S.restricts_unique (hz ▸ hy) hd⟩,
      fun ⟨h₁, h₂⟩ => S.eq_of_restricts_summands h' (h₁ ▸ hx) (h₂ ▸ hy) hc hd⟩).trans
    (Equiv.subtypeProdEquivProd (p := fun x => S.bd x = c) (q := fun y => S.bd y = d))

/-- The linear combinations of fields on a disjoint union are the **tensor product** of those on
the summands. -/
def combinationsSumEquiv (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j')
    (hi : ∀ p, Z.incl (i' p) = i (X.incl p)) (hj : ∀ p, Z.incl (j' p) = j (Y.incl p))
    (hc : S.Restricts i' b c) (hd : S.Restricts j' b d) :
    S.Combinations K b ≃ₗ[K] S.Combinations K c ⊗[K] S.Combinations K d :=
  (Finsupp.domLCongr (S.boundarySumEquiv h h' hi hj hc hd)).trans
    (finsuppTensorFinsupp' K _ _).symm

end sum

/-- The linear combinations of the fields that agree along the seam embed into those of the glued
manifold. -/
theorem glueLinear_injective {X W : Manifold (k + 1)} (g : Gluing X W) :
    Function.Injective (Finsupp.lmapDomain K K fun x => (S.glueEquiv g x).1) :=
  Finsupp.mapDomain_injective (Subtype.val_injective.comp (S.glueEquiv g).injective)

end PLBlob.SystemOfFields

end
