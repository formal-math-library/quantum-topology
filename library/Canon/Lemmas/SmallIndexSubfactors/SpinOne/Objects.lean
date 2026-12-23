/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.GHJ.PathFlat
import Canon.Lemmas.SmallIndexSubfactors.SpinOne.Connection
import Canon.Lemmas.Subfactor.Connection.Category
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# The algebra of the spin-one connection and its square

On the path `A₆` the morphisms from the identity connection to a connection are counted by its
vertical loops at the end `0` of the path. The product `α ᾱ` of the spin-one connection with its
conjugate has one such loop, its square has three.

## Main statements

* `SmallIndexSubfactors.SpinOne.finrank_unit_hom`
* `SmallIndexSubfactors.SpinOne.finrank_unit_hom_algebraObj`
* `SmallIndexSubfactors.SpinOne.finrank_unit_hom_sq_algebraObj`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace SpinOne

/-- The connection times its conjugate. -/
noncomputable abbrev algebraObj : ConnCat graph :=
  connection.comp connection.dual

/-- The number of vertical edges of a connection of the path to itself between two vertices. -/
noncomputable abbrev edgeCount (γ : ConnCat graph) (a b : Fin 6) : ℕ :=
  Connection.count (K := graph) (L := graph) γ a b

/-- The morphisms from the identity are counted by the loops at the end of the path. -/
theorem finrank_unit_hom (γ : ConnCat graph) :
    Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ γ) = edgeCount γ 0 0 := by
  have e : Connection.Flat (K := graph) (L := graph) (𝟙_ (ConnCat graph)) γ ≃ₗ[ℂ]
      (𝟙_ (ConnCat graph) ⟶ γ) :=
    (Connection.flatEquivHom isConnected_graph (𝟙_ (ConnCat graph)) γ).trans
      (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect graph)
        (X := 𝟙_ (ConnCat graph)) (Y := γ))
        ⟨(ConnCat.toSect graph).map_injective, (ConnCat.toSect graph).map_surjective⟩).symm
  refine e.finrank_eq.symm.trans ((finrank_flat_eq_sum_count_of_path (r := fun a : Fin 6 => a.val)
    isConnected_graph Fin.val_injective (by decide) (o := (0 : Fin 6)) rfl).trans ?_)
  refine (Finset.sum_congr rfl fun b _ => congrArg (edgeCount γ 0 b * ·)
    (Connection.count_ofAut (K := graph) (Equiv.refl (Fin 6)) (fun _ _ => Iff.rfl)
      (fun _ => Iff.rfl) (fun _ => rfl) 0 b)).trans ?_
  refine (Finset.sum_eq_single (0 : Fin 6) (fun b _ hb => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans
    ((congrArg (edgeCount γ 0 0 * ·) (if_pos rfl)).trans (mul_one _))
  exact (congrArg (edgeCount γ 0 b * ·) (if_neg (Ne.symm hb))).trans (mul_zero _)

/-- The vertical edges of the connection. -/
def edgeTable (a b : Fin 6) : ℕ :=
  (List.finRange 12).countP fun e => decide (upper e = a ∧ lower e = b)

/-- The vertical edges of the connection are as in the table. -/
theorem count_connection : ∀ a b : Fin 6, connection.count a b = edgeTable a b := by
  decide +kernel

/-- The edges of `α ᾱ`. -/
theorem edgeCount_algebraObj (a c : Fin 6) :
    edgeCount algebraObj a c = ∑ b, edgeTable a b * edgeTable c b := by
  rw [edgeCount, Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Connection.count_dual, count_connection, count_connection]

/-- The algebra contains the unit once. -/
theorem finrank_unit_hom_algebraObj :
    Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1 := by
  rw [finrank_unit_hom, edgeCount_algebraObj]
  decide

/-- The square of the algebra contains the unit three times. -/
theorem finrank_unit_hom_sq_algebraObj :
    Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ (𝟙_ (ConnCat graph) ⊗ algebraObj) ⊗ algebraObj) =
      3 := by
  have h : ∀ γ δ : ConnCat graph, ∀ a c, edgeCount (γ ⊗ δ) a c =
      ∑ b, edgeCount γ a b * edgeCount δ b c := fun γ δ a c => Connection.count_comp _ _ _ _
  have h1 : ∀ a c : Fin 6, edgeCount (𝟙_ (ConnCat graph)) a c = if a = c then 1 else 0 :=
    Connection.count_ofAut (K := graph) (Equiv.refl (Fin 6)) (fun _ _ => Iff.rfl)
      (fun _ => Iff.rfl) (fun _ => rfl)
  simp only [finrank_unit_hom, h, h1, edgeCount_algebraObj]
  decide

end SpinOne

end SmallIndexSubfactors
