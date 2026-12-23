/-
The states of the coloured links at the boundary of two shadows.
-/
import Canon.Lemmas.StatementNotions.ShadowLinks.HopfLink
import Canon.Lemmas.StatementNotions.ShadowLinks.LinkStates
import Canon.Lemmas.StatementNotions.ShadowLinks.OneVertex

/-!
# The states of two coloured links

On the shadow of the Hopf link the two annuli have the colours of the components, and the disc has
any colour.  On the shadow with one true vertex each region is at a component, so there is one
state.

## Main results

* `StatementNotions.ShadowLinks.HopfLink.linkStates_eq`
* `StatementNotions.ShadowLinks.OneVertex.linkStates_eq`
-/

noncomputable section

open Geometry Geometry.SimplicialComplex SpineModels FurtherTheory

namespace StatementNotions.ShadowLinks

attribute [local instance 10000] Nat.decidableForallFin Finset.decidableDforallFinset
  List.decidableBAll

namespace HopfLink

/-- A point on a component of the boundary. -/
def point (i : Fin 2) : ((listed triangles).boundary 2).space :=
  ⟨corner (![3, 6] i), (corner_mem_boundary_iff isRegionTable.card_eq).2
    ⟨![4, 7] i, (by decide +kernel : ∀ i, ![(3 : Fin 9), 6] i ≠ ![4, 7] i ∧
      degree triangles {![3, 6] i, ![4, 7] i} = 1) i⟩⟩

/-- The states give the two annuli the colours of the components and the disc any colour. -/
theorem linkStates_eq {ι : Type*}
    (b : ConnectedComponents ((listed triangles).boundary 2).space → ι) :
    linkStates (listed triangles) b =
      Set.range fun a => ![a, b (point 0), b (point 1)] ∘ isRegionTable.regionsEquiv := by
  have hT := isRegionTable
  ext φ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Fin 3 → ι, ψ ∘ hT.regionsEquiv = φ :=
    ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
  have hinj := hT.regionsEquiv.surjective.injective_comp_right (γ := ι)
  rw [hT.mem_linkStates_iff, Set.mem_range]
  constructor
  · intro h
    refine ⟨ψ 0, congrArg (· ∘ _) (funext fun i => ?_)⟩
    fin_cases i
    exacts [rfl, (h {0, 1, 3} (by decide +kernel) 3 (by decide) (point 0).2).symm,
      (h {0, 1, 6} (by decide +kernel) 6 (by decide) (point 1).2).symm]
  · rintro ⟨a, h⟩ t ht i hit hi
    have hψ := hinj h
    rcases (by decide +kernel : ∀ t ∈ triangles, ∀ i ∈ t,
      (∃ j, i ≠ j ∧ degree triangles {i, j} = 1) →
        regionOf t = 1 ∧ (i = 3 ∨ degree triangles {i, 3} = 1) ∨
          regionOf t = 2 ∧ (i = 6 ∨ degree triangles {i, 6} = 1)) t ht i hit
      ((corner_mem_boundary_iff hT.card_eq).1 hi) with ⟨hr, h'⟩ | ⟨hr, h'⟩ <;> rw [hr, ← hψ]
    exacts [congrArg b (mk_corner_eq_mk_corner hT.card_eq h' hi (point 0).2).symm,
      congrArg b (mk_corner_eq_mk_corner hT.card_eq h' hi (point 1).2).symm]

end HopfLink

namespace OneVertex

/-- A point on a component of the boundary. -/
def point (i : Fin 3) : ((listed triangles).boundary 2).space :=
  ⟨corner (![5, 8, 11] i), (corner_mem_boundary_iff isRegionTable.card_eq).2
    ⟨![6, 9, 12] i, (by decide +kernel : ∀ i, ![(5 : Fin 15), 8, 11] i ≠ ![6, 9, 12] i ∧
      degree triangles {![5, 8, 11] i, ![6, 9, 12] i} = 1) i⟩⟩

/-- Each vertex of the boundary lies on the component of its region. -/
theorem mk_corner_eq {t : Finset (Fin 15)} (ht : t ∈ triangles) {i : Fin 15} (hit : i ∈ t)
    (hi : corner i ∈ ((listed triangles).boundary 2).space) :
    ConnectedComponents.mk (⟨corner i, hi⟩ : ((listed triangles).boundary 2).space) =
      ConnectedComponents.mk (point (regionOf t)) := by
  have h3 := isRegionTable.card_eq
  obtain ⟨j, hij, h⟩ := (corner_mem_boundary_iff h3).1 hi
  have h5 : 5 ≤ i :=
    (by decide +kernel : ∀ i j, i ≠ j → degree triangles {i, j} = 1 → 5 ≤ i) i j hij h
  rcases (by decide +kernel : ∀ t ∈ triangles, ∀ i ∈ t, 5 ≤ i → i = 13 ∧ regionOf t = 2 ∨
    i = ![5, 8, 11] (regionOf t) ∨ degree triangles {i, ![5, 8, 11] (regionOf t)} = 1)
    t ht i hit h5 with ⟨rfl, hr⟩ | h
  · have h12 : corner 12 ∈ ((listed triangles).boundary 2).space :=
      (corner_mem_boundary_iff h3).2 ⟨11, by decide +kernel⟩
    rw [hr]
    exact (mk_corner_eq_mk_corner h3 (.inr (by decide +kernel)) hi h12).trans
      (mk_corner_eq_mk_corner h3 (.inr (by decide +kernel)) h12 (point 2).2)
  · exact mk_corner_eq_mk_corner h3 h hi (point (regionOf t)).2

/-- Each region is at a component, so the colours of the components are the only state. -/
theorem linkStates_eq {ι : Type*}
    (b : ConnectedComponents ((listed triangles).boundary 2).space → ι) :
    linkStates (listed triangles) b = {(fun i => b (point i)) ∘ isRegionTable.regionsEquiv} := by
  have hT := isRegionTable
  ext φ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Fin 3 → ι, ψ ∘ hT.regionsEquiv = φ :=
    ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
  rw [hT.mem_linkStates_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    refine congrArg (· ∘ _) (funext fun i => ?_)
    obtain ⟨t, ht, hi, hr⟩ := (by decide +kernel : ∀ i, ∃ t ∈ triangles,
      ![(5 : Fin 15), 8, 11] i ∈ t ∧ regionOf t = i) i
    exact (congrArg ψ hr.symm).trans (h t ht _ hi (point i).2)
  · intro h t ht i hit hi
    rw [hT.regionsEquiv.surjective.injective_comp_right h]
    exact congrArg b (mk_corner_eq ht hit hi).symm

end OneVertex

end StatementNotions.ShadowLinks

end
