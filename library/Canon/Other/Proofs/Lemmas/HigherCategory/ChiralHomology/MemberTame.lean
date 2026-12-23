import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscTameness
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesMember
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MemberTransport

/-!
# The pieces of a family over boxes are tame

A piece of a family of bordisms over a box is one part of a reindexed family, cut between ends
lying inside the cutting intervals. Its fibres can therefore be transported along the straight
contraction of the simplex of the box to any of its points: it has transports, so it is tame.

## Main definitions

* `Canon.Bordism.FamilyBoxes.cutPart`: some labels of a family cut by one box.

## Main results

* `Canon.Bordism.FamilyBoxes.hasTransports_framedMember`: pieces have transports.
-/

open CategoryTheory Opposite Set

namespace Canon

namespace Bordism.FamilyBoxes

variable {n m : ℕ} {k : MultiSimplex n} {a : SimplexCategory} {Y : SegalGamma}
  (σ : BordismFamily n m (fun i ↦ (k i).len) a.len) (X : FamilyBoxes k σ.intervals)

/-- The part of a family made of some labels, over the simplex of boxes and cut by one of them. -/
noncomputable def cutPart (φ : Fin m → Option (Fin 1)) (c : Fin (∏ i, (X.index i).len)) :
    Set (Point n X.base.len) :=
  (σ.reindex φ (fun _ ↦ OrderHom.id) X.toParam).part 0 ∩ {p | timeParam p ∈ X.box c}

theorem mem_cutPart {φ : Fin m → Option (Fin 1)} {c : Fin (∏ i, (X.index i).len)}
    {p : Point n X.base.len} :
    p ∈ cutPart σ X φ c ↔ timeParam p ∈ X.box c ∧
      ∃ γ, φ γ = some 0 ∧ (p.1, TopologicalSimplex.map X.toParam p.2) ∈ σ.part γ :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩,
    fun h ↦ ⟨⟨X.mapsTo_box _ (x := timeParam p) h.1, h.2⟩, h.1⟩⟩

/-- The fibres of a cut part have transports, in every large number of coordinates. -/
theorem exists_fibreTransport_cutPart (φ : Fin m → Option (Fin 1))
    (c : Fin (∏ i, (X.index i).len)) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      ∀ path : C(TopologicalSimplex X.base.len × unitInterval, TopologicalSimplex X.base.len),
        (∀ s, path (s, 0) = s) →
          Nonempty (FibreTransport (inclPoint N ⁻¹' cutPart σ X φ c) path) :=
  ((σ.reindex φ (fun _ ↦ OrderHom.id) X.toParam).isBordismFamily 0).exists_fibreTransport
    (a := fun i ↦ X.left i (finPiFinEquiv.symm c i))
    (b := fun i ↦ X.right i (finPiFinEquiv.symm c i))
    (fun i s ↦ X.left_lt_right i _ s) (fun i s ↦ ⟨_, X.left_mem i _ s⟩)
    (fun i s ↦ ⟨_, X.right_mem i _ s⟩)

open scoped Classical in
/-- A piece is a cut part. -/
theorem member_eq (f : SegalGamma.mk m ⟶ Y) (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    member σ f X β =
      cutPart σ X (fun γ ↦ if f.toFun γ = some (finProdFinEquiv.symm β).1 then some 0 else none)
        (finProdFinEquiv.symm β).2 := by
  ext p
  simp [mem_cutPart, member]

/-- The pieces of a family of framed bordisms over boxes have transports. -/
theorem hasTransports_framedMember
    (b : StructuredFamily (framingStructure n) m (fun i ↦ (k i).len) a)
    (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k b.family.intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) : (framedMember b f X β).HasTransports := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_fibreTransport_cutPart b.family X
    (fun γ ↦ if f.toFun γ = some (finProdFinEquiv.symm β).1 then some 0 else none)
    (finProdFinEquiv.symm β).2
  obtain ⟨N₁, hN₁⟩ := b.family.isBordismFamily_total.exists_chart_le
  obtain ⟨hzero, hfam⟩ := hN₁ (max N₀ N₁) (le_max_right _ _)
  refine ⟨max N₀ N₁, ((isOpenPullback_member b.family f X β).chart hzero hfam).1, fun p ↦ ?_⟩
  show Nonempty (FibreTransport (inclPoint _ ⁻¹' member b.family f X β) _)
  rw [member_eq]
  exact hN₀ _ (le_max_left _ _) _ (TopologicalSimplex.contraction_zero p)

end Bordism.FamilyBoxes

end Canon
