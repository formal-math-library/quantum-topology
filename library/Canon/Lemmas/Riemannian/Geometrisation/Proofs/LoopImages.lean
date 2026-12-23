/-
Images of fundamental groups read off the loops of a ball at its centre.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CollapseImages

/-!
# Images read off the loops at one point

In the collapse the group of a small set is read off a path connected ball around it: the loops
of the ball at its centre lie in a virtually abelian subgroup of the group of a larger set.  A
change of base point inside the ball gives every part of the ball an amenable image in the larger
set, and carries triviality at the centre to all base points.

## Main results

* `Geometrisation.hasInvariantMean_of_virtuallyAbelian`
* `Geometrisation.hasAmenableImage_inclusion_of_loops`: amenable images inside a ball.
* `Geometrisation.homotopic_refl_of_loops`: null loops inside a ball.
-/

noncomputable section

open Set Function Topology SingularSubdivision

namespace Geometrisation

variable {X : Type*} [TopologicalSpace X]

/-- A group with an abelian subgroup of finite index has an invariant mean. -/
theorem hasInvariantMean_of_virtuallyAbelian {G : Type*} [Group G] (B : Subgroup G)
    [B.FiniteIndex] (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) : HasInvariantMean G :=
  let : CommGroup B := { mul_comm := fun a b => Subtype.ext (hB a a.2 b b.2) }
  HasInvariantMean.of_finiteIndex (hasInvariantMean_of_commGroup (G := B))

/-- A loop at a point of a set carried to a base point along a path in the set stays in the set. -/
private theorem range_transport_subset {B : Set X} {u z : X} (w : Path u z) (hw : range w ⊆ B)
    (γ : Path u u) (hγ : range γ ⊆ B) : range (w.symm.trans (γ.trans w)) ⊆ B := by
  simp only [Path.trans_range, Path.symm_range, union_subset_iff]
  exact ⟨hw, hγ, hw⟩

/-- **Amenable images inside a ball.** If the loops of a path connected subset `B` of `T` at one
of its points lie in a subgroup with an invariant mean, every part of `B` has amenable image in
`T`. -/
theorem hasAmenableImage_inclusion_of_loops {S T B : Set X} (hSB : S ⊆ B) (hBT : B ⊆ T)
    (hB : IsPathConnected B) (z : T) (hz : (z : X) ∈ B) (F : Subgroup (FundamentalGroup T z))
    (hF : HasInvariantMean F)
    (hloops : ∀ γ : Path z z, (∀ t, (γ t : X) ∈ B) →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F) :
    HasAmenableImage (⟨Set.inclusion (hSB.trans hBT), continuous_inclusion _⟩ : C(S, T)) := by
  intro u
  let i : C(S, T) := ⟨Set.inclusion (hSB.trans hBT), continuous_inclusion _⟩
  obtain ⟨w, hw⟩ := hB.joinedIn (u : X) (hSB u.2) z hz
  let w' : Path (i u) z := ⟨⟨fun t => ⟨w t, hBT (hw t)⟩, w.continuous.subtype_mk _⟩,
    Subtype.ext w.source, Subtype.ext w.target⟩
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath w'
  have hΦ : ∀ g : (FundamentalGroup.map i u).range, Φ g.1 ∈ F := by
    rintro ⟨_, γ₀, rfl⟩
    induction γ₀ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact hloops (w'.symm.trans ((γ.map i.continuous).trans w')) fun t =>
      range_transport_subset (B := (Subtype.val : T → X) ⁻¹' B) w' (range_subset_iff.2 hw)
        (γ.map i.continuous) (range_subset_iff.2 fun s => hSB (γ s).2) (mem_range_self t)
  exact HasInvariantMean.of_injective
    ((Φ.toMonoidHom.comp (FundamentalGroup.map i u).range.subtype).codRestrict F hΦ)
    (fun a b h => Subtype.ext (Φ.injective (congrArg Subtype.val h))) hF

/-- **Null loops inside a ball.** If the loops of a path connected set at one of its points are
null-homotopic in the space, so are all its loops. -/
theorem homotopic_refl_of_loops {B : Set X} (hB : IsPathConnected B) {z : X} (hz : z ∈ B)
    (hnull : ∀ γ : Path z z, range γ ⊆ B → γ.Homotopic (Path.refl z)) (u : X) (γ : Path u u)
    (hγ : range γ ⊆ B) : γ.Homotopic (Path.refl u) := by
  obtain ⟨w, hw⟩ := hB.joinedIn u (hγ ⟨0, γ.source⟩) z hz
  have h : FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (FundamentalGroup.fromPath (.mk γ)) = 1 :=
    Path.Homotopic.Quotient.eq.2 (hnull (w.symm.trans (γ.trans w))
      (range_transport_subset w (range_subset_iff.2 hw) γ hγ))
  rw [map_eq_one_iff _ (MulEquiv.injective _)] at h
  exact Path.Homotopic.Quotient.exact h

end Geometrisation
