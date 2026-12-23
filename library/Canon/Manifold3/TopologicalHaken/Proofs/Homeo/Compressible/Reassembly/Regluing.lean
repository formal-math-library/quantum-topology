/-
Manifolds with systems of discs glued from a homeomorphism of the cores.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.PasteCover
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem

/-!
# Regluing

A homeomorphism of the cores that carries the ends of each band to the ends of a band, by one
homeomorphism of the disc at both ends, extends over the bands.

## Main results

* `LowDimensionalTopology.DiscSystem.nonempty_homeomorph_of_ends`.
-/

open Set Topology Function

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

namespace DiscSystem

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

/-- A closed band is closed. -/
theorem isClosed_closedBand (D : DiscSystem X) : IsClosed (D.band '' {p | |p.2.2| ≤ 1}) := by
  have h := (D.isCompact_band_image (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isClosed
  rwa [show {p : Fin D.num × Disc × ℝ | p.2.2 ∈ Icc (-1) 1} = {p | |p.2.2| ≤ 1} by
    ext p; simp [abs_le]] at h

omit [T2Space X] in
/-- The core and the closed bands cover the space. -/
theorem mem_core_or_mem_closedBand (D : DiscSystem X) (x : X) :
    x ∈ D.core ∨ x ∈ D.band '' {p | |p.2.2| ≤ 1} :=
  (em (x ∈ D.core)).imp id fun h => by
    obtain ⟨p, hp, rfl⟩ := not_not.1 h
    exact ⟨p, (show |p.2.2| < 1 from hp).le, rfl⟩

variable (D : DiscSystem X) (E : DiscSystem Y)

/-- **Regluing**: a homeomorphism of the cores that matches the ends extends over the bands. -/
theorem nonempty_homeomorph_of_ends (k : D.core ≃ₜ E.core) (π : Fin D.num ≃ Fin E.num)
    (ρ : Fin D.num → Disc ≃ₜ Disc)
    (h : ∀ p : Fin D.num × Disc × ℝ, |p.2.2| = 1 → ∀ hp : D.band p ∈ D.core,
      (k ⟨D.band p, hp⟩ : Y) = E.band (π p.1, ρ p.1 p.2.1, p.2.2)) :
    Nonempty (X ≃ₜ Y) := by
  let M : Fin D.num × Disc × ℝ ≃ₜ Fin E.num × Disc × ℝ :=
    { toFun := fun p => (π p.1, ρ p.1 p.2.1, p.2.2)
      invFun := fun q => (π.symm q.1, (ρ (π.symm q.1)).symm q.2.1, q.2.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
        (continuous_const (y := π i)).prodMk
          (((ρ i).continuous.comp continuous_fst).prodMk (continuous_snd (X := Disc) (Y := ℝ)))
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        (continuous_const (y := π.symm i)).prodMk
          (((ρ (π.symm i)).symm.continuous.comp continuous_fst).prodMk
            (continuous_snd (X := Disc) (Y := ℝ))) }
  let e : ↥(D.band '' {p | |p.2.2| ≤ 1}) ≃ₜ ↥(E.band '' {p | |p.2.2| ≤ 1}) :=
    (D.isOpenEmbedding.isEmbedding.homeomorphImage _).symm.trans
      ((M.subtype (p := fun p => |p.2.2| ≤ 1) (q := fun p => |p.2.2| ≤ 1) fun _ => Iff.rfl).trans
        (E.isOpenEmbedding.isEmbedding.homeomorphImage _))
  have he : ∀ p (hp : |p.2.2| ≤ 1), (e ⟨D.band p, p, hp, rfl⟩ : Y) = E.band (M p) := by
    intro p hp
    have h1 : (D.isOpenEmbedding.isEmbedding.homeomorphImage {p | |p.2.2| ≤ 1}).symm
        ⟨D.band p, p, hp, rfl⟩ = ⟨p, hp⟩ := (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)
    show (E.isOpenEmbedding.isEmbedding.homeomorphImage {p | |p.2.2| ≤ 1} (M.subtype _
      ((D.isOpenEmbedding.isEmbedding.homeomorphImage {p | |p.2.2| ≤ 1}).symm _)) : Y) = _
    rw [h1]
    rfl
  let A : Bool → Set X := fun b => bif b then D.core else D.band '' {p | |p.2.2| ≤ 1}
  let B : Bool → Set Y := fun b => bif b then E.core else E.band '' {p | |p.2.2| ≤ 1}
  let f : ∀ b, A b ≃ₜ B b := fun b => match b with
    | true => k
    | false => e
  have hfwd : ∀ x (h1 : x ∈ D.core) (h2 : x ∈ D.band '' {p | |p.2.2| ≤ 1}),
      (k ⟨x, h1⟩ : Y) = e ⟨x, h2⟩ := by
    rintro _ h1 ⟨p, hp, rfl⟩
    rw [he p hp]
    exact h p (le_antisymm hp (D.band_mem_core_iff.1 h1)) h1
  have hbwd : ∀ y (h1 : y ∈ E.core) (h2 : y ∈ E.band '' {p | |p.2.2| ≤ 1}),
      (k.symm ⟨y, h1⟩ : X) = e.symm ⟨y, h2⟩ := by
    rintro _ h1 ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := M.surjective q
    have h0 : |p.2.2| = 1 := le_antisymm hq (E.band_mem_core_iff.1 h1)
    have hp : D.band p ∈ D.core := D.band_mem_core_iff.2 h0.ge
    exact (congrArg Subtype.val (k.symm_apply_eq.2 (Subtype.ext (h p h0 hp).symm :
        (⟨E.band (M p), h1⟩ : E.core) = k ⟨D.band p, hp⟩))).trans
      (congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext (he p hq).symm :
        (⟨E.band (M p), _⟩ : ↥(E.band '' {p | |p.2.2| ≤ 1})) = e ⟨D.band p, p, hq, rfl⟩))).symm
  obtain ⟨F, -⟩ := exists_homeomorph_of_closed_cover (A := A) (B := B)
    (Bool.forall_bool.2 ⟨D.isClosed_closedBand, D.isClosed_core⟩)
    (Bool.forall_bool.2 ⟨E.isClosed_closedBand, E.isClosed_core⟩)
    (fun x => (D.mem_core_or_mem_closedBand x).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    (fun y => (E.mem_core_or_mem_closedBand y).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) f
    (fun i j x hi hj => by
      cases i <;> cases j
      exacts [rfl, (hfwd x hj hi).symm, hfwd x hi hj, rfl])
    (fun i j y hi hj => by
      cases i <;> cases j
      exacts [rfl, (hbwd y hj hi).symm, hbwd y hi hj, rfl])
  exact ⟨F⟩

end DiscSystem

end LowDimensionalTopology

end
