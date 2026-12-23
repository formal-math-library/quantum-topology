import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Supplements.CobordismAction.PictureProduct

/-!
# Pictures with straight paths

The paths of matrices of a picture begin with the derivative of its map.  So a picture whose paths
are straight is determined by its map, and a tuple of framed bordisms with such pictures by the
bordisms and the maps.

## Main results

* `Supplements.IsPicture.path_zero_eq`: the paths of pictures with the same map begin alike.
* `Supplements.PictureTuple.ext_of_isStraight`: tuples with the same maps and straight paths
  are equal.
-/

open scoped ContDiff Matrix Topology
open Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {r l m : ℕ} {k k' : Fin 3 → ℕ} {J : Cell} {θ θ' : Fin (l + 1) →o Fin (J.dim + 1)}
  {σ : FramedFamily r k l} {I' : ∀ i : Fin 3, IntSimplex (k' i) l} {P P' : Set (PicturePoint l)}

/-- The paths are straight lines to the identity. -/
def IsStraight (P : Set (PicturePoint l)) : Prop :=
  ∀ z ∈ P, ∀ t : unitInterval, z.2.2 t = (1 - (t : ℝ)) • z.2.2 0 + (t : ℝ) • 1

/-- The paths of pictures with the same map begin with the same matrix. -/
theorem IsPicture.path_zero_eq (h : IsPicture J θ σ.I σ.graphInf P)
    (h' : IsPicture J θ' σ.I σ.graphInf P')
    (hP : ∀ x q, (∃ A, (x, (q, A)) ∈ P) ↔ ∃ A, (x, (q, A)) ∈ P') {x : TotalInf 3 l}
    {u u' : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)} (hz : (x, u) ∈ P)
    (hz' : (x, u') ∈ P') : u.2 0 = u'.2 0 := by
  obtain ⟨y, hy, rfl⟩ : x ∈ Total.toInf '' σ.M := by
    rw [← σ.image_graphInf]
    exact h.support _ hz
  obtain ⟨ψ, hψ, hloc, hd⟩ := h.exists_extension hz
  obtain ⟨ψ', hψ', hloc', hd'⟩ := h'.exists_extension hz'
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion y hy
  have hs := hψ.self_of_nhds.differentiableAt (by simp)
  have hs' := hψ'.self_of_nhds.differentiableAt (by simp)
  have key : ∀ v : verticalSpace σ.M y,
      fderiv ℝ ψ y.toAmbient (v.1.1, v.1.2, 0) = fderiv ℝ ψ' y.toAmbient (v.1.1, v.1.2, 0) := by
    intro v
    have hl := hloc.and hloc'
    rw [Total.isInducing_toAmbient.nhds_eq_comap, Filter.eventually_comap] at hl
    obtain ⟨V, hV, hVU⟩ := Filter.eventually_iff_exists_mem.1 hl
    have h₀ := fderiv_apply_eq_zero_of_mem_tangentSpace hF ⟨y, hy, rfl⟩ (hs.sub hs') hV ?_ v.2
    · rw [fderiv_sub hs hs'] at h₀
      exact sub_eq_zero.1 h₀
    · rintro _ ⟨⟨w, hw, rfl⟩, hwV⟩
      obtain ⟨h₁, h₂⟩ := hVU _ hwV w rfl
      obtain ⟨A, hA⟩ := h₁ hw
      obtain ⟨A', hA'⟩ := h₂ hw
      obtain ⟨B, hB⟩ := (hP _ _).1 ⟨A, (hA _).2 rfl⟩
      exact sub_eq_zero.2 (congrArg Prod.fst ((hA' _).1 hB))
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v, hv⟩ := IsPictureRelation.exists_framedValue_eq (σ := σ) ⟨y, hy⟩ (Pi.single i 1)
  rw [← hv, ← hd hy v, ← hd' hy v, key v]

/-- Pictures with the same map and straight paths are equal. -/
theorem IsPicture.eq_of_isStraight (h : IsPicture J θ σ.I σ.graphInf P)
    (h' : IsPicture J θ' σ.I σ.graphInf P')
    (hP : ∀ x q, (∃ A, (x, (q, A)) ∈ P) ↔ ∃ A, (x, (q, A)) ∈ P') (hs : IsStraight P)
    (hs' : IsStraight P') : P = P' := by
  have key : ∀ x q A A', (x, (q, A)) ∈ P → (x, (q, A')) ∈ P' → A = A' := fun x q A A' hz hz' =>
    ContinuousMap.ext fun t => by
      rw [hs _ hz t, hs' _ hz' t, h.path_zero_eq h' hP hz hz']
  ext ⟨x, q, A⟩
  constructor
  · intro hz
    obtain ⟨A', hA'⟩ := (hP x q).1 ⟨A, hz⟩
    rwa [key x q A A' hz hA']
  · intro hz
    obtain ⟨A', hA'⟩ := (hP x q).2 ⟨A, hz⟩
    rwa [← key x q A' A hA' hz]

/-- **Tuples with straight pictures** are determined by their bordisms and maps. -/
theorem PictureTuple.ext_of_isStraight {q q' : PictureTuple J m k l} (h₁ : q.1.1 = q'.1.1)
    (h₂ : q.1.2.1 = q'.1.2.1)
    (h₃ : ∀ β x y, (∃ A, (x, (y, A)) ∈ q.1.2.2 β) ↔ ∃ A, (x, (y, A)) ∈ q'.1.2.2 β)
    (hs : ∀ β, IsStraight (q.1.2.2 β)) (hs' : ∀ β, IsStraight (q'.1.2.2 β)) : q = q' := by
  refine PictureTuple.ext h₁ h₂ (funext fun β => ?_)
  obtain ⟨⟨r, h⟩, -⟩ := q.1.2.1.2
  obtain ⟨σ, hI, hG⟩ := h β
  have h₄ := q.2 β
  have h₅ := q'.2 β
  rw [← h₂, ← hI, ← hG] at h₅
  rw [← hI, ← hG] at h₄
  exact h₄.eq_of_isStraight h₅ (h₃ β) (hs β) (hs' β)

end Supplements
