/-
Euler characteristics of some realised complexes.
-/
import Canon.Lemmas.Topology.SpineModels.ConedSphere
import Canon.Lemmas.Topology.SpineModels.TruncatedDouble

/-!
# Euler characteristics of realised complexes

The coned sphere has Euler characteristic one, the sphere halfway to its apex two, and the dual of
the truncated double four.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels

/-- The alternating number of faces of a realised complex. -/
theorem euler_sum_realise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) (F : Finset (Finset ι)) (hF : ∀ a, a ∈ F ↔ a ∈ P.faces) :
    ∑ s ∈ (finite_faces_realise P).toFinset, (-1 : ℤ) ^ (s.card - 1) =
      ∑ a ∈ F, (-1 : ℤ) ^ (a.card - 1) := by
  classical
  rw [show (finite_faces_realise P).toFinset = F.image (Finset.image corner) from
    Finset.ext fun t => by simp [mem_faces_realise_iff, hF], Finset.sum_image fun a _ b _ h =>
      Finset.image_injective corner_injective h]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.card_image_of_injective _ corner_injective]

/-- The cone has Euler characteristic one. -/
theorem euler_sum_cone :
    ∑ s ∈ (finite_faces_realise cone).toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  rw [euler_sum_realise cone (Finset.univ.filter fun a => a.Nonempty ∧ ¬rimLabels ⊆ a) fun a => by
    simp [cone, fiveComplex]]
  decide +kernel

/-- The map that takes a point of the rim halfway to the apex. -/
def halfway : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + (∑ i, LinearMap.proj i).smulRight (corner 4))

/-- The map is injective. -/
theorem halfway_injective : Function.Injective halfway := fun y z h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp [halfway, corner, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  funext i
  fin_cases i <;> simp <;> linarith

/-- The sphere halfway between the rim and the apex. -/
def middle : SimplicialComplex ℝ (Fin 5 → ℝ) :=
  (realise rim).imageOfInjOn halfway halfway_injective.injOn

/-- The middle sphere is finite. -/
theorem finite_faces_middle : middle.faces.Finite :=
  SimplicialComplex.finite_faces_imageOfInjOn _ _ _ (finite_faces_realise _)

/-- The middle sphere has Euler characteristic two. -/
theorem euler_sum_middle :
    ∑ s ∈ finite_faces_middle.toFinset, (-1 : ℤ) ^ (s.card - 1) = 2 := by
  classical
  rw [show finite_faces_middle.toFinset =
      (finite_faces_realise rim).toFinset.image (Finset.image halfway) from
      Finset.ext fun t => by simp [middle, SimplicialComplex.mem_faces_imageOfInjOn],
    Finset.sum_image (Finset.image_injective halfway_injective).injOn]
  simp only [Finset.card_image_of_injective _ halfway_injective]
  rw [euler_sum_realise rim
    (Finset.univ.filter fun a => a.Nonempty ∧ a ⊆ rimLabels ∧ ¬rimLabels ⊆ a) fun a => by
      simp [rim, fiveComplex]]
  decide +kernel

/-- The middle sphere lies in the cone off the rim. -/
theorem space_middle_subset : middle.space ⊆ (realise cone).space \ (realise rim).space := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (SimplicialComplex.space_imageOfInjOn _ _ _).subset hx
  obtain ⟨hyc, hy4⟩ := mem_space_rim_iff.1 hy
  obtain ⟨h0, h1, j, hj, hyj⟩ := mem_space_cone_iff.1 hyc
  have hval : ∀ i, halfway y i = (1 / 2) * (y i + if i = 4 then 1 else 0) := fun i => by
    simp only [halfway, corner, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.proj_apply, h1, one_smul,
      Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  refine ⟨mem_space_cone_iff.2 ⟨fun i => ?_, ?_, j, hj, by simp [hval, hj, hyj]⟩, fun h => ?_⟩
  · rw [hval]
    have := h0 i
    split_ifs <;> linarith
  · simp only [hval, ← Finset.mul_sum, Finset.sum_add_distrib, h1]
    norm_num
  · have := (mem_space_rim_iff.1 h).2
    simp [hval, hy4] at this

namespace TruncatedDouble

/-- A simplex of the dual has at most three labels. -/
theorem card_le_of_mem_faces_dual {a : Finset (Fin 12 × Option (Fin 4))} (ha : a ∈ dual.faces) :
    a.card ≤ 3 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.univ) (fun v => rank v.1)
    (fun v _ => Finset.mem_univ _) ?_).trans_eq (Fintype.card_fin 3)
  rintro ⟨S, o⟩ hS ⟨T, o'⟩ hT h
  have hST := ha.2.1 _ hS _ hT
  obtain rfl := Option.isNone_iff_eq_none.1 (ha.2.2 _ hS)
  obtain rfl := Option.isNone_iff_eq_none.1 (ha.2.2 _ hT)
  simp only [compatible, Bool.or_eq_true] at hST
  rw [rank_injective_of_below S T hST h]

/-- The dual of the truncated double has Euler characteristic four. -/
theorem euler_sum_dual :
    ∑ s ∈ (finite_faces_realise dual).toFinset, (-1 : ℤ) ^ (s.card - 1) = 4 := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin 12))).filter fun a =>
    (a.card ≤ 3 ∧ a.Nonempty) ∧ ∀ S ∈ a, ∀ T ∈ a, below S T ∨ below T S
  have hinj : Function.Injective fun S : Fin 12 => (S, (none : Option (Fin 4))) :=
    fun S T h => congrArg Prod.fst h
  rw [euler_sum_realise dual (F.image (Finset.image fun S => (S, none))) fun a => ?_,
    Finset.sum_image fun a _ b _ h => Finset.image_injective hinj h,
    Finset.sum_congr rfl fun a _ => by rw [Finset.card_image_of_injective _ hinj]]
  · decide +kernel
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨-, ⟨-, hne⟩, hc⟩ := Finset.mem_filter.1 hb
      refine ⟨hne.image _, fun v hv w hw => ?_, fun v hv => ?_⟩
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hw
        simpa only [compatible, Bool.or_eq_true] using hc S hS T hT
      · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hv
        rfl
    · intro ha
      have hback : (a.image Prod.fst).image (fun S => (S, none)) = a := by
        rw [Finset.image_image]
        exact (Finset.image_congr (g := id) fun v hv => show (v.1, none) = v from Prod.ext rfl
          (Option.isNone_iff_eq_none.1 (ha.2.2 v hv)).symm).trans Finset.image_id
      refine ⟨a.image Prod.fst, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Finset.card_image_le.trans
        (card_le_of_mem_faces_dual ha), ha.1.image _⟩, fun S hS T hT => ?_⟩, hback⟩
      have h := ha.2.1 _ (hback ▸ Finset.mem_image_of_mem _ hS) _
        (hback ▸ Finset.mem_image_of_mem _ hT)
      simpa only [compatible, Bool.or_eq_true] using h

end TruncatedDouble

end SpineModels

end
