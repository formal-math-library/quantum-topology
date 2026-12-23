import Canon.Lemmas.Port.Topology.PolarDisc

/-!
# Discs of null-homotopic loops

The radial retraction of the plane to the unit disc turns a null-homotopy of a loop of a subset
into a disc in the subset, and back.

## Main results

* `Port.Chartwise.exists_disc_of_nullhomotopic`
* `Port.Chartwise.nullhomotopic_of_disc`
-/

noncomputable section

open Set Metric Function Topology

namespace Port.Chartwise

variable {N : Type*} [TopologicalSpace N] {S : Set N}

/-- The radial retraction of the plane to the unit disc. -/
def discRetraction (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

theorem continuous_discRetraction : Continuous discRetraction :=
  ((continuous_const.max continuous_norm).inv₀
    fun _ => (lt_max_of_lt_left one_pos).ne').smul continuous_id

theorem discRetraction_mem (z : ℂ) : discRetraction z ∈ closedBall (0 : ℂ) 1 := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [mem_closedBall_zero_iff, discRetraction, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
    inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right _ _

theorem discRetraction_of_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : discRetraction z = z := by
  rw [discRetraction, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul]

/-- The loop round the rim of a disc in `S` is null-homotopic in `S`. -/
theorem nullhomotopic_of_disc {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfS : MapsTo f (closedBall 0 1) S) (γ : C(Circle, S)) (he : ∀ z : Circle, (γ z : N) = f z) :
    γ.Nullhomotopic := by
  let F : C(ℂ, S) := ⟨fun z => ⟨f (discRetraction z), hfS (discRetraction_mem z)⟩,
    (hf.comp_continuous continuous_discRetraction discRetraction_mem).subtype_mk _⟩
  let ι : C(Circle, ℂ) := ⟨(↑), continuous_subtype_val⟩
  have hγ : γ = F.comp ι := ContinuousMap.ext fun z => Subtype.ext ((he z).trans
    (congrArg f (discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)).symm))
  rw [hγ]
  exact ((id_nullhomotopic ℂ).comp_right F).comp_left ι

/-- A null-homotopic loop of `S` bounds a disc in `S`. -/
theorem exists_disc_of_nullhomotopic (γ : C(Circle, S)) (hγ : γ.Nullhomotopic) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) S ∧
      ∀ z : Circle, f z = γ z := by
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hγ
  set L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z, L (discRetraction z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_closedBall_zero_iff, L.norm_map]
    exact mem_closedBall_zero_iff.1 (discRetraction_mem z)
  refine ⟨fun z => (F ⟨_, hL z⟩ : S), ?_, fun z _ => (F _).2, fun z => ?_⟩
  · exact (continuous_subtype_val.comp (F.continuous.comp
      ((L.continuous.comp continuous_discRetraction).subtype_mk hL))).continuousOn
  · have h1 : discRetraction (z : ℂ) = z :=
      discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
    have h2 := hF z (h1 ▸ hL z)
    simp only [h1]
    exact congrArg Subtype.val h2

end Port.Chartwise

end
