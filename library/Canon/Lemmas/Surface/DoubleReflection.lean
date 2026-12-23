import Canon.Lemmas.Surface.DoubleModel

/-!
# The double of a region as a space with a reflection

Suppose that the points of a region `R` and of its smooth sides form a set `Y` of the surface in
which small neighbourhoods meet `R` in connected sets.  If `Y` is one half of a space `Z` with a
reflection, and its sides are the points where the halves meet, then `Z` is the double of `R`.

## Main results

* `Surface.TrackDouble.doubleHomeomorphOfReflection`: that homeomorphism.
-/

open Filter Set Topology

universe u

noncomputable section

namespace Surface.TrackDouble

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {τ R Y : Set S}
  (hconn : ∀ x ∈ Y, ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R))
  (hfoot : ∀ p : CutPoint τ R, p.1.1 ∈ Y)
  (hside : ∀ x : Y, ∃ v, StartsIn ((x : S), v) R ∧
    ((x : S) ∈ R ∨ (x : S) ∈ τ ∧ IsTransverse τ (x : S) v))
  {Z : Type*} [TopologicalSpace Z] {h : Z → ℝ} (hh : Continuous h) (ρ : Z ≃ₜ Z)
  (hρ : ∀ z, ρ (ρ z) = z) (hfix : ∀ z, h z = 0 → ρ z = z) (hneg : ∀ z, h z < 0 ↔ 0 < h (ρ z))
  (e : Y ≃ₜ {z // 0 ≤ h z}) (he : ∀ x : Y, (x : S) ∈ τ ↔ h (e x).1 = 0)

include hneg in
/-- A point off the half is reflected into it. -/
theorem reflection_nonneg {z : Z} (hz : ¬ 0 ≤ h z) : 0 ≤ h (ρ z) := ((hneg z).1 (not_le.1 hz)).le

/-- A point of a space with a reflection, folded onto one half. -/
def foldHalf (z : Z) : {z // 0 ≤ h z} :=
  if hz : 0 ≤ h z then ⟨z, hz⟩ else ⟨ρ z, reflection_nonneg ρ hneg hz⟩

include hh hfix in
/-- Folding onto the half is continuous. -/
theorem continuous_foldHalf : Continuous (foldHalf ρ hneg) := by
  refine continuous_induced_rng.2 ?_
  have : Subtype.val ∘ foldHalf ρ hneg = fun z => if 0 ≤ h z then z else ρ z := funext fun z => by
    by_cases hz : 0 ≤ h z <;> simp [foldHalf, hz]
  rw [this]
  exact continuous_if_le continuous_const hh continuous_id.continuousOn ρ.continuous.continuousOn
    fun z hz => (hfix z hz.symm).symm

include hρ hfix in
/-- A point of the half and its mirror image are folded to the point. -/
theorem foldHalf_eq (b : Bool) (w : {z // 0 ≤ h z}) :
    foldHalf ρ hneg (bif b then ρ w.1 else w.1) = w := by
  refine Subtype.ext ?_
  cases b
  · simp [foldHalf, w.2]
  · by_cases hz : 0 ≤ h (ρ w.1)
    · have h0 : h w.1 = 0 := le_antisymm (not_lt.1 fun hlt =>
        hz.not_gt ((hneg _).2 (by rwa [hρ]))) w.2
      simp [foldHalf, hfix _ h0, w.2]
    · simp [foldHalf, hz, hρ]

/-- A space with a reflection, one half of which is a region with its smooth sides, is the double
of the region. -/
def doubleHomeomorphOfReflection : Double τ R ≃ₜ Z where
  toFun := Quot.lift (fun p =>
      bif p.2 then ρ (e ⟨p.1.1.1, hfoot p.1⟩) else e ⟨p.1.1.1, hfoot p.1⟩) (by
    rintro ⟨p, a⟩ ⟨q, b⟩ ⟨⟨hpq, -⟩, hab⟩
    dsimp only at hab ⊢
    have hY : (⟨p.1.1, hfoot p⟩ : Y) = ⟨q.1.1, hfoot q⟩ := Subtype.ext hpq
    rw [← hY]
    rcases hab with rfl | hτ
    · rfl
    · have hz := hfix _ ((he ⟨p.1.1, hfoot p⟩).1 hτ)
      cases a <;> cases b <;> simp [hz])
  invFun z := if 0 ≤ h z then Quot.mk _ (pointOver hside (e.symm (foldHalf ρ hneg z)), false)
    else Quot.mk _ (pointOver hside (e.symm (foldHalf ρ hneg z)), true)
  left_inv := by
    rintro ⟨p, b⟩
    have hfold := foldHalf_eq ρ hρ hfix hneg b (e ⟨p.1.1, hfoot p⟩)
    show (if 0 ≤ h (bif b then ρ (e ⟨p.1.1, hfoot p⟩) else e ⟨p.1.1, hfoot p⟩) then
        Quot.mk _ (pointOver hside (e.symm (foldHalf ρ hneg
          (bif b then ρ (e ⟨p.1.1, hfoot p⟩) else e ⟨p.1.1, hfoot p⟩))), false)
      else Quot.mk _ (pointOver hside (e.symm (foldHalf ρ hneg
          (bif b then ρ (e ⟨p.1.1, hfoot p⟩) else e ⟨p.1.1, hfoot p⟩))), true)) = Quot.mk _ (p, b)
    rw [hfold, e.symm_apply_apply]
    have hsame : SameSide (pointOver hside ⟨p.1.1, hfoot p⟩) p :=
      sameSide_of_foot_eq hconn hfoot _ _ rfl
    split_ifs with hz <;> refine Quot.sound ⟨hsame, ?_⟩ <;> cases b
    · exact Or.inl rfl
    · refine Or.inr ((he ⟨p.1.1, hfoot p⟩).2 (le_antisymm (not_lt.1 fun hlt => ?_) (e _).2))
      exact (show 0 ≤ h (ρ (e ⟨p.1.1, hfoot p⟩)) from hz).not_gt ((hneg _).2 (by rwa [hρ]))
    · exact (hz (e _).2).elim
    · exact Or.inl rfl
  right_inv z := by
    by_cases hz : 0 ≤ h z
    · simp only [if_pos hz]
      show (e (e.symm (foldHalf ρ hneg z))).1 = z
      rw [e.apply_symm_apply]; simp [foldHalf, hz]
    · simp only [if_neg hz]
      show ρ (e (e.symm (foldHalf ρ hneg z))).1 = z
      rw [e.apply_symm_apply]; simp [foldHalf, hz, hρ]
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => ?_)
    have hc : Continuous fun p : CutPoint τ R => (e ⟨p.1.1, hfoot p⟩).1 :=
      continuous_subtype_val.comp
        (e.continuous.comp ((continuous_foot_of_model hconn hfoot).subtype_mk _))
    cases b
    · exact hc
    · exact ρ.continuous.comp hc
  continuous_invFun := by
    have hc (b : Bool) : Continuous fun z : Z =>
        (Quot.mk _ (pointOver hside (e.symm (foldHalf ρ hneg z)), b) : Double τ R) :=
      continuous_quot_mk.comp (((continuous_pointOver hconn hside).comp
        (e.symm.continuous.comp (continuous_foldHalf hh ρ hfix hneg))).prodMk continuous_const)
    refine continuous_if_le continuous_const hh (hc false).continuousOn (hc true).continuousOn
      fun z hz => Quot.sound ⟨sameSide_of_foot_eq hconn hfoot _ _ rfl, Or.inr ?_⟩
    refine (he _).2 ?_
    rw [e.apply_symm_apply]
    simp [foldHalf, ← hz]

end Surface.TrackDouble
