/-
The pushes of the last handle modulo a normal subgroup.
-/
import Canon.Lemmas.StableMappingClass.Generation.Humphries
import Canon.Lemmas.StableMappingClass.Torelli.GenusStep
import Canon.Lemmas.StableMappingClass.Torelli.LevelVectors

/-!
# The pushes modulo a normal subgroup

In genus `m + 2`, modulo a normal subgroup `M` containing the Torelli group of genus `m + 1`, a
conjugate of the push by the first handles depends only on the image of the class `a` of the
handle below the moving one.  The pushes along such classes commute with the twist of the moving
handle.

## Main results

* `StableMappingClass.Torelli.StepData.pushVal_apply`
* `StableMappingClass.Torelli.StepData.conj_pushVal`
* `StableMappingClass.Torelli.StepData.commute_twistVal_pushVal`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer Homology form expo)
open StableMappingClass.Handles (ext firstHandles)
open StableMappingClass.Johnson (homAction)
open StableMappingClass.Unimodular (isometries topA topB lower inclVec)

variable {g n : ℕ}

variable (g) in
/-- The bounding pair maps of neighbouring handles and the twists about single handles. -/
def torelliSeeds : Set (wordStabilizer g) :=
  {x | (∃ i, ∃ h : i + 1 < g, x = bpMap i (i + 1) h) ∨ ∃ i, ∃ h : i < g, x = sepTwist i (i + 1) h}

/-- The twists of the handles and between neighbouring ones generate. -/
theorem closure_levelTwists (g : ℕ) : Subgroup.closure (levelTwists g) = ⊤ :=
  eq_top_iff.2 fun θ _ => Generation.mem_of_twists_mem
    (fun k => Subgroup.subset_closure (Or.inl ⟨k, k.2, Or.inl rfl⟩))
    (fun k => Subgroup.subset_closure (Or.inl ⟨k, k.2, Or.inr rfl⟩))
    (fun k hk => Subgroup.subset_closure (Or.inr ⟨k, hk, rfl⟩)) θ

/-- The defect of the pushes lies in a normal subgroup containing the seeds. -/
theorem pushDefect_mem {M : Subgroup (wordStabilizer g)} [hM : M.Normal]
    (h : torelliSeeds g ⊆ M) {s : ℕ} (hs : s + 1 < g) : pushDefect g s ∈ M := by
  have h' : defectMove g s * pushDefect g s * (defectMove g s)⁻¹ ∈ M := by
    rw [eq_inv_mul_of_mul_eq (bpMap_mul_conj_pushDefect hs)]
    exact M.mul_mem (M.inv_mem (h (Or.inl ⟨s, hs, rfl⟩))) (h (Or.inr ⟨s, hs.le, rfl⟩))
  rwa [Subgroup.Normal.mem_comm_iff hM, inv_mul_cancel_left] at h'

/-- The twist of the last handle commutes with the first handles. -/
theorem commute_levelA_wordExt (γ : wordStabilizer n) :
    Commute (levelA (n + 1) n) (wordExt n γ) := by
  have e := ext_window_levelA (r := n) (k := 1) (g := n + 1) le_rfl (show 0 < 1 by omega)
  simp only [Nat.add_zero] at e
  refine Subtype.ext (?_ : Commute (levelA (n + 1) n : MulAut (HandleFree (n + 1)))
    (wordExt n γ : MulAut (HandleFree (n + 1))))
  rw [← e, coe_wordExt, ← window_zero (Nat.le_succ n)]
  exact commute_ext_window _ _ (Or.inl (by omega)) _ _

variable {m : ℕ}

/-- What the step to genus `m + 2` knows of genus `m + 1`. -/
structure StepData (M : Subgroup (wordStabilizer (m + 2))) : Prop where
  seeds : torelliSeeds (m + 2) ⊆ M
  below : ∀ γ : wordStabilizer (m + 1), wordAction (m + 1) γ = 1 → wordExt (m + 1) γ ∈ M
  surj : ∀ C ∈ isometries (form (g := m + 1)), ∃ γ, wordAction (m + 1) γ = C
  stab : ∀ γ : wordStabilizer (m + 1), wordAction (m + 1) γ (topA m) = topA m →
    γ ∈ levelGroup (wordAction (m + 1)).ker

variable (M : Subgroup (wordStabilizer (m + 2))) [M.Normal]

/-- A class of genus `m + 1` in the orbit of the class `a` of the last handle. -/
def InOrbit (x : Homology (m + 1)) : Prop := ∃ γ, wordAction (m + 1) γ (topA m) = x

/-- The first handles in the quotient by `M`. -/
def lowHom : wordStabilizer (m + 1) →* wordStabilizer (m + 2) ⧸ M :=
  (QuotientGroup.mk' M).comp (wordExt (m + 1))

/-- The twist of the moving handle in the quotient by `M`. -/
def twistVal : wordStabilizer (m + 2) ⧸ M := QuotientGroup.mk (levelA (m + 2) (m + 1))

open Classical in
/-- The push along a class of genus `m + 1`: the conjugate of the push by any element carrying
`topA m` to it. -/
def pushVal (x : Homology (m + 1)) : wordStabilizer (m + 2) ⧸ M :=
  if h : InOrbit x then
    lowHom M h.choose * QuotientGroup.mk (push (m + 2) m) * (lowHom M h.choose)⁻¹
  else 1

variable {M}

/-- The twist of the moving handle commutes with the first handles. -/
theorem commute_twistVal_lowHom (γ : wordStabilizer (m + 1)) :
    Commute (twistVal M) (lowHom M γ) :=
  (commute_levelA_wordExt γ).map (QuotientGroup.mk' M)

namespace StepData

variable (D : StepData M)
include D

/-- Elements trivial on exponents vanish in the quotient. -/
theorem lowHom_eq_one {γ : wordStabilizer (m + 1)} (h : wordAction (m + 1) γ = 1) :
    lowHom M γ = 1 :=
  (QuotientGroup.eq_one_iff _).2 (D.below γ h)

/-- The stabiliser of `topA m` commutes with the push modulo `M`. -/
theorem commute_push {γ : wordStabilizer (m + 1)}
    (h : wordAction (m + 1) γ (topA m) = topA m) :
    Commute (lowHom M γ) (QuotientGroup.mk (push (m + 2) m)) := by
  set P : wordStabilizer (m + 2) ⧸ M := QuotientGroup.mk (push (m + 2) m)
  set C := (Subgroup.centralizer {P}).comap (lowHom M)
  have hC : ∀ δ, δ ∈ C ↔ Commute (lowHom M δ) P := fun δ => by
    simp only [C, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
    rfl
  suffices hle : levelGroup (wordAction (m + 1)).ker ≤ C from (hC γ).1 (hle (D.stab γ h))
  have hm : m + 1 < m + 2 := by omega
  refine sup_le (sup_le ?_ ((Subgroup.closure_le _).2 ?_)) fun δ hδ => (hC δ).2 ?_
  · rintro _ ⟨δ, rfl⟩
    refine (hC _).2 (Commute.map (Subtype.ext ?_ : Commute _ _) (QuotientGroup.mk' M))
    simp only [Subgroup.coe_mul, coe_wordExt]
    rw [Handles.ext_ext]
    exact (commute_push_ext_firstHandles hm (Nat.le_refl m) _).eq.symm
  · rintro _ (rfl | ⟨k, rfl, rfl⟩)
    · refine (hC _).2 (Commute.map ?_ (QuotientGroup.mk' M))
      rw [← (levelTwist_eq_wordExt (Nat.lt_succ_self m)).1]
      exact (commute_push_levelA hm).symm
    · refine (hC _).2 (Commute.map ?_ (QuotientGroup.mk' M))
      have e : wordExt (k + 1 + 1) (push (k + 1 + 1) k) = push (k + 1 + 2) k := by
        have e := ext_window_push (r := 0) (k := k + 1 + 1) (g := k + 1 + 2) (by omega)
          (show k + 1 < k + 1 + 1 by omega)
        simp only [window_zero (Nat.le_succ (k + 1 + 1)), Nat.zero_add] at e
        exact Subtype.ext e
      rw [e]
      exact (commute_push_push (g := k + 1 + 2) (r := k) (by omega)).symm
  · rw [D.lowHom_eq_one (MonoidHom.mem_ker.1 hδ)]
    exact Commute.one_left _

/-- The push along the image of `topA m` is the conjugate. -/
theorem pushVal_apply (γ : wordStabilizer (m + 1)) :
    pushVal M (wordAction (m + 1) γ (topA m)) =
      lowHom M γ * QuotientGroup.mk (push (m + 2) m) * (lowHom M γ)⁻¹ := by
  have h : InOrbit (wordAction (m + 1) γ (topA m)) := ⟨γ, rfl⟩
  rw [pushVal, dif_pos h]
  have hc := D.commute_push (γ := γ⁻¹ * h.choose) (by
    rw [map_mul, map_inv, LinearEquiv.mul_apply, h.choose_spec]
    exact (wordAction (m + 1) γ).symm_apply_apply _)
  rw [map_mul, map_inv] at hc
  have e := congrArg (fun q => lowHom M γ * q * (lowHom M h.choose)⁻¹) hc.eq
  simpa [mul_assoc] using e

/-- The first handles permute the pushes as they move the classes. -/
theorem conj_pushVal (γ : wordStabilizer (m + 1)) {x : Homology (m + 1)} (hx : InOrbit x) :
    lowHom M γ * pushVal M x * (lowHom M γ)⁻¹ = pushVal M (wordAction (m + 1) γ x) ∧
      InOrbit (wordAction (m + 1) γ x) := by
  obtain ⟨δ, rfl⟩ := hx
  have e : wordAction (m + 1) γ (wordAction (m + 1) δ (topA m)) =
      wordAction (m + 1) (γ * δ) (topA m) := by rw [map_mul]; rfl
  rw [e, D.pushVal_apply, D.pushVal_apply, map_mul]
  exact ⟨by simp [mul_assoc], ⟨γ * δ, rfl⟩⟩

/-- The twist of the moving handle commutes with every push. -/
theorem commute_twistVal_pushVal {x : Homology (m + 1)} (hx : InOrbit x) :
    Commute (twistVal M) (pushVal M x) := by
  obtain ⟨γ, rfl⟩ := hx
  rw [D.pushVal_apply]
  exact ((commute_twistVal_lowHom γ).mul_right
    ((commute_push_levelA_succ (show m + 1 < m + 2 by omega)).symm.map
      (QuotientGroup.mk' M))).mul_right (commute_twistVal_lowHom γ).inv_right

end StepData

end StableMappingClass.Torelli
