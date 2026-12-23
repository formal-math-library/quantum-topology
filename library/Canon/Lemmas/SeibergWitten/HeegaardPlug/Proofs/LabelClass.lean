/-
The generators of a spin-c structure and the data of an exact field.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The generators of the spin-c structure of the data

The field of a plug belongs to the opposite orientation, so the two bodies of the diagram change
places. The class of the direction of the data is conjugate to the spin-c structure, and a generator
has one class if and only if it has the other one with the bodies exchanged.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasClasses.exists_isOpen_mem_spinGenerators`: a section
  off the lines of a generator shows that it is one of the spin-c structure.
* `SeibergWitten.HeegaardPlug.IsFieldPath.isGeneratorSpinClass`: the classes of the generators of
  the spin-c structure.
-/

open HeegaardFloer Manifold FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : Set (E.Surface × ℝ)} {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L}

/-- The classes of the direction of the data and the spin-c structure of the opposite data. -/
private theorem IsFieldPath.exists_forall_isGeneratorSpinClass_iff {G : ExactField (-o)}
    {Q : DataPath Y} (hQ : IsFieldPath Q G)
    (hs : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) :
    ∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun z => G.vector (Q.direction z) z,
      ∀ {g : ℕ} {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y} {z : Y} {x : Fin g → Y},
        IsGeneratorSpinClass H₁ H₂ α β z x (VectorFieldClass.mk _ hu) ↔
          IsGeneratorSpinClass H₂ H₁ β α z x s := by
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨u, hu, rfl, h1⟩ := hs.exists_field
  have h2 : (fun z => G.vector (Q.direction z) z) = fun z => -u z := funext fun z => by
    rw [show u z = (Q.opposite.datum 0).field z from (h1 z).trans (congrArg
      (fun L : TangentSpace (𝓡 3) z →L[ℝ] TangentSpace (𝓡 3) z => L ((Q.opposite.datum 0).field z))
        mfderiv_id)]
    show _ = -∑ k, Q.direction z k • -Q.frame 0 k z
    simp [hQ.frame_eq, ExactField.vector]
  have h3 {g : ℕ} {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y} {z : Y} {x : Fin g → Y} {t}
      (h : IsGeneratorSpinClass H₁ H₂ α β z x t) :
      IsGeneratorSpinClass H₂ H₁ β α z x (SmoothEulerStructure.conj t) :=
    h.conjugate (.refl _) (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have h4 : VectorFieldClass.mk _ hu.neg = SmoothEulerStructure.conj (VectorFieldClass.mk u hu) :=
    (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm
  rw [h2]
  exact ⟨hu.neg, fun h => SmoothEulerStructure.conj_conj_of_boundaryless
    (VectorFieldClass.mk u hu) ▸ h3 (h4 ▸ h),
    fun h => h4 ▸ h3 h⟩

/-- **The generators of a spin-c structure** from sections without zeros off their lines. -/
theorem PlugField.HasClasses.exists_isOpen_mem_spinGenerators
    (hF : F.HasClasses E.upperBody E.lowerBody) (hz : c.symm 0 = E.basepoint) (y : E.Generator) :
    ∃ V : Set Y, IsOpen V ∧ (∀ p ∈ points y.1, F.closedLine p ⊆ V) ∧ F.rims ⊆ V ∧
      ∀ (G : ExactField (-o)) (Q : DataPath Y), IsFieldPath Q G →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ (v : Y → Fin 3 → ℝ) (U : Set Y) σ,
          ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → {z | z ∉ V ∧ 1 ≤ ‖F.winding z‖} ⊆ U →
            IsSectionOn G.isFrame (fun z => G.vector (Q.direction z) z) v U σ →
              (∀ z ∈ U, ∃ k : ℝ, 0 < k ∧ G.vector (v z) z = k • F.vector (F.field z) z) →
                y ∈ E.spinGenerators s := by
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, hqy⟩ := y
  obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff q p).1 hqy
  have hqτ (k) := hq (τ k)
  obtain ⟨V, hV, hVx, hVr, h⟩ := hF.exists_isOpen (x := q ∘ τ) (τ := 1) hqτ hp
  refine ⟨V, hV, fun p hp => ?_, hVr, fun G Q hQ hs v U σ hv hU hσ hvF => ?_⟩
  · obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact hVx k
  obtain ⟨hu, h0⟩ := hQ.exists_forall_isGeneratorSpinClass_iff hs
  refine ⟨_, rfl, h0.1 ?_⟩
  rw [← hz]
  -- the field of the plug in the frame of `G`
  set v' : Y → Fin 3 → ℝ := fun y k => G.isFrame.coeff k y (F.vector (F.field y) y)
  have hv' (y : Y) : G.vector (v' y) y = F.vector (F.field y) y :=
    (G.isFrame.coeff_sum_eq (fun y => F.vector (F.field y) y) (mem_univ y)).symm
  have hF0 {y : Y} (h : F.vector (F.field y) y = 0) : F.field y = 0 :=
    (F.coord y).symm.map_eq_zero_iff.1 ((F.coord_symm_apply y _).trans h)
  have hU' : IsOpen (U ∩ {y | F.field y ≠ 0}) :=
    hσ.isOpen.inter (isOpen_ne_fun F.contMDiff.continuous continuous_const)
  obtain ⟨s', hs'⟩ := hσ.exists_of_ne (v' := v') hU' inter_subset_left hv.contMDiffOn
    (ContMDiff.contMDiffOn fun y => contMDiff_frame_coeff G.isFrame F.contMDiff_vector y)
    (fun y hy h2 => by
      obtain ⟨l, hl, h3⟩ := hvF y hy.1
      rw [h2, ← G.coord_symm_apply, map_zero, eq_comm, smul_eq_zero] at h3
      exact hy.2 (hF0 (h3.resolve_left hl.ne'))) fun y hy k hk h2 => by
      obtain ⟨l, hl, h3⟩ := hvF y hy.1
      have h4 : F.vector (F.field y) y = -k • G.vector (v y) y := by
        rw [← hv', h2, ← G.coord_symm_apply, map_smul, G.coord_symm_apply]
      have h5 : (1 + k * l) • F.vector (F.field y) y = 0 := by
        rw [add_smul, mul_smul, ← h3, one_smul, h4, neg_smul, neg_add_cancel]
      exact hy.2 (hF0 ((smul_eq_zero.1 h5).resolve_left (by positivity)))
  refine h G.isFrame hv' _ (ContMDiff.sum_section fun k _ =>
    (contMDiff_pi_space.1 Q.contMDiff_direction k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k)) hu.2.1 (U ∩ {y | F.field y ≠ 0}) s'
        (fun y hy => ⟨hU hy, fun h0 => hy.1 ?_⟩) hs'
  obtain ⟨i, rfl | rfl⟩ := F.eq_of_field_eq_zero y h0
  · obtain ⟨⟨k, hk⟩, -⟩ := F.mem_closedLine (τ := 1) hqτ hp i
    exact hVx k hk
  · obtain ⟨-, k, hk⟩ := F.mem_closedLine (τ := 1) hqτ hp i
    exact hVx k hk

/-- A generator of a spin-c structure has the class of the direction of the data, for some order of
its points. -/
theorem IsFieldPath.exists_isGeneratorSpinClass {G : ExactField (-o)} {Q : DataPath Y}
    (hQ : IsFieldPath Q G) (hs : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞))
    {y : E.Generator} (hy : y ∈ E.spinGenerators s) :
    ∃ (x : Fin (E.genus + 1 - 1) → E.Surface)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun z => G.vector (Q.direction z) z),
      SymmetricProductSpace.mk x = y.1 ∧
        IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
          (fun i => E.inclusion ∘ E.lower i) (E.inclusion E.basepoint) (E.inclusion ∘ x)
            (VectorFieldClass.mk _ hu) := by
  obtain ⟨x, hx, h⟩ := hy
  obtain ⟨hu, h0⟩ := hQ.exists_forall_isGeneratorSpinClass_iff hs
  exact ⟨x, hu, hx, h0.2 h⟩

/-- **The classes of the generators** of a spin-c structure, for any order of their points. -/
theorem IsFieldPath.isGeneratorSpinClass {G : ExactField (-o)} {Q : DataPath Y}
    (hQ : IsFieldPath Q G) (hs : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞))
    {y : E.Generator} (hy : y ∈ E.spinGenerators s) {u : (z : Y) → TangentSpace (𝓡 3) z}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hQu : u = fun z => G.vector (Q.direction z) z) (x : Fin (E.genus + 1 - 1) → E.Surface)
    (hx : SymmetricProductSpace.mk x = y.1) :
    IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
      (fun i => E.inclusion ∘ E.lower i) (E.inclusion E.basepoint) (E.inclusion ∘ x)
        (VectorFieldClass.mk u hu) := by
  subst hQu
  obtain ⟨x', _, hx', h⟩ := hQ.exists_isGeneratorSpinClass hs hy
  obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff x' x).1 (hx'.trans hx.symm)
  exact FloerAnalysis.SpinClass.isGeneratorSpinClass_comp_perm τ h

end SeibergWitten.HeegaardPlug
