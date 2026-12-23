/-
Data for the monopole equations of an exact field.
-/
import Canon.Lemmas.EulerStructure.SegmentHomologous
import Canon.Lemmas.FloerAnalysis.SpinPairing.SmoothField
import Canon.Lemmas.MonopoleFloer.Levels.ExactPath
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Opposite.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing
import Canon.Lemmas.SeibergWitten.VortexSurface.FramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.EulerStructure.PunctureMove
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinClass

/-!
# Data of an exact field

An exact field has data for monopole Floer theory, for every spin-c structure: the perturbations are
the multiples of the field. While the field grows the data stay those of the spin-c structure.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isFieldPath`: data for an exact field.
* `SeibergWitten.HeegaardPlug.IsFieldPath.isOver_of_homologous`: homologous directions.
* `SeibergWitten.HeegaardPlug.exists_isOver`: data for a spin-c structure.
* `SeibergWitten.HeegaardPlug.IsGrowing.isOver`: growing fields.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Data exist** for every exact field. -/
theorem exists_isFieldPath (F : ExactField o) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) :
    ∃ P : DataPath Y, IsFieldPath P F ∧ P.direction = n := by
  obtain ⟨P, hP, hPn, hf⟩ := DataPath.exists_form_eq_smul F.isFrame
    (contMDiff_pi_space.2 (contMDiff_apply_frame F.isFrame F.isSmoothForm)) hn hn0
  exact ⟨P, ⟨hP, fun t x => (hf t x).trans (congrArg (t • ·) (funext fun k =>
    frameCurl_eq_of_extDeriv_apply F.isSmoothForm F.extDeriv_apply k x))⟩, hPn⟩

variable [ConnectedSpace Y]

/-- The opposite data of an exact field belong to the opposite orientation. -/
private theorem IsFieldPath.isOver_opposite {F : ExactField (-o)} {P : DataPath Y}
    (hP : IsFieldPath P F)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (P.opposite.datum 0).field) :
    (P.opposite.datum 0).IsOver o (.mk _ hu) (.refl (𝓡 3) Y ∞) := by
  have h1 : IsPositiveFrame (-o) (P.frame 0) := hP.frame_eq 0 ▸ F.isPositiveFrame
  refine (P.opposite.datum 0).isOver_refl (fun y => ?_) hu
  have h2 := (areOpposite_neg (P.frame 0) (P.datum 0).field (P.datum 0).perturbation).orientation
    (P.isLocalFrameOn 0) (P.opposite.isLocalFrameOn 0) (h1.orientation y)
  rwa [Manifold.Orientation.neg_neg] at h2

/-- Data of exact fields with homologous directions belong to the same spin-c structures. -/
theorem IsFieldPath.isOver_of_homologous {F : ExactField (-o)} {P P' : DataPath Y}
    (hP : IsFieldPath P' F) (h : SmoothEulerStructure.Homologous (𝓡 3) (P.opposite.datum 0).field
      (P'.opposite.datum 0).field) (hs : (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) :
    (P'.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
  obtain ⟨u, hu, rfl, h1⟩ := hs.exists_field
  obtain rfl : u = (P.opposite.datum 0).field := funext fun y => (h1 y).trans (congrArg
    (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L ((P.opposite.datum 0).field y))
      mfderiv_id)
  have h2 : Manifold.VectorFieldClass.mk _ hu = .mk _ (isRelativeVectorField_of_contMDiff
      (P'.opposite.datum 0).contMDiff_field (P'.opposite.datum 0).field_ne_zero) :=
    Quotient.sound h
  exact h2 ▸ hP.isOver_opposite _

/-- **Data exist** for every exact field and every spin-c structure, with a direction of length
one. -/
theorem exists_isOver (F : ExactField (-o)) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ P : DataPath Y, IsFieldPath P F ∧ (∀ y, P.direction y ⬝ᵥ P.direction y = 1) ∧
      (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep s
  obtain ⟨u, hu, hus, hut, -⟩ := FloerAnalysis.SpinPairing.exists_smooth_field_near F.isFrame hu₀
  have hd (y : Y) := dotProduct_direction_self F.isFrame u (hu.2.1 y)
  obtain ⟨P, hP, hn⟩ := exists_isFieldPath F (n := -direction F.isFrame u)
    (contMDiff_direction F.isFrame u hus hu.2.1).neg fun y h0 => by
      simpa [neg_eq_zero.1 h0] using hd y
  have hr (y : Y) : ∃ r : ℝ, 0 < r ∧ (P.opposite.datum 0).field y = r • u y := by
    refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 ((Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne'
      (sum_sq_coeff_ne_zero F.isFrame (hu.2.1 y)))), Eq.trans ?_ (congrArg (_ • ·)
        (F.isFrame.coeff_sum_eq u (mem_univ y)).symm)⟩
    show ∑ k, P.direction y k • -P.frame 0 k y = _
    simp [hn, hP.frame_eq, direction, mul_smul, ← Finset.smul_sum]
    rfl
  obtain ⟨v, hvP⟩ : ∃ v : (y : Y) → TangentSpace (𝓡 3) y, v = (P.opposite.datum 0).field := ⟨_, rfl⟩
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v :=
    hvP ▸ isRelativeVectorField_of_contMDiff (P.opposite.datum 0).contMDiff_field
      (P.opposite.datum 0).field_ne_zero
  have h1 : Manifold.VectorFieldClass.mk v hv = .mk u hu := by
    refine Quotient.sound fun x₀ => SmoothEulerStructure.homologous_of_homotopy_off_point hv hu x₀
      (F := fun t x => (1 - t) • v x + t • u x) (continuousOn_tangent_smul_add_smul
        (hv.1.comp continuous_snd).continuousOn (hu.1.comp continuous_snd).continuousOn
        (by fun_prop) (by fun_prop)) (fun t ht y _ h0 => ?_) (fun x _ => ⟨by simp, by simp⟩) x₀
    obtain ⟨r, hr, h2⟩ := hr y
    have h3 : (1 - t) * r + t ≠ 0 := ne_of_gt <| by
      obtain h | h := ht.1.eq_or_lt
      · simpa [← h]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hr.le) h
    refine hu.2.1 y ((smul_eq_zero.1 ?_).resolve_left h3)
    rw [add_smul, mul_smul, ← h2, ← hvP, h0]
  subst hvP
  have h2 := hP.isOver_opposite hv
  rw [h1.trans hut] at h2
  exact ⟨P, hP, fun y => by simpa [hn] using hd y, h2⟩

/-- **Growing fields**: the data stay those of the spin-c structure. -/
theorem IsGrowing.isOver {F : ℝ → ExactField (-o)} {m : ℝ → ℝ} (hF : IsGrowing F m)
    {P P' : DataPath Y} (hP : IsFieldPath P (F 0)) (hP' : IsFieldPath P' (F 1))
    (hd : P'.direction = P.direction) (hs : (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) :
    (P'.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) := by
  refine hP'.isOver_of_homologous ?_ hs
  show SmoothEulerStructure.Homologous (𝓡 3) (fun y => ∑ k, P.direction y k • -P.frame 0 k y)
    fun y => ∑ k, P'.direction y k • -P'.frame 0 k y
  rw [hd, hP.frame_eq, hP'.frame_eq]
  exact homologous_of_frame_path (F 0).isFrame
    (E := fun t i y => -(F t).frame i y)
    (fun t => FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (F t).isFrame)
    (fun i j => (hF.contMDiff_frame i j).continuous.neg.congr fun p =>
      (((F 0).isFrame.coeff j p.2).map_neg _).symm)
    P.contMDiff_direction.continuous P.direction_ne_zero

end SeibergWitten.HeegaardPlug
