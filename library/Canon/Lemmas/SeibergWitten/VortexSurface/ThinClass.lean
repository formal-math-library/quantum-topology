/-
Changes in thin tubes do not change the spin-c structure.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FramePath
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.VortexSurface.FramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# The spin-c structure after a change in thin tubes

A contact form and its metric can be changed in thin tubes around closed orbits. The field of a
spin-c structure moves with the frames, so its class stays the same.

## Main results

* `SeibergWitten.VortexSurface.homologous_of_frame_path`: fields with the same components in a path
  of frames.
* `SeibergWitten.VortexSurface.IsReebPath.eventually_isOver`: changes in thin tubes.
-/

open EmbeddedContact.Flat Filter Manifold FurtherProofs.MonopoleKnot Set SmoothEulerStructure
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Thin changes** do not change the spin-c structure. -/
theorem IsReebPath.eventually_isOver {ι : Type} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → Y}
    {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {k g : Y → ℍ[ℝ]} (hk : IsUnitHomotopic k) (hg : IsUnitHomotopic g)
    (hkΨ : ∀ i t, turnedFrame k (P.frame 0) 0 (Ψ i (t, 0)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      turnedFrame k (P.frame 0) 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      turnedFrame k (P.frame 0) 2 (Ψ i (t, 0)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) (C : ℝ) (hP : IsReebPath P o α v)
    (hPt : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (P' : DataPath Y) (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
        (v' : Y → Fin 3 → ℝ), IsReebPath P' o α' v' → IsThinChange Ψ k g C δ P P' α α' v v' →
          (P'.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) := by
  borelize Y
  have hu {g : Y → ℍ[ℝ]} (hg : IsUnitHomotopic g) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ ∀ y, ‖g y‖ = 1 := by
    obtain ⟨K, hK, hK1, -, hg⟩ := hg
    exact ⟨(hK.comp (contMDiff_const.prodMk contMDiff_id)).congr fun y => (hg y).symm,
      fun y => by rw [← hg, hK1]⟩
  obtain ⟨hk, hk1⟩ := hu hk
  obtain ⟨hg, hg1⟩ := hu hg
  obtain ⟨he, hR, -⟩ := isReebFrame_turnedFrame hP.isReebFrame hk hk1
  obtain ⟨K, hE⟩ := exists_forall_eventually_exists_path hR hT hΨ hd hkΨ P.contMDiff_direction
    P.direction_ne_zero C
  filter_upwards [hE 1 one_pos] with δ hδ P' α' v' hP' hc
  obtain ⟨E, hE, -, -, ⟨hE0, -⟩, ⟨hE1, -⟩, hEs, -⟩ :=
    hδ (P'.frame 0) (P'.isLocalFrameOn 0) α' v' hP'.isReebFrame hc.isFrameChange
  have h1 := homologous_of_frame_path he hE (fun i j => (hEs i j).continuous)
    P'.contMDiff_direction.continuous P'.direction_ne_zero
  rw [hE0, hE1] at h1
  have hn (q : ℍ[ℝ]) (hq : ‖q‖ = 1) : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  let q (y : Y) : ℍ[ℝ] := k y * g y * star (k y)
  have hq : Continuous q := (hk.continuous.mul hg.continuous).mul hk.continuous.star
  have hq1 (y : Y) : Quaternion.normSq (q y) = 1 := by
    simp only [q, map_mul, Quaternion.normSq_star, hn _ (hk1 y), hn _ (hg1 y), mul_one]
  have h2 (y : Y) : ∑ j, P'.direction y j • turnedFrame k (P.frame 0) j y =
      ∑ i, conjVec (q y) (P.direction y) i • P.frame 0 i y := by
    have h2 (r : ℍ[ℝ]) (w : Fin 3 → ℝ) (i : Fin 3) : imVec (r * imQ w * star r) i =
        ∑ j, w j * imVec (r * imQ (Pi.single j 1) * star r) i := by
      fin_cases i <;> simp [imVec, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    have h3 : conjVec (q y) (P.direction y) = imVec (k y * imQ (P'.direction y) * star (k y)) := by
      rw [hc.imQ_direction, conjVec]
      simp only [q, star_mul, star_star, mul_assoc]
    simp only [turnedFrame, Finset.smul_sum, smul_smul, h3]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [h2, Finset.sum_smul]
  have h3 (y : Y) : imQ (direction (P.isLocalFrameOn 0)
      (fun y => ∑ j, P'.direction y j • turnedFrame k (P.frame 0) j y) y) =
        star (q y) * imQ (direction (P.isLocalFrameOn 0) (P.datum 0).field y) * q y := by
    have h3 (i : Fin 3) : (P.isLocalFrameOn 0).coeff i y
        (∑ j, P'.direction y j • turnedFrame k (P.frame 0) j y) =
          conjVec (q y) (P.direction y) i :=
      (congrArg _ (h2 y)).trans ((P.isLocalFrameOn 0).coeff_sum_smul (mem_univ y) _ i)
    have h4 := conjVec_dotProduct_conjVec (q y) (P.direction y) (P.direction y)
    rw [hq1, one_pow, one_mul] at h4
    simp only [dotProduct, ← sq] at h4
    have h5 := P.direction_datum 0 y
    refine Eq.trans ?_ (congrArg (fun w => star (q y) * imQ w * q y) h5).symm
    simp only [direction, h3, h4]
    rw [imQ_smul, imQ_smul, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (imQ_conjVec (q y) (P.direction y))
  have hF : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y,
      ∑ j, P'.direction y j • turnedFrame k (P.frame 0) j y⟩ : TangentBundle (𝓡 3) Y) :=
    .sum_section fun j _ => (contMDiff_pi_space.1 P'.contMDiff_direction j).smul_section
      (contMDiffOn_univ.1 (he.contMDiffOn j))
  have hF0 (y : Y) : ∑ j, P'.direction y j • turnedFrame k (P.frame 0) j y ≠ 0 := fun h =>
    P'.direction_ne_zero y (funext
      (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h))
  have h4 := homologous_of_conjugation (P.isLocalFrameOn 0) (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero hF hF0 hq hq1 h3
  obtain ⟨u, hu, rfl, hPu⟩ := hPt.exists_field
  obtain rfl : u = (P.datum 0).field := funext fun y => (hPu y).trans (congrArg
    (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L ((P.datum 0).field y)) mfderiv_id)
  have h5 := isRelativeVectorField_of_contMDiff (P'.datum 0).contMDiff_field
    (P'.datum 0).field_ne_zero
  have h6 := isRelativeVectorField_of_contMDiff hF hF0
  have h7 : Manifold.VectorFieldClass.mk _ h6 = Manifold.VectorFieldClass.mk _ hu :=
    Quotient.sound h4
  have h8 : Manifold.VectorFieldClass.mk _ h6 = Manifold.VectorFieldClass.mk _ h5 :=
    Quotient.sound h1
  rw [← h7, h8]
  exact (P'.datum 0).isOver_refl hP'.isReebFrame.orientation h5

end SeibergWitten.VortexSurface
