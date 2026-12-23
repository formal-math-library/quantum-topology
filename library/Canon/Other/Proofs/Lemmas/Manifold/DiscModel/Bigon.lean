import Canon.Other.Proofs.Lemmas.Analysis.DiscThreePoints
import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Chart
import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.ComplexMaps
import Canon.Other.Proofs.Skein.Stated.Bigon

/-!
# Discs with two marked points are bigons

A marked surface homeomorphic to the disc with two marked points on its boundary is, away from
the marked points, diffeomorphic to the bigon by an orientation preserving map that extends to a
homeomorphism of the surfaces.

## Main results

* `Canon.MarkedSurface.exists_bigon_model`
-/

noncomputable section

open Set Metric Function Complex
open scoped Manifold ContDiff

namespace Canon

open SmoothDisc

/-- The disc marked at the top and the east point is diffeomorphic, away from the marked points,
to the disc marked at any two points of the circle. -/
theorem SmoothDisc.exists_pair_diffeomorph {p q : SmoothDisc} (hp : ‖p.val‖ = 1)
    (hq : ‖q.val‖ = 1) (hne : p ≠ q) {P Q : Finset SmoothDisc}
    (hP : ∀ z, z ∈ P ↔ planeToComplex z.val = I ∨ planeToComplex z.val = 1)
    (hQ : ∀ z, z ∈ Q ↔ z = p ∨ z = q) :
    ∃ (h : SmoothDisc ≃ₜ SmoothDisc)
      (d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (discSurface P).punctured (discSurface Q).punctured
        (⊤ : ℕ∞)),
      (∀ z, h z ∈ Q ↔ z ∈ P) ∧ (∀ z, (d z).1 = h z.1) ∧
      IsOrientationPreserving (discSurface P).puncturedOrientation
        (discSurface Q).puncturedOrientation d := by
  set a := planeToComplex p.val
  set b := planeToComplex q.val
  have ha : ‖a‖ = 1 := (norm_planeToComplex _).trans hp
  have hb : ‖b‖ = 1 := (norm_planeToComplex _).trans hq
  have hab : b ≠ a := fun h => hne (val_injective (planeToComplex.injective h.symm))
  obtain ⟨M, hbij, -, -, -, hM1, hMI, hd⟩ :=
    exists_discAutomorphism ha (x₀ := circleToLine a b - 1) (x₁ := circleToLine a b) (by linarith)
  rw [lineToCircle_circleToLine ha hb hab] at hM1
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine (exists_punctured_diffeomorph hbij
    (fun z hz => (hd z hz).1.continuousAt.continuousWithinAt) (fun z => ?_) fun z _ => ?_).imp
      fun h ⟨d, _, hd⟩ => ⟨d, hd⟩
  · rw [hQ, hP, ← val_injective.eq_iff, ← val_injective.eq_iff, ← planeToComplex.injective.eq_iff,
      ← planeToComplex.injective.eq_iff (b := q.val), planeToComplex_val_discMapOf hbij.mapsTo]
    refine or_congr ⟨fun e => hbij.injOn (planeToComplex_val_mem z) hI (e.trans hMI.symm),
      fun e => by rw [e, hMI]⟩
      ⟨fun e => hbij.injOn (planeToComplex_val_mem z) h1 (e.trans hM1.symm),
      fun e => by rw [e, hM1]⟩
  · obtain ⟨hs, d, hd0, hd⟩ := hd _ (planeToComplex_val_mem z)
    exact ⟨hs, det_fderiv_pos_of_hasDerivAt hd hd0⟩

namespace MarkedSurface

variable {S : MarkedSurface}

/-- A disc with two marked points on the boundary is a bigon. -/
theorem exists_bigon_model (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (hM : S.BoundaryMarked)
    (hc : S.marked.card = 2) :
    ∃ (h : Skein.bigon.carrier ≃ₜ S.carrier)
      (d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) Skein.bigon.punctured S.punctured (⊤ : ℕ∞)),
      (∀ z, h z ∈ S.marked ↔ z ∈ Skein.bigon.marked) ∧ (∀ z, (d z).1 = h z.1) ∧
      IsOrientationPreserving Skein.bigon.puncturedOrientation S.puncturedOrientation d := by
  classical
  obtain ⟨P, φ, d₀, hφ, hPn, hd₀, ho₀⟩ :=
    exists_discModel e hM (Finset.card_pos.1 (by omega))
  obtain ⟨p, q, hpq, hPeq⟩ : ∃ p q, p ≠ q ∧ P = {p, q} := by
    refine Finset.card_eq_two.1 (Eq.trans ?_ hc)
    exact Finset.card_bij (fun z _ => φ z) (fun z hz => (hφ z).2 hz)
      (fun _ _ _ _ h => φ.injective h) fun y hy =>
      ⟨φ.symm y, (hφ _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply y⟩
  have hQ : ∀ z, z ∈ P ↔ z = p ∨ z = q := fun z => by simp [hPeq]
  set top : SmoothDisc := clamp (Canon.planePoint 0 1)
  set bot : SmoothDisc := clamp (Canon.planePoint 0 (-1))
  set east : SmoothDisc := clamp (Canon.planePoint 1 0)
  have hv : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      planeToComplex (clamp (Canon.planePoint a b)).val = a + b * I := fun a b h => by
    rw [Skein.Bigon.val_clamp_planePoint h.le]
    simp [planeToComplex_apply]
  have hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖(clamp (Canon.planePoint a b)).val‖ = 1 :=
      fun a b h => by
    rw [Skein.Bigon.val_clamp_planePoint h.le]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_plane]
    simpa using h
  have hR : ∀ z : SmoothDisc, z ∈ ({top, east} : Finset SmoothDisc) ↔
      planeToComplex z.val = I ∨ planeToComplex z.val = 1 := fun z => by
    rw [Finset.mem_insert, Finset.mem_singleton, ← val_injective.eq_iff,
      ← val_injective.eq_iff (b := east), ← planeToComplex.injective.eq_iff,
      ← planeToComplex.injective.eq_iff (b := east.val), hv _ _ (by norm_num), hv _ _ (by norm_num)]
    simp
  have hne : top ≠ bot := fun h => by
    have := congrArg (fun z => planeToComplex z.val) h
    simp only [top, bot, hv 0 1 (by norm_num), hv 0 (-1) (by norm_num)] at this
    norm_num [Complex.ext_iff] at this
  obtain ⟨h₁, d₁, hh₁, hd₁, ho₁⟩ := exists_pair_diffeomorph (P := {top, east}) (Q := P)
    (hPn p ((hQ p).2 (.inl rfl))) (hPn q ((hQ q).2 (.inr rfl))) hpq hR hQ
  obtain ⟨h₂, d₂, hh₂, hd₂, ho₂⟩ := exists_pair_diffeomorph (P := {top, east})
    (Q := Skein.bigon.marked) (hn 0 1 (by norm_num)) (hn 0 (-1) (by norm_num)) hne hR
    fun z => by
      show z ∈ ({top, bot} : Finset SmoothDisc) ↔ _
      simp
      rfl
  refine ⟨(h₂.symm.trans h₁).trans φ, (d₂.symm.trans d₁).trans d₀, fun z => ?_, fun z => ?_, ?_⟩
  · show φ (h₁ (h₂.symm z)) ∈ S.marked ↔ _
    rw [hφ, hh₁, ← hh₂]
    exact iff_of_eq (congrArg (· ∈ Skein.bigon.marked) (h₂.apply_symm_apply z))
  · show (d₀ (d₁ (d₂.symm z))).1 = φ (h₁ (h₂.symm z.1))
    rw [hd₀, hd₁]
    refine congrArg (fun x => φ (h₁ x)) (h₂.eq_symm_apply.2 ?_)
    exact (hd₂ (d₂.symm z)).symm.trans (congrArg Subtype.val (d₂.apply_symm_apply z))
  · exact ho₀.comp (ho₁.comp ho₂.symm_diffeomorph (d₁.mdifferentiable (by simp))
      (d₂.symm.mdifferentiable (by simp))) (d₀.mdifferentiable (by simp))
      ((d₂.symm.trans d₁).mdifferentiable (by simp))

end MarkedSurface

end Canon

end
