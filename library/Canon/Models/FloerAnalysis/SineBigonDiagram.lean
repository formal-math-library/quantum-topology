/-
The pointed diagram of a meridian and a sine wave with the basepoint in one of the two bigons.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Models.FloerAnalysis.SineBigon

/-!
# A pointed diagram with one free bigon

On the torus of two angles the meridian `y = 0` and the wave `y = sin x` bound two bigons.  With
the basepoint `(3π / 2, -1 / 2)` in the lower one only the upper one avoids it.

## Main definitions

* `FloerAnalysis.SineBigon.diagram`: this pointed diagram of genus one.
* `FloerAnalysis.SineBigon.startGenerator`, `FloerAnalysis.SineBigon.finishGenerator`: its
  generators at the angles `0` and `π`.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff Real

/-- The wave is smooth in the angle. -/
theorem contMDiff_wave_top (c : ℝ) (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ => wave c k (Circle.exp θ) := by
  refine AngleTorus.contMDiff_of_eq_proj (c := wave c k)
    (φ := fun θ : ℝ => (θ : ℂ) + ((c * Real.sin θ : ℝ) : ℂ) * I) (fun θ => wave_exp c k θ) ?_
  exact Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const)

/-- The wave is a smoothly embedded circle. -/
theorem isSmoothEmbedding_wave (c : ℝ) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (wave c i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h) (contMDiff_wave_top c i) fun s h => by
      obtain ⟨x, rfl⟩ : ∃ x, Circle.exp x = s := ⟨_, Circle.exp_arg s⟩
      have h' : velocity (wave c i) (Circle.exp x) = 0 := h
      rw [velocity_wave] at h'
      simpa using congrArg Complex.re h'

/-- The meridian is the circle through the second angle zero. -/
theorem flat_eq_meridian : TorusSlopes.flat = TorusCircles.meridianCurve 1 := rfl

/-- The meridian is where the second angle is zero. -/
theorem mem_range_flat {k : Fin 1} {q : AngleTorus} :
    q ∈ range (TorusSlopes.flat k) ↔ q.2 = 1 :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The wave is where the second angle is the sine of the first. -/
theorem mem_range_wave {k : Fin 1} {q : AngleTorus} :
    q ∈ range (wave 1 k) ↔ q.2 = Circle.exp ((q.1 : ℂ).im) := by
  refine ⟨?_, fun h => ⟨q.1, Prod.ext rfl (by simp [wave, AngleTorus.mk, h])⟩⟩
  rintro ⟨u, rfl⟩
  simp [wave, AngleTorus.mk]

/-- The imaginary part of a point of the circle lies in `[-1, 1]`. -/
theorem im_circle_mem (u : Circle) : (u : ℂ).im ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u))

/-- The angle strictly between `s` and `s + 2π` is not `s` modulo a turn. -/
theorem exp_ne_of_mem_Ioo {s r : ℝ} (h : r ∈ Ioo s (s + 2 * π)) :
    Circle.exp r ≠ Circle.exp s :=
  GenusOneDiagrams.exp_ne_exp h.1.ne' (by
    rw [abs_of_pos (by linarith [h.1])]; linarith [h.2])

/-- The angle `π` is not the sine of an angle. -/
theorem exp_pi_ne (u : Circle) : Circle.exp π ≠ Circle.exp ((u : ℂ).im) :=
  exp_ne_of_mem_Ioo ⟨by linarith [(im_circle_mem u).2, Real.pi_gt_three],
    by linarith [(im_circle_mem u).1, Real.pi_gt_three]⟩

/-- The torus without the wave is connected. -/
theorem mem_compl_wave {p q : AngleTorus} (hp : p ∉ range (wave 1 0))
    (hq : q ∉ range (wave 1 0)) :
    p ∈ connectedComponentIn (Manifold3.circleSet (wave 1))ᶜ q := by
  have hset : Manifold3.circleSet (wave 1) = range (wave 1 0) := by
    ext r
    simp [Manifold3.mem_circleSet, Fin.exists_fin_one]
  rw [hset]
  have key : ∀ r ∉ range (wave 1 0), AngleTorus.mk 1 (Circle.exp π) ∈
      connectedComponentIn (range (wave 1 0))ᶜ r := by
    intro r hr
    have hrow : AngleTorus.mk 1 (Circle.exp π) ∈
        connectedComponentIn (range (wave 1 0))ᶜ (AngleTorus.mk r.1 (Circle.exp π)) := by
      have hline : IsPreconnected (range fun u : Circle => AngleTorus.mk u (Circle.exp π)) :=
        isPreconnected_range (AngleTorus.continuous_mk continuous_id continuous_const)
      refine hline.subset_connectedComponentIn ⟨r.1, rfl⟩ ?_ ⟨1, rfl⟩
      rintro _ ⟨u, rfl⟩ h
      exact exp_pi_ne u (mem_range_wave.1 h)
    set s := (r.1 : ℂ).im
    set y := toIcoMod Real.two_pi_pos s (r.2 : ℂ).arg
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos s (r.2 : ℂ).arg
    have hy : Circle.exp y = r.2 := by
      conv_rhs => rw [← Circle.exp_arg r.2]
      refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos s (r.2 : ℂ).arg, ?_⟩
      have h := self_sub_toIcoDiv_zsmul Real.two_pi_pos s (r.2 : ℂ).arg
      rw [zsmul_eq_mul] at h
      push_cast
      linarith
    have hys : y ≠ s := fun h => hr (mem_range_wave.2 (by rw [← hy, h]))
    have hpath : AngleTorus.mk r.1 (Circle.exp π) ∈
        connectedComponentIn (range (wave 1 0))ᶜ r := by
      refine ((isPreconnected_uIcc (a := y) (b := π)).image _ ((AngleTorus.continuous_mk
        continuous_const
        Circle.exp.continuous : Continuous fun t : ℝ => AngleTorus.mk r.1
          (Circle.exp t)).continuousOn)).subset_connectedComponentIn
        ⟨y, left_mem_uIcc, show AngleTorus.mk r.1 (Circle.exp y) = r by
          rw [hy]; rfl⟩ ?_ ⟨π, right_mem_uIcc, rfl⟩
      rintro _ ⟨t, ht, rfl⟩ hmem
      refine exp_ne_of_mem_Ioo (s := s) ?_ (mem_range_wave.1 hmem)
      have h3 := im_circle_mem r.1
      exact (ordConnected_Ioo.uIcc_subset ⟨lt_of_le_of_ne h1 (Ne.symm hys), h2⟩
        ⟨by linarith [h3.2, Real.pi_gt_three], by linarith [h3.1, Real.pi_gt_three]⟩) ht
    rw [connectedComponentIn_eq hpath]
    exact hrow
  rw [connectedComponentIn_eq (key q hq), ← connectedComponentIn_eq (key p hp)]
  exact mem_connectedComponentIn hp

/-- The basepoint `(3π / 2, -1 / 2)`. -/
def lowerPoint : AngleTorus := AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp (-(1 / 2)))

/-- The sine of `3π / 2` is `-1`. -/
theorem im_lowerPoint_fst : (lowerPoint.1 : ℂ).im = -1 := by
  rw [show lowerPoint.1 = Circle.exp (3 * π / 2) from rfl, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

/-- The basepoint is off the meridian. -/
theorem lowerPoint_snd_ne_one : lowerPoint.2 ≠ 1 :=
  Circle.exp_zero ▸ GenusOneDiagrams.exp_ne_exp (by norm_num)
    (by norm_num; linarith [Real.pi_gt_three])

/-- The basepoint is off the wave. -/
theorem lowerPoint_notMem_wave : lowerPoint ∉ range (wave 1 0) := fun h => by
  have h' := mem_range_wave.1 h
  rw [im_lowerPoint_fst] at h'
  exact exp_ne_of_mem_Ioo (s := (-1 : ℝ)) (r := -(1 / 2))
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ h'

/-- The meridian and the wave are transverse. -/
theorem transverse_wave (i j : Fin 1) {s t : Circle}
    (h : TorusSlopes.flat i s = wave 1 j t) :
    ((starRingEnd ℂ) (velocity (TorusSlopes.flat i) s) * velocity (wave 1 j) t).im ≠ 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, Circle.exp x = t := ⟨_, Circle.exp_arg t⟩
  have hsin : Real.sin x = 0 := by
    have h2 : Circle.exp (Real.sin x) = Circle.exp 0 := by
      have := (congrArg Prod.snd h).symm
      simpa [TorusSlopes.flat, wave, AngleTorus.mk, Complex.exp_ofReal_mul_I_im] using this
    by_contra hne
    exact GenusOneDiagrams.exp_ne_exp hne (by
      rw [sub_zero]; linarith [Real.abs_sin_le_one x, Real.pi_gt_three]) h2
  rw [TorusSlopes.velocity_flat, velocity_wave, map_one, one_mul]
  intro h0
  have hc : Real.cos x = 0 := by simpa [Complex.cos_ofReal_re] using h0
  have := Real.sin_sq_add_cos_sq x
  rw [hsin, hc] at this
  norm_num at this

/-- The meridian and the sine wave with the basepoint `(3π / 2, -1 / 2)` in the lower bigon. -/
abbrev diagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := TorusSlopes.flat
  upper := wave 1
  w := fun _ => lowerPoint
  lower_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_meridianCurve 1
  upper_isSmoothEmbedding := isSmoothEmbedding_wave 1
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun i j _ _ h => transverse_wave i j h
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ h => h.elim
    (fun h => lowerPoint_snd_ne_one (TorusCircles.mem_meridian.1 h))
    (fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact lowerPoint_notMem_wave (Subsingleton.elim j 0 ▸ hj))
  lower_component := fun _ hp => ⟨0, TorusCircles.mem_compl_meridian (p := lowerPoint)
    lowerPoint_snd_ne_one fun h => hp (TorusCircles.mem_meridian.2 h),
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun _ hp => ⟨0, mem_compl_wave lowerPoint_notMem_wave
    fun h => hp (mem_iUnion.2 ⟨0, h⟩), fun _ _ => Subsingleton.elim _ _⟩

/-- The first symmetric product of the torus as the torus itself. -/
abbrev single (q : AngleTorus) : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ => q

/-- A point with a sine zero gives a generator. -/
theorem single_mem {θ : ℝ} (hθ : Real.sin θ = 0) :
    single (AngleTorus.mk (Circle.exp θ) 1) ∈
      torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1) :=
  ⟨⟨_, fun _ => mem_range_flat.2 rfl, rfl⟩,
    ⟨_, fun _ => mem_range_wave.2 (by simp [AngleTorus.mk, Complex.exp_ofReal_mul_I_im, hθ]), rfl⟩⟩

/-- The generator at the angle `0`. -/
def startGenerator : diagram.Generator :=
  ⟨single (AngleTorus.mk (Circle.exp 0) 1), single_mem Real.sin_zero⟩

/-- The generator at the angle `π`. -/
def finishGenerator : diagram.Generator :=
  ⟨single (AngleTorus.mk (Circle.exp π) 1), single_mem Real.sin_pi⟩

end SineBigon

end FloerAnalysis
