/-
An essential circle of an open band is isotopic to its middle.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Mathlib.Topology.Homotopy.Contractible

/-!
# Essential circles of a band

A simple closed curve of an open band of a compact space that runs round the band is carried onto
the middle of the band by an isotopy of the space: in the punctured plane it is a Jordan curve
round the origin, so isotopic to a round circle.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopy_band_middle`
-/

open Set Function Topology Metric
open scoped unitInterval
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Inverses of a continuous family of homeomorphisms of a compact space form one. -/
theorem continuous_family_symm {P S : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] {H : P → S ≃ₜ S}
    (hH : Continuous fun q : P × S => H q.1 q.2) :
    Continuous fun q : P × S => (H q.1).symm q.2 := by
  let e : P × S ≃ P × S :=
    { toFun := fun q => (q.1, H q.1 q.2)
      invFun := fun q => (q.1, (H q.1).symm q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact continuous_snd.comp
    (Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_fst.prodMk hH)).symm.continuous

/-- The punctured plane chart of the infinite band. -/
theorem bandLog_exp_mul (p : Circle × ℝ) :
    (dir ((Real.exp p.2 : ℂ) * p.1), Real.log ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖) = p := by
  rw [Jordan.dir_ofReal_mul (Real.exp_pos _),
    Jordan.norm_ofReal_mul_circle (Real.exp_pos _).le, Real.log_exp]

/-- **An essential circle of a band goes onto its middle.** -/
theorem exists_isotopy_band_middle {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {e : Circle × ℝ → S} (he : IsOpenEmbedding e) {δ : C(Circle, S)} (hinj : Injective δ)
    {w : C(Circle, Circle × ℝ)} (hw : ∀ z, e (w z) = δ z)
    (hess : ¬(ContinuousMap.fst.comp w).Nullhomotopic) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' range δ = range fun z => e (z, 0) := by
  have : Nonempty (Circle × ℝ) := ⟨(1, 0)⟩
  let φ : Circle × ℝ → ℂ := fun p => (Real.exp p.2 : ℂ) * p.1
  let j : ℂ → S := fun z => e (dir z, Real.log ‖z‖)
  let k : S → ℂ := φ ∘ invFun e
  have hφ : Continuous φ := by fun_prop
  have hφ0 : ∀ p, φ p ≠ 0 := fun p =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)
  have hjφ : ∀ p, j (φ p) = e p := fun p => congrArg e (bandLog_exp_mul p)
  have hinv : ∀ p, invFun e (e p) = p := leftInverse_invFun he.injective
  have hU : IsOpen (range e) := he.isOpen_range
  have hj : ContinuousOn j {0}ᶜ := he.continuous.comp_continuousOn
    (Jordan.continuousOn_dir.prodMk
      (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz))
  have hk : ContinuousOn k (range e) := by
    exact hφ.comp_continuousOn (he.isOpenMap.continuousOn_range_of_leftInverse hinv)
  have hjE : MapsTo j {0}ᶜ (range e) := fun z _ => mem_range_self _
  have hkU : MapsTo k (range e) {0}ᶜ := fun x _ => hφ0 _
  have hkj : ∀ z ∈ ({0}ᶜ : Set ℂ), k (j z) = z := fun z hz => by
    show φ (invFun e (e _)) = z
    rw [hinv]
    show (Real.exp (Real.log ‖z‖) : ℂ) * dir z = z
    rw [Real.exp_log (norm_pos_iff.2 hz), Jordan.norm_mul_dir hz]
  have hjk : ∀ x ∈ range e, j (k x) = x := fun x hx => (hjφ _).trans (invFun_eq hx)
  -- the curve in the punctured plane
  let γ : Circle → ℂ := fun z => φ (w z)
  have hγ : Continuous γ := hφ.comp w.continuous
  have hγi : Injective γ := fun z z' h => hinj (by
    rw [← hw, ← hw, ← hjφ, ← hjφ]
    exact congrArg j h)
  have hc : IsCompact (range γ) := isCompact_range hγ
  have hγ0 : range γ ⊆ {0}ᶜ := by
    rintro _ ⟨z, rfl⟩
    exact hφ0 _
  have h0 : (0 : ℂ) ∈ Jordan.inside (range γ) := by
    rcases Jordan.mem_inside_or_mem_outside (fun h => hγ0 h rfl) with h | h
    · exact h
    obtain ⟨l, hl, hexp⟩ := Jordan.hasLogOn_id_of_zero_mem_outside hc h
    exfalso
    refine hess ?_
    have hlift : ∀ z, Circle.exp (l (γ z)).im = (w z).1 := fun z => by
      rw [show (w z).1 = dir (γ z) from (congrArg Prod.fst (bandLog_exp_mul (w z))).symm]
      refine Circle.coe_injective ?_
      have h1 : γ z = Complex.exp (l (γ z)) := hexp _ (mem_range_self z)
      have hr : ((Real.exp (l (γ z)).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
      rw [Jordan.coe_dir (hφ0 _), eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 (hφ0 _))]
      show (Circle.exp _ : ℂ) * (‖γ z‖ : ℂ) = γ z
      conv_rhs => rw [h1, ← Complex.re_add_im (l (γ z)), Complex.exp_add]
      conv_lhs => rw [h1, Complex.norm_exp, Circle.coe_exp, Complex.ofReal_exp, mul_comm]
      rw [← h1]
    let f : C(Circle, ℝ) := ⟨fun z => (l (γ z)).im,
      Complex.continuous_im.comp (hl.comp_continuous hγ fun z => mem_range_self z)⟩
    obtain ⟨r, hr⟩ := (id_nullhomotopic ℝ).comp_left f
    have heq : ContinuousMap.fst.comp w = Circle.exp.comp f :=
      ContinuousMap.ext fun z => (hlift z).symm
    rw [heq]
    exact (ContinuousMap.Nullhomotopic.comp_right ⟨r, hr⟩ Circle.exp)
  -- both the curve and the middle go onto one round circle
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (Jordan.isOpen_inside hc.isClosed) 0 h0
  set a := min (ε / 2) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hball : closedBall (0 : ℂ) a ⊆ Jordan.inside (range γ) :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hεsub
  let u : Circle → ℂ := fun z => φ (z, 0)
  have hu : range u = sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_range, u, φ, Real.exp_zero, Complex.ofReal_one, one_mul, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ Circle.norm_coe v,
      fun h => ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  have huball : closedBall (0 : ℂ) a ⊆ Jordan.inside (range u) := by
    rw [hu, Jordan.inside_sphere one_pos]
    exact closedBall_subset_ball ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨b, hb⟩ := (hc.union (isCompact_range (hφ.comp (by fun_prop) :
    Continuous u))).isBounded.subset_ball 0
  obtain ⟨hbγ, hbu⟩ := union_subset_iff.1 hb
  have hA : IsCompact (closedBall (0 : ℂ) b \ ball 0 (a / 2)) :=
    (isCompact_closedBall 0 b).diff isOpen_ball
  have hAE : closedBall (0 : ℂ) b \ ball 0 (a / 2) ⊆ {0}ᶜ := by
    rintro z ⟨-, hz⟩ rfl
    exact hz (mem_ball_self (half_pos ha))
  have conj : ∀ v : Circle → ℂ, Continuous v → Injective v →
      closedBall (0 : ℂ) a ⊆ Jordan.inside (range v) → range v ⊆ ball 0 b → range v ⊆ {0}ᶜ →
      ∃ h : I → S ≃ₜ S, Continuous (fun p : I × S => h p.1 p.2) ∧ h 0 = Homeomorph.refl S ∧
        h 1 '' (j '' range v) = j '' sphere 0 (17 * a / 18) := fun v hv hvi hva hvb hv0 => by
    obtain ⟨K, hK, hK0, hK1, hKs⟩ := Jordan.exists_isotopy_sphere hv hvi ha hva hvb
    obtain ⟨h, hh, hh0, hh1⟩ :=
      Jordan.exists_isotopy_conjugate hU hj hk hjE hkU hkj hjk hK hK0 hA hAE hKs
    exact ⟨h, hh, hh0, by rw [hh1 1 _ hv0, hK1]⟩
  obtain ⟨h₁, hc₁, hz₁, he₁⟩ := conj γ hγ hγi hball hbγ hγ0
  obtain ⟨h₂, hc₂, hz₂, he₂⟩ := conj u (hφ.comp (by fun_prop))
    (fun z z' h => (congrArg Prod.fst (he.injective (by rw [← hjφ, ← hjφ]; exact congrArg j h) :
      ((z, 0) : Circle × ℝ) = (z', 0)))) huball hbu (by rintro _ ⟨z, rfl⟩; exact hφ0 _)
  refine ⟨fun t => (h₁ t).trans (h₂ t).symm,
    (continuous_family_symm hc₂).comp (continuous_fst.prodMk hc₁), by
      simp only [hz₁, hz₂]
      rfl, ?_⟩
  have hδ : range δ = j '' range γ := by
    rw [← range_comp]
    exact congrArg range (funext fun z => ((hjφ _).trans (hw z)).symm)
  have hmid : (range fun z : Circle => e (z, 0)) = j '' range u := by
    rw [← range_comp]
    exact congrArg range (funext fun z => (hjφ _).symm)
  rw [hδ, hmid]
  show (h₂ 1).symm ∘ h₁ 1 '' _ = _
  rw [image_comp, he₁, ← he₂, ← image_comp, (h₂ 1).symm_comp_self, image_id]

end Manifold3.SeifertIsotopy

end
