/-
Discs with fewest crossings have no shortcuts.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CircleStrip
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Disc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.PushedCircle

/-!
# Discs with fewest crossings have no shortcuts

Let the rim of a disc of a polyhedral 3-manifold be not null in the boundary and let `Q` be a
union of circles of the boundary. A stretch of a lifted circle between two points of one lifted
disc and free of lifted discs closes, with either arc of the rim, to a curve that is null in the
manifold. One of them is not null in the boundary, and pushed off `Q` it meets `Q` less often than
the rim. So if no such curve meets `Q` less often, there are no shortcuts.

## Main results

* `Manifold3.Hyperbolisation.exists_lighter_circle`: the lighter curve.
* `Manifold3.Hyperbolisation.hasNoShortcut_of_circles`: no shortcuts.
-/

noncomputable section

open Set Function Metric Topology Canon TopManifold
open scoped Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **A lighter curve from a free stretch.** If a stretch of a circle of `Q` joins two points of
the rim, is free of the disc inside, and closes with paths of the disc to null curves, then some
simple closed curve of the boundary is null in the manifold, is not null in the boundary and meets
`Q` less often than the disc. -/
theorem exists_lighter_circle {A Q S : Set E} (hM : IsTopologicalManifold 3 A)
    (hQA : Q ⊆ setBoundary A) (hfin : (Q ∩ S).Finite) (c : C(Circle, setBoundary A))
    (hc : Injective c) (hcS : range (fun u => (c u : E)) = S ∩ setBoundary A)
    (hcn : ¬ c.Nullhomotopic) {e : Circle → A} (he : IsEmbedding e)
    (heQ : ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U) {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (hx1 : x₁ < x₀ + 1) (h0 : (e (Circle.exp (2 * π * x₀)) : E) ∈ S)
    (h1 : (e (Circle.exp (2 * π * x₁)) : E) ∈ S)
    (hmid : ∀ x ∈ Ioo x₀ x₁, (e (Circle.exp (2 * π * x)) : E) ∉ S)
    (hnull : ∀ k : C(Circle, A),
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), k (Circle.exp (2 * π * t)) =
        e (Circle.exp (2 * π * (x₀ + 2 * t * (x₁ - x₀))))) →
      (∀ t ∈ Icc (1 / 2 : ℝ) 1, (k (Circle.exp (2 * π * t)) : E) ∈ S) → k.Nullhomotopic) :
    ∃ (k : C(Circle, setBoundary A)) (D : ℂ → E), Injective k ∧ ¬ k.Nullhomotopic ∧
      ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
      (∀ u : Circle, D u = k u) ∧ (Q ∩ range fun u => (k u : E)).Finite ∧
      (Q ∩ range fun u => (k u : E)).ncard < (Q ∩ S).ncard := by
  obtain ⟨Θ, hΘ, hΘ0, hinj, hopen, hΘQ⟩ := exists_circleStrip hM hQA he heQ
  have heQ' : ∀ u, (e u : E) ∈ Q := fun u => by
    obtain ⟨U, -, hU⟩ := heQ
    exact (hU.le (mem_range_self u)).1
  set QX : Set (setBoundary A) := Subtype.val ⁻¹' Q
  have hQX : ∀ x, Θ (x, 0) ∈ QX := fun x => by
    show (Θ (x, 0) : E) ∈ Q
    rw [hΘ0]
    exact heQ' _
  have hmem : ∀ x, (e (Circle.exp (2 * π * x)) : E) ∈ S → Θ (x, 0) ∈ range c := fun x hxS => by
    obtain ⟨u, hu⟩ := hcS.ge (show (Θ (x, 0) : E) ∈ S ∩ setBoundary A from
      ⟨by rwa [hΘ0], (Θ (x, 0)).2⟩)
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨u₀, hu₀⟩ := hmem x₀ h0
  let γ : ℝ → setBoundary A := fun s => c (Circle.exp (2 * π * s) * u₀)
  have hγ : Continuous γ := c.continuous.comp (by fun_prop)
  have hper : Periodic γ 1 := fun s => by
    simp only [γ, mul_add, mul_one, Circle.periodic_exp _]
  have hγeq : ∀ s t, γ s = γ t → ∃ m : ℤ, s = t + m := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_right_cancel (hc h))
    exact ⟨m, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) (by rw [hm]; ring)⟩
  have hγi : InjOn γ (Ico 0 1) ∧ InjOn (fun s => γ (-s)) (Ico 0 1) := by
    constructor
    · intro s hs t ht h
      obtain ⟨m, hm⟩ := hγeq s t h
      have h1' : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h2' : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
      have : m < 1 := by exact_mod_cast h1'
      have : -1 < m := by exact_mod_cast h2'
      obtain rfl : m = 0 := by omega
      simpa using hm
    · intro s hs t ht h
      obtain ⟨m, hm⟩ := hγeq (-s) (-t) h
      have h1' : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
      have h2' : (-1 : ℝ) < m := by linarith [hs.2, ht.1]
      have : m < 1 := by exact_mod_cast h1'
      have : -1 < m := by exact_mod_cast h2'
      obtain rfl : m = 0 := by omega
      simpa using hm
  have hrange : range γ = range c := by
    refine Subset.antisymm (range_subset_iff.2 fun s => mem_range_self _) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, hs⟩ := Port.surjective_exp_two_pi (u * u₀⁻¹)
    exact ⟨s, by simp only [γ] at hs ⊢; rw [hs, inv_mul_cancel_right]⟩
  have hrange' : range (fun s => γ (-s)) = range c := by
    rw [← hrange]
    exact (neg_surjective.range_comp γ)
  have hγ0 : Θ (x₀, 0) = γ 0 := by simp [γ, hu₀]
  obtain ⟨s, hs⟩ : Θ (x₁, 0) ∈ range γ := hrange.ge (hmem x₁ h1)
  set β : ℝ := Int.fract s with hβdef
  have hγβ : Θ (x₁, 0) = γ β := by
    rw [← hs, hβdef, Int.fract]
    simpa using (hper.sub_int_mul_eq (x := s) ⌊s⌋).symm
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg s) fun h => ?_, Int.fract_lt_one s⟩
    have hval := congrArg (fun z : setBoundary A => (z : E))
      (hγβ.trans ((congrArg γ h.symm).trans hγ0.symm))
    simp only [hΘ0] at hval
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.injective (Subtype.ext hval))
    have hm' : x₁ = x₀ + m :=
      mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) (by rw [hm]; ring)
    have h1' : (m : ℝ) < 1 := by linarith
    have h2' : (0 : ℝ) < m := by linarith
    have : m < 1 := by exact_mod_cast h1'
    have : 0 < m := by exact_mod_cast h2'
    omega
  have hfinX : ∀ f : ℝ → setBoundary A, range f = range c → (QX ∩ range f).Finite ∧
      (QX ∩ range f).ncard = (Q ∩ S).ncard := fun f hf => by
    have him : Subtype.val '' (QX ∩ range f) = Q ∩ S := by
      rw [image_preimage_inter, hf, ← range_comp, show range (Subtype.val ∘ c) = S ∩ setBoundary A
        from hcS, ← inter_assoc]
      exact inter_eq_left.2 (inter_subset_left.trans hQA)
    exact ⟨Finite.of_finite_image (him ▸ hfin) Subtype.val_injective.injOn,
      by rw [← him, ncard_image_of_injective _ Subtype.val_injective]⟩
  have hfree : ∀ x ∈ Ioo x₀ x₁, Θ (x, 0) ∉ range c := fun x hx' ⟨u, hu⟩ => hmid x hx' (by
    rw [← hΘ0, ← hu]
    exact (hcS.le (mem_range_self u)).1)
  obtain ⟨k₁, k₁', hk₁, hh₁, hi₁, hf₁, hn₁⟩ := exists_pushed_circle hΘ hinj hopen
    (fun p hp hpQ => hΘQ p hp hpQ) hQX hγ hγi.1 hper (hfinX γ hrange).1 hβ hx hx1 hγ0 hγβ
    (hrange ▸ hfree)
  have hper' : Periodic (fun s => γ (-s)) 1 := fun s => by
    show γ (-(s + 1)) = γ (-s)
    rw [neg_add]
    exact hper.sub_eq (-s)
  obtain ⟨k₂, k₂', hk₂, hh₂, hi₂, hf₂, hn₂⟩ := exists_pushed_circle hΘ hinj hopen
    (fun p hp hpQ => hΘQ p hp hpQ) hQX (γ := fun s => γ (-s)) (hγ.comp continuous_neg) hγi.2 hper'
    (hfinX _ hrange').1 (β := 1 - β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ hx hx1
    (by simp [hγ0]) (by rw [hγβ, neg_sub]; exact (hper.sub_eq β).symm) (hrange' ▸ hfree)
  -- a curve made of the stretch and an arc of the rim is null in the manifold
  let ι : C(setBoundary A, A) := ⟨fun z => ⟨z, setBoundary_subset A z.2⟩, by fun_prop⟩
  have hnullA : ∀ k : C(Circle, setBoundary A), ∀ f : ℝ → setBoundary A, (∀ s, f s ∈ range c) →
      (∀ t ∈ Icc (0 : ℝ) 1, k (Circle.exp (2 * π * t)) =
        if t ≤ 1 / 2 then Θ (x₀ + 2 * t * (x₁ - x₀), 0) else f t) →
      (ι.comp k).Nullhomotopic := fun k f hf hk => by
    refine hnull _ (fun t ht => Subtype.ext ?_) fun t ht => ?_
    · show (k _ : E) = _
      rw [hk t ⟨ht.1, by linarith [ht.2]⟩, if_pos ht.2, hΘ0]
    · show (k _ : E) ∈ S
      rw [hk t ⟨by linarith [ht.1], ht.2⟩]
      split_ifs with h
      · rw [show t = 1 / 2 from le_antisymm h ht.1, hΘ0]
        convert h1 using 5
        ring
      · obtain ⟨u, hu⟩ := hf t
        rw [← hu]
        exact (hcS.le (mem_range_self u)).1
  have finish : ∀ k k' : C(Circle, setBoundary A), Injective k' → k.Homotopic k' →
      (ι.comp k).Nullhomotopic → ¬ k.Nullhomotopic → (QX ∩ range k').Finite →
      (QX ∩ range k').ncard < (Q ∩ S).ncard →
      ∃ (k : C(Circle, setBoundary A)) (D : ℂ → E), Injective k ∧ ¬ k.Nullhomotopic ∧
        ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
        (∀ u : Circle, D u = k u) ∧ (Q ∩ range fun u => (k u : E)).Finite ∧
        (Q ∩ range fun u => (k u : E)).ncard < (Q ∩ S).ncard := by
    intro k k' hi hh hkA hkn hf hn
    obtain ⟨y, hy⟩ := hkA
    have hk'A : (ι.comp k').Nullhomotopic :=
      ⟨y, ((ContinuousMap.Homotopic.refl ι).comp hh).symm.trans hy⟩
    -- the null homotopy, in polar coordinates, is a disc
    obtain ⟨D, hD, hDA, hDk⟩ : ∃ D : ℂ → E, ContinuousOn D (closedBall 0 1) ∧
        MapsTo D (closedBall 0 1) A ∧ ∀ u : Circle, D u = k' u := by
      obtain ⟨y', ⟨F⟩⟩ := hk'A
      let D : ℂ → E := fun z =>
        ((F (projIcc (0 : ℝ) 1 zero_le_one (1 - ‖z‖), Circle.exp (Complex.arg z)) : A) : E)
      let w : unitInterval × Icc (-π) π → ℂ := fun p =>
        ((1 - (p.1 : ℝ) : ℝ) : ℂ) * Complex.exp (((p.2 : ℝ) : ℂ) * Complex.I)
      have hwn : ∀ p, ‖w p‖ = 1 - (p.1 : ℝ) := fun p => by
        show ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * Complex.exp (((p.2 : ℝ) : ℂ) * Complex.I)‖ = _
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 (unitInterval.le_one p.1))]
      have hw : Continuous w :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_snd)).mul continuous_const))
      let q : unitInterval × Icc (-π) π → closedBall (0 : ℂ) 1 := fun p => ⟨w p, by
        rw [mem_closedBall_zero_iff, hwn]
        linarith [unitInterval.nonneg p.1]⟩
      have hqc : Continuous q := hw.subtype_mk _
      have hqs : Surjective q := by
        rintro ⟨z, hz⟩
        have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
        refine ⟨(⟨1 - ‖z‖, sub_nonneg.2 hz', sub_le_self _ (norm_nonneg z)⟩,
          ⟨Complex.arg z, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩), Subtype.ext ?_⟩
        show ((1 - (1 - ‖z‖) : ℝ) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z
        rw [sub_sub_cancel, Complex.norm_mul_exp_arg_mul_I]
      have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
      have hDq : ∀ p, D (w p) = ((F (p.1, Circle.exp (p.2 : ℝ)) : A) : E) := fun p => by
        have hp₁ : projIcc (0 : ℝ) 1 zero_le_one (1 - ‖w p‖) = p.1 := by
          rw [hwn, sub_sub_cancel]
          exact projIcc_val _ p.1
        show ((F (projIcc (0 : ℝ) 1 zero_le_one (1 - ‖w p‖),
          Circle.exp (Complex.arg (w p))) : A) : E) = _
        rw [hp₁]
        rcases (unitInterval.le_one p.1).eq_or_lt with h | h
        · have hp1 : p.1 = 1 := Subtype.ext h
          simp only [hp1, F.apply_one, ContinuousMap.const_apply]
        · have harg : Circle.exp (Complex.arg (w p)) = Circle.exp (p.2 : ℝ) := by
            show Circle.exp (Complex.arg (((1 - (p.1 : ℝ) : ℝ) : ℂ) *
              Complex.exp (((p.2 : ℝ) : ℂ) * Complex.I))) = _
            rw [Complex.arg_real_mul _ (sub_pos.2 h), ← Circle.coe_exp, Circle.exp_arg]
          rw [harg]
      refine ⟨D, ?_, fun z _ => (F _).2, fun u => ?_⟩
      · rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
        have hcomp : (closedBall (0 : ℂ) 1).domRestrict D ∘ q =
            fun p => ((F (p.1, Circle.exp (p.2 : ℝ)) : A) : E) := funext hDq
        rw [hcomp]
        exact continuous_subtype_val.comp ((map_continuous F).comp (continuous_fst.prodMk
          (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_snd))))
      · show ((F (projIcc (0 : ℝ) 1 zero_le_one (1 - ‖(u : ℂ)‖),
          Circle.exp (Complex.arg (u : ℂ))) : A) : E) = _
        rw [Circle.norm_coe, sub_self, projIcc_left, Circle.exp_arg]
        have hF0 := congrArg (fun z : A => (z : E)) (F.apply_zero u)
        exact hF0
    have him : Subtype.val '' (QX ∩ range k') = Q ∩ range fun u => (k' u : E) := by
      rw [image_preimage_inter, ← range_comp]
      rfl
    refine ⟨k', D, hi, fun ⟨z, hz⟩ => hkn ⟨z, hh.trans hz⟩, hD, hDA, hDk, him ▸ hf.image _, ?_⟩
    rwa [← him, ncard_image_of_injective _ Subtype.val_injective]
  by_cases hk₁n : k₁.Nullhomotopic
  · refine finish k₂ k₂' hi₂ hh₂ (hnullA k₂ (fun t => γ (-((1 - β) * (2 - 2 * t))))
      (fun s => hrange.le (mem_range_self _)) hk₂) (fun hk₂n => hcn ?_) hf₂
      ((hfinX _ hrange').2 ▸ hn₂)
    let rot : C(Circle, Circle) := ⟨fun u => u * u₀, by fun_prop⟩
    have hrot : (c.comp rot).Nullhomotopic := by
      refine nullhomotopic_of_two_arcs (γ := γ) (β := β)
        (δ := fun t => Θ (x₀ + t * (x₁ - x₀), 0)) hγ hper
        (hΘ.comp (by fun_prop)).continuousOn (by simp [hγ0]) (by simp [← hγβ]) (k₁ := k₁) (k₂ := k₂)
        (fun t ht => ?_) (fun t ht => ?_) (fun t => rfl) hk₁n hk₂n
      · exact hk₁ t ht
      · rw [hk₂ t ht]
        split_ifs
        · rfl
        · congr 1
          ring
    let rot' : C(Circle, Circle) := ⟨fun u => u * u₀⁻¹, by fun_prop⟩
    convert hrot.comp_left rot' using 1
    exact ContinuousMap.ext fun u => by simp [rot, rot']
  · exact finish k₁ k₁' hi₁ hh₁ (hnullA k₁ (fun t => γ (β * (2 - 2 * t)))
      (fun s => hrange.le (mem_range_self _)) hk₁) hk₁n hf₁ ((hfinX γ hrange).2 ▸ hn₁)

omit [NormedSpace ℝ E] in
/-- **No shortcuts.** If every simple closed curve of the boundary that is null in the manifold
but not in the boundary meets `Q` at least as often as a disc does, the disc has no shortcuts
over `Q`. -/
theorem hasNoShortcut_of_circles {A Q S : Set E} (hM : IsTopologicalManifold 3 A)
    (hQA : Q ⊆ setBoundary A) (hSA : S ⊆ A) (hfin : (Q ∩ S).Finite)
    (hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (c : C(Circle, setBoundary A))
    (hc : Injective c) (hcS : range (fun u => (c u : E)) = S ∩ setBoundary A)
    (hcn : ¬ c.Nullhomotopic)
    (hcirc : ∀ z ∈ (Subtype.val ⁻¹' Q : Set A), ∃ e : Circle → A, IsEmbedding e ∧
      range e = connectedComponentIn (Subtype.val ⁻¹' Q) z ∧
      ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' Q ∩ U)
    (hle : ∀ (k : C(Circle, setBoundary A)) (D : ℂ → E), Injective k → ¬ k.Nullhomotopic →
      ContinuousOn D (closedBall 0 1) → MapsTo D (closedBall 0 1) A → (∀ u : Circle, D u = k u) →
      (Q ∩ range fun u => (k u : E)).Finite →
      (Q ∩ S).ncard ≤ (Q ∩ range fun u => (k u : E)).ncard) :
    HasNoShortcut (Subtype.val ⁻¹' S : Set A) (Subtype.val ⁻¹' Q) := by
  intro W _ p hp Γ hΓ t t' htt' hinj hQ hfree hS hcomp
  obtain ⟨θdisc⟩ := hdisc
  let θ' : (Subtype.val ⁻¹' S : Set A) ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := fun y => θdisc ⟨y.1, y.2⟩
      invFun := fun z => ⟨⟨θdisc.symm z, hSA (θdisc.symm z).2⟩, (θdisc.symm z).2⟩
      left_inv := fun y => by simp
      right_inv := fun z => by simp
      continuous_toFun := θdisc.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp θdisc.symm.continuous).subtype_mk _).subtype_mk _ }
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have : SimplyConnectedSpace (Subtype.val ⁻¹' S : Set A) :=
    θ'.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Subtype.val ⁻¹' S : Set A) :=
    θ'.isOpenEmbedding.locallyPathConnectedSpace
  have : SimplyConnectedSpace W := hp.simplyConnectedSpace
  obtain ⟨σ, hσp, -, hσr⟩ := exists_section_component hp.isCoveringMap (w := Γ t) hS
  have hsame : ∀ y ∈ range σ, ∀ hy : p y ∈ Subtype.val ⁻¹' S, σ ⟨p y, hy⟩ = y := by
    rintro _ ⟨x, rfl⟩ hy
    exact congrArg σ (Subtype.ext (hσp x))
  obtain ⟨e, he, her, U, hU, heU⟩ := hcirc (p (Γ t)) (hQ (left_mem_Icc.2 htt'.le))
  obtain ⟨Γ', hΓ', hΓ'p, hΓ'r, -⟩ :=
    exists_lifted_circle hp.isCoveringMap he (hQ (left_mem_Icc.2 htt'.le)) her
  -- the stretch in the coordinate of the lifted circle
  have hin : ∀ u ∈ Icc t t', Γ u ∈ range Γ' := fun u hu => hΓ'r.ge
    ((isPreconnected_Icc.image Γ hΓ.continuousOn).subset_connectedComponentIn
      ⟨t, left_mem_Icc.2 htt'.le, rfl⟩ hQ.image_subset ⟨u, hu, rfl⟩)
  let proj : ℝ → ℝ := fun u => projIcc t t' htt'.le u
  have hproj : Continuous proj := continuous_subtype_val.comp continuous_projIcc
  have hine : ∀ u, p (Γ (proj u)) ∈ range e := fun u => by
    obtain ⟨s, hs⟩ := hin _ (projIcc t t' htt'.le u).2
    rw [← hs, hΓ'p]
    exact mem_range_self _
  let v : C(ℝ, Circle) := ⟨fun u => he.toHomeomorph.symm ⟨p (Γ (proj u)), hine u⟩,
    he.toHomeomorph.symm.continuous.comp
      ((hp.isCoveringMap.continuous.comp (hΓ.comp hproj)).subtype_mk _)⟩
  have hev : ∀ u, e (v u) = p (Γ (proj u)) := fun u =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨p (Γ (proj u)), hine u⟩)
  obtain ⟨θ₀, hθ₀⟩ := hin t (left_mem_Icc.2 htt'.le)
  have hprojt : proj t = t := by simp [proj]
  have hv₀ : Circle.exp θ₀ = v t := he.injective (by rw [hev, hprojt, ← hθ₀, hΓ'p])
  obtain ⟨θ, ⟨hθt, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v t θ₀ hv₀
  have heq : (fun u => Γ (proj u)) = fun u => Γ' (θ u) := by
    refine hp.isCoveringMap.eq_of_comp_eq (hΓ.comp hproj) (hΓ'.comp θ.continuous)
      (funext fun u => ?_) t (by simp only [hθt, hprojt, hθ₀])
    show p (Γ (proj u)) = p (Γ' (θ u))
    rw [hΓ'p, show Circle.exp (θ u) = v u from congrFun hθ u, hev]
  have hval : ∀ u ∈ Icc t t', Γ' (θ u) = Γ u := fun u hu => by
    rw [← congrFun heq u]
    simp [proj, projIcc_of_mem htt'.le hu]
  have hθne : θ t ≠ θ t' := fun h => htt'.ne (hinj (left_mem_Icc.2 htt'.le)
    (right_mem_Icc.2 htt'.le) (by
      rw [← hval t (left_mem_Icc.2 htt'.le), ← hval t' (right_mem_Icc.2 htt'.le), h]))
  set a : ℝ := min (θ t) (θ t')
  set b : ℝ := max (θ t) (θ t')
  have hab : a < b := min_lt_max.2 hθne
  have hends : ∀ x, x = a ∨ x = b → x = θ t ∨ x = θ t' := fun x hx => by
    rcases hx with rfl | rfl
    exacts [min_choice _ _, max_choice _ _]
  have hrσ : ∀ x, x = a ∨ x = b → Γ' x ∈ range σ ∧ p (Γ' x) ∈ Subtype.val ⁻¹' S := fun x hx => by
    have : Γ' x ∈ range σ := by
      rw [hσr]
      rcases hends x hx with rfl | rfl
      · rw [hval t (left_mem_Icc.2 htt'.le)]
        exact mem_connectedComponentIn hS
      · rw [hval t' (right_mem_Icc.2 htt'.le)]
        exact hcomp
    obtain ⟨y, hy⟩ := this
    exact ⟨⟨y, hy⟩, hy ▸ (hσp y).symm ▸ y.2⟩
  have hne : ∀ x ∈ Ioo a b, x ≠ θ t ∧ x ≠ θ t' := fun x hx => by
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · exact (lt_max_iff.1 hx.2).elim (lt_irrefl _) fun h => (min_lt_iff.1 hx.1).elim
        (lt_irrefl _) fun h' => lt_asymm h h'
    · exact (lt_max_iff.1 hx.2).elim (fun h => (min_lt_iff.1 hx.1).elim
        (fun h' => lt_asymm h h') (lt_irrefl _)) (lt_irrefl _)
  have hmid : ∀ x ∈ Ioo a b, p (Γ' x) ∉ Subtype.val ⁻¹' S := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc θ.continuous.continuousOn
      (a := t) (b := t') (show x ∈ uIcc (θ t) (θ t') from Ioo_subset_Icc_self hx)
    rw [uIcc_of_le htt'.le] at hu
    rw [hval u hu]
    exact hfree u ⟨hu.1.lt_of_ne fun h => (hne _ hx).1 (by rw [h]),
      hu.2.lt_of_ne fun h => (hne _ hx).2 (by rw [h])⟩
  have hlen : b < a + 2 * π := by
    by_contra! hge
    have hexp : p (Γ' (a + 2 * π)) = p (Γ' a) := by
      rw [hΓ'p, hΓ'p, Circle.periodic_exp]
    rcases hge.eq_or_lt with h | h
    · have hΓab : Γ' a = Γ' b := by
        obtain ⟨ha₁, ha₂⟩ := hrσ a (.inl rfl)
        obtain ⟨hb₁, hb₂⟩ := hrσ b (.inr rfl)
        rw [← hsame _ ha₁ ha₂, ← hsame _ hb₁ hb₂]
        exact congrArg σ (Subtype.ext ((hexp.symm.trans (by rw [h])) : p (Γ' a) = p (Γ' b)))
      refine htt'.ne (hinj (left_mem_Icc.2 htt'.le) (right_mem_Icc.2 htt'.le) ?_)
      rw [← hval t (left_mem_Icc.2 htt'.le), ← hval t' (right_mem_Icc.2 htt'.le)]
      rcases le_total (θ t) (θ t') with hle' | hle'
      · simpa [a, b, min_eq_left hle', max_eq_right hle'] using hΓab
      · simpa [a, b, min_eq_right hle', max_eq_left hle'] using hΓab.symm
    · refine hmid (a + 2 * π) ⟨by linarith [Real.pi_pos], h⟩ ?_
      rw [hexp]
      exact (hrσ a (.inl rfl)).2
  -- back to parameters of period one
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hsc : ∀ x, p (Γ' (2 * π * x)) = e (Circle.exp (2 * π * x)) := fun x => hΓ'p _
  have hdiv : ∀ x, 2 * π * (x / (2 * π)) = x := fun x => mul_div_cancel₀ x h2π
  have hx : a / (2 * π) < b / (2 * π) := by gcongr
  have hx1 : b / (2 * π) < a / (2 * π) + 1 := by
    rw [div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ h2π, one_mul]
    exact hlen
  have hnullk : ∀ k : C(Circle, A),
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), k (Circle.exp (2 * π * s)) =
        e (Circle.exp (2 * π * (a / (2 * π) + 2 * s * (b / (2 * π) - a / (2 * π)))))) →
      (∀ s ∈ Icc (1 / 2 : ℝ) 1, (k (Circle.exp (2 * π * s)) : E) ∈ S) → k.Nullhomotopic := by
    intro k hk₁ hk₂
    -- the curve lifts
    let κ : ℝ → A := fun s => k (Circle.exp (2 * π * max (1 / 2) (min s 1)))
    have hκS : ∀ s, κ s ∈ (Subtype.val ⁻¹' S : Set A) := fun s =>
      hk₂ _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    let x : ℝ → ℝ := fun s => a + 2 * s * (b - a)
    let g : ℝ → W := fun s => if s ≤ 1 / 2 then Γ' (x s) else σ ⟨κ s, hκS s⟩
    have hxk : ∀ s ∈ Icc (0 : ℝ) (1 / 2), p (Γ' (x s)) = k (Circle.exp (2 * π * s)) := fun s hs => by
      rw [hk₁ s hs, ← hsc]
      congr 2
      simp only [x]
      field_simp
    have hjoin : Γ' (x (1 / 2)) = σ ⟨κ (1 / 2), hκS _⟩ := by
      have hb₀ : x (1 / 2) = b := by simp only [x]; ring
      obtain ⟨hb₁, hb₂⟩ := hrσ b (.inr rfl)
      rw [hb₀, ← hsame _ hb₁ hb₂]
      refine congrArg σ (Subtype.ext ?_)
      show p (Γ' b) = κ (1 / 2)
      rw [← hb₀, hxk _ (by norm_num)]
      simp only [κ]
      norm_num
    have hg : Continuous g := Continuous.if_le (hΓ'.comp (by fun_prop))
      (σ.continuous.comp ((k.continuous.comp (by fun_prop)).subtype_mk _)) continuous_id
      continuous_const fun s (hs : s = 1 / 2) => by rw [hs]; exact hjoin
    have hgk : ∀ s ∈ Icc (0 : ℝ) 1, p (g s) = k (Circle.exp (2 * π * s)) := fun s hs => by
      simp only [g]
      split_ifs with h
      · exact hxk s ⟨hs.1, h⟩
      · rw [hσp]
        simp only [κ, min_eq_left hs.2, max_eq_right (not_le.1 h).le]
    have hg01 : g 0 = g 1 := by
      obtain ⟨ha₁, ha₂⟩ := hrσ a (.inl rfl)
      have hx0 : x 0 = a := by simp [x]
      simp only [g]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), hx0,
        ← hsame _ ha₁ ha₂]
      refine congrArg σ (Subtype.ext ?_)
      show p (Γ' a) = κ 1
      rw [← hx0, hxk _ (by norm_num)]
      simp [κ]
      norm_num
    obtain ⟨k', hk', -, -⟩ := exists_circleMap_of_loop hg.continuousOn hg01
    have hcompk : (⟨p, hp.isCoveringMap.continuous⟩ : C(W, A)).comp k' = k := ContinuousMap.ext fun z => by
      obtain ⟨s, rfl⟩ := Port.surjective_exp_two_pi z
      show p (k' _) = _
      rw [hk' s s.2]
      exact hgk s s.2
    exact hcompk ▸ (Port.nullhomotopic_of_simplyConnectedSpace k').comp_right _
  obtain ⟨k, D, hki, hkn, hD, hDA, hDk, hkf, hlt⟩ := exists_lighter_circle hM hQA hfin c hc hcS hcn
    he ⟨U, hU, heU⟩ hx hx1
    (by rw [← hsc, hdiv]; exact (hrσ a (.inl rfl)).2)
    (by rw [← hsc, hdiv]; exact (hrσ b (.inr rfl)).2)
    (fun x hx' hxS => hmid (2 * π * x)
      ⟨by rw [← hdiv a]; exact mul_lt_mul_of_pos_left hx'.1 (by positivity),
        by rw [← hdiv b]; exact mul_lt_mul_of_pos_left hx'.2 (by positivity)⟩
      (by rw [mem_preimage, hsc]; exact hxS))
    hnullk
  exact absurd (hle k D hki hkn hD hDA hDk hkf) hlt.not_ge

end Manifold3.Hyperbolisation

end
