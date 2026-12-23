/-
The exact field of a manifold with a Heegaard plug in a given frame.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatBall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames

/-!
# The exact field in a given frame

The one-forms of an ellipsoid with a plug and a frame with the right lengths give an exact field.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsTurnedTube`: tubes in coordinates that turn along the orbit.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_realisation`: this field.
-/

open Complex Filter Manifold Metric Module Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The tube `L` is about the image of the orbit of `R`, in coordinates that turn a number of times
along the orbit. -/
structure IsTurnedTube (f : X → M) {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x} (R : LinearTube e)
    {F : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (L : LinearTube F) : Prop where
  period_eq : L.period = R.period
  apply_zero (t : ℝ) : L (t, 0) = f (R (t, 0))
  shear_eq_zero (t : ℝ) : L.shear t = 0
  exists_rotation_eq : ∃ k : ℤ, ∀ t, L.rotation t = R.rotation t + 2 * π * k / R.period

/-- Off the handles the field is the vector whose scalar product is the one-form. -/
theorem IsUnitAt.field_eq {G : ExactField o} {x : M} (h : IsUnitAt G.form η G.frame x) :
    G.field x = fun k => η x fun _ => G.frame k x := by
  refine funext fun k => ?_
  have h1 := (G.extDeriv_apply x (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)).symm.trans
    (h.extDeriv_apply _ _)
  have h2 : (Pi.single (k + 1) (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single (k + 2) 1 = Pi.single k 1 := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [cross_apply]
  rwa [h2, dotProduct_single_one, dotProduct_single_one] at h1

/-- A frame of the ellipsoid that is carried by a chart fits to both one-forms, if the chart
respects them. -/
theorem Ellipsoid.isUnitAt_pushedFrame (E : Ellipsoid o' T) {f : OpenPartialHomeomorph X M} {x : X}
    (hx : x ∈ f.source) (hη : pullback (𝓡 3) (𝓡 3) f η x = E.coform x)
    (hα : pullback (𝓡 3) (𝓡 3) f (extDeriv (𝓡 3) α) x = extDeriv (𝓡 3) E.form x) :
    (∀ k, (η (f x) fun _ => pushedFrame (𝓡 3) (𝓡 3) f E.frame k (f x)) = E.field x k) ∧
      IsUnitAt α η (pushedFrame (𝓡 3) (𝓡 3) f E.frame) (f x) := by
  have h1 (k : Fin 3) : (η (f x) fun _ => pushedFrame (𝓡 3) (𝓡 3) f E.frame k (f x)) =
      E.field x k := by
    rw [pushedFrame_apply hx]
    refine Eq.trans ?_ ((congrArg (fun A => A ![E.frame k x]) hη).trans
      (ofFrame_apply_frame E.isFrame _ k x))
    rw [pullback_apply]
    refine congrArg (η (f x)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  have h2 (a : Fin 3 → ℝ) : mfderiv (𝓡 3) (𝓡 3) f x (∑ k, a k • E.frame k x) =
      ∑ k, a k • mfderiv (𝓡 3) (𝓡 3) f x (E.frame k x) :=
    (map_sum (mfderiv (𝓡 3) (𝓡 3) f x) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_smul _ (a k) (E.frame k x))
  refine ⟨h1, fun a b => ?_, ?_⟩
  · simp only [h1]
    simp only [pushedFrame_apply hx]
    refine Eq.trans ?_ ((congrArg (fun A => A ![∑ k, a k • E.frame k x, ∑ k, b k • E.frame k x])
      hα).trans (E.extDeriv_apply x a b))
    rw [pullback_apply]
    refine congrArg (extDeriv (𝓡 3) α (f x)) (funext fun i => ?_)
    fin_cases i
    exacts [(h2 a).symm, (h2 b).symm]
  · simp only [h1]
    exact E.dotProduct_self x

/-- In the plug the second one-form is the differential of the time. -/
theorem IsPlugPair.coform_apply (h : IsPlugPair E P u α η) {x : M} (hx : x ∈ core β P.outer)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (η x fun _ => v) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v) := by
  rw [h.coform_core x hx]
  refine Eq.trans (congrArg (differential (𝓡 3) P.time x) (funext fun i => ?_))
    (differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) v)
  rw [Subsingleton.elim i 0]
  rfl

/-- **The exact field in a given frame** with the right lengths. -/
theorem IsPlugPair.exists_realisation (h : IsPlugPair E P u α η)
    {F : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hF : IsPositiveFrame o F) {H : Set M}
    {thin : Set (S × ℝ)} (hH : IsClosed H)
    (hHc : H ⊆ interior (core β P.outer) ∩ P.time ⁻¹' Ioo (3 / 4) (9 / 4))
    (hHs : P.strip.source ∩ P.strip ⁻¹' H ⊆ thin) (hu : ∀ x ∉ H, IsUnitAt α η F x)
    (ho : ∀ x ∈ P.outer.source, x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3) → P.outer x ∉ H ∧
      HasSameLengths (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) F (P.outer x))
    (hs : ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → q ∉ thin → ∀ w : ℂ,
      TurnsTo η F (P.strip q)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ))))
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ^ 2 = 2 * u * r ^ 3)
    (hz : ∀ i, ∀ f ∈ ({P.lower i, P.upper i} : Set (OpenPartialHomeomorph (ℂ × ℝ) M)), ∀ p : ℂ × ℝ,
      ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2 → p ∈ f.source ∧ f p ∈ H ∧ ∀ k, F k (f p) =
        (r / ρ) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k))
    {short long : LinearTube F} (hS : IsTurnedTube P.outer E.short short)
    (hL : IsTurnedTube P.outer E.long long)
    (hS' : ∀ p, ‖p.2‖ < short.radius → short p ∉ H ∧
      (fun k => η (short p) fun _ => F k (short p)) = ![1, 0, 0])
    (hL' : ∀ p, ‖p.2‖ < long.radius → long p ∉ H ∧
      (fun k => η (long p) fun _ => F k (long p)) = ![1, 0, 0]) :
    ∃ R : Realisation E P u thin, R.frame = F ∧ R.handles = H ∧ R.short.radius = short.radius ∧
      ∀ p, R.short p = short p := by
  obtain ⟨G, rfl, rfl⟩ := exists_exactField hF h.isSmoothForm
  -- the field off the handles
  have hG (x : M) (hx : x ∉ H) : G.field x = fun k => η x fun _ => G.frame k x := by
    exact (hu x hx).field_eq
  have hGu (x : M) (hx : x ∉ H) (v : Fin 3 → ℝ) :
      (η x fun _ => G.vector v x) = G.field x ⬝ᵥ v :=
    (form_sum_smul η G.frame x v).trans (by rw [hG x hx])
  have hz' (i : Fin g) (f) (hf : f ∈ ({P.lower i, P.upper i} : Set _)) (p : ℂ × ℝ)
      (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2) : p ∈ f.source ∧
        extDeriv (𝓡 3) G.form (f p) = u • extDeriv (𝓡 3) P.form (f p) ∧ ∀ k, G.frame k (f p) =
          (r / ρ) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) :=
    ⟨(hz i f hf p hp).1, h.extDeriv_core (hHc (hz i f hf p hp).2.1).1,
      (hz i f hf p hp).2.2⟩
  choose lower hlf hl using fun i => exists_isFlatZero (r := r) (ρ := ρ) (u := u) (σ := -1) G
    (P.isSmoothChart_lower i) P.isSmoothForm (fun p hp v => (P.form_lower i p hp v).trans (by ring))
    hr hρ hρr (hz' i _ (.inl rfl))
  choose upper huf hup using fun i => exists_isFlatZero (r := r) (ρ := ρ) (u := u) (σ := 1) G
    (P.isSmoothChart_upper i) P.isSmoothForm (fun p hp v => (P.form_upper i p hp v).trans (by ring))
    hr hρ hρr (hz' i _ (.inr rfl))
  refine ⟨{ toExactField := G
            handles := H
            short := short
            long := long
            scale := ρ
            size := r
            lower := lower
            upper := upper
            form_core := fun x hx v => ?_
            form_outer := fun x hx v => ?_
            leftMul_outer := fun x hx hx' w => ?_
            leftMul_strip := fun q hq ht hqt w => ?_
            isClosed_handles := hH
            handles_subset := hHc
            strip_preimage_handles := hHs
            dotProduct_self := fun x _ hxH => ?_
            mfderiv_time := fun x hx hxH v => (h.coform_apply hx _).symm.trans (hGu x hxH v)
            scale_pos := hρ
            size_pos := hr
            isFlatZero_lower := fun i => neg_neg (1 : ℝ) ▸ hlf i
            isFlatZero_upper := huf
            lower_apply := hl
            upper_apply := hup
            balls_subset := fun i => ?_
            short_apply := hS.apply_zero
            long_apply := hL.apply_zero
            field_short := fun p hp => (hG _ (hS' p hp).1).trans (hS' p hp).2
            field_long := fun p hp => (hG _ (hL' p hp).1).trans (hL' p hp).2
            short_period := hS.period_eq.trans E.short_period
            long_period := hL.period_eq.trans E.long_period
            short_shear := hS.shear_eq_zero
            long_shear := hL.shear_eq_zero
            short_rotation := ?_
            long_rotation := ?_ }, rfl, rfl, rfl, fun _ => rfl⟩
  · have h1 : differential (𝓡 3) P.time x (fun _ => v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v) := by
      rw [← h.coform_apply hx v, h.coform_core x hx]
    rw [h.form_core x hx, ← h1]
    rfl
  · have hx' : x ∈ P.outer.source := by
      rw [P.outer_source]
      exact fun h => hx (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num))) h)
    exact (pullback_apply P.outer G.form x fun _ => v).symm.trans
      (congrArg (fun A => A fun _ => v) (h.form_outer x hx'))
  · obtain ⟨hxH, hl⟩ := ho x hx hx'
    obtain ⟨h1, h2⟩ := E.isUnitAt_pushedFrame hx (h.coform_outer x hx) (h.extDeriv_outer hx)
    have hp := P.isSmoothChart_outer.isLocalFrameOn_pushedFrame
      (E.isFrame.mono (subset_univ P.outer.source)) subset_rfl
    have hx2 := mem_image_of_mem P.outer hx
    intro D
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) P.outer x
    have hA (a : Fin 3 → ℝ) : A (E.vector a x) =
        ∑ k, a k • pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (P.outer x) := by
      simp only [pushedFrame_apply hx]
      exact (map_sum A _ _).trans (Finset.sum_congr rfl fun k _ => map_smul A (a k) _)
    have hw : A w.2 = A (E.vector (E.coord x w.2) x) := congrArg A (E.vector_coord x w.2).symm
    -- the turn of a vector
    have h3 : TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) (P.outer x) (A w.2)
        (A (E.vector (E.field x ⨯₃ E.coord x w.2) x)) := by
      refine ⟨E.coord x w.2, hw.trans (hA _), ?_⟩
      rw [hA, funext h1]
    obtain ⟨b, h4, h5⟩ := hl.turnsTo hp hx2 G.isFrame (mem_univ _) h2 (hu _ hxH) h3
    rw [← hG _ hxH] at h5
    have h6 : A w.2 = G.vector b (P.outer x) := h4
    have h7 : G.field (P.outer x) ⬝ᵥ b = E.field x ⬝ᵥ E.coord x w.2 := by
      rw [← hGu _ hxH, ← h6, ← funext h1, ← form_sum_smul, ← hA]
      exact congrArg (fun v => η (P.outer x) fun _ => v) hw
    have h8 : A (E.vector (E.field x) x) = G.vector (G.field (P.outer x)) (P.outer x) := by
      have h8 := hl.sum_form_smul (η := η) hp hx2 G.isFrame (mem_univ _)
      simp only [h1] at h8
      rw [hA, h8, hG _ hxH]
      rfl
    have h9 (r : ℝ) (a b : Fin 3 → ℝ) :
        E.vector (r • a + b) x = r • E.vector a x + E.vector b x := by
      simp only [← E.coord_symm_apply, map_add, map_smul]
    have h10 (r : ℝ) (a b : Fin 3 → ℝ) : G.vector (r • a + b) (P.outer x) =
        r • G.vector a (P.outer x) + G.vector b (P.outer x) := by
      simp only [← G.coord_symm_apply, map_add, map_smul]
    rw [E.leftMul_eq]
    refine (G.leftMul_eq (P.outer x) (w.1, A w.2)).trans (Prod.ext ?_ ?_)
    · simp only [h6, G.coord_vector, h7]
      rfl
    · simp only [h6, G.coord_vector, h10, h9]
      refine Eq.trans ?_ ((map_add A _ _).trans
        (congrArg₂ (· + ·) (map_smul A w.1 (E.vector (E.field x) x)) rfl)).symm
      exact congrArg₂ (fun a b => w.1 • a + b) h8.symm h5.symm
  · have hqH : P.strip q ∉ H := fun h => hqt (hHs ⟨hq, h⟩)
    obtain ⟨v, h1, h2⟩ := hs q hq ht hqt w
    have h3 := (hGu _ hqH v).symm.trans
      ((congrArg (fun v => η (P.strip q) fun _ => v) h1.symm).trans
        ((h.coform_apply (interior_subset (P.strip_target (P.strip.map_source hq))) _).trans
          (P.mfderiv_time_strip hq (w, 0))))
    intro D
    have h4 : D w = G.vector v (P.strip q) := h1
    rw [G.leftMul_eq, h4, G.coord_vector, h3, neg_zero, zero_smul, zero_add, hG _ hqH]
    exact congrArg (Prod.mk 0) h2.symm
  · rw [hG x hxH]
    exact (hu x hxH).dotProduct_self
  · have h1 (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) :
        ‖(r • p).1‖ ^ 2 + (r • p).2 ^ 2 < r ^ 2 := by
      rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr.le, smul_eq_mul]
      nlinarith [pow_pos hr 2]
    rintro y (hy | hy)
    · obtain ⟨p, hp, rfl⟩ := (lower i).image_source_eq_target ▸ hy
      rw [(hl i p hp).2]
      exact (hz i _ (.inl rfl) _ (h1 p ((Set.ext_iff.1 (hlf i).source_eq p).1 hp))).2.1
    · obtain ⟨p, hp, rfl⟩ := (upper i).image_source_eq_target ▸ hy
      rw [(hup i p hp).2]
      exact (hz i _ (.inr rfl) _ (h1 p ((Set.ext_iff.1 (huf i).source_eq p).1 hp))).2.1
  · obtain ⟨k, hk⟩ := E.short_rotation
    obtain ⟨l, hl⟩ := hS.exists_rotation_eq
    refine ⟨k + l, fun t => ?_⟩
    rw [hl, hk, E.short_period]
    push_cast
    ring
  · obtain ⟨k, hk⟩ := E.long_rotation
    obtain ⟨l, hl⟩ := hL.exists_rotation_eq
    refine ⟨k + l, fun t => ?_⟩
    rw [hl, hk, E.long_period]
    push_cast
    ring

end SeibergWitten.HeegaardPlug
