/-
The continuation of spinors along the chords of lifted curves.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroupExists

/-!
# The ends of chords

A spinor at the start of a lifted curve is continued, first by the field of short chords and then
along the chords of the curve, to a matrix that carries the standard frame to the direction of the
chord to the end of the curve.  This matrix, the chord end, belongs to the curve and its first
vector alone.  In a family of curves it is continuous after multiplication by the signs of the
frames of the first vectors in space, and the elements of the spin group move it.

## Main definitions

* `Skein.RogerYang.Classical.IsChordCurve ι p c v y`: the curve `y` with the lift `c`.
* `Skein.RogerYang.Classical.IsChordEnd ι p Φ Ψ c v M`: the chord ends.

## Main statements

* `Skein.RogerYang.Classical.IsChordEnd.unique`, `IsChordEnd.smul`, `exists_chordEnd_family`.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- Two continuous fields of matrices that carry one frame to the same frames and agree at one
point of a preconnected set agree on all of it. -/
theorem eqOn_of_carriesFrame {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {z₀ : ℍ} {d₀ : ℂ} (hd₀ : d₀ ≠ 0) {z : X → ℍ} {d : X → ℂ} {F F' : X → SL(2, ℝ)}
    (hF : ContinuousOn F K) (hF' : ContinuousOn F' K)
    (h : ∀ x ∈ K, CarriesFrame (F x) z₀ d₀ (z x) (d x))
    (h' : ∀ x ∈ K, CarriesFrame (F' x) z₀ d₀ (z x) (d x)) {x₀ : X} (hx₀ : x₀ ∈ K)
    (e : F x₀ = F' x₀) : EqOn F F' K := by
  have he : ContinuousOn (fun x => ((F x)⁻¹ * F' x) 0 0) K :=
    (show Continuous fun A : SL(2, ℝ) => A 0 0 from
      (continuous_apply 0).comp ((continuous_apply 0).comp
        continuous_induced_dom)).comp_continuousOn
      (hF.inv.mul hF')
  have hpm : ∀ x ∈ K, F' x = F x ∨ F' x = -F x := fun x hx =>
    (h' x hx).eq_or_eq_neg (h x hx) hd₀
  intro x hx
  rcases hpm x hx with e' | e'
  · exact e'.symm
  have hconst := hK.constant_of_mapsTo (T := ({1, -1} : Set ℝ)) (toFinite _).isDiscrete he
    (fun y hy => by rcases hpm y hy with e'' | e'' <;> simp [e'']) hx hx₀
  simp [e, e'] at hconst
  norm_num at hconst

/-- A continuous field of frames on a compact convex set is followed by a continuous field of
matrices through any given matrix at one point. -/
theorem exists_lift_through {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) {z : E → ℍ} {d : E → ℂ} (hz : ContinuousOn z K)
    (hd : ContinuousOn d K) (hd0 : ∀ x ∈ K, d x ≠ 0) {x₀ : E} (hx₀ : x₀ ∈ K) {z₀ : ℍ} {d₀ : ℂ}
    {A : SL(2, ℝ)} (hA : CarriesFrame A z₀ d₀ (z x₀) (d x₀)) :
    ∃ F : E → SL(2, ℝ), ContinuousOn F K ∧ F x₀ = A ∧
      ∀ x ∈ K, CarriesFrame (F x) z₀ d₀ (z x) (d x) := by
  obtain ⟨G, hG, h⟩ := exists_continuousOn_carriesFrame hK hconv hz hd hd0
  refine ⟨fun x => G x * (G x₀)⁻¹ * A, (hG.mul continuousOn_const).mul continuousOn_const,
    by simp, fun x hx => ?_⟩
  exact hA.mul ((h x₀ hx₀).inv.mul (h x hx))

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}

/-- The curve `y` on `[0, 1]` is differentiable with continuous velocity, starts with the vector
`v` and is lifted by `c`, which does not come back to its start. -/
structure IsChordCurve (ι : S → Sbar) (p : ℍ → S) (c : ℝ → ℍ)
    (v : PuncturedTangentBundle (𝓡 2) Sbar) (y : ℝ → Sbar) : Prop where
  /-- The curve is differentiable. -/
  mdiff : ∀ u ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) y u
  /-- The velocity is continuous. -/
  continuousOn_velocity : ContinuousOn (fun u =>
    (⟨y u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) y u (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar)) (Icc 0 1)
  /-- The first velocity. -/
  velocity_zero :
    (⟨y 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) y 0 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) = v.1
  /-- The lift is continuous. -/
  continuousOn_lift : ContinuousOn c (Icc 0 1)
  /-- The lift lies over the curve. -/
  proj : ∀ u ∈ Icc (0 : ℝ) 1, ι (p (c u)) = y u
  /-- The lift does not come back to its start. -/
  ne_start : ∀ u ∈ Ioc (0 : ℝ) 1, c u ≠ c 0

/-- The start of a chord curve is a lifted vector. -/
theorem IsChordCurve.mem {c : ℝ → ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar} {y : ℝ → Sbar}
    (h : IsChordCurve ι p c v y) : (c 0, v) ∈ tangentPoints ι p :=
  (h.proj 0 (left_mem_Icc.2 zero_le_one)).trans (congrArg Bundle.TotalSpace.proj h.velocity_zero)

/-- The matrix `M` ends the continuation of the spinor at the start along the short chord of the
time `ε` and then along the chords. -/
def HasChordLift (Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ)
    (Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)) (c : ℝ → ℍ)
    (v : PuncturedTangentBundle (𝓡 2) Sbar) (y : ℝ → Sbar) (ε : ℝ) (M : SL(2, ℝ)) : Prop :=
  ∃ F G : ℝ → SL(2, ℝ), ContinuousOn F (Icc 0 1) ∧ ContinuousOn G (Icc ε 1) ∧
    F 0 = Ψ (c 0, v) ∧ F 1 = G ε ∧ G 1 = M ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      CarriesFrame (F s) UpperHalfPlane.I Complex.I (c 0) (Φ (c 0) v y ε s)) ∧
    ∀ u ∈ Icc ε 1, CarriesFrame (G u) UpperHalfPlane.I Complex.I (c 0) (secantDir (c 0) (c u))

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A continuation is unique. -/
theorem HasChordLift.unique {c : ℝ → ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar} {y : ℝ → Sbar}
    {ε : ℝ} {M M' : SL(2, ℝ)} (hε : ε ≤ 1) (h : HasChordLift Φ Ψ c v y ε M)
    (h' : HasChordLift Φ Ψ c v y ε M') : M = M' := by
  obtain ⟨F, G, hF, hG, hF0, hF1, hG1, hFc, hGc⟩ := h
  obtain ⟨F', G', hF', hG', hF0', hF1', hG1', hFc', hGc'⟩ := h'
  have e := eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero hF hF' hFc hFc'
    (left_mem_Icc.2 zero_le_one) (hF0.trans hF0'.symm) (right_mem_Icc.2 zero_le_one)
  have e' := eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero hG hG' hGc hGc'
    (left_mem_Icc.2 hε) (by rw [← hF1, ← hF1', e]) (right_mem_Icc.2 hε)
  rwa [hG1, hG1'] at e'

/-- The matrix `M` is the chord end of the lifted curve `c` with the first vector `v`: the end of
the continuation for all small times. -/
def IsChordEnd (ι : S → Sbar) (p : ℍ → S)
    (Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ)
    (Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)) (c : ℝ → ℍ)
    (v : PuncturedTangentBundle (𝓡 2) Sbar) (M : SL(2, ℝ)) : Prop :=
  ∃ y, IsChordCurve ι p c v y ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasChordLift Φ Ψ c v y ε M

/-- A chord end carries the standard frame to the chord to the end of the curve. -/
theorem IsChordEnd.carries {c : ℝ → ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar}
    {M : SL(2, ℝ)} (h : IsChordEnd ι p Φ Ψ c v M) :
    CarriesFrame M UpperHalfPlane.I Complex.I (c 0) (secantDir (c 0) (c 1)) := by
  obtain ⟨y, -, hy⟩ := h
  obtain ⟨ε, ⟨F, G, -, -, -, -, hG1, -, hGc⟩, hε⟩ :=
    (hy.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact hG1 ▸ hGc 1 (right_mem_Icc.2 hε.2)

/-- A matrix that keeps the projection and commutes with the spinor at the start moves the
continuations to continuations for every curve over the moved lift. -/
theorem eventually_hasChordLift_smul (hΦ : IsChordField ι p D Φ) {T : SL(2, ℝ)}
    (hT : ∀ w, p (T • w) = p w) {c c' : ℝ → ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar}
    {y y' : ℝ → Sbar} (hy : IsChordCurve ι p c v y) (hy' : IsChordCurve ι p c' v y')
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, c' u = T • c u) (hTΨ : Ψ (T • c 0, v) = T * Ψ (c 0, v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ M, HasChordLift Φ Ψ c v y ε M →
      HasChordLift Φ Ψ c' v y' ε (T * M) := by
  classical
  let q : ℝ × ℝ := (0, 0)
  let q' : ℝ × ℝ := (1, 0)
  have hqq : q' ≠ q := by simp [q, q']
  let z : ℝ × ℝ → ℍ := fun x => if x = q then c 0 else c' 0
  let Y : ℝ × ℝ → ℝ → Sbar := fun x => if x = q then y else y'
  have hK : IsCompact ({q, q'} : Set (ℝ × ℝ)) := (toFinite _).isCompact
  have hd : DiscreteTopology ({q, q'} : Set (ℝ × ℝ)) := (toFinite _).isDiscrete.to_subtype
  have hzq : z q = c 0 := if_pos rfl
  have hzq' : z q' = c' 0 := if_neg hqq
  have hYq : Y q = y := if_pos rfl
  have hYq' : Y q' = y' := if_neg hqq
  obtain ⟨ε₀, hε₀, -, H⟩ := hΦ {q, q'} hK z (fun _ => v) Y 1 one_pos
    (continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology) continuousOn_const
    (fun x hx => by
      rcases (hx : x = q ∨ x = q') with e | e <;> rw [e]
      · rw [hzq]
        exact hy.mem
      · rw [hzq']
        exact hy'.mem)
    (fun x hx u hu => by
      rcases (hx : x = q ∨ x = q') with e | e <;> rw [e]
      · rw [hYq]
        exact hy.mdiff u hu
      · rw [hYq']
        exact hy'.mdiff u hu)
    (by
      have h1 : ({q, q'} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 =
          {q} ×ˢ Icc 0 1 ∪ {q'} ×ˢ Icc 0 1 := by
        rw [← union_prod, singleton_union]
      rw [h1]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod isClosed_Icc)
        (isClosed_singleton.prod isClosed_Icc)
      · refine (hy.continuousOn_velocity.comp continuousOn_snd fun x hx => hx.2).congr ?_
        rintro ⟨x, u⟩ ⟨hx, -⟩
        simp only [Function.comp_apply]
        rw [show x = q from hx, hYq]
      · refine (hy'.continuousOn_velocity.comp continuousOn_snd fun x hx => hx.2).congr ?_
        rintro ⟨x, u⟩ ⟨hx, -⟩
        simp only [Function.comp_apply]
        rw [show x = q' from hx, hYq'])
    (fun x hx => by
      rcases (hx : x = q ∨ x = q') with e | e <;> rw [e]
      · rw [hYq]
        exact hy.velocity_zero
      · rw [hYq']
        exact hy'.velocity_zero)
  filter_upwards [Ioc_mem_nhdsGT hε₀.1] with ε hε
  rintro M ⟨F, G, hF, hG, hF0, hF1, hG1, hFc, hGc⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨fun s => T * F s, fun u => T * G u, continuousOn_const.mul hF,
    continuousOn_const.mul hG, by simp [hF0, hc 0 h0, hTΨ], by simp [hF1], by simp [hG1],
    fun s hs => ?_, fun u hu => ?_⟩
  · refine (hFc s hs).mul ?_
    have := (H ε hε).2.2.1 q (Or.inl rfl) q' (Or.inr rfl) T hT
      (by rw [hzq, hzq', hc 0 h0]) rfl (fun δ hδ => ?_) s hs
    · rwa [hzq, hzq', hYq, hYq'] at this
    · have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (hε.2.trans hε₀.2)⟩
      rw [hYq, hYq', ← hy.proj δ hδ', ← hy'.proj δ hδ', hc δ hδ', hT]
  · refine (hGc u hu).mul ?_
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le.trans hu.1, hu.2⟩
    rw [hc 0 h0, hc u hu']
    exact carriesFrame_secantDir T _ _

/-- **The chord end is unique.** -/
theorem IsChordEnd.unique (hΦ : IsChordField ι p D Φ) {c : ℝ → ℍ}
    {v : PuncturedTangentBundle (𝓡 2) Sbar} {M M' : SL(2, ℝ)} (h : IsChordEnd ι p Φ Ψ c v M)
    (h' : IsChordEnd ι p Φ Ψ c v M') : M = M' := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ε, ⟨⟨h₁, h₂⟩, h₃⟩, hε⟩ := (((e.and e').and (eventually_hasChordLift_smul (Ψ := Ψ) hΦ
    (T := 1) (fun _ => by rw [one_smul]) hy hy' (fun _ _ => (one_smul _ _).symm)
    (by rw [one_smul, one_mul]))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  simpa using (h₃ M h₁).unique hε.2 h₂

/-- **The elements of the spin group move chord ends.** -/
theorem IsChordEnd.smul (hΦ : IsChordField ι p D Φ) {T : SL(2, ℝ)}
    (hT : T ∈ spinLifts ι p Ψ) {c c' : ℝ → ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar}
    {M : SL(2, ℝ)} (h : IsChordEnd ι p Φ Ψ c v M) (hc : ∀ u ∈ Icc (0 : ℝ) 1, c' u = T • c u) :
    IsChordEnd ι p Φ Ψ c' v (T * M) := by
  obtain ⟨y, hy, e⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hy' : IsChordCurve ι p c' v y :=
    { mdiff := hy.mdiff
      continuousOn_velocity := hy.continuousOn_velocity
      velocity_zero := hy.velocity_zero
      continuousOn_lift := ((continuous_const_smul T).comp_continuousOn
        hy.continuousOn_lift).congr hc
      proj := fun u hu => by rw [hc u hu, hT.1, hy.proj u hu]
      ne_start := fun u hu => by
        rw [hc u (Ioc_subset_Icc_self hu), hc 0 h0]
        exact fun e => hy.ne_start u hu (MulAction.injective T e) }
  refine ⟨y, hy', ?_⟩
  filter_upwards [e, eventually_hasChordLift_smul (Ψ := Ψ) hΦ hT.1 hy hy' hc
    (hT.2 _ hy.mem)] with ε h₁ h₂ using h₂ M h₁

/-- **The chord ends of a family.**  They are, up to the signs of the frames of the first vectors
in space, one continuous field of matrices. -/
theorem exists_chordEnd_family (hΨ : IsSpinor ι j N p D Ψ) (hΦ : IsChordField ι p D Φ)
    {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℝ → ℍ} {v : ℝ → PuncturedTangentBundle (𝓡 2) Sbar}
    {y : ℝ → ℝ → Sbar}
    (hc : ContinuousOn (fun q : ℝ × ℝ => c q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hv : ContinuousOn v (Icc a b)) (hy : ∀ x ∈ Icc a b, IsChordCurve ι p (c x) (v x) (y x))
    (hyc : ContinuousOn (fun q : ℝ × ℝ =>
      (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
      (Icc a b ×ˢ Icc 0 1)) :
    ∃ E : ℝ → SL(2, ℝ), ContinuousOn E (Icc a b) ∧ ∀ x ∈ Icc a b,
      IsChordEnd ι p Φ Ψ (c x) (v x)
        (signMatrix (seg (fun t => vectorFrame j N (v t)) a x) * E x) ∧
      CarriesFrame (E x) UpperHalfPlane.I Complex.I (c x 0) (secantDir (c x 0) (c x 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA : a ∈ Icc a b := left_mem_Icc.2 hab
  have hz : ContinuousOn (fun x => c x 0) (Icc a b) :=
    hc.comp (f := fun x : ℝ => (x, (0 : ℝ))) (by fun_prop) fun x hx => ⟨hx, h0⟩
  obtain ⟨ε₀, hε₀, hΦc, H⟩ := hΦ (Icc a b ×ˢ {0}) (isCompact_Icc.prod isCompact_singleton)
    (fun x => c x.1 0) (fun x => v x.1) (fun x => y x.1) 1 one_pos
    (hz.comp continuousOn_fst fun x hx => hx.1) (hv.comp continuousOn_fst fun x hx => hx.1)
    (fun x hx => (hy x.1 hx.1).mem) (fun x hx u hu => (hy x.1 hx.1).mdiff u hu)
    (hyc.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)
      fun q hq => ⟨hq.1.1, hq.2⟩)
    (fun x hx => (hy x.1 hx.1).velocity_zero)
  have hK : ∀ x ∈ Icc a b, (x, (0 : ℝ)) ∈ Icc a b ×ˢ ({0} : Set ℝ) := fun x hx => ⟨hx, rfl⟩
  have hsec : ∀ ε, 0 < ε → ∀ x ∈ Icc a b, ∀ u ∈ Icc ε 1, secantDir (c x 0) (c x u) ≠ 0 :=
    fun ε hε x hx u hu => secantDir_ne_zero ((hy x hx).ne_start u ⟨hε.trans_le hu.1, hu.2⟩)
  have hend : ∀ ε ∈ Ioc 0 ε₀, ∀ x ∈ Icc a b,
      Φ (c x 0) (v x) (y x) ε 1 = secantDir (c x 0) (c x ε) := fun ε hε x hx =>
    ((H ε hε).2.2.2 (fun q u => c q.1 u)
      (hc.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)
        fun q hq => ⟨hq.1.1, hq.2.1, hq.2.2.trans (hε.2.trans hε₀.2)⟩)
      (fun _ _ => rfl) (fun q hq u hu => (hy q.1 hq.1).proj u
        ⟨hu.1, hu.2.trans (hε.2.trans hε₀.2)⟩) (x, 0) (hK x hx)).2
  -- the lifts for one time
  have key : ∀ ε ∈ Ioc 0 ε₀, ∃ F G : ℝ × ℝ → SL(2, ℝ),
      ContinuousOn F (Icc a b ×ˢ Icc 0 1) ∧ ContinuousOn G (Icc a b ×ˢ Icc ε 1) ∧
      (∀ x ∈ Icc a b, F (x, 0) =
        signMatrix (seg (fun t => vectorFrame j N (v t)) a x) * Ψ (c x 0, v x)) ∧
      (∀ x ∈ Icc a b, F (x, 1) = G (x, ε)) ∧
      (∀ q ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, CarriesFrame (F q) UpperHalfPlane.I Complex.I (c q.1 0)
        (Φ (c q.1 0) (v q.1) (y q.1) ε q.2)) ∧
      ∀ q ∈ Icc a b ×ˢ Icc ε 1, CarriesFrame (G q) UpperHalfPlane.I Complex.I (c q.1 0)
        (secantDir (c q.1 0) (c q.1 q.2)) := by
    intro ε hε
    have hε1 : ε ≤ 1 := hε.2.trans hε₀.2
    obtain ⟨hne, hD0, -, -⟩ := H ε hε
    obtain ⟨F, hF, hFa, hFc⟩ := exists_lift_through
      (isCompact_Icc.prod isCompact_Icc) ((convex_Icc a b).prod (convex_Icc (0 : ℝ) 1))
      (z := fun q : ℝ × ℝ => c q.1 0) (d := fun q => Φ (c q.1 0) (v q.1) (y q.1) ε q.2)
      (hz.comp continuousOn_fst fun q hq => hq.1)
      (hΦc.comp (f := fun q : ℝ × ℝ => (((q.1, (0 : ℝ)), ε), q.2)) (by fun_prop)
        fun q hq => ⟨⟨hK _ hq.1, hε⟩, hq.2⟩)
      (fun q hq => hne (q.1, 0) (hK _ hq.1) q.2 hq.2) (x₀ := (a, 0)) ⟨hA, h0⟩
      (z₀ := UpperHalfPlane.I) (d₀ := Complex.I) (A := Ψ (c a 0, v a))
      (by
        have h' := hΨ.carries _ (hy a hA).mem
        rwa [← hD0 (a, 0) (hK a hA)] at h')
    obtain ⟨G, hG, hGa, hGc⟩ := exists_lift_through
      (isCompact_Icc.prod isCompact_Icc) ((convex_Icc a b).prod (convex_Icc ε 1))
      (z := fun q : ℝ × ℝ => c q.1 0) (d := fun q => secantDir (c q.1 0) (c q.1 q.2))
      (hz.comp continuousOn_fst fun q hq => hq.1)
      (continuousOn_secantDir (hz.comp continuousOn_fst fun q hq => hq.1)
        (hc.mono (prod_mono le_rfl (Icc_subset_Icc_left hε.1.le))))
      (fun q hq => hsec ε hε.1 q.1 hq.1 q.2 hq.2) (x₀ := (a, ε)) ⟨hA, left_mem_Icc.2 hε1⟩
      (z₀ := UpperHalfPlane.I) (d₀ := Complex.I) (A := F (a, 1))
      (by
        have h' := hFc (a, 1) ⟨hA, h1⟩
        rwa [hend ε hε a hA] at h')
    refine ⟨F, G, hF, hG, fun x hx => ?_, ?_, hFc, hGc⟩
    · have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
      have hρ : Continuous fun t : ℝ => max a (min b t) := by fun_prop
      have hmem : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t =>
        ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      have hid : ∀ t ∈ Icc a b, max a (min b t) = t := fun t ht => by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      have hl : IsFrameLiftOn (fun t => c t 0) (fun t => D (c t 0, v t)) a x
          (F (x, 0) * (F (a, 0))⁻¹) := by
        refine ⟨fun t => F (max a (min b t), 0) * (F (a, 0))⁻¹,
          (hF.comp_continuous (hρ.prodMk continuous_const) fun t => ⟨hmem t, h0⟩).mul
            continuous_const, by simp, by simp [hid x hx], fun t ht => ?_⟩
        simp only [hid t (hsub ht)]
        have e₁ := hFc (a, 0) ⟨hA, h0⟩
        have e₂ := hFc (t, 0) ⟨hsub ht, h0⟩
        rw [hD0 (a, 0) (hK a hA)] at e₁
        rw [hD0 (t, 0) (hK t (hsub ht))] at e₂
        exact e₁.inv.mul e₂
      have h := hΨ.along (fun t => (c t 0, v t)) a x hx.1 ((hz.mono hsub).prodMk (hv.mono hsub))
        (fun t ht => (hy t (hsub ht)).mem) _ hl
      rw [h, hFa, mul_assoc (signMatrix _), inv_mul_cancel_right, ← mul_assoc, ← map_mul,
        Int.units_mul_self, map_one, one_mul]
    · refine eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero
        (z := fun x => c x 0) (d := fun x => secantDir (c x 0) (c x ε))
        (hF.comp (f := fun x : ℝ => (x, (1 : ℝ))) (by fun_prop) fun x hx => ⟨hx, h1⟩)
        (hG.comp (f := fun x : ℝ => (x, ε)) (by fun_prop)
          fun x hx => ⟨hx, left_mem_Icc.2 hε1⟩)
        (fun x hx => ?_) (fun x hx => hGc (x, ε) ⟨hx, left_mem_Icc.2 hε1⟩) hA hGa.symm
      have h' := hFc (x, 1) ⟨hx, h1⟩
      rwa [hend ε hε x hx] at h'
  obtain ⟨F₀, G₀, hF₀, hG₀, hF₀0, hF₀1, hF₀c, hG₀c⟩ := key ε₀ (right_mem_Ioc.2 hε₀.1)
  refine ⟨fun x => G₀ (x, 1), hG₀.comp (f := fun x : ℝ => (x, (1 : ℝ))) (by fun_prop)
    fun x hx => ⟨hx, right_mem_Icc.2 hε₀.2⟩, fun x hx => ⟨⟨y x, hy x hx, ?_⟩,
      hG₀c (x, 1) ⟨hx, right_mem_Icc.2 hε₀.2⟩⟩⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀.1] with ε hε
  obtain ⟨F, G, hF, hG, hF0, hF1, hFc, hGc⟩ := key ε hε
  set σ := seg (fun t => vectorFrame j N (v t)) a x
  have hG' : ContinuousOn (fun u => G (x, u)) (Icc ε 1) :=
    hG.comp (f := fun u : ℝ => (x, u)) (by fun_prop) fun u hu => ⟨hx, hu⟩
  -- the end does not depend on the time
  have hGG : G (x, 1) = G₀ (x, 1) := by
    obtain ⟨R, hR, hR0, hRc⟩ := exists_lift_through
      (isCompact_Icc.prod isCompact_Icc) ((convex_Icc ε ε₀).prod (convex_Icc (0 : ℝ) 1))
      (z := fun _ : ℝ × ℝ => c x 0) (d := fun q => Φ (c x 0) (v x) (y x) q.1 q.2)
      continuousOn_const
      (hΦc.comp (f := fun q : ℝ × ℝ => (((x, (0 : ℝ)), q.1), q.2)) (by fun_prop)
        fun q hq => ⟨⟨hK x hx, hε.1.trans_le hq.1.1, hq.1.2⟩, hq.2⟩)
      (fun q hq => (H q.1 ⟨hε.1.trans_le hq.1.1, hq.1.2⟩).1 (x, 0) (hK x hx) q.2 hq.2)
      (x₀ := (ε, 0)) ⟨left_mem_Icc.2 hε.2, h0⟩ (z₀ := UpperHalfPlane.I) (d₀ := Complex.I)
      (A := F (x, 0)) (hFc (x, 0) ⟨hx, h0⟩)
    have hside : ∀ {δ} (_ : δ ∈ Icc ε ε₀) {Q : ℝ × ℝ → SL(2, ℝ)},
        ContinuousOn Q (Icc a b ×ˢ Icc (0 : ℝ) 1) →
        (∀ q ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, CarriesFrame (Q q) UpperHalfPlane.I Complex.I (c q.1 0)
          (Φ (c q.1 0) (v q.1) (y q.1) δ q.2)) →
        R (δ, 0) = Q (x, 0) → R (δ, 1) = Q (x, 1) := fun {δ} hδ {Q} hQ hQc e =>
      eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero
        (hR.comp (f := fun s : ℝ => (δ, s)) (by fun_prop) fun s hs => ⟨hδ, hs⟩)
        (hQ.comp (f := fun s : ℝ => (x, s)) (by fun_prop) fun s hs => ⟨hx, hs⟩)
        (fun s hs => hRc (δ, s) ⟨hδ, hs⟩) (fun s hs => hQc (x, s) ⟨hx, hs⟩) h0 e h1
    have hRD : ∀ δ ∈ Icc ε ε₀, R (δ, 0) = F (x, 0) := fun δ hδ =>
      eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero
        (z := fun _ => c x 0) (d := fun _ => D (c x 0, v x))
        (hR.comp (f := fun δ : ℝ => (δ, (0 : ℝ))) (by fun_prop) fun δ hδ => ⟨hδ, h0⟩)
        (continuousOn_const (c := F (x, 0)))
        (fun δ hδ => by
          have h' := hRc (δ, 0) ⟨hδ, h0⟩
          rwa [(H δ ⟨hε.1.trans_le hδ.1, hδ.2⟩).2.1 (x, 0) (hK x hx)] at h')
        (fun δ _ => by
          have h' := hFc (x, 0) ⟨hx, h0⟩
          rwa [(H ε hε).2.1 (x, 0) (hK x hx)] at h')
        (left_mem_Icc.2 hε.2) hR0 hδ
    have e₀ : G (x, ε₀) = G₀ (x, ε₀) := by
      rw [← hF₀1 x hx, ← hside (right_mem_Icc.2 hε.2) hF₀ hF₀c
        (by rw [hRD ε₀ (right_mem_Icc.2 hε.2), hF0 x hx, hF₀0 x hx])]
      refine eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero
        (z := fun _ => c x 0) (d := fun δ => secantDir (c x 0) (c x δ))
        (hG'.mono (Icc_subset_Icc_right hε₀.2))
        (hR.comp (f := fun δ : ℝ => (δ, (1 : ℝ))) (by fun_prop) fun δ hδ => ⟨hδ, h1⟩)
        (fun δ hδ => hGc (x, δ) ⟨hx, hδ.1, hδ.2.trans hε₀.2⟩) (fun δ hδ => ?_)
        (left_mem_Icc.2 hε.2) ?_ (right_mem_Icc.2 hε.2)
      · have h' := hRc (δ, 1) ⟨hδ, h1⟩
        rwa [hend δ ⟨hε.1.trans_le hδ.1, hδ.2⟩ x hx] at h'
      · rw [← hF1 x hx]
        exact (hside (left_mem_Icc.2 hε.2) hF hFc hR0).symm
    exact eqOn_of_carriesFrame isPreconnected_Icc Complex.I_ne_zero
      (hG'.mono (Icc_subset_Icc_left hε.2))
      (hG₀.comp (f := fun u : ℝ => (x, u)) (by fun_prop) fun u hu => ⟨hx, hu⟩)
      (fun u hu => hGc (x, u) ⟨hx, hε.2.trans hu.1, hu.2⟩) (fun u hu => hG₀c (x, u) ⟨hx, hu⟩)
      (left_mem_Icc.2 hε₀.2) e₀ (right_mem_Icc.2 hε₀.2)
  refine ⟨fun s => signMatrix σ * F (x, s), fun u => signMatrix σ * G (x, u),
    continuousOn_const.mul
      (hF.comp (f := fun s : ℝ => (x, s)) (by fun_prop) fun s hs => ⟨hx, hs⟩),
    continuousOn_const.mul hG', ?_, by simp [hF1 x hx], by simp [hGG],
    fun s hs => carriesFrame_signMatrix_mul σ (hFc (x, s) ⟨hx, hs⟩),
    fun u hu => carriesFrame_signMatrix_mul σ (hGc (x, u) ⟨hx, hu⟩)⟩
  beta_reduce
  rw [hF0 x hx, ← mul_assoc, ← map_mul, Int.units_mul_self, map_one, one_mul]

end Skein.RogerYang.Classical
