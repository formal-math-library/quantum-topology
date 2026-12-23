import Canon.Skein.SLn.Web
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Turning the framing of a web at one point

Let a web be given by circles and edges, and let `Y` be a field of tangent vectors near a point
`p₀` which is independent of the velocity and the framing wherever the web passes through `p₀`.
The framing is turned, by a homotopy that changes it only near `p₀`, to a framing that is `Y` at
`p₀`.

## Main results

* `Skein.continuousWithinAt_fibre_combination`: combinations of continuous lifts of a map to a
  vector bundle are continuous.
* `Skein.exists_nhds_linearIndependent_family`: independence persists in families.
* `Skein.FramedWeb.exists_deformation_turn`: the homotopy of the framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Module

noncomputable section

namespace Skein

section Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- A linear combination, with continuous coefficients, of two continuous lifts of one map to a
vector bundle is continuous. -/
theorem continuousWithinAt_fibre_combination {α : Type*} [TopologicalSpace α] {p : α → B}
    {f g : ∀ t, V (p t)} {a b : α → ℝ} {s : Set α} {t₀ : α}
    (hf : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (f t)) s t₀)
    (hg : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (g t)) s t₀)
    (ha : ContinuousWithinAt a s t₀) (hb : ContinuousWithinAt b s t₀) :
    ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (a t • f t + b t • g t)) s t₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hf hg ⊢
  refine ⟨hf.1, ((ha.smul hf.2).add (hb.smul hg.2)).congr_of_eventuallyEq ?_ ?_⟩
  · have hp : ∀ᶠ t in 𝓝[s] t₀, p t ∈ (trivializationAt F V (p t₀)).baseSet :=
      hf.1.preimage_mem_nhdsWithin
        ((trivializationAt F V (p t₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V (p t₀)))
    filter_upwards [hp] with t ht
    have hl := (trivializationAt F V (p t₀)).linear ℝ ht
    simp only [hl.map_add, hl.map_smul]
    rfl
  · have hl := (trivializationAt F V (p t₀)).linear ℝ (mem_baseSet_trivializationAt F V (p t₀))
    simp only [hl.map_add, hl.map_smul]
    rfl

/-- Linear independence in a fibre is linear independence in a trivialisation. -/
theorem linearIndependent_trivializationAt_iff {b₀ b : B}
    (hb : b ∈ (trivializationAt F V b₀).baseSet) {m : ℕ} {v : Fin m → V b} :
    LinearIndependent ℝ (fun i => (trivializationAt F V b₀ ⟨b, v i⟩).2) ↔
      LinearIndependent ℝ v :=
  ((trivializationAt F V b₀).linearEquivAt ℝ b hb).toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)

/-- Independence of three continuous lifts of one map to a vector bundle persists near a point. -/
theorem eventually_linearIndependent_fibre [FiniteDimensional ℝ F] {α : Type*}
    [TopologicalSpace α] {p : α → B} {f g h : ∀ t, V (p t)} {s : Set α} {t₀ : α}
    (hf : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (f t)) s t₀)
    (hg : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (g t)) s t₀)
    (hh : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (h t)) s t₀)
    (hind : LinearIndependent ℝ ![f t₀, g t₀, h t₀]) :
    ∀ᶠ t in 𝓝[s] t₀, LinearIndependent ℝ ![f t, g t, h t] := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hf hg hh
  set e := trivializationAt F V (p t₀)
  set r : ∀ t, Fin 3 → F := fun t i => (e ⟨p t, ![f t, g t, h t] i⟩).2 with hr
  have hc : ContinuousWithinAt r s t₀ := continuousWithinAt_pi.2 fun i => by
    fin_cases i
    exacts [hf.2, hg.2, hh.2]
  have h0 : r t₀ ∈ {x : Fin 3 → F | LinearIndependent ℝ x} :=
    (linearIndependent_trivializationAt_iff (mem_baseSet_trivializationAt F V (p t₀))).2 hind
  have hp : ∀ᶠ t in 𝓝[s] t₀, p t ∈ e.baseSet :=
    hf.1.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (p t₀)))
  filter_upwards [hc.preimage_mem_nhdsWithin
    (isOpen_setOfPred_linearIndependent.mem_nhds h0), hp] with t ht hpt
  exact (linearIndependent_trivializationAt_iff hpt).1 ht

omit [NormedSpace ℝ F] [∀ b, Module ℝ (V b)] [VectorBundle ℝ F V] in
/-- A constant vector of a trivialisation is a continuous field on its domain. -/
theorem continuousOn_trivialization_symm (b₀ : B) (w : F) :
    ContinuousOn (fun b => TotalSpace.mk' F b ((trivializationAt F V b₀).symm b w))
      (trivializationAt F V b₀).baseSet :=
  (trivializationAt F V b₀).continuousOn_symm.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hb => ⟨hb, trivial⟩

end Bundle

/-- From three independent vectors, a combination of the first two that is not zero is independent
of the third. -/
theorem linearIndependent_pair_combination {X : Type*} [AddCommGroup X] [Module ℝ X] {y v f : X}
    (h : LinearIndependent ℝ ![y, v, f]) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    LinearIndependent ℝ ![v, a • f + b • y] := by
  refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
  have h3 := Fintype.linearIndependent_iff.1 h ![z * b, x, z * a]
    (by rw [Fin.sum_univ_three]; simp [← hxz, smul_add, smul_smul]; abel)
  have hx : x = 0 := by simpa using h3 1
  refine ⟨hx, ?_⟩
  rcases hab with ha | hb
  · exact (mul_eq_zero.1 (by simpa using h3 2)).resolve_right ha
  · exact (mul_eq_zero.1 (by simpa using h3 0)).resolve_right hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The velocities of a smooth family of curves form a continuous lift of the family. -/
theorem continuousOn_curveVelocity_family
    {F : ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 p.2).proj)
      (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ => (⟨(F p.1 p.2).proj, curveVelocity (F p.1) s p.2⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (univ ×ˢ s) := by
  have h1 : Continuous fun p : ℝ × ℝ =>
      (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))
  refine ((hF.continuousOn_tangentMapWithin (by simp)
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_univ.prod hs))).comp h1.continuousOn
      fun q hq => hq).congr fun q hq => ?_
  obtain ⟨u, t⟩ := q
  have hι : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (u, r)) s t
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const u t).prodMk (hasFDerivAt_id t)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hh := (((hF (u, t) hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t hι
    fun r hr => ⟨trivial, hr⟩).mfderivWithin (hs t hq.2).uniqueMDiffWithinAt
  exact congrArg (fun v : E × ℝ =>
    (⟨(F u t).proj, v⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)))
    (congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1) hh)

/-- The velocity of a periodic curve is periodic. -/
theorem curveVelocity_add_one {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : IsFramedCurve F univ) (hper : ∀ t, F (t + 1) = F t) (t : ℝ) :
    @Eq (E × ℝ) (curveVelocity F univ (t + 1)) (curveVelocity F univ t) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (F r).proj) (t + 1) :=
    ((contMDiffOn_univ.1 hF.1) _).mdifferentiableAt (by simp)
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 1) t
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).add_const (1 : ℝ)).hasMFDerivAt
  have hh := (hd.hasMFDerivAt.comp t ht).mfderiv
  have hfun : (fun r => (F r).proj) ∘ (fun r : ℝ => r + 1) = fun r => (F r).proj :=
    funext fun r => congrArg TotalSpace.proj (hper r)
  rw [hfun] at hh
  unfold curveVelocity
  simp only [mfderivWithin_univ]
  exact (congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1) hh).symm

variable [FiniteDimensional ℝ E] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The framed point with the framing moved towards a field `Y` by the fraction `η`. -/
def turnFraming (η : S × ℝ → ℝ) (Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  ⟨x.proj, (1 - η x.proj) • x.2 + η x.proj • Y x.proj⟩

variable {Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- Where the fraction vanishes the framing is kept. -/
theorem turnFraming_of_eq_zero {η : S × ℝ → ℝ} {x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : η x.proj = 0) : turnFraming η Y x = x := by
  simp [turnFraming, hx]

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- Where the fraction is `1` the framing becomes the field. -/
theorem turnFraming_of_eq_one {η : S × ℝ → ℝ} {x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : η x.proj = 1) : turnFraming η Y x = ⟨x.proj, Y x.proj⟩ := by
  simp [turnFraming, hx]

omit [FiniteDimensional ℝ E] in
/-- Turning by a continuous fraction keeps continuity. -/
theorem continuousOn_turnFraming {α : Type*} [TopologicalSpace α] {r : α → ℝ}
    {F : α → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {K : Set α} {η : S × ℝ → ℝ}
    {V₀ : Set (S × ℝ)} (hV₀ : IsOpen V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀) (hη : Continuous η)
    (hsupp : tsupport η ⊆ V₀) (hr : Continuous r) (hF : ContinuousOn F K) :
    ContinuousOn (fun q => turnFraming (fun p => r q * η p) Y (F q)) K := by
  intro q hq
  have hpq : ContinuousWithinAt (fun q => (F q).proj) K q :=
    ((FiberBundle.continuous_proj (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).continuousAt
      ).comp_continuousWithinAt (hF q hq)
  have hη' : ContinuousWithinAt (fun q => r q * η (F q).proj) K q :=
    hr.continuousWithinAt.mul (hη.continuousAt.comp_continuousWithinAt hpq)
  by_cases hx : (F q).proj ∈ V₀
  · exact continuousWithinAt_fibre_combination (hF q hq)
      ((hY.continuousAt (hV₀.mem_nhds hx)).comp_continuousWithinAt
        (f := fun q => (F q).proj) hpq)
      (continuousWithinAt_const.sub hη') hη'
  · have hout : (F q).proj ∈ (tsupport η)ᶜ := fun hx' => hx (hsupp hx')
    have hz : ∀ (a : ℝ) {p}, p ∈ (tsupport η)ᶜ → a * η p = 0 := fun a p hp => by
      rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    refine (hF q hq).congr_of_eventuallyEq ?_ (turnFraming_of_eq_zero (hz _ hout))
    filter_upwards [hpq.preimage_mem_nhdsWithin
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hout)] with x hx'
    exact turnFraming_of_eq_zero (hz _ hx')

omit [FiniteDimensional ℝ E] in
/-- **Turning the framing of a web.**  A web stays a web when its framing is turned towards a
field that is independent of its velocity and framing where the fraction is not zero, if the
fraction vanishes at the ends. -/
theorem IsWebParam.turnFraming (h : IsWebParam n c e) {η : S × ℝ → ℝ} {V₀ : Set (S × ℝ)}
    (hV₀ : IsOpen V₀) (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hη : Continuous η) (hsupp : tsupport η ⊆ V₀) (hends : ∀ x, η (endFrame e x).proj = 0)
    (hc : ∀ i t, η (c i t).proj ≠ 0 →
      LinearIndependent ℝ ![Y (c i t).proj, curveVelocity (c i) univ t, (c i t).2])
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, η (e j t).proj ≠ 0 →
      LinearIndependent ℝ ![Y (e j t).proj, curveVelocity (e j) (Icc 0 1) t, (e j t).2]) :
    IsWebParam n (fun i t => turnFraming η Y (c i t)) fun j t => turnFraming η Y (e j t) := by
  have hframed : ∀ {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ},
      IsFramedCurve F s → (∀ t ∈ s, η (F t).proj ≠ 0 →
        LinearIndependent ℝ ![Y (F t).proj, curveVelocity F s t, (F t).2]) →
      IsFramedCurve (fun t => Skein.turnFraming η Y (F t)) s := by
    intro F s hF hI
    refine ⟨hF.1, ?_, fun t ht => ?_⟩
    · simpa only [one_mul] using
        continuousOn_turnFraming (r := fun _ => (1 : ℝ)) hV₀ hY hη hsupp continuous_const hF.2.1
    by_cases h0 : η (F t).proj = 0
    · show LinearIndependent ℝ ![curveVelocity F s t, (Skein.turnFraming η Y (F t)).2]
      rw [turnFraming_of_eq_zero h0]
      exact hF.2.2 t ht
    · exact linearIndependent_pair_combination (hI t ht h0) (.inr h0)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hef : ∀ x, endFrame (fun j t => Skein.turnFraming η Y (e j t)) x = endFrame e x :=
    fun x => turnFraming_of_eq_zero (hends x)
  have hfrm : ∀ x, @Eq (E × ℝ) (endFraming (fun j t => Skein.turnFraming η Y (e j t)) x)
      (endFraming e x) := fun x =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hef x)
  refine ⟨fun i => ⟨hframed (h1 i).1 fun t _ => hc i t,
      fun t => by simp only [(h1 i).2.1 t], (h1 i).2.2⟩,
    fun j => ⟨hframed (h2 j).1 (he j), (h2 j).2⟩, h3, h4, h5, fun x hx => ?_, h7,
    fun x hx => ?_⟩
  · rw [hfrm]
    exact h6 x hx
  · obtain ⟨k1, k2⟩ := h8 x hx
    refine ⟨k1, fun y hy => ?_⟩
    obtain ⟨m1, m2, m3⟩ := k2 y hy
    refine ⟨m1, by rw [hef, hef]; exact m2, ?_⟩
    rw [hfrm]
    exact m3

omit [FiniteDimensional ℝ E] in
/-- Turning the framing is a deformation of the web. -/
theorem FramedWeb.exists_deformation_turnFraming {W : FramedWeb I S n}
    {s : Fin nE → Bool → Fin n} (h : IsWebParam n c e) (hfr : W.frames = webFrames c e)
    (hvx : W.vertices = webVertices e) (hst : W.states = webStates e s) {η : S × ℝ → ℝ}
    {V₀ : Set (S × ℝ)} (hV₀ : IsOpen V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hη : Continuous η) (hsupp : tsupport η ⊆ V₀) (hends : ∀ x, η (endFrame e x).proj = 0)
    (hc : ∀ i t, η (c i t).proj ≠ 0 →
      LinearIndependent ℝ ![Y (c i t).proj, curveVelocity (c i) univ t, (c i t).2])
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, η (e j t).proj ≠ 0 →
      LinearIndependent ℝ ![Y (e j t).proj, curveVelocity (e j) (Icc 0 1) t, (e j t).2]) :
    ∃ W' : FramedWeb I S n,
      W'.frames = webFrames (fun i t => Skein.turnFraming η Y (c i t))
        (fun j t => Skein.turnFraming η Y (e j t)) ∧
      W'.vertices = webVertices (fun j t => Skein.turnFraming η Y (e j t)) ∧
      W'.states = webStates (fun j t => Skein.turnFraming η Y (e j t)) s ∧
      W.Deformation W' := by
  have hparam : ∀ u : ℝ, IsWebParam n (fun i t => Skein.turnFraming (fun p => u * η p) Y (c i t))
      (fun j t => Skein.turnFraming (fun p => u * η p) Y (e j t)) := fun u =>
    h.turnFraming hV₀ hY (continuous_const.mul hη) (tsupport_mul_subset_right.trans hsupp)
      (fun x => by rw [hends, mul_zero])
      (fun i t h' => hc i t (right_ne_zero_of_mul h'))
      fun j t ht h' => he j t ht (right_ne_zero_of_mul h')
  refine ⟨⟨_, _, _, nC, nE, _, _, s, h.turnFraming hV₀ hY hη hsupp hends hc he, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, nC, nE, fun u i t => Skein.turnFraming (fun p => u * η p) Y (c i t),
    fun u j t => Skein.turnFraming (fun p => u * η p) Y (e j t), s,
    fun i => ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp contDiff_snd.contMDiff, ?_⟩,
    fun j => ⟨?_, continuousOn_turnFraming hV₀ hY hη hsupp continuous_fst
      ((h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2)⟩,
    fun u _ => hparam u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_univ.1 (continuousOn_turnFraming hV₀ hY hη hsupp continuous_fst
      ((h.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => trivial))
  · exact (h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  all_goals
    simp only [zero_mul, one_mul, turnFraming_of_eq_zero, hfr, hvx, hst]

/-- Near a point at which a field `Y` is independent, at one time `u₀`, of the velocities and
framings of a family of webs, it is independent of them at all points and nearby times. -/
theorem exists_nhds_linearIndependent_family [T2Space S]
    {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hcs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (hes : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    {U : Set ℝ} {u₀ : ℝ} (hU : ∀ u ∈ U, IsWebParam n (c u) (e u))
    {V₀ : Set (S × ℝ)} {p₀ : S × ℝ} (hV₀ : IsOpen V₀) (hp₀ : p₀ ∈ V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hc : ∀ i t, (c u₀ i t).proj = p₀ →
      LinearIndependent ℝ ![Y (c u₀ i t).proj, curveVelocity (c u₀ i) univ t, (c u₀ i t).2])
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e u₀ j t).proj = p₀ → LinearIndependent ℝ
      ![Y (e u₀ j t).proj, curveVelocity (e u₀ j) (Icc 0 1) t, (e u₀ j t).2]) :
    ∃ V, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ V₀ ∧ ∃ δ > 0, ∀ u ∈ U, |u - u₀| < δ →
      (∀ i t, (c u i t).proj ∈ V →
        LinearIndependent ℝ ![Y (c u i t).proj, curveVelocity (c u i) univ t, (c u i t).2]) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e u j t).proj ∈ V →
        LinearIndependent ℝ
          ![Y (e u j t).proj, curveVelocity (e u j) (Icc 0 1) t, (e u j t).2] := by
  -- one family of curves on a compact set of times
  have key : ∀ (F : ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ),
      UniqueDiffOn ℝ s → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (F p.1 p.2).proj) (univ ×ˢ s) →
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ s) → Icc (0 : ℝ) 1 ⊆ s →
      (∀ t ∈ Icc (0 : ℝ) 1, (F u₀ t).proj = p₀ →
        LinearIndependent ℝ ![Y (F u₀ t).proj, curveVelocity (F u₀) s t, (F u₀ t).2]) →
      ∀ᶠ x in 𝓝 (u₀, p₀), ∀ t ∈ Icc (0 : ℝ) 1, (F x.1 t).proj = x.2 →
        LinearIndependent ℝ ![Y (F x.1 t).proj, curveVelocity (F x.1) s t, (F x.1 t).2] := by
    intro F s hs hF hFc hsub hind
    have hK : Icc (u₀ - 1) (u₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ s :=
      prod_mono (subset_univ _) hsub
    set O : Set (ℝ × ℝ) := {x | ∀ᶠ q in 𝓝 x, q ∈ univ ×ˢ s →
      LinearIndependent ℝ ![Y (F q.1 q.2).proj, curveVelocity (F q.1) s q.2, (F q.1 q.2).2]}
    set P : Set (ℝ × S × ℝ) := (fun x : ℝ × ℝ => (x.1, (F x.1 x.2).proj)) ''
      ((Icc (u₀ - 1) (u₀ + 1) ×ˢ Icc (0 : ℝ) 1) \ O)
    have hP : IsCompact P :=
      ((isCompact_Icc.prod isCompact_Icc).diff isOpen_setOfPred_eventually_nhds
        ).image_of_continuousOn
        ((continuousOn_fst.prodMk hF.continuousOn).mono (sdiff_subset.trans hK))
    have hp : (u₀, p₀) ∉ P := by
      rintro ⟨⟨u, t⟩, ⟨hut, hO⟩, heq⟩
      obtain ⟨rfl, ht0⟩ := Prod.mk.inj heq
      refine hO (eventually_nhdsWithin_iff.1 ?_)
      exact eventually_linearIndependent_fibre
        ((hY.continuousAt (hV₀.mem_nhds (ht0 ▸ hp₀))).comp_continuousWithinAt
          (f := fun q : ℝ × ℝ => (F q.1 q.2).proj) (hF.continuousOn _ (hK hut)))
        (continuousOn_curveVelocity_family hs hF _ (hK hut)) (hFc _ (hK hut))
        (hind t hut.2 ht0)
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hp,
      continuous_fst.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1))]
      with x hx hxI t ht htx
    by_contra hcon
    refine hx ⟨(x.1, t), ⟨⟨hxI, ht⟩, fun hO => hcon ?_⟩, Prod.ext rfl htx⟩
    exact (Eventually.self_of_nhds hO) ⟨trivial, hsub ht⟩
  have hev : ∀ᶠ x in 𝓝 (u₀, p₀), (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (c x.1 i t).proj = x.2 →
      LinearIndependent ℝ
        ![Y (c x.1 i t).proj, curveVelocity (c x.1 i) univ t, (c x.1 i t).2]) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e x.1 j t).proj = x.2 → LinearIndependent ℝ
        ![Y (e x.1 j t).proj, curveVelocity (e x.1 j) (Icc 0 1) t, (e x.1 j t).2] :=
    (eventually_all.2 fun i => key (fun u => c u i) univ uniqueDiffOn_univ
      (hcs i).1.contMDiffOn (hcs i).2.continuousOn (subset_univ _) fun t _ => hc i t).and
    (eventually_all.2 fun j => key (fun u => e u j) (Icc 0 1) (uniqueDiffOn_Icc zero_lt_one)
      (hes j).1 (hes j).2 Subset.rfl (he j))
  rw [nhds_prod_eq] at hev
  obtain ⟨P₁, hP₁, P₂, hP₂, hPP⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hP₁
  obtain ⟨V, hVP, hV, hpV⟩ := eventually_nhds_iff.1 hP₂
  refine ⟨V₀ ∩ V, hV₀.inter hV, ⟨hp₀, hpV⟩, inter_subset_left, δ, hδ, fun u hu hud => ?_⟩
  have hgood := fun p (hp : p ∈ V) => hPP (hδP (by rwa [Real.dist_eq])) (hVP p hp)
  refine ⟨fun i t ht => ?_, fun j t ht htV => (hgood _ htV.2).2 j t ht rfl⟩
  have hper : Function.Periodic (fun r => ((c u i r, curveVelocity (c u i) univ r) :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) × (E × ℝ))) 1 := fun r =>
    Prod.ext (((hU u hu).1 i).2.1 r) (curveVelocity_add_one ((hU u hu).1 i).1
      ((hU u hu).1 i).2.1 r)
  have hf := hper.sub_int_mul_eq (x := t) ⌊t⌋
  have hsub : Int.fract t = t - ⌊t⌋ * 1 := by rw [mul_one, Int.self_sub_floor]
  have hce : c u i (Int.fract t) = c u i t := hsub ▸ congrArg Prod.fst hf
  have hve : @Eq (E × ℝ) (curveVelocity (c u i) univ (Int.fract t))
      (curveVelocity (c u i) univ t) :=
    (congrArg (fun r => (curveVelocity (c u i) univ r : E × ℝ)) hsub).trans (congrArg Prod.snd hf)
  have hI := (hgood _ ht.2).1 i (Int.fract t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (by rw [hce])
  revert hI hve
  generalize curveVelocity (c u i) univ (Int.fract t) = v
  revert v
  rw [hce]
  intro v hv hI
  subst hv
  exact hI

/-- **Turning the framing at a point.**  A field which is, at the point `p₀` off the closed set
`Q`, independent of the velocity and framing of the web, is the framing at `p₀` of a deformed web
with the same curves and with the same framing over `Q`; here `Q` contains all ends. -/
theorem FramedWeb.exists_deformation_turn [T2Space S] {W : FramedWeb I S n}
    {s : Fin nE → Bool → Fin n} (h : IsWebParam n c e) (hfr : W.frames = webFrames c e)
    (hvx : W.vertices = webVertices e) (hst : W.states = webStates e s)
    {Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p} {V₀ Q : Set (S × ℝ)} {p₀ : S × ℝ}
    (hV₀ : IsOpen V₀) (hp₀ : p₀ ∈ V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hQ : _root_.IsClosed Q) (hp₀Q : p₀ ∉ Q) (hends : ∀ x, (endFrame e x).proj ∈ Q)
    (hc : ∀ i t, (c i t).proj = p₀ →
      LinearIndependent ℝ ![Y (c i t).proj, curveVelocity (c i) univ t, (c i t).2])
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p₀ →
      LinearIndependent ℝ ![Y (e j t).proj, curveVelocity (e j) (Icc 0 1) t, (e j t).2]) :
    ∃ c' : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ∃ e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), ∃ W' : FramedWeb I S n,
        IsWebParam n c' e' ∧ W'.frames = webFrames c' e' ∧ W'.vertices = webVertices e' ∧
        W'.states = webStates e' s ∧ W.Deformation W' ∧
        (∀ i t, (c' i t).proj = (c i t).proj) ∧ (∀ j t, (e' j t).proj = (e j t).proj) ∧
        (∀ i t, (c i t).proj ∈ Q → c' i t = c i t) ∧
        (∀ j t, (e j t).proj ∈ Q → e' j t = e j t) ∧
        (∀ i t, (c i t).proj = p₀ → c' i t = ⟨(c i t).proj, Y (c i t).proj⟩) ∧
        ∀ j t, (e j t).proj = p₀ → e' j t = ⟨(e j t).proj, Y (e j t).proj⟩ := by
  obtain ⟨V, hV, hpV, hVV₀, δ, hδ, hI⟩ := exists_nhds_linearIndependent_family
    (c := fun _ => c) (e := fun _ => e)
    (fun i => ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd⟩)
    (fun j => ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
      (h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
    (U := univ) (u₀ := 0) (fun _ _ => h) hV₀ hp₀ hY hc he
  obtain ⟨hIc, hIe⟩ := hI 0 trivial (by simpa using hδ)
  obtain ⟨η, -, hη⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I.prod 𝓘(ℝ, ℝ)) p₀).mem_iff.1
    ((hV.sdiff hQ).mem_nhds ⟨hpV, hp₀Q⟩)
  have h0Q : ∀ p ∈ Q, η p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun hx => (hη hx).2 hp
  have hne : ∀ {p}, η p ≠ 0 → p ∈ V := fun hp => (hη (subset_tsupport _ hp)).1
  have hsupp : tsupport η ⊆ V₀ := fun p hp => hVV₀ (hη hp).1
  obtain ⟨W', hfr', hvx', hst', hd⟩ := FramedWeb.exists_deformation_turnFraming h hfr hvx hst hV₀
    hY η.continuous hsupp (fun x => h0Q _ (hends x)) (fun i t h' => hIc i t (hne h'))
    fun j t ht h' => hIe j t ht (hne h')
  exact ⟨_, _, W', h.turnFraming hV₀ hY η.continuous hsupp (fun x => h0Q _ (hends x))
      (fun i t h' => hIc i t (hne h')) fun j t ht h' => hIe j t ht (hne h'),
    hfr', hvx', hst', hd, fun _ _ => rfl, fun _ _ => rfl,
    fun i t hp => turnFraming_of_eq_zero (h0Q _ hp),
    fun j t hp => turnFraming_of_eq_zero (h0Q _ hp),
    fun i t hp => turnFraming_of_eq_one (by rw [hp]; exact η.eq_one),
    fun j t hp => turnFraming_of_eq_one (by rw [hp]; exact η.eq_one)⟩

end Skein
