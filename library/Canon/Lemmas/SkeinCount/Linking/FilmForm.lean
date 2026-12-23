/-
The films of a family of branes give linking forms.
-/
import Canon.Lemmas.Manifold.HypersurfaceMotion
import Canon.Lemmas.Manifold.LoopBoundary
import Canon.Lemmas.SkeinCount.Linking.Exists
import Canon.Lemmas.SkeinCount.Linking.FilmClass
import Canon.Lemmas.SkeinCount.Linking.PassageSign
import Canon.Lemmas.SkeinCount.Return.BoundaryValue

/-!
# The linking form of a film

The two-chains `σ_s` with boundary `γ` enter the linking numbers of curves with a brane only through
the numbers of points of closed curves on them.  These numbers are a linking form, and the linking
numbers of curves are the same for the film and for its form.

## Main definitions

* `SkeinsOnBranes.BraneFamily.Film.linkingForm`: the linking form of a film.

## Main results

* `SkeinsOnBranes.BraneFamily.Film.isBoundaryValue_linkingForm_iff`: the value on the boundary of a
  curve is `∂u · σ`.
* `SkeinsOnBranes.BraneFamily.Film.linkingNumber_linkingForm`: the linking numbers are the same.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X}

namespace BraneFamily

/-- The boundary of a transverse curve consists of points off `γ`. -/
theorem IsTransverse.mem_offReturn (hu : B.IsTransverse s u) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : (u.toFun p, s) ∈ B.offReturn := by
  obtain ⟨m, hm⟩ := hu.1 hp
  obtain ⟨h1, h2⟩ := (hu.2.1 p hp).2 m hm
  have h0 : B.vectorField s m ≠ 0 := fun h0 => h1.ne_zero 1
    ((congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _))
  exact ⟨m, hm, h0, fun w hw => by_contra fun h =>
    h2 w ⟨h, subset_closure ⟨h, hw.trans hm.symm, h0⟩⟩⟩

namespace Film

variable (φ : B.Film) [T2Space X] [T2Space M] [IM.Boundaryless] [FiniteDimensional ℝ P]

omit [IM.Boundaryless] [FiniteDimensional ℝ P] in
/-- The points of `L` off `γ` are off the boundary of the film. -/
theorem mem_offBoundary {m : M} (h : (B.map s m, s) ∈ B.offReturn) : (m, s) ∈ φ.offBoundary :=
  φ.mem_offBoundary_iff.2 fun w hw => by
    obtain ⟨-, -, -, h1⟩ := h
    exact hw.1 (h1 w (B.chainMap_eq_of_mem_crossing hw))

omit [FiniteDimensional ℝ P] in
open Classical in
/-- **The jump of the number of points on a film** when a closed curve moves across `γ`. -/
theorem curveNumber_sub_eq {H H' : ℂ → M} (hH : ContMDiff 𝓘(ℝ, ℂ) IM ∞ H)
    (hH' : ContMDiff 𝓘(ℝ, ℂ) IM ∞ H') (hper : ∀ z, H' (z + Complex.I) = H' z)
    (hξ : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → B.vectorField s (H z) ≠ 0)
    (ht : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → ∀ w ∉ range B.boundaryParam, B.map s (H z) = B.chainMap s w →
      Function.Surjective (Manifold.sumDeriv 𝓘(ℝ, ℂ) (𝓡∂ 4) 𝓘(ℝ, E) (fun z => B.map s (H z))
        (B.chainMap s) z w))
    (hmem : ∀ z, (H z, s) ∈ φ.offBoundary → (H' z, s) ∈ φ.offBoundary)
    (hev : ∀ z, (H z, s) ∉ φ.offBoundary → H' =ᶠ[𝓝 z] H)
    (h0 : ∀ θ : ℝ, (H (θ * Complex.I), s) ∈ φ.offBoundary)
    (h1 : ∀ θ : ℝ, (H (1 + θ * Complex.I), s) ∈ φ.offBoundary)
    (t0 : Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ : ℝ => H' (θ * Complex.I)) (φ.toFun s))
    (t1 : Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ : ℝ => H' (1 + θ * Complex.I)) (φ.toFun s)) :
    φ.curveNumber s (fun θ => H' (θ * Complex.I)) -
        φ.curveNumber s (fun θ => H' (1 + θ * Complex.I)) =
      ∑ᶠ q ∈ {q : ℂ × B.Chain | q.1.re ∈ Icc (0 : ℝ) 1 ∧ q.1.im ∈ Ico (0 : ℝ) 1 ∧
          q.2 ∉ range B.boundaryParam},
        Finsupp.single (φ.chainComponent q.2) (B.chainWeight q.2 * Manifold.intersectionSign
          planeOrientation B.chainOrientation B.ambientOrientation (fun z => B.map s (H z))
          (B.chainMap s) q.1 q.2) := by
  obtain ⟨e, he⟩ := φ.exists_boundary_equiv s
  have hbd {b : φ.carrier} (hb : b ∈ (𝓡∂ 2).boundary φ.carrier) :
      (φ.toFun s b, s) ∉ φ.offBoundary := fun h => h ⟨(b, s), ⟨hb, trivial⟩, rfl⟩
  have hz {z : ℂ} {b : φ.carrier} (hb : b ∈ (𝓡∂ 2).boundary φ.carrier) (h : H' z = φ.toFun s b) :
      H' =ᶠ[𝓝 z] H := hev z fun h' => hbd hb (h ▸ hmem z h')
  have hew {z : ℂ} {b : φ.carrier} (hb : b ∈ (𝓡∂ 2).boundary φ.carrier) (h : H z = φ.toFun s b) :
      B.map s (H z) = B.chainMap s (e ⟨b, hb⟩).1.1 := by
    rw [B.chainMap_eq_of_mem_crossing (e ⟨b, hb⟩).2, (he ⟨b, hb⟩).1, h]
  let sgn (z : ℂ) (w : B.Chain) : ℤ := Manifold.intersectionSign planeOrientation B.chainOrientation
    B.ambientOrientation (fun z => B.map s (H z)) (B.chainMap s) z w
  let k (z : ℂ) (b : φ.carrier) : ℤ :=
    if hb : b ∈ (𝓡∂ 2).boundary φ.carrier then -sgn z (e ⟨b, hb⟩).1.1 else 0
  obtain ⟨hfin, hjump⟩ := Manifold.finsum_loop_sub_eq_boundary (oS := φ.orientation)
    (oN := B.orientation) (g := φ.toFun s) (k := k) B.finrank_eq_three hH' hper
    (φ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id))
    (isProperMap_slice φ.isProperMap_toFun s) φ.isLocallyConstant_single t0 t1
    (fun θ b hb h => hbd hb (h ▸ hmem _ (h0 θ))) (fun θ b hb h => hbd hb (h ▸ hmem _ (h1 θ)))
    fun z hre b hb h => by
      have hzb := hz hb h
      have hHz : H z = φ.toFun s b := hzb.self_of_nhds.symm.trans h
      obtain ⟨v, hv, hv0, hvs⟩ := (he ⟨b, hb⟩).2.2.2.exists_sign hH hHz (hew hb hHz)
        (ht z hre _ (e ⟨b, hb⟩).2.1 (hew hb hHz))
      have hk : k z b = -sgn z (e ⟨b, hb⟩).1.1 := dif_pos hb
      refine ⟨v, ?_, hk ▸ hv0, ?_⟩
      · rw [hv]
        exact congrArg (fun m => (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from
          B.orientation.toFun m)) hzb.self_of_nhds.symm
      · rw [hk, hzb.mfderiv_eq]
        exact hvs
  rw [φ.curveNumber_eq_finsum, φ.curveNumber_eq_finsum]
  refine hjump.trans ?_
  rw [← finsum_mem_neg_distrib _ hfin]
  -- the places of the chain that the track passes
  let D : Set (ℂ × B.Chain) := {q | (q.1.re ∈ Icc (0 : ℝ) 1 ∧ q.1.im ∈ Ico (0 : ℝ) 1 ∧
    q.2 ∉ range B.boundaryParam) ∧ B.map s (H q.1) = B.chainMap s q.2}
  have hD : ∑ᶠ q ∈ {q : ℂ × B.Chain | q.1.re ∈ Icc (0 : ℝ) 1 ∧ q.1.im ∈ Ico (0 : ℝ) 1 ∧
        q.2 ∉ range B.boundaryParam},
      Finsupp.single (φ.chainComponent q.2) (B.chainWeight q.2 * sgn q.1 q.2) =
      ∑ᶠ q ∈ D, Finsupp.single (φ.chainComponent q.2) (B.chainWeight q.2 * sgn q.1 q.2) := by
    refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun q => and_congr_left fun hq => ?_)
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    refine (Manifold.intersectionSign_ne_zero_iff.1 (?_ : sgn q.1 q.2 ≠ 0)).1
    exact fun h0 => hq (by simp only [h0, mul_zero, Finsupp.single_zero])
  refine Eq.trans ?_ hD.symm
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_eq_of_bijective (fun q => ⟨(q.1.1, (e ⟨q.1.2, q.2.2.2.1⟩).1.1),
    ⟨q.2.1, q.2.2.1, (e ⟨q.1.2, q.2.2.2.1⟩).2.1⟩, hew q.2.2.2.1
      ((hz q.2.2.2.1 q.2.2.2.2).self_of_nhds.symm.trans q.2.2.2.2)⟩) ⟨?_, ?_⟩ ?_
  · rintro ⟨⟨z, b⟩, h1, h2, hb, h⟩ ⟨⟨z', b'⟩, h1', h2', hb', h'⟩ hq
    have hq' := congrArg Subtype.val hq
    obtain rfl : z = z' := congrArg Prod.fst hq'
    have h3 : e ⟨b, hb⟩ = e ⟨b', hb'⟩ := Subtype.ext (Prod.ext (congrArg Prod.snd hq') (by
      rw [(he _).1, (he _).1]
      exact h.symm.trans h'))
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (e.injective h3)))
  · rintro ⟨⟨z, w⟩, ⟨hre, him, hw⟩, hzw⟩
    have hc : (w, H z) ∈ B.crossing s := ⟨hw, subset_closure ⟨hw, hzw.symm, hξ z hre⟩⟩
    have hb := (he (e.symm ⟨_, hc⟩)).1
    rw [e.apply_symm_apply] at hb
    have hH'z : H' z = H z := (hev z fun h => φ.mem_offBoundary_iff.1 h w hc).self_of_nhds
    refine ⟨⟨(z, e.symm ⟨_, hc⟩), hre, him, (e.symm ⟨_, hc⟩).2, hH'z.trans hb⟩, Subtype.ext ?_⟩
    refine Prod.ext rfl ?_
    show (e (e.symm ⟨_, hc⟩)).1.1 = w
    rw [e.apply_symm_apply]
  · rintro ⟨⟨z, b⟩, h0, h1, hb, h⟩
    obtain ⟨-, h2, h3, -⟩ := he ⟨b, hb⟩
    show -(k z b • Finsupp.single (φ.component b) (φ.weight b)) = Finsupp.single
      (φ.chainComponent (e ⟨b, hb⟩).1.1) (B.chainWeight (e ⟨b, hb⟩).1.1 * sgn z (e ⟨b, hb⟩).1.1)
    rw [show k z b = _ from dif_pos hb, h2, h3, neg_smul, neg_neg, Finsupp.smul_single, smul_eq_mul,
      mul_comm]

/-- **Films give linking forms**: the numbers of points of closed curves on the films. -/
theorem exists_linkingForm : ∃ κ : B.LinkingForm, κ.chainComponent = φ.chainComponent ∧
    ∀ (c : C(Circle, B.offReturn)) (s : P) (h : ℝ × ℝ → M), ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ h →
      (∀ t θ, h (t, θ + 1) = h (t, θ)) →
      (∀ θ, (c (Circle.exp (2 * Real.pi * θ)) : X × P) = (B.map s (h (0, θ)), s)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ w, (w, h (t, θ)) ∉ B.crossing s) →
      Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ => h (1, θ)) (φ.toFun s) →
      κ.toFun (loopClass c) = φ.curveNumber s fun θ => h (1, θ) := by
  obtain ⟨K, hK⟩ := φ.exists_hom
  refine ⟨⟨φ.chainComponent, φ.chainComponent_boundaryParam, K, ?_⟩, rfl, hK⟩
  intro s H c hH hper hc hξ ht
  let U : Set M := {m | (m, s) ∈ φ.offBoundary}
  have hU : IsOpen U := φ.offBoundary.isOpen.preimage (continuous_id.prodMk continuous_const)
  let v₀ : ℝ → M := fun θ => H (θ * Complex.I)
  let v₁ : ℝ → M := fun θ => H (1 + θ * Complex.I)
  have hc₀ (θ : ℝ) : (c 0 (Circle.exp (2 * Real.pi * θ)) : X × P) = (B.map s (v₀ θ), s) := by
    simpa [v₀] using hc 0 θ
  have hc₁ (θ : ℝ) : (c 1 (Circle.exp (2 * Real.pi * θ)) : X × P) = (B.map s (v₁ θ), s) := by
    simpa [v₁] using hc 1 θ
  have hU₀ (θ : ℝ) : v₀ θ ∈ U := φ.mem_offBoundary (hc₀ θ ▸ (c 0 _).2)
  have hU₁ (θ : ℝ) : v₁ θ ∈ U := φ.mem_offBoundary (hc₁ θ ▸ (c 1 _).2)
  have hv₀ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ v₀ := hH.comp
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff)
  have hv₁ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ v₁ := hH.comp
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff)
  have p₀ (θ : ℝ) : v₀ (θ + 1) = v₀ θ := by
    refine Eq.trans (congrArg H ?_) (hper _)
    push_cast
    ring
  have p₁ (θ : ℝ) : v₁ (θ + 1) = v₁ θ := by
    refine Eq.trans (congrArg H ?_) (hper _)
    push_cast
    ring
  have hg : ContMDiff (𝓡∂ 2) IM ∞ (φ.toFun s) :=
    φ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
  have hgp := isProperMap_slice φ.isProperMap_toFun s
  have hgU : ∀ b ∈ (𝓡∂ 2).boundary φ.carrier, φ.toFun s b ∉ U :=
    fun b hb h => h ⟨(b, s), ⟨hb, trivial⟩, rfl⟩
  -- both curves are made transverse to the film, off γ
  obtain ⟨Φ₀, hΦ₀, hΦ₀0, hΦ₀U, ⟨C₀, hC₀U, hC₀, hΦ₀C⟩, t₀⟩ :=
    Manifold.exists_motion_transverse_of_isOpen φ.orientation B.orientation
      (by rw [B.finrank_eq_three]) hv₀ p₀ hg hgp hU hU₀ hgU
  obtain ⟨Φ₁, hΦ₁, hΦ₁0, hΦ₁U, ⟨C₁, hC₁U, hC₁, hΦ₁C⟩, t₁⟩ :=
    Manifold.exists_motion_transverse_of_isOpen φ.orientation B.orientation
      (by rw [B.finrank_eq_three]) hv₁ p₁ hg hgp hU hU₁ hgU
  let H' : ℂ → M := fun z => Φ₁ (z.re, Φ₀ (1 - z.re, H z))
  have hre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Complex.re := Complex.reCLM.contDiff.contMDiff
  have hH' : ContMDiff 𝓘(ℝ, ℂ) IM ∞ H' := hΦ₁.comp (hre.prodMk (hΦ₀.comp
    (((contDiff_const.sub Complex.reCLM.contDiff).contMDiff).prodMk hH)))
  have e₀ : (fun θ : ℝ => H' (θ * Complex.I)) = fun θ => Φ₀ (1, v₀ θ) := funext fun θ => by
    simp [H', v₀, hΦ₁0]
  have e₁ : (fun θ : ℝ => H' (1 + θ * Complex.I)) = fun θ => Φ₁ (1, v₁ θ) := funext fun θ => by
    simp [H', v₁, hΦ₀0]
  have hjump := φ.curveNumber_sub_eq hH hH' (fun z => by simp [H', hper]) hξ ht
    (fun z hz => hΦ₁U _ _ (hΦ₀U _ _ hz)) (fun z hz => by
      have h0 : H z ∉ C₀ := fun h => hz (hC₀U h)
      have h1 : H z ∉ C₁ := fun h => hz (hC₁U h)
      filter_upwards [hH.continuous.continuousAt.eventually (hC₀.isOpen_compl.mem_nhds h0),
        hH.continuous.continuousAt.eventually (hC₁.isOpen_compl.mem_nhds h1)] with y h2 h3
      show Φ₁ (_, Φ₀ (_, H y)) = H y
      rw [hΦ₀C _ _ h2, hΦ₁C _ _ h3]) hU₀ hU₁ (e₀ ▸ t₀) (e₁ ▸ t₁)
  rw [← hjump, e₀, e₁]
  have hs {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod IM) IM ∞ Φ) {v : ℝ → M}
      (hv : ContMDiff 𝓘(ℝ, ℝ) IM ∞ v) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ fun q : ℝ × ℝ => Φ (q.1, v q.2) :=
    hΦ.comp (contDiff_fst.contMDiff.prodMk (hv.comp contDiff_snd.contMDiff))
  exact congrArg₂ (· - ·)
    (hK (c 0) s (fun q => Φ₀ (q.1, v₀ q.2)) (hs hΦ₀ hv₀) (fun t θ => by simp only [p₀])
      (fun θ => by rw [hΦ₀0]; exact hc₀ θ)
      (fun t _ θ => φ.mem_offBoundary_iff.1 (hΦ₀U t _ (hU₀ θ))) t₀)
    (hK (c 1) s (fun q => Φ₁ (q.1, v₁ q.2)) (hs hΦ₁ hv₁) (fun t θ => by simp only [p₁])
      (fun θ => by rw [hΦ₁0]; exact hc₁ θ)
      (fun t _ θ => φ.mem_offBoundary_iff.1 (hΦ₁U t _ (hU₁ θ))) t₁)

/-- **The linking form of a film**: the numbers `c · σ` of points of closed curves on the film.

See more: ekholm-shende-skeins-branes p.20 -/
def linkingForm : B.LinkingForm :=
  φ.exists_linkingForm.choose

/-- The parts of the chain belong to the same components for a film and its form. -/
theorem linkingForm_chainComponent : φ.linkingForm.chainComponent = φ.chainComponent :=
  φ.exists_linkingForm.choose_spec.1

variable {φ}

/-- **The value of the form of a film on the boundary of a curve** is the intersection number
`∂u · σ`. -/
theorem isBoundaryValue_linkingForm_iff (hu : B.IsTransverse s u) {N : ConnectedComponents M →₀ ℤ} :
    φ.linkingForm.IsBoundaryValue s u N ↔ φ.IsBoundaryNumber s u N := by
  have hoff := fun p hp => hu.mem_offReturn (p := p) hp
  have key {N : ConnectedComponents M →₀ ℤ} (hN : φ.IsBoundaryNumber s u N) :
      φ.linkingForm.IsBoundaryValue s u N := by
    obtain ⟨n, c, h, hc, hcu, hh, rfl⟩ := hN
    obtain ⟨N', hN', -⟩ := φ.linkingForm.existsUnique_isBoundaryValue hoff
    have hl : IsBoundaryLoops c := ⟨hc, hcu⟩
    obtain ⟨c', hc'⟩ := LinkingForm.exists_loops_offReturn hoff hl
    have h1 := hN'.eq_sum hl hc'
    rw [show ∑ k, φ.curveNumber s (fun θ => h k (1, θ)) = N' from ?_]
    · exact hN'
    · rw [h1]
      refine Finset.sum_congr rfl fun k _ => Eq.symm ?_
      refine φ.exists_linkingForm.choose_spec.2 (c' k) s (h k) (hh k).1
        (fun t θ => (((hh k).2.2 θ).2 t).1) (fun θ => ?_) (fun t ht θ => (((hh k).2.2 θ).2 t).2 ht)
        (hh k).2.1
      rw [hc', ((hh k).2.2 θ).1]
  refine ⟨fun hN => ?_, key⟩
  obtain ⟨N', hN'⟩ := φ.exists_isBoundaryNumber hu
  rwa [hN.unique (key hN')]

/-- **The linking numbers of a curve** with a brane are the same for a film and for its linking
form. -/
theorem linkingNumber_linkingForm (hu : B.IsTransverse s u) :
    φ.linkingForm.linkingNumber s u = φ.linkingNumber s u := by
  obtain ⟨N, hN⟩ := φ.exists_isBoundaryNumber hu
  have hN' := (isBoundaryValue_linkingForm_iff hu).2 hN
  have h : ∃ N, φ.linkingForm.IsBoundaryValue s u N := ⟨N, hN'⟩
  rw [φ.linkingNumber_eq hN, LinkingForm.linkingNumber, dif_pos h, h.choose_spec.unique hN',
    linkingForm_chainComponent]

end Film

end BraneFamily

end SkeinsOnBranes
