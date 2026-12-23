import Canon.Lemmas.Skein.SLnCut.SweepShift
import Canon.Lemmas.Skein.SLnCut.TurnExists
import Canon.Lemmas.Skein.SLnWeb.Ambient

/-!
# The sum over lifts at a parameter of a sweep

Let a push of a window put a web into transverse position.  The pushed web has turnings, and the
sum over the lifts is the same for all of them: this is the sum of the web at the parameter.  It
does not change along a step of a sweep through which the parameter stays good.

## Main definitions

* `Skein.SLnCut.HasSweepSum pr A ψ χ f a W m`: the sum of `W` at the parameter `a` is `m`.

## Main results

* `Skein.SLnCut.IsSweepWindow.existsUnique_hasSweepSum`: the sum at a good parameter.
* `Skein.SLnCut.IsSweepWindow.hasSweepSum_sweepStep`: steps keep it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

section Moved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The oriented framed points of moved circles and edges are the images of those of the
web. -/
theorem webFrames_moved (hp : IsWebParam n c e)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) :
    webFrames (moved Φ c) (moved Φ e) = tangentPairMap Φ '' webFrames c e := by
  have hd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ := Φ.mdifferentiable (by simp)
  rw [webFrames, webFrames, image_union, image_iUnion, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
  · exact framedPoints_tangentMap hd uniqueMDiffOn_univ fun t ht =>
      ((hp.1 i).1.1 t ht).mdifferentiableWithinAt (by simp)
  · exact framedPoints_tangentMap hd
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)) fun t ht =>
      ((hp.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)

/-- A family of framed curves moved by a smooth family of maps, the parameter of the curves being
reparametrised by `σ`, is a family of framed curves. -/
theorem contMDiffOn_moved_curves {Ψ : ℝ → S × ℝ → S × ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    {κ : Type*} {F : ℝ → κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (k : κ) {s : Set ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 k p.2).proj)
        (univ ×ˢ s) ∧ ContinuousOn (fun p : ℝ × ℝ => F p.1 k p.2) (univ ×ˢ s))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (moved (Ψ p.1) (F (σ p.1)) k p.2).proj) (univ ×ˢ s) ∧
      ContinuousOn (fun p : ℝ × ℝ => moved (Ψ p.1) (F (σ p.1)) k p.2) (univ ×ˢ s) := by
  have hmap : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ)) (univ ×ˢ s) (univ ×ˢ s) :=
    fun p hp => ⟨mem_univ _, hp.2⟩
  have hproj : (fun p : ℝ × ℝ => (moved (Ψ p.1) (F (σ p.1)) k p.2).proj) =
      (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∘ fun p : ℝ × ℝ => (p.1, (F (σ p.1) k p.2).proj) := rfl
  have hval : (fun p : ℝ × ℝ => moved (Ψ p.1) (F (σ p.1)) k p.2) =
      (fun q : ℝ × TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ q.1) q.2) ∘
        fun p : ℝ × ℝ => (p.1, F (σ p.1) k p.2) := rfl
  rw [hproj, hval]
  exact ⟨hΨ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hF.1.comp hmap.contMDiff.contMDiffOn hmaps)),
    (continuous_tangentMap_family hΨ).comp_continuousOn
      (continuousOn_fst.prodMk (hF.2.comp hmap.continuous.continuousOn hmaps))⟩

omit [IsManifold I ∞ S] in
/-- The vertices of moved edges are the images of the vertices. -/
theorem webVertices_moved (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) :
    webVertices (moved Φ e) = Φ '' webVertices e := by
  ext p
  constructor
  · rintro ⟨hp, x, rfl⟩
    exact ⟨_, ⟨(fst_mem_interior_diffeomorph_iff Φ _).1 hp, x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hp, x, rfl⟩, rfl⟩
    exact ⟨(fst_mem_interior_diffeomorph_iff Φ _).2 hp, x, rfl⟩

omit [IsManifold I ∞ S] in
/-- The end points with a state of moved edges are the images of those of the edges. -/
theorem webStates_moved (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (s : Fin nE → Bool → Fin n) :
    webStates (moved Φ e) s = fun k => Φ '' webStates e s k := by
  funext k
  ext p
  constructor
  · rintro ⟨hp, x, rfl, hk⟩
    exact ⟨_, ⟨(fst_mem_boundary_diffeomorph_iff Φ _).1 hp, x, rfl, hk⟩, rfl⟩
  · rintro ⟨_, ⟨hp, x, rfl, hk⟩, rfl⟩
    exact ⟨(fst_mem_boundary_diffeomorph_iff Φ _).2 hp, x, rfl, hk⟩

end Moved

section Value

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]

/-- The sum of the web `W` at the parameter `a` is `m`: every web got from the image of `W` under
the push by `a` by a turning has `m` as the sum of `f` over its lifts. -/
def HasSweepSum (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (f : FramedWeb (𝓡∂ 2) S₀ n → M) (a : ℝ × ℝ) (W : FramedWeb (𝓡∂ 2) S n) (m : M) : Prop :=
  ∀ ⦃W₁ W₂ : FramedWeb (𝓡∂ 2) S n⦄ ⦃K : Set Coords⦄ ⦃β θ : Coords → ℝ⦄,
    W₁.frames = tangentPairMap (wallPush ψ χ a) '' W.frames →
    W₁.vertices = wallPush ψ χ a '' W.vertices →
    (∀ k, W₁.states k = wallPush ψ χ a '' W.states k) →
    IsTurning A ψ K β θ W₁.frames W₁.vertices → IsTurned ψ β θ W₁ W₂ →
    ∑ᶠ V ∈ W₂.lifts pr, f V = m

variable [T2Space S₀] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {f : FramedWeb (𝓡∂ 2) S₀ n → M}
  (hw : IsSweepWindow o A ch ψ χ U Kc)

omit [T2Space S₀] [T2Space S] in
include hw in
/-- A point of the compact set which a push puts over the wall goes to the chart. -/
theorem IsSweepWindow.wallPush_mem_range (a : ℝ × ℝ) {p : S × ℝ} (hp : p ∈ Kc)
    (hA : (wallPush ψ χ a p).1 ∈ A) : wallPush ψ χ a p ∈ range ψ := by
  by_cases hr : p ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [wallPush, hw.isWallChart.isFibreChart.implant_apply]
    exact mem_range_self _
  · have he : wallPush ψ χ a p = p := by simp [wallPush, implant, hr]
    rw [he] at hA
    exact absurd (image_subset_range _ _ (hw.mem_image p hp hA)) hr

variable (hj : IsCutMap pr A) (hn : 2 ≤ n)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f) {a : ℝ × ℝ}
  (hd : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
    ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
include hw hj hn hfun htwist hd

namespace IsSweepWindow

/-- **The sum at a good parameter.**  A web in the compact set which the push by `a` puts in
transverse position has exactly one sum at `a`. -/
theorem existsUnique_hasSweepSum {W : FramedWeb (𝓡∂ 2) S n}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s)
    (hK : Sigma.fst '' W.frames ⊆ Kc)
    (hT : IsTransversePosition A (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e)) :
    ∃! m, HasSweepSum pr A ψ χ f a W m := by
  obtain ⟨Φ, hΦ, hΦb⟩ := hd
  have hpa : IsWebParam n (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) := by
    rw [← hΦ]
    exact hp.tangentMap_diffeomorph Φ hΦb
  have hfr : webFrames (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) =
      tangentPairMap (wallPush ψ χ a) '' W.frames := by
    rw [hf, ← hΦ]
    exact webFrames_moved hp Φ
  have hvx : webVertices (moved (wallPush ψ χ a) e) = wallPush ψ χ a '' W.vertices := by
    rw [hv, ← hΦ]
    exact webVertices_moved Φ
  have hst : webStates (moved (wallPush ψ χ a) e) s = fun k => wallPush ψ χ a '' W.states k := by
    rw [hs, ← hΦ]
    exact webStates_moved Φ s
  let W₁ : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, _, _, s, hpa, rfl, rfl, rfl⟩
  obtain ⟨K, β, θ, h, -⟩ := exists_isTurning_of_isTransversePosition hw.isWallChart
    hj.isClosed_wall hpa hT (fun p hp' hpA => by
      rw [hfr] at hp'
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp'
      exact hw.wallPush_mem_range a (hK ⟨x, hx, rfl⟩) hpA) isOpen_univ fun q _ _ => mem_univ q
  obtain ⟨W₂, -, hW₂⟩ := IsTurning.exists_turned hw.isWallChart (W := W₁) h
  refine ⟨∑ᶠ V ∈ W₂.lifts pr, f V, fun W₁' W₂' K' β' θ' h1 h2 h3 h' hW₂' => ?_,
    fun m hm => (hm hfr hvx (congrFun hst) h hW₂).symm⟩
  obtain rfl : W₁' = W₁ := FramedWeb.ext (h1.trans hfr.symm) (h2.trans hvx.symm)
    (funext fun k => (h3 k).trans (congrFun hst k).symm)
  exact finsum_lifts_turn_eq hj hn hw.isWallChart hfun hpa rfl rfl rfl hT htwist h' h hW₂' hW₂

omit hw hd htwist in
/-- In a family of drawings in transverse position the sum of turned webs is locally constant. -/
theorem isLocallyConstant_of_turned (hψ : IsWallChart o A ch ψ)
    {C : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (D p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u, IsWebParam n (C u) (D u)) (hT : ∀ u, IsTransversePosition A (C u) (D u))
    (hran : ∀ u, ∀ p ∈ Sigma.fst '' webFrames (C u) (D u), p.1 ∈ A → p ∈ range ψ) (g : ℝ → M)
    (hg : ∀ u (W₁ W₂ : FramedWeb (𝓡∂ 2) S n) (K : Set Coords) (β θ : Coords → ℝ),
      W₁.frames = webFrames (C u) (D u) → W₁.vertices = webVertices (D u) →
      W₁.states = webStates (D u) s → IsTurning A ψ K β θ W₁.frames W₁.vertices →
      IsTurned ψ β θ W₁ W₂ → ∑ᶠ V ∈ W₂.lifts pr, f V = g u) :
    IsLocallyConstant g := by
  let V₁ : ℝ → FramedWeb (𝓡∂ 2) S n := fun u =>
    ⟨_, _, _, nC, nE, C u, D u, s, hp u, rfl, rfl, rfl⟩
  refine (IsLocallyConstant.iff_eventually_eq g).2 fun u₀ => ?_
  obtain ⟨K, β, θ, h, -⟩ := exists_isTurning_of_isTransversePosition hψ hj.isClosed_wall
    (hp u₀) (hT u₀) (hran u₀) isOpen_univ fun q _ _ => mem_univ q
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_isTurning hψ hj.isClosed_wall hc he hp h)
  filter_upwards [Metric.ball_mem_nhds u₀ hδ] with v hv
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, dist (u₀ + t * (v - u₀)) u₀ < δ := fun t ht => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2)
      (by simpa [Real.dist_eq] using hv)
  obtain ⟨Z, -, hZ⟩ := IsTurning.exists_turned hψ (W := V₁ u₀) h
  obtain ⟨Z', -, hZ'⟩ := IsTurning.exists_turned hψ (W := V₁ v)
    (show IsTurning A ψ K β θ (V₁ v).frames (V₁ v).vertices from hball hv)
  rw [← hg u₀ (V₁ u₀) Z K β θ rfl rfl rfl h hZ,
    ← hg v (V₁ v) Z' K β θ rfl rfl rfl (hball hv) hZ']
  symm
  refine finsum_lifts_turn_family hj hn hψ hfun
    (C := fun t => C (u₀ + t * (v - u₀))) (D := fun t => D (u₀ + t * (v - u₀))) (s := s)
    (B := fun _ => β) (Θ := fun _ => θ) (fun i => ⟨?_, ?_⟩) (fun j => ⟨?_, ?_⟩)
    (fun t _ => hp _) (fun t _ => hT _) (h.continuous_β.comp continuous_snd)
    (h.continuous_θ.comp continuous_snd) h.isCompact (fun _ => h.eq_zero)
    (fun t ht => hball (hin t ht)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hc i).1.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
      contDiff_snd).contMDiff
  · exact (hc i).2.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (u₀ + p.1 * (v - u₀), p.2))
  · exact (he j).1.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩
  · exact (he j).2.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (u₀ + p.1 * (v - u₀), p.2)).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩
  all_goals simp only [zero_mul, add_zero, one_mul, add_sub_cancel]
  exacts [hZ.1, hZ.2.1, hZ.2.2, hZ'.1, hZ'.2.1, hZ'.2.2]

omit hd in
/-- **Good families keep the sum.**  Let a family of webs in the compact set and a smooth path of
parameters be given, the push at each time putting the web of this time in transverse position.
Then the sums at the two ends are equal. -/
theorem hasSweepSum_eq_of_family
    {C : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (D p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    {b : ℝ → ℝ × ℝ} (hb : ContDiff ℝ ∞ b)
    (hdb : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (b u) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ Kc {b u} (C u) (D u))
    {W W' : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames (C 0) (D 0))
    (hv : W.vertices = webVertices (D 0)) (hs : W.states = webStates (D 0) s)
    (hf' : W'.frames = webFrames (C 1) (D 1)) (hv' : W'.vertices = webVertices (D 1))
    (hs' : W'.states = webStates (D 1) s) {m m' : M}
    (hm : HasSweepSum pr A ψ χ f (b 0) W m)
    (hm' : HasSweepSum pr A ψ χ f (b 1) W' m') : m = m' := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmap : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  -- the pushed family, which is at rest outside `[0, 1]`
  choose Φ hΦ hΦb using fun u => hdb (σ u) (hσ u)
  set P := fun u => wallPush ψ χ (b (σ u))
  set C' := fun u => moved (P u) (C (σ u)) with hC'
  set D' := fun u => moved (P u) (D (σ u)) with hD'
  have hPΦ : ∀ u, P u = ⇑(Φ u) := fun u => (hΦ u).symm
  have hP : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => P z.1 z.2 :=
    hw.isWallChart.isFibreChart.contMDiff_implant
      (Φ := fun u q => q + pushDisp χ (b (σ u), q))
      (contDiff_snd.add ((contDiff_pushDisp hw.contDiff).comp
        (((hb.comp Real.smoothTransition.contDiff).comp contDiff_fst).prodMk contDiff_snd)))
      hw.hasCompactSupport.isCompact
      fun u q hq => by rw [pushDisp_of_notMem_tsupport _ hq, add_zero]
  have hcP : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (C' p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => C' p.1 i p.2 := by
    intro i
    have h := contMDiffOn_moved_curves hP (s := univ) (F := C) i
      (by rw [univ_prod_univ]; exact ⟨(hc i).1.contMDiffOn, (hc i).2.continuousOn⟩)
      Real.smoothTransition.contDiff
    rw [univ_prod_univ, contMDiffOn_univ, continuousOn_univ] at h
    exact h
  have heP : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (D' p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D' p.1 j p.2) (univ ×ˢ Icc 0 1) := fun j =>
    contMDiffOn_moved_curves hP j (he j) Real.smoothTransition.contDiff
  have hpP : ∀ u, IsWebParam n (C' u) (D' u) := fun u => by
    simp only [hC', hD', hPΦ u]
    exact (hgood _ (hσ u)).1.tangentMap_diffeomorph (Φ u) (hΦb u)
  have hTP : ∀ u, IsTransversePosition A (C' u) (D' u) := fun u => (hgood _ (hσ u)).2.2 _ rfl
  -- the webs of the family and their sums
  let V : ℝ → FramedWeb (𝓡∂ 2) S n := fun u =>
    ⟨_, _, _, nC, nE, C (σ u), D (σ u), s, (hgood _ (hσ u)).1, rfl, rfl, rfl⟩
  have hVK : ∀ u, Sigma.fst '' (V u).frames ⊆ Kc := fun u =>
    (hgood _ (hσ u)).2.1.trans interior_subset
  choose g hgs huniq using fun u => hw.existsUnique_hasSweepSum hj hn hfun htwist
    ⟨Φ u, hΦ u, hΦb u⟩ (W := V u) (hgood _ (hσ u)).1 rfl rfl rfl (hVK u) (hTP u)
  have hfr : ∀ u, webFrames (C' u) (D' u) = tangentPairMap (P u) '' (V u).frames := fun u => by
    simp only [hC', hD', hPΦ u]
    exact webFrames_moved (hgood _ (hσ u)).1 (Φ u)
  have hvx : ∀ u, webVertices (D' u) = P u '' (V u).vertices := fun u => by
    simp only [hD', hPΦ u]
    exact webVertices_moved (Φ u)
  have hst : ∀ u k, webStates (D' u) s k = P u '' (V u).states k := fun u k => by
    simp only [hD', hPΦ u]
    exact congrFun (webStates_moved (Φ u) s) k
  suffices hloc : IsLocallyConstant g by
    have h01 := hloc.apply_eq_of_preconnectedSpace 0 1
    have e0 : σ 0 = 0 := Real.smoothTransition.zero
    have e1 : σ 1 = 1 := Real.smoothTransition.one
    have hV0 : V 0 = W := by
      refine FramedWeb.ext ?_ ?_ ?_ <;> simp only [V, e0]
      exacts [hf.symm, hv.symm, hs.symm]
    have hV1 : V 1 = W' := by
      refine FramedWeb.ext ?_ ?_ ?_ <;> simp only [V, e1]
      exacts [hf'.symm, hv'.symm, hs'.symm]
    rw [huniq 0 m (by rw [hV0, e0]; exact hm), huniq 1 m' (by rw [hV1, e1]; exact hm'), h01]
  refine isLocallyConstant_of_turned hj hn hfun hw.isWallChart hcP heP hpP hTP (s := s)
    (fun u p hp' hpA => ?_) g
    (fun u W₁ W₂ K β θ h1 h2 h3 h h' => hgs u (h1.trans (hfr u)) (h2.trans (hvx u))
      (fun k => (congrFun h3 k).trans (hst u k)) h h')
  rw [hfr u] at hp'
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp'
  exact hw.wallPush_mem_range _ (hVK u ⟨z, hz, rfl⟩) hpA

omit hd in
/-- **Steps keep the sum.**  The sums at `a` of the two ends of a step through which `a` is good
are equal. -/
theorem hasSweepSum_sweepStep
    (hd : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    {T : Set (ℝ × ℝ)} (ha : a ∈ T)
    {x y : (Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ×
      (Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    (hstep : SweepStep n A ψ χ Kc T x y) {W W' : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames x.1 x.2)
    (hv : W.vertices = webVertices x.2) (hs : W.states = webStates x.2 s)
    (hf' : W'.frames = webFrames y.1 y.2) (hv' : W'.vertices = webVertices y.2)
    (hs' : W'.states = webStates y.2 s) {m m' : M} (hm : HasSweepSum pr A ψ χ f a W m)
    (hm' : HasSweepSum pr A ψ χ f a W' m') : m = m' := by
  obtain ⟨C, D, hc, he, hg, rfl, rfl⟩ := hstep
  exact hw.hasSweepSum_eq_of_family hj hn hfun htwist hc he (b := fun _ => a) contDiff_const
    (fun _ _ => hd)
    (fun u hu => ⟨(hg u hu).1, (hg u hu).2.1, fun z hz => by
      rw [mem_singleton_iff.1 hz]; exact (hg u hu).2.2 a ha⟩)
    hf hv hs hf' hv' hs' hm hm'

end IsSweepWindow

end Value

end Skein.SLnCut
