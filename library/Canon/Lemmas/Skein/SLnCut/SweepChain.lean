import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Skein.SLnCut.PositionCongr
import Canon.Lemmas.Skein.SLnCut.SweepEnd

/-!
# Invariance of the sum over lifts from the agreement of small parameters

If in a window any two small parameters which put one web in transverse position give it the same
sum, then every web of the window has a value, which does not change along isotopies in the
window; a window contains any given isotopy, and a web with a transverse drawing has the sum over
its lifts as value.  So webs with transverse drawings which are isotopic have equal sums.

## Main definitions

* `Skein.SLnCut.ParamsAgree pr A ψ χ f Kc`: small good parameters give equal sums.
* `Skein.SLnCut.HasSweepValue pr A ψ χ f Kc T W m`: the sum at all good parameters in `T` is `m`.

## Main results

* `Skein.SLnCut.finsum_lifts_eq_of_isotopic`: invariance for webs with transverse drawings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]

/-- Small parameters which put a web in the interior of the compact set of a window in transverse
position give the same sum. -/
def ParamsAgree (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (f : FramedWeb (𝓡∂ 2) S₀ n → M) (Kc : Set (S × ℝ)) : Prop :=
  ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 0, ∀ ⦃nC nE : ℕ⦄
    ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃W : FramedWeb (𝓡∂ 2) S n⦄, W.frames = webFrames c e → W.vertices = webVertices e →
    IsSweepGood n A ψ χ Kc {z.1, z.2} c e →
    ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f z.1 W m → HasSweepSum pr A ψ χ f z.2 W m' → m = m'

/-- The sum of the web `W` at every parameter in `T` which is good for it is `m`. -/
def HasSweepValue (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (f : FramedWeb (𝓡∂ 2) S₀ n → M) (Kc : Set (S × ℝ)) (T : Set (ℝ × ℝ))
    (W : FramedWeb (𝓡∂ 2) S n) (m : M) : Prop :=
  ∀ a ∈ T, ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄,
    W.frames = webFrames c e → W.vertices = webVertices e →
    IsSweepGood n A ψ χ Kc {a} c e → HasSweepSum pr A ψ χ f a W m

/-- The parameters in `T` are small: pushes by them are diffeomorphisms fixing the boundary and
any two of them give equal sums. -/
def IsSmallParams (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (f : FramedWeb (𝓡∂ 2) S₀ n → M) (Kc : Set (S × ℝ)) (T : Set (ℝ × ℝ)) : Prop :=
  T ∈ 𝓝 0 ∧ (∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x) ∧
    ∀ a ∈ T, ∀ a' ∈ T, ∀ ⦃nC nE : ℕ⦄
      ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃W : FramedWeb (𝓡∂ 2) S n⦄, W.frames = webFrames c e → W.vertices = webVertices e →
      IsSweepGood n A ψ χ Kc {a, a'} c e →
      ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f a W m → HasSweepSum pr A ψ χ f a' W m' → m = m'

variable {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {f : FramedWeb (𝓡∂ 2) S₀ n → M}
  {T : Set (ℝ × ℝ)} [T2Space S]

/-- Small parameters exist. -/
theorem IsSweepWindow.exists_isSmallParams (hw : IsSweepWindow o A ch ψ χ U Kc)
    (h : ParamsAgree pr A ψ χ f Kc) : ∃ T, IsSmallParams pr A ψ χ f Kc T := by
  obtain ⟨r, hr, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨Metric.ball 0 (min r δ), Metric.ball_mem_nhds _ (lt_min hr hδ), fun a ha => ?_,
    fun a ha a' ha' => ?_⟩
  · rw [mem_ball_zero_iff, lt_min_iff] at ha
    obtain ⟨φ, -, hφ, hb⟩ := hfam a ha.1
    exact ⟨φ 1, funext fun x => by rw [hφ, Real.smoothTransition.one, one_smul], hb 1⟩
  · rw [Metric.mem_ball, lt_min_iff] at ha ha'
    exact hball (y := (a, a')) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨ha.2, ha'.2⟩)

variable [T2Space S₀] (hj : IsCutMap pr A) (hn : 2 ≤ n)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f) (hw : IsSweepWindow o A ch ψ χ U Kc)
  (hT : IsSmallParams pr A ψ χ f Kc T)
include hj hn hfun htwist hw hT

namespace IsSweepWindow

omit [T2Space S₀] [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S] hn hfun htwist hw hT in
/-- Being good does not depend on the parametrisation. -/
theorem isSweepGood_congr {b : ℝ × ℝ}
    (hb : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ b ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    {nC' nE' : ℕ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {c' : Fin nC' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e' : Fin nE' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hg : IsSweepGood n A ψ χ Kc {b} c e) (hp' : IsWebParam n c' e')
    (hf : webFrames c' e' = webFrames c e) (hv : webVertices e' = webVertices e) :
    IsSweepGood n A ψ χ Kc {b} c' e' := by
  obtain ⟨Φ, hΦ, hΦb⟩ := hb
  refine ⟨hp', hf ▸ hg.2.1, fun z hz => ?_⟩
  obtain rfl := mem_singleton_iff.1 hz
  have h := hg.2.2 z rfl
  rw [← hΦ] at h ⊢
  refine h.congr_param hj.disjoint_wall_boundary
    (hg.1.tangentMap_diffeomorph Φ hΦb) (hp'.tangentMap_diffeomorph Φ hΦb) ?_ ?_
  · rw [webFrames_moved hp' Φ, webFrames_moved hg.1 Φ, hf]
  · rw [webVertices_moved Φ, webVertices_moved Φ, hv]

/-- A web in the interior of the compact set has a value. -/
theorem existsUnique_hasSweepValue (W : FramedWeb (𝓡∂ 2) S n)
    (hK : Sigma.fst '' W.frames ⊆ interior Kc) :
    ∃! m, HasSweepValue pr A ψ χ f Kc T W m := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  obtain ⟨a, ha, haT⟩ := ((hw.frequently_isTransversePosition hp
    (hf ▸ hK.trans interior_subset)).and_eventually hT.1).exists
  have hgood : IsSweepGood n A ψ χ Kc {a} c e :=
    ⟨hp, hf ▸ hK, fun b hb => by rw [mem_singleton_iff.1 hb]; exact ha⟩
  obtain ⟨m, hm, huniq⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist (hT.2.1 a haT)
    hp hf hv hs (hK.trans interior_subset) ha
  refine ⟨m, fun b hb nC' nE' c' e' hf' hv' hg => ?_,
    fun m' hm' => huniq m' (hm' a haT hf hv hgood)⟩
  have hgb := isSweepGood_congr hj (hT.2.1 b hb) hg hp (hf.symm.trans hf') (hv.symm.trans hv')
  obtain ⟨mb, hmb, -⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist (hT.2.1 b hb)
    hp hf hv hs (hK.trans interior_subset) (hgb.2.2 b rfl)
  rwa [hT.2.2 a haT b hb hf hv ⟨hp, hgb.2.1, by
    rintro z (rfl | rfl)
    exacts [ha, hgb.2.2 _ rfl]⟩ hm hmb]

omit htwist in
/-- A web with a transverse drawing has the sum over its lifts as value. -/
theorem finsum_lifts_eq_of_hasSweepValue {W : FramedWeb (𝓡∂ 2) S n}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s)
    (hK : Sigma.fst '' W.frames ⊆ interior Kc) (hTr : IsTransverseDrawing A c e) {m : M}
    (hm : HasSweepValue pr A ψ χ f Kc T W m) : ∑ᶠ V ∈ W.lifts pr, f V = m := by
  refine hw.finsum_lifts_eq_of_hasSweepSum_zero hj hn hfun hp hf hv hs
    (hK.trans interior_subset) hTr (hm 0 (mem_of_mem_nhds hT.1) hf hv ⟨hp, hf ▸ hK, fun b hb => ?_⟩)
  obtain rfl := mem_singleton_iff.1 hb
  have hid : wallPush ψ χ (0 : ℝ × ℝ) = id := funext fun x => hw.wallPush_zero x
  have hmoved : ∀ {κ : Type} (F : κ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      moved (wallPush ψ χ (0 : ℝ × ℝ)) F = F := fun F => by
    funext k t
    rw [moved, hid, tangentMap_id, id]
  rw [hmoved, hmoved]
  exact hTr.isTransversePosition

/-- **The value does not change along a family.** -/
theorem hasSweepValue_eq_of_family
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source)
    {C : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (D p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (C u) (D u))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, Sigma.fst '' webFrames (C u) (D u) ⊆ interior Kc)
    {W W' : FramedWeb (𝓡∂ 2) S n} (hf : W.frames = webFrames (C 0) (D 0))
    (hv : W.vertices = webVertices (D 0)) (hs : W.states = webStates (D 0) s)
    (hf' : W'.frames = webFrames (C 1) (D 1)) (hv' : W'.vertices = webVertices (D 1))
    (hs' : W'.states = webStates (D 1) s) {m m' : M}
    (hm : HasSweepValue pr A ψ χ f Kc T W m) (hm' : HasSweepValue pr A ψ χ f Kc T W' m') :
    m = m' := by
  let V : Icc (0 : ℝ) 1 → FramedWeb (𝓡∂ 2) S n := fun u =>
    ⟨_, _, _, nC, nE, C u, D u, s, hp u u.2, rfl, rfl, rfl⟩
  choose g hg hguniq using fun u : Icc (0 : ℝ) 1 =>
    hw.existsUnique_hasSweepValue hj hn hfun htwist hT (V u) (hK u u.2)
  suffices hloc : IsLocallyConstant g by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have h01 := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
      ⟨1, right_mem_Icc.2 zero_le_one⟩
    have h0 : W = V ⟨0, left_mem_Icc.2 zero_le_one⟩ := FramedWeb.ext hf hv hs
    have h1 : W' = V ⟨1, right_mem_Icc.2 zero_le_one⟩ := FramedWeb.ext hf' hv' hs'
    rw [hguniq _ m (h0 ▸ hm), hguniq _ m' (h1 ▸ hm'), h01]
  refine (IsLocallyConstant.iff_eventually_eq g).2 fun ⟨u₀, hu₀⟩ => ?_
  obtain ⟨a, ha, haT⟩ := ((hw.frequently_isTransversePosition (hp u₀ hu₀)
    ((hK u₀ hu₀).trans interior_subset)).and_eventually hT.1).exists
  obtain ⟨Φ, hΦ, hΦb⟩ := hT.2.1 a haT
  have hev := IsTransversePosition.eventually (n := n) hw.isClosed_wall hchart
    (c := fun u => moved (wallPush ψ χ a) (C u)) (e := fun u => moved (wallPush ψ χ a) (D u))
    (fun i => by rw [← hΦ]; exact Φ.contMDiff.comp (hc i).1)
    (fun j => by rw [← hΦ]; exact Φ.contMDiff.comp_contMDiffOn (he j).1)
    (U := Icc (0 : ℝ) 1) hu₀
    (fun u hu => by rw [← hΦ]; exact (hp u hu).tangentMap_diffeomorph Φ hΦb) ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  filter_upwards [(continuous_subtype_val.tendsto (⟨u₀, hu₀⟩ : Icc (0 : ℝ) 1)).eventually
    (Metric.ball_mem_nhds u₀ hδ)] with ⟨v, hv₀⟩ hvd
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, u₀ + t * (v - u₀) ∈ Icc (0 : ℝ) 1 ∧
      dist (u₀ + t * (v - u₀)) u₀ < δ := fun t ht => by
    refine ⟨⟨by nlinarith [ht.1, ht.2, hu₀.1, hv₀.1], by nlinarith [ht.1, ht.2, hu₀.2, hv₀.2]⟩, ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2)
      (by simpa [Real.dist_eq] using hvd)
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ Kc {a}
      (C (u₀ + t * (v - u₀))) (D (u₀ + t * (v - u₀))) := fun t ht =>
    ⟨hp _ (hin t ht).1, hK _ (hin t ht).1,
      fun b hb => by rw [mem_singleton_iff.1 hb]; exact hball (hin t ht).2 (hin t ht).1⟩
  have h0 : IsSweepGood n A ψ χ Kc {a} (C u₀) (D u₀) := by simpa using hgood 0 (by simp)
  have h1 : IsSweepGood n A ψ χ Kc {a} (C v) (D v) := by simpa using hgood 1 (by simp)
  symm
  refine hw.hasSweepSum_sweepStep hj hn hfun htwist (hT.2.1 a haT) (T := {a}) rfl
    (x := (C u₀, D u₀)) (y := (C v, D v)) ?_ (W := V ⟨u₀, hu₀⟩) (W' := V ⟨v, hv₀⟩) rfl rfl rfl
    rfl rfl rfl (hg _ a haT rfl rfl h0) (hg _ a haT rfl rfl h1)
  refine ⟨fun t => C (u₀ + t * (v - u₀)), fun t => D (u₀ + t * (v - u₀)),
    fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, hgood, by simp, by simp⟩
  · exact (hc i).1.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
      contDiff_snd).contMDiff
  · exact (hc i).2.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (u₀ + p.1 * (v - u₀), p.2))
  · exact (he j).1.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩
  · exact (he j).2.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (u₀ + p.1 * (v - u₀), p.2)).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩

end IsSweepWindow

omit [T2Space S₀] [T2Space S] hj hn hfun htwist hw hT in
/-- The points of a family of drawings over `[0, 1]` are in a compact set. -/
theorem exists_isCompact_of_family
    {C : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, Continuous fun p : ℝ × ℝ => (C p.1 i p.2).proj)
    (he : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (D p.1 j p.2).proj) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (C u) (D u)) :
    ∃ L : Set (S × ℝ), _root_.IsCompact L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Sigma.fst '' webFrames (C u) (D u) ⊆ L := by
  refine ⟨(⋃ i, (fun p : ℝ × ℝ => (C p.1 i p.2).proj) '' (Icc 0 1 ×ˢ Icc 0 1)) ∪
    ⋃ j, (fun p : ℝ × ℝ => (D p.1 j p.2).proj) '' (Icc 0 1 ×ˢ Icc 0 1),
    (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hc i)).union
      (isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((he j).mono (prod_mono (subset_univ _) subset_rfl))), fun u hu p hp' => ?_⟩
  rcases mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · have hper : Function.Periodic (fun t => (C u i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj (((hp u hu).1 i).2.1 t)
    have hfr : (C u i (Int.fract t)).proj = (C u i t).proj := by
      simpa [Int.self_sub_floor] using hper.sub_int_mul_eq (x := t) ⌊t⌋
    exact .inl (mem_iUnion.2 ⟨i, (u, Int.fract t),
      ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hfr⟩)
  · exact .inr (mem_iUnion.2 ⟨j, (u, t), ⟨hu, ht⟩, rfl⟩)

omit [T2Space S₀] [T2Space S] hj hn hfun htwist hw hT in
/-- **Isotopic webs with transverse drawings have equal sums**, if full turns do not matter and
small parameters of every window agree. -/
theorem finsum_lifts_eq_of_isotopic [T2Space S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
    {a b : Set S₀} (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 2 ≤ n)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    (htwist : ∀ e ψ, IsWallChart o (pr '' a) e ψ → IsTwistInvariant pr (pr '' a) ψ f)
    (hagree : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc →
      ParamsAgree pr (pr '' a) ψ χ f Kc)
    {nC' nE' : ℕ} {W W' : FramedWeb (𝓡∂ 2) S n} (hiso : W.Isotopic W')
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s)
    (hTr : IsTransverseDrawing (pr '' a) c e)
    {c' : Fin nC' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e' : Fin nE' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s' : Fin nE' → Bool → Fin n} (hp' : IsWebParam n c' e')
    (hf' : W'.frames = webFrames c' e') (hv' : W'.vertices = webVertices e')
    (hs' : W'.states = webStates e' s') (hTr' : IsTransverseDrawing (pr '' a) c' e') :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  have := h.t2Space
  have hj := h.isCutMap
  have hchart : ∀ x ∈ pr '' a, ∃ e ψ, IsWallChart o (pr '' a) e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, hψ, hsub⟩ := h.exists_isWallChart_subset_source (isCompact_singleton (x := x))
    exact ⟨e, ψ, hψ, hsub ⟨rfl, hx⟩⟩
  -- an isotopy lies in a compact set, and in a window around it keeps the value
  obtain ⟨L, hL, hkey⟩ : ∃ L : Set (S × ℝ), _root_.IsCompact L ∧
      Sigma.fst '' W.frames ⊆ L ∧ Sigma.fst '' W'.frames ⊆ L ∧
      ∀ e ψ χ U Kc T, IsSweepWindow o (pr '' a) e ψ χ U Kc →
        IsSmallParams pr (pr '' a) ψ χ f Kc T → L ⊆ interior Kc → ∀ m m',
        HasSweepValue pr (pr '' a) ψ χ f Kc T W m → HasSweepValue pr (pr '' a) ψ χ f Kc T W' m' →
        m = m' := by
    clear hp hf hv hs hTr hp' hf' hv' hs' hTr'
    induction hiso with
    | rel V V' hV =>
      obtain ⟨nC, nE, C, D, s, hc, he, hp, h0, h0v, h0s, h1, h1v, h1s⟩ := hV
      obtain ⟨L, hL, hsub⟩ := exists_isCompact_of_family (fun i => (hc i).1.continuous)
        (fun j => (he j).1.continuousOn) hp
      refine ⟨L, hL, h0 ▸ hsub 0 (by simp), h1 ▸ hsub 1 (by simp),
        fun e ψ χ U Kc T hw hT hLK m m' hm hm' => ?_⟩
      exact hw.hasSweepValue_eq_of_family hj hn hfun (htwist e ψ hw.isWallChart) hT hchart hc he hp
        (fun u hu => (hsub u hu).trans hLK) h0 h0v h0s h1 h1v h1s hm hm'
    | refl V =>
      obtain ⟨nC, nE, c, e, s, hp, hf, -, -⟩ := V.exists_param
      obtain ⟨L, hL, hsub⟩ := exists_isCompact_of_family (C := fun _ => c) (D := fun _ => e)
        (fun i => ((contMDiffOn_univ.1 (hp.1 i).1.1).continuous).comp continuous_snd)
        (fun j => (hp.2.1 j).1.1.continuousOn.comp continuousOn_snd fun q hq => hq.2)
        (fun _ _ => hp)
      have hV : Sigma.fst '' V.frames ⊆ L := hf ▸ hsub 0 (by simp)
      exact ⟨L, hL, hV, hV, fun e ψ χ U Kc T hw hT hLK m m' hm hm' =>
        (hw.existsUnique_hasSweepValue hj hn hfun (htwist e ψ hw.isWallChart) hT V
          (hV.trans hLK)).unique hm hm'⟩
    | symm V V' _ ih =>
      obtain ⟨L, hL, h1, h2, h3⟩ := ih
      exact ⟨L, hL, h2, h1, fun e ψ χ U Kc T hw hT hLK m m' hm hm' =>
        (h3 e ψ χ U Kc T hw hT hLK m' m hm' hm).symm⟩
    | trans V V' V'' _ _ ih ih' =>
      obtain ⟨L, hL, h1, h2, h3⟩ := ih
      obtain ⟨L', hL', h1', h2', h3'⟩ := ih'
      refine ⟨L ∪ L', hL.union hL', h1.trans subset_union_left, h2'.trans subset_union_right,
        fun e ψ χ U Kc T hw hT hLK m m' hm hm' => ?_⟩
      obtain ⟨k, hk, -⟩ := hw.existsUnique_hasSweepValue hj hn hfun (htwist e ψ hw.isWallChart) hT
        V' (h2.trans (subset_union_left.trans hLK))
      exact (h3 e ψ χ U Kc T hw hT (subset_union_left.trans hLK) m k hm hk).trans
        (h3' e ψ χ U Kc T hw hT (subset_union_right.trans hLK) k m' hk hm')
  obtain ⟨hW, hW', hval⟩ := hkey
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) S
  obtain ⟨Kc, hKc, hLK⟩ := exists_compact_superset hL
  obtain ⟨ch, ψ, χ, U, hw⟩ := exists_isSweepWindow h hKc
  obtain ⟨T, hT⟩ := hw.exists_isSmallParams (hagree ch ψ χ U Kc hw)
  have ht := htwist ch ψ hw.isWallChart
  obtain ⟨m, hm, -⟩ := hw.existsUnique_hasSweepValue hj hn hfun ht hT W (hW.trans hLK)
  obtain ⟨m', hm', -⟩ := hw.existsUnique_hasSweepValue hj hn hfun ht hT W' (hW'.trans hLK)
  rw [hw.finsum_lifts_eq_of_hasSweepValue hj hn hfun hT hp hf hv hs (hW.trans hLK) hTr hm,
    hw.finsum_lifts_eq_of_hasSweepValue hj hn hfun hT hp' hf' hv' hs' (hW'.trans hLK) hTr' hm']
  exact hval ch ψ χ U Kc T hw hT hLK m m' hm hm'

end Skein.SLnCut
