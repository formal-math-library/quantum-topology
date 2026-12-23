/-
Isotopy extension for bands and annuli in space.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.PieceExtension
import Canon.Lemmas.Tangle.FramingClass

/-!
# Isotopy extension for surfaces in space

A smooth family of embedded bands and annuli in space, given by maps of the plane that are periodic
along the annuli, is carried along by a family of diffeomorphisms of space.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.thickened`: a surface with its normals.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_supportedFamily_of_surfaces`
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

/-- The surface `F` with its normals: the last coordinate runs along the cross product of the two
partial derivatives. -/
def thickened (F : ℝ × ℝ → ℝ × ℝ × ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  F p.1 + p.2 • cross (fderiv ℝ F p.1 (1, 0)) (fderiv ℝ F p.1 (0, 1))

/-- A surface with its normals is immersed along the surface, where the surface is immersed. -/
theorem bijective_fderiv_thickened {F : ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F) {x : ℝ × ℝ}
    (h : Injective (fderiv ℝ F x)) : Bijective (fderiv ℝ (thickened F) (x, 0)) := by
  have hd : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun y => fderiv ℝ F y v := fun v =>
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set n : ℝ × ℝ → ℝ × ℝ × ℝ := fun y => cross (fderiv ℝ F y (1, 0)) (fderiv ℝ F y (0, 1)) with hn
  have hnc : ContDiff ℝ ∞ n := Curve.contDiff_cross_comp (hd _) (hd _)
  have h1 : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
      HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => f p.1)
        ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (x, 0) := fun hf =>
    ((hf.differentiable (by simp) x).hasFDerivAt).comp (x, (0 : ℝ)) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      (x, 0) := hasFDerivAt_snd
  have h4 : HasFDerivAt (thickened F) _ (x, 0) := (h1 hF).add (h3.smul (h1 hnc))
  have h5 : ∀ v : (ℝ × ℝ) × ℝ, fderiv ℝ (thickened F) (x, 0) v =
      fderiv ℝ F x v.1 + v.2 • n x := fun v => by
    rw [h4.fderiv]
    simp [hn]
  have hli : LinearIndependent ℝ ![fderiv ℝ F x (1, 0), fderiv ℝ F x (0, 1)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have := (injective_iff_map_eq_zero _).1 h _ hab
    simpa using this
  have hsplit : ∀ v : ℝ × ℝ, fderiv ℝ F x v =
      v.1 • fderiv ℝ F x (1, 0) + v.2 • fderiv ℝ F x (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (by ext <;> simp)
  have h6 : Injective (fderiv ℝ (thickened F) (x, 0)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [h5, hsplit] at hv
    have h7 := congrArg (dotL (n x)) hv
    simp only [map_add, map_smul, hn, dotL_cross_left, dotL_cross_right, smul_eq_mul, mul_zero,
      zero_add, map_zero] at h7
    have h8 := (mul_eq_zero.1 h7).resolve_right (dotL_cross_self_pos hli).ne'
    rw [h8, zero_smul, add_zero] at hv
    obtain ⟨h9, h10⟩ := LinearIndependent.pair_iff.1 hli _ _ hv
    exact Prod.ext (Prod.ext h9 h10) h8
  exact ⟨h6, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h6⟩

/-- **Isotopy extension for surfaces.**  Let `F u i` be a smooth family of maps of the plane to
space, the `i`-th with the period `P i` in the first coordinate, and let them be immersed and, up to
the periods, jointly injective on compact sets `K i` at all times between `0` and `1`.  Suppose that
every point of these sets moves inside the open set `O` or stands still together with the points
near it.  Then a family of diffeomorphisms supported in `O` carries the points near these sets at
the time `0` to those at the time `1`. -/
theorem exists_supportedFamily_of_surfaces {ι : Type*} [Finite ι]
    {F : ℝ → ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2) {P : ι → ℝ}
    (hP : ∀ u i t s, F u i (t + P i, s) = F u i (t, s)) {K : ι → Set (ℝ × ℝ)}
    (hK : ∀ i, IsCompact (K i))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, F u i x = F u j y →
      i = j ∧ ∃ k : ℤ, y = (x.1 + k * P i, x.2))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ K i, Injective (fderiv ℝ (F u i) x))
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hmaps : ∀ i, ∀ x ∈ K i, (∀ u ∈ Icc (0 : ℝ) 1, F u i x ∈ O) ∨
      ∀ᶠ y in 𝓝 x, ∀ u, F u i y = F 0 i y) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), Θ 1 (F 0 i x) = F 1 i x := by
  let e : ℝ → ι → (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun u i => thickened (F u i)
  let K' : ι → Set ((ℝ × ℝ) × ℝ) := fun i => K i ×ˢ {0}
  have hF' : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (hF i).comp (contDiff_const.prodMk contDiff_id)
  have hder' : ∀ i (v : ℝ × ℝ), ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => fderiv ℝ (F p.1 i) p.2 v :=
    fun i v => ContDiff.fderiv_apply (f := fun p : ℝ × ℝ × ℝ => F p.1 i) (n := ∞) (m := ∞)
      (g := Prod.snd) (k := fun _ => v)
      ((hF i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      contDiff_const (by simp)
  have he : ∀ i, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × ℝ => e p.1 i p.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × ℝ => (p.1, p.2.1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × ℝ => p.2.2 := by fun_prop
    exact ((hF i).comp h1).add (h2.smul (Curve.contDiff_cross_comp ((hder' i _).comp h1)
      ((hder' i _).comp h1)))
  have hcore : ∀ u i x, e u i (x, 0) = F u i x := fun u i x => by simp [e, thickened]
  have hPk : ∀ u i (k : ℤ) t s, F u i (t + k * P i, s) = F u i (t, s) := fun u i k t s =>
    (show Periodic (fun t => F u i (t, s)) (P i) from fun t => hP u i t s).int_mul k t
  have hper : ∀ u i (k : ℤ) (x : ℝ × ℝ) (r : ℝ), e u i ((x.1 + k * P i, x.2), r) = e u i (x, r) :=
    fun u i k x r => by
      have h1 : fderiv ℝ (F u i) (x.1 + k * P i, x.2) = fderiv ℝ (F u i) x := by
        have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := F u i) (x := x) ((k * P i, 0) : ℝ × ℝ)
        have h3 : (fun y : ℝ × ℝ => F u i (y + (k * P i, 0))) = F u i := funext fun y => by
          rw [show y + (k * P i, 0) = (y.1 + k * P i, y.2) by ext <;> simp]
          exact hPk u i k y.1 y.2
        rw [h3] at h2
        rw [h2]
        exact congrArg _ (by ext <;> simp)
      simp only [e, thickened, h1, hPk]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ K' i, Bijective (fderiv ℝ (e u i) x) := by
    rintro u hu i ⟨x, r⟩ ⟨hx, hr⟩
    obtain rfl : r = 0 := hr
    exact bijective_fderiv_thickened (hF' u i) (himm u hu i x hx)
  obtain ⟨Θ, hΘ, hev⟩ := FurtherNotions.exists_supportedFamily_of_pieces he (K := K')
    (fun i => (hK i).prod isCompact_singleton) hder
    (by
      rintro u hu i j ⟨x, r⟩ ⟨hx, hr⟩ ⟨y, r'⟩ ⟨hy, hr'⟩ h
      obtain rfl : r = 0 := hr
      obtain rfl : r' = 0 := hr'
      rw [hcore, hcore] at h
      obtain ⟨rfl, k, rfl⟩ := hinj u hu i j x hx y hy h
      exact (hper 0 i k x 0).symm)
    (by
      rintro i j ⟨x, r⟩ ⟨hx, hr⟩ ⟨y, r'⟩ ⟨hy, hr'⟩ h
      obtain rfl : r = 0 := hr
      obtain rfl : r' = 0 := hr'
      rw [hcore, hcore] at h
      obtain ⟨rfl, k, rfl⟩ := hinj 0 h0 i j x hx y hy h
      have h1 : ContDiff ℝ ∞ (e 0 i) := (he i).comp (contDiff_const.prodMk contDiff_id)
      obtain ⟨g, -, hg, -⟩ := FurtherNotions.exists_localInverse_of_bijective_fderiv h1.contDiffAt
        (hder 0 h0 i (x, 0) ⟨hx, rfl⟩)
      have h2 : Tendsto
          (fun p : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ => ((p.2.1.1 - k * P i, p.2.1.2), p.2.2))
          (𝓝 ((x, 0), ((x.1 + k * P i, x.2), 0))) (𝓝 (x, 0)) := by
        have : Continuous fun p : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ =>
            ((p.2.1.1 - k * P i, p.2.1.2), p.2.2) := by fun_prop
        simpa using this.tendsto ((x, 0), ((x.1 + k * P i, x.2), 0))
      filter_upwards [continuous_fst.continuousAt.eventually hg, h2.eventually hg] with p hp hp' h u
      have h3 := hper u i k (p.2.1.1 - k * P i, p.2.1.2) p.2.2
      have h4 := hper 0 i k (p.2.1.1 - k * P i, p.2.1.2) p.2.2
      simp only [sub_add_cancel, Prod.mk.eta] at h3 h4
      rw [h3, ← hp', ← h4, ← h, hp])
    hO
    (by
      rintro i ⟨x, r⟩ ⟨hx, hr⟩
      obtain rfl : r = 0 := hr
      refine (hmaps i x hx).imp (fun h u hu => by rw [hcore]; exact h u hu) fun h => ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_eventually_nhds.2 h)]
        with p hp u
      have h1 : F u i =ᶠ[𝓝 p.1] F 0 i := hp.mono fun y hy => hy u
      simp only [e, thickened, h1.eq_of_nhds, h1.fderiv_eq])
  refine ⟨Θ, hΘ, fun i => ?_⟩
  have h1 : ∀ᶠ p in 𝓝ˢ (K i) ×ˢ 𝓝 (0 : ℝ), Θ 1 (e 0 i p) = e 1 i p := by
    have := hev i
    rwa [(hK i).nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at this
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h1
  filter_upwards [hpa] with x hx
  have := hp hx hpb.self_of_nhds
  rwa [hcore, hcore] at this

end ComparisonTheorems.RibbonTangleFunctor

end
