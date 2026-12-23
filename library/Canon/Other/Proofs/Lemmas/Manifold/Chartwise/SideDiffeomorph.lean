import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.BandCurve
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.MarkedNull
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideNull
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# A germ extends over a side of an end surface

If a germ along end surfaces which keeps the sides carries a cut system that is null-homotopic
below height one to one that is, then it extends to a diffeomorphism of the lower sides.

## Main results

* `Canon.exists_lowerExtension`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

/-- A side germ of two functions is one of their negatives. -/
theorem Chartwise.IsSideGerm.neg {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {h : N → ℝ} {h' : N' → ℝ}
    {φ : OpenPartialHomeomorph N N'} (hφ : Chartwise.IsSideGerm h h' φ) :
    Chartwise.IsSideGerm (-h) (-h') φ where
  contMDiffOn := hφ.contMDiffOn
  contMDiffOn_symm := hφ.contMDiffOn_symm
  subset_source := fun x hx => hφ.subset_source (neg_eq_zero.1 hx : h x = 0)
  image_eq := by simpa using hφ.image_eq
  pos_iff := fun x hx => by
    simp only [Pi.neg_apply, neg_pos]
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, hφ.pos_iff x hx, Ne, Ne,
      hφ.eq_zero_iff hx]

variable {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
  [T2Space M'] [CompactSpace M'] [PreconnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {Sig Sig' : Type*} [TopologicalSpace Sig] [CompactSpace Sig] [TopologicalSpace Sig']
  [CompactSpace Sig'] {f : C(M, ℝ)} {f' : C(M', ℝ)} {e : Sig × ℝ → M} {e' : Sig' × ℝ → M'}
  {H g g₀ : M → ℝ} {H' g' : M' → ℝ} {o : ManifoldOrientation (𝓡 3) M}

/-- A germ that carries a cut system which is null below height one to one which is extends to
a diffeomorphism of the lower sides. -/
theorem exists_lowerExtension (hl : IsLevelProduct f e) (hH : IsEndSurface e H)
    (hg : IsSideFunction f e H g) (hl' : IsLevelProduct f' e') (hH' : IsEndSurface e' H')
    (hg' : IsSideFunction f' e' H' g') (hB : Chartwise.SpheresBoundBalls (f ⁻¹' Iio 1))
    (hB' : Chartwise.SpheresBoundBalls (f' ⁻¹' Iio 1)) (hne : ∃ x, f x = 1)
    (hne' : ∃ x, f' x = 1) {ψ : OpenPartialHomeomorph M M'}
    (hψ : Chartwise.IsSideGerm (-g) (-g') ψ) (m : Chartwise.LevelModel o g₀)
    (hz : ∀ x, g₀ x = 0 ↔ g x = 0) {n : ℕ} {b : Fin n → ℝ × ℝ → m.surface.carrier}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i)) (hd : Pairwise (Disjoint on fun i => range (b i)))
    (hc : IsConnected (coreCompl b)) (hn : homTwoCard m.surface.carrier = 2 ^ (2 * n))
    (hnull : ∀ i, ∃ (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f ⁻¹' Iio 1))
      (R' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f' ⁻¹' Iio 1)),
      R.Nullhomotopic ∧ R'.Nullhomotopic ∧ (∀ v, (R' v : M') = ψ (R v)) ∧
      ∀ x : ℝ, (R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ : M) =
        m.collar (b i (x, 0), 0)) :
    ∃ Ψ : OpenPartialHomeomorph M M', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ {x | 0 ≤ -(g x)} ⊆ Ψ.source ∧
      Ψ '' {x | 0 ≤ -(g x)} = {x | 0 ≤ -(g' x)} ∧ ∀ᶠ x in 𝓝ˢ {x | g x = 0}, Ψ x = ψ x := by
  have hneg : {x | (-g) x = 0} = {x | g x = 0} := by simp
  choose R R' hR hR' hval hcore using hnull
  choose a ha hinj hleft ha0 hsph hexp using fun i => m.exists_curveMap (hb i)
  have hzero : ∀ i v, g (R i v) = 0 := fun i v => by
    obtain ⟨x, hx⟩ : ∃ x, turnPolar (x, 1) = (v : EuclideanSpace ℝ (Fin 2)) :=
      ⟨_, by simpa [mem_sphere_zero_iff_norm.1 v.2] using
        turnPolar_arg (v : EuclideanSpace ℝ (Fin 2))⟩
    obtain rfl : (⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ : sphere _ _) = v := Subtype.ext hx
    rw [hcore, ← hz]
    exact (m.zero_iff _ 0).2 rfl
  have hcircle : ∀ i, a i '' sphere 0 1 = range fun x : ℝ => m.collar (b i (x, 0), 0) := by
    intro i
    refine Subset.antisymm (image_subset_iff.2 fun z hz' => ?_) (range_subset_iff.2 fun x =>
      ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), hexp i x⟩)
    obtain ⟨x, rfl⟩ := hsph i z hz'
    exact ⟨x, (hexp i x).symm⟩
  have hrange : ∀ p, g (m.collar (p, 0)) = 0 := fun p => (hz _).1 ((m.zero_iff p 0).2 rfl)
  have hcmap : {x | g x = 0} \ ⋃ i, a i '' sphere 0 1 =
      (fun p => m.collar (p, 0)) '' coreCompl b := by
    ext y
    simp only [hcircle, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, mem_range, not_exists, mem_image,
      coreCompl]
    constructor
    · rintro ⟨hy, hoff⟩
      obtain ⟨p, rfl⟩ : y ∈ range fun p => m.collar (p, 0) :=
        m.range_zero.symm.subset ((hz y).2 hy)
      exact ⟨p, fun i t ht => hoff i t (by rw [ht]), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hrange p, fun i t ht => hp i t (congrArg Prod.fst (m.injective ht))⟩
  refine (Chartwise.exists_extension_side (hg.isRegularSide hl hH)
    (hg'.isRegularSide hl' hH') (hg.spheresBoundBalls hl hH hB hne)
    (hg'.spheresBoundBalls hl' hH' hB' hne') hψ (r := 1 / 2) (R := 3 / 2) (by norm_num)
    (by norm_num)
    (by norm_num) a ha hinj hleft
    (fun i z _ => by simp [(hz _).1 (ha0 i z)]) (fun i j hij => ?_) ?_ ?_ (fun i => ?_)
    fun i => ?_).imp fun Ψ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, hneg ▸ h5⟩
  · change Disjoint (a i '' sphere 0 1) (a j '' sphere 0 1)
    rw [hcircle, hcircle]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (hd hij) ⟨(x, 0), rfl⟩ ⟨(y, 0), congrArg Prod.fst (m.injective hy)⟩
  · rw [hneg, hcmap]
    exact hc.image _ (m.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
  · refine le_of_eq (Eq.trans ?_ hn)
    refine (homTwoCard_congr (m.zeroHomeomorph.trans (Homeomorph.setCongr ?_))).symm
    ext x
    simp only [mem_ofPred_eq, Pi.neg_apply, neg_eq_zero, hz x]
    rfl
  · let RK : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | 0 ≤ -(g x)}) :=
      ⟨fun v => ⟨R i v, by simp [hzero i v]⟩, by fun_prop⟩
    obtain ⟨F, hF, hFK, hFe⟩ := exists_planeDisc_of_nullhomotopic
      (hg.nullhomotopic_nonpos hl hH (R := RK) (hR i))
    refine ⟨F, hF, fun z hz' => hFK hz', fun z hz' => ?_⟩
    obtain ⟨x, rfl⟩ := hsph i z (mem_sphere_zero_iff_norm.2 hz')
    rw [hFe, hexp]
    exact hcore i x
  · have hs : ∀ v, (R i v : M) ∈ {x | (-g) x = 0} := fun v => by
      rw [hneg]
      exact hzero i v
    let RK : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | 0 ≤ -(g' x)}) :=
      ⟨fun v => ⟨R' i v, by
        change 0 ≤ -(g' (R' i v))
        have h0 := (hψ.eq_zero_iff (hψ.subset_source (hs v))).2 (hs v)
        rw [← hval] at h0
        exact h0.ge⟩, by fun_prop⟩
    obtain ⟨F, hF, hFK, hFe⟩ := exists_planeDisc_of_nullhomotopic
      (hg'.nullhomotopic_nonpos hl' hH' (R := RK) (hR' i))
    refine ⟨F, hF, fun z hz' => hFK hz', fun z hz' => ?_⟩
    obtain ⟨x, rfl⟩ := hsph i z (mem_sphere_zero_iff_norm.2 hz')
    rw [hFe]
    change (R' i _ : M') = ψ (a i _)
    rw [hval, hexp, hcore]

end Canon
