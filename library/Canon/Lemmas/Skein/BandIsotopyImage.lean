/-
Isotopies of bands under maps which are embeddings near the cores.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Isotopies of bands under maps which are embeddings near the cores

An isotopy of bands of a manifold `M` and a smooth map `f : M → N` give a family of maps of the
strips into `N`.  It is a family of bands at the two ends as soon as `f` is an injective
immersion on the two end links, and it is an isotopy of framed links of `N` as soon as `f` is an
injective immersion also along the cores of the bands at the intermediate times:
`Skein.FramedLink.isotopic_image_of_core_mem`.  This is how an isotopy of the 3-sphere is
projected to `ℝ³` from a point which the cores never meet, although the bands may sweep over it.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth map which is injective, with injective differential and with interior values, along the
cores of a family of bands carries it to a family of band germs. -/
theorem IsBandFamily.isBandGerm_comp {f : M → N} (hf : ContMDiff I J ∞ f) {W : Set M}
    (hinj : InjOn f W) (hd : ∀ y ∈ W, Injective (mfderiv I J f y))
    (hint : ∀ y ∈ W, J.IsInteriorPoint (f y)) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hW : ∀ i s, b i (s, 0) ∈ W) : IsBandGerm J fun i p => f (b i p) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hb
  have h00 : |(0 : ℝ)| ≤ 1 := by simp
  refine ⟨fun i => hf.comp (h1 i), fun i s t => congrArg f (h2 i s t), fun i s => ?_,
    fun i j s s' h => ?_, fun i s => hint _ (hW i s)⟩
  · have e : mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => f (b i p)) (s, 0) =
        (mfderiv I J f (b i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)) :=
      mfderiv_comp (s, 0) (hf.mdifferentiableAt (by simp)) ((h1 i).mdifferentiableAt (by simp))
    rw [e]
    exact (hd _ (hW i s)).comp (h3 i s 0 h00)
  · obtain ⟨hij, -, hk⟩ := h4 i j s 0 s' 0 h00 h00 (hinj (hW i s) (hW j s') h)
    exact ⟨hij, hk⟩

/-- **Isotopies of bands under a map which is an embedding near the cores.**  Let `F u` be an
isotopy of bands of `M` and `f : M → N` a smooth map which is injective, with injective
differential and with interior values, on a set `W` containing the bands at the times `0` and
`1` and the core curves at all times of `[0, 1]`.  Then the images under `f` of the framed links
at the times `0` and `1` are isotopic framed links of `N`.  Nothing is asked of `f` on the bands
at the intermediate times away from their cores. -/
theorem FramedLink.isotopic_image_of_core_mem [IsManifold J ∞ N] [T2Space N] {f : M → N}
    (hf : ContMDiff I J ∞ f) {W : Set M} (hinj : InjOn f W)
    (hd : ∀ y ∈ W, Injective (mfderiv I J f y)) (hint : ∀ y ∈ W, J.IsInteriorPoint (f y)) {n : ℕ}
    {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) (h0W : bandSet (F 0) ⊆ W)
    (h1W : bandSet (F 1) ⊆ W) (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, F u i (s, 0) ∈ W)
    {K K' : FramedLink J N} (hK : (K : Set N) = f '' bandSet (F 0))
    (hK' : (K' : Set N) = f '' bandSet (F 1)) : K.IsotopicB K' := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact FramedLink.isotopic_of_isBandGerm_family (Φ := fun u i p => f (F u i p))
    (fun i => hf.comp (hF i))
    (fun u hu => (hband u hu).isBandGerm_comp hf hinj hd hint (hcore u hu))
    ((hband 0 hu0).comp_of_injOn hf (hinj.mono h0W) (fun x hx => hd x (h0W hx))
      fun x hx => hint x (h0W hx))
    ((hband 1 hu1).comp_of_injOn hf (hinj.mono h1W) (fun x hx => hd x (h1W hx))
      fun x hx => hint x (h1W hx))
    (by rw [hK, bandSet_comp]) (by rw [hK', bandSet_comp])

end Skein
