/-
Motions of one half of a stack, for the locality of skein categories in Cooke, Excision of skein
categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.FigureFrame
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack

/-!
# Motions of the halves of a stack

When the figure of a diagram consists of the retractions of two diagrams to the two halves, a
motion with compact support between the bottom and the top that moves one of them through
diagrams acts, retracted to that half, on the whole and leaves the other half alone.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_of_half_motion`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M}
  {A D A' B' A'' B'' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **A motion of one half.** A motion with compact support inside moves a diagram made of two
halves to an isomorphic diagram made of the moved half and the other one. -/
theorem exists_isomorphic_of_half_motion {H : SurfaceDiagram U A D}
    {T : SurfaceDiagram U A' B'} {O : SurfaceDiagram U A'' B''} {top : Bool}
    (hH : H.figure =
      T.figure.mapSpace (surfaceSqueeze top) ⊔ O.figure.mapSpace (surfaceSqueeze (!top)))
    {Φ : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => Φ z.1 z.2))
    (hKc : IsCompact K) (hK : K ⊆ (U : Set M) ×ˢ Ioo 0 1) (h0 : ∀ x, Φ 0 x = x)
    (hid : ∀ σ, ∀ x ∉ K, Φ σ x = x) (hinj : ∀ σ ∈ Icc (0 : ℝ) 1, Injective (Φ σ))
    (hdet : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x, 0 < det3 (spaceMapDeriv (Φ σ) x (1, 0, 0))
      (spaceMapDeriv (Φ σ) x (0, 1, 0)) (spaceMapDeriv (Φ σ) x (0, 0, 1)))
    (hup : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (Φ σ) (T.plaque c q) (spaceDeriv (T.plaque c) q (0, 1))).2.2) :
    ∃ H₁ : SurfaceDiagram U A D, H.SpaceIsotopic H₁ ∧ H₁.figure =
      (T.figure.mapSpace (Φ 1)).mapSpace (surfaceSqueeze top) ⊔
        O.figure.mapSpace (surfaceSqueeze (!top)) := by
  set q : M × ℝ → M × ℝ := surfaceSqueeze top with hq
  set p : M × ℝ → M × ℝ := surfaceHeightMap fun t => 2 * t - level top with hp
  have hpq : ∀ x, p (q x) = x := fun x => Prod.ext rfl (by
    simp only [hp, hq, surfaceHeightMap, surfaceSqueeze]
    ring)
  have hqp : ∀ x, q (p x) = x := fun x => Prod.ext rfl (by
    simp only [hp, hq, surfaceHeightMap, surfaceSqueeze]
    ring)
  have hqs : ∀ t : Bool, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (surfaceSqueeze t : M × ℝ → M × ℝ) := fun t =>
    contMDiff_surfaceHeightMap ((contDiff_const.add contDiff_id).div_const 2)
  have hps : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ p :=
    contMDiff_surfaceHeightMap ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hqd : ∀ (x : M × ℝ) v, spaceMapDeriv q x v = (v.1, v.2.1, v.2.2 / 2) := fun x v => by
    refine (spaceMapDeriv_surfaceHeightMap (φ := fun s => (level top + s) / 2)
      (by fun_prop) v).trans ?_
    rw [(((hasDerivAt_id' x.2).const_add (level top)).div_const 2).deriv]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  have hpd : ∀ (x : M × ℝ) v, spaceMapDeriv p x v = (v.1, v.2.1, 2 * v.2.2) := fun x v => by
    refine (spaceMapDeriv_surfaceHeightMap (φ := fun t => 2 * t - level top)
      (by fun_prop) v).trans ?_
    simp
  set Ψ : ℝ → M × ℝ → M × ℝ := fun σ x => q (Φ σ (p x)) with hΨ
  have hΦt : ∀ σ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Φ σ) :=
    fun σ => hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => Ψ z.1 z.2) :=
    (hqs top).comp (hΦ.comp (contMDiff_fst.prodMk (hps.comp contMDiff_snd)))
  have hΨd : ∀ σ x v, spaceMapDeriv (Ψ σ) x v =
      ((spaceMapDeriv (Φ σ) (p x) (v.1, v.2.1, 2 * v.2.2)).1,
        (spaceMapDeriv (Φ σ) (p x) (v.1, v.2.1, 2 * v.2.2)).2.1,
        (spaceMapDeriv (Φ σ) (p x) (v.1, v.2.1, 2 * v.2.2)).2.2 / 2) := fun σ x v => by
    rw [hΨ, spaceMapDeriv_comp (Θ := fun y => Φ σ (p y)) ((hqs top).mdifferentiableAt (by simp))
        (((hΦt σ).comp hps).mdifferentiableAt (by simp)),
      spaceMapDeriv_comp ((hΦt σ).mdifferentiableAt (by simp)) (hps.mdifferentiableAt (by simp)),
      hqd, hpd]
  have hfix : ∀ σ x, p x ∉ K → Ψ σ x = x := fun σ x hx => by
    show q (Φ σ (p x)) = x
    rw [hid σ _ hx, hqp]
  have hev : ∀ {x : M × ℝ}, p x ∉ K → ∀ᶠ y in 𝓝 x, ∀ σ, Ψ σ y = y := fun hx =>
    ((hps.continuous.tendsto _).eventually (hKc.isClosed.isOpen_compl.eventually_mem hx)).mono
      fun y hy σ => hfix σ y hy
  have hlev := level_mem_Icc top
  have hKhalf : ∀ {x : M × ℝ}, p x ∈ K → x.1 ∈ U ∧ x.2 ∈ Ioo (0 : ℝ) 1 := fun {x} hx => by
    obtain ⟨hU, h1, h2⟩ := hK hx
    simp only [hp, surfaceHeightMap] at hU h1 h2
    exact ⟨hU, by linarith [hlev.1], by linarith [hlev.2]⟩
  obtain ⟨H₁, hiso, hH₁⟩ := H.exists_isomorphic_of_motion (F := Ψ) isOpen_univ (subset_univ _)
    hΨs.contMDiffOn (fun x _ => by simp only [hΨ, h0, hqp])
    (fun σ hσ x _ y _ e => by
      have e' := congrArg p e
      simp only [hΨ, hpq] at e'
      rw [← hqp x, ← hqp y, hinj σ hσ e'])
    (fun σ hσ x _ => by
      have e2 : spaceMapDeriv (Φ σ) (p x) ((0 : ℝ), (0 : ℝ), (2 : ℝ) * 1) =
          (2 : ℝ) • spaceMapDeriv (Φ σ) (p x) (0, 0, 1) := by
        rw [← spaceMapCLM_apply, ← spaceMapCLM_apply, ← map_smul]
        simp
      rw [hΨd, hΨd, hΨd]
      simp only [mul_zero, e2]
      have h := hdet σ hσ (p x)
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      linarith)
    (fun σ hσ c y hy => by
      by_cases hx : p (H.plaque c y) ∈ K
      swap
      · rw [spaceMapDeriv_of_eventually_eq_id ((hev hx).mono fun z hz => hz σ)]
        exact H.plaque_upward c y hy
      have hw : (unitSquare.domRestrict (H.plaque c), Arrow.mk (H.colouring.coupon c)) ∈
          H.figure.2 := ⟨c, rfl⟩
      rw [hH] at hw
      rcases hw with ⟨w, hwt, ew⟩ | ⟨w, hwt, ew⟩
      swap
      · have e1 : H.plaque c y = surfaceSqueeze (!top) (w.1 ⟨y, hy⟩) :=
          (congrFun (congrArg Prod.fst ew) ⟨y, hy⟩).symm
        have h2 := (hK hx).2
        obtain ⟨j, rfl⟩ := hwt
        have hwI := (O.plaque_mem j y hy).2
        rw [e1] at h2
        simp only [hp, surfaceHeightMap, surfaceSqueeze, mem_Ioo, domRestrict_apply] at h2
        cases top <;> simp [level] at h2 <;> linarith [hwI.1, hwI.2, h2.1, h2.2]
      obtain ⟨c', hc'⟩ := T.exists_plaque_eq_of_mem_figure hwt
      have hval : ∀ z ∈ unitSquare, H.plaque c z = q (T.plaque c' z) := fun z hz => by
        rw [hc' z hz]
        exact (congrFun (congrArg Prod.fst ew) ⟨z, hz⟩).symm
      have hd := spaceDeriv_eq_spaceMapDeriv_of_eqOn hy hval
        ((T.plaque_contMDiff c').1.mdifferentiableAt (by simp))
        ((T.plaque_contMDiff c').2.differentiable (by simp) y)
        ((H.plaque_contMDiff c).1.mdifferentiableAt (by simp))
        ((H.plaque_contMDiff c).2.differentiable (by simp) y)
        ((hqs top).mdifferentiableAt (by simp)).fst ((hqs top).mdifferentiableAt (by simp)).snd
        (0, 1)
      rw [hd, hval y hy, hqd, hΨd, hpq]
      simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      exact half_pos (hup σ hσ c' y hy))
    (fun σ hσ x _ h1 h2 => by
      by_cases hx : p x ∈ K
      · have hy : Φ σ (p x) ∈ K := by_contra fun hn =>
          hn (by rwa [hinj σ hσ (hid σ _ hn)])
        refine hKhalf (x := q (Φ σ (p x))) ?_
        rwa [hpq]
      · rw [hfix σ x hx]
        exact ⟨h1, h2⟩)
    fun e a _ => hev fun h => level_notMem_openUnit e (hKhalf h).2
  refine ⟨H₁, hiso, hH₁.trans ?_⟩
  have hmd : ∀ {f : M × ℝ → M × ℝ}, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f → ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f x := fun h x => h.mdifferentiableAt (by simp)
  have hΨ1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Ψ 1) :=
    hΨs.comp (contMDiff_const.prodMk contMDiff_id)
  have hmoved : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U X Y),
      (S.figure.mapSpace q).mapSpace (Ψ 1) = (S.figure.mapSpace (Φ 1)).mapSpace q := fun S => by
    rw [S.figure.mapSpace_comp (fun z _ => hmd hΨ1 _) (fun z _ => hmd (hqs top) _),
      S.figure.mapSpace_comp (fun z _ => hmd (hqs top) _) (fun z _ => hmd (hΦt 1) _)]
    exact congrArg (fun f => S.figure.mapSpace f) (funext fun y => congrArg (fun z => q (Φ 1 z))
      (hpq y))
  have hkept : (O.figure.mapSpace (surfaceSqueeze (!top))).mapSpace (Ψ 1) =
      O.figure.mapSpace (surfaceSqueeze (!top)) := by
    rw [O.figure.mapSpace_comp (fun z _ => hmd hΨ1 _) (fun z _ => hmd (hqs _) _)]
    refine O.mapSpace_figure_congr fun y hy => ?_
    refine (((hqs _).continuous.tendsto y).eventually (hev fun h => ?_)).mono fun z hz => hz 1
    obtain ⟨-, h1, h2⟩ := hK h
    have hyI := O.snd_mem_Icc_of_mem_support hy
    simp only [hp, surfaceHeightMap, surfaceSqueeze] at h1 h2
    cases top <;> simp [level] at h1 h2 <;> linarith [hyI.1, hyI.2]
  rw [hH, SurfaceFigure.mapSpace_sup, hmoved T, hkept]

end RibbonGraphB.SurfaceDiagram

end
