/-
Differentials of converging holomorphic maps between fibres converge.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Limit
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differentials along converging maps of fibres

When holomorphic maps between fibres of two ball families tend to a holomorphic map, they carry
converging tangent vectors of the fibres to converging tangent vectors: in fibred charts the maps
are holomorphic functions of one variable converging locally uniformly, so their derivatives
converge too.

## Main results

* `StableMappingClass.Recon.TendsToMap.tendsto_curveDeriv`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- The differential of a holomorphic map on an open set is continuous on the tangent bundle. -/
theorem continuousAt_tangentMap {V W : Type} {M N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℂ, V) ω M] [TopologicalSpace N]
    [ChartedSpace W N] [IsManifold 𝓘(ℂ, W) ω N] {Φ : M → N} {U : Set M} (hU : IsOpen U)
    (h : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, W) Φ U) {p : TangentBundle 𝓘(ℂ, V) M} (hp : p.1 ∈ U) :
    ContinuousAt (tangentMap 𝓘(ℂ, V) 𝓘(ℂ, W) Φ) p := by
  refine ContinuousOn.continuousAt ?_
    ((hU.preimage (FiberBundle.continuous_proj V (TangentSpace 𝓘(ℂ, V)))).mem_nhds hp)
  have hc := (contMDiffOn_omega_of_mdifferentiableOn hU h).continuousOn_tangentMapWithin
    (by simp) hU.uniqueMDiffOn
  exact hc.congr fun q hq => (tangentMapWithin_eq_tangentMap
      (hU.uniqueMDiffWithinAt hq) (h.mdifferentiableAt (hU.mem_nhds hq))).symm

/-- The differential of a map `u ↦ (G u, a)` of the plane, on the tangent bundles. -/
theorem tangentMap_prodMk {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {G : ℂ → ℂ}
    (a : P) (q : TangentBundle 𝓘(ℂ) ℂ) (hG : DifferentiableAt ℂ G q.1) :
    tangentMap 𝓘(ℂ) 𝓘(ℂ, ℂ × P) (fun u => (G u, a)) q =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, ℂ × P)).symm
        ((G q.1, a), ((tangentBundleModelSpaceHomeomorph 𝓘(ℂ) q).2 * deriv G q.1, (0 : P))) := by
  have h : HasFDerivAt (fun u => (G u, a))
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G q.1)).prod (0 : ℂ →L[ℂ] P)) q.1 :=
    hG.hasDerivAt.hasFDerivAt.prodMk (hasFDerivAt_const a q.1)
  rw [tangentMap, h.hasMFDerivAt.mfderiv]
  exact congrArg (Bundle.TotalSpace.mk _) (Prod.ext rfl rfl)

variable {g n d d' : ℕ}

/-- A family has fibred charts centred at every point of a fibre, giving charts of the nearby
fibres. -/
theorem BallFamilyData.exists_fibreCharts (B : BallFamilyData g n d) (b₀ : BallBase d)
    (x₀ : (B.curve b₀).carrier) :
    ∃ (Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ)))
      (ψ : ∀ b, OpenPartialHomeomorph (B.curve b).carrier ℂ),
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ Φ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm Φ.target ∧
      B.incl b₀ x₀ ∈ Φ.source ∧ Φ (B.incl b₀ x₀) = (0, 0) ∧
      ∀ b, ψ b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve b).carrier ∧
        (ψ b).source = B.incl b ⁻¹' Φ.source ∧ (∀ x, ψ b x = (Φ (B.incl b x)).1) ∧
        (∀ x ∈ (ψ b).source, Φ (B.incl b x) = (ψ b x, (b : Fin d → ℂ) - b₀)) ∧
        (ψ b).target = (fun z => (z, (b : Fin d → ℂ) - b₀)) ⁻¹' Φ.target ∧
        ∀ z ∈ (ψ b).target, B.incl b ((ψ b).symm z) = Φ.symm (z, (b : Fin d → ℂ) - b₀) := by
  obtain ⟨Φ, hmem, -, h0, hsnd, hd, hd', -⟩ := exists_discChart (V := Fin (d + 1) → ℂ) isOpen_univ
    B.mdifferentiable_proj.mdifferentiableOn (mem_univ (B.incl b₀ x₀)) (B.surjective_mfderiv _)
    (by simp)
  simp only [B.proj_incl] at hsnd
  have := fun b => (B.curve b).compactSpace
  have := fun b => nonempty_carrier (B.curve b)
  choose ψ h₁ h₂ h₃ h₄ h₅ using fun b => exists_sliceChart hd hd' hsnd (B.isFibre_incl b).1
    (B.isFibre_incl b).2.1 (B.isFibre_incl b).2.2.1 (B.isFibre_incl b).2.2.2.1
  refine ⟨Φ, ψ, hd, hd', hmem, h0, fun b => ⟨h₁ b, h₂ b, h₃ b, fun x hx => ?_, h₄ b, h₅ b⟩⟩
  refine Prod.ext (h₃ b x).symm ?_
  rw [hsnd _ ((h₂ b).subset hx), B.proj_incl]

/-- A map into a fibre is holomorphic in a chart of the total space. -/
theorem differentiableAt_chart_incl (B' : BallFamilyData g n d')
    {Φ' : OpenPartialHomeomorph B'.total (ℂ × (Fin d' → ℂ))}
    (hd₂ : MDifferentiableOn 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) Φ' Φ'.source)
    {b' : BallBase d'} {H : ℂ → (B'.curve b').carrier} {u : ℂ}
    (hH : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H u) (hu : B'.incl b' (H u) ∈ Φ'.source) :
    DifferentiableAt ℂ (fun u => (Φ' (B'.incl b' (H u))).1) u :=
  mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ, ℂ × (Fin d' → ℂ)))
    u (g := Prod.fst) differentiableAt_fst.mdifferentiableAt
    ((hd₂.mdifferentiableAt (Φ'.open_source.mem_nhds hu)).comp u
      (((B'.isFibre_incl b').1 (H u)).comp u hH)))

/-- **The differential of a map of fibres through two charts** of the total spaces. -/
theorem tangentMap_incl_eq_charts (B : BallFamilyData g n d) (B' : BallFamilyData g n d')
    {Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}
    (hd : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ Φ.source)
    {b : BallBase d} {ψ : OpenPartialHomeomorph (B.curve b).carrier ℂ}
    (hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve b).carrier)
    (hψs : ψ.source = B.incl b ⁻¹' Φ.source) (hψ1 : ∀ x, ψ x = (Φ (B.incl b x)).1)
    {Φ' : OpenPartialHomeomorph B'.total (ℂ × (Fin d' → ℂ))}
    (hd₂ : MDifferentiableOn 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) Φ' Φ'.source)
    (hd₂' : MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) Φ'.symm Φ'.target)
    {b₀' b' : BallBase d'}
    (hsnd : ∀ y, B'.incl b' y ∈ Φ'.source →
      (Φ' (B'.incl b' y)).2 = (b' : Fin d' → ℂ) - b₀')
    {e : (B.curve b).carrier → (B'.curve b').carrier} {x : (B.curve b).carrier} (v : ℂ)
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (hx : x ∈ ψ.source) (hx' : B'.incl b' (e x) ∈ Φ'.source) :
    tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b') ⟨e x, curveDeriv e x v⟩ =
      tangentMap 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) Φ'.symm
        (tangentMap 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ))
          (fun u => ((Φ' (B'.incl b' (e (ψ.symm u)))).1, (b' : Fin d' → ℂ) - b₀'))
          (tangentMap 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ) Prod.fst (tangentMap 𝓘(ℂ, Fin (d + 1) → ℂ)
            𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ
              (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ⟨x, v⟩)))) := by
  have hsymm : ∀ {z}, z ∈ ψ.target → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ.symm z := fun {z} hz =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hψm).mdifferentiableOn (n := ω) (by simp)
      ).mdifferentiableAt (ψ.open_target.mem_nhds hz)
  have hΦ'2 : ∀ y, B'.incl b' y ∈ Φ'.source →
      Φ' (B'.incl b' y) = ((Φ' (B'.incl b' y)).1, (b' : Fin d' → ℂ) - b₀') := fun y hy =>
    Prod.ext rfl (hsnd y hy)
  have hψx : (Φ (B.incl b x)).1 = ψ x := (hψ1 x).symm
  have hΦd := hd.mdifferentiableAt (Φ.open_source.mem_nhds (hψs.subset hx))
  have hid := (B.isFibre_incl b).1 x
  rw [← tangentMap_comp_at ⟨x, v⟩ hΦd hid, ← tangentMap_comp_at ⟨x, v⟩
    differentiable_fst.mdifferentiable.mdifferentiableAt (hΦd.comp x hid)]
  have hψd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Prod.fst ∘ Φ ∘ B.incl b) x :=
    differentiable_fst.mdifferentiable.mdifferentiableAt.comp x (hΦd.comp x hid)
  set H : ℂ → ℂ × (Fin d' → ℂ) :=
    fun u => ((Φ' (B'.incl b' (e (ψ.symm u)))).1, (b' : Fin d' → ℂ) - b₀')
  have hH : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d' → ℂ)) H ((Prod.fst ∘ Φ ∘ B.incl b) x) := by
    simp only [comp_apply, hψx]
    refine ((differentiableAt_chart_incl B' hd₂ (H := fun u => e (ψ.symm u)) ((he _).comp _
      (hsymm (ψ.map_source hx))) ?_).prodMk (differentiableAt_const _)).mdifferentiableAt
    rwa [ψ.left_inv hx]
  have hHx : H ((Prod.fst ∘ Φ ∘ B.incl b) x) = Φ' (B'.incl b' (e x)) := by
    simp only [H, comp_apply, hψx, ψ.left_inv hx]
    rw [← hΦ'2 _ hx']
  have hΦ's : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) Φ'.symm
      (H ((Prod.fst ∘ Φ ∘ B.incl b) x)) := by
    rw [hHx]
    exact hd₂'.mdifferentiableAt (Φ'.open_target.mem_nhds (Φ'.map_source hx'))
  rw [← tangentMap_comp_at ⟨x, v⟩ hH hψd,
    ← tangentMap_comp_at ⟨x, v⟩ hΦ's (hH.comp x hψd)]
  have hev : B'.incl b' ∘ e =ᶠ[𝓝 x] Φ'.symm ∘ H ∘ Prod.fst ∘ Φ ∘ B.incl b := by
    filter_upwards [ψ.open_source.mem_nhds hx, ((B'.isFibre_incl b').1.continuous.comp
      he.continuous).continuousAt.eventually_mem (Φ'.open_source.mem_nhds hx')] with u hu hu'
    simp only [comp_apply, H, ← hψ1 u, ψ.left_inv hu] at hu' ⊢
    rw [← hΦ'2 _ hu', Φ'.left_inv hu']
  refine (tangentMap_comp_at (I := 𝓘(ℂ)) (f := e) (g := B'.incl b') ⟨x, v⟩
    ((B'.isFibre_incl b').1 _) (he x)).symm.trans ?_
  exact Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (congrFun (congrArg DFunLike.coe
    hev.mfderiv_eq) v))

/-- **Differentials converge.**  Maps of fibres tending to a map carry converging tangent vectors
to converging tangent vectors. -/
theorem TendsToMap.tendsto_curveDeriv {B : BallFamilyData g n d} {B' : BallFamilyData g n d'}
    {α : Type*} {l : Filter α} {b : α → BallBase d} {b' : α → BallBase d'} {b₀ : BallBase d}
    {b₀' : BallBase d'} {e : ∀ k, (B.curve (b k)).carrier → (B'.curve (b' k)).carrier}
    {f : (B.curve b₀).carrier → (B'.curve b₀').carrier} (h : TendsToMap B B' l e f)
    (he : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e k)) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hb : Tendsto b l (𝓝 b₀)) (hb' : Tendsto b' l (𝓝 b₀')) {x : ∀ k, (B.curve (b k)).carrier}
    {v : α → ℂ} {x₀ : (B.curve b₀).carrier} {v₀ : ℂ}
    (hv : Tendsto
      (fun k => tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b k)) ⟨x k, v k⟩) l
      (𝓝 (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b₀) ⟨x₀, v₀⟩))) :
    Tendsto (fun k => tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl (b' k))
        ⟨e k (x k), curveDeriv (e k) (x k) (v k)⟩) l
      (𝓝 (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b₀')
        ⟨f x₀, curveDeriv f x₀ v₀⟩)) := by
  obtain ⟨Φ, ψ, hd, hd', hmem, hΦ0, hψ⟩ := B.exists_fibreCharts b₀ x₀
  obtain ⟨Φ', ψ', hd₂, hd₂', hmem', hΦ'0, hψ'⟩ := B'.exists_fibreCharts b₀' (f x₀)
  have hc : Tendsto (fun k => ((b k : Fin d → ℂ) - b₀)) l (𝓝 0) := by
    simpa using ((continuous_subtype_val.tendsto b₀).comp hb).sub_const (b₀ : Fin d → ℂ)
  have hc' : Tendsto (fun k => ((b' k : Fin d' → ℂ) - b₀')) l (𝓝 0) := by
    simpa using ((continuous_subtype_val.tendsto b₀').comp hb').sub_const (b₀' : Fin d' → ℂ)
  -- the maps in the charts
  set E₀ : ℂ → B'.total := fun z => B'.incl b₀' (f ((ψ b₀).symm z))
  set E : α → ℂ → B'.total := fun k z => B'.incl (b' k) (e k ((ψ (b k)).symm z))
  set G₀ : ℂ → ℂ := fun z => (Φ' (E₀ z)).1
  set G : α → ℂ → ℂ := fun k z => (Φ' (E k z)).1
  have h0t : (0 : ℂ) ∈ (ψ b₀).target := by
    rw [(hψ b₀).2.2.2.2.1, mem_preimage, sub_self, ← hΦ0]
    exact Φ.map_source hmem
  have hx₀ : (ψ b₀).symm 0 = x₀ := by
    have hs : x₀ ∈ (ψ b₀).source := (hψ b₀).2.1.superset hmem
    conv_rhs => rw [← (ψ b₀).left_inv hs, (hψ b₀).2.2.1, hΦ0]
  have hsymm : ∀ b {z}, z ∈ (ψ b).target → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ b).symm z := fun b z hz =>
    ((contMDiffOn_symm_of_mem_maximalAtlas (hψ b).1).mdifferentiableOn (n := ω) (by simp)
      ).mdifferentiableAt ((ψ b).open_target.mem_nhds hz)
  have hE₀ : ∀ z ∈ (ψ b₀).target, ContinuousAt E₀ z := fun z hz =>
    ((B'.isFibre_incl b₀').1.continuous.comp hf.continuous).continuousAt.comp
      (f := (ψ b₀).symm) (hsymm b₀ hz).continuousAt
  -- a neighbourhood of a point of the central disc is sent near the image
  have hnear : ∀ z ∈ (ψ b₀).target, ∀ V ∈ 𝓝 (E₀ z), ∃ S ∈ 𝓝 z, ∀ᶠ k in l, ∀ u ∈ S,
      u ∈ (ψ (b k)).target ∧ E k u ∈ V := by
    intro z hz V hV
    obtain ⟨N, hN, hev⟩ := h _ V hV
    rw [(hψ b₀).2.2.2.2.2 z hz, sub_self] at hN
    rw [(hψ b₀).2.2.2.2.1, mem_preimage, sub_self] at hz
    obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.1 (inter_mem (Φ.open_target.mem_nhds hz)
      ((Φ.continuousAt_symm hz).preimage_mem_nhds hN))
    refine ⟨S, hS, ?_⟩
    filter_upwards [hev, hc.eventually_mem hT] with k hk hkT u hu
    obtain ⟨h₁, h₂⟩ := hST (mk_mem_prod hu hkT)
    have hu' : u ∈ (ψ (b k)).target := (hψ (b k)).2.2.2.2.1.superset h₁
    exact ⟨hu', hk _ (by rw [(hψ (b k)).2.2.2.2.2 u hu']; exact h₂)⟩
  have hE₀0 : E₀ 0 ∈ Φ'.source := by simpa [E₀, hx₀] using hmem'
  obtain ⟨S₁, hS₁, hev₁⟩ := hnear 0 h0t _ (Φ'.open_source.mem_nhds hE₀0)
  obtain ⟨t, ht, htS⟩ := Metric.mem_nhds_iff.1 (inter_mem hS₁ (inter_mem
    ((ψ b₀).open_target.mem_nhds h0t)
    ((hE₀ 0 h0t).preimage_mem_nhds (Φ'.open_source.mem_nhds hE₀0))))
  -- they converge locally uniformly, and are holomorphic
  have hfst : ∀ y ∈ Φ'.source, ContinuousAt (fun y => (Φ' y).1) y := fun y hy =>
    continuous_fst.continuousAt.comp (Φ'.continuousAt hy)
  have hlu : TendstoLocallyUniformlyOn G G₀ l (ball 0 t) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη z hz
    obtain ⟨-, hzt, hzs⟩ := htS hz
    obtain ⟨S, hS, hev⟩ := hnear z hzt _ ((hfst _ hzs).preimage_mem_nhds
      (ball_mem_nhds (G₀ z) (half_pos hη)))
    refine ⟨S ∩ G₀ ⁻¹' ball (G₀ z) (η / 2), mem_nhdsWithin_of_mem_nhds (inter_mem hS
      (((hfst _ hzs).comp (f := E₀) (hE₀ z hzt)).preimage_mem_nhds
        (ball_mem_nhds _ (half_pos hη)))), ?_⟩
    filter_upwards [hev] with k hk u hu
    calc dist (G₀ u) (G k u) ≤ dist (G₀ u) (G₀ z) + dist (G k u) (G₀ z) := dist_triangle_right ..
      _ < η := by linarith [mem_ball.1 hu.2, mem_ball.1 (hk u hu.1).2]
  have hdiff := fun (b' : BallBase d') (H : ℂ → (B'.curve b').carrier) (u : ℂ) =>
    differentiableAt_chart_incl B' hd₂ (b' := b') (H := H) (u := u)
  have hG : ∀ᶠ k in l, DifferentiableOn ℂ (G k) (ball 0 t) := by
    filter_upwards [hev₁] with k hk u hu
    obtain ⟨hut, hus⟩ := hk u (htS hu).1
    exact (hdiff _ (fun u => e k ((ψ (b k)).symm u)) u ((he k _).comp u (hsymm _ hut))
      hus).differentiableWithinAt
  have hG₀ : DifferentiableOn ℂ G₀ (ball 0 t) := fun u hu =>
    (hdiff _ (fun u => f ((ψ b₀).symm u)) u ((hf _).comp u (hsymm _ (htS hu).2.1))
      (htS hu).2.2).differentiableWithinAt
  -- the vectors in the chart of the first family
  set q : α → TangentBundle 𝓘(ℂ) ℂ := fun k =>
    tangentMap 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ) Prod.fst (tangentMap 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b k)) ⟨x k, v k⟩))
  set q₀ : TangentBundle 𝓘(ℂ) ℂ :=
    tangentMap 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ) Prod.fst (tangentMap 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b₀) ⟨x₀, v₀⟩))
  have hq : Tendsto q l (𝓝 q₀) := Tendsto.comp (ContinuousAt.tendsto (continuousAt_tangentMap
    isOpen_univ differentiable_fst.mdifferentiable.mdifferentiableOn (mem_univ _)))
    ((continuousAt_tangentMap Φ.open_source hd hmem).tendsto.comp hv)
  have hq₀ : q₀.1 = 0 := by simp only [q₀, tangentMap, hΦ0]
  have hq1 : Tendsto (fun k => (q k).1) l (𝓝 0) := by
    rw [← hq₀]
    exact ((FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℂ))).tendsto q₀).comp hq
  have hq2 : Tendsto (fun k => (tangentBundleModelSpaceHomeomorph 𝓘(ℂ) (q k)).2) l
      (𝓝 (tangentBundleModelSpaceHomeomorph 𝓘(ℂ) q₀).2) :=
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℂ)).continuous).tendsto q₀).comp hq
  have hqt : ∀ᶠ k in l, (q k).1 ∈ ball (0 : ℂ) t := hq1.eventually (ball_mem_nhds 0 ht)
  -- the image vectors in the chart of the second family
  set p : α → TangentBundle 𝓘(ℂ, ℂ × (Fin d' → ℂ)) (ℂ × (Fin d' → ℂ)) := fun k =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, ℂ × (Fin d' → ℂ))).symm
      ((G k (q k).1, (b' k : Fin d' → ℂ) - b₀'),
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℂ) (q k)).2 * deriv (G k) (q k).1,
          (0 : Fin d' → ℂ)))
  set p₀ : TangentBundle 𝓘(ℂ, ℂ × (Fin d' → ℂ)) (ℂ × (Fin d' → ℂ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, ℂ × (Fin d' → ℂ))).symm
      ((G₀ q₀.1, (0 : Fin d' → ℂ)),
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℂ) q₀).2 * deriv G₀ q₀.1, (0 : Fin d' → ℂ)))
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) t := mem_ball_self ht
  have hwithin : Tendsto (fun k => (q k).1) l (𝓝[ball 0 t] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hq1, hqt⟩
  have hp : Tendsto p l (𝓝 p₀) := by
    refine (((tangentBundleModelSpaceHomeomorph _).symm.continuous).tendsto _).comp ?_
    rw [hq₀]
    refine ((hlu.tendsto_comp (hG₀.continuousOn 0 h0b) h0b hwithin).prodMk_nhds hc').prodMk_nhds
      ((hq2.mul ?_).prodMk_nhds tendsto_const_nhds)
    exact (hlu.deriv hG isOpen_ball).tendsto_comp
      ((hG₀.deriv isOpen_ball).continuousOn 0 h0b) h0b hwithin
  have key := fun (b : BallBase d) (b' : BallBase d') (e : (B.curve b).carrier → _) x v =>
    tangentMap_incl_eq_charts B B' hd (hψ b).1 (hψ b).2.1 (hψ b).2.2.1 hd₂ hd₂' (b₀' := b₀')
      (b' := b') (fun y hy => congrArg Prod.snd ((hψ' b').2.2.2.1 y ((hψ' b').2.1.superset hy)))
      (e := e) (x := x) v
  have hq_eq : ∀ᶠ k in l, x k ∈ (ψ (b k)).source :=
    (((FiberBundle.continuous_proj (Fin (d + 1) → ℂ)
      (TangentSpace 𝓘(ℂ, Fin (d + 1) → ℂ))).tendsto _).comp hv).eventually_mem
      (Φ.open_source.mem_nhds hmem) |>.mono fun k hk => (hψ (b k)).2.1.superset hk
  have hq₀eq : G₀ q₀.1 = 0 := by
    rw [hq₀]
    simp only [G₀, E₀, hx₀, hΦ'0]
  have hΦ'sym : Tendsto (fun k => tangentMap 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ)
      Φ'.symm (p k)) l (𝓝 (tangentMap 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) Φ'.symm p₀)) :=
    (continuousAt_tangentMap Φ'.open_target hd₂' (show p₀.1 ∈ Φ'.target by
      change (G₀ q₀.1, (0 : Fin d' → ℂ)) ∈ Φ'.target
      rw [hq₀eq, ← hΦ'0]
      exact Φ'.map_source hmem')).tendsto.comp hp
  have hlim : tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b₀') ⟨f x₀, curveDeriv f x₀ v₀⟩ =
      tangentMap 𝓘(ℂ, ℂ × (Fin d' → ℂ)) 𝓘(ℂ, Fin (d' + 1) → ℂ) Φ'.symm p₀ := by
    rw [key b₀ b₀' f x₀ v₀ hf ((hψ b₀).2.1.superset hmem) hmem']
    refine congrArg _ ((tangentMap_prodMk _ q₀ ?_).trans ?_)
    · exact hG₀.differentiableAt (isOpen_ball.mem_nhds (by rw [hq₀]; exact h0b))
    · simp only [p₀, sub_self]; rfl
  rw [hlim]
  refine hΦ'sym.congr' ?_
  filter_upwards [hqt, hG, hq_eq, hev₁] with k hkt hkG hks hk₁
  have hmem'' : B'.incl (b' k) (e k (x k)) ∈ Φ'.source := by
    have := (hk₁ _ (htS hkt).1).2
    have hz : (q k).1 = ψ (b k) (x k) := ((hψ (b k)).2.2.1 (x k)).symm
    simpa [E, hz, (ψ (b k)).left_inv hks] using this
  rw [key (b k) (b' k) (e k) (x k) (v k) (he k) hks hmem'']
  exact (congrArg _ (tangentMap_prodMk _ (q k) (hkG.differentiableAt
    (isOpen_ball.mem_nhds hkt)))).symm

end StableMappingClass.Recon
