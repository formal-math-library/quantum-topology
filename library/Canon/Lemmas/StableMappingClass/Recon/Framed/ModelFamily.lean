/-
Smoothing families of model curves as ball families with their data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoClasses
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# The ball family of a smoothing family

A smoothing family of model curves is a ball family with the total space of the model curves as
data.  The points of the core move continuously in it, so the limit in the total space of maps
between its curves and the limit read by maps that are the inclusion of the core agree at points
of the core.

## Main definitions

* `CoverDiscs.ballFamilyData`.

## Main results

* `CoverDiscs.tendsto_incl_ofCore`, `CoverDiscs.apply_corePoint_of_tendsTo`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

open StableMappingClass.Recon

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  (hN : ∃ f P r, F.Normalises f P r) {w : (Fin d → ℂ) → Param F.crit C.nodes n}
  (hw : F.IsSmoothingFamily w)

/-- A smoothing family of model curves, with the data of its total space. -/
def ballFamilyData : BallFamilyData g n d where
  curve b := F.curve (w b) hN (hw.norm_lt _ b.2)
  nodes_eq b := (F.isBallFamily_curve hw hN).1 b
  total := F.TotalSpace hw
  t2Space := by
    have := F.t2Space_family hw
    infer_instance
  isManifold := F.isManifold_totalSpace hw
  proj := F.totalProj hw
  sect := F.markSection hw
  incl b := F.totalIncl hw b
  range_proj := by
    rintro _ ⟨x, rfl⟩
    exact F.familyProj_mem hw _
  mdifferentiable_proj := (F.contMDiff_totalProj hw).mdifferentiable (by simp)
  surjective_mfderiv := F.surjective_mfderiv_totalProj hw
  isCompact_preimage _ hK hKb := F.isCompact_totalProj_preimage hw hK hKb
  isSection_sect j :=
    ⟨((F.contMDiffOn_sections hw).2 j).mdifferentiableOn (by simp), fun b hb =>
      (congrArg (F.totalProj hw) (F.markSection_eq hw j ⟨b, hb⟩)).trans
        ((F.range_totalIncl hw ⟨b, hb⟩).subset (mem_range_self _))⟩
  isFibre_incl b := ⟨(F.contMDiff_totalIncl hw b).mdifferentiable (by simp),
    F.injective_totalIncl hw b, F.injective_mfderiv_totalIncl hw b, F.range_totalIncl hw b,
    fun j => (F.markSection_eq hw j b).symm⟩

variable {α : Type*} {l : Filter α}

/-- Points of the core move continuously in the total space. -/
theorem tendsto_incl_ofCore {b : α → BallBase d} {b₀ : BallBase d} {a : α → F.core} {a₀ : F.core}
    (hb : Tendsto b l (𝓝 b₀)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun k => (F.ballFamilyData hN hw).incl (b k)
        (F.ofCore (w (b k)) (hw.norm_lt _ (b k).2) (a k))) l
      (𝓝 ((F.ballFamilyData hN hw).incl b₀ (F.ofCore (w b₀) (hw.norm_lt _ b₀.2) a₀))) := by
  have hc : Continuous fun p : unitBall d × F.core => F.toTotal hw ((F.family hw).inl p) :=
    (F.contMDiff_toTotal hw).1.continuous.comp (F.family hw).continuous_inl
  have heq : ∀ (b : BallBase d) (a : F.core), (F.ballFamilyData hN hw).incl b
      (F.ofCore (w b) (hw.norm_lt _ b.2) a) = F.toTotal hw ((F.family hw).inl (b, a)) :=
    fun b a => congrArg (F.toTotal hw) (F.fibreIncl_ofCore hw b a)
  simp only [heq]
  exact (hc.tendsto (b₀, a₀)).comp (hb.prodMk_nhds ha)

/-- **The two limits agree on the core.**  If isomorphisms between curves of the family tend to
`f` in the total space, and to `γ` read by maps that are the inclusion of the core at the test
points, then at the centres `f` sends a test point whose image is a test point to its image. -/
theorem apply_corePoint_of_tendsTo {h : ∀ b : BallBase d, C.carrier →
      ((F.ballFamilyData hN hw).curve b).carrier}
    (hh : ∀ b : BallBase d, ∀ x ∈ F.testSet (3 / 2),
      h b x = F.corePoint (w b) (hw.norm_lt _ b.2) x)
    [l.NeBot] {b b' : α → BallBase d} {b₀ : BallBase d} (hb : Tendsto b l (𝓝 b₀))
    (hb' : Tendsto b' l (𝓝 b₀))
    {e : ∀ k, ((F.ballFamilyData hN hw).curve (b k)).carrier →
      ((F.ballFamilyData hN hw).curve (b' k)).carrier}
    {f : ((F.ballFamilyData hN hw).curve b₀).carrier → ((F.ballFamilyData hN hw).curve b₀).carrier}
    {γ : C.carrier → C.carrier}
    (hf : TendsToMap (F.ballFamilyData hN hw) (F.ballFamilyData hN hw) l e f)
    {x : C.carrier} (hx : x ∈ F.testSet (3 / 2)) (hγx : γ x ∈ F.testSet (3 / 2))
    (hγ : ∀ V ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x, ∀ᶠ k in l,
      MapsTo (fun z => e k (h (b k) z)) N (h (b' k) '' V)) :
    f (h b₀ x) = h b₀ (γ x) := by
  classical
  have hTc : F.testSet (3 / 2) ⊆ F.core := F.testSet_subset_core (by norm_num)
  have hcore : ∀ (b : BallBase d) z (hz : z ∈ F.testSet (3 / 2)),
      h b z = F.ofCore (w b) (hw.norm_lt _ b.2) ⟨z, hTc hz⟩ := fun b z hz =>
    (hh b z hz).trans (F.corePoint_eq _ (hTc hz))
  -- in the total space
  have h₁ : Tendsto (fun k => (F.ballFamilyData hN hw).incl (b' k) (e k (h (b k) x))) l
      (𝓝 ((F.ballFamilyData hN hw).incl b₀ (f (h b₀ x)))) := by
    intro V hV
    obtain ⟨N, hN', hev⟩ := hf _ V hV
    rw [hcore b₀ x hx] at hN'
    change ∀ᶠ k in l, (F.ballFamilyData hN hw).incl (b' k) (e k (h (b k) x)) ∈ V
    filter_upwards [hev, (F.tendsto_incl_ofCore hN hw hb tendsto_const_nhds).eventually hN']
      with k hk hkN
    rw [hcore (b k) x hx]
    exact hk _ hkN
  -- by the maps
  have h₂ : Tendsto (fun k => (F.ballFamilyData hN hw).incl (b' k) (e k (h (b k) x))) l
      (𝓝 ((F.ballFamilyData hN hw).incl b₀ (h b₀ (γ x)))) := by
    intro V hV
    have hc : Tendsto (fun p : BallBase d × F.core => (F.ballFamilyData hN hw).incl p.1
        (F.ofCore (w p.1) (hw.norm_lt _ p.1.2) p.2)) (𝓝 (b₀, ⟨γ x, hTc hγx⟩))
        (𝓝 ((F.ballFamilyData hN hw).incl b₀ (h b₀ (γ x)))) := by
      rw [hcore b₀ _ hγx]
      exact F.tendsto_incl_ofCore hN hw (continuous_fst.tendsto _) (continuous_snd.tendsto _)
    obtain ⟨Q, hQ, W, hW, hQW⟩ := mem_nhds_prod_iff.1 (hc hV)
    rw [nhds_subtype, mem_comap] at hW
    obtain ⟨W', hW', hWW⟩ := hW
    obtain ⟨N, hN', hev⟩ := hγ _ (inter_mem hW'
      ((F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hγx))
    change ∀ᶠ k in l, (F.ballFamilyData hN hw).incl (b' k) (e k (h (b k) x)) ∈ V
    filter_upwards [hev, hb'.eventually hQ] with k hk hkQ
    obtain ⟨z, ⟨hzW, hzT⟩, hze⟩ := hk (mem_of_mem_nhds hN')
    replace hze : h (b' k) z = e k (h (b k) x) := hze
    change (F.ballFamilyData hN hw).incl (b' k) (e k (h (b k) x)) ∈ V
    rw [← hze, hcore (b' k) z hzT]
    exact hQW (mk_mem_prod hkQ (hWW (show ((⟨z, hTc hzT⟩ : F.core) : C.carrier) ∈ W' from hzW)))
  exact ((F.ballFamilyData hN hw).isFibre_incl b₀).2.1 (tendsto_nhds_unique h₁ h₂)

end StableMappingClass.Moduli.CoverDiscs
