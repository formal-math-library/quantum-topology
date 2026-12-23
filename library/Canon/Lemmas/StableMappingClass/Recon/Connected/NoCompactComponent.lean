/-
Every component of the space of stable curves without marks meets the boundary.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Deformation
import Canon.Lemmas.StableMappingClass.Recon.Connected.Escape

/-!
# No component without nodal curves

A clopen set of stable curves of genus at least two without marks which holds a smooth curve
holds all curves got from it by stretching a band, as their classes depend continuously on the
length.  In a compact space they accumulate, but at no smooth curve, so the set holds a curve
with a node.

## Main results

* `StableMappingClass.Recon.exists_nodes_of_isClopen_zero`: the boundary is met everywhere.
-/

open Function Set Topology Filter StableMappingClass.Moduli
open scoped Manifold ContDiff NNReal

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- A deformation between smooth curves, almost conformal everywhere, is a homeomorphism of the
surfaces. -/
theorem exists_homeomorph_of_isDeformationWithin {C D : StableNodalCurve g n} (hC : C.nodes = 0)
    {ε : ℝ} (hD : C.IsDeformationWithin univ ε D) :
    ∃ H : C.carrier ≃ₜ D.carrier, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H ∧ HasDilatationLE H univ ε := by
  obtain ⟨f, -, -, hf₃, hf₄, -, U, h, -, hKU, hh, hfh, hdil⟩ := hD
  obtain rfl : U = univ := univ_subset_iff.1 hKU
  have hCn : C.nodeSet = ∅ :=
    haveI : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    range_eq_empty _
  have hDn : D.nodes = 0 := by
    by_contra h0
    simpa [hCn] using hf₃ (mem_range_self (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin D.nodes))
  have hfi : Injective f := injOn_univ.1 (by simpa [hCn] using hf₄)
  have hinj : Injective h := fun x y hxy => injective_toGlued hC <| by
    rw [← hfh x trivial, ← hfh y trivial, hxy]
  have hsurj : Surjective h := fun y => by
    obtain ⟨x, hx⟩ := surjective_toGlued C (f (D.toGlued y))
    exact ⟨x, injective_toGlued hDn (hfi ((hfh x trivial).trans hx))⟩
  have := C.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hinj, hsurj⟩)
    (contMDiffOn_univ.1 hh).continuous, contMDiffOn_univ.1 hh, hdil⟩

/-- **The boundary is met everywhere** in genus at least two without marks: a nonempty clopen set
of a compact space of stable curves holds a curve with a node. -/
theorem exists_nodes_of_isClopen_zero (hg : 2 ≤ g) [CompactSpace (StableNodalCurve.Moduli g 0)]
    {V : Set (StableNodalCurve.Moduli g 0)} (hV : IsClopen V) (hne : V.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨_, hx⟩ := hne
  obtain ⟨C, rfl⟩ := exists_mk_eq ‹_›
  have hC := hcon C hx
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have hgenus : Surface.genus C.carrier = g := by
    obtain ⟨x⟩ : Nonempty C.carrier := inferInstance
    obtain ⟨hu, hgx⟩ := genus_connectedComponent_eq hC x
    exact (genus_eq_of_homeomorph
      ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))).symm.trans hgx
  obtain ⟨B⟩ := nonempty_band (X := C.carrier) (by omega)
  -- the stretched curves
  have hcurve : ∀ s : ℝ≥0, ∃ (D : StableNodalCurve g 0)
      (e : RiemannSurface.Biholomorph (B.Stretched s) D.carrier), D.nodes = 0 := fun s => by
    have hcomp : ∀ x : B.Stretched s, connectedComponent x = univ := fun x =>
      PreconnectedSpace.connectedComponent_eq_univ x
    have hgs : ∀ x : B.Stretched s, Surface.genus (connectedComponent x) = g := fun x => by
      rw [genus_eq_of_homeomorph ((Homeomorph.setCongr (hcomp x)).trans
        ((Homeomorph.Set.univ _).trans (B.toStretched s).symm)), hgenus]
    obtain ⟨D, e, hP, -⟩ := exists_stableNodalCurve g (∅ : Set (Sym2 (B.Stretched s))) finite_empty
      (by simp) (by simp) (Fin.elim0 : Fin 0 → B.Stretched s) (fun i => i.elim0) (fun i => i.elim0)
      (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF) (by
        obtain ⟨x⟩ : Nonempty (B.Stretched s) := inferInstance
        let : Unique (ConnectedComponents (B.Stretched s)) :=
          uniqueOfSubsingleton (ConnectedComponents.mk x)
        have hdef : Surface.genus {y : B.Stretched s // ConnectedComponents.mk y = default} = g :=
          (genus_eq_of_homeomorph (Homeomorph.setCongr
            (s := {y | ConnectedComponents.mk y = default}) (t := connectedComponent x)
            ((eq_univ_of_forall fun y => Subsingleton.elim (ConnectedComponents.mk y) _).trans
              (hcomp x).symm))).trans (hgs x)
        rw [finsum_unique, Nat.card_unique, ncard_empty, hdef, add_zero]) (fun x => by
        rw [hgs x]
        omega)
    exact ⟨D, e, by rw [← ncard_nodePairs, ← hP, image_empty, ncard_empty]⟩
  choose D e hD using hcurve
  let Φ : ℝ≥0 → StableNodalCurve.Moduli g 0 := fun s => StableNodalCurve.Moduli.mk (D s)
  obtain ⟨M, hM⟩ := B.exists_hasDilatationLE_stretched
  -- their classes move continuously
  have hcont : Continuous Φ := continuous_iff_continuousAt.2 fun s => by
    rw [ContinuousAt, (nhds_hasBasis (D s)).tendsto_right_iff]
    rintro ⟨K, ε⟩ ⟨-, -, hε⟩
    have hsmall : ∀ᶠ s' : ℝ≥0 in 𝓝 s, |(s' : ℝ) - s| * M < ε := by
      have : Tendsto (fun s' : ℝ≥0 => |(s' : ℝ) - s| * M) (𝓝 s) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact this.eventually_lt_const hε
    filter_upwards [hsmall] with s' hs'
    refine ⟨D s', ?_, rfl⟩
    obtain ⟨hrC, hrd⟩ := hM s s'
    let H : (D s).carrier ≃ₜ (D s').carrier :=
      ((biholHomeomorph (e s)).symm.trans (B.restretch s s')).trans (biholHomeomorph (e s'))
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (e s).toEquiv.symm :=
      contMDiff_real_of_mdifferentiable (e s).mdifferentiable_invFun
    have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (e s').toEquiv :=
      contMDiff_real_of_mdifferentiable (e s').mdifferentiable_toFun
    have d1 : HasDilatationLE (B.restretch s s' ∘ (e s).toEquiv.symm) univ
        (|(s' : ℝ) - s| * M) := by
      simpa using HasDilatationLE.comp (ε := 0) (hrd.mono (subset_univ _) le_rfl)
        (hasDilatationLE_of_isOpenEmbedding (e s).mdifferentiable_invFun
          (biholHomeomorph (e s)).symm.isOpenEmbedding univ le_rfl)
        (fun x _ => (h1 x).mdifferentiableAt one_ne_zero)
        (fun x _ => (hrC _).mdifferentiableAt one_ne_zero) (by simp)
    have d2 : HasDilatationLE ((e s').toEquiv ∘ B.restretch s s' ∘ (e s).toEquiv.symm) univ
        (|(s' : ℝ) - s| * M) := by
      simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
        (e s').mdifferentiable_toFun (biholHomeomorph (e s')).isOpenEmbedding _ le_rfl) d1
        (fun x _ => ((hrC.comp h1) x).mdifferentiableAt one_ne_zero)
        (fun x _ => (h2 _).mdifferentiableAt one_ne_zero) (by simp)
    exact isDeformationWithin_of_homeomorph (hD s) (hD s') H (h2.comp (hrC.comp h1))
      (d2.mono Subset.rfl hs'.le) (fun i => i.elim0) K
  -- nothing is stretched at zero
  have hzero : Φ 0 = StableNodalCurve.Moduli.mk C := by
    obtain ⟨e₀, he₀⟩ := exists_biholomorph_of_bijective
      ((e 0).mdifferentiable_toFun.comp B.mdifferentiable_toStretched_zero)
      ((biholHomeomorph (e 0)).isOpenEmbedding.comp (B.toStretched 0).isOpenEmbedding)
      ((e 0).toEquiv.bijective.comp (B.toStretched 0).bijective)
    exact (mk_eq_mk_iff.2 ⟨e₀, isNodalIso_of_equiv (finCongr (hC.trans (hD 0).symm))
      (fun k => (Fin.cast hC k).elim0) fun i => i.elim0⟩).symm
  have hmem : ∀ s, Φ s ∈ V := fun s =>
    (isPreconnected_univ.image Φ hcont.continuousOn).subset_isClopen hV
      ⟨Φ 0, mem_image_of_mem Φ trivial, hzero ▸ hx⟩ (mem_image_of_mem Φ trivial)
  -- they accumulate at a smooth curve
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map Φ atTop)
  obtain ⟨E, rfl⟩ := exists_mk_eq y
  have hE : E.nodes = 0 := hcon E (hV.1.mem_of_mapClusterPt hy (Eventually.of_forall hmem))
  have := E.compactSpace
  obtain ⟨S, hS⟩ := B.exists_isEmpty_dilatation E.carrier
  obtain ⟨s, ⟨D', hD', hD's⟩, hSs⟩ := ((MapClusterPt.frequently hy ((nhds_hasBasis E).mem_of_mem
    (i := (univ, 1 / 2)) ⟨isCompact_univ, by simp [branchSet_eq_empty hE], by norm_num⟩)
    ).and_eventually (eventually_ge_atTop S.toNNReal)).exists
  obtain ⟨H, hHC, hHd⟩ := exists_homeomorph_of_isDeformationWithin hE hD'
  obtain ⟨f, hf⟩ := mk_eq_mk_iff.1 hD's
  let φ := (biholHomeomorph f).trans (biholHomeomorph (e s)).symm
  have hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ :=
    (e s).mdifferentiable_invFun.comp f.mdifferentiable_toFun
  have h1 := contMDiff_real_of_mdifferentiable hφ
  refine hS s ((Real.le_coe_toNNReal S).trans (by exact_mod_cast hSs)) (H.trans φ)
    (h1.comp hHC) ?_
  change HasDilatationLE (φ ∘ H) univ (1 / 2)
  simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding hφ
    φ.isOpenEmbedding _ le_rfl) hHd (fun x _ => (hHC x).mdifferentiableAt one_ne_zero)
    (fun x _ => (h1 _).mdifferentiableAt one_ne_zero) (by norm_num)

end StableMappingClass.Recon
