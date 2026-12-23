/-
The ribbons attached to the coupons of a moving ribbon diagram over a surface.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Banded
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.EndFamily
import Canon.Lemmas.RibbonGraph.Surface.Generic.Legs
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch

/-!
# The ribbons attached to the coupons of a moving ribbon diagram over a surface

Along a smooth family of ribbon diagrams over a surface the ribbons slide along the bases of the
coupons. The places at which they are attached and the directions in which they cross the bases
depend smoothly on the time, and the vectors along the bases at these places extend to smooth
vectors along the ribbons.

## Main results

* `Links5.SurfaceSkein.exists_places`: the places of a single diagram.
* `Links5.SurfaceSkein.exists_leg`: one ribbon attached to a coupon of a moving diagram.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function Filter
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Links5.SurfaceSkein

open FurtherNotions FurtherNotions.SurfaceDeformation FurtherNotions.RibbonGraphB.SurfaceDiagram
open RibbonGraphB (SurfaceDiagram SurfaceBoundary IsOrientedAtlas IsDiagramPath IsSurfaceLegAt
  spaceDeriv level outward unitSquare det3 legSign)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The places at which ribbons are attached to the coupons of a diagram, in their order. -/
theorem exists_places (S : SurfaceDiagram U A B) : ∃ x : S.graph.Leg → ℝ,
    (∀ ℓ, x ℓ ∈ Ioo (0 : ℝ) 1) ∧ (∀ c top, StrictMono fun i => x ⟨c, top, i⟩) ∧
      ∀ ℓ, IsSurfaceLegAt (S.strand (S.graph.legEnd ℓ).1) (S.framing (S.graph.legEnd ℓ).1)
        (S.plaque ℓ.coupon) (S.graph.legEnd ℓ).2 ℓ.top (x ℓ) := by
  choose xs h₁ h₂ h₃ using S.legs_attached
  have hlen : ∀ c top, (S.graph.legs c top).length = (xs c top).length := fun c top =>
    (h₃ c top).length_eq
  refine ⟨fun ℓ => (xs ℓ.coupon ℓ.top).get (ℓ.idx.cast (hlen _ _)),
    fun ℓ => h₂ _ _ _ (List.get_mem _ _), fun c top i j hij => (h₁ c top).strictMono_get hij,
    fun ℓ => ?_⟩
  exact (List.forall₂_iff_get.1 (h₃ ℓ.coupon ℓ.top)).2 ℓ.idx ℓ.idx.2 _

/-- Different places on a base of a coupon are different points. -/
theorem injOn_base (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) (top : Bool) :
    InjOn (fun y => S.plaque c (y, level top)) (Ioo 0 1) := fun _ hy _ hy' h =>
  congrArg Prod.fst (S.plaque_injective c c _ _ (RibbonGraphB.Diagram.mem_unitSquare_level hy _)
    (RibbonGraphB.Diagram.mem_unitSquare_level hy' _) h).2

variable {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

omit [IsOrientedAtlas M] in
/-- The curves of a smooth family of diagrams are smooth in time and parameter. -/
theorem contMDiff_strand (hs : IsSmoothFamily univ γ ν κ) (r : Fin Γ.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (γ r) := by
  obtain ⟨h1, h2⟩ := hs.strand r
  rw [univ_prod_univ] at h1 h2
  exact (contMDiffOn_univ.1 h1).prodMk (contDiffOn_univ.1 h2).contMDiff

omit [IsOrientedAtlas M] in
/-- The squares of a smooth family of diagrams are smooth in time and parameters. -/
theorem contMDiff_plaque (hs : IsSmoothFamily univ γ ν κ) (c : Fin Γ.coupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (κ c) := by
  obtain ⟨h1, h2⟩ := hs.plaque c
  rw [univ_prod_univ] at h1 h2
  exact (contMDiffOn_univ.1 h1).prodMk (contDiffOn_univ.1 h2).contMDiff

/-- A smooth family of diagrams is a path of diagrams. -/
theorem isDiagramPath_of_isSmoothFamily [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) :
    IsDiagramPath Γ U (fun t r s => γ r (t, s)) fun t c q => κ c (t, q) where
  strand_contMDiff := contMDiff_strand hs
  plaque_contMDiff := contMDiff_plaque hs
  annular_periodic := by
    have h := fun t => (ofData _ (hS t)).annular_periodic
    first
    | exact fun t _ r hr => h t r hr
    | exact fun t _ r hr => (h t r hr).1
    | exact fun t _ r hr s => (h t r hr s).1
    | exact fun t r hr => (h t r hr).1
    | exact fun t r hr s => (h t r hr s).1
    | exact fun r hr t s => (h t r hr s).1
    | exact fun r hr t => (h t r hr).1
    | exact h
  strand_injective := by
    have h := fun t => (ofData _ (hS t)).strand_injective
    first
    | exact fun t _ => h t
    | exact fun t _ r r' s hs s' hs' => h t r r' s s' hs hs'
    | (intro t _; intros; apply h t <;> assumption)
    | exact h
  velocity_ne t _ r s hs' := ((ofData _ (hS t)).framing_independent r s hs').ne_zero 0
  plaque_upward t _ := (ofData _ (hS t)).plaque_upward
  plaque_immersion t _ := (ofData _ (hS t)).plaque_immersion
  plaque_injective t _ c c' q hq q' hq' := (ofData _ (hS t)).plaque_injective c c' q q' hq hq'
  strand_plaque t _ r c s hs q hq := (ofData _ (hS t)).strand_plaque r c s q hs hq
  legs_attached t _ c top := by
    obtain ⟨xs, h1, h2, h3⟩ := (ofData _ (hS t)).legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun _ _ ⟨h4, h5, _⟩ => ⟨h4, h5⟩⟩
  strand_mem t _ := (ofData _ (hS t)).strand_mem
  plaque_mem t _ := (ofData _ (hS t)).plaque_mem
  free_end b hb := by
    obtain ⟨top, a, ha, h⟩ := exists_verticalEnd_of_family hs hS (r := b.1) (e := b.2) hb
    exact ⟨top, a.1.proj, SurfaceBoundary.mem_surface _ a ha, fun t _ =>
      ⟨(h t).1, ((ofData _ (hS t)).speed_ne_of_verticalEnd b.1 (h t)).1⟩⟩
  vertical_end := by
    intro b hb t _
    obtain ⟨top, a, ha, h⟩ := exists_verticalEnd_of_family hs hS (r := b.1) (e := b.2) hb
    have h0 : (γ b.1 (t, level b.2)).1 = a.1.proj := (congrArg Prod.fst (h t).1 :)
    have hv : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b.2), (γ b.1 (t, s)).1 = a.1.proj := by
      first
      | exact (h t).2.1
      | exact (h t).2.2
      | exact (h t).2.2.1
      | exact (h t).2.2.2
      | exact Eventually.mono (h t).2 fun _ h2 => h2.1
      | exact Eventually.mono (h t).2 fun _ h2 => h2.2
      | exact Eventually.mono (h t).2 fun _ h2 => (congrArg Prod.fst h2 :)
      | exact Eventually.mono (h t).2 fun _ h2 => (congrArg Prod.fst h2.1 :)
      | exact Eventually.mono (h t).2.1 fun _ h2 => h2.1
      | exact Eventually.mono (h t).2.1 fun _ h2 => (congrArg Prod.fst h2 :)
      | exact Eventually.mono (h t).2.2 fun _ h2 => h2.1
      | exact Eventually.mono (h t).2.2 fun _ h2 => (congrArg Prod.fst h2 :)
      | exact Eventually.mono (h t).2 fun _ h2 => h2.1.trans h0
      | exact Eventually.filter_mono nhdsWithin_le_nhds (h t).2.1
      | exact Eventually.filter_mono nhdsWithin_le_nhds (h t).2.2
      | exact Eventually.filter_mono nhdsWithin_le_nhds (h t).2
      | exact Eventually.filter_mono nhdsWithin_le_nhds
          (Eventually.mono (h t).2 fun _ h2 => h2.1)
      | exact Eventually.filter_mono nhdsWithin_le_nhds
          (Eventually.mono (h t).2.1 fun _ h2 => h2.1)
      | exact Eventually.filter_mono nhdsWithin_le_nhds
          (Eventually.mono (h t).2.2 fun _ h2 => h2.1)
      | exact (h t).2
    exact hv.mono fun s h2 => h2.trans h0.symm

/-- The direction in which a ribbon leaves a coupon, by its own direction. -/
theorem outward_dir_mul {ℓ : Γ.Leg} {z d : ℝ}
    (h : -outward (Γ.legEnd ℓ).2 * z = d * outward ℓ.top) :
    outward (Γ.dir (Γ.legEnd ℓ).1) * z = legSign Γ ℓ * d := by
  unfold legSign RibbonGraphB.upward
  revert h
  cases (Γ.legEnd ℓ).2 <;> cases Γ.dir (Γ.legEnd ℓ).1 <;> cases ℓ.top <;> simp [outward] <;>
    intro h <;> linarith

/-- **A ribbon attached to a coupon of a moving diagram.** The place `X` at which it is attached and
the slope `k` at which it crosses the base are smooth, and the vectors along the base at this place
extend to smooth vectors `β` along the ribbon. -/
theorem exists_leg [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) (ℓ : Γ.Leg) :
    ∃ (O : Set (ℝ × ℝ)) (β : ℝ × ℝ → (ℝ × ℝ) × ℝ) (X k : ℝ → ℝ), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ (Γ.legEnd ℓ).1 p, β p⟩ :
          TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (t, level (Γ.legEnd ℓ).2) ∈ O ∧ ContDiffAt ℝ ∞ X t ∧
        ContDiffAt ℝ ∞ k t ∧ X t ∈ Ioo (0 : ℝ) 1 ∧
        γ (Γ.legEnd ℓ).1 (t, level (Γ.legEnd ℓ).2) = κ ℓ.coupon (t, X t, level ℓ.top) ∧
        triple (β (t, level (Γ.legEnd ℓ).2)) =
          spaceDeriv (fun q => κ ℓ.coupon (t, q)) (X t, level ℓ.top) (-legSign Γ ℓ, 0) ∧
        ∃ a : ℝ, 0 < a ∧ outward (Γ.dir (Γ.legEnd ℓ).1) •
            spaceDeriv (fun s => γ (Γ.legEnd ℓ).1 (t, s)) (level (Γ.legEnd ℓ).2) 1 =
          (legSign Γ ℓ * a) •
            spaceDeriv (fun q => κ ℓ.coupon (t, q)) (X t, level ℓ.top) (k t, 1) := by
  have hp := isDiagramPath_of_isSmoothFamily hs hS
  obtain ⟨T, W, hW, hW0, hT, hT0, -, hdet, hloc, hinj, -⟩ := RibbonGraphB.exists_tubes
    (κ := fun t c q => κ c (t, q)) hp.plaque_contMDiff hp.plaque_immersion hp.plaque_upward
    (fun t ht c c' q hq q' hq' => hp.plaque_injective t ht c c' q hq q' hq') isOpen_univ
    fun _ _ _ _ _ => mem_univ _
  set m := -legSign Γ ℓ
  set c := ℓ.coupon
  set top := ℓ.top
  set b := Γ.legEnd ℓ
  have hbm : b ∈ Γ.legs c top := Γ.legEnd_mem ℓ
  obtain ⟨δ, hδ, O, u, hO, hu, hOm, hOu, -, -⟩ := hp.exists_leg_coordinates hW hW0 hT hT0 hdet hloc
    (fun c w hw w' hw' h =>
      (hinj c c w hw w' hw' (congrArg Prod.fst h :) (congrArg Prod.snd h :)).2) hbm
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t, level b.2) ∈ O := fun t ht =>
    hOm t ht _ (by simpa using hδ.le)
  have hslice : ∀ w ∈ W, ∀ v : ℝ × ℝ × ℝ, spaceDeriv (fun z => T c (w.1, z)) w.2 v =
      spaceDeriv (T c) w (0, v) := fun w hw v => by
    have hι : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (w.1, z)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))
      w.2 := hasFDerivAt_prodMk_right w.1 w.2
    rw [RibbonGraphB.spaceDeriv_comp (P := T c) (g := fun z : ℝ × ℝ × ℝ => (w.1, z))
      (((hT c).contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp)) hι]
    rfl
  have hWu : ∀ p ∈ O, (p.1, u p) ∈ W := fun p hp => (hOu p hp).1
  refine ⟨O, fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T c) (p.1, u p)
    ((0, m, 0, 0) : ℝ × ℝ × ℝ × ℝ), fun t => (u (t, level b.2)).1,
    fun t => (fderiv ℝ u (t, level b.2) (0, 1)).1 / (fderiv ℝ u (t, level b.2) (0, 1)).2.1, hO, ?_,
    fun t ht => ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨(p.1, u p), ((0, m, 0, 0) : ℝ × ℝ × ℝ × ℝ)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))) O := by
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, u p)) O :=
        (contDiff_fst.contDiffOn.prodMk hu).contMDiffOn
      have h2 := h2.prodMk (contMDiffOn_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ))
        (c := ((0, m, 0, 0) : ℝ × ℝ × ℝ × ℝ)))
      rw [chartedSpaceSelf_prod] at h2
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h2
    have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ).tangent (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
        (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T c))
        (Bundle.TotalSpace.proj ⁻¹' W) :=
      ((hT c).contMDiffOn_tangentMapWithin (by simp) hW.uniqueMDiffOn).congr fun p hp =>
        (tangentMapWithin_eq_tangentMap (hW.uniqueMDiffOn _ hp)
          (((hT c).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))).symm
    exact (h3.comp h1 fun p hp => hWu p hp).congr fun p hp =>
      Bundle.TotalSpace.ext (hOu p hp).2.1.symm HEq.rfl
  obtain ⟨y, hy, hpos, a, d, hd, hvel⟩ := hp.leg t ht c top b hbm
  have hut : u (t, level b.2) = (y, level top, 0) := by
    have hw0 : (t, y, level top, (0 : ℝ)) ∈ W :=
      hW0 t ht (y, level top) (RibbonGraphB.Diagram.mem_unitSquare_level hy top)
    have h := (hinj c c _ (hWu _ (hmem t ht)) _ hw0 rfl
      ((hOu _ (hmem t ht)).2.1.trans (hpos.trans (hT0 c t y (level top)).symm))).2
    exact congrArg Prod.snd h
  have hm := hmem t ht
  have hw0 : (t, y, level top, (0 : ℝ)) ∈ W := hut ▸ hWu _ hm
  have hd0 := RibbonGraphB.mdifferentiableAt_slice hW (hT c) hw0
  have hline : ContDiffAt ℝ ∞ (fun s : ℝ => (s, level b.2)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  have hu1 : ContDiffAt ℝ ∞ (fun s => u (s, level b.2)) t :=
    (hu.contDiffAt (hO.mem_nhds hm)).comp t hline
  have hu2 : ContDiffAt ℝ ∞ (fun s => fderiv ℝ u (s, level b.2) (0, 1)) t :=
    (((hu.fderiv_of_isOpen hO (by simp)).contDiffAt (hO.mem_nhds hm)).comp t hline).clm_apply
      contDiffAt_const
  obtain ⟨L, hL⟩ := RibbonGraphB.exists_spaceDerivCLM (fun v => T c (t, v)) (y, level top, 0)
  set D := fderiv ℝ u (t, level b.2) (0, 1)
  have hus1 : HasFDerivAt (fun s => u (t, s))
      ((fderiv ℝ u (t, level b.2)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (level b.2) :=
    ((hu.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun s : ℝ => (t, s)) (level b.2) (hasFDerivAt_prodMk_right t (level b.2))
  have hvel' : spaceDeriv (fun s => γ b.1 (t, s)) (level b.2) 1 = L D := by
    have h1 : (fun s => γ b.1 (t, s)) =ᶠ[𝓝 (level b.2)] fun s => T c (t, u (t, s)) := by
      filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
        (hO.mem_nhds hm)] with s hs
      exact (hOu _ hs).2.1.symm
    rw [RibbonGraphB.spaceDeriv_congr h1, RibbonGraphB.spaceDeriv_comp
      (P := fun v => T c (t, v)) (g := fun s => u (t, s)) (by rw [hut]; exact hd0) hus1, hut, ← hL]
    rfl
  have hκ : ∀ v : ℝ × ℝ, spaceDeriv (fun q => κ c (t, q)) (y, level top) v = L (v.1, v.2, 0) := by
    intro v
    have hι₁ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
        (y, level top) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have := RibbonGraphB.spaceDeriv_comp (P := fun v => T c (t, v))
      (g := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (x := (y, level top)) hd0 hι₁ v
    simp only [hT0, Prod.mk.eta] at this
    rw [hL]
    exact this
  have hLi : Injective L := RibbonGraphB.injective_of_det3_pos L (by
    simp only [hL]
    exact hdet c (t, y, level top, 0) hw0)
  have hDval : (-outward b.2) • D = (a, d * outward top, 0) := by
    refine hLi ?_
    rw [map_smul, ← hvel', hvel, hκ, hκ, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  refine ⟨hm, hu1.fst, hu2.fst.div hu2.snd.fst (hOu _ hm).2.2.2, (hOu _ hm).2.2.1, ?_, ?_, d, hd,
    ?_⟩
  · simp only [hut]
    exact hpos
  · have h1 := congrArg (fun w => triple (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T c) w ((0, m, 0, 0) : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ))
      (congrArg (Prod.mk t) hut)
    refine h1.trans ?_
    simp only [hut, hκ, hL]
    rw [hslice _ hw0, RibbonGraphB.spaceDeriv_eq_mfderiv
      (((hT c).contMDiffAt (hW.mem_nhds hw0)).mdifferentiableAt (by simp))]
  · have h2 : outward (Γ.dir b.1) * D.2.1 = legSign Γ ℓ * d :=
      outward_dir_mul (congrArg (fun v => v.2.1) hDval)
    have h3 : D.2.1 ≠ 0 := (hOu _ hm).2.2.2
    have h4 : D.2.2 = 0 := by
      have : -outward b.2 * D.2.2 = 0 := congrArg (fun v => v.2.2) hDval
      exact (mul_eq_zero.1 this).resolve_left (by cases b.2 <;> simp [outward])
    rw [hvel']
    simp only [hut, hκ]
    rw [← L.map_smul, ← L.map_smul, ← h2]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show outward (Γ.dir b.1) * D.1 = outward (Γ.dir b.1) * D.2.1 * (D.1 / D.2.1)
      field_simp
    · simp
    · simp [h4]

end Links5.SurfaceSkein

end
