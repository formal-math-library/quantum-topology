/-
Model curves without nodes form a holomorphic family over the ball.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.TotalSpace
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The ball family of model curves

Charted on `ℂ^{d+1}`, the total space over the ball is a holomorphic family of smooth curves in
the sense of `StableNodalCurve.IsBallFamily`; the marks and every fixed point of the core give
holomorphic sections.

## Main definitions

* `CoverDiscs.TotalSpace`, `CoverDiscs.totalProj`, `CoverDiscs.totalIncl`.
* `CoverDiscs.coreSection`, `CoverDiscs.markSection`.

## Main results

* `CoverDiscs.isBallFamily_curve`, `CoverDiscs.isCompact_totalProj_preimage`.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- A linear identification of `ℂ^d × ℂ` with `ℂ^{d+1}`. -/
def modelEquiv (d : ℕ) : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The same, as a change of model space. -/
def modelChangeMap (d : ℕ) :
    OpenPartialHomeomorph (ModelProd (Fin d → ℂ) ℂ) (Fin (d + 1) → ℂ) :=
  (modelEquiv d).toHomeomorph.toOpenPartialHomeomorph

/-- The change of model is defined everywhere. -/
theorem mem_modelChangeMap_source (z : ModelProd (Fin d → ℂ) ℂ) :
    z ∈ (modelChangeMap d).source :=
  mem_univ z

/-- The change of model is analytic both ways. -/
theorem contMDiffOn_modelChangeMap (d : ℕ) :
    ContMDiffOn (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (modelChangeMap d)
        (modelChangeMap d).source ∧
      ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (modelChangeMap d).symm
        (modelChangeMap d).target := by
  exact ⟨Manifold.contMDiffOn_of_model_eq (modelChangeMap d).continuousOn
      (modelEquiv d).contDiff.contDiffOn (subset_univ _) fun _ _ => rfl,
    Manifold.contMDiffOn_of_model_eq (modelChangeMap d).symm.continuousOn
      (modelEquiv d).symm.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl⟩

section Calculus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E E' H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [TopologicalSpace H'] {I : ModelWithCorners ℂ E H}
  {J : ModelWithCorners ℂ E' H'} [ChartedSpace H X] [ChartedSpace H' Y]

/-- A map with a differentiable right inverse through a point is a submersion there. -/
theorem surjective_mfderiv_of_rightInverse {p : X → Y} {s : Y → X} {y : Y}
    (hp : MDifferentiableAt I J p (s y)) (hs : MDifferentiableAt J I s y)
    (h : p ∘ s =ᶠ[𝓝 y] id) : Surjective (mfderiv I J p (s y)) := by
  intro v
  have hc := mfderiv_comp y hp hs
  rw [h.mfderiv_eq, mfderiv_id] at hc
  exact ⟨mfderiv J I s y v, (DFunLike.congr_fun hc v).symm⟩

/-- A map with a differentiable left inverse through a point is an immersion there. -/
theorem injective_mfderiv_of_leftInverse {i : X → Y} {r : Y → X} {x : X}
    (hr : MDifferentiableAt J I r (i x)) (hi : MDifferentiableAt I J i x)
    (h : r ∘ i =ᶠ[𝓝 x] id) : Injective (mfderiv I J i x) := by
  intro u v huv
  have hc := mfderiv_comp x hr hi
  rw [h.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc u).trans ((congrArg _ huv).trans (DFunLike.congr_fun hc v).symm)

end Calculus

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {w : (Fin d → ℂ) → Param F.crit C.nodes n} (hw : F.IsSmoothingFamily w)

/-- The total space, charted on `ℂ^{d+1}`. -/
abbrev TotalSpace : Type :=
  Manifold.ModelChange (modelChangeMap d) (F.family hw).Space fun _ => mem_modelChangeMap_source _

/-- The total space is a complex manifold. -/
theorem isManifold_totalSpace : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.TotalSpace hw) :=
  haveI := F.isManifold_family hw
  Manifold.ModelChange.isManifold (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
    (contMDiffOn_modelChangeMap d).1 (contMDiffOn_modelChangeMap d).2 _ _

/-- The glued space as the total space. -/
def toTotal : (F.family hw).Space ≃ F.TotalSpace hw :=
  Manifold.ModelChange.equiv _ _ _

/-- The change of model is biholomorphic. -/
theorem contMDiff_toTotal :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.toTotal hw) ∧
      ContMDiff 𝓘(ℂ, Fin (d + 1) → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.toTotal hw).symm :=
  haveI := F.isManifold_family hw
  Manifold.ModelChange.contMDiff_equiv (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
    (contMDiffOn_modelChangeMap d).1 (contMDiffOn_modelChangeMap d).2 _ _

/-- The projection of the total space. -/
def totalProj (x : F.TotalSpace hw) : Fin d → ℂ :=
  F.familyProj hw ((F.toTotal hw).symm x)

/-- The fibres in the total space. -/
def totalIncl (b : unitBall d) (x : F.Carrier (w b) (hw.norm_lt _ b.2)) : F.TotalSpace hw :=
  F.toTotal hw (F.fibreIncl hw b x)

open scoped Classical in
/-- The section through a point of the core, extended by its value at `0`. -/
def coreSection (a : F.core) (b : Fin d → ℂ) : F.TotalSpace hw :=
  if h : b ∈ unitBall d then F.toTotal hw ((F.family hw).inl (⟨b, h⟩, a))
  else F.toTotal hw ((F.family hw).inl (⟨0, mem_ball_self one_pos⟩, a))

open scoped Classical in
/-- The section through a mark, extended by its value at `0`. -/
def markSection (i : Fin n) (b : Fin d → ℂ) : F.TotalSpace hw :=
  if h : b ∈ unitBall d then
    F.totalIncl hw ⟨b, h⟩ (F.markPoint (w b) (hw.norm_lt _ h) i)
  else F.totalIncl hw ⟨0, mem_ball_self one_pos⟩
    (F.markPoint (w 0) (hw.norm_lt 0 (mem_ball_self one_pos)) i)

/-- The core section lies over its point and is that point of the fibre. -/
theorem coreSection_eq (a : F.core) (b : unitBall d) :
    F.coreSection hw a b = F.totalIncl hw b (F.ofCore (w b) (hw.norm_lt _ b.2) a) :=
  dif_pos b.2

/-- The mark section is the mark of the fibre. -/
theorem markSection_eq (i : Fin n) (b : unitBall d) :
    F.markSection hw i b = F.totalIncl hw b (F.markPoint (w b) (hw.norm_lt _ b.2) i) :=
  dif_pos b.2

/-- The projection is holomorphic. -/
theorem contMDiff_familyProj :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) ω (F.familyProj hw) := by
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_family hw
  intro x
  obtain ⟨a | y, rfl⟩ := (F.family hw).surjective_proj x
  · refine (hl a).contMDiffAt_comp_iff.1 ?_
    exact contMDiff_subtype_val.contMDiffAt.comp a contMDiffAt_fst
  · refine (hr y).contMDiffAt_comp_iff.1 ?_
    rw [show F.familyProj hw ∘ (F.family hw).inr = fun y => (y.1.1 : Fin d → ℂ) from
      funext (F.familyProj_inr hw)]
    exact contMDiff_subtype_val.contMDiffAt.comp y
      (contMDiffAt_fst.comp y contMDiff_subtype_val.contMDiffAt)

/-- The projection of the total space is holomorphic. -/
theorem contMDiff_totalProj :
    ContMDiff 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (F.totalProj hw) :=
  (F.contMDiff_familyProj hw).comp (F.contMDiff_toTotal hw).2

/-- The fibres are holomorphic. -/
theorem contMDiff_totalIncl (b : unitBall d) :
    let _ := F.riemannSurface_carrier (w b) (hw.norm_lt _ b.2)
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.totalIncl hw b) := by
  let _ := F.riemannSurface_carrier (w b) (hw.norm_lt _ b.2)
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCore_ofPiece (w b) (hw.norm_lt _ b.2)
  obtain ⟨hl', hr'⟩ := F.isLocalDiffeomorph_family hw
  refine (F.contMDiff_toTotal hw).1.comp fun x => ?_
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj x
  · refine (hl a).contMDiffAt_comp_iff.1 ?_
    exact (hl' (b, a)).contMDiffAt.comp a (contMDiffAt_const.prodMk contMDiffAt_id)
  · refine (hr y).contMDiffAt_comp_iff.1 ?_
    rw [show F.fibreIncl hw b ∘ F.ofPiece (w b) (hw.norm_lt _ b.2) =
        fun y : F.pieces (w b) => (F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩ from
          funext (F.fibreIncl_ofPiece hw b)]
    refine (hr' ⟨(b, (y : ℂ)), y.2⟩).contMDiffAt.comp
      (f := fun y : F.pieces (w b) => (⟨(b, (y : ℂ)), y.2⟩ : F.familyPieces hw)) y ?_
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    exact contMDiffAt_const.prodMk contMDiff_subtype_val.contMDiffAt

/-- The fibre maps are injective. -/
theorem injective_totalIncl (b : unitBall d) : Injective (F.totalIncl hw b) := by
  intro p q h
  replace h : F.fibreIncl hw b p = F.fibreIncl hw b q := (F.toTotal hw).injective h
  have key : ∀ (a : F.core) (y : F.pieces (w b)),
      (F.family hw).inl (b, a) = (F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩ →
        F.ofCore (w b) (hw.norm_lt _ b.2) a = F.ofPiece (w b) (hw.norm_lt _ b.2) y := by
    intro a y h
    obtain ⟨ha, he⟩ := (F.family hw).inl_eq_inr_iff.1 h
    exact (F.ofCore_eq_ofPiece _ _).2
      ⟨ha, Subtype.ext (congrArg (fun z : F.familyPieces hw => z.1.2) he)⟩
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p <;>
    obtain ⟨a' | y', rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj q
  · change (F.family hw).inl (b, a) = (F.family hw).inl (b, a') at h
    exact congrArg (F.ofCore (w b) (hw.norm_lt _ b.2))
      (congrArg Prod.snd ((F.family hw).inl_injective h))
  · exact key a y' (h.trans (F.fibreIncl_ofPiece hw b y'))
  · exact (key a' y (h.symm.trans (F.fibreIncl_ofPiece hw b y))).symm
  · have h' := (F.family hw).inr_injective
      ((F.fibreIncl_ofPiece hw b y).symm.trans (h.trans (F.fibreIncl_ofPiece hw b y')))
    rw [Subtype.ext (congrArg (fun z : F.familyPieces hw => z.1.2) h')]

/-- The fibre maps cover the fibres. -/
theorem range_totalIncl (b : unitBall d) :
    range (F.totalIncl hw b) = F.totalProj hw ⁻¹' {(b : Fin d → ℂ)} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p
    · rfl
    · change F.familyProj hw (F.fibreIncl hw b (F.ofPiece (w b) (hw.norm_lt _ b.2) y)) = b
      rw [F.fibreIncl_ofPiece hw b y, F.familyProj_inr]
  · obtain ⟨q, rfl⟩ := (F.toTotal hw).surjective x
    obtain ⟨a | y, rfl⟩ := (F.family hw).surjective_proj q
    · obtain rfl : a.1 = b := Subtype.ext hx
      exact ⟨F.ofCore _ _ a.2, rfl⟩
    · obtain rfl : y.1.1 = b := Subtype.ext ((F.familyProj_inr hw y).symm.trans hx)
      exact ⟨F.ofPiece _ _ ⟨y.1.2, y.2⟩, congrArg _ (F.fibreIncl_ofPiece hw _ ⟨y.1.2, y.2⟩)⟩

/-- Sections through marks and core points are holomorphic on the ball. -/
theorem contMDiffOn_sections :
    (∀ a, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.coreSection hw a) (ball 0 1)) ∧
      ∀ i, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.markSection hw i) (ball 0 1) := by
  obtain ⟨hl', -⟩ := F.isLocalDiffeomorph_family hw
  have key : ∀ (G : (Fin d → ℂ) → F.TotalSpace hw) (m : unitBall d → F.core),
      (∀ b : unitBall d, G b = F.toTotal hw ((F.family hw).inl (b, m b))) →
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun b => (m b : C.carrier)) →
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω G (ball 0 1) := by
    intro G m hG hm b hb
    refine (contMDiffAt_subtype_iff (U := unitBall d) (x := ⟨b, hb⟩).1 ?_).contMDiffWithinAt
    have hm' : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω m ⟨b, hb⟩ := by
      rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
      exact hm _
    refine (((F.contMDiff_toTotal hw).1 _).comp _ ((hl' _).contMDiffAt.comp _
      (contMDiffAt_id.prodMk hm'))).congr_of_eventuallyEq (Eventually.of_forall hG)
  refine ⟨fun a => key _ (fun _ => a) (fun b => F.coreSection_eq hw a b) contMDiff_const,
    fun i => key _ (fun b => ⟨(F.coord (.inr i)).symm ((w b).2.2 i),
      (F.symm_mem_core_iff ((Param.norm_mark_lt (hw.norm_lt _ b.2) i).le.trans (by norm_num))).2
        fun h => by simp at h⟩) (fun b => F.markSection_eq hw i b) fun b => ?_⟩
  have hξ : AnalyticAt ℂ (fun b' => (w b').2.2 i) (b : Fin d → ℂ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp (analyticAt_snd.comp (hw.analyticAt _ b.2)))
  exact ContMDiffAt.comp (f := fun b : unitBall d => (w b).2.2 i) b
    ((F.contMDiffOn_coord_symm (.inr i)).contMDiffAt ((F.coord _).open_target.mem_nhds
      (F.closedBall_subset _ (mem_closedBall_zero_iff.2
        ((Param.norm_mark_lt (hw.norm_lt _ b.2) i).le.trans (by norm_num))))))
    (hξ.contDiffAt.contMDiffAt.comp b contMDiff_subtype_val.contMDiffAt)

/-- The projection is a submersion. -/
theorem surjective_mfderiv_totalProj (x : F.TotalSpace hw) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (F.totalProj hw) x) := by
  obtain ⟨hl', hr'⟩ := F.isLocalDiffeomorph_family hw
  have hp := (F.contMDiff_totalProj hw).mdifferentiable (by simp)
  obtain ⟨q, rfl⟩ := (F.toTotal hw).surjective x
  obtain ⟨a | y, rfl⟩ := (F.family hw).surjective_proj q
  · have hs := ((F.contMDiffOn_sections hw).1 a.2).contMDiffAt (isOpen_ball.mem_nhds a.1.2)
    have he : F.coreSection hw a.2 a.1 = F.toTotal hw ((F.family hw).proj (Sum.inl a)) :=
      dif_pos a.1.2
    rw [← he]
    refine surjective_mfderiv_of_rightInverse (hp _) (hs.mdifferentiableAt (by simp)) ?_
    filter_upwards [(unitBall d).2.mem_nhds a.1.2] with b hb
    rw [comp_apply, F.coreSection_eq hw a.2 ⟨b, hb⟩]
    rfl
  · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
    set u := y.1.2 - F.shift q with hu
    classical
    let s : (Fin d → ℂ) → F.TotalSpace hw := fun b =>
      if h : ∃ hb : b ∈ unitBall d, ((⟨b, hb⟩ : unitBall d), y.1.2) ∈ F.familyPieces hw
      then F.toTotal hw ((F.family hw).inr ⟨(⟨b, h.1⟩, y.1.2), h.2⟩)
      else F.toTotal hw ((F.family hw).inr y)
    have hb₀ : (y.1.1 : Fin d → ℂ) ∈ unitBall d := y.1.1.2
    have hev : ∀ᶠ b in 𝓝 (y.1.1 : Fin d → ℂ), ∃ hb : b ∈ unitBall d,
        ((⟨b, hb⟩ : unitBall d), y.1.2) ∈ F.familyPieces hw := by
      have hc : Continuous fun b : Fin d → ℂ => (b, u) := by fun_prop
      filter_upwards [(unitBall d).2.mem_nhds hb₀, hc.continuousAt.eventually
        (eventually_mem_pieceDom (hw.analyticAt _ hb₀) (hw.eventually_sameNodes F hb₀) q hq)]
        with b hb hb'
      exact ⟨hb, mem_iUnion.2 ⟨q, hb'⟩⟩
    have hsy : s y.1.1 = F.toTotal hw ((F.family hw).proj (Sum.inr y)) :=
      dif_pos ⟨hb₀, y.2⟩
    have hs : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω s y.1.1 := by
      refine contMDiffAt_subtype_iff (U := unitBall d) (x := y.1.1).1 ?_
      let ι : unitBall d → F.familyPieces hw := fun b =>
        if h : (b, y.1.2) ∈ F.familyPieces hw then ⟨(b, y.1.2), h⟩ else y
      have hev' : ∀ᶠ b : unitBall d in 𝓝 y.1.1, (b, y.1.2) ∈ F.familyPieces hw :=
        (continuous_subtype_val.continuousAt.eventually hev).mono fun _ h => h.2
      have hι : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω ι y.1.1 := by
        rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
        refine (contMDiffAt_id.prodMk (contMDiffAt_const (c := y.1.2))).congr_of_eventuallyEq ?_
        filter_upwards [hev'] with b hb
        exact congrArg Subtype.val (dif_pos hb)
      refine (((F.contMDiff_toTotal hw).1 _).comp _
        (((hr' (ι y.1.1)).contMDiffAt).comp _ hι)).congr_of_eventuallyEq ?_
      filter_upwards [hev'] with b hb
      exact (dif_pos ⟨b.2, hb⟩).trans (congrArg (fun z => F.toTotal hw ((F.family hw).inr z))
        (dif_pos hb).symm)
    rw [← hsy]
    refine surjective_mfderiv_of_rightInverse (hp _) (hs.mdifferentiableAt (by simp)) ?_
    filter_upwards [hev] with b hb
    rw [comp_apply, show s b = _ from dif_pos hb]
    exact F.familyProj_inr hw _

/-- The fibres are immersed. -/
theorem injective_mfderiv_totalIncl (b : unitBall d) (x : F.Carrier (w b) (hw.norm_lt _ b.2)) :
    let _ := F.riemannSurface_carrier (w b) (hw.norm_lt _ b.2)
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (F.totalIncl hw b) x) := by
  let _ := F.riemannSurface_carrier (w b) (hw.norm_lt _ b.2)
  have := F.isManifold_totalSpace hw
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCore_ofPiece (w b) (hw.norm_lt _ b.2)
  obtain ⟨hl', hr'⟩ := F.isLocalDiffeomorph_family hw
  have hi := (F.contMDiff_totalIncl hw b).mdifferentiable (by simp)
  have hsymm := (F.contMDiff_toTotal hw).2
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj x
  · set e := hl' (b, a)
    have hinv : e.localInverse ((F.family hw).inl (b, a)) = (b, a) :=
      e.localInverse_left_inv e.localInverse_mem_target
    let r : F.TotalSpace hw → F.Carrier (w b) (hw.norm_lt _ b.2) := fun z =>
      F.ofCore (w b) (hw.norm_lt _ b.2) (e.localInverse ((F.toTotal hw).symm z)).2
    have hr₁ : ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω r
        (F.toTotal hw ((F.family hw).inl (b, a))) := by
      refine (hl _).contMDiffAt.comp _ (ContMDiffAt.comp _
        (g := (Prod.snd : unitBall d × F.core → F.core))
        (contMDiffAt_snd (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ))) ?_)
      exact ContMDiffAt.comp _ (g := e.localInverse)
        (by rw [Equiv.symm_apply_apply]; exact e.localInverse_contMDiffAt) (hsymm _)
    refine injective_mfderiv_of_leftInverse (hr₁.mdifferentiableAt (by simp)) (hi _) ?_
    have hnhds : 𝓝 ((F.model (w b) (hw.norm_lt _ b.2)).proj (Sum.inl a)) =
        Filter.map (F.ofCore (w b) (hw.norm_lt _ b.2)) (𝓝 a) :=
      ((F.model (w b) _).isOpenEmbedding_inl.map_nhds_eq a).symm
    rw [EventuallyEq, hnhds, eventually_map]
    have hpr : Tendsto (fun a' : F.core => (b, a')) (𝓝 a) (𝓝 (b, a)) :=
      (Continuous.prodMk_right b).tendsto a
    filter_upwards [hpr.eventually e.localInverse_eventuallyEq_left] with a' ha'
    simp only [comp_apply, r, totalIncl, fibreIncl_ofCore, Equiv.symm_apply_apply, id_eq]
    rw [show e.localInverse ((F.family hw).inl (b, a')) = (b, a') from ha']
  · set e := hr' ⟨(b, (y : ℂ)), y.2⟩
    have hinv : e.localInverse ((F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩) = ⟨(b, (y : ℂ)), y.2⟩ :=
      e.localInverse_left_inv e.localInverse_mem_target
    classical
    let ρ : F.familyPieces hw → F.pieces (w b) := fun z =>
      if h : z.1.2 ∈ F.pieces (w b) then ⟨z.1.2, h⟩ else y
    have hρ : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω ρ ⟨(b, (y : ℂ)), y.2⟩ := by
      rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
      refine (contMDiffAt_snd.comp _ contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        ((F.pieces (w b)).2.mem_nhds y.2)] with z hz
      exact congrArg Subtype.val (dif_pos hz)
    let r : F.TotalSpace hw → F.Carrier (w b) (hw.norm_lt _ b.2) := fun z =>
      F.ofPiece (w b) (hw.norm_lt _ b.2) (ρ (e.localInverse ((F.toTotal hw).symm z)))
    have hpt : F.totalIncl hw b ((F.model (w b) (hw.norm_lt _ b.2)).proj (Sum.inr y)) =
        F.toTotal hw ((F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩) :=
      congrArg _ (F.fibreIncl_ofPiece hw b y)
    have hr₁ : ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω r
        (F.toTotal hw ((F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩)) := by
      refine (hr _).contMDiffAt.comp _ (ContMDiffAt.comp _ (g := ρ)
        (I' := 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ?_
        (ContMDiffAt.comp _ (g := e.localInverse) ?_ (hsymm _)))
      · rw [Equiv.symm_apply_apply, hinv]
        exact hρ
      · rw [Equiv.symm_apply_apply]
        exact e.localInverse_contMDiffAt
    refine injective_mfderiv_of_leftInverse
      ((hpt.symm ▸ hr₁).mdifferentiableAt (by simp)) (hi _) ?_
    have hnhds : 𝓝 ((F.model (w b) (hw.norm_lt _ b.2)).proj (Sum.inr y)) =
        Filter.map (F.ofPiece (w b) (hw.norm_lt _ b.2)) (𝓝 y) :=
      ((F.model (w b) _).isOpenEmbedding_inr.map_nhds_eq y).symm
    rw [EventuallyEq, hnhds, eventually_map]
    have hι : Tendsto (fun y' : F.pieces (w b) => (⟨(b, (y' : ℂ)), y'.2⟩ : F.familyPieces hw))
        (𝓝 y) (𝓝 ⟨(b, (y : ℂ)), y.2⟩) :=
      (Continuous.subtype_mk (by fun_prop) _).tendsto y
    filter_upwards [hι.eventually e.localInverse_eventuallyEq_left] with y' hy'
    simp only [comp_apply, r, totalIncl, Equiv.symm_apply_apply, id_eq]
    rw [F.fibreIncl_ofPiece hw b y', show e.localInverse ((F.family hw).inr
      ⟨(b, (y' : ℂ)), y'.2⟩) = ⟨(b, (y' : ℂ)), y'.2⟩ from hy']
    exact congrArg _ (dif_pos y'.2)

/-- The projection of the total space is proper over the ball. -/
theorem isCompact_totalProj_preimage {K : Set (Fin d → ℂ)} (hK : IsCompact K)
    (hKb : K ⊆ unitBall d) : IsCompact (F.totalProj hw ⁻¹' K) := by
  have h := (F.isCompact_familyProj_preimage hw hK hKb).image
    (F.contMDiff_toTotal hw).1.continuous
  rwa [Equiv.image_eq_preimage_symm] at h

/-- **The model curves over the ball form a holomorphic family of smooth curves.** -/
theorem isBallFamily_curve (hF : ∃ f P r, F.Normalises f P r) :
    StableNodalCurve.IsBallFamily d fun b =>
      F.curve (w b) hF (hw.norm_lt _ b.2) := by
  classical
  refine ⟨fun b => @Fintype.card_eq_zero _ _
      ⟨fun k : F.keptNode (w b) => hw.smoothed _ b.2 k.1 k.2⟩,
    F.TotalSpace hw, inferInstance, ?_, inferInstance, F.isManifold_totalSpace hw,
    F.totalProj hw, F.markSection hw, fun b => F.totalIncl hw b, ?_,
    (F.contMDiff_totalProj hw).mdifferentiable (by simp), F.surjective_mfderiv_totalProj hw,
    ?_, ?_, fun b => ⟨(F.contMDiff_totalIncl hw b).mdifferentiable (by simp),
      F.injective_totalIncl hw b, F.injective_mfderiv_totalIncl hw b, F.range_totalIncl hw b,
      fun j => (F.markSection_eq hw j b).symm⟩⟩
  · have := F.t2Space_family hw
    infer_instance
  · rintro _ ⟨x, rfl⟩
    exact F.familyProj_mem hw _
  · exact fun K hK hKb => F.isCompact_totalProj_preimage hw hK hKb
  · intro j
    refine ⟨((F.contMDiffOn_sections hw).2 j).mdifferentiableOn (by simp), fun b hb => ?_⟩
    have h : F.totalIncl hw ⟨b, hb⟩ (F.markPoint (w b) (hw.norm_lt _ hb) j) ∈
        range (F.totalIncl hw ⟨b, hb⟩) := mem_range_self _
    rw [F.range_totalIncl] at h
    exact (congrArg (F.totalProj hw) (F.markSection_eq hw j ⟨b, hb⟩)).trans h

end CoverDiscs

end StableMappingClass.Moduli
