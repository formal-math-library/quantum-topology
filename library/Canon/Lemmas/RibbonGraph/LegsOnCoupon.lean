/-
The legs of a coupon of a ribbon graph in a manifold.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The legs of a coupon from the figure on it

Two drawings of a ribbon graph in a manifold show a coupon with different parametrisations.  The
ribbons attached to it, with their colours, their directions and their order along each base, are
nevertheless the same, and they are determined by the points of the graph on the coupon.

## Main results

* `RibbonGraphB.inward_of_reparam`: changes of the parametrisation of a square keep the directions
  into the square along a base.
* `RibbonGraphB.Diagram.map_legs_eq_of_label`, `RibbonGraphB.Diagram.map_legs_eq_of_isSameCoupon`.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

universe v u v' u'

/-- A curve whose image under a map with injective differential has a one-sided derivative in the
range of that differential is itself differentiable there. -/
theorem HasFDerivAt.hasDerivWithinAt_of_comp {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : V → G} {L : V →L[ℝ] G} {w : ℝ → V} {v : V}
    {s : Set ℝ} {t : ℝ} (hF : HasFDerivAt F L (w t)) (hL : Topology.IsInducing L)
    (hw : ContinuousWithinAt w s t) (h : HasDerivWithinAt (fun u => F (w u)) (L v) s t) :
    HasDerivWithinAt w v s t := by
  rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  have hO : (fun u => w u - w t) =O[𝓝[s] t] fun u => u - t := by
    refine ((hF.isTheta_sub hL).2.comp_tendsto hw).trans ?_
    have := (HasDerivWithinAt.hasFDerivWithinAt (hasDerivWithinAt_iff_isLittleO.2 h)).isBigO_sub
    exact this
  have ho := (hF.isLittleO.comp_tendsto hw).trans_isBigO hO
  have key : (fun u => L (w u - w t - (u - t) • v)) =o[𝓝[s] t] fun u => u - t := by
    refine (h.sub ho).congr_left fun u => ?_
    simp only [Function.comp_apply, map_sub, map_smul]
    abel
  exact ((L.isThetaTVS_comp hL).isTheta.2).trans_isLittleO key

namespace RibbonGraphB

/-- At an inner point of a base, directions into the square go to such directions when the
parametrisation of the square is changed. -/
theorem inward_of_reparam {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F F' : ℝ × ℝ → G} {L L' : ℝ × ℝ →L[ℝ] G} {ρ : unitSquare → unitSquare} (hρ : Continuous ρ)
    (h : ∀ q : unitSquare, F' q = F (ρ q)) {top : Bool} {q : unitSquare}
    (hq : (q : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1) (hq₂ : (q : ℝ × ℝ).2 = level top)
    (hlev : (ρ q : ℝ × ℝ).2 = level top) (hF : HasFDerivAt F L (ρ q)) (hF' : HasFDerivAt F' L' q)
    (hL : IsInducing L) {v v' : ℝ × ℝ} (hv : L' v' = L v) (hv' : outward top * v'.2 < 0) :
    outward top * v.2 ≤ 0 := by
  -- the square is entered along `v'`
  let r : ℝ × ℝ → unitSquare := fun p =>
    ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1, projIcc (0 : ℝ) 1 zero_le_one p.2),
      Subtype.prop _, Subtype.prop _⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hrq : ∀ {p : ℝ × ℝ} (hp : p ∈ unitSquare), r p = ⟨p, hp⟩ := fun {p} hp =>
    Subtype.ext (Prod.ext (by simp [r, projIcc_of_mem _ hp.1]) (by simp [r, projIcc_of_mem _ hp.2]))
  let w : ℝ → ℝ × ℝ := fun t => ρ (r (q + t • v'))
  have hw : Continuous w := continuous_subtype_val.comp (hρ.comp (hr.comp (by fun_prop)))
  have hw0 : w 0 = ρ q := by simp only [w, zero_smul, add_zero]; rw [hrq q.2]
  have hin : ∀ᶠ t : ℝ in 𝓝[≥] 0, (q : ℝ × ℝ) + t • v' ∈ unitSquare := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≥] 0, (q : ℝ × ℝ).1 + t * v'.1 ∈ Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => (q : ℝ × ℝ).1 + t * v'.1)
        |>.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hq)))
    have h2 : ∀ᶠ t : ℝ in 𝓝[≥] 0, t * v'.2 ∈ Ioo (-1 : ℝ) 1 :=
      nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => t * v'.2)
        |>.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simp)))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 ht
    refine ⟨Ioo_subset_Icc_self h1, ?_⟩
    show (q : ℝ × ℝ).2 + t * v'.2 ∈ Icc (0 : ℝ) 1
    rw [hq₂]
    have ht : 0 ≤ t := ht
    cases top <;> simp only [outward, level, if_true, Bool.false_eq_true, if_false] at hv' ⊢ <;>
      constructor <;> nlinarith [h2.1, h2.2]
  have hd : HasDerivWithinAt (fun t => F (w t)) (L v) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (q : ℝ × ℝ) + t • v') v' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (q : ℝ × ℝ)
    have h2 : HasDerivAt (fun t : ℝ => F' ((q : ℝ × ℝ) + t • v')) (L' v') 0 :=
      HasFDerivAt.comp_hasDerivAt (l := F') 0 (by simpa using hF') h1
    rw [← hv]
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq (hin.mono fun t ht => ?_) ?_
    · simp only [w]
      rw [hrq ht, ← h]
    · simp only [hw0, ← h, zero_smul, add_zero]
  have hd' := HasFDerivAt.hasDerivWithinAt_of_comp (hw0 ▸ hF) hL hw.continuousWithinAt hd
  have hs := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd').const_mul
    (outward top))
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hs
  refine le_of_tendsto hs (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht : 0 < t := ht
  have hwt : (w t).2 ∈ Icc (0 : ℝ) 1 := (ρ (r (q + t • v'))).2.2
  rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by simpa using ht.le)
  show outward top * (w t).2 - outward top * (w 0).2 ≤ 0
  rw [hw0, hlev]
  cases top <;> simp [outward, level] <;> linarith [hwt.1, hwt.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K]
  {A B : Boundary C} {A' B' : Boundary K}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Diagram

/-- A point of a ribbon on a base of a coupon is at a position where a ribbon is attached. -/
theorem fst_mem_of_figure (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool} {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (hl : List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
      (D.graph.legs c top) xs) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hq₂ : q.2 = level top)
    (hzq : z.1 = D.plaque c q) : q.1 ∈ xs := by
  obtain ⟨r, s, hs, a, -, b, -, γ, rfl⟩ := hz
  obtain ⟨e, top₁, hb, rfl, htop⟩ := D.strand_plaque r c s q hs hq hzq
  obtain rfl := level_inj (hq₂.symm.trans htop)
  obtain ⟨x, hx, hRx⟩ := exists_mem_of_forall₂_of_mem_right hl.flip hb
  obtain rfl : q = (x, level top) := ((D.plaque_injective c c _ _
    (mem_unitSquare_level (hxs x hx) top) hq (hRx.1.symm.trans hzq)).2).symm
  exact hx

/-- **The legs of a coupon, with labels.** Two diagrams are placed in a manifold so that a coupon of
the first and one of the second are the same, up to their parametrisations, and the ribbons have the
same points and directed velocities there. Then the two coupons have the same legs, with their
directions and with all labels that agree on ribbons ending at one point. -/
theorem map_legs_eq_of_label {D : Diagram A B} {D' : Diagram A' B'} {X : Type*}
    {lab : Fin D.graph.ribbons → X} {lab' : Fin D'.graph.ribbons → X} {ψ ψ' : ℝ × ℝ × ℝ → M}
    {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ' ∘ unitSquare.domRestrict (D'.plaque c')))
    {N N' : Set (ℝ × ℝ × ℝ)} (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hN' : ∀ q ∈ unitSquare, D'.plaque c' q ∈ N') (hinj' : InjOn ψ' N')
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q)))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.plaque c' q))
    (hto : ∀ z ∈ D.figure.1, z.1 ∈ N → (∃ q ∈ unitSquare, ψ' (D'.plaque c' q) = ψ z.1) →
      ∃ z' ∈ D'.figure.1, z'.1 ∈ N' ∧ ψ' z'.1 = ψ z.1)
    (hfrom : ∀ z' ∈ D'.figure.1, z'.1 ∈ N' → (∃ q ∈ unitSquare, ψ (D.plaque c q) = ψ' z'.1) →
      ∃ z ∈ D.figure.1, z.1 ∈ N ∧ ψ z.1 = ψ' z'.1 ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1 : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z'.1 z'.2.1)
    (top : Bool) (hlab : ∀ b ∈ D.graph.legs c top, ∀ b' ∈ D'.graph.legs c' top,
      ψ (D.strand b.1 (level b.2)) = ψ' (D'.strand b'.1 (level b'.2)) → lab b.1 = lab' b'.1) :
    (D'.graph.legs c' top).map (fun b => (lab' b.1, D'.graph.upward b !top)) =
      (D.graph.legs c top).map fun b => (lab b.1, D.graph.upward b !top) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := hsame
  have hρ' : ∀ q : unitSquare, ψ' (D'.plaque c' q) = ψ (D.plaque c (ρ q)) := hρ
  have hlev : ∀ q : unitSquare, (ρ q : ℝ × ℝ).2 = level top ↔ (q : ℝ × ℝ).2 = level top := by
    intro q
    cases top
    exacts [(hb q).1, (hb q).2]
  obtain ⟨xs, hxs, hxsI, hl⟩ := D.legs_attached c top
  obtain ⟨ys, hys, hysI, hl'⟩ := D'.legs_attached c' top
  let bp : ℝ → unitSquare := fun y =>
    ⟨(projIcc (0 : ℝ) 1 zero_le_one y, level top), Subtype.prop _, level_mem top⟩
  have hbp : ∀ y ∈ Icc (0 : ℝ) 1, (bp y : ℝ × ℝ) = (y, level top) := fun y hy =>
    Prod.ext (by simp [bp, projIcc_of_mem _ hy]) rfl
  have hbp₂ : ∀ y, (bp y : ℝ × ℝ).2 = level top := fun _ => rfl
  let f : ℝ → ℝ := fun y => (ρ (bp y) : ℝ × ℝ).1
  have hf : ∀ y, (ρ (bp y) : ℝ × ℝ) = (f y, level top) := fun y =>
    Prod.ext rfl ((hlev _).2 (hbp₂ y))
  have hfI : ∀ y, (f y, level top) ∈ unitSquare := fun y => ⟨(ρ (bp y)).2.1, level_mem top⟩
  have hfpt : ∀ y ∈ Icc (0 : ℝ) 1,
      ψ' (D'.plaque c' (y, level top)) = ψ (D.plaque c (f y, level top)) := fun y hy => by
    rw [← hf, ← hbp _ hy, hρ']
  -- the end of a leg of the second coupon, in the two figures
  have back : ∀ y ∈ ys, ∀ b' ∈ D'.graph.legs c' top,
      IsLegAt (D'.strand b'.1) (D'.framing b'.1) (D'.plaque c') b'.2 top y →
      ∃ z' ∈ D'.figure.1, ∃ z ∈ D.figure.1, z'.1 = D'.plaque c' (y, level top) ∧
        z.1 = D.plaque c (f y, level top) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1 : E) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z'.1 z'.2.1 := by
    intro y hy b' _ hleg
    have hyI := Ioo_subset_Icc_self (hysI y hy)
    obtain ⟨z', hz', hzp⟩ := D'.exists_mem_figure_level b'
    have hz'y : z'.1 = D'.plaque c' (y, level top) := hzp.trans hleg.1
    obtain ⟨z, hz, hzN, hzz, hv⟩ := hfrom z' hz'
      (hz'y ▸ hN' _ (mem_unitSquare_level (hysI y hy) top))
      ⟨_, hfI y, (hfpt y hyI).symm.trans (congrArg ψ' hz'y.symm)⟩
    exact ⟨z', hz', z, hz, hz'y, hinj hzN (hN _ (hfI y))
      (hzz.trans ((congrArg ψ' hz'y).trans (hfpt y hyI))), hv⟩
  have hmono : StrictMonoOn f (Icc 0 1) := by
    intro y hy y' hy' hlt
    refine lt_of_le_of_ne (hm (bp y) (bp y') rfl (by cases top <;> simp [bp, level]) ?_)
      fun he => hlt.ne ?_
    · rw [hbp _ hy, hbp _ hy']
      exact hlt.le
    · have h := congrArg Subtype.val (ρ.injective (Subtype.ext ((hf y).trans
        ((congrArg (·, level top) he).trans (hf y').symm))))
      rw [hbp _ hy, hbp _ hy'] at h
      exact congrArg Prod.fst h
  obtain rfl : ys.map f = xs := by
    refine List.SortedLT.eq_of_mem_iff (List.Pairwise.sortedLT (List.pairwise_map.2 ?_)) hxs
      fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact hys.pairwise.imp_of_mem fun ha hb' hab =>
        hmono (Ioo_subset_Icc_self (hysI _ ha)) (Ioo_subset_Icc_self (hysI _ hb')) hab
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b', hb', hleg⟩ := exists_mem_of_forall₂_of_mem_right hl' hy
      obtain ⟨-, -, z, hz, -, hzy, -⟩ := back y hy b' hb' hleg
      exact D.fst_mem_of_figure hxsI hl hz (q := (f y, level top)) (hfI y) rfl hzy
    · obtain ⟨b, -, hleg⟩ := exists_mem_of_forall₂_of_mem_right hl hx
      have hxq := mem_unitSquare_level (hxsI x hx) top
      let q : unitSquare := ρ.symm ⟨(x, level top), hxq⟩
      have hρq : ρ q = ⟨(x, level top), hxq⟩ := ρ.apply_symm_apply _
      have hq₂ : (q : ℝ × ℝ).2 = level top := (hlev q).1 (by rw [hρq])
      have hq : bp (q : ℝ × ℝ).1 = q := Subtype.ext ((hbp _ q.2.1).trans (Prod.ext rfl hq₂.symm))
      have hκ : ψ' (D'.plaque c' q) = ψ (D.plaque c (x, level top)) := by rw [hρ', hρq]
      obtain ⟨z, hz, hzp⟩ := D.exists_mem_figure_level b
      have hzx : z.1 = D.plaque c (x, level top) := hzp.trans hleg.1
      obtain ⟨z', hz', hzN, hzz⟩ := hto z hz (hzx ▸ hN _ hxq) ⟨q, q.2, hzx ▸ hκ⟩
      refine List.mem_map.2 ⟨(q : ℝ × ℝ).1, D'.fst_mem_of_figure hysI hl' hz' q.2 hq₂
        (hinj' hzN (hN' _ q.2) (hzz.trans (hzx ▸ hκ.symm))), ?_⟩
      simp only [f, hq, hρq]
  refine (map_eq_map_of_forall₂ (List.forall₂_map_right_iff.1 hl) hl'
    fun b hb b' hb' y hy hleg hleg' => Eq.symm ?_).symm
  obtain ⟨z', hz', z, hz, hz'y, hzy, hv⟩ := back y hy b' hb' hleg'
  obtain ⟨-, ⟨a, β, hβ, hvz⟩, -⟩ := D.figure_of_isLegAt hb hleg hz hzy
  obtain ⟨-, ⟨a', β', hβ', hvz'⟩, -⟩ := D'.figure_of_isLegAt hb' hleg' hz' hz'y
  have hyI := Ioo_subset_Icc_self (hysI y hy)
  refine Prod.ext (hlab b hb b' hb' ((congrArg ψ hleg.1).trans ((hfpt y hyI).symm.trans
    (congrArg ψ' hleg'.1.symm)))).symm ?_
  obtain ⟨p, v, n, col⟩ := z
  obtain ⟨p', v', n', col'⟩ := z'
  obtain rfl : p = _ := hzy
  obtain rfl : p' = _ := hz'y
  obtain rfl : v = _ := hvz
  obtain rfl : v' = _ := hvz'
  have hyq := mem_unitSquare_level (hysI y hy) top
  have hx₀ := hfpt y hyI
  let χ := extChartAt I (ψ (D.plaque c (f y, level top)))
  have hχ : HasMFDerivAt I 𝓘(ℝ, E) χ (ψ (D.plaque c (f y, level top)))
      (mfderiv I 𝓘(ℝ, E) χ (ψ (D.plaque c (f y, level top)))) :=
    (mdifferentiableAt_extChartAt (by simp)).hasMFDerivAt
  have hχ' : HasMFDerivAt I 𝓘(ℝ, E) χ (ψ' (D'.plaque c' (y, level top)))
      (mfderiv I 𝓘(ℝ, E) χ (ψ (D.plaque c (f y, level top)))) := by
    rw [hx₀]
    exact hχ
  let dχ : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) χ (ψ (D.plaque c (f y, level top)))
  let dψ : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c (f y, level top))
  let dψ' : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.plaque c' (y, level top))
  let L : ℝ × ℝ →L[ℝ] E := (dχ.comp dψ).comp (fderiv ℝ (D.plaque c) (f y, level top))
  let L' : ℝ × ℝ →L[ℝ] E := (dχ.comp dψ').comp (fderiv ℝ (D'.plaque c') (y, level top))
  have hF : HasFDerivAt (fun q => χ (ψ (D.plaque c q))) L (f y, level top) :=
    (hasMFDerivAt_iff_hasFDerivAt.1 (hχ.comp _ (hψ _ (hfI y)).1.hasMFDerivAt)).comp
      (f y, level top) ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
  have hF' : HasFDerivAt (fun q => χ (ψ' (D'.plaque c' q))) L' (y, level top) :=
    (hasMFDerivAt_iff_hasFDerivAt.1 (hχ'.comp _ (hψ' _ hyq).hasMFDerivAt)).comp
      (y, level top) ((D'.plaque_contDiff c').differentiable (by simp) _).hasFDerivAt
  have hL : Function.Injective L :=
    ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).bijective.1.comp
      (hψ _ (hfI y)).2).comp (D.plaque_immersion c _ (hfI y))
  have hin : ∀ {w w' : ℝ × ℝ}, L' w' = L w → outward top * w'.2 < 0 → outward top * w.2 ≤ 0 :=
    fun {w w'} => inward_of_reparam (F := fun q => χ (ψ (D.plaque c q)))
      (F' := fun q => χ (ψ' (D'.plaque c' q))) ρ.continuous (fun q => congrArg χ (hρ' q))
      (top := top) (q := bp y) (by rw [hbp _ hyI]; exact hysI y hy) rfl (by rw [hf])
      (by rw [hf]; exact hF) (by rw [hbp _ hyI]; exact hF')
      (LinearMap.isClosedEmbedding_of_injective (f := (L : ℝ × ℝ →ₗ[ℝ] E))
        (LinearMap.ker_eq_bot.2 hL)).isInducing
  have hLL : L' (a', β' * outward (D'.graph.upward b' !top)) =
      L (a, β * outward (D.graph.upward b !top)) := by
    have h := fderiv_apply_eq_add (κ := D.plaque c) (f y, level top)
      (a, β * outward (D.graph.upward b !top))
    have h' := fderiv_apply_eq_add (κ := D'.plaque c') (y, level top)
      (a', β' * outward (D'.graph.upward b' !top))
    exact congrArg dχ ((congrArg dψ' h').trans (hv.symm.trans (congrArg dψ h.symm)))
  have h₁ := hin hLL
  have h₂ := hin (w := -(a, β * outward (D.graph.upward b !top)))
    (w' := -(a', β' * outward (D'.graph.upward b' !top))) (by rw [map_neg, map_neg, hLL])
  show D'.graph.upward b' (!top) = D.graph.upward b !top
  generalize D'.graph.upward b' (!top) = e' at h₁ h₂
  generalize D.graph.upward b (!top) = e at h₁ h₂
  cases top <;> cases e <;> cases e' <;> simp [outward] at h₁ h₂ ⊢ <;>
    first | exact absurd (h₁ hβ') hβ.not_ge | exact absurd (h₂ hβ') hβ.not_ge

/-- **The legs of a coupon from the figure on it.** Two diagrams are placed in a manifold so that a
coupon of the first and one of the second are the same, up to their parametrisations, and the
ribbons have the same points, directed velocities and, up to `g`, colours there. Then the two
coupons have the same legs, with their directions. -/
theorem map_legs_eq_of_isSameCoupon {D : Diagram A B} {D' : Diagram A' B'} {g : C → K}
    {ψ ψ' : ℝ × ℝ × ℝ → M} {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ' ∘ unitSquare.domRestrict (D'.plaque c')))
    {N N' : Set (ℝ × ℝ × ℝ)} (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hN' : ∀ q ∈ unitSquare, D'.plaque c' q ∈ N') (hinj' : InjOn ψ' N')
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c q)))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.plaque c' q))
    (hto : ∀ z ∈ D.figure.1, z.1 ∈ N → (∃ q ∈ unitSquare, ψ' (D'.plaque c' q) = ψ z.1) →
      ∃ z' ∈ D'.figure.1, z'.1 ∈ N' ∧ ψ' z'.1 = ψ z.1)
    (hfrom : ∀ z' ∈ D'.figure.1, z'.1 ∈ N' → (∃ q ∈ unitSquare, ψ (D.plaque c q) = ψ' z'.1) →
      ∃ z ∈ D.figure.1, z.1 ∈ N ∧ ψ z.1 = ψ' z'.1 ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1 : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z'.1 z'.2.1 ∧
        g z.2.2.2 = z'.2.2.2) (top : Bool) :
    (D'.graph.legs c' top).map (fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) =
      (D.graph.legs c top).map fun b => (g (D.colouring.ribbon b.1), D.graph.upward b !top) := by
  refine map_legs_eq_of_label (lab := fun r => g (D.colouring.ribbon r)) hsame hN hinj hN' hinj' hψ
    hψ' hto (fun z' hz' hn hq => ?_) top fun b hb b' hb' e => ?_
  · obtain ⟨z, hz, hzN, hzz, hv, -⟩ := hfrom z' hz' hn hq
    exact ⟨z, hz, hzN, hzz, hv⟩
  · obtain ⟨xs, -, hxs, hl⟩ := D.legs_attached c top
    obtain ⟨ys, -, hys, hl'⟩ := D'.legs_attached c' top
    obtain ⟨x, hx, h⟩ := exists_mem_of_forall₂_left hl hb
    obtain ⟨y, hy, h'⟩ := exists_mem_of_forall₂_left hl' hb'
    have hxq := mem_unitSquare_level (hxs x hx) top
    obtain ⟨z', hz', hzp⟩ := D'.exists_mem_figure_level b'
    have hz'y : z'.1 = D'.plaque c' (y, level top) := hzp.trans h'.1
    have hzx : ψ (D.plaque c (x, level top)) = ψ' z'.1 :=
      (congrArg ψ h.1.symm).trans (e.trans (congrArg ψ' hzp.symm))
    obtain ⟨z, hz, hzN, hzz, -, hcol⟩ := hfrom z' hz'
      (hz'y ▸ hN' _ (mem_unitSquare_level (hys y hy) top)) ⟨_, hxq, hzx⟩
    exact (congrArg g (D.figure_of_isLegAt hb h hz (hinj hzN (hN _ hxq)
      (hzz.trans hzx.symm))).1.symm).trans (hcol.trans (D'.figure_of_isLegAt hb' h' hz' hz'y).1)

end Diagram

end RibbonGraphB
end
