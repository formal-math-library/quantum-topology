/-
The covers by the model curves as one function on their total space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family
import Canon.Lemmas.StableMappingClass.Moduli.Family.MatchedCharts

/-!
# The cover on the total space of model curves

The covers by the model curves over a ball form one function on the total space, holomorphic off
the sections of poles and with holomorphic inverse near them.  Its only critical points on a fibre
are the special points, all simple, and these vary continuously once the square roots at the nodes
are chosen continuously.

## Main definitions

* `CoverDiscs.totalFun`

## Main results

* `CoverDiscs.mdifferentiableAt_totalFun`, `CoverDiscs.exists_inv_totalFun`
* `CoverDiscs.continuousAt_specialSection`
* `CoverDiscs.Normalises.order_specialPoint`, `CoverDiscs.Normalises.order_eq_one_coverFun`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- A holomorphic map composed with the inverse of a local biholomorphism. -/
private theorem mdifferentiableAt_of_isLocalDiffeomorphAt {E E' H H' X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℂ E' H'} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
    [ChartedSpace H' Y] {φ : X → Y} {h : Y → ℂ} {x : X} (hφ : IsLocalDiffeomorphAt I J ω φ x)
    (hh : MDifferentiableAt I 𝓘(ℂ) (h ∘ φ) x) : MDifferentiableAt J 𝓘(ℂ) h (φ x) := by
  have hinv : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hc := MDifferentiableAt.comp (g := h ∘ φ) (f := hφ.localInverse) (φ x)
    (by rw [hinv]; exact hh) (hφ.localInverse_contMDiffAt.mdifferentiableAt (by simp))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hφ.localInverse_eventuallyEq_right] with y hy
  exact (congrArg h hy).symm

/-- A function of finite order with ramification `m - 1` has order `m`. -/
theorem order_eq_of_ramification {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {f : X → ℂ} {x : X}
    (hne : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) {m : ℤ}
    (h : ramification f x = m - 1) :
    RiemannSurface.order (fun y => f y - f x) x = (m : WithTop ℤ) := by
  rw [← WithTop.coe_untop₀_of_ne_top hne,
    show (RiemannSurface.order (fun y => f y - f x) x).untop₀ = m by
      rw [ramification] at h
      linarith]

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (f : C.carrier → ℂ) (r : ℂ)
  {w : (Fin d → ℂ) → Param F.crit C.nodes n} (hw : F.IsSmoothingFamily w)

/-- The covers by the model curves, as one function on the total space. -/
def totalFun (x : F.TotalSpace hw) : ℂ :=
  Sum.elim (fun a : unitBall d × F.core => f a.2)
    (fun y => F.piecesFun f r (w (y.1.1.1)) y.1.1.2) ((F.toTotal hw).symm x).val

variable {F f r} {P : Finset C.carrier}

/-- On the core it is the cover. -/
theorem totalFun_inl (a : unitBall d × F.core) :
    F.totalFun f r hw (F.toTotal hw ((F.family hw).inl a)) = f a.2 := by
  simp only [totalFun, Equiv.symm_apply_apply]
  rfl

/-- On each fibre it is the cover by the model curve. -/
theorem totalFun_totalIncl (hF : F.Normalises f P r) (b : unitBall d)
    (p : F.Carrier (w b) (hw.norm_lt _ b.2)) :
    F.totalFun f r hw (F.totalIncl hw b p) = F.coverFun f r (w b) (hw.norm_lt _ b.2) p := by
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p
  · exact totalFun_inl hw (b, a)
  · show F.totalFun f r hw (F.toTotal hw (F.fibreIncl hw b (F.ofPiece (w b) _ y))) =
      F.coverFun f r (w b) _ (F.ofPiece (w b) _ y)
    rw [coverFun_ofPiece hF]
    by_cases hy : y ∈ (F.model (w b) (hw.norm_lt _ b.2)).V
    · rw [show F.ofPiece (w b) (hw.norm_lt _ b.2) y =
          (F.model (w b) (hw.norm_lt _ b.2)).inl (F.gluingInv (w b) (hw.norm_lt _ b.2) y) from
        (F.model (w b) _).inr_of_mem hy]
      refine (totalFun_inl hw _).trans ?_
      have h := coverFun_ofPiece hF (hw.norm_lt _ b.2) y
      rw [show F.ofPiece (w b) (hw.norm_lt _ b.2) y =
          (F.model (w b) (hw.norm_lt _ b.2)).inl (F.gluingInv (w b) (hw.norm_lt _ b.2) y) from
        (F.model (w b) _).inr_of_mem hy] at h
      exact h
    · rw [F.fibreIncl_ofPiece hw b y, totalFun, Equiv.symm_apply_apply,
        (F.family hw).inr_of_notMem (y := ⟨(b, (y : ℂ)), y.2⟩) hy]
      rfl

/-- Off the poles it is holomorphic. -/
theorem mdifferentiableAt_totalFun (hF : F.Normalises f P r) (b : unitBall d)
    {p : F.Carrier (w b) (hw.norm_lt _ b.2)} (hp : p ∉ poleSet (hw.norm_lt _ b.2) hF) :
    MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (F.totalFun f r hw) (F.totalIncl hw b p) := by
  obtain ⟨hl', hr'⟩ := F.isLocalDiffeomorph_family hw
  suffices h : MDifferentiableAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ)
      (F.totalFun f r hw ∘ F.toTotal hw) (F.fibreIncl hw b p) by
    have hc := MDifferentiableAt.comp (g := F.totalFun f r hw ∘ F.toTotal hw)
      (f := (F.toTotal hw).symm) (F.totalIncl hw b p)
      (by rw [totalIncl, Equiv.symm_apply_apply]; exact h)
      (((F.contMDiff_toTotal hw).2 _).mdifferentiableAt (by simp))
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p
  · have ha : (a : C.carrier) ∉ P := fun h => hp ((ofCore_mem_poleSet _ hF).2 h)
    show MDifferentiableAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ)
      (F.totalFun f r hw ∘ F.toTotal hw) ((F.family hw).inl (b, a))
    refine mdifferentiableAt_of_isLocalDiffeomorphAt (hl' (b, a)) ?_
    rw [show (F.totalFun f r hw ∘ F.toTotal hw) ∘ (F.family hw).inl =
      fun a : unitBall d × F.core => f (a.2 : C.carrier) from funext (totalFun_inl (r := r) hw)]
    exact MDifferentiableAt.comp (g := fun a : F.core => f a) (f := Prod.snd) (b, a)
      ((hF.mdifferentiableAt _ ha).comp a
        ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp))) mdifferentiableAt_snd
  · show MDifferentiableAt _ _ _ (F.fibreIncl hw b (F.ofPiece (w b) _ y))
    rw [F.fibreIncl_ofPiece hw b y]
    refine mdifferentiableAt_of_isLocalDiffeomorphAt (hr' _) ?_
    obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
    have hfun : ∀ z : F.familyPieces hw,
        F.totalFun f r hw (F.toTotal hw ((F.family hw).inr z)) =
          F.piecesFun f r (w z.1.1) z.1.2 := fun z => by
      have h := totalFun_totalIncl hw hF z.1.1 (F.ofPiece _ _ ⟨z.1.2, z.2⟩)
      rwa [totalIncl, F.fibreIncl_ofPiece hw, coverFun_ofPiece hF] at h
    have hne : ∀ k, ((w b).2.1 k).2 ≠ 0 := fun k => hw.smoothed _ b.2 k
    have hd : DifferentiableAt ℂ
        (fun a : (Fin d → ℂ) × ℂ => F.pieceFun f r (w a.1) q (a.2 - F.shift q))
        ((b : Fin d → ℂ), (y : ℂ)) := by
      have hwd : DifferentiableAt ℂ (fun a : (Fin d → ℂ) × ℂ => w a.1)
          ((b : Fin d → ℂ), (y : ℂ)) :=
        DifferentiableAt.comp (g := w) (f := Prod.fst) ((b : Fin d → ℂ), (y : ℂ))
          (hw.analyticAt _ b.2).differentiableAt differentiableAt_fst
      have hz : DifferentiableAt ℂ (fun a : (Fin d → ℂ) × ℂ => a.2 - F.shift q)
          ((b : Fin d → ℂ), (y : ℂ)) := differentiableAt_snd.sub_const _
      rcases q with j | ⟨k, c⟩
      · exact ((hz.pow 2).add
          (differentiableAt_pi.1 hwd.fst j)).const_mul _ |>.const_add _
      · have hu : (y : ℂ) - F.shift (.inr (k, c)) ≠ 0 := (hq.1.resolve_left (hne k)).1
        have hk := differentiableAt_pi.1 hwd.snd.fst k
        have hdiv : DifferentiableAt ℂ (fun a : (Fin d → ℂ) × ℂ =>
            ((w a.1).2.1 k).2 / (a.2 - F.shift (.inr (k, c)))) ((b : Fin d → ℂ), (y : ℂ)) :=
          by simp only [div_eq_mul_inv]; exact hk.snd.mul (hz.inv hu)
        exact ((hz.add hdiv).add hk.fst).const_mul _ |>.const_add _
    have hpr : MDifferentiableAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ)
        (fun z : F.familyPieces hw => ((z.1.1 : Fin d → ℂ), z.1.2)) ⟨(b, (y : ℂ)), y.2⟩ :=
      ((contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_subtype_val)).contMDiffAt
        |>.prodMk_space (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt).mdifferentiableAt
        (n := ω) (by simp)
    refine (MDifferentiableAt.comp (f := fun z : F.familyPieces hw =>
      ((z.1.1 : Fin d → ℂ), z.1.2)) ⟨(b, (y : ℂ)), y.2⟩
      (mdifferentiableAt_iff_differentiableAt.2 hd) hpr).congr_of_eventuallyEq ?_
    filter_upwards [(by fun_prop : Continuous fun z : F.familyPieces hw =>
      ((z.1.1 : Fin d → ℂ), z.1.2 - F.shift q)).continuousAt.eventually
        (eventually_mem_pieceDom (hw.analyticAt _ b.2) (hw.eventually_sameNodes F b.2) q hq)]
      with z hz
    exact (hfun z).trans (piecesFun_eq (hw.norm_lt _ z.1.1.2) hz)

/-- Near a pole its inverse is holomorphic. -/
theorem exists_inv_totalFun (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0) (b : unitBall d)
    {p : F.core} (hp : (p : C.carrier) ∈ P) :
    ∃ W : Set (F.TotalSpace hw), IsOpen W ∧
      F.totalIncl hw b (F.ofCore (w b) (hw.norm_lt _ b.2) p) ∈ W ∧
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (fun x => (F.totalFun f r hw x)⁻¹) W := by
  obtain ⟨hl', -⟩ := F.isLocalDiffeomorph_family hw
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1
    (exists_inv_of_simplePole (hF.order_pole _ hp) (hf0 _ hp)).2
  refine ⟨F.toTotal hw '' ((F.family hw).inl '' (univ ×ˢ (Subtype.val ⁻¹' O))), ?_,
    ⟨(F.family hw).inl (b, p), ⟨(b, p), ⟨trivial, hpO⟩, rfl⟩, rfl⟩, ?_⟩
  · rw [Equiv.image_eq_preimage_symm]
    exact ((F.family hw).isOpenEmbedding_inl.isOpenMap _
      (isOpen_univ.prod (hOo.preimage continuous_subtype_val))).preimage
        (F.contMDiff_toTotal hw).2.continuous
  · rintro _ ⟨_, ⟨⟨b', a⟩, ⟨-, ha⟩, rfl⟩, rfl⟩
    suffices h : MDifferentiableAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ)
        ((fun x => (F.totalFun f r hw x)⁻¹) ∘ F.toTotal hw) ((F.family hw).inl (b', a)) by
      have hc := MDifferentiableAt.comp
        (g := (fun x => (F.totalFun f r hw x)⁻¹) ∘ F.toTotal hw)
        (f := (F.toTotal hw).symm) (F.toTotal hw ((F.family hw).inl (b', a)))
        (by rw [Equiv.symm_apply_apply]; exact h)
        (((F.contMDiff_toTotal hw).2 _).mdifferentiableAt (by simp))
      exact (hc.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)).mdifferentiableWithinAt
    refine mdifferentiableAt_of_isLocalDiffeomorphAt (hl' (b', a)) ?_
    rw [show ((fun x => (F.totalFun f r hw x)⁻¹) ∘ F.toTotal hw) ∘ (F.family hw).inl =
      fun a : unitBall d × F.core => (f (a.2 : C.carrier))⁻¹ from
        funext fun a => congrArg Inv.inv (totalFun_inl (r := r) hw a)]
    exact MDifferentiableAt.comp (g := fun a : F.core => (f a)⁻¹) (f := Prod.snd) (b', a)
      (MDifferentiableAt.comp (g := fun x => (f x)⁻¹) (f := Subtype.val) a (hO _ ha)
        ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp))) mdifferentiableAt_snd

/-- Special points vary continuously with continuously chosen special values. -/
theorem continuousAt_specialSection {b₁ : Fin d → ℂ} (hb₁ : b₁ ∈ unitBall d)
    {p : Cut F.crit C.nodes} {u : (Fin d → ℂ) → ℂ} (hu : ContinuousAt u b₁)
    {s : (Fin d → ℂ) → Cut F.crit C.nodes}
    (hs : ∀ b ∈ unitBall d, pieceSource (w b) (s b) = p ∧ F.specialValue (w b) (s b) = u b)
    {G : (Fin d → ℂ) → F.TotalSpace hw}
    (hG : ∀ b (hb : b ∈ unitBall d),
      G b = F.totalIncl hw ⟨b, hb⟩ (F.specialPoint (w b) (hw.norm_lt _ hb) (s b))) :
    ContinuousAt G b₁ := by
  have hmem : ∀ b : unitBall d, (b, F.shift p + u b) ∈ F.familyPieces hw := fun b => by
    show F.shift p + u b ∈ F.pieces (w b)
    rw [← (hs b b.2).1, ← (hs b b.2).2]
    exact (F.specialPiece (w b) (hw.norm_lt _ b.2) (s b)).2
  have heq : ∀ b : unitBall d,
      G b = F.toTotal hw ((F.family hw).inr ⟨(b, F.shift p + u b), hmem b⟩) := fun b => by
    rw [hG b b.2, totalIncl, specialPoint, F.fibreIncl_ofPiece hw]
    refine congrArg (fun z => F.toTotal hw ((F.family hw).inr z)) (Subtype.ext (Prod.ext rfl ?_))
    show F.shift (pieceSource (w b) (s b)) + F.specialValue (w b) (s b) = _
    rw [(hs b b.2).1, (hs b b.2).2]
  suffices h : ContinuousAt (fun b : unitBall d => G b) ⟨b₁, hb₁⟩ from
    ((unitBall d).2.isOpenEmbedding_subtypeVal.continuousAt_iff).1 h
  refine ContinuousAt.congr ?_ (Eventually.of_forall fun b => (heq b).symm)
  refine (F.contMDiff_toTotal hw).1.continuous.continuousAt.comp
    ((F.family hw).continuous_inr.continuousAt.comp ?_)
  rw [IsInducing.subtypeVal.continuousAt_iff]
  exact continuousAt_id.prodMk (continuousAt_const.add
    (hu.comp (x := (⟨b₁, hb₁⟩ : unitBall d)) continuous_subtype_val.continuousAt))

omit hw

variable {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)

/-- With all nodes smoothed the special points are simple critical points. -/
theorem Normalises.order_specialPoint (hF : F.Normalises f P r) (ht : ∀ k, (w.2.1 k).2 ≠ 0)
    (s : Cut F.crit C.nodes) :
    let _ := F.riemannSurface_carrier w hw
    RiemannSurface.order
        (fun y => F.coverFun f r w hw y - F.coverFun f r w hw (F.specialPoint w hw s))
        (F.specialPoint w hw s) = ((2 : ℤ) : WithTop ℤ) := by
  let _ := F.riemannSurface_carrier w hw
  obtain ⟨h1, h2⟩ := hF.ramification_ofPiece hw (F.specialPiece w hw s)
  refine order_eq_of_ramification h1 (h2.trans ?_)
  rw [if_pos ⟨s, fun k _ _ => ht k, rfl⟩]
  norm_num

/-- Off the poles and the special points the cover is unramified. -/
theorem Normalises.order_eq_one_coverFun (hF : F.Normalises f P r) {x : F.Carrier w hw}
    (hx : x ∉ poleSet hw hF) (hs : x ∉ range (F.specialPoint w hw)) :
    let _ := F.riemannSurface_carrier w hw
    RiemannSurface.order (fun y => F.coverFun f r w hw y - F.coverFun f r w hw x) x =
      ((1 : ℤ) : WithTop ℤ) := by
  let _ := F.riemannSurface_carrier w hw
  obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
  · obtain ⟨h1, h2⟩ := hF.ramification_ofCore hw a
    refine order_eq_of_ramification h1 (h2.trans ?_)
    rw [(hF.ramification_core a.2).2.1 fun h => hx ((ofCore_mem_poleSet hw hF).2 h)]
    norm_num
  · obtain ⟨h1, h2⟩ := hF.ramification_ofPiece hw y
    refine order_eq_of_ramification h1 (h2.trans ?_)
    rw [if_neg fun ⟨s, _, he⟩ => hs ⟨s, by rw [specialPoint, ← he]; rfl⟩]
    norm_num

end CoverDiscs

end StableMappingClass.Moduli
