/-
Holomorphic families of smooth curves near a model curve are families of model curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Lift.Model
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Lift.Parameters
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Family.ExtendCover
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# Lifting ball families to the model curves

A holomorphic family of smooth curves whose central curve is a model curve is, near the centre,
the pull-back of the model curves by a holomorphic map of the parameters: the cover extends to
the nearby curves, and the parameters are its critical values and values at the marks.

## Main results

* `CoverDiscs.Normalises.exists_lift`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- With all nodes smoothed the fibres of the scaled total space are model curves. -/
theorem isFibreMap_totalIncl {w : (Fin d → ℂ) → Param F.crit C.nodes n}
    (hs : F.IsSmoothingFamily w) {ρ : ℂ} (hρ : ρ ≠ 0) (b : unitBall d) :
    let _ := F.riemannSurface_carrier (w b) (hs.norm_lt _ b.2)
    IsFibreMap (Fin (d + 1) → ℂ) (fun x => ρ • F.totalProj hs x) (ρ • (b : Fin d → ℂ))
      (F.totalIncl hs b) := by
  let _ := F.riemannSurface_carrier (w b) (hs.norm_lt _ b.2)
  refine ⟨(F.contMDiff_totalIncl hs b).mdifferentiable (by simp), F.injective_totalIncl hs b,
    F.injective_mfderiv_totalIncl hs b, (F.range_totalIncl hs b).trans (Set.ext fun x => ?_)⟩
  exact ((smul_right_injective _ hρ).eq_iff).symm

/-- The scaled projection of the total space is a holomorphic submersion. -/
theorem surjective_mfderiv_smul_totalProj {w : (Fin d → ℂ) → Param F.crit C.nodes n}
    (hs : F.IsSmoothingFamily w) {ρ : ℂ} (hρ : ρ ≠ 0) :
    MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (fun x => ρ • F.totalProj hs x) ∧
      ∀ x, Surjective
        (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (fun x => ρ • F.totalProj hs x) x) := by
  set l : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := ρ • ContinuousLinearMap.id ℂ (Fin d → ℂ)
  have hp := (F.contMDiff_totalProj hs).mdifferentiable (by simp)
  refine ⟨l.mdifferentiable.comp hp, fun x v => ?_⟩
  obtain ⟨u, hu⟩ := F.surjective_mfderiv_totalProj hs x (ρ⁻¹ • v)
  have hc := mfderiv_comp x (l.mdifferentiableAt (x := F.totalProj hs x)) (hp x)
  rw [l.mfderiv_eq] at hc
  refine ⟨u, (DFunLike.congr_fun hc u).trans ?_⟩
  show l (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (F.totalProj hs) x u) = v
  rw [hu]
  show ρ • (ρ⁻¹ • v) = v
  rw [smul_smul, mul_inv_cancel₀ hρ]
  exact one_smul ℂ v

/-- **A ball family through a model curve is locally a family of model curves.** -/
theorem Normalises.exists_lift (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    {w₁ : Param F.crit C.nodes n} (hw₁ : ‖w₁‖ < 1 / 8)
    (hdim : Module.finrank ℂ (polarFunctions (F.node w₁ hw₁)
      fun p : P => F.ofCore w₁ hw₁ ⟨p, hF.mem_core p.2⟩) + g ≤ P.card + 1)
    (B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) (hB : ∀ b, (B b).nodes = 0)
    {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace (Fin (d + 1) → ℂ) E]
    [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E] {π : E → Fin d → ℂ}
    {σ : Fin n → (Fin d → ℂ) → E} {i : ∀ b, (B b).carrier → E}
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hsurj : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x))
    (hK : ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ ball 0 1 → IsCompact (π ⁻¹' K))
    (hσ : ∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (σ j) (ball 0 1) ∧
      ∀ b ∈ ball (0 : Fin d → ℂ) 1, π (σ j b) = b)
    (hi : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧ Injective (i b) ∧
      (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
      range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, i b ((B b).mark j) = σ j b)
    {e₀ : RiemannSurface.Biholomorph (F.curve w₁ ⟨f, P, r, hF⟩ hw₁).carrier
      (B ⟨0, mem_ball_self one_pos⟩).carrier}
    (he₀ : IsNodalIso (F.curve w₁ ⟨f, P, r, hF⟩ hw₁) (B ⟨0, mem_ball_self one_pos⟩) e₀) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ δ ∈ Ioc (0 : ℝ) ρ, ∃ (w : (Fin d → ℂ) → Param F.crit C.nodes n)
      (hs : F.IsSmoothingFamily fun b => w ((ρ : ℂ) • b)) (L : F.TotalSpace hs → E),
      DifferentiableOn ℂ w (ball 0 ρ) ∧ w 0 = w₁ ∧
      ContinuousOn L {x | (ρ : ℂ) • F.totalProj hs x ∈ ball 0 δ} ∧
      (∀ x : F.core, L (F.coreSection hs x 0) =
        i ⟨0, mem_ball_self one_pos⟩ (e₀.toEquiv (F.ofCore w₁ hw₁ x))) ∧
      ∀ (b : unitBall d) (b' : ball (0 : Fin d → ℂ) 1), (ρ : ℂ) • (b : Fin d → ℂ) = b' →
        (b' : Fin d → ℂ) ∈ ball 0 δ →
        ∃ e : RiemannSurface.Biholomorph
            (F.curve (w ((ρ : ℂ) • (b : Fin d → ℂ))) ⟨f, P, r, hF⟩ (hs.norm_lt _ b.2)).carrier
            (B b').carrier,
          IsNodalIso _ _ e ∧ ∀ y, i b' (e.toEquiv y) = L (F.totalIncl hs b y) := by
  classical
  let o : ball (0 : Fin d → ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  let _ := F.riemannSurface_carrier w₁ hw₁
  have := F.compactSpace_carrier w₁ hw₁
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : RiemannSurface.Biholomorph (F.Carrier w₁ hw₁) (B o).carrier,
      ∀ x, e₁.toEquiv x = e₀.toEquiv x := ⟨e₀, fun _ => rfl⟩
  have ht : ∀ k, (w₁.2.1 k).2 ≠ 0 := fun k h => by
    obtain ⟨σe, -⟩ := he₀.exists_equiv
    exact (Fin.cast (hB o) (σe ((F.keptEquiv w₁).symm ⟨k, h⟩))).elim0
  have : IsEmpty (F.keptNode w₁) := ⟨fun k => ht k.1 k.2⟩
  have : IsEmpty (Fin (Fintype.card (F.keptNode w₁))) :=
    ⟨fun l => isEmptyElim (F.keptEquiv w₁ l)⟩
  have hdV : Module.finrank ℂ (Fin (d + 1) → ℂ) = Module.finrank ℂ (Fin d → ℂ) + 1 := by simp
  have hfib : ∀ b : ball (0 : Fin d → ℂ) 1,
      IsFibreMap (Fin (d + 1) → ℂ) π (b : Fin d → ℂ) (i b) :=
    fun b => ⟨(hi b).1, (hi b).2.1, (hi b).2.2.1, (hi b).2.2.2.1⟩
  have := (B o).compactSpace
  have : Nonempty (B o).carrier := (B o).connected.toNonempty.elim fun z => ⟨z.out⟩
  -- the cover extends
  set q : P → F.Carrier w₁ hw₁ := fun p => F.ofCore w₁ hw₁ ⟨p, hF.mem_core p.2⟩
  have hq : Injective q := fun p p' h =>
    Subtype.ext (congrArg (fun a : F.core => (a : C.carrier)) ((F.model w₁ hw₁).inl_injective h))
  have hpole : ∀ x, x ∈ range q ↔ x ∈ poleSet hw₁ hF := fun x => by
    simp only [poleSet, Finset.mem_image, Finset.mem_attach, true_and]
    rfl
  obtain ⟨G, W, hW, hGd, hWmem, hGe, hpoleB⟩ := exists_extended_cover hπ hdV hsurj hK B hB hfib
    (o := o) rfl hq (f := F.coverFun f r w₁ hw₁)
    (by
      convert hF.coverFun_mem_polarFunctions hf0 hw₁ using 3
      exact (F.corePoint_eq hw₁ _).symm)
    (fun p => Normalises.order_pole_coverFun hw₁ hF _ ((hpole _).1 ⟨p, rfl⟩))
    (by rwa [Fintype.card_coe]) e₁
  have hWmem' : ∀ x, x ∉ poleSet hw₁ hF → i o (e₁.toEquiv x) ∈ W := fun x hx =>
    hWmem x fun h => hx ((hpole x).1 h)
  have hspecial : ∀ s, F.specialPoint w₁ hw₁ s ∉ poleSet hw₁ hF := fun s h => by
    obtain ⟨p, hp⟩ := (hpole _).2 h
    exact F.specialPoint_ne_ofCore w₁ hw₁ s _ hp
  have hordG : ∀ x, RiemannSurface.order (fun y => G (i o y) - G (i o (e₁.toEquiv x)))
      (e₁.toEquiv x) =
        RiemannSurface.order (fun y => F.coverFun f r w₁ hw₁ y - F.coverFun f r w₁ hw₁ x) x :=
    fun x => (order_comp_biholomorph e₁ (fun y => G (i o y) - G (i o (e₁.toEquiv x))) x).symm.trans
      (congrArg (fun φ => RiemannSurface.order φ x) (funext fun y => by rw [hGe, hGe]))
  -- critical values
  choose U sec Φc hUo hU0 hsec0 hsecd hsecW hΦc hΦcx _ hΦcv _ using fun s =>
    exists_criticalChart hπ hdV (hfib o) hW hGd (hWmem' _ (hspecial s)) (hsurj _)
      ((hordG _).trans (hF.order_specialPoint hw₁ ht s))
  have hmark : ∀ j, i o (e₁.toEquiv (F.markPoint w₁ hw₁ j)) = σ j 0 := fun j => by
    rw [← (hi o).2.2.2.2 j, he₀.2 j, he₁]
    rfl
  have hmarkpole : ∀ j, F.markPoint w₁ hw₁ j ∉ poleSet hw₁ hF := fun j h => by
    rw [markPoint, ofCore_mem_poleSet] at h
    exact hF.pole_notMem _ h (.inr j) ⟨_, mem_closedBall_zero_iff.2
      ((Param.norm_mark_lt hw₁ j).le.trans (by norm_num)), rfl⟩
  set Ub : Set (Fin d → ℂ) := (⋂ s, U s) ∩ ⋂ j, ball 0 1 ∩ σ j ⁻¹' W
  have hUb : Ub ∈ 𝓝 (0 : Fin d → ℂ) := by
    refine Filter.inter_mem (Filter.iInter_mem.2 fun s => (hUo s).mem_nhds (hU0 s))
      (Filter.iInter_mem.2 fun j => ((hσ j).1.continuousOn.isOpen_inter_preimage isOpen_ball
        hW).mem_nhds ⟨mem_ball_self one_pos, ?_⟩)
    rw [mem_preimage, ← hmark]
    exact hWmem' _ (hmarkpole j)
  obtain ⟨w, ρ, hρ, hρU, hwd, hw0, hs, hwmark, hwspec⟩ := hF.exists_parameters hw₁ ht
    (v := fun s b => G (sec s b)) (u := fun j b => G (σ j b)) hUb
    (fun s => (mdifferentiableOn_iff_differentiableOn.1
      (hGd.comp (hsecd s) fun b hb => (hsecW s b hb).2)).mono fun b hb => mem_iInter.1 hb.1 s)
    (fun j => mdifferentiableOn_iff_differentiableOn.1 (hGd.comp
      ((hσ j).1.mono fun b hb => (mem_iInter.1 hb.2 j).1) fun b hb => (mem_iInter.1 hb.2 j).2))
    (fun s => by rw [hsec0, hGe]) (fun j => by rw [← hmark, hGe])
  let z : unitBall d := ⟨0, mem_ball_self one_pos⟩
  have hw0' : w ((ρ : ℂ) • ((z : unitBall d) : Fin d → ℂ)) = w₁ := by
    rw [show ((z : unitBall d) : Fin d → ℂ) = 0 from rfl, smul_zero, hw0]
  subst hw0'
  let _ := F.riemannSurface_carrier (w ((ρ : ℂ) • ((z : unitBall d) : Fin d → ℂ))) hw₁
  have := F.compactSpace_carrier (w ((ρ : ℂ) • ((z : unitBall d) : Fin d → ℂ))) hw₁
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
  have := F.t2Space_family hs
  have := F.isManifold_totalSpace hs
  set π' : F.TotalSpace hs → Fin d → ℂ := fun x => (ρ : ℂ) • F.totalProj hs x
  obtain ⟨hπ', hsurj'⟩ := surjective_mfderiv_smul_totalProj hs hρ'
  have : Nonempty (F.Carrier _ hw₁) := ⟨F.ofPiece _ hw₁ (F.somePiece _ hw₁)⟩
  have hz : IsFibreMap (Fin (d + 1) → ℂ) π' 0 (F.totalIncl hs z) := by
    have h := isFibreMap_totalIncl hs hρ' z
    exact ⟨h.mdifferentiable, h.injective, h.immersive,
      h.range_eq.trans (congrArg (fun c => π' ⁻¹' {c}) (smul_zero (ρ : ℂ)))⟩
  set G' : F.TotalSpace hs → ℂ := F.totalFun f r hs
  have hG'e : ∀ x, G' (F.totalIncl hs z x) = F.coverFun f r _ hw₁ x :=
    fun x => totalFun_totalIncl hs hF z x
  -- off the sections of poles
  set W' : Set (F.TotalSpace hs) :=
    ⋂ p : P, {y | F.coreSection hs ⟨p, hF.mem_core p.2⟩ (F.totalProj hs y) ≠ y}
  have hproj : ∀ y, F.totalProj hs y ∈ ball (0 : Fin d → ℂ) 1 := fun y => F.familyProj_mem hs _
  have hW' : IsOpen W' := isOpen_iInter_of_finite fun p =>
    (isClosed_eq (((F.contMDiffOn_sections hs).1 _).continuousOn.comp_continuous
      (F.contMDiff_totalProj hs).continuous hproj) continuous_id).isOpen_compl
  have hG'd : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) G' W' := fun y hy => by
    obtain ⟨x, hx⟩ := (F.range_totalIncl hs ⟨_, hproj y⟩).superset
      (show y ∈ F.totalProj hs ⁻¹' {F.totalProj hs y} from rfl)
    refine (hx ▸ mdifferentiableAt_totalFun hs hF ⟨_, hproj y⟩
      (p := x) fun hp => ?_).mdifferentiableWithinAt
    simp only [poleSet, Finset.mem_image, Finset.mem_attach, true_and] at hp
    obtain ⟨p, rfl⟩ := hp
    exact mem_iInter.1 hy p
      ((F.coreSection_eq hs ⟨p, hF.mem_core p.2⟩ ⟨_, hproj y⟩).trans hx)
  have hW'mem : ∀ x, x ∉ poleSet hw₁ hF → F.totalIncl hs z x ∈ W' := fun x hx => by
    refine mem_iInter.2 fun p hp => hx ?_
    rw [show F.totalProj hs (F.totalIncl hs z x) = (z : Fin d → ℂ) from
      (F.range_totalIncl hs z).subset (mem_range_self x), F.coreSection_eq hs _ z] at hp
    rw [← F.injective_totalIncl hs z hp]
    exact (ofCore_mem_poleSet hw₁ hF).2 p.2
  have hord' : ∀ x, RiemannSurface.order
      (fun y => G' (F.totalIncl hs z y) - G' (F.totalIncl hs z x)) x =
        RiemannSurface.order (fun y => F.coverFun f r _ hw₁ y - F.coverFun f r _ hw₁ x) x :=
    fun x => congrArg (fun φ => RiemannSurface.order φ x) (funext fun y => by rw [hG'e, hG'e])
  have hπz : ∀ x, π' (F.totalIncl hs z x) = 0 := fun x => hz.range_eq.subset (mem_range_self x)
  have hπo : ∀ x, π (i o x) = 0 := fun x => (hfib o).range_eq.subset (mem_range_self x)
  have hFe : ∀ x, G (i o (e₁.toEquiv x)) = G' (F.totalIncl hs z x) := fun x =>
    (hGe x).trans (hG'e x).symm
  -- coordinates round corresponding points
  have hpairs : ∀ x, ∃ Φ' Φ,
      IsMatched (Fin (d + 1) → ℂ) (Fin (d + 1) → ℂ) π π' 0 G G' Φ' Φ ∧
      F.totalIncl hs z x ∈ Φ'.source ∧ i o (e₁.toEquiv x) ∈ Φ.source ∧
      (∀ᶠ y in 𝓝 x, Φ (i o (e₁.toEquiv y)) = Φ' (F.totalIncl hs z y)) ∧
      (x ∉ range (F.specialPoint _ hw₁) → InjOn (fun y => (G y, π y)) Φ.source ∧
        InjOn (fun y => (G' y, π' y)) Φ'.source) := by
    intro x
    by_cases hx : x ∈ poleSet hw₁ hF
    · obtain ⟨p, rfl⟩ := (hpole x).2 hx
      obtain ⟨Φ, hΦ, hΦx, hΦe⟩ := hpoleB p
      obtain ⟨V, hV, hVx, hVd⟩ :=
        exists_inv_totalFun hs hF hf0 z (p := ⟨p, hF.mem_core p.2⟩) p.2
      have hinv := (exists_inv_of_simplePole (f := F.coverFun f r _ hw₁)
        (Normalises.order_pole_coverFun hw₁ hF _ hx) (hf0 p p.2)).1
      obtain ⟨Φ', hΦ', hΦ'x, -, hΦ'e, -⟩ := exists_regularChart hπ' hdV hz hV hVd hVx (hsurj' _)
        (Eq.trans (congrArg (fun φ => RiemannSurface.order φ (q p)) (funext fun y => by
          show (G' (F.totalIncl hs z y))⁻¹ - (G' (F.totalIncl hs z (q p)))⁻¹ = _
          rw [hG'e, hG'e])) hinv)
      obtain ⟨hM, hev, hinj, hinj'⟩ := exists_matched_coordinate (T := fun a : ℂ => a⁻¹)
        inv_injective hΦ hΦ' hΦe hΦ'e hπo hπz (hfib o).mdifferentiable.continuous
        hz.mdifferentiable.continuous hFe hΦx hΦ'x
      exact ⟨Φ', Φ, hM, hΦ'x, hΦx, hev, fun _ => ⟨hinj, hinj'⟩⟩
    by_cases hxs : x ∈ range (F.specialPoint _ hw₁)
    · obtain ⟨s, rfl⟩ := hxs
      obtain ⟨U', sec', Φ', hU'o, hU'0, hsec'0, -, -, hΦ', hΦ'x, -, hΦ'v, huniq⟩ :=
        exists_criticalChart hπ' hdV hz hW' hG'd (hW'mem _ hx) (hsurj' _)
          ((hord' _).trans (hF.order_specialPoint hw₁ ht s))
      obtain ⟨pp, root, s', hroot, hs0, hspec⟩ := hwspec s
      have hmem : ∀ b ∈ unitBall d, (ρ : ℂ) • b ∈ ball (0 : Fin d → ℂ) ρ := fun b hb => by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
        exact mul_lt_of_lt_one_right hρ.1 (mem_ball_zero_iff.1 hb)
      let Gs : (Fin d → ℂ) → F.TotalSpace hs := fun b =>
        if hb : b ∈ unitBall d then
          F.totalIncl hs ⟨b, hb⟩ (F.specialPoint _ (hs.norm_lt _ hb) (s' ((ρ : ℂ) • b)))
        else F.totalIncl hs z (F.specialPoint _ hw₁ s)
      have hGs0 : Gs 0 = F.totalIncl hs z (F.specialPoint _ hw₁ s) := by
        refine (dif_pos z.2).trans ?_
        exact congrArg (fun c => F.totalIncl hs z (F.specialPoint _ hw₁ c))
          (by rw [show ((z : unitBall d) : Fin d → ℂ) = 0 from rfl] at *; simp [hs0])
      have hGsc : ContinuousAt Gs 0 := continuousAt_specialSection hs z.2 (p := pp)
        (u := fun b => root ((ρ : ℂ) • b)) (s := fun b => s' ((ρ : ℂ) • b))
        (ContinuousAt.comp (g := root) (by rwa [smul_zero]) (continuous_const_smul _).continuousAt)
        (fun b hb => ⟨(hspec _ (hmem b hb)).1, (hspec _ (hmem b hb)).2.1⟩) (fun b hb => dif_pos hb)
      have hv : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), G (sec s b) = G' (sec' b) := by
        have h1 : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ),
            b ∈ unitBall d ∧ Gs b ∈ Φ'.source :=
          ((unitBall d).2.eventually_mem z.2).and
            (hGsc.preimage_mem_nhds (Φ'.open_source.mem_nhds (by rwa [hGs0])))
        have h2 : Tendsto (fun b : Fin d → ℂ => (ρ : ℂ)⁻¹ • b) (𝓝 0) (𝓝 0) :=
          (continuous_const_smul _).tendsto' _ _ (smul_zero _)
        filter_upwards [h2.eventually h1] with b ⟨hb, hbΦ⟩
        set b' : unitBall d := ⟨(ρ : ℂ)⁻¹ • b, hb⟩
        have hbb : (ρ : ℂ) • (b' : Fin d → ℂ) = b := smul_inv_smul₀ hρ' b
        rw [← hbb]
        let _ := F.riemannSurface_carrier (w ((ρ : ℂ) • (b' : Fin d → ℂ))) (hs.norm_lt _ b'.2)
        have := F.compactSpace_carrier (w ((ρ : ℂ) • (b' : Fin d → ℂ))) (hs.norm_lt _ b'.2)
        have : Nonempty (F.Carrier (w ((ρ : ℂ) • (b' : Fin d → ℂ))) (hs.norm_lt _ b'.2)) :=
          ⟨F.ofPiece _ _ (F.somePiece _ (hs.norm_lt _ b'.2))⟩
        set sp := F.specialPoint _ (hs.norm_lt _ b'.2) (s' ((ρ : ℂ) • (b' : Fin d → ℂ)))
        have hGs : Gs b' = F.totalIncl hs b' sp := dif_pos b'.2
        have he := huniq _ (F.totalIncl hs b') _ (isFibreMap_totalIncl hs hρ' b') sp
          (by rw [← hGs]; exact hbΦ) (by
            rw [show (fun y => G' (F.totalIncl hs b' y) - G' (F.totalIncl hs b' sp)) =
              fun y => F.coverFun f r _ (hs.norm_lt _ b'.2) y -
                F.coverFun f r _ (hs.norm_lt _ b'.2) sp from funext fun y =>
                  congrArg₂ (· - ·) (totalFun_totalIncl hs hF b' y)
                    (totalFun_totalIncl hs hF b' sp),
              hF.order_specialPoint (hs.norm_lt _ b'.2) (hs.smoothed _ b'.2)]
            exact fun h => absurd (WithTop.coe_inj.1 h) (by norm_num))
        rw [← he]
        exact ((totalFun_totalIncl hs hF b' sp).trans
          ((hspec _ (hmem _ b'.2)).2.2 (hs.norm_lt _ b'.2))).symm
      obtain ⟨Ψ', Ψ, hM, h1, h2, h3⟩ := exists_matched_critical hπ.continuous (hΦc s) hΦ'
        (v := fun b => G (sec s b)) (v' := fun b => G' (sec' b))
        (fun y hy => (hΦcv s y hy).2) (fun y hy => (hΦ'v y hy).2) hv hπo hπz
        (hfib o).mdifferentiable hz.mdifferentiable hFe (hΦcx s) hΦ'x
      exact ⟨Ψ', Ψ, hM, h1, h2, h3, fun h => absurd ⟨s, rfl⟩ h⟩
    · have hone := hF.order_eq_one_coverFun hw₁ hx hxs
      obtain ⟨Φ, hΦ, hΦx, -, hΦe, -⟩ := exists_regularChart hπ hdV (hfib o) hW hGd (hWmem' _ hx)
        (hsurj _) ((hordG x).trans hone)
      obtain ⟨Φ', hΦ', hΦ'x, -, hΦ'e, -⟩ := exists_regularChart hπ' hdV hz hW' hG'd
        (hW'mem _ hx) (hsurj' _) ((hord' x).trans hone)
      obtain ⟨hM, hev, hinj, hinj'⟩ := exists_matched_coordinate (T := id) injective_id hΦ hΦ'
        hΦe hΦ'e hπo hπz (hfib o).mdifferentiable.continuous hz.mdifferentiable.continuous hFe
        hΦx hΦ'x
      exact ⟨Φ', Φ, hM, hΦ'x, hΦx, hev, fun _ => ⟨hinj, hinj'⟩⟩
  have hρ2 : closedBall (0 : Fin d → ℂ) (ρ / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith [hρ.2, hρ.1])
  have hKρ : IsCompact (π' ⁻¹' closedBall 0 (ρ / 2)) := by
    refine (F.isCompact_totalProj_preimage hs (isCompact_closedBall 0 (1 / 2))
      (closedBall_subset_ball (by norm_num))).of_isClosed_subset
      (isClosed_closedBall.preimage hπ'.continuous) fun y hy => ?_
    rw [mem_preimage, mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ.1] at hy
    rw [mem_preimage, mem_closedBall_zero_iff]
    nlinarith [hρ.1]
  obtain ⟨δ₁, hδ₁, hδ₁R, L, hL0, hL, hLfib⟩ := exists_fibred_biholomorph hπ.continuous
    hπ'.continuous (half_pos hρ.1) (hK _ (isCompact_closedBall _ _) hρ2) hKρ
    (hfib o).mdifferentiable.continuous (hfib o).injective (hfib o).range_eq
    hz.mdifferentiable.continuous hz.injective hz.range_eq e₁ (finite_range _) hpairs
  -- marks go to marks
  have hmarks : ∀ j, ∀ᶠ b in 𝓝 (0 : Fin d → ℂ),
      L (F.markSection hs j b) = σ j ((ρ : ℂ) • b) := by
    intro j
    set m := F.markPoint _ hw₁ j
    have hms : m ∉ range (F.specialPoint _ hw₁) := fun ⟨s, hs'⟩ =>
      F.specialPoint_ne_ofCore _ hw₁ s _ hs'.symm
    obtain ⟨Φ, -, hΦx, -, -, hinj⟩ := exists_regularChart hπ hdV (hfib o) hW hGd
      (hWmem' _ (hmarkpole j)) (hsurj _)
      ((hordG m).trans (hF.order_eq_one_coverFun hw₁ (hmarkpole j) hms))
    have hm0 : F.markSection hs j 0 = F.totalIncl hs z m := F.markSection_eq hs j z
    have hc1 : ContinuousAt (fun b => L (F.markSection hs j b)) 0 := by
      refine ContinuousAt.comp ?_ (((F.contMDiffOn_sections hs).2 j).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
      rw [hm0]
      exact (hL _ (show π' _ ∈ _ by rw [hπz]; exact mem_ball_self hδ₁)).2.2.continuousAt
    have hc2 : ContinuousAt (fun b : Fin d → ℂ => σ j ((ρ : ℂ) • b)) 0 :=
      ContinuousAt.comp (g := σ j) (by
        rw [smul_zero]
        exact (hσ j).1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
        (continuous_const_smul _).continuousAt
    have hsmall : ∀ᶠ b : Fin d → ℂ in 𝓝 0, (ρ : ℂ) • b ∈ ball (0 : Fin d → ℂ) (min δ₁ ρ) :=
      (continuous_const_smul _).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [smul_zero]; exact mem_ball_self (lt_min hδ₁ hρ.1)))
    filter_upwards [(unitBall d).2.eventually_mem z.2, hsmall,
      hc1.preimage_mem_nhds (Φ.open_source.mem_nhds (by rw [hm0, hL0]; exact hΦx)),
      hc2.preimage_mem_nhds (Φ.open_source.mem_nhds (by rw [smul_zero, ← hmark]; exact hΦx))]
      with b hb hb' h1 h2
    have hb1 : (ρ : ℂ) • b ∈ ball (0 : Fin d → ℂ) ρ := ball_subset_ball (min_le_right _ _) hb'
    have hproj' : (ρ : ℂ) • F.totalProj hs (F.markSection hs j b) = (ρ : ℂ) • b := by
      rw [F.markSection_eq hs j ⟨b, hb⟩]
      exact congrArg ((ρ : ℂ) • ·) ((F.range_totalIncl hs ⟨b, hb⟩).subset (mem_range_self _))
    obtain ⟨e1, e2, -⟩ := hL (F.markSection hs j b)
      (show (ρ : ℂ) • F.totalProj hs _ ∈ _ by
        rw [hproj']; exact ball_subset_ball (min_le_left _ _) hb')
    refine hinj h1 h2 (Prod.ext ?_ ?_)
    · show G (L _) = G _
      rw [e2, F.markSection_eq hs j ⟨b, hb⟩]
      exact (totalFun_totalIncl hs hF ⟨b, hb⟩ _).trans (hwmark _ hb1 _ j)
    · show π (L _) = π _
      rw [e1, (hσ j).2 _ (ball_subset_ball hρ.2 hb1)]
      exact hproj'
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 hmarks)
  set δ := min (min δ₁ ρ) (ρ * ε)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hρ.1) (mul_pos hρ.1 hε)
  refine ⟨ρ, hρ, δ, ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩, w, hs, L, hwd,
    by simp [z], fun y hy => ?_, fun x => ?_, fun b b' hbb hb' => ?_⟩
  · exact (hL y (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy)).2.2
      |>.continuousAt.continuousWithinAt
  · rw [show F.coreSection hs x 0 = F.totalIncl hs z (F.ofCore _ hw₁ x)
      from F.coreSection_eq hs x z]
    exact (hL0 _).trans (congrArg (i o) (he₁ _))
  let _ := F.riemannSurface_carrier (w ((ρ : ℂ) • (b : Fin d → ℂ))) (hs.norm_lt _ b.2)
  have := F.compactSpace_carrier (w ((ρ : ℂ) • (b : Fin d → ℂ))) (hs.norm_lt _ b.2)
  have : Nonempty (F.Carrier (w ((ρ : ℂ) • (b : Fin d → ℂ))) (hs.norm_lt _ b.2)) :=
    ⟨F.ofPiece _ _ (F.somePiece _ (hs.norm_lt _ b.2))⟩
  have := (B b').compactSpace
  have : Nonempty (B b').carrier := (B b').connected.toNonempty.elim fun z => ⟨z.out⟩
  have hfb := isFibreMap_totalIncl hs hρ' b
  obtain ⟨e, he⟩ := hLfib (b' : Fin d → ℂ)
    (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hb')
    (B b').carrier (i b') (F.Carrier (w ((ρ : ℂ) • (b : Fin d → ℂ))) (hs.norm_lt _ b.2))
    (F.totalIncl hs b) (hi b').1 (hi b').2.1 (hi b').2.2.1 (hi b').2.2.2.1
    hfb.mdifferentiable hfb.injective hfb.immersive (hfb.range_eq.trans (by rw [hbb]))
  refine ⟨e, ⟨?_, fun j => (hi b').2.1 ?_⟩, he⟩
  · have h1 : IsEmpty (Fin (Fintype.card (F.keptNode (w ((ρ : ℂ) • (b : Fin d → ℂ)))))) :=
      ⟨fun l => hs.smoothed _ b.2 _ ((F.keptEquiv _ l).2)⟩
    have h2 : IsEmpty (Fin (B b').nodes) := by rw [hB]; infer_instance
    exact (image_eq_empty.2 (range_eq_empty_iff.2 h1)).trans (range_eq_empty_iff.2 h2).symm
  · have hbε : (b : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ε := by
      have := lt_of_lt_of_le (mem_ball_zero_iff.1 hb') (min_le_right _ _)
      rw [← hbb, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1] at this
      exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left this hρ.1.le)
    refine ((hi b').2.2.2.2 j).trans ((he _).trans ?_).symm
    rw [← hbb]
    exact (congrArg L (F.markSection_eq hs j b).symm).trans (hεball hbε j)

end StableMappingClass.Moduli.CoverDiscs
