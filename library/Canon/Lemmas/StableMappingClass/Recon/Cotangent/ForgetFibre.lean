/-
Cocycles near the fibres of forgetting a point.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermDimension
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GroupCover
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Bubbles
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Proper
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Smooth
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Surface

/-!
# The fibres of forgetting a point

Off finitely many points the fibre over a curve is the quotient of an open surface by the finite
group of automorphisms, and over a smooth curve the whole fibre is the quotient of the surface.
So near every fibre the cocycles of degree at least three are null, and near the fibre over a
smooth curve those of degree two form at most a line, up to null ones.

## Main results

* `StableMappingClass.Recon.isNullNear_forget_preimage`: degree three and more.
* `StableMappingClass.Recon.exists_isNullNear_sub_smul`: degree two over smooth curves.
-/

open AlgebraicTopology Set Function Filter Metric Topology StableMappingClass.Moduli
open scoped Manifold

universe u v

noncomputable section

namespace StableMappingClass.Recon

/-- A point has dimension less than one. -/
theorem hasDimLT_singleton {X : Type*} [TopologicalSpace X] (s : X) : HasDimLT {s} 1 :=
  fun x hx U _ hxU => ⟨{s}, isCompact_singleton,
    subset_inter Subset.rfl (singleton_subset_iff.2 ((mem_singleton_iff.1 hx) ▸ hxU)),
    self_mem_nhdsWithin, by
      show {s} ∩ closure ({s} \ {s}) = ∅
      rw [sdiff_self, closure_empty, inter_empty]⟩

/-- Local contractibility is carried by homeomorphisms. -/
theorem IsLocallyContractibleAt.of_homeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} (hx : IsLocallyContractibleAt (e x)) :
    IsLocallyContractibleAt x := by
  intro N hN hxN
  obtain ⟨N', hN', hxN', hN'N, H, p, hH, h0, h1⟩ :=
    hx (e.symm ⁻¹' N) (hN.preimage e.symm.continuous) (by simpa using hxN)
  let j : C((e ⁻¹' N' : Set X), N') :=
    ⟨fun y => ⟨e y.1, y.2⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨e ⁻¹' N', hN'.preimage e.continuous, hxN', fun y hy => by simpa using hN'N hy,
    ⟨fun a => e.symm (H (a.1, j a.2)), by fun_prop⟩, e.symm p, fun a => hH _,
    fun y => by simp [h0, j], fun y => by simp [h1]⟩

variable {g n : ℕ}

/-- Automorphisms are homeomorphisms. -/
instance (C : StableNodalCurve g n) : ContinuousConstSMul (automorphisms C) C.carrier :=
  ⟨fun σ => by
    obtain ⟨e, -, he⟩ := σ.2
    show Continuous ⇑σ.1
    rw [← he]
    exact e.mdifferentiable_toFun.continuous⟩

/-- The automorphisms act on the free points. -/
instance (C : StableNodalCurve g n) : MulAction (automorphisms C) (FreePoint C) where
  smul σ x := ⟨σ.1 x.1, fun h => x.2 ((free_of_mem_automorphisms σ.2).1 h)⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

instance (C : StableNodalCurve g n) : ContinuousConstSMul (automorphisms C) (FreePoint C) :=
  ⟨fun σ => ((continuous_const_smul σ).comp continuous_subtype_val).subtype_mk _⟩

/-- The points of the free part of a curve have no local cohomology. -/
theorem isAcyclicAt_freePoint {C : StableNodalCurve g n} (y : FreePoint C) : IsAcyclicAt y := by
  obtain ⟨chart, hA⟩ := exists_isOrbifoldAtlas_of_homeomorph (Homeomorph.refl C.carrier)
  have hy : IsLocallyContractibleAt (y : C.carrier) :=
    hA.apply_zero y.1 ▸ isLocallyContractibleAt_center (chart y.1)
  exact (IsLocallyContractibleAt.subtype
    ((((finite_range C.mark).union (finite_branchSet C)).isClosed).isOpen_compl)
    (x := y) hy).isAcyclicAt

/-- Two coordinates of a complex number. -/
private def reIm (v : ℂ) : Fin 2 → ℝ := ![v.re, v.im]

variable {X : Type 1} [TopologicalSpace X] (e : X ≃ₜ StableNodalCurve.Moduli g (n + 1))

/-- **Degree three and more are null near each fibre.** -/
theorem isNullNear_forgetClass_preimage (h : 2 < 2 * g + n) (C : StableNodalCurve g n) {j : ℕ}
    (hj : 3 ≤ j) {w : singularCochain X ℂ j}
    (hw : IsClosedNear {x | forgetClass h (e x) = .mk C} w) :
    IsNullNear {x | forgetClass h (e x) = .mk C} w := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h' : 2 < 2 * g + (n + 1) := by omega
  have := StableMappingClass.Moduli.t2Space g (n + 1)
  have := e.isEmbedding.t2Space
  have := compactSpace_moduli g (n + 1)
  have := e.symm.compactSpace
  have := StableMappingClass.Moduli.t2Space g n
  have hcharts : ∀ x : StableNodalCurve.Moduli g (n + 1),
      ∃ c : OrbifoldChart (3 * g + (n + 1) - 3) _, c.toFun 0 = x := fun x => by
    obtain ⟨D, rfl⟩ := exists_mk_eq x
    obtain ⟨c, hc, -⟩ := exists_orbifoldChart h' D
    exact ⟨c, hc⟩
  have := OrbifoldChart.firstCountableTopology hcharts
  have hX : ∀ x : X, IsAcyclicAt x := fun x => by
    obtain ⟨c, hc⟩ := hcharts (e x)
    exact ((hc ▸ isLocallyContractibleAt_center c :
      IsLocallyContractibleAt (e x)).of_homeomorph e).isAcyclicAt
  have := finite_automorphisms h C
  have := Fintype.ofFinite (automorphisms C)
  set F : Set X := {x | forgetClass h (e x) = .mk C}
  have hFc : IsClosed F :=
    isClosed_singleton.preimage ((continuous_forgetClass_moduli h).comp e.continuous)
  let π : C(FreePoint C, X) :=
    ⟨e.symm ∘ freeClass C, e.symm.continuous.comp (continuous_freeClass C)⟩
  have hπ : ∀ y, e (π y) = freeClass C y := fun y => e.apply_symm_apply _
  have hrange : range π ⊆ F := by
    rintro _ ⟨y, rfl⟩
    show forgetClass h (e (π y)) = .mk C
    rw [hπ, forgetClass_freeClass]
  have hπA : ∀ (σ : automorphisms C) y, π (σ • y) = π y := fun σ y =>
    congrArg e.symm (freeClass_eq_iff.2 ⟨σ.1, σ.2, rfl⟩).symm
  have hfib : ∀ y y', π y = π y' → ∃ σ : automorphisms C, σ • y = y' := fun y y' hy => by
    obtain ⟨σ, hσ, he⟩ := freeClass_eq_iff.1 (e.symm.injective hy)
    exact ⟨⟨σ, hσ⟩, Subtype.ext he⟩
  have hproper : ∀ x ∈ range π, ∀ U : Set (FreePoint C), IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U := by
    rintro _ ⟨y, rfl⟩ U hU hsub
    obtain ⟨N, hN, hyN, hNU⟩ := exists_preimage_subset hU (x := y)
      fun y' hy' => hsub (congrArg e.symm hy')
    refine ⟨e ⁻¹' N, hN.preimage e.continuous, by rwa [mem_preimage, hπ], fun y' hy' => hNU ?_⟩
    rwa [mem_preimage, mem_preimage, hπ] at hy'
  obtain ⟨N, hN, hFN, hwN⟩ := hw
  -- near the finitely many other points
  set S : Set X := F \ range π
  have hS : S.Finite := by
    refine ((finite_contracted h C).preimage e.injective.injOn).subset ?_
    rintro x ⟨hx, hxr⟩
    exact ⟨hx, fun ⟨y, hy⟩ => hxr ⟨y, by rw [← e.symm_apply_apply x, ← hy]; rfl⟩⟩
  obtain ⟨NS, hNS, hSNS, -, hkS⟩ := isExactNear_biUnion 1 (hS.toFinset.image fun s => {s})
    (fun T hT => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hT
      exact ⟨isCompact_singleton, hasDimLT_singleton s⟩)
    (fun T _ x _ => hX x) S hS.isCompact
    (fun x hx => mem_iUnion₂.2 ⟨{x}, Finset.mem_image.2 ⟨x, hS.mem_toFinset.2 hx, rfl⟩, rfl⟩)
    (k + 1) (by omega) N hN (fun x hx => hFN hx.1) w hwN
  -- discs covering the preimage of the rest
  set L₀ := π ⁻¹' (F \ NS)
  have hL₀ : IsCompact L₀ := by
    have hsub : F \ NS ⊆ range π := fun x hx =>
      by_contra fun hr => hx.2 (hSNS ⟨hx.1, hr⟩)
    have hc := (hFc.sdiff hNS).isCompact.image e.continuous
    have := isCompact_preimage_freeClass (C := C) hc (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hsub hx
      exact ⟨y, (hπ y).symm⟩)
    refine (congrArg IsCompact (Set.ext fun y => ?_)).mp this
    show freeClass C y ∈ e '' (F \ NS) ↔ π y ∈ F \ NS
    rw [← hπ, e.injective.mem_set_image]
  have hspec : (range C.mark ∪ C.branchSet).Finite :=
    (finite_range C.mark).union (finite_branchSet C)
  have := hspec.to_subtype
  choose z hz using fun y : FreePoint C => exists_isCoordinateSystem
    (p := fun o : Option (range C.mark ∪ C.branchSet : Set C.carrier) => o.elim y.1 Subtype.val)
    (by
      rintro (_ | a) (_ | b) hab
      exacts [rfl, absurd b.2 (fun hb => y.2 (by rw [show y.1 = b.1 from hab]; exact hb)),
        absurd a.2 (fun ha => y.2 (by rw [← show a.1 = y.1 from hab]; exact ha)),
        congrArg some (Subtype.ext hab)])
  let c : FreePoint C → OpenPartialHomeomorph C.carrier ℂ := fun y => z y none
  have hT : ∀ y, closedBall (0 : ℂ) (1 / 2) ⊆ (c y).target := fun y =>
    (closedBall_subset_closedBall (by norm_num)).trans ((hz y).1 none).2.2.2
  have hfree : ∀ y, ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
      (c y).symm v ∉ range C.mark ∪ C.branchSet := fun y v hv hbad =>
    disjoint_left.1 ((hz y).2 (Option.some_ne_none ⟨_, hbad⟩).symm)
      (mem_image_of_mem _ (closedBall_subset_closedBall (by norm_num) hv))
      ⟨0, mem_closedBall_self zero_le_one, by
        rw [← ((hz y).1 (some ⟨_, hbad⟩)).2.2.1,
          (z y _).left_inv ((hz y).1 _).2.1]
        rfl⟩
  let disc : FreePoint C → Set (FreePoint C) := fun y =>
    Subtype.val ⁻¹' ((c y).symm '' closedBall 0 (1 / 2))
  let odisc : FreePoint C → Set (FreePoint C) := fun y =>
    Subtype.val ⁻¹' ((c y).symm '' ball 0 (1 / 2))
  have hdisc : ∀ y, IsCompact (disc y) := fun y => by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨_, hfree y v hv⟩, rfl⟩)]
    exact (isCompact_closedBall _ _).image_of_continuousOn ((c y).symm.continuousOn.mono (hT y))
  have hodisc : ∀ y, IsOpen (odisc y) := fun y => ((c y).symm.isOpen_image_of_subset_source
    isOpen_ball (ball_subset_closedBall.trans (hT y))).preimage continuous_subtype_val
  have hmem : ∀ y, y ∈ odisc y := fun y => ⟨0, mem_ball_self (by norm_num), by
    rw [← ((hz y).1 none).2.2.1]
    exact (c y).left_inv ((hz y).1 none).2.1⟩
  obtain ⟨t, ht⟩ := hL₀.elim_finite_subcover odisc hodisc
    fun y _ => mem_iUnion.2 ⟨y, hmem y⟩
  let I := automorphisms C × t
  let big : I → Set (FreePoint C) := fun i => (fun y => i.1 • y) ⁻¹' disc i.2.1
  let small : I → Set (FreePoint C) := fun i => (fun y => i.1 • y) ⁻¹' odisc i.2.1
  set L := ⋃ i, big i with hLdef
  set O := ⋃ i, small i with hOdef
  have hOo : IsOpen O := isOpen_iUnion fun i => (hodisc _).preimage (continuous_const_smul i.1)
  have hbig : ∀ i, IsCompact (big i) := fun i => by
    rw [show big i = (fun y => i.1⁻¹ • y) '' disc i.2.1 from Set.ext fun y =>
      ⟨fun hy => ⟨i.1 • y, hy, inv_smul_smul _ _⟩,
        fun ⟨u, hu, hy⟩ => show i.1 • y ∈ disc i.2.1 by rw [← hy]; simpa using hu⟩]
    exact (hdisc _).image (continuous_const_smul _)
  have hOL : O ⊆ L := iUnion_mono fun i y hy => image_mono ball_subset_closedBall hy
  have hsat : ∀ (W : FreePoint C → Set (FreePoint C)) (σ : automorphisms C) y,
      y ∈ ⋃ i : I, (fun u => i.1 • u) ⁻¹' W i.2.1 →
        σ • y ∈ ⋃ i : I, (fun u => i.1 • u) ⁻¹' W i.2.1 := fun W σ y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨(i.1 * σ⁻¹, i.2), ?_⟩
    show (i.1 * σ⁻¹) • σ • y ∈ W i.2.1
    rwa [smul_smul, inv_mul_cancel_right]
  have hpre : ∀ (W : FreePoint C → Set (FreePoint C)) y,
      π y ∈ π '' (⋃ i : I, (fun u => i.1 • u) ⁻¹' W i.2.1) →
        y ∈ ⋃ i : I, (fun u => i.1 • u) ⁻¹' W i.2.1 := by
    rintro W y ⟨y', hy', he⟩
    obtain ⟨σ, rfl⟩ := hfib y' y he
    exact hsat W σ y' hy'
  set K := π '' L
  have hKc : IsCompact K := (isCompact_iUnion hbig).image π.continuous
  set B := F \ π '' O with hBdef
  have hBc : IsCompact B := by
    refine IsClosed.isCompact ?_
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxF : x ∈ F
    · obtain ⟨y, hy, rfl⟩ : x ∈ π '' O := by_contra fun hxO => hx ⟨hxF, hxO⟩
      obtain ⟨W, hW, hyW, hWO⟩ := hproper (π y) (mem_range_self y) O hOo
        fun y' hy' => hpre odisc y' ((mem_singleton_iff.1 hy') ▸ mem_image_of_mem _ hy)
      refine ⟨W ∩ Sᶜ, fun x' hx' hxB => ?_, hW.inter hS.isClosed.isOpen_compl,
        hyW, fun hyS => hyS.2 (mem_range_self y)⟩
      obtain ⟨y', rfl⟩ : x' ∈ range π := by_contra fun hr => hx'.2 ⟨hxB.1, hr⟩
      exact hxB.2 ⟨y', hWO hx'.1, rfl⟩
    · exact ⟨Fᶜ, fun x' hx' hxB => hx' hxB.1, hFc.isOpen_compl, hxF⟩
  have hBNS : B ⊆ NS := fun x hx => by_contra fun hxN => by
    obtain ⟨y, rfl⟩ : x ∈ range π := by_contra fun hr => hxN (hSNS ⟨hx.1, hr⟩)
    obtain ⟨y₀, hy₀t, hy⟩ := mem_iUnion₂.1 (ht (show y ∈ L₀ from ⟨hx.1, hxN⟩))
    refine hx.2 ⟨y, mem_iUnion.2 ⟨(1, ⟨y₀, hy₀t⟩), ?_⟩, rfl⟩
    show (1 : automorphisms C) • y ∈ odisc y₀
    rwa [one_smul]
  have hKr : K ⊆ range π := image_subset_range _ _
  have hcoord : ∀ (i : I) y, y ∈ big i →
      (i.1 • y : FreePoint C).1 ∈ (c i.2.1).source ∧
        ‖c i.2.1 (i.1 • y : FreePoint C).1‖ ≤ 1 / 2 := by
    rintro i y ⟨v, hv, hvy⟩
    rw [← hvy, (c i.2.1).right_inv (hT _ hv)]
    exact ⟨(c i.2.1).map_target (hT _ hv), mem_closedBall_zero_iff.1 hv⟩
  have hcont : ∀ i : I, ContinuousOn (fun y : FreePoint C => c i.2.1 (i.1 • y : FreePoint C).1)
      (big i) := fun i =>
    (c i.2.1).continuousOn.comp
      (continuous_subtype_val.comp (continuous_const_smul i.1)).continuousOn
      fun y hy => (hcoord i y hy).1
  have hinj : ∀ (i : I), InjOn (fun y : FreePoint C => c i.2.1 (i.1 • y : FreePoint C).1)
      (big i) := fun i y hy y' hy' he =>
    MulAction.injective i.1 (Subtype.ext
      ((c i.2.1).injOn (hcoord i y hy).1 (hcoord i y' hy').1 he))
  -- degree `k + 1` near the discs, degree `k` near their boundaries
  have hL2 : IsExactNear L (k + 1) :=
    isExactNear_biUnion 3 (Finset.univ.image big) (fun T hT => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨hbig i, hasDimLT_of_finite_fibres (f := fun y => reIm (c i.2.1
        (i.1 • y : FreePoint C).1)) 2 Unit (hbig i) ?_ (fun v => ?_) (fun _ => 0)
        (fun _ => LinearMap.id) fun y _ => ⟨(), _, (zero_add _).symm⟩⟩
      · exact (continuous_pi fun l => by
          fin_cases l <;> simp [reIm] <;> fun_prop :
            Continuous reIm).comp_continuousOn (hcont i)
      · refine Subsingleton.finite fun y hy y' hy' => hinj i hy.1 hy'.1 ?_
        have he := hy.2.trans hy'.2.symm
        exact Complex.ext (congrFun he 0) (congrFun he 1))
      (fun T _ y _ => isAcyclicAt_freePoint y) L (isCompact_iUnion hbig)
      (fun y hy => let ⟨i, hi⟩ := mem_iUnion.1 hy
        mem_iUnion₂.2 ⟨big i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩)
      (k + 1) (by omega)
  have hcirc : IsExactNear (π ⁻¹' (K ∩ B)) k := by
    let circ : I → Set (FreePoint C) := fun i => big i \ small i
    have hci : ∀ i, IsCompact (circ i) := fun i => (hbig i).diff
      ((hodisc _).preimage (continuous_const_smul i.1))
    refine isExactNear_biUnion 2 (Finset.univ.image circ) (fun T hT => ?_)
      (fun T _ y _ => isAcyclicAt_freePoint y) _ ?_ ?_ k (by omega)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨hci i, hasDimLT_of_finite_fibres (f := fun y (_ : Fin 1) =>
        (c i.2.1 (i.1 • y : FreePoint C).1).re) 1 Unit (hci i) ?_ (fun v => ?_) (fun _ => 0)
        (fun _ => LinearMap.id) fun y _ => ⟨(), _, (zero_add _).symm⟩⟩
      · exact (continuous_pi fun _ => Complex.continuous_re).comp_continuousOn
          ((hcont i).mono sdiff_subset)
      · set r := Real.sqrt (1 / 4 - v 0 ^ 2)
        have hfin : ({⟨v 0, r⟩, ⟨v 0, -r⟩} : Set ℂ).Finite := toFinite _
        refine Set.Finite.of_finite_image (f := fun y : FreePoint C =>
          c i.2.1 (i.1 • y : FreePoint C).1) (hfin.subset ?_)
          ((hinj i).mono fun y hy => hy.1.1)
        rintro _ ⟨y, ⟨⟨hy, hys⟩, hyv⟩, rfl⟩
        set u := c i.2.1 (i.1 • y : FreePoint C).1 with hu
        have hre : u.re = v 0 := congrFun hyv 0
        have hnorm : ‖u‖ = 1 / 2 := le_antisymm (hcoord i y hy).2 (not_lt.1 fun hlt =>
          hys ⟨u, mem_ball_zero_iff.2 hlt, (c i.2.1).left_inv (hcoord i y hy).1⟩)
        have him : u.im ^ 2 = 1 / 4 - v 0 ^ 2 := by
          have h1 := Complex.sq_norm u
          rw [hnorm, Complex.normSq_apply, hre] at h1
          nlinarith
        have hr2 : r ^ 2 = u.im ^ 2 := by rw [him, Real.sq_sqrt (by rw [← him]; positivity)]
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr2.symm with hi | hi
        · exact Or.inl (Complex.ext hre hi)
        · exact Or.inr (Complex.ext hre hi)
    · refine (isCompact_iUnion hbig).of_isClosed_subset
        ((hKc.inter hBc).isClosed.preimage π.continuous) fun y hy => hpre disc y hy.1
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hpre disc y hy.1)
      refine mem_iUnion₂.2 ⟨circ i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi,
        fun hsm => hy.2.2 ⟨y, mem_iUnion.2 ⟨i, hsm⟩, rfl⟩⟩
  -- down to the fibre
  have hdown : ∀ {K' : Set X} {m : ℕ} (u : singularCochain X ℂ m), IsCompact K' →
      K' ⊆ range π → IsExactNear (π ⁻¹' K') m → IsClosedNear K' u → IsNullNear K' u := by
    intro K' m u hK' hK'r hex hu
    refine isNullNear_of_pullback_of_proper hπA hfib hproper (fun x _ => hX x)
      (fun y => isAcyclicAt_freePoint y) hK' hK'r hu ?_
    obtain ⟨M, hM, hKM, hu⟩ := hu
    obtain ⟨M', h1, h2, -, h4⟩ := hex (π ⁻¹' M) (hM.preimage π.continuous) (preimage_mono hKM)
      (singularCochainTransport ℂ π m u) (isRelCocycleOn_univ_iff.2 (by
        rw [← singularCochainTransport_singularCoboundary]
        exact isVanishingOn_transport π hu.2))
    exact ⟨M', h1, h2, h4⟩
  have hKB : IsExactNear (K ∩ B) k := fun M hM hsub u hu => by
    obtain ⟨M', h1, h2, h3⟩ := hdown u (hKc.inter hBc) (inter_subset_left.trans hKr) hcirc
      ⟨M, hM, hsub, hu⟩
    exact ⟨M' ∩ M, h1.inter hM, subset_inter h2 hsub, inter_subset_right,
      h3.mono inter_subset_left⟩
  have hLK : IsExactNear (π ⁻¹' K) (k + 1) := by
    rwa [show π ⁻¹' K = L from Subset.antisymm (fun y hy => hpre disc y hy)
      (subset_preimage_image π L)]
  obtain ⟨NK, hNK, hKNK, hkK⟩ := hdown w hKc hKr hLK
    ⟨N, hN, (hKr.trans hrange).trans hFN, hwN⟩
  obtain ⟨M, hM, hsub, -, hk⟩ := killsRelCycles_union_of_isExactNear hKc hBc hKB hwN
    ⟨NK ∩ N, hNK.inter hN, subset_inter hKNK ((hKr.trans hrange).trans hFN), inter_subset_right,
      hkK.mono inter_subset_left⟩
    ⟨NS ∩ N, hNS.inter hN, subset_inter hBNS (sdiff_subset.trans hFN), inter_subset_right,
      hkS.mono inter_subset_left⟩
  refine ⟨M, hM, fun x hx => hsub ?_, hk⟩
  by_cases hxO : x ∈ π '' O
  · exact Or.inl (image_mono hOL hxO)
  · exact Or.inr ⟨hx, hxO⟩

/-- **Degree two over a smooth curve**: near the fibre the cocycles form at most a line, up to
null ones. -/
theorem exists_isNullNear_sub_smul_forgetClass (h : 2 < 2 * g + n) (C : StableNodalCurve g n)
    (hC : C.nodes = 0) {w u : singularCochain X ℂ 2}
    (hw : IsClosedNear {x | forgetClass h (e x) = .mk C} w)
    (hu : IsClosedNear {x | forgetClass h (e x) = .mk C} u)
    (hne : ¬IsNullNear {x | forgetClass h (e x) = .mk C} u) :
    ∃ r : ℂ, IsNullNear {x | forgetClass h (e x) = .mk C} (w - r • u) := by
  classical
  have h' : 2 < 2 * g + (n + 1) := by omega
  have := StableMappingClass.Moduli.t2Space g (n + 1)
  have := e.isEmbedding.t2Space
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have hX : ∀ x : X, IsAcyclicAt x := fun x => by
    obtain ⟨D, hD⟩ := exists_mk_eq (e x)
    obtain ⟨c, hc, -⟩ := exists_orbifoldChart h' D
    exact (((hc.trans hD) ▸ isLocallyContractibleAt_center c :
      IsLocallyContractibleAt (e x)).of_homeomorph e).isAcyclicAt
  have := finite_automorphisms h C
  have := Fintype.ofFinite (automorphisms C)
  obtain ⟨π₀, hrange, hiff, -⟩ := exists_fibreMap h C hC
  set F : Set X := {x | forgetClass h (e x) = .mk C}
  let π : C(C.carrier, X) := ⟨e.symm ∘ π₀, e.symm.continuous.comp π₀.continuous⟩
  have hπF : range π = F := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      show forgetClass h (e (e.symm (π₀ y))) = .mk C
      rw [e.apply_symm_apply]
      exact hrange.subset (mem_range_self y)
    · obtain ⟨y, hy⟩ := hrange.superset (show e x ∈ _ from hx)
      exact ⟨y, by rw [← e.symm_apply_apply x, ← hy]; rfl⟩
  have hFc : IsCompact F := hπF ▸ isCompact_range π.continuous
  have hdown : ∀ v : singularCochain X ℂ 2, IsClosedNear F v →
      KillsRelCycles univ univ (singularCochainTransport ℂ π 2 v) → IsNullNear F v := by
    intro v hv hk
    refine isNullNear_of_pullback_of_proper (A := automorphisms C) (π := π)
      (fun σ y => congrArg e.symm ((hiff _ _).2 ⟨σ.1, σ.2, rfl⟩).symm)
      (fun y y' hy => let ⟨σ, hσ, he⟩ := (hiff y y').1 (e.symm.injective hy); ⟨⟨σ, hσ⟩, he⟩)
      (fun x _ U hU hsub => ?_) (fun x _ => hX x) (fun y => isAcyclicAt_surface C.carrier y) hFc
      hπF.ge hv ⟨univ, isOpen_univ, subset_univ _, hk⟩
    exact ⟨(π '' Uᶜ)ᶜ, (hU.isClosed_compl.isCompact.image π.continuous).isClosed.isOpen_compl,
      fun ⟨y, hy, he⟩ => hy (hsub he), fun y hy => by_contra fun hyU => hy ⟨y, hyU, rfl⟩⟩
  have hclosed : ∀ v : singularCochain X ℂ 2, IsClosedNear F v →
      IsRelCocycleOn univ univ (singularCochainTransport ℂ π 2 v) := fun v ⟨_, _, hFM, hv⟩ =>
    isRelCocycleOn_univ_iff.2 (by
      rw [← singularCochainTransport_singularCoboundary]
      exact (isVanishingOn_transport π hv.2).mono fun y _ => hFM (hπF.subset (mem_range_self y)))
  obtain ⟨r, hr⟩ := exists_killsRelCycles_sub_smul C.carrier (hclosed w hw) (hclosed u hu)
    fun hk => hne (hdown u hu hk)
  refine ⟨r, hdown _ ?_ (by rwa [map_sub, map_smul])⟩
  obtain ⟨M, hM, hFM, hwM⟩ := hw
  obtain ⟨M', hM', hFM', huM⟩ := hu
  refine ⟨M ∩ M', hM.inter hM', subset_inter hFM hFM', isRelCocycleOn_univ_iff.2 ?_⟩
  rw [map_sub, map_smul]
  exact (hwM.2.mono inter_subset_left).sub ((huM.2.mono inter_subset_right).smul r)

variable {M : ModuliIntersectionData.{1}}

/-- **Near every fibre of forgetting degree three and more is null.** -/
theorem isNullNear_forget_preimage (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (y : M.space g n) {j : ℕ} (hj : 3 ≤ j) {w : singularCochain (M.space g (n + 1)) ℂ j}
    (hw : IsClosedNear (M.forget h ⁻¹' {y}) w) : IsNullNear (M.forget h ⁻¹' {y}) w := by
  obtain ⟨e, -, -, -, hf, -⟩ := exists_moduliHomeomorph hM
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n y)
  have hset : M.forget h ⁻¹' {y} = {x | forgetClass h (e g (n + 1) x) = .mk C} :=
    Set.ext fun x => by
      rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ← hf, hC, (e g n).injective.eq_iff]
  rw [hset] at hw ⊢
  exact isNullNear_forgetClass_preimage (e g (n + 1)) h C hj hw

/-- **Near the fibre over a smooth curve degree two is at most a line.** -/
theorem exists_isNullNear_sub_smul (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    {y : M.space g n} (hy : y ∉ M.toModularGluingData.boundary g n)
    {w u : singularCochain (M.space g (n + 1)) ℂ 2}
    (hw : IsClosedNear (M.forget h ⁻¹' {y}) w) (hu : IsClosedNear (M.forget h ⁻¹' {y}) u)
    (hne : ¬IsNullNear (M.forget h ⁻¹' {y}) u) :
    ∃ r : ℂ, IsNullNear (M.forget h ⁻¹' {y}) (w - r • u) := by
  obtain ⟨e, hrel, hsep, hnonsep, -, hforget, -⟩ := hM
  have hf : ∀ x, e g n (M.forget h x) = forgetClass h (e g (n + 1) x) := fun x => by
    obtain ⟨D, hD⟩ := exists_mk_eq (e g (n + 1) x)
    obtain ⟨A, hA⟩ := exists_isStabilisation h D
    rw [← hD, forgetClass_eq h hA, ← hforget g n h D A hA, hD, Homeomorph.symm_apply_apply]
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n y)
  have hC0 : C.nodes = 0 := by_contra fun h0 => hy (by
    rw [← (e g n).symm_apply_apply y, ← hC]
    exact mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C h0)
  have hset : M.forget h ⁻¹' {y} = {x | forgetClass h (e g (n + 1) x) = .mk C} :=
    Set.ext fun x => by
      rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ← hf, hC, (e g n).injective.eq_iff]
  rw [hset] at hw hu hne ⊢
  exact exists_isNullNear_sub_smul_forgetClass (e g (n + 1)) h C hC0 hw hu hne

end StableMappingClass.Recon
