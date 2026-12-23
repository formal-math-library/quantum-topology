/-
The point push along a curve changes the class of a curve crossing it once by the class round
the puncture.
-/
import Canon.Lemmas.QuantisationTheory.ModuliPush.Loop
import Canon.Lemmas.QuantisationTheory.ModuliPush.Meridian
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Lemmas.Surface.PointPush.Relation
import Canon.Surface.ExtensionAut
import Canon.Surface.CrossOnce
import Canon.Surface.Curve

/-!
# A point push across a curve

Let the simple closed curves `a` and `b` of a closed oriented surface cross once at a point.  A
point `p` of `b` next to the crossing is dragged across `a` and then back along `b`, which meets
`a` no more.  The resulting mapping class becomes trivial on forgetting `p`, and it sends the loop
of `a` passed on the other side of `p` to the loop of `a`.  The two loops differ by the loop round
`p`, which is central in the extended surface group, and which with `J` generates the same cyclic
subgroup.

## Main results

* `QuantisationTheory.ModuliPush.exists_forgetsTo_one_isConj`.
-/

open Set Metric Topology FlatConnection Surface Surface.PunctureMarking
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantisationTheory.ModuliPush

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : ClosedOriented S g)

/-- Every automorphism induced by the class of a diffeomorphism sends the element of a loop to a
conjugate of the element of the image loop, carried back to the base point by any path. -/
theorem isConj_apply_of_induces {p : S} {q : ({p}ᶜ : Set S)}
    (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (f : diffeoGroup Sg.orientation ({p} : Set S)) (γ : Path (puncturedHomeo f q) q)
    {α : SurfaceGroupExtension.centreAut g}
    (hα : Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α)
    (w : FundamentalGroup.Concat ({p}ᶜ : Set S) q) :
    IsConj ((α : MulAut (SurfaceGroupExtension g)) (μ (QuotientGroup.mk w)))
      (μ (QuotientGroup.mk ((puncturedHomeo f).mulAutFundamentalGroup γ w))) := by
  obtain ⟨b, hb⟩ := QuotientGroup.eq.1 ((diffeoExtensionClass_eq Sg μ f γ).symm.trans hα)
  set A := MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ) with hA
  have e : (α : MulAut (SurfaceGroupExtension g)) (μ (QuotientGroup.mk w)) =
      A (b * μ (QuotientGroup.mk w) * b⁻¹) := by
    rw [← MulAut.conj_apply, hb, ← MulAut.mul_apply, mul_inv_cancel_left]
  have e' : A (μ (QuotientGroup.mk w)) =
      μ (QuotientGroup.mk ((puncturedHomeo f).mulAutFundamentalGroup γ w)) := by
    simp only [hA, MulAut.congr]
    exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
  rw [e, map_mul, map_mul, map_inv, e', isConj_comm]
  exact isConj_iff.2 ⟨A b, rfl⟩

/-- A point push becomes the trivial class when the marked point is forgotten. -/
theorem forgetsTo_one_of_isPointPush {p : S} {γ : FundamentalGroup S p}
    {φ : Mod Sg.orientation ({p} : Set S)} (h : Mod.IsPointPush Sg.orientation p γ φ) :
    ∃ (f : diffeoGroup Sg.orientation ({p} : Set S))
      (f₀ : diffeoGroup Sg.orientation (∅ : Set S)), (f₀ : S ≃ₜ S) = f ∧
        (QuotientGroup.mk f : Mod Sg.orientation ({p} : Set S)) = φ ∧
          (QuotientGroup.mk f₀ : Mod Sg.orientation (∅ : Set S)) = 1 := by
  obtain ⟨F, hF, hFs, hF0, h1, -, -, rfl, -⟩ := h
  refine ⟨⟨F 1, h1⟩, ⟨F 1, hF 1⟩, rfl, rfl, (QuotientGroup.eq_one_iff _).2 ?_⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun x : ℝ × S => (1 - x.1, x.2)) :=
    ((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun t => F (1 - t), fun t => hF _, hFs.comp hs, ?_, ?_⟩
  · show F (1 - 0) = F 1
    rw [sub_zero]
  · show F (1 - 1) = 1
    rw [sub_self, hF0]

include Sg in
/-- Two isotopies with homotopic tracks at `p` end in maps that are homotopic through maps fixing
`p`. -/
theorem exists_homotopy_fixing [T2Space S] {p : S} {F G : I → S ≃ₜ S}
    (hF : Continuous fun x : I × S => F x.1 x.2) (hF0 : F 0 = 1)
    (hG : Continuous fun x : I × S => G x.1 x.2) (hG0 : G 0 = 1)
    {u v : Path p p} (hu : ∀ t, u t = F t p) (hv : ∀ t, v t = G t p) (h : u.Homotopic v) :
    ∃ K : C(I × S, S), (∀ x, K (0, x) = F 1 x) ∧ (∀ x, K (1, x) = G 1 x) ∧
      ∀ t x, x ≠ p → K (t, x) ≠ p := by
  have hI := isotopicThrough_fixing_of_homotopic_tracks (o := Sg.orientation)
    (le_top : diffeoGroup Sg.orientation ∅ ≤ (⊤ : Subgroup (S ≃ₜ S)))
    (fun f _ y _ => BoundarylessManifold.isInteriorPoint)
    BoundarylessManifold.isInteriorPoint hF (fun _ => trivial) hF0 hG (fun _ => trivial) hG0 hu hv h
  obtain ⟨K, h0, h1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hI
  refine ⟨K, h0, h1, fun t x hx e => ?_⟩
  obtain ⟨k, hk, hkK⟩ := hK t
  rw [← hkK] at e
  exact hx (k.injective (e.trans (Homeomorph.mem_inf_fixing_singleton.1 hk).2.symm))

/-- Carrying a loop along a constant path changes only the name of its base point. -/
theorem concatMk_refl_trans {M : Type*} [TopologicalSpace M] {x y : M} (h : y = x)
    (l : Path y y) :
    FundamentalGroup.Concat.mk (((Path.refl x).cast h rfl).symm.trans
      (l.trans ((Path.refl x).cast h rfl))) =
      FundamentalGroup.Concat.mk (l.cast h.symm h.symm) := by
  subst h
  refine Homeomorph.concatMk_eq_concatMk ?_
  simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.refl_symm, Path.Homotopic.Quotient.refl_trans]

/-- A point push near a crossing of two simple closed curves, forgetting to the trivial class,
sends some element multiplied by a generator of the cyclic group of `J` to a conjugate of that
element, in every marking over the surface group. -/
theorem exists_forgetsTo_one_isConj {a b : Set S} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (hab : CrossOnce a b) :
    ∃ (p : S) (q : ({p}ᶜ : Set S)) (φ : Mod Sg.orientation ({p} : Set S)),
      (∃ (f : diffeoGroup Sg.orientation ({p} : Set S))
        (f₀ : diffeoGroup Sg.orientation (∅ : Set S)), (f₀ : S ≃ₜ S) = f ∧
          (QuotientGroup.mk f : Mod Sg.orientation ({p} : Set S)) = φ ∧
            (QuotientGroup.mk f₀ : Mod Sg.orientation (∅ : Set S)) = 1) ∧
        ∀ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
          (m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}),
          LiesOver μ m → ∃ (X Z : SurfaceGroupExtension g) (i j : ℤ),
            Z = SurfaceGroupExtension.centre g ^ j ∧ Z ^ i = SurfaceGroupExtension.centre g ∧
              ∀ α, Mod.InducesExtensionAut Sg μ φ α →
                IsConj ((α : MulAut (SurfaceGroupExtension g)) (Z * X)) X := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  obtain ⟨φ₀, hφ₀, hcross, hha, hhb⟩ := hab
  obtain ⟨ea, hea, rfl⟩ := ha
  obtain ⟨eb, heb, rfl⟩ := hb
  have hin : ∀ u : ℝ, φ₀ (u, 0) ∈ range ea := fun u => (Set.ext_iff.1 hha (u, 0)).2 rfl
  have hin' : ∀ u : ℝ, φ₀ (0, u) ∈ range eb := fun u => (Set.ext_iff.1 hhb (0, u)).2 rfl
  have hne : ∀ v : ℝ × ℝ, v ≠ 0 → φ₀ v ≠ φ₀ (0, 0) := fun v hv h => hv (hφ₀.injective h)
  -- the part of `a` outside a small square about the crossing
  have hJa := (isPathConnected_range_diff hea (hin 0)).joinedIn (φ₀ (1, 0))
    ⟨hin 1, hne _ (by simp)⟩ (φ₀ (-1, 0)) ⟨hin (-1), hne _ (by simp)⟩
  obtain ⟨rest, hrest⟩ := hJa
  have hK : IsClosed (range rest) := (isCompact_range rest.continuous).isClosed
  have h00 : (0 : ℝ × ℝ) ∈ φ₀ ⁻¹' (range rest)ᶜ := fun ⟨t, ht⟩ => (hrest t).2 ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hφ₀.continuous) 0 h00
  set δ : ℝ := min ε 1 / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set L : ℝ := 1 / δ with hLdef
  have hL : 4 ≤ L := by rw [hLdef, le_div_iff₀ hδ0]; linarith
  have hδL : δ * L = 1 := by rw [hLdef]; field_simp
  let ψ : ℝ × ℝ → S := fun v => φ₀ (δ * v.1, δ * v.2)
  have hψ : IsOpenEmbedding ψ := by
    have e : ψ = φ₀ ∘ Homeomorph.smul (Units.mk0 δ hδ0.ne') := funext fun v => rfl
    rw [e]
    exact hφ₀.comp (Homeomorph.smul _).isOpenEmbedding
  have hψa : ∀ v, ψ v ∈ range ea ↔ v.2 = 0 := fun v =>
    (Set.ext_iff.1 hha _).trans (mul_eq_zero_iff_left hδ0.ne')
  have hrball : ∀ t, rest t ∉ ψ '' closedBall foot 3 := by
    rintro t ⟨v, hv, e⟩
    refine hball ?_ ⟨t, e.symm⟩
    have h1 : ‖v‖ ≤ 4 := by
      calc ‖v‖ ≤ ‖v - foot‖ + ‖foot‖ := norm_le_norm_sub_add v foot
        _ ≤ 3 + 1 := add_le_add (mem_closedBall_iff_norm.1 hv) (by simp [foot, Prod.norm_def])
        _ = 4 := by norm_num
    rw [mem_ball_zero_iff, show ((δ * v.1, δ * v.2) : ℝ × ℝ) = δ • v from rfl, norm_smul,
      Real.norm_of_nonneg hδ0.le]
    calc δ * ‖v‖ ≤ δ * 4 := by gcongr
      _ < ε := by linarith [min_le_left ε 1, hδ ▸ (le_refl δ)]
  set p := ψ foot with hp
  -- the track back along `b`
  have hJb := (isPathConnected_range_diff heb (hin' 0)).joinedIn (ψ head)
    ⟨by simpa [ψ, head] using hin' δ, hne _ (by simp [head, hδ0.ne'])⟩ p
    ⟨by simpa [p, ψ, foot] using hin' (-δ), hne _ (by simp [foot, hδ0.ne'])⟩
  obtain ⟨back, hback⟩ := hJb
  have hab' : ∀ {w : S}, w ∈ range ea → ∀ t, w ≠ back t := fun {w} hw t h =>
    (hback t).2 (hcross.subset ⟨h ▸ hw, (hback t).1⟩)
  obtain ⟨R, hRc, hRc', -, hR0, hRt⟩ := exists_tracking (J := 𝓡 2) Sg.orientation back.continuous
    fun _ => BoundarylessManifold.isInteriorPoint
  replace hRt : ∀ t, R t (ψ head) = back t := fun t => by rw [← hRt t, back.source]
  let T : I → S ≃ₜ S := slideOn hψ
  have hTp : T 1 p = ψ head := by rw [slideOn_apply, slide_one_foot]
  -- the isotopy across and back
  let Φ : I → S ≃ₜ S := fun t =>
    if (t : ℝ) ≤ 1 / 2 then T (Set.projIcc 0 1 zero_le_one (2 * t))
    else R (Set.projIcc 0 1 zero_le_one (2 * t - 1)) * T 1
  have hΦc : Continuous fun x : I × S => Φ x.1 x.2 := by
    have e : (fun x : I × S => Φ x.1 x.2) = fun x : I × S => if (x.1 : ℝ) ≤ 1 / 2 then
        T (Set.projIcc 0 1 zero_le_one (2 * x.1)) x.2
        else R (Set.projIcc 0 1 zero_le_one (2 * x.1 - 1)) (T 1 x.2) := by
      funext x
      simp only [Φ]
      split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun x hx => ?_
    · exact (continuous_slideOn hψ).comp (f := fun x : I × S =>
        ((Set.projIcc 0 1 zero_le_one (2 * x.1) : I), x.2))
        ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
    · exact hRc.comp (f := fun x : I × S =>
        ((Set.projIcc 0 1 zero_le_one (2 * x.1 - 1) : I), T 1 x.2))
        ((continuous_projIcc.comp (by fun_prop)).prodMk ((T 1).continuous.comp continuous_snd))
    · rw [hx]
      norm_num [hR0]
  have hΦ0 : Φ 0 = 1 := by simp [Φ, T, slideOn_zero]
  have hΦ1 : Φ 1 = R 1 * T 1 := by norm_num [Φ]
  have hΦp : Φ 1 p = p := by
    rw [hΦ1, Homeomorph.mul_apply, hTp, hRt, back.target]
  let track : Path p p :=
    { toFun := fun t => Φ t p
      continuous_toFun := hΦc.comp (continuous_id.prodMk continuous_const)
      source' := by simp [hΦ0]
      target' := hΦp }
  obtain ⟨φ, hpush⟩ := Mod.exists_isPointPush Sg.orientation p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk track))
  have hforget := forgetsTo_one_of_isPointPush Sg hpush
  obtain ⟨F, hF, hFs, hF0, h1, u, hu, hφ, hhom⟩ := hpush
  obtain ⟨K, hK0, hK1, hKp⟩ := exists_homotopy_fixing Sg (F := fun t : I => F t) (G := Φ)
    (hFs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hF0 hΦc hΦ0 hu (v := track) (fun _ => rfl) (FundamentalGroup.fromPath_mk_eq_iff.1 hhom)
  let f : diffeoGroup Sg.orientation ({p} : Set S) := ⟨F 1, h1⟩
  -- the loop along `a` and the loop passed on the other side
  let M : Set S := {p}ᶜ
  let j : C(PuncturedPlane, M) := ⟨fun v => ⟨ψ v.1, fun h => v.2 (hψ.injective h)⟩,
    (hψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hjseg : ∀ t : I, ψ (segment L t) ∈ range ea := fun t => (hψa _).2 rfl
  have hap : ∀ {w : S}, w ∈ range ea → w ≠ p := fun {w} hw h =>
    hab' hw 1 (h.trans back.target.symm)
  let restM : Path (j ⟨segment L 1, segment_ne_foot L 1⟩) (j ⟨segment L 0, segment_ne_foot L 0⟩) :=
    { toFun := fun t => ⟨rest t, hap (hrest t).1⟩
      continuous_toFun := rest.continuous.subtype_mk _
      source' := Subtype.ext (rest.source.trans (congrArg φ₀ (by
        simp [segment]
        linarith [hδL])))
      target' := Subtype.ext (rest.target.trans (congrArg φ₀ (by
        simp [segment, hδL]))) }
  let q : M := j ⟨segment L 0, segment_ne_foot L 0⟩
  let s₀ := (segmentPath L).map j.continuous
  let s₁ := (slidPath hL).map j.continuous
  let x₀ : Path q q := s₀.trans restM
  let x₁ : Path q q := s₁.trans restM
  have hx₀a : ∀ t, (x₀ t : S) ∈ range ea := fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact hjseg _
    · exact (hrest _).1
  have hx₁ : ∀ t, (x₁ t : S) = (T 1).symm (x₀ t) := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (slideOn_symm_apply hψ 1 _).symm
    · exact (slideOn_symm_of_notMem hψ 1 (hrball _)).symm
  -- the homotopy of the loops
  let Y : Set S := range fun t => (x₀ t : S)
  let y : Y := ⟨x₀ 0, 0, rfl⟩
  let aY : Path y y :=
    { toFun := fun t => ⟨x₀ t, t, rfl⟩
      continuous_toFun := (continuous_subtype_val.comp x₀.continuous).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg (fun w : M => (w : S)) (x₀.target.trans x₀.source.symm)) }
  have hYa : ∀ w : Y, (w : S) ∈ range ea := fun ⟨_, t, rfl⟩ => hx₀a t
  have hT : ∀ w : Y, (T 1).symm (w : S) ≠ p := by
    rintro ⟨_, t, rfl⟩
    rw [← hx₁]
    exact (x₁ t).2
  have hR : ∀ (r : I) (w : Y), R 1 ((R r).symm w) ≠ p := fun r w h => by
    have h2 : (R r).symm w = ψ head := (R 1).injective (h.trans (by rw [hRt, back.target]))
    refine hab' (hYa w) r ?_
    rw [← hRt, ← h2, Homeomorph.apply_symm_apply]
  let g₀ : C(Y, M) := ⟨fun w => puncturedHomeo f ⟨(T 1).symm w, hT w⟩,
    (puncturedHomeo f).continuous.comp
      (((T 1).symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hR₁ : ∀ w : Y, R 1 w ≠ p := fun w h => hR 0 w (by rw [hR0]; exact h)
  let g₁ : C(Y, M) := ⟨fun w => ⟨R 1 w, hR₁ w⟩,
    ((R 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g₂ : C(Y, M) := ⟨fun w => ⟨w, hap (hYa w)⟩, continuous_subtype_val.subtype_mk _⟩
  have hΦT : ∀ w : Y, Φ 1 ((T 1).symm (w : S)) = R 1 w := fun w => by
    rw [hΦ1, Homeomorph.mul_apply, Homeomorph.apply_symm_apply]
  let H₁ : g₀.Homotopy g₁ :=
    { toFun := fun x => ⟨K (x.1, (T 1).symm x.2), hKp _ _ (hT x.2)⟩
      continuous_toFun := (K.continuous.comp (continuous_fst.prodMk
        ((T 1).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun w => Subtype.ext (hK0 _)
      map_one_left := fun w => Subtype.ext ((hK1 _).trans (hΦT w)) }
  let H₂ : g₁.Homotopy g₂ :=
    { toFun := fun x => ⟨R 1 ((R x.1).symm x.2), hR _ _⟩
      continuous_toFun := ((R 1).continuous.comp (hRc'.comp
        (f := fun x : I × Y => (x.1, (x.2 : S)))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by simp [g₁, hR0]; rfl)
      map_one_left := fun w => Subtype.ext (by simp [g₂]) }
  refine ⟨p, q, φ, hforget, fun μ m hl => ?_⟩
  have : PathConnectedSpace M :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨D, c, dl, hD, h0, hc, hzeta⟩ := exists_disc_slid_segment hψ hL j fun _ => rfl
  obtain ⟨i, k, hk, hi⟩ := exists_zpow_loopClass hl hD h0 c hc dl
  refine ⟨μ (QuotientGroup.mk (FundamentalGroup.Concat.mk x₀)),
    μ (QuotientGroup.mk (loopClass c dl)), i, k, hk, hi, fun α hα => ?_⟩
  have hprod : (μ (QuotientGroup.mk (loopClass c dl)) *
      μ (QuotientGroup.mk (FundamentalGroup.Concat.mk x₀))) =
      μ (QuotientGroup.mk (FundamentalGroup.Concat.mk x₁)) := by
    rw [← map_mul, ← QuotientGroup.mk_mul, ← hzeta, FundamentalGroup.Concat.mk_mul_mk]
    refine congrArg μ (congrArg _ (Homeomorph.concatMk_eq_concatMk ?_))
    simp only [x₀, x₁, s₀, s₁, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk
      ((segmentPath L).map j.continuous)).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hprod]
  subst hφ
  let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
  refine (isConj_apply_of_induces Sg μ f γ hα _).trans ?_
  refine (μ.toMonoidHom.comp (QuotientGroup.mk' _)).map_isConj ?_
  rw [Homeomorph.mulAutFundamentalGroup_concatMk]
  have hy : g₀ y = puncturedHomeo f q := congrArg (puncturedHomeo f) (Subtype.ext (by
    rw [← x₁.source]
    exact (hx₁ 0).symm))
  have hy₂ : g₂ y = q := Subtype.ext (congrArg Subtype.val x₀.source)
  have h := isConj_mk_of_homotopy (H₁.trans H₂) aY (γ.cast hy rfl) ((Path.refl q).cast hy₂ rfl)
  have e₁ : ∀ t, (γ.symm.trans ((x₁.map (puncturedHomeo f).continuous).trans γ)) t =
      ((γ.cast hy rfl).symm.trans ((aY.map g₀.continuous).trans (γ.cast hy rfl))) t := fun t => by
    simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, Path.cast_coe,
      Path.map_coe]
    split_ifs <;> try rfl
    exact congrArg (puncturedHomeo f) (Subtype.ext (hx₁ _))
  have e₂ : x₀ = (aY.map g₂.continuous).cast hy₂.symm hy₂.symm :=
    Path.ext (funext fun t => Subtype.ext rfl)
  rw [Path.ext (funext e₁)]
  conv_rhs => rw [e₂, ← concatMk_refl_trans hy₂]
  exact h

end QuantisationTheory.ModuliPush
