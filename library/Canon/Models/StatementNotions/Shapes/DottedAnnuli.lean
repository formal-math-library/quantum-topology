/-
A dotted annulus is a bare one followed by a dot on a new strand.
-/
import Canon.Models.StatementNotions.Shapes.AnnulusDots
import Canon.Models.StatementNotions.Shapes.StrandDot

/-!
# Dotted annuli and dots on strands

A straightening carries a dotted round annulus to a dotted bare layer.  In the composite of the
identity after the bare layer the annulus and the new positive strand are one sheet, so the dot
may be put on that strand: the map of a dotted annulus is the dot on the new strand after the bare
map.

## Main results

* `Lasagna.Diagram.exists_isDottedAnnulus`: dotted annuli exist.
* `Lasagna.Theory.exists_dotMap_carried`: dotted diagrams are carried with their maps.
* `Lasagna.Theory.dotMap_eq_strandDot_comp_bareMap`: the map of a dotted annulus; the dot may as
  well be on the new negative strand, `dotMap_eq_strandDot_born_comp_bareMap`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

namespace Shape

variable (T k) in
/-- The constant strands over a closed interval of radii from `r` to `1` are closed. -/
theorem isClosed_carrier_strands (r : ℝ) :
    IsClosed (carrier T (strands k (constPath k) (Icc r 1))) := by
  convert isClosed_iUnion_of_finite fun a : Strand k => isClosed_strandAnnulus (T := T) r a
  ext x
  rw [mem_carrier_strands, mem_iUnion]
  rfl

/-- The interval of a born annulus is where the radius stays below `1`, up to its ends. -/
theorem mem_Ioo_bornEnd {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (u : ℝ) :
    u ∈ Ioo (1 - bornEnd c) (bornEnd c) ↔ c * bornHeight (1 - u) < 1 := by
  obtain ⟨-, h2⟩ := bornEnd_spec hc hc1
  refine ⟨fun h => ((mem_bornInterval hc hc1 u).1 (Ioo_subset_Icc_self h)).lt_of_ne fun e => ?_,
    fun h => ?_⟩
  · rcases eq_or_eq_one_sub_of_bornHeight_eq (mul_left_cancel₀ hc.ne' (e.trans h2.symm)) with e' | e'
    · linarith [h.1]
    · linarith [h.2]
  · obtain ⟨ha, hb⟩ := (mem_bornInterval hc hc1 u).2 h.le
    refine ⟨ha.lt_of_ne ?_, hb.lt_of_ne ?_⟩
    · intro e
      rw [← e, sub_sub_cancel, h2] at h
      exact lt_irrefl _ h
    · intro e
      rw [e, bornHeight_one_sub, h2] at h
      exact lt_irrefl _ h

variable (T k i) in
/-- The points swept by a born annulus are closed. -/
theorem isClosed_carrier_bornShape (ε c : ℝ) : IsClosed (carrier T (bornShape k i ε c)) := by
  have hc : Continuous fun q : ℝ × ℝ =>
      shellMap T i ((bornCurve k i ε c q.1).1, q.2, (bornCurve k i ε c q.1).2) := by
    have h := (contDiff_bornCurve k i ε c).continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
    exact (contDiff_shellMap T i).continuous.comp (h.fst.prodMk (continuous_snd.prodMk h.snd))
  convert ((isCompact_Icc.prod isCompact_Icc).image hc).isClosed
    (s := (fun q : ℝ × ℝ =>
      shellMap T i ((bornCurve k i ε c q.1).1, q.2, (bornCurve k i ε c q.1).2)) ''
      Icc (1 - bornEnd c) (bornEnd c) ×ˢ Icc 0 (2 * Real.pi))
  ext x
  constructor
  · rintro ⟨j, p, v, ⟨u, hu, s, -, e⟩, t, rfl⟩
    cases e
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨(u, toIcoMod h2π 0 t), ⟨hu, ?_⟩, ?_⟩
    · have h := toIcoMod_mem_Ico h2π 0 t
      rw [zero_add] at h
      exact Ico_subset_Icc_self h
    · dsimp only
      rw [← shellMap_periodic T i _ (toIcoMod h2π 0 t) _ (toIcoDiv h2π 0 t),
        ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact ⟨i, _, _, ⟨q.1, hq, 1, one_pos, rfl⟩, q.2, rfl⟩

/-- A born annulus is apart from the old strands. -/
theorem disjoint_carrier_bornShape {ε r : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hr : 0 < r) :
    Disjoint (carrier T (strands k (constPath k) (Icc r 1))) (carrier T (bornShape k i ε 1)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨a, ρ, hρ, t, rfl⟩ := mem_carrier_strands.1 hx
  obtain ⟨j, p, v, ⟨u, -, s, -, e⟩, t', he⟩ := hx'
  cases e
  have hpos : 0 < (bornCurve k i ε 1 u).1 := by
    simp only [bornCurve, one_mul]
    linarith [le_bornHeight (1 - u)]
  obtain ⟨hi, -, hz, -⟩ := eq_of_shellMap_eq T (hr.trans_le hρ.1) hpos he
  obtain ⟨w, hw, e⟩ := bornCurve_snd_mem k i hε hε' 1 u
  exact bornArc_ne_point k i a hi hw
    (e.symm.trans (show (bornCurve k i ε 1 u).2 = a.point from hz.symm))

end Shape

open Shape

variable {R : Type} [CommRing R] {N : ℕ} {K K' : SphereLink}

/-- **A dotted diagram is carried with its map** by a diffeomorphism which carries the diagram
below to another and fixes the unit sphere. -/
theorem Theory.exists_dotMap_carried (A : Theory.{0} R N) {D D₀ : Diagram (fun _ : Unit => K) K'}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'} (h : D.IsDottedOn E)
    (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ p ∈ sphere (0 : E4) 1, f p = p)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, f ((D.ball ()).toFun p) = (D₀.ball ()).toFun p)
    (hc : f '' D.surface.carrier = D₀.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' D.surface.frames =
      D₀.surface.frames)
    (hn : tangentMap (𝓡 4) (𝓡 4) f '' D.surface.normal = D₀.surface.normal) :
    ∃ G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K',
      D₀.IsDottedOn G ∧ (G.ball none).toFun = f ∘ (E.ball none).toFun ∧
        ∀ {p : ℤ × ℤ} (x : A.space roundUnknot p), A.dotMap G x = A.dotMap E x := by
  obtain ⟨G, hGb, hGs⟩ := E.exists_carried f hf hball hfix
  have hsome : ∀ z ∈ closedBall (0 : E4) 1,
      (G.ball (some ())).toFun z = (D₀.ball ()).toFun z := fun z hz => by
    rw [hGb]
    show f ((E.ball (some ())).toFun z) = _
    rw [h.ball_eq () hz, hb z hz]
  have hnone : (G.ball none).toFun = f ∘ (E.ball none).toFun := by
    rw [hGb]
    rfl
  have hsep : ∀ {α : Type} (F : α → α) (π : α → E4), (∀ a, π (F a) = f (π a)) →
      ∀ S : Set α, F '' {a ∈ S | π a ∉ (E.ball none).toFun '' Metric.ball 0 1} =
        {a ∈ F '' S | π a ∉ (G.ball none).toFun '' Metric.ball 0 1} := by
    intro α F π hπ S
    ext a
    simp only [hnone, image_comp, mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
      exact ⟨mem_image_of_mem F hb, by rwa [hπ, (show Injective ⇑f from f.injective).mem_set_image]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hb'⟩
      exact ⟨b, ⟨hb, by rwa [hπ, (show Injective ⇑f from f.injective).mem_set_image] at hb'⟩, rfl⟩
  refine ⟨G, ⟨fun i z hz => hsome z hz, ?_, ?_, ?_, ?_⟩, hnone, fun {p} x => ?_⟩
  · rw [hnone, image_comp, image_comp, ← hc, ← image_inter (f := ⇑f) f.injective, h.inter]
  · rw [hGs, hnone, image_comp, ← hc, ← image_sdiff (f := ⇑f) f.injective, ← h.carrier]
    rfl
  · rw [hGs, ← hfr]
    show Prod.map _ _ '' E.surface.frames = _
    rw [h.frames]
    exact hsep _ (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.proj)
      (fun _ => rfl) _
  · rw [hGs, ← hn]
    show tangentMap (𝓡 4) (𝓡 4) f '' E.surface.normal = _
    rw [h.normal]
    exact hsep _ (fun q : TangentBundle (𝓡 4) E4 => q.proj) (fun _ => rfl) _
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of]
  have hG : IsCarriedTo f (Equiv.refl (Option Unit))
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) E.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => K) E.surface
      G.ball (fun b : Option Unit => b.elim roundUnknot fun _ => K) G.surface :=
    ⟨by rw [hGs]; rfl, by rw [hGs]; rfl, by rw [hGs]; rfl,
      fun b => by rw [Equiv.refl_apply, hGb]; exact (Ball.image_push f hf _).symm,
      fun b q => by rw [Equiv.refl_apply, hGb]; rfl,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun b => SphereLink.isMappedTo_refl _⟩
  refine (A.of_evaluate_eq_of_isCarriedTo E G hG hf hball hfix
    (d := fun b : Option Unit => b.elim p fun _ => d)
    (d' := fun b : Option Unit => b.elim p fun _ => d)
    (v := fun b => match b with
      | none => x
      | some () => v)
    (v' := fun b => match b with
      | none => x
      | some () => v) fun b => ?_).trans ?_
  · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
  · rw [koszulSign_refl, Units.val_one, one_smul]
    rfl

/-- **Dotted annuli exist.** -/
theorem Diagram.exists_isDottedAnnulus (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i)), E.IsDottedAnnulus T i := by
  obtain ⟨D, hb, hS⟩ := exists_roundLayer T k i
  have hmem : bornRadius (1 / 2) • (T i (0, bornArc k i (1 / 2)) : E4) ∈ annulusSheet T k i :=
    ⟨(1 / 2, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, rfl⟩
  obtain ⟨hp, hpb⟩ := annulusSheet_subset hb hS hmem
  obtain ⟨E, hE, hEO, -, -⟩ := D.exists_isDottedOn hp hpb
    (isClosed_carrier_strands T k (1 / 2)).isOpen_compl fun h => by
      obtain ⟨a, ρ, hρ, t, e⟩ := mem_carrier_strands.1 h
      change shellMap T i (bornRadius (1 / 2), 0, bornArc k i (1 / 2)) = _ at e
      obtain ⟨hi, -, hz, -⟩ := eq_of_shellMap_eq T (show 0 < bornRadius (1 / 2) by
          rw [bornRadius]; linarith [Real.sin_le_one (Real.pi * (1 / 2))])
        (show 0 < ρ by linarith [hρ.1]) e
      exact bornArc_ne_point k i a hi.symm ⟨by norm_num, by norm_num⟩ hz
  have hc := hS.carrier_eq.trans (carrier_roundShape T k i)
  refine ⟨E, fun p hp => (hE.ball_eq () hp).trans (hb p hp), ?_, ?_, ?_, ?_⟩
  · have h := hE.inter
    rwa [hc] at h
  · intro y hy
    rcases hc.subset (hE.inter.superset hy).2 with h' | h'
    · refine absurd ?_ (hEO (hE.inter.superset hy).1)
      obtain ⟨a, t, ρ, hρ, rfl⟩ := h'
      exact mem_carrier_strands.2 ⟨a, ρ, hρ, t, rfl⟩
    · exact h'
  · rw [hE.carrier, hc]
  · rw [hE.normal, hS.normal_eq, normal_roundShape]
    ext x
    exact and_comm

namespace Theory

variable {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
    (cable T (addPair k i))}

/-- **A dotted annulus is a bare one followed by a dot on either new strand.** -/
theorem dotMap_eq_strandDot_born_comp_bareMap (A : Theory.{0} R N) (hE : E.IsDottedAnnulus T i)
    (side : Bool) {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) :
    A.dotMap E x = A.strandDot T (Strand.born k i side) x ∘ₗ A.bareMap T k i := by
  set ε := endWidth T k i / 2
  have hε : ε ∈ Ioo 0 (endWidth T k i) := half_endWidth_mem T k i
  have hε' : ε < 1 / 4 := hε.2.trans_le (endWidth_spec T k i).2
  obtain ⟨f, hfo, hfball, hfsph, hfhalf, hfc, hff, hfn⟩ :=
    (exists_straightening k i T).choose_spec.2.2 _ hε
  obtain ⟨D, hDb, hDS⟩ := exists_roundLayer T k i
  obtain ⟨D₀, hb₀, hS₀⟩ := exists_bareLayer T k i hε.1 hε'
  obtain ⟨hdot, hcE⟩ := hE.isDottedOn hDb hDS
  have hDc := hDS.carrier_eq
  obtain ⟨G₀, hG₀, hG₀b, hG₀map⟩ := A.exists_dotMap_carried (D₀ := D₀) hdot f hfo hfball hfsph
    (fun q hq => by
      rw [hDb q hq, hb₀]
      refine hfhalf _ ?_
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith)
    (by rw [hDc, hS₀.carrier_eq, hfc]) (by rw [hDS.frames_eq, hS₀.frames_eq, hff])
    (by rw [hDS.normal_eq, hS₀.normal_eq, hfn])
  -- the centre of the carried dot lies on the born annulus
  have hc₀ : (G₀.ball none).toFun 0 ∈ carrier T (bornShape k i ε 1) := by
    obtain ⟨⟨s, t⟩, ⟨hs, -⟩, e⟩ := hcE
    rw [hG₀b, comp_apply, ← e]
    set w : ℝ → E4 := fun u => f (shellMap T i (bornRadius u, t, bornArc k i u))
    have hw : IsPreconnected (w '' Icc 0 s) := by
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      have h₁ : Continuous bornRadius := by unfold bornRadius; fun_prop
      have h₂ : Continuous (bornArc k i) := (contDiff_bornArc k i).continuous
      exact f.continuous.comp ((contDiff_shellMap T i).continuous.comp (by fun_prop))
    have hsub : w '' Icc 0 s ⊆ carrier T (strands k (constPath k) (Icc (1 / 2) 1)) ∪
        carrier T (bornShape k i ε 1) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [← carrier_union]
      refine hfc.subset (mem_image_of_mem f ?_)
      rw [carrier_roundShape]
      exact Or.inr ⟨t, u, ⟨hu.1, hu.2.trans hs.2.le⟩, rfl⟩
    have hdisj := disjoint_carrier_bornShape (T := T) (k := k) (i := i) hε.1 hε'
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have h0 : w 0 ∉ carrier T (strands k (constPath k) (Icc (1 / 2) 1)) := fun h => by
      obtain ⟨a, ρ, hρ, t', e'⟩ := mem_carrier_strands.1 h
      have hfix : w 0 = shellMap T i (bornRadius 0, t, bornArc k i 0) :=
        hfsph _ (mem_sphere_zero_iff_norm.2 ((norm_bornRadius_smul i t 0).trans
          (by simp [bornRadius])))
      rw [hfix] at e'
      obtain ⟨hi, -, hz, -⟩ := eq_of_shellMap_eq T (show 0 < bornRadius 0 by simp [bornRadius])
        (show 0 < ρ by linarith [hρ.1]) e'
      exact bornArc_ne_point k i a hi.symm (left_mem_Icc.2 zero_le_one) hz
    by_contra hns
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hw _ _
      (isClosed_carrier_strands T k (1 / 2)) (isClosed_carrier_bornShape T k i ε 1) hsub
      ⟨w s, mem_image_of_mem w (right_mem_Icc.2 hs.1.le),
        (hsub (mem_image_of_mem w (right_mem_Icc.2 hs.1.le))).resolve_right hns⟩
      ⟨w 0, mem_image_of_mem w (left_mem_Icc.2 hs.1.le),
        (hsub (mem_image_of_mem w (left_mem_Icc.2 hs.1.le))).resolve_left h0⟩
    exact hdisj.le_bot hz
  obtain ⟨_, _, _, ⟨u, hu, s, -, e⟩, t, hx₀⟩ := hc₀
  cases e
  -- the composite with the identity after it
  obtain ⟨I, hI, sI, hF, ha, -⟩ :=
    (exists_strandDotting T (Strand.born k i side)).choose_spec
  obtain ⟨Y, hY, sY⟩ := exists_bornLayer T k i (r := 1 / 4) (ε := ε) (c := 1 / 2) (by norm_num)
    hε.1 hε' (by norm_num) (by norm_num) (constPath k) (fun _ => contDiff_const) id
    (fun _ => ⟨rfl, rfl⟩) surjective_id (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ h e => Strand.point_injective h e)
    fun a ha _ _ _ hs => bornArc_ne_point k i a ha hs
  have hins := Shape.isInsertion (D := Y) hb₀ hI hY (by norm_num) hS₀ sI sY (by
    rw [bareShape, scale_union, scale_strands_const k (by norm_num), strands_addPair,
      show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num, mul_one,
      ← strands_Icc_union k (w := constPath k) (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num),
      ← show (1 : ℝ) / 2 * 1 = 1 / 2 from mul_one _,
      ← scale_bornShape_union k i hε.1 hε' one_pos le_rfl (by norm_num) (by norm_num)]
    ext q
    simp only [mem_union, mul_one]
    tauto)
  obtain ⟨F₁, hF₁, hF₁b, hF₁map⟩ := A.exists_dotMap_inner hins hG₀
  obtain ⟨F₂, hF₂, hF₂b, hF₂map⟩ := A.exists_dotMap_outer hins hF
  -- one sheet over the curve
  have hlow : ∀ u, (1 : ℝ) / 4 < 1 / 2 * bornHeight (1 - u) := fun u => by
    linarith [le_bornHeight (1 - u)]
  obtain ⟨hZ, hZS⟩ := exists_sheet (D := Y) (i := i) (by norm_num) hY sY
    (P := bornCurve k i ε (1 / 2) '' Ioo (1 - bornEnd (1 / 2)) (bornEnd (1 / 2)))
    (isPreconnected_Ioo.image _ (contDiff_bornCurve k i ε _).continuous.continuousOn) (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨_, Or.inr ⟨u, Ioo_subset_Icc_self hu, 1, one_pos, rfl⟩⟩, hlow u,
        (mem_Ioo_bornEnd (by norm_num) (by norm_num) u).1 hu⟩)
  have hc₁ : (F₁.ball none).toFun 0 =
      shellMap T i ((bornCurve k i ε (1 / 2) u).1, t, (bornCurve k i ε (1 / 2) u).2) := by
    rw [hF₁b (mem_closedBall_self zero_le_one), comp_apply, hI, hx₀, shellMap, shellMap, smul_smul]
    simp only [bornCurve, one_mul]
  have hu' : u ∈ Ioo (1 - bornEnd (1 / 2)) (bornEnd (1 / 2)) := by
    rw [mem_Ioo_bornEnd (by norm_num) (by norm_num)]
    linarith [(mem_bornInterval one_pos le_rfl u).1 hu]
  obtain ⟨ρ, hρ, t₂, hc₂⟩ := ha
  obtain ⟨u₂, hu₂, hh₂⟩ := exists_bornHeight_eq (show (1 : ℝ) ≤ 2 * ρ by linarith [hρ.1])
  obtain ⟨u₃, hu₃, e₃⟩ : ∃ u₃ ∈ Ioo (1 - bornEnd (1 / 2)) (bornEnd (1 / 2)),
      bornCurve k i ε (1 / 2) u₃ = (ρ, (Strand.born k i side).point) := by
    obtain ⟨h₁, -, h₂, -⟩ := bornCurve_tail k i (c := 1 / 2) hε.1 hε' hu₂
    rw [hh₂, show (1 : ℝ) / 2 * (2 * ρ) = ρ by ring] at h₁ h₂
    cases side
    · refine ⟨1 - u₂, ?_, h₂⟩
      rw [mem_Ioo_bornEnd (by norm_num) (by norm_num), sub_sub_cancel, hh₂]
      linarith [hρ.2]
    · refine ⟨u₂, ?_, h₁⟩
      rw [mem_Ioo_bornEnd (by norm_num) (by norm_num), bornHeight_one_sub, hh₂]
      linarith [hρ.2]
  have key := A.dotMap_eq_of_slide hF₁ hF₂ hZ hZS
    ⟨(_, t), ⟨mem_image_of_mem _ hu', mem_univ _⟩, hc₁.symm⟩
    ⟨(_, t₂), ⟨mem_image_of_mem _ hu₃, mem_univ _⟩, by
      show shellMap T i ((bornCurve k i ε (1 / 2) u₃).1, t₂, (bornCurve k i ε (1 / 2) u₃).2) = _
      rw [hF₂b, hc₂, e₃, Strand.fst_born]⟩ x
  rw [← hF₁map, ← hF₂map hp, A.totalMap_eq_id ⟨by norm_num, by norm_num⟩ I hI sI,
    LinearMap.id_comp, hG₀map, A.totalMap_eq_bareMap hε D₀ hb₀ hS₀] at key
  exact key.symm

/-- **A dotted annulus is a bare one followed by a dot on the new positive strand.** -/
theorem dotMap_eq_strandDot_comp_bareMap (A : Theory.{0} R N) (hE : E.IsDottedAnnulus T i)
    {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) :
    A.dotMap E x = A.strandDot T (Strand.newPos k i) x ∘ₗ A.bareMap T k i :=
  A.dotMap_eq_strandDot_born_comp_bareMap hE true hp x

/-- **A dot on either new strand** after a bare annulus gives one map. -/
theorem strandDot_newNeg_comp_bareMap (A : Theory.{0} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {p : ℤ × ℤ} (hp : Even p.1)
    (x : A.space roundUnknot p) :
    A.strandDot T (Strand.newNeg k i) x ∘ₗ A.bareMap T k i =
      A.strandDot T (Strand.newPos k i) x ∘ₗ A.bareMap T k i := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  exact (A.dotMap_eq_strandDot_born_comp_bareMap hE false hp x).symm.trans
    (A.dotMap_eq_strandDot_comp_bareMap hE hp x)

end Theory

end Lasagna

end
