import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternGeneration
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.FuseTransport

/-!
# Naturality of the isomorphisms at halves of round discs

The isomorphisms through the routes to upright pairs commute with every path on which the position
and the principal logarithm of the framing of the first point are continuous. The generating paths
of the other families are a turn of that framing and a crossing of that point; when these two are
natural, so is every path.

## Main results

* `Canon.GluingPattern.isFuseNatural_of_continuous`: paths with continuous first point.
* `Canon.GluingPattern.fuseNatIso`: the natural isomorphism.
-/

open CategoryTheory Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {n : ℕ} {P : GluingPattern n} {r : ℕ} {C : Type u} [Category.{v} C]
  {V₂ : FundamentalGroupoid (P.PointFamily (r + 2)) ⥤ C}
  {V₁ : FundamentalGroupoid (P.PointFamily (r + 1)) ⥤ C}
  {B : ∀ (c : P.PointFamily (r + 1)) (ε : ℝ) (h : P.IsUprightLength c ε),
    V₂.obj ⟨P.upright c ε h⟩ ≅ V₁.obj ⟨c⟩}

/-- The isomorphisms commute with a path along which the position and the principal logarithm of
the framing of the first point are continuous. -/
theorem isFuseNatural_of_continuous (hB : IsUprightNatural V₂ V₁ B) {c c' : P.PointFamily (r + 1)}
    (q : Path c c') (hp : Continuous fun t => P.position ((q t).point 0))
    (hl : Continuous fun t => log ((q t).framing 0)) :
    HoldsAlong (IsFuseNatural V₂ V₁ B) q := by
  let Q : C(I, P.PointFamily (r + 1)) := ⟨q, q.continuous⟩
  have hU : ∀ z : I, ∃ U ∈ 𝓝 z, ∃ v ∈ 𝓝[>] (0 : ℝ), ∀ s ∈ U,
      (∀ i, (q s).framing i / (q z).framing i ∈ slitPlane) ∧
        ∀ ε ∈ v, P.IsUprightIn (q z) (q s) ε := fun z => by
    have h₁ := eventually_isUprightIn (f := q) (z₀ := z) q.continuous.continuousAt
      hp.continuousAt (c := q z) (fun i => P.mem_developChart_source _) fun i => by
        simpa using (P.isRoom_room (q z)).pos
    obtain ⟨U, hU, v, hv, hUv⟩ := Filter.mem_prod_iff.1 h₁
    have h₂ : ∀ᶠ s in 𝓝 z, ∀ i, (q s).framing i / (q z).framing i ∈ slitPlane :=
      eventually_all.2 fun i => (((PointFamily.continuous_framing i).comp
        q.continuous).div_const _).continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds (by
          show (q z).framing i / (q z).framing i ∈ slitPlane
          rw [div_self ((q z).2.2 i)]
          exact one_mem_slitPlane))
    exact ⟨_, inter_mem h₂ hU, v, hv, fun s hs => ⟨hs.1, fun ε hε => hUv (mk_mem_prod hs.2 hε)⟩⟩
  choose U hUmem v hv hUv using hU
  suffices h : HoldsAlong ((IsFuseNatural V₂ V₁ B).inverseImage (FundamentalGroupoid.map Q))
      (⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1) from
    HoldsAlong.pathCast q.source.symm q.target.symm (show HoldsAlong (IsFuseNatural V₂ V₁ B)
      ((⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).map Q.continuous) from h)
  refine HoldsAlong.of_short U hUmem (fun z a b p hpU => ?_) _
  have hs : ∀ t, p t ∈ U z := fun t => hpU ⟨t, rfl⟩
  let Λf : I → Fin (r + 1) → ℂ := fun t i =>
    log ((q z).framing i) + log ((q (p t)).framing i / (q z).framing i)
  have hΛc : Continuous Λf := continuous_pi fun i =>
    continuous_const.add ((((PointFamily.continuous_framing i).comp
      (q.continuous.comp p.continuous)).div_const _).clog fun t => (hUv z _ (hs t)).1 i)
  have hΛ : ∀ t, P.IsFramingLog (q (p t)) (Λf t) := fun t i => by
    show exp (_ + _) = _
    rw [exp_add, exp_log ((q z).2.2 i),
      exp_log (div_ne_zero ((q (p t)).2.2 i) ((q z).2.2 i))]
    exact mul_div_cancel₀ _ ((q z).2.2 i)
  let Λ : Path (Λf 0) (Λf 1) := ⟨⟨Λf, hΛc⟩, rfl, rfl⟩
  obtain ⟨ε₀, hε₀⟩ := Filter.nonempty_of_mem (hv z)
  refine isFuseNatural_of_coords hB (p.map Q.continuous) (fun t i =>
    ⟨((hUv z _ (hs t)).2 ε₀ hε₀).mem_source i, ((hUv z _ (hs t)).2 ε₀ hε₀).dist_lt i⟩) Λ hΛ ?_
  have ha : ∀ {Γ : Fin (r + 1) → ℂ}, P.IsFramingLog (q (p 0)) Γ → P.IsFramingLog (q a) Γ :=
    fun h => by rwa [p.source] at h
  have hb : ∀ {Γ : Fin (r + 1) → ℂ}, P.IsFramingLog (q (p 1)) Γ → P.IsFramingLog (q b) Γ :=
    fun h => by rwa [p.target] at h
  filter_upwards [hv z] with ε hε
  have h : P.IsUprightIn (q z) (q a) ε := by simpa using (hUv z _ (hs 0)).2 ε hε
  have h' : P.IsUprightIn (q z) (q b) ε := by simpa using (hUv z _ (hs 1)).2 ε hε
  have hin : ∀ t, P.IsUprightIn (q z) (q (p t)) ε := fun t => (hUv z _ (hs t)).2 ε hε
  have hpp : Continuous fun t => P.position ((q (p t)).point 0) := hp.comp p.continuous
  have hll : Continuous fun t => log ((q (p t)).framing 0) := hl.comp p.continuous
  let w : Path (P.uprightCoords h (ha (hΛ 0))) (P.uprightCoords h' (hb (hΛ 1))) :=
    { toFun := fun t => P.uprightCoords (hin t) (hΛ t)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
        · exact continuous_pi fun i => P.develop.continuous.comp
            ((PointFamily.continuous_point i).comp (q.continuous.comp p.continuous))
        · refine Continuous.add (Continuous.clog ?_ fun t =>
            P.uprightChord_mem_slitPlane (hin t).length)
            (((continuous_apply 0).comp hΛc).sub hll)
          exact (P.develop.continuous.comp (P.continuous_liftPoint hpp continuous_const
            fun t => (hin t).length.1.1.le)).sub (P.develop.continuous.comp
              ((PointFamily.continuous_point 0).comp (q.continuous.comp p.continuous)))
        · refine continuous_pi fun j => ?_
          refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ]
          · exact (continuous_apply 0).comp hΛc
          · exact (continuous_apply i).comp hΛc
      source' := Subtype.ext (by simp [uprightCoords, uprightChord])
      target' := Subtype.ext (by simp [uprightCoords, uprightChord]) }
  refine ⟨h, h', ha (hΛ 0), hb (hΛ 1), w, ?_⟩
  have e : (w.map (P.pairFamily (q z)).continuous).cast
      (P.pairFamily_uprightCoords h (ha (hΛ 0))).symm
      (P.pairFamily_uprightCoords h' (hb (hΛ 1))).symm =
      P.uprightPath (p.map Q.continuous) hpp (Path.refl ε) (fun t => (hin t).length) h.length
        h'.length :=
    Path.ext (funext fun t => P.pairFamily_uprightCoords (hin t) (hΛ t))
  rw [e]
  exact hB _ hpp hll _ _ _ _

/-- The isomorphisms commute with all paths, if they do so with a turn of the framing of the first
point and with a short crossing of it. -/
theorem isFuseNatural_of_special (hB : IsUprightNatural V₂ V₁ B)
    (hturn : ∀ ν : Equiv.Perm (Fin (r + 1)), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (h : P.IsUprightIn (P.framedStandard ν 0) (P.framedStandard ν 0) ε)
        (h' : P.IsUprightIn (P.framedStandard ν 0)
          (P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I))) ε)
        (hΛ : P.IsFramingLog (P.framedStandard ν 0) 0)
        (hΛ' : P.IsFramingLog (P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I)))
          (Pi.single 0 (2 * Real.pi * Complex.I)))
        (w : Path (P.uprightCoords h hΛ) (P.uprightCoords h' hΛ')),
        V₂.map (pathHom ((w.map (P.pairFamily (P.framedStandard ν 0)).continuous).cast
            (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm)) ≫
            (B _ ε h'.length).hom =
          (B _ ε h.length).hom ≫ V₁.map (pathHom (P.framingTurn ν 0)))
    (hcross : ∀ (p : Fin n) (ν : Equiv.Perm (Fin (r + 1)))
      (hw : IsBystander 0 (HalfPlaneTuple.standard (r := r + 1) ν).1),
      ∀ᶠ s in 𝓝[>] (0 : I), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∃ (h : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw 0) ε)
          (h' : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw s) ε)
          (hΛ : P.IsFramingLog (P.crossingFamily p hw 0) 0)
          (hΛ' : P.IsFramingLog (P.crossingFamily p hw s) 0)
          (w : Path (P.uprightCoords h hΛ) (P.uprightCoords h' hΛ'))
          (q : Path (P.crossingFamily p hw 0) (P.crossingFamily p hw s)),
          (∀ t, q t = P.crossingFamily p hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))) ∧
          V₂.map (pathHom ((w.map (P.pairFamily (P.crossingFamily p hw 0)).continuous).cast
              (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm)) ≫
              (B _ ε h'.length).hom =
            (B _ ε h.length).hom ≫ V₁.map (pathHom q))
    {c c' : P.PointFamily (r + 1)} (p : Path c c') : HoldsAlong (IsFuseNatural V₂ V₁ B) p := by
  have hline : ∀ {z z' : ℂ}, Continuous fun s : I => lineMapPoint z z' s := by
    intro z z'
    simp only [lineMapPoint]
    fun_prop
  refine holdsAlong_of_generators (fun f => isFuseNatural_inv f) (fun c => ?_)
    (fun ν m m' hm => ?_) (fun a j ν hw => ?_) (fun ν i => ?_) p
  · refine HoldsAlong.trans (isFuseNatural_of_continuous hB _ ?_ ?_)
      (isFuseNatural_of_continuous hB _ ?_ ?_)
    · show Continuous fun t : I => P.position ((P.raise c t).point 0)
      simp only [position_raise]
      fun_prop
    · exact continuous_const (y := log (c.framing 0))
    · exact hline.congr fun t => (P.position_unfold_of_im_pos
        (im_lineMapPoint_pos (P.inHalfPlane_raise c 0)
          (P.inHalfPlane_standardFamily (P.order c) 0) t)).symm
    · exact hline.congr fun t => (log_framing_straight (P.inHalfPlane_raise c)
        (P.inHalfPlane_standardFamily (P.order c)) (injective_lineMapPoint (by simp)) t 0).symm
  · refine isFuseNatural_of_continuous hB _ ?_ (continuous_const (y := log 1))
    exact ((continuous_apply 0).comp (continuous_subtype_val.comp
      (HalfPlaneTuple.halfTurn ν m m' hm).continuous)).congr fun t =>
        (P.position_ofTuple _ 0).symm
  · rcases eq_or_ne j 0 with rfl | hj
    · have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
      set c₀ := P.crossingFamily a hw 0
      -- the crossing stays in the sheets about its start for a while
      have hsheet : ∀ᶠ (s : I) in 𝓝 (0 : I), ∀ t : I, ∀ i,
          (P.crossingFamily a hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))).point i ∈
              (P.developChart (c₀.point i)).source ∧
            dist (P.develop
              ((P.crossingFamily a hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))).point i))
              (P.develop (c₀.point i)) < P.room c₀ / 2 := by
        suffices h : ∀ᶠ (s : I) in 𝓝 (0 : I), ∀ t ∈ (univ : Set I), ∀ i,
            (P.crossingFamily a hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))).point i ∈
                (P.developChart (c₀.point i)).source ∧
              dist (P.develop
                ((P.crossingFamily a hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))).point i))
                (P.develop (c₀.point i)) < P.room c₀ / 2 from h.mono fun s h t => h t (mem_univ t)
        refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
          eventually_all.2 fun i => ?_
        have hc : Continuous fun x : I × I =>
            (P.crossingFamily a hw (projIcc 0 1 zero_le_one ((x.2 : ℝ) * (x.1 : ℝ)))).point i :=
          (PointFamily.continuous_point i).comp ((P.crossingPath a hw).continuous.comp
            (continuous_projIcc.comp (by fun_prop)))
        have e : (P.crossingFamily a hw (projIcc 0 1 zero_le_one
            ((t : ℝ) * ((0 : I) : ℝ)))).point i =
            c₀.point i := by simp [c₀]
        exact ((hc.continuousAt (x := ((0 : I), t))).eventually_mem
            ((P.developChart (c₀.point i)).open_source.mem_nhds
          (show _ ∈ _ by rw [e]; exact P.mem_developChart_source _))).and
            ((((P.develop.continuous.comp hc).dist (continuous_const
                (y := P.develop (c₀.point i)))).continuousAt (x := ((0 : I), t))).eventually_lt
              (continuousAt_const (y := P.room c₀ / 2)) (show dist (P.develop _) _ < _ by
                dsimp only; rw [e, dist_self]; linarith [(P.isRoom_room c₀).pos]))
      obtain ⟨s, hs, hs₀, hsh⟩ := ((hcross a ν hw).and ((eventually_mem_nhdsWithin
        (s := Ioi (0 : I)) (a := 0)).and (eventually_nhdsWithin_of_eventually_nhds hsheet))).exists
      obtain ⟨ε₁, -, -, -, -, -, q, hq, -⟩ := hs.exists
      have first : HoldsAlong (IsFuseNatural V₂ V₁ B) q := by
        refine isFuseNatural_of_coords hB (c := c₀) q (fun t i => ?_)
          (Path.refl (0 : Fin (r + 1) → ℂ)) (fun t i => ?_) ?_
        · rw [hq]
          exact hsh t i
        · rw [hq]
          simp [crossingFamily, PointFamily.framing]
        · refine hs.mono fun ε ⟨h, h', hΛ, hΛ', w, q', hq', hw'⟩ => ?_
          obtain rfl : q' = q := Path.ext (funext fun t => (hq' t).trans (hq t).symm)
          exact ⟨h, h', hΛ, hΛ', w, hw'⟩
      have hqs : (P.crossingPath a hw).subpath 0 s = q := Path.ext (funext fun t => by
        refine Eq.trans ?_ (hq t).symm
        show P.crossingFamily a hw _ = _
        congr 1
        refine Subtype.ext ?_
        rw [projIcc_of_mem _ ⟨mul_nonneg t.2.1 s.2.1, mul_le_one₀ t.2.2 s.2.1 s.2.2⟩]
        simp)
      have second : HoldsAlong (IsFuseNatural V₂ V₁ B) ((P.crossingPath a hw).subpath s 1) := by
        refine isFuseNatural_of_continuous hB _ ?_ (continuous_const (y := log 1))
        have hpos : ∀ t : I,
            0 < ((bandMiddle (Set.Icc.convexComb s 1 t) : handleBand) : ℂ).im := fun t => by
          have : (0 : ℝ) < s := hs₀
          simp [bandMiddle]
          nlinarith [t.2.1, t.2.2, s.2.2]
        refine ((P.continuous_upperEnd a).comp (continuous_subtype_val.comp
          (continuous_bandMiddle.comp
            (show Continuous fun t => Set.Icc.convexComb s 1 t by fun_prop)))).congr fun t => ?_
        show _ = P.position ((P.crossingFamily a hw _).point 0)
        rw [P.point_crossingFamily_self, position_bandMap, P.bandPosition_of_pos (hpos t)]
        rfl
      have h := HoldsAlong.of_homotopic
        (Nonempty.intro (Path.Homotopy.subpathTransSubpath (P.crossingPath a hw) 0 s 1).symm)
        ((show HoldsAlong (IsFuseNatural V₂ V₁ B) ((P.crossingPath a hw).subpath 0 s) from
          hqs ▸ first).trans second)
      rw [Path.subpath_zero_one] at h
      exact h
    · refine isFuseNatural_of_continuous hB _ ?_ (continuous_const (y := log 1))
      exact (continuous_const (y := (HalfPlaneTuple.standard (r := r + 1) ν).1 0)).congr fun t =>
        (P.position_crossingFamily_of_ne a hw t hj.symm).symm
  · rcases eq_or_ne i 0 with rfl | hi
    · exact isFuseNatural_of_coords hB (c := P.framedStandard ν 0) _
        (fun t i => ⟨P.mem_developChart_source ((P.standardFamily ν).point i), by
          show dist (P.develop ((P.standardFamily ν).point i))
            (P.develop ((P.standardFamily ν).point i)) < _
          rw [dist_self]
          linarith [(P.isRoom_room (P.framedStandard ν 0)).pos]⟩)
        (linePath 0 (Pi.single 0 (2 * Real.pi * Complex.I))) (fun _ _ => rfl) (hturn ν)
    · refine isFuseNatural_of_continuous hB _
        (continuous_const (y := P.position ((P.standardFamily ν).point 0))) ?_
      refine (continuous_const (y := log (exp 0))).congr fun t => ?_
      show _ = log (exp (_ : ℂ))
      simp [linePath, AffineMap.lineMap_apply_module, Pi.single_eq_of_ne hi.symm]

variable (V₂ V₁ B) in
/-- The isomorphisms form a natural isomorphism of functors of families. -/
def fuseNatIso (h : ∀ {c c' : P.PointFamily (r + 1)} (p : Path c c'),
    HoldsAlong (IsFuseNatural V₂ V₁ B) p) : P.discLift ⋙ halvesValue V₂ ≅ V₁ :=
  NatIso.ofComponents (fun c => fuseAppIso V₂ V₁ B c.as) fun {x y} f => by
    induction f using Quotient.ind with
    | _ p => exact h p

end Canon.GluingPattern

end
