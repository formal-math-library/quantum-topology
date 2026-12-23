/-
Short steps along two ways.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ComplexPairs
import Canon.Lemmas.MonopoleFloer.Lines.KeptMaps
import Canon.Lemmas.MonopoleFloer.Lines.SignedComposite
import Canon.Lemmas.MonopoleFloer.Signs.SlightTurns

/-!
# Short steps along two ways

Continuation maps of short steps compare data near one time of a path.  The complex orientation at
complex linear limits fixes their sign.  Two steps in a row have the same map as two other ones, up
to a homotopy, if their ends are the same.  A step from a datum to itself has the inclusion of the
chains as its map.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsShortMap`: the continuation map of a short step.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_isMapOf_of_isSlow`: slow cylinders with the same
  ends have homotopic maps.
* `FurtherProofs.MonopoleKnot.DataPath.exists_areHomotopic_of_isShortMap`: two ways.
* `FurtherProofs.MonopoleKnot.DataPath.exists_areHomotopic_map_of_isShortMap`: steps from a datum
  to itself.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation (IsComplexSign IsMapOf Keeps)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] (P : DataPath Y T)

/-- The map `F` is the continuation map of a step near the time `t` between changed data, for the
complex orientation at complex linear limits.  The step and the small forms on it stay within
`ρ`. -/
def IsShortMap (t : T) (ρ : ℝ) {s s' : T} {c : (P.datum s).Change} {c' : (P.datum s').Change}
    (hr : c.datum.IsRegular) (d : c.datum.OrientationData) (hr' : c'.datum.IsRegular)
    (d' : c'.datum.OrientationData)
    (F : (c.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (c'.datum.CriticalClass →₀ ℤ)) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∃ L : TimeLine s s', L.bound = 1 ∧ L.IsSlow t ρ 1 ∧
    let V := (P.toLine L).change c c'
    ∃ e : ℤˣ, IsComplexSign (N := hr.counted d) (N' := hr'.counted d') V.ends e ∧
      IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
        {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} (e • F)

variable {P} in
/-- The continuation map of a short step with the complex orientation. -/
theorem IsShortMap.of_isMapOf [MeasurableSpace Y] [BorelSpace Y] {t : T} {ρ : ℝ} {s s' : T}
    {L : TimeLine s s'} (hL : L.bound = 1) (hL' : L.IsSlow t ρ 1) {c : (P.datum s).Change}
    {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {e : ℤˣ}
    (he : IsComplexSign (N := hr.counted d) (N' := hr'.counted d')
      ((P.toLine L).change c c').ends e) {F}
    (hF : IsMapOf (N := hr.counted d) (N' := hr'.counted d') ((P.toLine L).change c c').ends
      (((P.toLine L).change c c').equation 1) {ζ | (P.line L).IsForm ζ ∧
        tsupport ζ ⊆ (P.toLine L).core ∧ ∀ x, ‖ζ x‖ ≤ ρ} F) :
    P.IsShortMap t ρ hr d hr' d' (e • F) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  have h : e • e • F = F := by rw [smul_smul, Int.units_mul_self, one_smul]
  exact ⟨L, hL, hL', e, he, (congrArg (IsMapOf (N := hr.counted d) (N' := hr'.counted d') _ _ _)
    h).mpr hF⟩

variable {P} in
private theorem two_smul {s s' : T} {ρ : ℝ} {L : TimeLine s s'} {K : Set (ℝ × Y)}
    {ζ : ℝ × Y → PairSpace}
    (h : (P.line L).IsForm ζ ∧ tsupport ζ ⊆ K ∧ ∀ x, ‖ζ x‖ ≤ ρ) : (P.line L).IsForm ((2 : ℝ) • ζ) ∧
      tsupport ((2 : ℝ) • ζ) ⊆ K ∧ ∀ x, ‖((2 : ℝ) • ζ) x‖ ≤ 2 * ρ :=
  ⟨h.1.const_smul 2, (closure_mono (Function.support_const_smul_subset 2 ζ)).trans h.2.1,
    fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_two]
      linarith [h.2.2 x]⟩

/-- **Slow cylinders** with the same ends have the same normal map, up to a homotopy. -/
theorem exists_isMapOf_of_isSlow [MeasurableSpace Y] [BorelSpace Y] (t : T) {η ρ₀ : ℝ} (hη : 0 < η)
    (hρ₀ : 0 < ρ₀) (j : ℕ) {m : ℕ} (hm : 0 < m) : ∃ δ > 0, ∀ ρ > 0, ρ ≤ δ →
      ∀ {s s'} {L K : TimeLine s s'}, L.bound = K.bound → 2 * K.bound ≤ m → L.IsSlow t ρ j →
        K.IsSlow t ρ j → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
        P.IsNearChange ρ c → P.IsNearChange ρ c' → P.KeepsNear t ρ₀ (j + j + 2 + m) c c' →
        ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'},
          let V := (P.toLine L).change c c'
          let V' := (P.toLine K).change c c'
          ∀ {e e'}, IsComplexSign (N := hr.counted d) (N' := hr'.counted d') V.ends e →
            IsComplexSign (N := hr.counted d) (N' := hr'.counted d') V'.ends e' → ∀ {F},
            IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
              {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} (e • F) →
            ∃ G, IsMapOf (N := hr.counted d) (N' := hr'.counted d') V'.ends (V'.equation 1)
              {ζ | V'.bundle.IsForm ζ ∧ tsupport ζ ⊆ V'.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} (e' • G) ∧
              CountedDatum.AreHomotopic (N := hr.counted d) (N' := hr'.counted d')
                {p | c.datum.IsNext c'.datum 1 η p.1 p.2} F G := by
  obtain ⟨ρ₁, hρ₁, -, h₁⟩ := exists_keeps_equation P t hm hρ₀
  obtain ⟨ρ₂, hρ₂, h₂⟩ := (P.isWideControl_isNext t).exists_relation hη (m + (j + j))
  obtain ⟨ρ₃, hρ₃, -, h₃⟩ := exists_keeps_of_isFlat P t hm hρ₀
  obtain ⟨ρ₄, hρ₄, h₄⟩ := (P.isWideControl_isNext t).exists_keeps_of_transport hη (m + (j + j))
  obtain ⟨ρ₅, hρ₅, h₅⟩ := P.exists_path t
  refine ⟨min (min (ρ₁ / 2) (ρ₂ / 2)) (min (min (ρ₃ / 2) (ρ₄ / 2)) ρ₅), by positivity,
    fun ρ hρ hρδ => ?_⟩
  simp only [le_min_iff] at hρδ
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := hρδ
  intro s s' L K hb hKm hL hK c c' hc hc' hk hr d hr' d' V V' e e' he he' F hF
  obtain ⟨k, Q, hk0, hQ, hQ1, hQ1', hQc, hQk⟩ := h₅ (L := L) (L' := K) hb hL hK e5
  obtain ⟨E, θ, hE, hEr, hEx, hEθ, hEb⟩ : ∃ (E : (P.toLine L).bundle.Transport (P.toLine K).bundle)
      (θ : _), E.metric = Q.metric 0 ∧ E.rotation.IsSlight ∧ (∀ x, E.map x = x) ∧
        E.IsFlat (P.toLine L).cylinders (P.toLine K).cylinders θ ∧
        ∀ x, E.value x ((P.toLine K).base x + Q.form 0 x) = (P.toLine L).base x :=
    hk0 ▸ (hQk 0 ⟨le_rfl, zero_le_one⟩).2.2
  obtain ⟨θ', hθ'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine L) (V' := P.toLine K)
    hEθ c c'
  obtain ⟨R, hR, hRe, hRs⟩ := V'.exists_family hQ hQc
  obtain ⟨R', hR', hRe', -, hRt'⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
  have h6 : R'.equation () = V.equation 1 := hRt'
  have h7 : E.Relates (V.equation 1) ((V'.equation (Q.metric 0)).add fun _ => Q.form 0) := by
    rw [← hE]
    exact SliceDatum.Line.relates_equation (N := hr.counted d) (N' := hr'.counted d') (V := V)
      (V' := V') hθ' fun x => (congrArg (fun y => E.value x ((P.toLine K).base y + Q.form 0 y))
        (hEx x)).trans (hEb x)
  have hk₀ (ζ) (hζ : ζ ∈ {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ}) :
      Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends
        {p | c.datum.IsNext c'.datum 1 η p.1 p.2} ((R'.equation ()).add fun _ => (2 : ℝ) • ζ) := by
    have h8 := two_smul hζ
    have h9 := h₁ (L := L) (by linarith) (hL.mono (by linarith)) (hk.of_le (by omega))
      (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' h8.1 h8.2.1
      fun x => (h8.2.2 x).trans (by linarith)
    rw [h6]
    exact ⟨h9.mem_allowed, fun hv hs hd => h₂ (L := L) (by push_cast; linarith)
      ((hL.mono (by linarith)).of_le (by omega)) (hc.mono (by linarith)) (hc'.mono (by linarith)) hr
        d hr' d' h8.1 h8.2.1 (fun x => (h8.2.2 x).trans (by linarith)) (by norm_num) hv hs hd⟩
  have hk₁ (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (ζ) (hζ : ζ ∈ {ζ | V'.bundle.IsForm ζ ∧
      tsupport ζ ⊆ V'.core ∧ ∀ x, ‖ζ x‖ ≤ ρ}) : Keeps (N := hr.counted d) (N' := hr'.counted d')
        V'.ends {p | c.datum.IsNext c'.datum 1 η p.1 p.2}
        ((R.equation l).add fun _ => (2 : ℝ) • ζ) := by
    obtain ⟨hkb, hks, F, θ', hF, -, hFx, hFθ, hFb⟩ := hQk l hl
    have h8 := two_smul hζ
    have h9 := h₃ (L := K) (L' := k l) (hkb.trans hb) hKm (hks.mono (by linarith)) hFx hFθ hFb
      (c := c) (c' := c') hk (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' h8.1
      h8.2.1 fun x => (h8.2.2 x).trans (by linarith)
    have h10 := h₄ (L := K) (L' := k l) (hb.symm.trans hkb.symm) (by push_cast; linarith)
      ((hks.mono (by linarith)).of_le (by omega)) hFx hFθ hFb (c := c) (c' := c')
      (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' h8.1 h8.2.1
      (fun x => (h8.2.2 x).trans (by linarith)) h9
    rw [hF] at h10
    rw [hRe]
    exact (congrArg (Keeps (N := hr.counted d) (N' := hr'.counted d') V'.ends _) (congrArg
      (Equation.mk (Q.metric l)) (funext fun _ => (add_assoc _ _ _).symm))).mp h10
  obtain ⟨G, hG, hFG⟩ := SpincBundle.Transport.IsFlat.exists_areHomotopic (N := hr.counted d)
    (N' := hr'.counted d') (W := V'.ends) (W' := V.ends) hθ' (hθ'.hasSign_of_isComplexSign hEr
      (fun _ => P.isSmooth_pairI (L := K)) (fun _ => P.isSmooth_pairI (L := L)) he' he) (by simp)
    (by simp) V.isCompact_core
    (fun _ => V.nonempty_inter_interior_core) (fun _ => V.exists_time_pos)
    (V.bundle.isFormRange_norm_le V.core hρ) V'.isCompact_core
    (SliceDatum.Line.image_subset_core (V := P.toLine L) (V₀ := P.toLine K) hEθ)
    (V'.bundle.isFormRange_norm_le V'.core hρ) hR' (fun m => by
      obtain ⟨k, hk⟩ := hRe' m
      exact hk ▸ V.disjoint_core_endTerm k) hR.hasNecks hRs
    (fun l _ => ⟨R.comp (f := fun _ : Unit => l) contDiff_const, hR.comp _, rfl, hRs⟩)
    (h6 ▸ hRe 0 ▸ h7) hk₀ hk₁ (h6 ▸ hF)
  have h8 : R.equation 1 = V'.equation 1 := by
    rw [hRe, hQ1, hQ1']
    exact congrArg (Equation.mk 1) (funext fun _ => add_zero _)
  refine ⟨e' • G, ?_, ?_⟩
  · rw [smul_smul, Int.units_mul_self, one_smul]
    exact h8 ▸ hG
  · have h9 := hFG.smul e
    rwa [smul_smul, smul_smul, Int.units_mul_self, one_smul, mul_comm e', ← mul_assoc,
      Int.units_mul_self, one_mul] at h9

private theorem smul_comp_smul {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (F : A →ₗ[ℤ] B) (G : B →ₗ[ℤ] C) (a b c : ℤˣ) :
    c • (c * (a * b)) • (b • G) ∘ₗ (a • F) = G ∘ₗ F := by
  refine LinearMap.ext fun x => ?_
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [Units.smul_def]

/-- Two short steps have the map of each slow cylinder of the right length with the same ends. -/
private theorem exists_isMapOf_comp [MeasurableSpace Y] [BorelSpace Y] (t : T) {η ρ₀ : ℝ}
    (hη : 0 < η) (hρ₀ : 0 < ρ₀) : ∃ δ > 0, ∀ ρ > 0, ρ ≤ δ → ∀ {s u s'} {c : (P.datum s).Change}
      {b : (P.datum u).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
      P.IsNearChange ρ b → P.IsNearChange ρ c' → P.KeepsNear t ρ₀ 98 c c' →
      ∀ {hr : c.datum.IsRegular} {d} {hb : b.datum.IsRegular} {e} {hr' : c'.datum.IsRegular} {d'}
        {F F'}, P.IsShortMap t ρ hr d hb e F → P.IsShortMap t ρ hb e hr' d' F' →
        ∃ J : TimeLine s s', J.bound = 46 ∧ J.IsSlow t ρ 2 ∧ ∀ K : TimeLine s s', K.bound = 46 →
          K.IsSlow t ρ 2 → let V := (P.toLine K).change c c'
            ∀ {χ}, IsComplexSign (N := hr.counted d) (N' := hr'.counted d') V.ends χ → ∃ m,
              IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
                {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} m ∧
              CountedDatum.AreHomotopic {p | c.datum.IsNext c'.datum 1 η p.1 p.2} (F' ∘ₗ F)
                (χ • m) := by
  obtain ⟨ρ₁, hρ₁, -, h₁⟩ := exists_keepsJoints_of_keepsNear P t 2 hρ₀
  obtain ⟨ρ₂, hρ₂, h₂⟩ := (P.isWideControl_isNext t).exists_keepsJoints hη 2
  obtain ⟨ρ₃, hρ₃, -, h₃⟩ := exists_keeps_of_isFlat P t (m := 92) (by norm_num) hρ₀
  obtain ⟨ρ₄, hρ₄, h₄⟩ := (P.isWideControl_isNext t).exists_keeps_of_transport hη 92
  obtain ⟨ρ₅, hρ₅, h₅⟩ := P.exists_path t
  obtain ⟨δ, hδ, e1, e2, e3, e4, e5⟩ : ∃ δ > 0, 2 * δ ≤ ρ₁ ∧ 2 * δ ≤ ρ₂ ∧ 2 * δ ≤ ρ₃ ∧ 2 * δ ≤ ρ₄ ∧
      δ ≤ ρ₅ := by
    have h (x : ℝ) (hx : 0 < x) : ∀ᶠ ρ in 𝓝[>] 0, 2 * ρ ≤ x := by
      filter_upwards [(eventually_le_nhds (half_pos hx)).filter_mono nhdsWithin_le_nhds] with ρ h
      linarith
    obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and ((h ρ₁ hρ₁).and ((h ρ₂ hρ₂).and
      ((h ρ₃ hρ₃).and ((h ρ₄ hρ₄).and (h ρ₅ hρ₅)))))).exists
    exact ⟨ρ, hρ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2, mem_Ioi.1 hρ]⟩
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  rintro s u s' c b c' hc hb₀ hc' hk hr d hb e hr' d' F F' ⟨L, hL1, hL, o, ho, hF⟩
    ⟨L', hL1', hL', o', ho', hF'⟩
  -- the joined cylinder
  have h21 : (0 : ℝ) < 21 := by norm_num
  let M := L.joint L' h21
  have hM : M.IsSlow t ρ 2 := hL.joint h21 hL'
  have hMb : M.bound = 46 := by
    show L.bound + L'.bound + 21 + 23 = 46
    rw [hL1, hL1']
    norm_num
  refine ⟨M, hMb, hM, fun K hKb hK => ?_⟩
  intro V₀ χ hχ
  obtain ⟨k, Q, hk0, hQ, hQ1, hQ1', hQc, hQk⟩ := h₅ (L := M) (L' := K) (hMb.trans hKb.symm) hM hK
    (hρδ.trans e5)
  obtain ⟨E, θ, hE, hEr, hEx, hEθ, hEb⟩ : ∃ (E : (P.toLine M).bundle.Transport (P.toLine K).bundle)
      (θ : _), E.metric = Q.metric 0 ∧ E.rotation.IsSlight ∧ (∀ x, E.map x = x) ∧
        E.IsFlat (P.toLine M).cylinders (P.toLine K).cylinders θ ∧
        ∀ x, E.value x ((P.toLine K).base x + Q.form 0 x) = (P.toLine M).base x :=
    hk0 ▸ (hQk 0 ⟨le_rfl, zero_le_one⟩).2.2
  let V := (P.toLine L).change c b
  let V' := (P.toLine L').change b c'
  have hB := V.bundle.isFormRange_norm_le V.core (show 0 < 2 * ρ by positivity)
  have hB' := V'.bundle.isFormRange_norm_le V'.core (show 0 < 2 * ρ by positivity)
  have hB₀ := V₀.bundle.isFormRange_norm_le V₀.core hρ
  have hb1 : IsTame b.datum.isLocalFrameOn b.datum.field fun _ => (P.form u, 0) := P.isTame u
  have hL2 : 2 * L.bound ≤ (2 : ℕ) := by norm_num [hL1]
  have hL2' : 2 * L'.bound ≤ (2 : ℕ) := by norm_num [hL1']
  have hJ (a : ℝ) := h₂ hL2 hL2' ((hL.mono (by linarith)).of_le one_le_two)
    ((hL'.mono (by linarith)).of_le one_le_two) (hc.mono (by linarith)) (hb₀.mono (by linarith))
    (hc'.mono (by linarith)) hr d hb e hr' d' hb1 hB hB' (fun ζ hζ x => (hζ.2.2 x).trans
      (by linarith)) (fun ζ hζ x => (hζ.2.2 x).trans (by linarith)) (r := 21) (b := a) h21
    (h₁ hL2 hL2' ((hL.mono (by linarith)).of_le one_le_two)
      ((hL'.mono (by linarith)).of_le one_le_two) (hc.mono (by linarith)) (hb₀.mono (by linarith))
      (hc'.mono (by linarith)) (hk.of_le (by norm_num)) hr d hb e hr' d' hb1 hB hB'
      (fun ζ hζ x => (hζ.2.2 x).trans (by linarith)) (fun ζ hζ x => (hζ.2.2 x).trans (by linarith))
      h21)
  have hkC (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (ζ) (hζ : ζ ∈ {ζ | V₀.bundle.IsForm ζ ∧
      tsupport ζ ⊆ V₀.core ∧ ∀ x, ‖ζ x‖ ≤ ρ}) : Keeps (N := hr.counted d) (N' := hr'.counted d')
        V₀.ends {p | c.datum.IsNext c'.datum 1 η p.1 p.2}
        ((V₀.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • ζ) := by
    obtain ⟨hkb, hks, F, θ', hF, -, hFx, hFθ, hFb⟩ := hQk l hl
    have h5 := two_smul hζ
    have h6 := h₃ (L := K) (L' := k l) (hkb.trans (hMb.trans hKb.symm)) (by norm_num [hKb])
      (hks.mono (by linarith)) hFx hFθ hFb (c := c) (c' := c') hk (hc.mono (by linarith))
      (hc'.mono (by linarith)) hr d hr' d' h5.1 h5.2.1
      fun x => (h5.2.2 x).trans (by linarith)
    have h7 := h₄ (L := K) (L' := k l) (hKb.trans (hMb.symm.trans hkb.symm)) (by norm_num [hKb])
      ((hks.mono (by linarith)).of_le (by norm_num)) hFx hFθ hFb (c := c) (c' := c')
      (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' h5.1 h5.2.1
      (fun x => (h5.2.2 x).trans (by linarith)) h6
    rw [hF] at h7
    exact h7
  -- the composite is its map
  let J := (P.joint L L' h21).change c b c'
  have hJr : (21 : ℝ) ≤ J.radius := le_refl (21 : ℝ)
  obtain ⟨g, hg⟩ := (hJ 42).exists_isMapOf hB hB' J hJr (a := 0) (s := 0) (by simp) (.inl rfl)
  obtain ⟨o'', ho''⟩ := P.exists_isComplexSign (L := M) (hr := hr) (d := d) (hr' := hr') (d' := d')
  have h8 := (hJ 42).areHomotopic_comp_of_isComplexSign le_rfl hB hB' J hJr
    (fun _ => P.isSmooth_pairI (L := L)) (fun _ => P.isSmooth_pairI (L := L')) ho ho' ho''
    (hF.mono fun _ => two_smul) (hF'.mono fun _ => two_smul) hg
  obtain ⟨θ', hθ'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine M) (V' := P.toLine K)
    hEθ c c'
  obtain ⟨m, hm, hgm⟩ := exists_areHomotopic_of_path (L := L) (L' := L') (K := K) (c := c)
    (c' := b) (c'' := c') (hr := hr) (d := d) (hr' := hb) (d' := e) (hr'' := hr')
    (d'' := d') (hc := hb1) (hJ 47) hB hB' (E := E) hEx hEθ (hθ'.hasSign_of_isComplexSign
      (N := hr.counted d) (N' := hr'.counted d') hEr (fun _ => P.isSmooth_pairI (L := K))
      (fun _ => P.isSmooth_pairI (L := M)) hχ ho'') (Q := Q) hQ hQc hE.symm hEb ⟨hQ1, hQ1'⟩ hB₀ hkC
    (g := g) hg
  refine ⟨m, hm, ?_⟩
  have h9 : o'' • (χ * o'') • m = χ • m := by
    rw [smul_smul, mul_comm χ, ← mul_assoc, Int.units_mul_self, one_mul]
  exact (congrArg₂ (CountedDatum.AreHomotopic (N := hr.counted d) (N' := hr'.counted d') _)
    (smul_comp_smul F F' o o' o'') h9).mp ((h8.symm.trans hgm).smul o'')

/-- **Two ways** of two short steps have the same map, up to a homotopy, if near equations keep the
allowed pairs. -/
theorem exists_areHomotopic_of_isShortMap (t : T) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, ∀ ρ₀ > 0, ∃ ρ > 0,
    ∀ {s u u' s'} {c : (P.datum s).Change} {b : (P.datum u).Change} {b' : (P.datum u').Change}
      {c' : (P.datum s').Change}, P.IsNearChange ρ c → P.IsNearChange ρ b → P.IsNearChange ρ b' →
      P.IsNearChange ρ c' → P.KeepsNear t ρ₀ n c c' → ∀ {hr : c.datum.IsRegular} {d}
        {hb : b.datum.IsRegular} {e} {hb' : b'.datum.IsRegular} {e'} {hr' : c'.datum.IsRegular} {d'}
        {F F' G G'}, P.IsShortMap t ρ hr d hb e F → P.IsShortMap t ρ hb e hr' d' F' →
        P.IsShortMap t ρ hr d hb' e' G → P.IsShortMap t ρ hb' e' hr' d' G' →
          CountedDatum.AreHomotopic (N := hr.counted d) (N' := hr'.counted d')
            {p | c.datum.IsNext c'.datum 1 η p.1 p.2} (F' ∘ₗ F) (G' ∘ₗ G) := by
  refine ⟨98, fun ρ₀ hρ₀ => ?_⟩
  borelize Y
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_isMapOf_comp P t hη hρ₀
  obtain ⟨ρ₂, hρ₂, -, h₂⟩ := exists_keeps_equation P t (m := 92) (by norm_num) hρ₀
  obtain ⟨ρ₃, hρ₃, h₃⟩ := (P.isWideControl_isNext t).exists_relation hη 92
  obtain ⟨ρ, hρ, e1, e2, e3⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ 2 * ρ ≤ ρ₂ ∧ 2 * ρ ≤ ρ₃ :=
    ⟨min ρ₁ (min (ρ₂ / 2) (ρ₃ / 2)), by positivity, min_le_left _ _,
      by linarith [(min_le_right ρ₁ _).trans (min_le_left (ρ₂ / 2) (ρ₃ / 2))],
      by linarith [(min_le_right ρ₁ _).trans (min_le_right (ρ₂ / 2) (ρ₃ / 2))]⟩
  refine ⟨ρ, hρ, ?_⟩
  intro s u u' s' c b b' c' hc hb hb' hc' hk hr d hrb e hrb' e' hr' d' F F' G G' hF hF' hG hG'
  obtain ⟨K, hKb, hK, hKF⟩ := h₁ ρ hρ e1 hc hb hc' hk hF hF'
  obtain ⟨-, -, -, hKG⟩ := h₁ ρ hρ e1 hc hb' hc' hk hG hG'
  obtain ⟨χ, hχ⟩ := P.exists_isComplexSign (L := K) (hr := hr) (d := d) (hr' := hr') (d' := d')
  obtain ⟨m, hm, hmF⟩ := hKF K hKb hK hχ
  obtain ⟨m', hm', hmG⟩ := hKG K hKb hK hχ
  -- the maps of one equation are homotopic
  let V := (P.toLine K).change c c'
  obtain ⟨Q, hQ, hQe, -, hQt⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
  have h4 : Q.equation () = V.equation 1 := hQt
  have h5 : CountedDatum.AreHomotopic (N := hr.counted d) (N' := hr'.counted d')
      {p | c.datum.IsNext c'.datum 1 η p.1 p.2} m m' := by
    refine IsMapOf.areHomotopic (K := V.core) (l := ()) (l' := ()) (by simp) V.isCompact_core
      (fun U => V.nonempty_inter_interior_core) (fun U => V.exists_time_pos)
      (SpincBundle.isFormRange_norm_le _ _ hρ) hQ.hasNecks (fun m => ?_)
      (fun z hz ζ hζ => ?_) (h4 ▸ hm) (h4 ▸ hm')
    · obtain ⟨k, hk⟩ := hQe m
      exact hk ▸ V.disjoint_core_endTerm k
    · rw [h4]
      have h5 := two_smul hζ
      have h6 := h₂ (L := K) (by norm_num [hKb]) (hK.mono (by linarith)) (hk.of_le (by norm_num))
        (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' h5.1 h5.2.1
        fun x => (h5.2.2 x).trans e2
      exact ⟨h6.mem_allowed, fun hv hs hd => h₃ (L := K) (by norm_num [hKb])
        ((hK.mono (by linarith)).of_le (by norm_num)) (hc.mono (by linarith))
        (hc'.mono (by linarith)) hr d hr' d' h5.1 h5.2.1 (fun x => (h5.2.2 x).trans e3)
        (by norm_num) hv hs hd⟩
  exact hmF.trans ((h5.smul χ).trans hmG.symm)

/-- The constant function. -/
private def rest (s : T) : TimeLine s s where
  toFun _ := s
  contDiff := contDiff_const
  bound := 1
  one_le_bound := le_rfl
  eq_left _ _ := rfl
  eq_right _ _ := rfl

/-- **Short steps from a datum to itself** have the inclusion of the chains as their map, for data
with a flat determinant line and for all data if all pairs are allowed. -/
theorem exists_areHomotopic_map_of_isShortMap (t : T) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, ∀ ρ₀ > 0,
    ∃ ρ > 0, ∀ {s} {c : (P.datum s).Change}, P.IsNearChange ρ c →
      HasFlatConnection c.datum.isLocalFrameOn c.datum.field ∨ c.allowed = univ →
        ∀ {hr : c.datum.IsRegular} {d} {X : (hr.counted d).Enlargement},
        P.KeepsNear t ρ₀ n c (c.enlarge X) → ∀ {F},
        P.IsShortMap t ρ hr d (c' := c.enlarge X) X.isRegular d F →
          CountedDatum.AreHomotopic (N := hr.counted d) (N' := X.datum)
            {p | c.datum.IsNext (c.enlarge X).datum 1 η p.1 p.2} F X.map := by
  refine ⟨46, fun ρ₀ hρ₀ => ?_⟩
  borelize Y
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_isMapOf_of_isSlow t hη hρ₀ 1 two_pos
  obtain ⟨ρ₂, hρ₂, h₂⟩ := (P.isWideControl_isNext t).exists_areHomotopic_map hη 46
  obtain ⟨ρ₃, hρ₃, hρ₃', h₃⟩ := exists_keeps_equation P t two_pos hρ₀
  obtain ⟨ρ₄, hρ₄, h₄⟩ := (P.isWideControl_isNext t).exists_areHomotopic_of_allowed hη 2
  obtain ⟨ρ, hρ, e1, e2, e3, e4⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ / 2 ∧ ρ ≤ ρ₄ :=
    ⟨min (min ρ₁ ρ₂) (min (ρ₃ / 2) ρ₄), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ, hρ, ?_⟩
  rintro s c hc hf hr d X hk F ⟨L, hLb, hL, e, he, hF⟩
  have hX : (c.enlarge X).datum.IsRegular := X.isRegular
  have hs : ‖s - t‖ ≤ ρ := by
    simpa [L.eq_left (-L.bound - 1) (by linarith)] using hL.norm_sub_le (-L.bound - 1)
  have hK (τ) : (rest s).toFun τ = s := rfl
  have hK' : (rest s).IsSlow t ρ 1 := ((rest s).isSlow_of_eq hK hs).of_le zero_le_one
  obtain ⟨e', he'⟩ := P.exists_isComplexSign (L := rest s) (hr := hr) (d := d) (hr' := hX) (d' := d)
  obtain ⟨G, hG, hFG⟩ := h₁ ρ hρ e1 (K := rest s) hLb (by norm_num [rest]) hL hK' hc
    (c' := c.enlarge X) hc (hk.of_le (by norm_num)) he he' hF
  let V := (P.toLine (rest s)).change c (c.enlarge X)
  have hB := V.bundle.isFormRange_norm_le V.core hρ
  suffices h : CountedDatum.AreHomotopic (N := hr.counted d) (N' := X.datum)
      {p | c.datum.IsNext (c.enlarge X).datum 1 η p.1 p.2} X.map (e' • e' • G) by
    have h5 : e' • e' • G = G := by rw [smul_smul, Int.units_mul_self, one_smul]
    exact hFG.trans ((congrArg (CountedDatum.AreHomotopic (N := hr.counted d) (N' := X.datum) _
      X.map) h5).mp h).symm
  obtain hf | hA := hf
  · obtain ⟨β, hβ, hβ1, hβb, h⟩ := h₂ hK (hs.trans e2) (by norm_num [rest])
    refine h (hc.mono e2) hf (hr := hr) (d := d) (X := X) (hc := P.isTame s) hB
      (fun ζ hζ x => (hζ.2.2 x).trans e2) (fun l hl => ?_) (fun ζ hζ => ?_) hG he'
    · refine hk.keeps_cylinder hK (hs.trans (by linarith)) (hc.mono (by linarith)) (P.isTame s)
        ((contDiff_const (c := 1 - l)).add (contDiff_const.mul hβ)) (fun τ => ?_) (b := 23)
        (fun τ hτ => ?_) (by norm_num)
      · have h4 := hβ1 τ
        constructor <;> nlinarith [h4.1, h4.2, hl.1, hl.2]
      · rw [hβb τ (by simpa [rest] using (by norm_num; linarith))]
        ring
    · have h5 := two_smul hζ
      exact h₃ (L := rest s) (by norm_num [rest]) (hK'.mono (by linarith)) (hk.of_le (by norm_num))
        (hc.mono (by linarith)) (c' := c.enlarge X) (hc.mono (by linarith)) hr d hX d h5.1 h5.2.1
        fun x => (h5.2.2 x).trans (by linarith)
  · exact h₄ hK (hs.trans e4) (by norm_num [rest]) (hc.mono e4) hA hB
      (fun ζ hζ x => (hζ.2.2 x).trans e4) hG he'

end FurtherProofs.MonopoleKnot.DataPath
