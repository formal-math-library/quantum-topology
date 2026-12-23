import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Assembly
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CuspMove
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MoveEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TangencyMove
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TripleMove

/-!
# The events of a fine surface and its movie

At each singular time of a fine surface a window of time can be changed so that it is swept out by
a short movie with one step of the event. So an isotopy fixed near the ends carries the surface to
one with a movie.

## Main results

* `LinkCobordism.IsFine.hasEventMove`;
* `LinkCobordism.IsFine.exists_isotopic_movie`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A cusp of the moving slices of a fine surface has an event move. -/
theorem IsFine.hasEventMove_of_isCuspAt (hT : T.IsFine) {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht : a + s₀ * (b - a) ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ}
    (h : F.IsCuspAt s₀ x) : T.HasEventMove (a + s₀ * (b - a)) := by
  have hs₀' := Ioo_subset_Icc_self hs₀
  set x₀ := F.plane x.1 (s₀, x.2) with hx₀
  have hshadow : ∀ (i : Fin F.numComponents) (t : ℝ),
      (F.link hs₀').shadow i t = F.plane i (s₀, t) :=
    fun i t => congrFun (CurveFamily.link_shadow hs₀' i) t
  have hgen : T.IsGenericOver (a + s₀ * (b - a)) {x₀}ᶜ := by
    refine (hF.2 s₀ hs₀').isGenericOver (fun (i : Fin F.numComponents) t hU h0 => ?_)
      (fun (p q : Fin F.numComponents × ℝ) hne he _ => ?_)
      fun (p q r : Fin F.numComponents × ℝ) he he' _ => ?_
    · rw [CurveFamily.deriv_link_shadow] at h0
      refine hU ?_
      rw [hshadow i t, hx₀]
      exact CurveFamily.plane_eq_of_sameParam (h.sameParam (i, t) h0) s₀
    · intro h0
      refine h.cross_ne p q ⟨(CurveFamily.link_shadow_eq_iff hs₀' p q).1 he, hne⟩ ?_
      rwa [CurveFamily.deriv_link_shadow, CurveFamily.deriv_link_shadow] at h0
    · by_contra hcon
      rw [not_or, not_or] at hcon
      exact hcon.2.2 (h.noTriple p q r
        ⟨(CurveFamily.link_shadow_eq_iff hs₀' p q).1 he, hcon.1⟩
        ⟨(CurveFamily.link_shadow_eq_iff hs₀' p r).1 he', hcon.2.1⟩)
  -- no component is a point
  have hout : ∀ i, ∃ u, F.plane i (s₀, u) ≠ x₀ := fun i => by
    by_contra! hcon
    have hzero : ∀ u, partialParam (F.plane i) (s₀, u) = 0 := fun u =>
      (F.hasDerivAt_plane i s₀ u).unique
        ((hasDerivAt_const u x₀).congr_of_eventuallyEq (Eventually.of_forall hcon))
    obtain ⟨-, k, hk⟩ := h.sameParam (i, x.2 + 1 / 2) (hzero _)
    simp only at hk
    have h₁ : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
    have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₁ h₂
    omega
  choose u hu using hout
  -- the strand is elsewhere a quarter of a period before and after the cusp
  have hside : ∀ d : ℝ, |d| = 1 / 4 → F.plane x.1 (s₀, x.2 + d) ≠ x₀ := fun d hd e =>
    h.not_isMeeting (x.1, x.2 + d) ⟨e.symm, fun ⟨_, k, hk⟩ => by
      have hk' : d = k := by simp only at hk; linarith
      rw [hk'] at hd
      norm_cast at hd
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · rw [abs_of_neg hk0] at hd
        have : (1 : ℝ) ≤ (-k : ℤ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -k)
        linarith
      · simp [hk0] at hd
      · rw [abs_of_pos hk0] at hd
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        linarith⟩
  refine hT.hasEventMove_of_moves hF hs₀ ht x₀ hgen (fun i => ⟨u i, hu i⟩) ?_
  filter_upwards [h.eventually_notMem_roundDisc hs₀,
    eventually_all.2 fun i => eventually_notMem_roundDisc (hu i),
    eventually_notMem_roundDisc (hside (-(1 / 4)) (by norm_num)),
    eventually_notMem_roundDisc (hside (1 / 4) (by norm_num)),
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)]
    with r hplaces hu' hlo hhi (hr : 0 < r) e he he' hsnd hfix hrest
  have hW : IsOpen (openRoundDisc x₀ (r / 2)) := isOpen_lt (by fun_prop) continuous_const
  have hmem : ∀ ρ, 0 < ρ → x₀ ∈ openRoundDisc x₀ ρ := fun ρ hρ => by
    show (x₀.1 - x₀.1) ^ 2 + (x₀.2 - x₀.2) ^ 2 < ρ ^ 2
    simpa using pow_pos hρ 2
  have happly := fun (i : Fin F.numComponents) (t : ℝ) =>
    (F.image_apply_eq he he' hsnd hfix i (q := (s₀, t)) (Or.inl rfl)).1
  refine fun δ hδ => Exists.elim
    ((h.image he he' hsnd hW hfix (hmem _ (half_pos hr))).exists_drawn_move hs₀
      (U := openRoundDisc x₀ r) (isOpen_lt (by fun_prop) continuous_const) ?_
      (fun (p q : Fin F.numComponents × ℝ) hpq => ?_)
      (fun (i : Fin F.numComponents) => ⟨u i, ?_⟩) (ρ := 1 / 4) (by norm_num) le_rfl ?_ ?_ δ hδ)
    fun s ⟨s', hs, hs', D, D', V, V', h₁, h₂, h₃, h₄, hM⟩ => ⟨s, s', hs, hs', D, D', V, V',
      h₁, h₂, h₃, h₄, hM.imp (fun ⟨M, _, _, hM, _⟩ => ⟨.one M, hM⟩)
        fun ⟨M, _, _, hM, _⟩ => ⟨.one M, hM⟩⟩
  · rw [happly]
    exact hmem r hr
  · refine (happly p.1 p.2).symm ▸ ?_
    exact fun hc => hplaces p q ((F.isMeeting_image he he' hsnd hfix p q).1 hpq)
      (closure_openRoundDisc_subset x₀ r hc)
  · exact (happly i (u i)).symm ▸ fun hc => hu' i (closure_openRoundDisc_subset x₀ r hc)
  · rw [happly, happly, sub_eq_add_neg]
    exact ⟨fun hc => hlo (closure_openRoundDisc_subset x₀ r hc),
      fun hc => hhi (closure_openRoundDisc_subset x₀ r hc)⟩
  · have h₀ := hrest.self_of_nhds hs₀'
    exact hrest.mono fun s hs hsI => (hs hsI).trans h₀.symm

/-- Every singular time of a fine surface has an event move. -/
theorem IsFine.hasEventMove (hT : T.IsFine) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsing : ¬ T.IsGenericOver t univ) : T.HasEventMove t := by
  rcases hT.event t ht hsing with
    ⟨p, rfl, hcrit, hvert, halone, hgen⟩ | ⟨a, b, F, s, hF, hs, rfl, hev⟩
  · exact hasEventMove_of_isNondegenerateCriticalPoint hcrit hvert halone hgen
  · have ht' : a + s * (b - a) ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun h => hsing (h ▸ hT.generic_zero),
        ht.2.lt_of_ne fun h => hsing (h.symm ▸ hT.generic_one)⟩
    rcases hev with ⟨x, h⟩ | ⟨x, y, h⟩ | ⟨x, y, z, h⟩
    exacts [hT.hasEventMove_of_isCuspAt hF hs ht' h, hT.hasEventMove_of_isTangencyAt hF hs ht' h,
      hT.hasEventMove_of_isTripleAt hF hs ht' h]

/-- A fine surface is isotopic, by an isotopy fixed near the ends, to one with a movie between any
drawings of its ends. -/
theorem IsFine.exists_isotopic_movie (hT : T.IsFine) :
    ∃ T' : LinkCobordism L₀ L₁, T.IsIsotopicRelCollars T' ∧
      ∀ (D D' : LinkDiagram) (V : D.Drawing L₀) (V' : D'.Drawing L₁),
        Nonempty (LinkHomology.Movie T' 0 V 1 V') :=
  let ⟨T', hTT', hT'⟩ := T.exists_movie_of_hasEventMove hT.generic_zero hT.generic_one hT.finite
    fun _ ht hsing => hT.hasEventMove ht hsing
  ⟨T', hTT', fun _ _ V V' => hT'.nonempty_movie V V'⟩

end Canon.LinkCobordism
