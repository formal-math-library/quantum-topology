import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.PlanarPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedRelabel
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentFamily
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptCrossings

/-!
# Regular stretches of a sweep

Where the projection of a bend stays in general position its crossings move continuously. Those
of the rest stay in place, the others stay switched and keep their order along the axis. So any
two drawings at the ends of such a stretch differ by an isotopy of the plane and a relabelling, and
so do the switched drawings on the opposite bend, by the switched relabelling.

## Main results

* `Link.FarArc.IsBend.switched_eq_of_continuous`;
* `Link.FarArc.IsTurnPair.fst_lt_iff_of_continuous`;
* `Link.FarArc.IsBend.exists_relabelling`.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (sin cos)

namespace Canon

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {D : LinkDiagram} {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}

/-- Crossings that move continuously through the stages stay switched or stay not switched. -/
theorem IsBend.switched_eq_of_continuous (h : F.IsBend β θ d) {s : ℝ → ℝ}
    (W : ∀ τ, D.Drawing (h.stage (s τ))) (hW : ∀ c, Continuous fun τ => (W τ).crossingPoint c)
    (x y : ℝ) : F.switched (W x) = F.switched (W y) := by
  suffices key : ∀ x y c, (W x).crossingPoint c ∈ F.restCrossings →
      (W y).crossingPoint c ∈ F.restCrossings by
    ext c
    rw [mem_switched, mem_switched]
    exact not_congr ⟨key x y c, key y x c⟩
  intro x y c hc
  set q := (W x).crossingPoint c with hq
  let A : Fin D.numCrossings → Set ℝ := fun c' => {τ | (W τ).crossingPoint c' = q}
  have hclosed : ∀ c', IsClosed (A c') := fun c' => isClosed_eq (hW c') continuous_const
  have hcover : ∀ τ, ∃ c', τ ∈ A c' := fun τ => F.exists_crossingPoint_eq (W τ) hc
  have hcompl : (A c)ᶜ = ⋃ c' ∈ {c' | c' ≠ c}, A c' := by
    ext τ
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    refine ⟨fun hτ => (hcover τ).imp fun c' h' => ⟨fun e => hτ (e ▸ h'), h'⟩, ?_⟩
    rintro ⟨c', hne, h'⟩ hτ
    exact hne ((W τ).crossingPoint_injective ((h' : _ = q).trans (hτ : _ = q).symm))
  have hopen : IsOpen (A c) := isClosed_compl_iff.1 (by
    rw [hcompl]
    exact (toFinite _).isClosed_biUnion fun c' _ => hclosed c')
  have huniv := IsClopen.eq_univ ⟨hclosed c, hopen⟩ ⟨x, hq.symm⟩
  rw [show (W y).crossingPoint c = q from (huniv ▸ mem_univ y : y ∈ A c)]
  exact hc

/-- Switched crossings that move continuously keep their order along the axis. -/
theorem IsTurnPair.fst_lt_iff_of_continuous {a b : ℝ} (hT : F.IsTurnPair a b)
    (h : F.IsBend β θ d) {s : ℝ → ℝ} (W : ∀ τ, D.Drawing (h.stage (s τ)))
    (hW : ∀ c, Continuous fun τ => (W τ).crossingPoint c) (x y : ℝ) {c c' : Fin D.numCrossings}
    (hc : c ∈ F.switched (W x)) (hc' : c' ∈ F.switched (W x)) :
    ((W x).crossingPoint c).1 < ((W x).crossingPoint c').1 ↔
      ((W y).crossingPoint c).1 < ((W y).crossingPoint c').1 := by
  rcases eq_or_ne c c' with rfl | hne
  · simp
  set f : ℝ → ℝ := fun τ => ((W τ).crossingPoint c).1 - ((W τ).crossingPoint c').1 with hf
  have hcont : Continuous f := (hW c).fst.sub (hW c').fst
  have hne0 : ∀ τ, f τ ≠ 0 := fun τ h0 => hne <| hT.crossingPoint_fst_injOn (W τ)
    (h.switched_eq_of_continuous W hW x τ ▸ hc) (h.switched_eq_of_continuous W hW x τ ▸ hc')
    (sub_eq_zero.1 h0)
  suffices key : ∀ u v, f u < 0 → f v < 0 by
    exact ⟨fun hlt => sub_neg.1 (key x y (sub_neg.2 hlt)),
      fun hlt => sub_neg.1 (key y x (sub_neg.2 hlt))⟩
  intro u v hu
  by_contra hv
  obtain ⟨τ, hτ⟩ := intermediate_value_univ u v hcont ⟨hu.le, not_lt.1 hv⟩
  exact hne0 τ hτ

namespace IsBend

variable (h : F.IsBend β θ d)

include h

/-- Through times of general position every drawing at the first time extends to drawings at all
times, with continuous crossing points and constant free components. -/
theorem exists_drawing_path {a b : ℝ} (hT : F.IsTurnPair a b) (hL : L.IsGeneric) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t t' : ℝ} (htt : t < t')
    (hclear : ∀ τ ∈ Icc t t', F.IsClear fun x => cos (θ (φ τ)) + d (φ τ) x)
    (V : D.Drawing (h.stage (φ t))) :
    ∃ W : ∀ τ : ℝ, D.Drawing (h.stage (φ (projIcc t t' htt.le τ))),
      (∀ c, (W t).crossingPoint c = V.crossingPoint c) ∧
      (∀ c, Continuous fun τ => (W τ).crossingPoint c) ∧
      ∀ τ k, (((W τ).freeCircle k).1 : ℕ) = (V.freeCircle k).1 := by
  set ψ : ℝ → ℝ := fun u => φ (t + u * (t' - t)) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hdψ : ContDiff ℝ ∞ (uncurry fun u => d (ψ u)) :=
    h.contDiff_bend.comp ((hψ.comp contDiff_fst).prodMk contDiff_snd)
  set G := F.bentFamily (h.contDiff_angle.comp hψ) hdψ fun u => h.fits (ψ u) with hGdef
  have hlink : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, G.link hu = h.stage (ψ u) :=
    fun u hu => F.link_bentFamily _ _ _ hu
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, t + u * (t' - t) ∈ Icc t t' := fun u hu =>
    ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (by linarith)), by nlinarith [hu.2]⟩
  have hgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, (G.link hu).IsGeneric := fun u hu => by
    rw [hlink]
    exact (hclear _ (hmem u hu)).isGeneric_bentLink hT hL
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨V₀, hV₀, hV₀'⟩ := LinkDiagram.Drawing.exists_of_eq
    (show G.link h₀ = h.stage (φ t) by rw [hlink]; simp [ψ]) V
  obtain ⟨W₀, hW₀, hWc, hWf⟩ :=
    CurveFamily.exists_drawing_path (F := G) zero_le_one subset_rfl hgen V₀
  let u : ℝ → Icc (0 : ℝ) 1 := fun τ =>
    ⟨((projIcc t t' htt.le τ : ℝ) - t) / (t' - t),
      div_nonneg (by linarith [(projIcc t t' htt.le τ).2.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [(projIcc t t' htt.le τ).2.2])⟩
  have hu : ∀ τ, h.stage (φ (projIcc t t' htt.le τ)) = G.link (u τ).2 := fun τ => by
    rw [hlink]
    show _ = h.stage (φ (t + ((projIcc t t' htt.le τ : ℝ) - t) / (t' - t) * (t' - t)))
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 htt.ne'), add_sub_cancel]
  choose W hW hWfree using fun τ => LinkDiagram.Drawing.exists_of_eq (hu τ) (W₀ (u τ))
  refine ⟨W, fun c => ?_, fun c => ?_, fun τ k => ?_⟩
  · rw [hW, show u t = ⟨0, h₀⟩ from Subtype.ext (by simp [u])]
    exact (hW₀ c).trans (hV₀ c)
  · refine ((hWc c).comp (Continuous.subtype_mk ?_ _)).congr fun τ => (hW τ c).symm
    exact ((continuous_subtype_val.comp continuous_projIcc).sub continuous_const).div_const _
  · rw [hWfree τ k, hWf (u τ) k, hV₀' k]

omit h in
/-- The curves of a bend move continuously with their velocities. -/
theorem continuous_bentCurve (h : F.IsBend β θ d) {p : ℝ → ℝ} (hp : Continuous p)
    (i : Fin L.numComponents) :
    (Continuous fun q : ℝ × ℝ => F.bentCurve (θ (p q.1)) (d (p q.1)) i q.2) ∧
      Continuous fun q : ℝ × ℝ => deriv (F.bentCurve (θ (p q.1)) (d (p q.1)) i) q.2 := by
  have hC := F.contDiff_bentCurve h.contDiff_angle h.contDiff_bend i
  have hq : Continuous fun q : ℝ × ℝ => (p q.1, q.2) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  exact ⟨hC.continuous.comp hq, ((contDiff_partialParam hC).continuous.comp hq).congr fun q =>
    (hasDerivAt_param (hC.differentiable (by simp) (p q.1, q.2))).deriv.symm⟩

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {φ : ℝ → ℝ}
  {t t' : ℝ}

/-- The sweep of a surface that follows a bend between two times. -/
def sweep (hφ : Continuous φ) (htt : t ≤ t')
    (hs : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ))) :
    T.Sweep t t' (h.stage (φ t)) (h.stage (φ t')) where
  le := htt
  link τ := h.stage (φ (projIcc t t' htt τ))
  component _ := Equiv.refl (Fin L.numComponents)
  final := Equiv.refl (Fin L.numComponents)
  start_eq i u := by simp [stage, bentLink]; rfl
  final_eq i := ⟨.id, fun u => by simp [stage, bentLink]; rfl⟩
  continuousOn i := (h.continuous_bentCurve
    (hφ.comp (continuous_subtype_val.comp continuous_projIcc)) i).1.continuousOn
  continuousOn_deriv i := (h.continuous_bentCurve
    (hφ.comp (continuous_subtype_val.comp continuous_projIcc)) i).2.continuousOn
  isSliceAt τ hτ := by
    rw [projIcc_of_mem htt hτ]
    exact hs τ hτ

/-- **A regular stretch**: drawings at its ends differ by an isotopy of the plane, and the
switched drawings by the switched relabelling; the switched crossings and their order correspond. -/
theorem exists_relabelling {a b : ℝ} (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    (hφ : ContDiff ℝ ∞ φ) (htt : t < t')
    (hclear : ∀ τ ∈ Icc t t', F.IsClear fun x => cos (θ (φ τ)) + d (φ τ) x)
    (hs : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
    (hs' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.neg.stage (φ τ)))
    {D' : LinkDiagram} (V : D.Drawing (h.stage (φ t))) (V' : D'.Drawing (h.stage (φ t'))) :
    ∃ M : D.Relabelling D', T.IsPlanarIsotopyPiece t t' V V' M ∧
      (∀ c ∈ F.switched V, ∀ c' ∈ F.switched V,
        ((V'.crossingPoint (M.crossing c)).1 < (V'.crossingPoint (M.crossing c')).1 ↔
          (V.crossingPoint c).1 < (V.crossingPoint c').1)) ∧
      (∀ c ∈ F.switched V, F.oddPlace V' (M.crossing c) = F.oddPlace V c) ∧
      ∃ he : F.switched V' = (F.switched V).map M.crossing.toEmbedding,
        T'.IsPlanarIsotopyPiece t t' (h.switching V rfl).drawing (h.switching V' he).drawing
          (M.switchSet (F.switched V)) := by
  obtain ⟨W, hW₀, hWc, hWf⟩ := h.exists_drawing_path hT hL hφ htt hclear V
  have hend : h.stage (φ (projIcc t t' htt.le t')) = h.stage (φ t') := by simp
  obtain ⟨V'', hV'', hV''f⟩ := LinkDiagram.Drawing.exists_of_eq hend V'
  obtain ⟨M, hMs, hMf⟩ := (W t').exists_isMatched V''
  have hM : ∀ c, (W t').crossingPoint c = V'.crossingPoint (M.crossing c) := fun c => by
    rw [← hV'', ← V''.shadow_strand (M.crossing c) true, hMs c true]
    rfl
  have hsw : ∀ τ, F.switched (W τ) = F.switched V := fun τ =>
    (h.switched_eq_of_continuous W hWc τ t).trans
      ((F.switched_map V (W t) (Equiv.refl _) hW₀).trans Finset.map_refl)
  have hlt : ∀ c ∈ F.switched V, ∀ c' ∈ F.switched V,
      ((V'.crossingPoint (M.crossing c)).1 < (V'.crossingPoint (M.crossing c')).1 ↔
        (V.crossingPoint c).1 < (V.crossingPoint c').1) := fun c hc c' hc' => by
    rw [← hM, ← hM, ← hW₀ c, ← hW₀ c']
    exact hT.fst_lt_iff_of_continuous h W hWc t' t (hsw t' ▸ hc) (hsw t' ▸ hc')
  have he : F.switched V' = (F.switched V).map M.crossing.toEmbedding := by
    rw [F.switched_map (W t') V' M.crossing fun c => (hM c).symm, hsw]
  have hodd : ∀ c ∈ F.switched V, F.oddPlace V' (M.crossing c) = F.oddPlace V c := fun c hc => by
    rw [F.oddPlace_map (W t') V' M.crossing (fun c => (hM c).symm) c, oddPlace, oddPlace, hsw]
    refine decide_eq_decide.2 (Iff.of_eq (congrArg (fun S : Finset _ => Odd S.card)
      (Finset.filter_congr fun c' hc' => ?_)))
    rw [hM, hM]
    exact hlt c' hc' c hc
  let γ := h.sweep hφ.continuous htt.le hs
  have hcp : ∀ c, ContinuousOn (fun τ => (W τ).crossingPoint c) (Icc t t') ∧
      (W t).crossingPoint c = V.crossingPoint c ∧
      (W t').crossingPoint c = V'.crossingPoint (M.crossing c) := fun c =>
    ⟨(hWc c).continuousOn, hW₀ c, hM c⟩
  have hfree : ∀ k, (∀ τ ∈ Icc t t', ((W τ).freeCircle k).1 =
      γ.component τ (V.freeCircle k).1) ∧
      ((V'.freeCircle (M.circle k)).1 : Fin L.numComponents) = γ.final (V.freeCircle k).1 :=
    fun k => ⟨fun τ _ => Fin.ext (hWf τ k), Fin.ext ((hV''f _).symm.trans
      ((congrArg Fin.val (hMf k)).trans (hWf t' k)))⟩
  refine ⟨M, ⟨γ, W, hcp, hfree⟩, hlt, hodd, he, ?_⟩
  exact LinkCobordism.isPlanarIsotopyPiece_switched γ W hcp hfree (h.switching V rfl)
    (h.switching V' he) (h.neg.sweep hφ.continuous htt.le hs') (fun τ => h.switching (W τ) (hsw τ))
    (fun _ _ _ => rfl) fun _ => rfl

end IsBend

end Link.FarArc

end Canon

end
