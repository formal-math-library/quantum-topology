import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Slices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Matched
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam

/-!
# Planar isotopy pieces of a surface

Where the slices of a surface form a moving link in general position at all times, any two
drawings of the first and last slice differ by an isotopy of the plane and a relabelling.

## Main results

* `LinkCobordism.IsSliceFamily.exists_isPlanarIsotopyPiece`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- Links with one numbering and the same curves are equal. -/
lemma Link.eq_of_curve {L M : Link} (h : M.numComponents = L.numComponents)
    (hc : ∀ i u, M.curve i u = L.curve (Fin.cast h i) u) : M = L := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  obtain ⟨m, d, _, _, _, _⟩ := M
  obtain rfl : m = n := h
  obtain rfl : d = c := funext₂ hc
  rfl

namespace LinkDiagram.Drawing

/-- A drawing carried to an equal link. -/
lemma exists_of_eq {D : LinkDiagram} {L M : Link} (h : M = L) (V : D.Drawing L) :
    ∃ W : D.Drawing M, (∀ c, W.crossingPoint c = V.crossingPoint c) ∧
      ∀ k, ((W.freeCircle k).1 : ℕ) = (V.freeCircle k).1 := by
  subst h
  exact ⟨V, fun _ => rfl, fun _ => rfl⟩

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {F : CurveFamily}

/-- Over times of general position the drawing changes by an isotopy of the plane only. -/
theorem IsSliceFamily.exists_isPlanarIsotopyPiece (hF : T.IsSliceFamily a b F)
    (hgen : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, (F.link hs).IsGeneric) {D D' : LinkDiagram}
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') (V : D.Drawing L) (V' : D'.Drawing L') :
    ∃ M : D.Relabelling D', T.IsPlanarIsotopyPiece a b V V' M := by
  obtain ⟨hab, hslice⟩ := hF
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs₀ : T.IsSliceAt a (F.link h₀) := by simpa using hslice 0 h₀
  obtain ⟨e, g, hg⟩ : ∃ (e : Fin L.numComponents ≃ Fin F.numComponents)
      (g : Fin L.numComponents → CircleReparam),
      ∀ i u, L.curve i u = (F.link h₀).curve (e i) ((g i).toFun u) := hL.exists_reparam hs₀
  set G := F.reparam e g
  have hGslice : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1,
      T.IsSliceAt (a + s * (b - a)) (G.link hs) := fun s hs =>
    (hslice s hs).of_reparam (L := G.link hs) e g fun _ _ => rfl
  have hGgen : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, (G.link hs).IsGeneric := fun s hs =>
    Link.IsGeneric.of_reparam (L := F.link hs) (M := G.link hs) (e := e.symm)
      (h := fun j => (g (e.symm j)).symm) (fun j t => by
        exact congrArg₂ (F.link hs).curve (e.apply_symm_apply j) ((g (e.symm j)).toFun_symm t))
      (hgen s hs)
  have hlink : G.link h₀ = L := Link.eq_of_curve rfl fun i u => (hg i u).symm
  obtain ⟨V₀, hV₀, hV₀'⟩ := LinkDiagram.Drawing.exists_of_eq hlink V
  obtain ⟨W, hW₀, hWc, hWf⟩ := CurveFamily.exists_drawing_path (F := G) zero_le_one subset_rfl
    hGgen V₀
  have hsb : T.IsSliceAt b (G.link h₁) := by simpa using hGslice 1 h₁
  obtain ⟨e₂, g₂, hg₂⟩ : ∃ (e₂ : Fin L'.numComponents ≃ Fin L.numComponents)
      (g₂ : Fin L'.numComponents → CircleReparam),
      ∀ i u, L'.curve i u = (G.link h₁).curve (e₂ i) ((g₂ i).toFun u) := hL'.exists_reparam hsb
  have H : ∀ i t, (G.link h₁).curve (e₂ i) ((g₂ i).toFun t) = L'.curve i t := fun i t =>
    (hg₂ i t).symm
  obtain ⟨M, hMs, hMf⟩ := (W ⟨1, h₁⟩).exists_isMatched (V'.reparam H)
  let p : ℝ → Icc (0 : ℝ) 1 := fun τ => projIcc 0 1 zero_le_one ((τ - a) / (b - a))
  have hp : Continuous p := continuous_projIcc.comp (by fun_prop)
  have hpa : p a = ⟨0, h₀⟩ := by simp [p]
  have hpb : p b = ⟨1, h₁⟩ := by simp [p, sub_ne_zero.2 hab.ne']
  let C : Fin G.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q =>
    !₂[(G.plane i q).1, (G.plane i q).2, G.height i q]
  have hC : ∀ i, ContDiff ℝ ∞ (C i) := fun i => by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [(G.contDiff_plane i).fst, (G.contDiff_plane i).snd, G.contDiff_height i]
  let γ : T.Sweep a b L L' :=
    { le := hab.le
      link := fun τ => G.link (p τ).2
      component := fun _ => Equiv.refl (Fin L.numComponents)
      final := e₂.symm
      start_eq := fun i u => by
        show (G.link (p a).2).curve i u = _
        rw [show (G.link (p a).2).curve i u = C i ((p a).1, u) from rfl, hpa]
        exact (hg i u).symm
      final_eq := fun i => ⟨(g₂ (e₂.symm i)).symm, fun u => by
        rw [hg₂, e₂.apply_symm_apply]
        simp only [CircleReparam.symm, CircleReparam.toFun_symm]
        show _ = (G.link (p b).2).curve i u
        rw [show (G.link (p b).2).curve i u = C i ((p b).1, u) from rfl, hpb]
        rfl⟩
      continuousOn := fun i => ((hC i).continuous.comp
        ((continuous_subtype_val.comp (hp.comp continuous_fst)).prodMk
          continuous_snd)).continuousOn
      continuousOn_deriv := fun i => (((contDiff_partialParam (hC i)).continuous.comp
        ((continuous_subtype_val.comp (hp.comp continuous_fst)).prodMk continuous_snd)).congr
          fun q => (hasDerivAt_param ((hC i).differentiable (by simp) _)).deriv.symm).continuousOn
      isSliceAt := fun τ hτ => by
        have hmem : (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hτ.1]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hτ.2])⟩
        convert hGslice _ (p τ).2 using 1
        rw [show (p τ).1 = (τ - a) / (b - a) by simp [p, projIcc_of_mem _ hmem],
          div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
        ring }
  refine ⟨M, γ, fun τ => W (p τ), fun c => ⟨((hWc c).comp hp).continuousOn, ?_, ?_⟩,
    fun k => ⟨fun τ _ => (hWf _ k).trans (Fin.ext (hV₀' k)), ?_⟩⟩
  · show (W (p a)).crossingPoint c = _
    rw [hpa]
    exact (hW₀ c).trans (hV₀ c)
  · show (W (p b)).crossingPoint c = _
    rw [hpb, ← LinkDiagram.Drawing.crossingPoint_reparam V' H]
    exact congrArg (fun q => (G.link h₁).shadow q.1 q.2) (hMs c true).symm
  · show _ = e₂.symm _
    rw [Equiv.eq_symm_apply]
    exact (hMf k).trans ((hWf _ k).trans (Fin.ext (hV₀' k)))

end LinkCobordism

end Canon
