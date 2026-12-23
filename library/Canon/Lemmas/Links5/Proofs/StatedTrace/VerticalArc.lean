/-
Vertical arcs given by framed curves and by bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Class
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Vertical arcs given by framed curves and by bands

An arc over an embedded arc of a surface which is framed upwards is the core of a band made of
vertical segments.

## Main results

* `Links5.isTangleGerm_uprightBand`: the bands of vertical segments along such arcs.
* `Links5.exists_isVerticalArc`: a vertical arc of framed curves is thickened by a vertical arc of
  bands, read from either of its ends.
-/

open Set Canon Skein
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The band of vertical segments along a curve. -/
def uprightBand (γ : ℝ → FramedPoint F) (p : ℝ × ℝ) : F × ℝ :=
  ((γ p.1).proj.1, (γ p.1).proj.2 + p.2)

theorem bandWidth_uprightBand (γ : ℝ → FramedPoint F) (t : ℝ) :
    bandWidth (uprightBand γ) t = (0, 1) := by
  have h : HasDerivAt (fun s => (uprightBand γ (t, s)).2) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (γ t).proj.2
  exact (bandWidth_of_vertical (fun _ => rfl) h.differentiableAt).trans (Prod.ext rfl h.deriv)

theorem uprightBand_zero (γ : ℝ → FramedPoint F) (t : ℝ) : uprightBand γ (t, 0) = (γ t).proj :=
  Prod.ext rfl (add_zero _)

/-- An upward framing is on the side of the unit vector pointing upwards. -/
theorem isBeside_upward {u v : EuclideanSpace ℝ (Fin 2) × ℝ} (h : LinearIndependent ℝ ![u, v])
    (hv : ∃ c > (0 : ℝ), v = (0, c)) : IsBeside u v (0, 1) := by
  obtain ⟨c, hc, rfl⟩ := hv
  have := (isBeside_self.2 h).smul_right (inv_pos.2 hc)
  rwa [Prod.smul_mk, smul_zero, smul_eq_mul, inv_mul_cancel₀ hc.ne'] at this

variable [IsManifold (𝓡∂ 2) ∞ F]

theorem contMDiffOn_uprightBand {γ : ℝ → FramedPoint F} {R : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ R) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (uprightBand γ) (R ×ˢ univ) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ => (γ p.1).proj)
      (R ×ˢ univ) := (Bundle.contMDiff_proj _).comp_contMDiffOn
    (hγ.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ => (γ p.1).proj.2 + p.2)
      (R ×ˢ univ) := (contMDiff_snd.comp_contMDiffOn h).add contDiff_snd.contMDiff.contMDiffOn
  exact (contMDiff_fst.comp_contMDiffOn h).prodMk h2

/-- **Bands of vertical segments.**  The bands of vertical segments along arcs which form a tangle
and are framed upwards are a germ of a tangle. -/
theorem isTangleGerm_uprightBand {m : ℕ} {loop : Fin 0 → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (hv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (arc j t).vector = (0, c)) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i : Fin 0 => i.elim0)
      fun j => uprightBand (arc j) := by
  have hl : (fun i : Fin 0 => coreFrame (F := F) i.elim0) = loop := funext fun i => i.elim0
  refine isTangleGerm_of_coreFrame
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (fun j => contMDiffOn_uprightBand (h.smooth j))
    (fun j t ht s => h.arc_interior j t ht) (fun _ _ _ => rfl)
    (isTangleBand_reframe h (hl ▸ h.loops) (fun i => i.elim0)
      (fun j => ?_) (fun j t _ => uprightBand_zero (arc j) t) (fun j t ht => ?_)
      fun j b => ⟨1, one_pos, bandWidth_uprightBand _ _⟩)
  · have hc := contMDiffOn_coreFrame (uniqueDiffOn_Icc zero_lt_one)
      (B := fun _ => uprightBand (arc j)) ((contMDiffOn_uprightBand (h.smooth j)).comp
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    exact hc.comp (f := fun t => ((0 : ℝ), t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨trivial, ht⟩
  · rw [show (coreFrame (uprightBand (arc j)) t).vector = (0, 1) from bandWidth_uprightBand _ _]
    exact (isBeside_upward (h.independent j t ht) (hv j t ht)).right

/-- **Vertical arcs.**  A vertical arc given by a framed curve is the core of a vertical band. -/
theorem exists_isVerticalArc {S : MarkedSurface} {α : Canon.Skein.StatedTangle S.punctured}
    (hα : α.toTangle.IsVerticalArc) {p q : α.End} (hpq : p ≠ q) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) S.punctured, Thickens α K ∧
      K.IsVerticalArc (α.endPoint p).proj (α.endPoint q).proj (α.state p) (α.state q) := by
  obtain ⟨⟨n, m, loop, arc, hb⟩, σ⟩ := α
  obtain ⟨hn, hm, hv⟩ := hα
  dsimp only at hn hm hv
  subst hn hm
  have hg := isTangleGerm_uprightBand hb fun j => (hv j).2
  obtain ⟨w, hw, h⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have hp := h 0 ⟨le_rfl, zero_le_one⟩ w hw le_rfl
  have ha : IsAlong loop arc (fun i : Fin 0 => i.elim0) fun j => uprightBand (arc j) :=
    ⟨fun i => i.elim0, fun j t _ => uprightBand_zero (arc j) t, fun i => i.elim0,
      fun j t ht => by
        rw [bandWidth_uprightBand]
        exact isBeside_upward (hb.independent j t ht) ((hv j).2 t ht)⟩
  refine ⟨StatedTangle.ofParam hp fun j b => σ (j, b), ⟨_, _, hp, ha.thinBand hg hw, rfl⟩, ?_⟩
  have e1 : thinBand w (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S.punctured × ℝ)) =
      fun i => i.elim0 := funext fun i => i.elim0
  have e2 : thinBand w (fun j => uprightBand (arc j)) =
      fun _ => thinBand w (fun j => uprightBand (arc j)) 0 :=
    funext fun j => by rw [Subsingleton.elim j 0]
  have e3 : (fun j b => σ (j, b)) =
      fun (_ : Fin 1) b => bif b then σ (0, true) else σ (0, false) := by
    funext j b
    obtain rfl := Subsingleton.elim j 0
    cases b <;> rfl
  have key : (StatedTangle.ofParam hp fun j b => σ (j, b)).IsVerticalArc (arc 0 0).proj
      (arc 0 1).proj (σ (0, false)) (σ (0, true)) := by
    refine ⟨thinBand w (fun j => uprightBand (arc j)) 0, e1 ▸ e2 ▸ hp, ?_, fun t _ s _ => rfl,
      fun t _ s _ s' _ hs => ?_, (hv 0).1, ?_, ?_⟩
    · show (bandSystemSet _ _, bandEnds _ _) = _
      rw [e1, e3, e2]
    · simpa [thinBand_apply, uprightBand] using mul_lt_mul_of_pos_left hs hw
    all_goals rw [thinBand_apply, mul_zero, uprightBand_zero]
  obtain ⟨i, b⟩ := p
  obtain ⟨j, b'⟩ := q
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  cases b <;> cases b'
  exacts [absurd rfl hpq, key, key.symm, absurd rfl hpq]

end Links5
