import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Projection
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Invariance
import Canon.Other.Proofs.Lemmas.Skein.Slide.AffineBands

/-!
# The parallels of a closed braid are the closure of its block cable

A word of a labelled closure, cabled by the numbers of parallels of the components at its
positions, has the parallels along the framings as labelled closure, each framed by the framing.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.exists_blockCable`
-/

noncomputable section

open Set Filter
open scoped Topology Manifold

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L M : Link}

/-- A parallel of a drawn component, drawn with the cable, has the self-writhe of the component
as blackboard framing number. -/
theorem Drawing.framingNumber_blackboard_parallel (W : D.Drawing L) {j : D.Component → ℕ}
    (eM : W.Parallels j ≃ Fin M.numComponents) (V : (D.cable j).Visits M)
    (hV : ∀ x, (V.strand x).1 = eM (W.parallelOf (D.cableVisitAt j x))) (p : W.Parallels j) :
    (M.blackboard V.generic.immersed).framingNumber (eM p) =
      (L.blackboard W.generic.immersed).framingNumber p.1 := by
  classical
  obtain ⟨i, k⟩ := p
  rw [V.framingNumber_blackboard, W.toVisits.framingNumber_blackboard]
  refine (D.sum_cable j (g := fun c x => if ((W.strand (c, true)).1 = i ∧ (x.2 : ℕ) = k) ∧
    ((W.strand (c, false)).1 = i ∧ (x.1 : ℕ) = k) then D.sign c else 0) fun c x => ?_).trans ?_
  · have hiff : ∀ b : Bool, (V.strand (D.cableNumbering j ⟨c, x⟩, b)).1 = eM ⟨i, k⟩ ↔
        (W.strand (c, b)).1 = i ∧ ((if b then (x.2 : ℕ) else x.1) = k) := by
      intro b
      rw [hV, eM.apply_eq_iff_eq]
      have hat : D.cableVisitAt j (D.cableNumbering j ⟨c, x⟩, b) =
          D.cableVisitEquiv j (⟨c, x⟩, b) := by
        simp [cableVisitAt]
      rw [hat]
      constructor
      · intro h
        exact ⟨(by cases b <;> exact congrArg Sigma.fst h), by
          have := congrArg (fun p : W.Parallels j => (p.2 : ℕ)) h
          cases b <;> exact this⟩
      · rintro ⟨h₁, h₂⟩
        cases b <;> exact parallels_ext h₁ h₂
    have h₁ := hiff true
    have h₂ := hiff false
    simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
    simp only [h₁, h₂, D.sign_cable j]
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (W.strand (c, true)).1 = i ∧ (W.strand (c, false)).1 = i
    · have hb : ∀ b, (k : ℕ) < D.strandCopies j (c, b) := fun b => by
        rw [W.strandCopies_eq]
        cases b
        · exact k.isLt.trans_le (le_of_eq (by rw [h.2]))
        · exact k.isLt.trans_le (le_of_eq (by rw [h.1]))
      rw [if_pos h, Fintype.sum_eq_single (⟨k, hb false⟩, ⟨k, hb true⟩)]
      · rw [if_pos ⟨⟨h.1, rfl⟩, h.2, rfl⟩]
      · intro x hx
        exact if_neg fun hx' => hx (Prod.ext (Fin.ext hx'.2.2) (Fin.ext hx'.1.2))
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun x _ => if_neg fun hx => h ⟨hx.1.1, hx.2.1⟩

end LinkDiagram

namespace BraidGroup

open BraidWord LinkDiagram

/-- A word of a labelled closure whose block cable by any numbers of parallels is drawn on the
parallels, framed by the framing, the position in place `k` of a block on the parallel that is
`k`-th from the other side. So the parallels are labelled closures of the cable. -/
theorem IsLabelledClosure.exists_blockCable {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink}
    {f : Fin n → Fin F.numComponents} (h : IsLabelledClosure β F f) :
    ∃ w : BraidWord n, ofWord w = β ∧ ∀ q : Fin F.numComponents → ℕ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (G : SpatialFramedLink)
        (e : (Σ i, Fin (q i)) ≃ Fin G.numComponents),
        (∀ p, G.curve (e p) = parallelCurve F.curve F.framing ε p) →
        (∀ p, G.framing (e p) = F.framing p.1) →
          ∃ (M : Link) (hg : M.IsGeneric)
            (strand : Fin (w.blockCable (q ∘ f)).closureDiagram.numCrossings × Bool →
              Fin M.numComponents × ℝ) (e' : Fin M.numComponents ≃ Fin G.numComponents),
            (w.blockCable (q ∘ f)).closureDiagram.IsProjectionVia M strand ∧
              (w.blockCable (q ∘ f)).LabelsPositions M strand (e'.symm ∘ fun P =>
                e ⟨f (finSigmaFinEquiv.symm P).1, (finSigmaFinEquiv.symm P).2.rev⟩) ∧
              (M.blackboard hg.immersed).IsIsotopicVia G e' := by
  obtain ⟨w, hw, L, hg, strand, ef, hs, hf, he⟩ := h
  refine ⟨w, hw, fun q => ?_⟩
  obtain ⟨hinj, hrange, hc, hedge, hfree⟩ := hs
  let W : w.closureDiagram.Drawing L :=
    ⟨⟨hg, strand, hinj, hrange, fun c => (hc c).1, fun c => (hc c).2.1, fun c => (hc c).2.2,
      hedge, hfree⟩, ((Finite.equivFin _).trans (finCongr hfree.symm)).symm⟩
  let j : w.closureDiagram.Component → ℕ := (q ∘ ef) ∘ W.componentEquiv
  filter_upwards [W.eventually_exists_visits j,
    (L.blackboard hg.immersed).eventually_exists_isParallelLink (q ∘ ef),
    he.eventually_parallel_via q, F.eventually_framingNumber_parallel q]
    with ε hvis ⟨M, eM, hM⟩ hiso hnum G e hGc hGf
  let r : W.Parallels j ≃ Σ i : Fin L.numComponents, Fin ((q ∘ ef) i) :=
    Equiv.sigmaCongrRight fun i => finCongr (by simp [j])
  obtain ⟨V, hV⟩ := hvis M (r.trans eM) fun p => hM (r p)
  obtain ⟨strand', hproj, hlab, -⟩ := exists_isProjectionVia_blockCable W hf
    (j := j) (s := q ∘ f) (fun p => by simp [j]) (r.trans eM) V hV
  set e' := eM.symm.trans ((ef.sigmaCongrLeft (β := fun l => Fin (q l))).trans e) with he'
  refine ⟨M, V.generic, strand', e', hproj, ?_, ?_⟩
  · convert hlab using 1
    funext P
    rw [Function.comp_apply, Equiv.symm_apply_eq]
    obtain ⟨p, i⟩ := finSigmaFinEquiv.symm P
    refine Eq.trans (congrArg e ?_) (congrArg (fun y => e (ef.sigmaCongrLeft y))
      (eM.symm_apply_apply _)).symm
    refine Sigma.ext (ef.apply_symm_apply (f p)).symm ?_
    refine (Fin.heq_ext_iff (congrArg q (ef.apply_symm_apply (f p)).symm)).2 ?_
    rfl
  · obtain ⟨ψ, g, hψ⟩ := hiso M G.toLink eM e hM hGc
    refine SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F :=
        M.blackboard V.generic.immersed)
      e' ψ g hψ fun a => ?_
    obtain ⟨⟨i, k⟩, rfl⟩ := (r.trans eM).surjective a
    rw [W.framingNumber_blackboard_parallel (r.trans eM) V hV]
    exact ((congrArg G.framingNumber (congrArg (fun y => e (ef.sigmaCongrLeft y))
      (eM.symm_apply_apply _))).trans (hnum G e hGc hGf _)).trans
        (SpatialFramedLink.IsIsotopicVia.framingNumber_eq he i)

end BraidGroup

end Canon
