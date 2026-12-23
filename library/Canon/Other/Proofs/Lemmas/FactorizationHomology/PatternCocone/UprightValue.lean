import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscLift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MergeValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValuePaths

/-!
# The value along paths of upright pairs

Along a path on which the position and the principal logarithm of the framing of the first point
move continuously, the value of the upright pairs is that of the families without the points above,
at the merged labels.

## Main results

* `Canon.GluingPattern.patternValue_uprightPath`
-/

open CategoryTheory MonoidalCategory Complex Set Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- Naturality of the merged value on a map of the interval. -/
theorem map_upright_comp_mergeValue (f : C(I, P.PointFamily (r + 1)))
    (hp : Continuous fun t => P.position ((f t).point 0))
    (hl : Continuous fun t => log ((f t).framing 0)) (g : C(I, ℝ))
    (hg : ∀ t, P.IsUprightLength (f t) (g t)) {x y : I}
    (u : FundamentalGroupoid.mk x ⟶ ⟨y⟩) :
    (patternValue J hJ (r + 2)).map ((FundamentalGroupoid.map
        ⟨fun t => P.upright (f t) (g t) (hg t),
          P.continuous_upright f.continuous hp g.continuous hg⟩).map u) ≫
        (mergeValue hJ (f y) (hg y)).hom =
      (mergeValue hJ (f x) (hg x)).hom ≫ Functor.whiskerLeft (DiscTuple.merge A r)
        ((patternValue J hJ (r + 1)).map ((FundamentalGroupoid.map f).map u)) := by
  let U₂ : C(I, P.PointFamily (r + 2)) := ⟨fun t => P.upright (f t) (g t) (hg t),
    P.continuous_upright f.continuous hp g.continuous hg⟩
  let F := FundamentalGroupoid.map U₂ ⋙ patternValue J hJ (r + 2)
  let G := FundamentalGroupoid.map f ⋙ patternValue J hJ (r + 1) ⋙
    (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r)
  let U : I → Set I := fun x => f ⁻¹' interior (P.moveNhd (f x)) ∩
    U₂ ⁻¹' interior (P.moveNhd (U₂ x)) ∩
      {y | dist (P.position ((f y).point 0)) (P.position ((f x).point 0)) < 1 / 2 ∧
        dist (log ((f y).framing 0)) (log ((f x).framing 0)) < Real.pi / 2}
  have hU : ∀ x, U x ∈ 𝓝 x := fun x => by
    refine inter_mem (inter_mem
      (f.continuous.continuousAt.preimage_mem_nhds
        (interior_mem_nhds.2 (P.moveNhd_mem_nhds (f x))))
      (U₂.continuous.continuousAt.preimage_mem_nhds
        (interior_mem_nhds.2 (P.moveNhd_mem_nhds (U₂ x))))) ?_
    have h₁ := (hp.tendsto x).eventually (Metric.ball_mem_nhds _ (one_half_pos (α := ℝ)))
    have h₂ := (hl.tendsto x).eventually (Metric.ball_mem_nhds _ (half_pos Real.pi_pos))
    exact (h₁.and h₂).mono fun y hy => ⟨hy.1, hy.2⟩
  have h : ∀ (x y : I) (q : Path x y), range q ⊆ U x →
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) ≫
          (mergeValue hJ (f y) (hg y)).hom =
        (mergeValue hJ (f x) (hg x)).hom ≫
          G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) := by
    intro x y q hq
    obtain ⟨⟨hy, hy₂⟩, hd, hd'⟩ := hq ⟨1, q.target⟩
    have h0 : P.jumps (f x) (f y) 0 = none := jumps_eq (interior_subset hy) (o := none) trivial
      (lt_of_lt_of_le hd (by linarith [(P.isRadius_radius (f x)).le_quarter]))
    have ha : |arg ((f y).framing 0) - arg ((f x).framing 0)| < Real.pi / 2 := by
      have := abs_im_le_norm (log ((f y).framing 0) - log ((f x).framing 0))
      rw [sub_im, log_im, log_im, ← dist_eq_norm] at this
      exact this.trans_lt hd'
    have ht : turnCount ((f x).framing 0) ((f y).framing 0) = 0 :=
      turnCount_eq_zero ((f x).2.2 0)
        (((interior_subset hy) 0).2.trans_le (by linarith [norm_nonneg ((f x).framing 0)])) ha
    have e : F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) =
        (moveValue J (U₂ x) (U₂ y)).hom :=
      patternValue_map_short J hJ (q.map U₂.continuous) fun z ⟨t, ht⟩ =>
        ht ▸ (hq ⟨t, rfl⟩).1.2
    have e' : G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk q) =
        Functor.whiskerLeft (DiscTuple.merge A r) (moveValue J (f x) (f y)).hom :=
      congrArg (Functor.whiskerLeft (DiscTuple.merge A r))
        (patternValue_map_short J hJ (q.map f.continuous) fun z ⟨t, ht⟩ =>
          ht ▸ (hq ⟨t, rfl⟩).1.1)
    rw [e, e']
    exact congrArg Iso.hom
      (moveValue_upright J (hg x) (hg y) (interior_subset hy) (interior_subset hy₂) h0 ht)
  exact (natTransOfShortPaths (F := F) (G := G) U hU
    (fun t => (mergeValue hJ (f t) (hg t)).hom) h).naturality u

/-- The value along a path of upright pairs. -/
theorem patternValue_uprightPath {c c' : P.PointFamily (r + 1)} {ε ε' : ℝ} (q : Path c c')
    (hp : Continuous fun t => P.position ((q t).point 0))
    (hl : Continuous fun t => log ((q t).framing 0)) (g : Path ε ε')
    (hg : ∀ t, P.IsUprightLength (q t) (g t)) (h : P.IsUprightLength c ε)
    (h' : P.IsUprightLength c' ε') :
    (patternValue J hJ (r + 2)).map (pathHom (P.uprightPath q hp g hg h h')) ≫
        (mergeValue hJ c' h').hom =
      (mergeValue hJ c h).hom ≫
        Functor.whiskerLeft (DiscTuple.merge A r)
          ((patternValue J hJ (r + 1)).map (pathHom q)) := by
  obtain ⟨f, rfl, rfl⟩ := q
  obtain ⟨g, rfl, rfl⟩ := g
  exact map_upright_comp_mergeValue hJ f hp hl g hg
    (Path.Homotopic.Quotient.mk ⟨ContinuousMap.id I, rfl, rfl⟩)

end Canon.GluingPattern

end
