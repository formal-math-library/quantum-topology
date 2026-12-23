/-
Bend morphisms of two vertices with the same circles over different marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendSurfaces

/-!
# Bend morphisms and marked surfaces

The identifications of the objects of one pair of families over two marked surfaces carry the bend
morphisms to each other. Along a family of marked surfaces near a given one there are regular paths
that can be joined, so the bend morphisms correspond locally. The cone of a marked surface joins it
to the given surface.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.eventually_hasCommonBend`: surfaces near a given one.
* `RefinedNotions.SignedNaturality.NeckTheory.hasCommonBend_surface`: two surfaces.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} (hS' : DependsOnCircles S')
  (H' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
    X.Carries (E := N.model hc) m S' Q' a₀' b₀' S' Q' a₀' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}

/-- **The paths of a family near one surface** have common bend morphisms. -/
theorem eventually_hasCommonBend (hu : u.IsGood N) {X : ℝ → MarkedSurface E.Surface}
    (hX : IsSurfaceFamily univ fun t => (X t).map) (hK : ∀ t, N.IsKeptBy (X t)) (t₀ : ℝ) :
    ∃ J : ∀ t, LowPath u.path.1 3 u.gens (X t),
      ∀ᶠ t in 𝓝 t₀, B.HasCommonBend hQ hR hB hQ' hR' v (u.over (J t₀)) (u.over (J t)) := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨J, hJ⟩ := exists_lowPath_family (D := withCircles u.isLower u.isUpper u.crosses)
    (A := u.path.1) (p := 3) (S := u.gens) (by norm_num) ENNReal.ofNat_ne_top
    hs.choose_spec.one (fun x hx y h => (hS.1 x y h).1 hx) hS.2 hX t₀
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 hJ
  refine ⟨J, ?_⟩
  filter_upwards [ball_mem_nhds t₀ hδ] with t ht
  set γ : ℝ → ℝ := fun s => t₀ + Real.smoothTransition s * (t - t₀) with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hγb : ∀ s, γ s ∈ ball t₀ δ := fun s => by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht ⊢
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht
  have key : ∀ a b, a = t₀ → b = t →
      B.HasCommonBend hQ hR hB hQ' hR' v (u.over (J a)) (u.over (J b)) →
        B.HasCommonBend hQ hR hB hQ' hR' v (u.over (J t₀)) (u.over (J t)) := by
    rintro _ _ rfl rfl h
    exact h
  exact key (γ 0) (γ 1) (by simp [hγ]) (by simp [hγ]) fun _ _ _ _ hg hg' =>
    (IsBendHom.comp_vertexIso_curve hQ hR (Y := fun s => X (γ s)) (q := fun s => J (γ s)) (s := 0)
      (t := 1) (fun s => hJ (γ s) (hγb s) (fun r => γ (s + r))
        (hγs.comp (contDiff_const.add contDiff_id)) (by rw [add_zero])) (fun s => hK _) hg').eq hg

include H hS' H' in
/-- **Other surfaces.**  The identification of two vertices with the same circles over different
marked surfaces carries the bend morphism of the one to that of the other. -/
theorem hasCommonBend_surface (hL : IsShrunkCoordinate N.coord L.coord (1 / 32))
    {Z : MarkedSurface E.Surface} {q : CirclePath S u.isLower u.isUpper u.crosses Z}
    (hu : u.IsGood L) (hw : CircleVertex.IsGood L { u with surface := Z, path := q }) :
    B.HasCommonBend hQ hR hB hQ' hR' v u { u with surface := Z, path := q } := by
  have hLN {Y : MarkedSurface E.Surface} (h : L.IsKeptBy Y) : N.IsKeptBy Y := fun x hx =>
    h x ((hL.mem_source x).1 hx).1
  have huN : u.IsGood N := hu.shrunk hL
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  have hE {Y : MarkedSurface E.Surface} (hY : L.IsKeptBy Y) (r : LowPath u.path.1 3 u.gens Y) :
      ∃ g, B.IsBendHom hB hQ' hR' (huN.over (hLN hY) r) v g :=
    B.exists_isBendHom hQ hR H hB hQ' hR' v hN ((hu.over hY r).shrunk hM) _
  have hP {Y : MarkedSurface E.Surface} (hY : L.IsKeptBy Y) (r r' : LowPath u.path.1 3 u.gens Y) :
      B.HasCommonBend hQ hR hB hQ' hR' v (u.over r) (u.over r') :=
    hasCommonBend_path hQ hR H hS' H' hL (u := u.over r) (q := ⟨u.path.1, r'⟩) (hu.over hY r)
      (hu.over hY r')
  have key (Y : MarkedSurface E.Surface) (hY : L.IsKeptBy Y) :
      (∀ r : LowPath u.path.1 3 u.gens (.refl E.Surface),
        B.HasCommonBend hQ hR hB hQ' hR' v u (u.over r)) ↔
      ∀ r : LowPath u.path.1 3 u.gens Y, B.HasCommonBend hQ hR hB hQ' hR' v u (u.over r) := by
    let P (t : ℝ) : Prop := ∀ r : LowPath u.path.1 3 u.gens (Y.cone t),
      B.HasCommonBend hQ hR hB hQ' hR' v u (u.over r)
    have h : IsLocallyConstant P := by
      refine (IsLocallyConstant.iff_eventually_eq P).2 fun t₀ => ?_
      obtain ⟨J, hJ⟩ := eventually_hasCommonBend hQ hR (B := B) (hB := hB) (hQ' := hQ')
        (hR' := hR') (v := v) huN (X := fun t => Y.cone t)
        ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Y)
          (Y.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t))
            (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t => hLN (hY.cone t)) t₀
      exact hJ.mono fun t e => propext ⟨fun h r => ((h (J t)).trans e.symm (hE (hY.cone _) _)).trans
        (hP (hY.cone _) _ _) (hE (hY.cone _) _), fun h r => ((h (J t₀)).trans e
          (hE (hY.cone _) _)).trans (hP (hY.cone _) _ _) (hE (hY.cone _) _)⟩
    have h := h.apply_eq_of_preconnectedSpace 0 1
    simp only [P] at h
    rw [MarkedSurface.cone_zero, MarkedSurface.cone_one] at h
    exact h.to_iff
  obtain ⟨r⟩ := nonempty_lowPath (D := withCircles u.isLower u.isUpper u.crosses)
    (A := u.path.1) (p := 3) (S := u.gens) (by norm_num) ENNReal.ofNat_ne_top Z
  exact ((key Z hw.isKeptBy).1 ((key _ hu.isKeptBy).2 (hP hu.isKeptBy u.path.2)) r).trans
    (hasCommonBend_path hQ hR H hS' H' hL (u := u.over r) (q := q) (hu.over hw.isKeptBy r) hw)
      (hE hw.isKeptBy r)

end RefinedNotions.SignedNaturality.NeckTheory
