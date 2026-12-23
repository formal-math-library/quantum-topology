/-
Small loops in the complement of the vertices of an ordered gluing.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Ptolemy.CrossingPaths
import Mathlib.Topology.CompactOpen

/-!
# Small loops off the vertices are null-homotopic

In an ordered gluing the points near a point that is no vertex contract to it along the segments
of their tetrahedra, which are the same in all tetrahedra through a point.  So small loops in the
complement of the vertices are null-homotopic there, also round a point over a cone point.

## Main results

* `TetrahedralGluing.exists_nhds_loop_null_compl_idealVertices`: small loops are null-homotopic.
-/

noncomputable section

open Set Topology
open scoped unitInterval

universe v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ) (hord : g.IsOrdered)

/-- Across a face the segment to a nearby point goes to a segment. -/
private lemma exists_segment_of_glued {δ : ℝ} {w w' x : IdealPoint τ} (h : g.Glued w.1 w'.1)
    (hgap : Gap δ x.coord) (hx : Close δ w x) :
    ∃ x', g.idealMk x' = g.idealMk x ∧ ∃ hx' : Close δ w' x',
      ∀ s, g.idealMk (segment w x hx.1 s) = g.idealMk (segment w' x' hx'.1 s) := by
  obtain ⟨a, ha, ht, hc⟩ := h
  have hxa : x.coord a = 0 := by_contra fun hne => Close.ne_zero hgap hx hne ha
  set pm := g.vertexMap (w.1.1, a)
  let x' : IdealPoint τ := ⟨⟨w'.1.1, ⟨fun i => x.coord (pm.symm i), fun i => x.1.2.2.1 _,
    (Equiv.sum_comp pm.symm x.coord).trans x.1.2.2.2⟩⟩, fun i => x.2 _⟩
  have hc' : ∀ c, x'.coord (pm c) = x.coord c := fun c => congrArg x.coord (pm.symm_apply_apply c)
  have hx' : Close δ w' x' := ⟨rfl, fun i => by
    rw [← pm.apply_symm_apply i, hc' _]
    show |(w'.1.2 : Fin 4 → ℝ) (pm (pm.symm i)) - x.coord (pm.symm i)| < δ
    rw [hc]
    exact hx.2 _⟩
  have hxx : g.idealMk x' = g.idealMk x := by
    refine (Subtype.ext (Quot.sound ⟨a, hxa, ?_, ?_⟩)).symm
    · show (g.partner (x.1.1, a)).1 = w'.1.1
      rw [← hx.1, ht]
    · show ∀ c, x'.coord (g.vertexMap (x.1.1, a) c) = x.coord c
      rw [← hx.1]
      exact hc'
  refine ⟨x', hxx, hx', fun s => Subtype.ext (Quot.sound ⟨a, ?_, ht, fun c => ?_⟩)⟩
  · show (1 - (s : ℝ)) * w.coord a + (s : ℝ) * x.coord a = 0
    rw [hxa, show w.coord a = 0 from ha]
    ring
  · show (1 - (s : ℝ)) * w'.coord (pm c) + (s : ℝ) * x'.coord (pm c) =
      (1 - (s : ℝ)) * w.coord c + (s : ℝ) * x.coord c
    rw [hc', show w'.coord (pm c) = w.coord c from hc c]

include hord in
/-- Representatives of one point have the same segments to their nearby representatives of a
nearby point. -/
private lemma segment_eq_of_eq {δ : ℝ} {z w w' x x' : IdealPoint τ} (hgap : Gap δ z.coord)
    (hx : g.idealMk x = g.idealMk z) (hx' : g.idealMk x' = g.idealMk z) (hc : Close δ w x)
    (hc' : Close δ w' x') (h : g.idealMk w = g.idealMk w') (s : I) :
    g.idealMk (segment w x hc.1 s) = g.idealMk (segment w' x' hc'.1 s) := by
  let F := g.trivialFrames hord
  let R : IdealPoint τ → IdealPoint τ → Prop := fun w w' =>
    ∀ x, g.idealMk x = g.idealMk z → ∀ hc : Close δ w x, ∃ x', g.idealMk x' = g.idealMk z ∧
      ∃ hc' : Close δ w' x', ∀ s, g.idealMk (segment w x hc.1 s) =
        g.idealMk (segment w' x' hc'.1 s)
  have hR : R w w' := by
    refine (g.idealMk_induction (R := fun a b => R a b ∧ R b a) (fun a => ?_)
      (fun a b hab => hab.symm) (fun a b c hab hbc => ?_) (fun a b hab => ?_) h).1
    · exact ⟨fun x hx hc => ⟨x, hx, hc, fun _ => rfl⟩, fun x hx hc => ⟨x, hx, hc, fun _ => rfl⟩⟩
    · have htrans : ∀ {a b c}, R a b → R b c → R a c := fun h₁ h₂ x hx hc => by
        obtain ⟨x₁, hx₁, hc₁, e₁⟩ := h₁ x hx hc
        obtain ⟨x₂, hx₂, hc₂, e₂⟩ := h₂ x₁ hx₁ hc₁
        exact ⟨x₂, hx₂, hc₂, fun s => (e₁ s).trans (e₂ s)⟩
      exact ⟨htrans hab.1 hbc.1, htrans hbc.2 hab.2⟩
    · have hstep : ∀ {a b : IdealPoint τ}, g.Glued a.1 b.1 → R a b := fun hab x hx hc => by
        obtain ⟨x', e, hc', hs⟩ :=
          g.exists_segment_of_glued hab (F.gap_of_eq hgap hx) hc
        exact ⟨x', e.trans hx, hc', hs⟩
      exact ⟨hstep hab, hstep (FrameSystem.glued_symm hab)⟩
  obtain ⟨x₁, hx₁, hc₁, e⟩ := hR x hx hc
  obtain rfl := F.eq_of_close (F.gap_of_eq hgap hx₁) (hx₁.trans hx'.symm) hc₁ hc'
  exact e s

include hord in
/-- Small loops in the complement of the vertices of an ordered gluing are null-homotopic. -/
theorem exists_nhds_loop_null_compl_idealVertices (p : ↥(g.idealVerticesᶜ)) :
    ∃ B ∈ 𝓝 p, ∀ (a : ↥(g.idealVerticesᶜ)) (γ : Path a a),
      range γ ⊆ B → γ.Homotopic (Path.refl a) := by
  classical
  let F := g.trivialFrames hord
  obtain ⟨z, rfl⟩ := g.idealMk_surjective p
  obtain ⟨δ, hδ⟩ := exists_gap z.coord
  let N : Set ↥(g.idealVerticesᶜ) := FrameSystem.nearSet δ z
  have hN : IsOpen N := F.isOpen_nearSet hδ
  refine ⟨N, hN.mem_nhds ⟨z, z, rfl, rfl, close_self hδ.1 z⟩, fun a γ hγ => ?_⟩
  have hrep : ∀ n : N, ∃ w, g.idealMk w = n.1 := fun n => g.idealMk_surjective _
  have hnear : ∀ {w}, g.idealMk w ∈ N → ∃ x, g.idealMk x = g.idealMk z ∧ Close δ w x :=
    F.exists_close_rep hδ
  choose rep hrep using hrep
  choose near hnear₁ hnear₂ using fun n : N => hnear (w := rep n) ((hrep n).symm ▸ n.2)
  let H : N × I → ↥(g.idealVerticesᶜ) := fun q =>
    g.idealMk (segment (rep q.1) (near q.1) (hnear₂ q.1).1 q.2)
  have hq : IsQuotientMap (N.restrictPreimage g.idealMk) :=
    g.isQuotientMap_idealMk.restrictPreimage_isOpen hN
  have hH : Continuous H := by
    refine hq.continuous_lift_prod_left (continuous_iff_continuousAt.2 fun ⟨w₀, s₀⟩ => ?_)
    obtain ⟨x₀, hx₀, hc₀⟩ := hnear w₀.2
    let S : Set (↥(g.idealMk ⁻¹' N) × I) := {q | Close δ q.1.1 x₀}
    have hS : IsOpen S := (isOpen_close δ x₀).preimage (continuous_subtype_val.comp continuous_fst)
    refine ContinuousOn.continuousAt ?_ (hS.mem_nhds (show (w₀, s₀) ∈ S from hc₀))
    rw [continuousOn_iff_continuous_domRestrict]
    have hcoord : ∀ i, Continuous fun q : S => q.1.1.1.coord i := fun i => by
      have h : Continuous fun z : Σ _ : τ, stdSimplex ℝ (Fin 4) => (z.2 : Fin 4 → ℝ) i :=
        continuous_sigma fun _ => (continuous_apply i).comp continuous_subtype_val
      exact h.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)))
    let seg : S → IdealPoint τ := fun q => segment q.1.1.1 x₀ q.2.1 q.1.2
    have hseg : Continuous seg := by
      have hc : Continuous fun q : S => (⟨x₀.1.1, (seg q).1.2⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
        continuous_sigmaMk.comp (Continuous.subtype_mk (continuous_pi fun i =>
          ((continuous_const.sub (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).mul (hcoord i)).add
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).mul
            continuous_const)) _)
      refine (hc.subtype_mk (p := fun z => ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 1)
        fun q => (seg q).2).congr fun q => ?_
      exact IdealPoint.ext q.2.1.symm rfl
    refine (g.continuous_idealMk.comp hseg).congr fun q => ?_
    exact g.segment_eq_of_eq hord hδ hx₀ (hnear₁ _) q.2 (hnear₂ _)
      (hrep ⟨g.idealMk q.1.1.1, q.1.1.2⟩).symm q.1.2
  let Φ : (⟨Subtype.val, continuous_subtype_val⟩ : C(N, ↥(g.idealVerticesᶜ))).Homotopy
      (ContinuousMap.const N (g.idealMk z)) :=
    { toFun := fun q => H (q.2, q.1)
      continuous_toFun := hH.comp continuous_swap
      map_zero_left := fun n => (congrArg g.idealMk (Path.source _)).trans (hrep n)
      map_one_left := fun n => (congrArg g.idealMk (Path.target _)).trans (hnear₁ n) }
  let γ' : Path (⟨a, hγ ⟨0, γ.source⟩⟩ : N) ⟨a, hγ ⟨0, γ.source⟩⟩ :=
    γ.subtypeMk fun s => hγ (mem_range_self s)
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt Φ γ')
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    show γ'.map (ContinuousMap.const N (g.idealMk z)).continuous = Path.refl _ from Path.ext rfl]
    at h
  have h' := congrArg (fun u => u.trans (Path.Homotopic.Quotient.mk (Φ.evalAt
    (⟨a, hγ ⟨0, γ.source⟩⟩ : N))).symm) h
  simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_assoc] at h'
  exact ((congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans h').trans
    (Path.Homotopic.Quotient.mk_refl _).symm

end TetrahedralGluing

end
