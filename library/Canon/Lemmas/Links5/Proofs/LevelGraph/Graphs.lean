/-
The drawings of good levels as intersection graphs.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Arcs
import Canon.Lemmas.Links5.Proofs.LevelGraph.Numbered
import Canon.Lemmas.Links5.Proofs.LevelGraph.Punctured

/-!
# The drawings of good levels as intersection graphs

The labelled graphs of a drawing of good levels are the intersection graphs of the two meridional
surfaces.

## Main results

* `Links5.LevelGraph.sign_eq`: the signs of the punctures are the signs of the crossings.
* `Links5.LevelGraph.exists_intersectionGraphs`: the intersection graphs.
-/

open Set Topology
open Canon.SpherePair (Gluing SphereLevel)
open Published5 (MeridionalSurface)
open Published5.MeridionalSurface (IntersectionGraph IntersectionGraphs)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

variable {X : Type*} [TopologicalSpace X]

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : Circle × ℂ → M} {e : X → M} {L : SphereLevel f} {P : MeridionalSurface (halfTube f) X}

/-- The punctures are the points of the core on the sphere. -/
theorem IsPunctured.mem_punctures_iff (hP : IsPunctured e L P) (z : Circle) :
    z ∈ P.punctures ↔ z ∈ L.points := by
  rw [← L.tube_mem_iff z ((1 : Circle) / 2) (by simp; norm_num), ← hP.torus_eq,
    ← hP.mem_surface_iff]
  rfl

/-- **The sign of a puncture is the sign with which the core crosses the sphere.** -/
theorem IsPunctured.sign_eq (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hP : IsPunctured e L P) (z : P.punctures) :
    P.sign (hP.upperSide hf) z = L.crossingSign z := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (z : Circle)
  have h2 : Filter.Tendsto (fun s : ℝ => a + s) (𝓝 0) (𝓝 a) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero a)
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < (hP.upperSide hf).side (P.torus (z * Circle.exp s, 1)) ↔
      0 < ((L.crossingSign z : ℤ) : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds (h2.eventually
      (L.eventually_pos_iff hf ((hP.mem_punctures_iff _).1 z.2) ha)), self_mem_nhdsWithin]
      with s hs' hs0
    show 0 < L.side (e _) ↔ _
    rw [hP.torus_eq, ← ha, ← Circle.exp_add, ha, hs' _ (by simp; norm_num), add_sub_cancel_left,
      mul_pos_iff_of_pos_right (mem_Ioi.1 hs0)]
  rcases Int.units_eq_one_or (L.crossingSign z) with hc | hc <;> rw [hc] at h ⊢
  · exact if_pos (h.mono fun s hs => hs.2 (by simp))
  · refine if_neg fun hpos => ?_
    obtain ⟨s, hs, hs'⟩ := (h.and hpos).exists
    have := hs.1 hs'
    norm_num at this

end Sign

/-- The map of the complements on the tube, for a point given by a number of the circle. -/
theorem map_tube_circle (S : Gluing) (z u : Circle) :
    S.map (S.tube (z, u / 2)) = S.dualTube (z * u ^ (-S.framing), u / 2) := by
  have h := S.map_tube_exp z (u : ℂ).arg (r := 1 / 2) (by norm_num)
  rw [Circle.exp_arg] at h
  convert h using 3 <;> push_cast <;> ring_nf

/-- An intersection graph is a labelled graph with Boolean signs, up to all signs of the vertices
and all signs of the labels, with the positions in the opposite order if `n` is negative. -/
structure IsReading {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {ν : Circle × ℂ → M}
    {ν' : Circle × ℂ → M'} {P : MeridionalSurface ν X} {Q : MeridionalSurface ν' X} (n : ℤ)
    {V : Type*} {m : ℕ} (Γ : IntersectionGraph P Q V m) (Γ' : Canon.LabelledGraph V m) : Prop where
  partner_eq : ∀ d, Γ.partner d = turnEnds n _ _ (Γ'.edge (turnEnds n _ _ d))
  sign_puncture_eq_iff : ∃ c : P.Coorientation, ∀ v w,
    P.sign c (Γ.puncture v) = P.sign c (Γ.puncture w) ↔ Γ'.sign v = Γ'.sign w
  sign_label_eq_iff : ∃ c : Q.Coorientation, ∀ i j,
    Q.sign c (Γ.label i) = Q.sign c (Γ.label j) ↔ Γ'.parity (turn n _ i) = Γ'.parity (turn n _ j)

variable {S : Gluing} {L : S.GoodLevels} (D : L.Drawing) {e : X → S.source.carrier}
  {P : MeridionalSurface (halfTube S.tube) X} {Q : MeridionalSurface (halfTube S.dualTube) X}
  (hP : IsPunctured e L.level P) (hQ : IsPunctured (fun x => S.map (e x)) L.dualLevel Q)

include hP hQ in
/-- The boundary tori of the two surfaces, with the numbers of a drawing. -/
theorem winding : Winding P Q (-S.framing) L.level.points L.dualLevel.points D.knotAngle
    D.dualAngle where
  ne_zero := neg_ne_zero.2 S.framing_ne_zero
  torus_eq z u := hQ.isEmbedding.injective (by
    show S.map (e _) = S.map (e _)
    rw [hP.torus_eq, map_tube_circle]
    exact (hQ.torus_eq _ _).symm)
  lift := D.knot_lift
  lift' := D.dual_lift
  mem_punctures_iff := hP.mem_punctures_iff
  mem_punctures_iff' := hQ.mem_punctures_iff

include hP hQ in
/-- The same with the surfaces exchanged. -/
theorem winding' : Winding Q P S.framing L.dualLevel.points L.level.points D.dualAngle
    D.knotAngle := by
  have h := (winding D hP hQ).symm
  rwa [neg_neg] at h

/-- Comparison with one value tells the same as comparison. -/
theorem beq_eq_beq_iff (a b c : Bool) : (a == c) = (b == c) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> simp

/-- The signs of the vertices on the first surface. -/
theorem sign_eq_iff (h : Winding P Q (-S.framing) L.level.points L.dualLevel.points D.knotAngle
    D.dualAngle) (l l' : ZMod L.level.points.card) :
    P.sign (hP.upperSide S.tube_isLocalDiffeomorph) (h.puncture l) =
      P.sign (hP.upperSide S.tube_isLocalDiffeomorph) (h.puncture l') ↔
        D.knotMap.sign l = D.knotMap.sign l' := by
  rw [hP.sign_eq, hP.sign_eq, h.coe_puncture, h.coe_puncture, ← D.knotSide_eq_iff]
  exact (beq_eq_beq_iff _ _ _).symm

/-- The signs of the vertices on the second surface. -/
theorem sign_eq_iff' (h : Winding Q P S.framing L.dualLevel.points L.level.points D.dualAngle
    D.knotAngle) (i i' : ZMod L.dualLevel.points.card) :
    Q.sign (hQ.upperSide S.dualTube_isLocalDiffeomorph) (h.puncture i) =
      Q.sign (hQ.upperSide S.dualTube_isLocalDiffeomorph) (h.puncture i') ↔
        D.dualMap.sign i = D.dualMap.sign i' := by
  rw [hQ.sign_eq, hQ.sign_eq, h.coe_puncture, h.coe_puncture, ← D.dualSide_eq_iff]
  exact (beq_eq_beq_iff _ _ _).symm

include hP hQ in
/-- **The labelled graphs of a drawing of good levels are the intersection graphs of the meridional
surfaces.** -/
theorem exists_intersectionGraphs : ∃ G : IntersectionGraphs P Q (ZMod L.level.points.card)
    (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card),
      IsReading (-S.framing) G.graph D.knotMap ∧ IsReading S.framing G.dual D.dualMap := by
  have h := winding D hP hQ
  have h' := winding' D hP hQ
  have ht := isTransverse S L.level L.dualLevel L.transverse hP hQ
  refine ⟨h.graphs h' ht D.knotDraw.flip D.dualDraw.flip D.knotMap.edge_ne D.flip_pairing
    (fun d => ?_), ?_, ?_⟩
  · have h1 := component_inter D d hP hQ
    rwa [arc_zero D d hP, arc_zero D _ hP] at h1
  · exact ⟨fun d => rfl, ⟨_, fun v w => sign_eq_iff D hP h v w⟩,
      ⟨_, fun i j => sign_eq_iff' D hQ h' _ _⟩⟩
  · exact ⟨fun d => rfl, ⟨_, fun v w => sign_eq_iff' D hQ h' v w⟩,
      ⟨_, fun i j => sign_eq_iff D hP h _ _⟩⟩

end Links5.LevelGraph

end
