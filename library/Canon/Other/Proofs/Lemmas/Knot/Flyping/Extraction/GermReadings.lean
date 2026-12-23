import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FirstMarks
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FirstSchedule
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Germ
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermLayout
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermSpokes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MovedGerms
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.OrientedLayouts
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ReadingsExistence
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SecondReading
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.VisitSigns

/-!
# Readings of two alternating diagrams of one prime link

The germ of the carried surface gives cells of the two diagrams on one link, the second ones
mirrored, whose white surfaces have traces in each other once moved into general position. The
first reading has as endpoints twice as many as the diagram has crossings.

## Main results

* `Canon.Flyping.Frame.IsSpherical.eqvGen`: a spherical frame is connected.
* `Canon.Flyping.exists_readings`
-/

noncomputable section

open Set Filter Function

namespace Canon.Flyping

/-- A spherical frame is connected. -/
theorem Frame.IsSpherical.eqvGen {C : Type*} [Fintype C] {F : Frame C} (h : F.IsSpherical)
    (k l : C × Bool) : Relation.EqvGen (fun a b => F.under a = b ∨ Frame.flip a = b) k l := by
  have := (Nat.card_eq_one_iff_unique.1 h.1).1
  exact Quotient.exact (Subsingleton.elim (⟦k⟧ : Quotient (Relation.EqvGen.setoid _)) ⟦l⟧)

/-- The endpoints of marks are as many as the counts on the edges together. -/
theorem Marks.card_endpoint {C : Type*} [Fintype C] {F : Frame C} (M : Marks F) :
    Nat.card M.Endpoint = ∑ k, M.numEnds k := by
  simp [Marks.Endpoint, Nat.card_eq_fintype_card]

private abbrev Space := EuclideanSpace ℝ (Fin 3)

open Classical in
/-- **Two readings exist.** Reduced alternating diagrams of one prime link have cells on one
link, the second mirrored, read in each other, the first reading with twice as many endpoints as
there are crossings. -/
theorem exists_readings {L : Link} (hL : L.IsPrime) {D D' : UnorientedDiagram}
    (hD : D.Represents L) (hD' : D'.Represents L) (h : D.IsAlternating) (h' : D'.IsAlternating)
    (hr : D.IsReduced) (hr' : D'.IsReduced) :
    ∃ (S₁ : FrameCells (Frame.ofDiagram h) Space)
      (S₂ : FrameCells (Frame.ofDiagram h').mirror Space),
      S₁.linkSet = S₂.linkSet ∧
      ∃ (Q₁ : S₁.Reading S₂.whiteTriangles) (_Q₂ : S₂.Reading S₁.whiteTriangles),
        Nat.card Q₁.state.Endpoint = 2 * D.numCrossings := by
  obtain ⟨hp, hc, -, hn⟩ := isConnected_of_isPrime hD hL hr h
  obtain ⟨hp', hc', -, hn'⟩ := isConnected_of_isPrime hD' hL hr' h'
  have : Nonempty (Fin D.numCrossings) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin D'.numCrossings) := ⟨⟨0, hn'⟩⟩
  have hsph := isSpherical_ofDiagram (h := h) hp hc hn
  have hsph' := isSpherical_ofDiagram (h := h') hp' hc' hn'
  have hred := isReduced_ofDiagram h hp hr
  have hred' := isReduced_ofDiagram h' hp' hr'
  obtain ⟨P, P', hP, hP', E, E', e, r, e', r', hedge, hedge', hEL, hEL', hE0, hE0', hnn, hw⟩ :=
    exists_orientedLayouts hL hD hD' h h' hr hr'
  obtain ⟨G⟩ := UnorientedDiagram.Layout.IsValid.exists_germ hP hP' e r hedge e' r' hedge' hEL
    hEL' hE0 hE0' h h' hnn hw
  obtain ⟨lam₀, hlam₀, hcarry⟩ := G.carries
  have hdiv : ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ 2 < N ∧ 2 * G.mesh ∣ N :=
    fun N₀ => ⟨2 * G.mesh * (N₀ + 3), by nlinarith [G.mesh_pos], by nlinarith [G.mesh_pos],
      dvd_mul_right _ _⟩
  have hsigns := UnorientedDiagram.Layout.IsValid.eventually_germStrips h hsph hred G.targetTimes
    G.isLevelDirection G.continuous_time G.strictMono_time G.time_add_one G.sin_ne_zero
    G.length_pos G.periodic_length (half_pos hlam₀)
  have hvisits := UnorientedDiagram.Layout.IsValid.eventually_visitSpokes (hP := hP) h G.targetTimes
    G.isLevelDirection G.continuous_time G.strictMono_time G.time_add_one G.length_pos
    (half_pos hlam₀)
  have hsched := UnorientedDiagram.Layout.IsValid.eventually_isScheduled (hP := hP) G.component
    G.targetTimes G.isLevelDirection G.continuous_time G.strictMono_time G.time_add_one
    (fun i q => (G.sin_ne_zero i q).1) G.length_pos (half_pos hlam₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((((hcarry (lam₀ / 2) ⟨by linarith, by linarith⟩).and
    hsigns).and (hvisits.and (G.eventually_secondTraces h hsph hred h' hsph' hred'))).and hsched)
  obtain ⟨N, hNN, hN2, hmesh⟩ := hdiv N₀
  have : NeZero N := ⟨by omega⟩
  have hN : Even N := (Nat.dvd_trans (dvd_mul_right 2 G.mesh) hmesh).elim fun a ha =>
    ⟨a, by omega⟩
  obtain ⟨hΓ, g, hg, -, -, himage, hnode, hstrip⟩ := (hN₀ N hNN).1.1.1 inferInstance hmesh
  obtain ⟨hstrips, -, hchange, hlean⟩ :=
    (hN₀ N hNN).1.1.2 inferInstance hN (G.exists_target_node N (NeZero.ne N) hmesh) hΓ
  let dir := fun i t => G.dir i (G.time i t +
    (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i))
  have hdir : ∀ i, Periodic (dir i) 1 := fun i t => by
    simp only [dir, G.time_add_one, add_right_comm _ (1 : ℝ)]
    exact (G.isLevelDirection i).periodic _
  have hS := periodic_stripSpokes (N := N) (lam := lam₀ / 2)
    (n := fun i t => levelNormal (dir i t)) (v := dir)
    (β := fun i t => (G.schedule i).companion (G.time i t))
    (ρ := fun i t => (G.schedule i).twist (G.time i t)) (fun i => (hdir i).comp levelNormal) hdir
    (fun i t => ⟨_, by rw [G.time_add_one, (G.schedule i).companion_add_one]⟩)
    (fun i t => ⟨(((G.schedule i).lastVisit + 1 : ℕ) : ℤ), by
      rw [G.time_add_one, GermSchedule.twist, shiftExtend_add_one]; push_cast; ring⟩)
    G.periodic_length
  obtain ⟨A, B, hA, hB, hAB, hAends, hBends⟩ :=
    hP.exists_isGermCells_layoutCells e r hedge h hsph hred hP' e' r' hedge' h' hsph' hred'
      G.component G.sourceStart G.targetStart G.continuous_time G.strictMono_time G.time_add_one
      hN2 (G.exists_target_node N (NeZero.ne N) hmesh) g himage hnode hN
      (G.exists_source_node N (NeZero.ne N) hmesh) hS
      (sampled N fun i t => Polygon.curve ((hP.routeDrawing e r hedge).size (G.component i))
        ((hP.routeDrawing e r hedge).polygon (G.component i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component i))) (max · 0)
        (G.time i t + (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i)))
      (fun i k => rfl) hΓ hg
      hstrip
  set Q := hP.routeDrawing e r hedge
  set p := sampled N fun i t => Polygon.curve (Q.size (G.component i))
    (Q.polygon (G.component i)) (Polygon.uniformTime (Q.size (G.component i))) (max · 0)
    (G.time i t + (G.targetStart i : ℝ) / Q.size (G.component i))
  set S := stripSpokes N (lam₀ / 2) (fun i t => levelNormal (dir i t)) dir
    (fun i t => (G.schedule i).companion (G.time i t))
    (fun i t => (G.schedule i).twist (G.time i t)) G.length with hSdef
  obtain ⟨hTw, hTb⟩ := hstrips A B hA hred'.mirror hAB
  have hz2 : ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) (EuclideanSpace.single 2 1) ≠ 0 := by simp
  have hF : hP.IsScheduled e r hedge N G.component G.targetStart G.schedule G.visit
      (fun i k => G.time i (k / N)) p (S true) :=
    (hN₀ N hNN).2 inferInstance (G.exists_target_node N (NeZero.ne N) hmesh)
  obtain ⟨n, hnsum, hfirst⟩ := hF.exists_firstTraces h hTw rfl hA
  obtain ⟨n', hsecond⟩ := (hN₀ N hNN).1.2.2 hN (G.exists_source_node N (NeZero.ne N) hmesh) g himage
    hnode A B hA hB hAB hTw hTb hchange hlean fun i k _ ⟨l, hl, hk⟩ =>
      (hN₀ N hNN).1.2.1 i k 0 l hl (by simpa using hk)
  obtain ⟨S₂', hlink, Q₁, Q₂, hQ₁, -⟩ := A.exists_readings_of_traces B hAB.linkSet_eq hred
    hred'.mirror hsph.eqvGen hsph'.mirror.eqvGen hAB.full'
    {(EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).toContinuousAffineMap}
    (fun l hl => ⟨EuclideanSpace.single 2 1, by rw [Finset.mem_singleton.1 hl]; exact hz2⟩)
    (ε := 4⁻¹) (by norm_num) n n' (by
      filter_upwards [hfirst, hsecond] with q h₁ h₂ hfix B' hlink _ hwhite hblack hwhites hinj
        hav hΦ ht₁ ht₂
      have hav' : ∀ v ∈ TriangleSurface.vertices B.triangles, v ∉ A.linkSet → q v 2 ≠ 0 :=
        fun v hv hvA => hav v hv hvA _ (Finset.mem_singleton_self _)
      exact ⟨h₁ hfix hinj hav' B' hwhites ht₁,
        h₂ hfix hinj hav' B' hlink hwhite hblack hΦ⟩)
  refine ⟨A, S₂', hlink, Q₁, Q₂, ?_⟩
  rw [Marks.card_endpoint, hQ₁, hnsum, G.sum_degree]

end Canon.Flyping
