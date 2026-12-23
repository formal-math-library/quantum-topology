/-
Classes that go to one another under a surgery, at different sides.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassTheory
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.EqualLabels
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairStructures

/-!
# Classes that go to one another at different sides

When the exchanges of the handlebodies at two sides carry the same classes to each other, and pairs
of handlebodies without classes have no values, then the same classes go to one another at both.
The exchange at a side has a value in each pair of handlebodies, and the pair need not be that of
the structure of the second class.  On diagrams that are admissible for all structures, the pair is
that of another structure or it has no values, so the value is zero at one side when it is zero at
the other one.

## Main definitions

* `RefinedNotions.ClassTheory.HasStructures`: pairs of handlebodies without classes have no values.
* `RefinedNotions.ClassTheory.Carries`: exchanges that carry one class to another one.

## Main results

* `RefinedNotions.ClassTheory.GoesTo.of_carries`: classes that go to one another at two sides.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

namespace RefinedNotions.ClassTheory

variable {H : ClassTheory}

/-- **Admissible diagrams over a side** on the surface of which a class has values. -/
theorem IsReading.exists_isAdmissible {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface}
    {V : BasedSide Y} {i : C(F, Y.carrier)} {P : BodyPair F} {a : H.Class s} {z : H.Value P}
    (h : H.IsReading V i P a z)
    (hs : ∀ n : FloerVertex Y .hat s, (n.diagram.spinGenerators s).Nonempty) :
    ∃ (n : FloerVertex Y .hat s) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F),
      n.diagram.IsAdmissible ∧ n.side = V ∧ (∀ y, i (d y) = n.diagram.inclusion y) ∧
        IsDiagramPair s n.diagram d P := by
  obtain ⟨n₀, _, h₀, hn₀, -⟩ := H.exists_vertex h
  obtain ⟨n, hl, hn⟩ := RefinedNotions.exists_isAdmissible n₀ h₀.genus_pos
  have hnV : n.side = V := (BasedSide.ext (congrArg interior hl)).trans hn₀
  obtain ⟨d, hd⟩ := h.exists_chart hnV
  exact ⟨n, d, hn, hnV, hd, h.isDiagramPair hs hnV hd⟩

/-- Pairs of handlebodies without classes have only the value zero. -/
def HasStructures (H : ClassTheory) : Prop :=
  ∀ ⦃Y : BasedThreeManifold⦄ ⦃s : Y.SpinClass⦄ ⦃n : FloerVertex Y .hat s⦄ ⦃F : BasedSurface⦄
    ⦃d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F⦄ ⦃Q : BodyPair F⦄, n.diagram.IsAdmissible →
    F.IsReadOn n.diagram.basepoint d → Q.lower.IsReadBy d n.diagram.lower →
    Q.upper.IsReadBy d n.diagram.upper →
    (∃ t : Y.SpinClass, (∀ n : FloerVertex Y .hat t, (n.diagram.spinGenerators t).Nonempty) ∧
      IsDiagramPair t n.diagram d Q) ∨ Subsingleton (H.Value Q)

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {E : DualTube X X₀ T} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {W W' : BasedSide X} {a : H.Class k} {b : H.Class s}

/-- The exchanges at the side `W` carry the values of the class `a` to those of `b`. -/
def Carries (H : ClassTheory) (E : DualTube X X₀ T) (W : BasedSide X) (a : H.Class k)
    (b : H.Class s) : Prop :=
  ∀ ⦃F : BasedSurface⦄ ⦃i₀ : C(F, X₀.carrier)⦄ ⦃i : C(F, X.carrier)⦄
    (_ : ∀ x, E.toBase (i₀ x) = i x) ⦃W₀ : BasedSide (reversed X₀)⦄
    (_ : W₀.carrier = E.toBase ⁻¹' W.carrier) ⦃P Q : BodyPair F⦄ (h : H.Exchange P Q)
    ⦃z₀ : H.Value P⦄ ⦃z : H.Value Q⦄, H.IsReading W₀ i₀ P a z₀ →
      H.IsReading (turnedSide W) i Q b z → H.map h z₀ = z

/-- The surface on which a class has values is not in the side. -/
theorem IsReading.mem_compl {F : BasedSurface} {i : C(F, X.carrier)} {P : BodyPair F}
    {z : H.Value P} (h : H.IsReading (turnedSide W) i P b z) (x : F) : i x ∈ W.carrierᶜ := by
  obtain ⟨n, -, -, hn, -⟩ := H.exists_vertex h
  have hW : IsOpen W.carrier := (congrArg (fun V => IsOpen V.carrier) hn).mp isOpen_interior
  exact (hW.frontier_eq.subset (h.isSmoothEmbedding.2.1.subset (mem_range_self x))).2

theorem GoesTo.carries (h : H.GoesTo E W a b) : H.Carries E W a b :=
  fun _ _ _ hi _ hW₀ _ _ g _ _ hz₀ hz => (h.map_eq hi hW₀ g hz.mem_compl
    (hz.isSmoothEmbedding.2.2.2 _) hz₀).1 _ hz

/-- **Admissible diagrams** of a side below the tube, with the circles of an exchanged pair. -/
theorem exists_isAdmissible_isReadBy (hw : X.basepoint ∉ T.closedTube)
    {f : X.carrier → ℝ} (hW : W.IsBelow f T.closedTube) {n₀ : FloerVertex (reversed X₀) .hat k}
    (hW₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier) {F : BasedSurface} {i₀ : C(F, X₀.carrier)}
    {i : C(F, X.carrier)} (hi : ∀ x, E.toBase (i₀ x) = i x) {P Q : BodyPair F}
    (h : Q.lower = P.lower) (hQ : ∀ x, i x ∈ W.carrierᶜ) (hu : Q.upper = dyingLoops i hQ)
    {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd₀ : IsDiagramPair k n₀.diagram d₀ P)
    (hi₀ : ∀ y, i₀ (d₀ y) = n₀.diagram.inclusion y) (s) :
    ∃ (n : FloerVertex (reversed X) .hat s) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F),
      n.side = turnedSide W ∧ n.diagram.IsAdmissible ∧ F.IsReadOn n.diagram.basepoint d ∧
        (∀ y, i (d y) = n.diagram.inclusion y) ∧ Q.lower.IsReadBy d n.diagram.lower ∧
          Q.upper.IsReadBy d n.diagram.upper := by
  have hn₁ : (vertexOver .hat s (turnedSide W)).side = turnedSide W := side_vertexOver _
  obtain ⟨n, hl, hn⟩ := exists_isAdmissible (vertexOver .hat s (turnedSide W))
    (genus_eq_of_isBelow E hw hW hW₀ hn₁ ▸ hd₀.genus_pos)
  have hnW : n.side = turnedSide W := (BasedSide.ext (congrArg interior hl)).trans hn₁
  obtain ⟨φ, hφ, hb, hφi⟩ := exists_diffeomorph_of_isBelow E hw hW hW₀ hnW
  let d := φ.symm.trans d₀
  have hb' : φ.symm n.diagram.basepoint = n₀.diagram.basepoint :=
    hb ▸ φ.symm_apply_apply n₀.diagram.basepoint
  have hd : F.IsReadOn n.diagram.basepoint d :=
    (hb'.symm ▸ hd₀.isReadOn).comp (MOV.isOrientationPreservingOn_symm hφ)
  have hid : ∀ y, i (d y) = n.diagram.inclusion y := fun y => by
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact (congrArg (fun y => i (d₀ y)) (φ.symm_apply_apply x)).trans
      ((hi _).symm.trans ((congrArg E.toBase (hi₀ x)).trans (hφi x).symm))
  have hg : 0 < n.diagram.genus := genus_eq_of_isBelow E hw hW hW₀ hnW ▸ hd₀.genus_pos
  have hc := n.diagram.isDiagram.complexStructure
  have hr : ∀ x, i x ∈ n.diagram.lowerBody ∩ n.diagram.upperBody := fun x => by
    obtain ⟨y, rfl⟩ := d.surjective x
    exact hid y ▸ hc.range_eq ▸ mem_range_self y
  have hc₀ := n₀.diagram.isDiagram.complexStructure
  have h₀ : ∀ x, i₀ x ∈ n₀.diagram.lowerBody := fun x => by
    obtain ⟨y, rfl⟩ := d₀.surjective x
    exact hi₀ y ▸ (hc₀.range_eq ▸ mem_range_self y :
      _ ∈ n₀.diagram.lowerBody ∩ n₀.diagram.upperBody).1
  refine ⟨n, d, hnW, hn, hd, hid, ?_, ?_⟩
  · have hcl : closure W.carrier = n.diagram.lowerBody := by
      rw [← closure_side, hnW]
      rfl
    have h1 := map_dyingLoops_of_isBelow E hw hW hW₀ (g := .refl F) (fun x => (hi x).symm)
      (fun x => closure_side n₀ ▸ h₀ x) fun x => hcl ▸ (hr x).1
    rw [Diffeo.loops_refl, Subgroup.map_id] at h1
    have e := (h.trans ((hd₀.lower_eq hi₀ h₀).trans (dyingLoops_congr
      (closure_side n₀).symm h₀ _))).trans (h1.trans (dyingLoops_congr hcl _ fun x => (hr x).1))
    exact e ▸ isReadBy_lower hg hd.map_point hid fun x => (hr x).1
  · have e := hu.trans (dyingLoops_congr ((congrArg (fun V => V.carrierᶜ) hnW).symm.trans
      (compl_side n)) hQ fun x => (hr x).2)
    exact e ▸ isReadBy_upper hg hd.map_point hid _

/-- **Classes that go to one another** at one side do so at each other side at which the exchanges
carry the same classes to each other. -/
theorem GoesTo.of_carries {f : X.carrier → ℝ} (hH : H.HasStructures)
    (hw : X.basepoint ∉ T.closedTube) (hW' : W'.IsBelow f T.closedTube)
    (hWW : (∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty) →
      ∀ t, (∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty) →
        ∀ c : H.Class t, H.Carries E W a c → H.Carries E W' a c)
    (h : H.GoesTo E W a b) : H.GoesTo E W' a b := by
  refine ⟨h.eq_zero, fun {F i₀ i} hi {W₀} hW₀ {P Q} g hQ hu {z₀} hz₀ => ?_⟩
  by_cases hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty
  swap
  · obtain ⟨n, hn⟩ := not_forall.1 hk
    have ha : a = 0 := H.eq_zero hn a
    rw [(H.eq_zero_iff hz₀).2 ha, H.map_zero]
    exact ⟨fun z hz => ((H.eq_zero_iff hz).2 (h.eq_zero ha)).symm, fun _ => rfl⟩
  obtain ⟨n₀, d₀, hd₀, hn₀, hi₀⟩ := H.exists_vertex hz₀
  obtain ⟨n, d, hn, hadm, hd, hid, hl, hup⟩ := exists_isAdmissible_isReadBy (E := E) hw hW'
    (hn₀ ▸ hW₀) hi (H.lower_eq g) hQ hu hd₀ hi₀ s
  by_cases hs : (∀ n : FloerVertex (reversed X) .hat s, (n.diagram.spinGenerators s).Nonempty) ∧
    IsDiagramPair s n.diagram d Q
  · obtain ⟨z, hz⟩ := H.exists_isReading hs.2 hid b
    rw [hn] at hz
    exact ⟨fun z' hz' => (hWW hk s hs.1 b h.carries hi hW₀ g hz₀ hz).trans (H.unique hz hz'),
      fun h0 => (h0 _ hz).elim⟩
  have hz : ∀ z, H.IsReading (turnedSide W') i Q b z → z = 0 := fun z hz => by
    by_contra h0
    have hs' : ∀ n : FloerVertex (reversed X) .hat s, (n.diagram.spinGenerators s).Nonempty :=
      fun n => by_contra fun hn => h0 ((H.eq_zero_iff hz).2 (H.eq_zero hn b))
    exact hs ⟨hs', hz.isDiagramPair hs' hn hid⟩
  suffices key : H.map g z₀ = 0 from ⟨fun z h0 => key.trans (hz z h0).symm, fun _ => key⟩
  obtain ⟨t, ht, hdt⟩ | h0 := hH hadm hd hl hup
  swap
  · exact Subsingleton.elim _ _
  let nt := withClass n (isAdmissibleFor_hat hadm t)
  obtain ⟨z, hz'⟩ := H.exists_isReading (n := nt) hdt hid 0
  have hz0 := (H.eq_zero_iff hz').2 rfl
  refine (hWW hk t ht 0 (fun F' i₀' i' hi' W₁ hW₁ P' Q' g' y₀ y hy₀ hy => ?_) hi hW₀ g hz₀
    (hn ▸ hz')).trans hz0
  rw [(H.eq_zero_iff hy).2 rfl]
  obtain ⟨h1, h2⟩ := h.map_eq hi' hW₁ g' hy.mem_compl (hy.isSmoothEmbedding.2.2.2 _) hy₀
  by_cases hex : ∃ y, H.IsReading (turnedSide W) i' Q' b y
  swap
  · exact h2 (not_exists.1 hex)
  obtain ⟨y', hy'⟩ := hex
  refine (h1 y' hy').trans (by_contra fun h0 => ?_)
  have hs' : ∀ n : FloerVertex (reversed X) .hat s, (n.diagram.spinGenerators s).Nonempty :=
    fun n => by_contra fun hn => h0 ((H.eq_zero_iff hy').2 (H.eq_zero hn b))
  obtain ⟨m, e, hm, hmW, hi₁, he⟩ := hy.exists_isAdmissible ht
  exact hs ⟨hs', isDiagramPair_of_label_eq (ht m) (hs' (withClass m (isAdmissibleFor_hat hm s)))
    (ht nt) he (hy'.isDiagramPair hs' hmW hi₁) hdt⟩

end RefinedNotions.ClassTheory
