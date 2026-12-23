/-
Lemmas only: signed triples make matchings for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.TopCycle
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.LevelOrbits
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.EvenDifferentials
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairTops
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MiddlePair
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedTriple

/-!
# Signed triples for coordinate systems

The last two families of a signed triple, as after a small finger or a thin slide, are joined by
isotopies and handleslides.  So their homology with the absolute signs has no torsion.  When their
differential vanishes modulo two it vanishes then over the integers too, and the triangles through
the highest generator match the other two pairs for coordinate systems of orientations.

## Main results

* `RefinedNotions.SignedNaturality.exists_isMatching_of_isSignedTriple`: the matching.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_isSignedTriple`: the homology.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
open FloerTheory FloerTheory.Differences FarFloer.Signs FurtherProofs.ContactClass
open FloerTheory.TriangleLevels (signedDiscs)
open FurtherProofs.FloerNaturality (torsionGenerators)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Finitely many points** of a set off the circles take all values of domains on the set. -/
theorem exists_finite_subset_isDomain {D : PointedDiagram} {Q : Set D.Surface}
    (hQ : Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)) {p : D.Surface} (hp : p ∈ Q) :
    ∃ F ⊆ Q, F.Finite ∧ p ∈ F ∧ ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (g : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g →
        ∀ q ∈ Q, ∃ q' ∈ F, g q = g q' := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨B, hB, -, -, hmeet⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (W := ∅) finite_empty (empty_disjoint _)
  let U := offCurves (range ∘ D.lower) (range ∘ D.upper)
  have hU : U = (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ := by
    rw [iUnion_union_distrib]; rfl
  have hr : ∀ b, ∃ q ∈ Q, (Q ∩ connectedComponentIn U b).Nonempty →
      q ∈ connectedComponentIn U b := fun b => by
    by_cases h : (Q ∩ connectedComponentIn U b).Nonempty
    exacts [⟨h.some, h.some_mem.1, fun _ => h.some_mem.2⟩, ⟨p, hp, fun h' => absurd h' h⟩]
  choose r hrQ hr using hr
  refine ⟨insert p (r '' B), insert_subset hp (image_subset_iff.2 fun b _ => hrQ b),
    (hB.image r).insert p, mem_insert _ _, fun x y φ g hg q hq => ?_⟩
  obtain ⟨b, hb, hbq⟩ := hmeet q (hU ▸ hQ hq : q ∈ (⋃ k, _)ᶜ)
  rw [← hU] at hbq
  have e := connectedComponentIn_eq hbq
  exact ⟨r b, mem_insert_of_mem _ (mem_image_of_mem r hb), (hg.eq_of_mem_connectedComponentIn
    (fun k => (isCompact_range (D.lower_isSmoothEmbedding k).contMDiff.continuous).isClosed)
    (fun k => (isCompact_range (D.upper_isSmoothEmbedding k).contMDiff.continuous).isClosed)
    (hQ hq) (e ▸ hr b ⟨q, hq, e ▸ mem_connectedComponentIn (hQ hq)⟩)).symm⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} (hk : D.k = 1) {Δ : MultiAnalyticData D}
  {m : Fin D.k} {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {Q : Set D.Surface}
  (h : IsSignedTriple Δ m S S' Q) (hj : MOV.SystemsJoined (range D.w) (D.curve 1) (D.curve 2))
  (hzero : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
    (D.pair 1 2 (by decide)).hatDifferential J = 0)
  {f : Flavour} (hf : BddBelow f.levels ∨ HasStrongDomainAntichain (D.pair 0 1 (by decide)) S ∧
    HasLoopGuard (D.pair 0 2 (by decide)) ∅ Q S')

include hk h hj hzero hf

/-- **Signed triples make matchings for coordinate systems.** -/
theorem exists_isMatching_of_isSignedTriple :
    ∃ (o : TamedOrientations (D.pair 0 1 (by decide)))
      (o' : TamedOrientations (D.pair 0 2 (by decide))) (J J' : D.PathOn),
      IsCoordinateSystem o ∧ IsCoordinateSystem o' ∧ IsPlusRegular (Δ.pairData 0 1 (by decide)) J ∧
        IsPlusRegular (Δ.pairData 0 2 (by decide)) J' ∧
        ∃ (E : Type) (_ : Finite E) (e : S ⊕ (E ⊕ E) ≃ S') (F : S → S' → ℤ → ℤ),
          IsMatching e (tamedCount o m J S) (tamedCount o' m J' S') F f := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨θ, E, _, e, ht, htop, _, hcyc⟩ := h.exists_corner
  have hA : (D.pair 1 2 h12).IsAdmissible := ht.isAdmissibleDiagram hk
  have hX := areCrossing_curve_triple (D := D) h01 h12 h02
  -- the highest generator is a cycle for the absolute signs
  have hloops : ∀ n : Fin D.d → ℤ, ∃ (π : WhitneyClass (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) θ.1 θ.1) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.curve 1) (range ∘ D.curve 2) π g ∧
      IsMaslovIndex (range ∘ D.curve 1) (range ∘ D.curve 2) π 0 ∧ (∀ i, g (D.w i) = 0) ∧
      ∀ k t, (∀ j, D.curve 1 k (Circle.exp t) ∉ range (D.curve 2 j)) →
        HasJump g (D.curve 1 k) t (n k) := fun n =>
    let ⟨π, g, hg, hπ, hgQ, hjump⟩ := ht.loops n
    ⟨π, g, hg, hπ, fun i => Subsingleton.elim m i ▸ hgQ _ ht.basepoint_mem, hjump⟩
  have hθ : θ ∈ torsionGenerators D m 1 2 := fun φ μ n hμ hn =>
    PointedDiagram.maslovIndex_loop_of_jumps (D := D.pair 1 2 h12) hloops m hμ hn
  let obc := discOrientation (a := D.curve 1) (b := D.curve 2) (hX.isSmoothFamily 1)
    (hX.isSmoothFamily 2) (hX.crosses 1 2 (by decide))
  have hcyc' : ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∃ P ∈ O, Δ.IsRegularPath 3 1 2 h12 P ∧
        ∀ (y : D.Generator 1 2) (k : ℤ), signedDiscs obc P (D.w m) θ y k = 0 := fun O hO => by
    obtain ⟨P, hPO, hP, h0, -⟩ := hcyc _ hzero O hO
    refine ⟨P, hPO, hP.toIsRegularPath, fun y k => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · have e (t : Disc (D.curve 1) (D.curve 2) P θ y) : (absoluteRule D.Surface D.d).disc t =
          obc.diskSign (x := θ) (y := y) P t.1.1 t.2.1 :=
        dif_pos ⟨hX.isSmoothFamily 1, hX.isSmoothFamily 2, hX.crosses 1 2 (by decide)⟩
      refine (finsum_congr fun t : DiscLevels.LevelDisc (D.curve 1) (D.curve 2) (D.w m) P θ y 0 =>
        (e t.1).symm).trans ?_
      exact discs_eq_zero_of_hasFreeHomology hk hA hP.toIsRegularPath
        (hasFreeHomology_of_systemsJoined hk hA hj hP.toIsRegularPath) h0 hθ y
    · have : IsEmpty (DiscLevels.Counted (fun a b (t : Disc (D.curve 1) (D.curve 2) P a b) => t.1.1)
        (D.w m) θ y k) := ⟨fun t => hk0 (le_antisymm (Theta.multiplicity_nonpos_of_top
          (D := D.pair 1 2 h12) hloops htop m t.1.1.2 t.2)
            (nonneg_of_disc (Δ.pairData 1 2 h12) hP.path m _ _ t.1 k t.2))⟩
      exact finsum_of_isEmpty _
  -- finitely many points
  obtain ⟨F, hFQ, hF, hwF, hval⟩ := exists_finite_subset_isDomain (D := D.pair 0 2 h02)
    (fun p hp => mem_offCurves_of_notMem (ht.notMem p hp 0) (ht.notMem p hp 2)) ht.basepoint_mem
  have hguard : ∀ {W}, HasLoopGuard (D.pair 0 2 h02) W Q S' →
      HasLoopGuard (D.pair 0 2 h02) W F S' := fun hg x hx φ g hμ hd hW hpos =>
    hg x hx φ g hμ hd hW fun v hv => let ⟨q, hq, e⟩ := hval x x φ g hd v hv; e ▸ hpos q hq
  obtain ⟨J, J', hJ, hJ', G, hG⟩ := exists_isMatching_of_triangles Δ h01 h12 h02 (by decide) hk m
    (oab := discOrientation (a := D.curve 0) (b := D.curve 1) (hX.isSmoothFamily 0)
      (hX.isSmoothFamily 1) (hX.crosses 0 1 (by decide))) (obc := obc)
    (oac := discOrientation (a := D.curve 0) (b := D.curve 2) (hX.isSmoothFamily 0)
      (hX.isSmoothFamily 2) (hX.crosses 0 2 (by decide)))
    (fun Jab Jbc Jac hab _ _ => ⟨∅, ⟨triangleOrientation hX hab Jbc Jac⟩⟩) ht.antichain
    ht.isClassClosed ht.antichain_middle (isClassClosed_univ _) ht.isClassClosed'
    (fun x hx y _ v hv => ht.antichain_triangles x hx y v hv) (mem_univ θ) hcyc' e ht.small
    (fun q => (ht.unit q).mono fun K hK hr => hK hr _) hF (fun p hp => ht.notMem p (hFQ hp)) hwF
    (fun n => let ⟨φ, g, h₁, h₂, h₃, h₄⟩ := ht.loops n
      ⟨φ, g, h₁, h₂, fun p hp => h₃ p (hFQ hp), h₄⟩)
    (fun x => let ⟨ψ, g, h₁, h₂, h₃⟩ := ht.small_class x; ⟨ψ, g, h₁, h₂, fun p hp => h₃ p (hFQ hp)⟩)
    (fun q => let ⟨β, g, h₁, h₂, h₃⟩ := ht.lens q; ⟨β, g, h₁, h₂, fun p hp => h₃ p (hFQ hp)⟩)
    (fun y y' φ g hg h0 => ht.eq_of_domain y y' φ g hg fun q hq =>
      let ⟨q', hq', e⟩ := hval _ _ φ g hg q hq; e.trans (h0 q' hq'))
    (hf.imp (fun hb => ⟨hb, hguard ht.guard⟩) fun h => ⟨h.1, hguard h.2⟩)
  exact ⟨_, _, J, J', isCoordinateSystem_discOrientation _ _ _,
    isCoordinateSystem_discOrientation _ _ _, hJ, hJ', E, ‹_›, e, G, hG⟩

/-- **Signed triples match the homology for coordinate systems.** -/
theorem coordinateMatched_of_isSignedTriple :
    CoordinateMatched f (D.pair 0 1 (by decide)) (D.pair 0 2 (by decide)) S S' := by
  obtain ⟨o, o', J, J', ho, ho', hJ, hJ', E, _, e, F, hF⟩ :=
    exists_isMatching_of_isSignedTriple hk h hj hzero hf
  obtain ⟨_, _, _, _, ht, -⟩ := h.exists_corner
  have : Finite (D.Generator 0 1) := (D.pair 0 1 (by decide)).finite_generator
  have hoff : Q ⊆ offCurves (range ∘ D.curve 0) (range ∘ D.curve 2) := fun p hp =>
    mem_offCurves_of_notMem (ht.notMem p hp 0) (ht.notMem p hp 2)
  have : Nonempty D.Surface := ⟨D.w m⟩
  exact coordinateMatched_of_isPlusRegular hk hk ht.isClassClosed ht.isClassClosed'
    (hf.elim (fun hb => .inr ⟨ht.antichain, hb⟩) fun h => .inl h.1)
    (hf.elim (fun hb => .inr ⟨ht.guard.hasDomainAntichain hoff, hb⟩)
      fun h => .inl (h.2.hasStrongDomainAntichain hoff)) hJ hJ' ho ho' m m hF.nonempty_linearEquiv

end RefinedNotions.SignedNaturality

end
