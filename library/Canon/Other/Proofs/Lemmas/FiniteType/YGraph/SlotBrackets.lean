import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.FramingTransport
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotExpansion
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact

/-!
# Brackets of insertions lie in the Y-graph filtration

An alternating sum of classes of closed braids with Borromean braids inserted in `d` slots is, up
to sign, that of the surgeries on the sets of `d` Y-graphs in the homology sphere of the braid
without insertions: in each slot surgery on a model Y-graph inserts the Borromean braid.

## Main results

* `Canon.YGraphModel.IsBoxModel.slotSum_mem_yGraphFiltration`
* `Canon.YGraphModel.IsBoxModel.insertionBrackets_subset_yGraphFiltration`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff commutatorElement

namespace Canon

open UnknotTube (V)
open Link.IsOpenTubeFamily (sphereTube)

/-- Strand systems with one permutation have their components numbered alike, matched curves
passing at each time through places of one point. -/
theorem StrandSystem.exists_componentsEquiv {N : ℕ} (P Q : StrandSystem N) (h : Q.perm = P.perm) :
    ∃ r : Fin Q.toLink.numComponents ≃ Fin P.toLink.numComponents,
      (∀ p, r (Q.componentOf p) = P.componentOf p) ∧
      ∀ i t, ∃ p x, P.toLink.curve (r i) t = StrandSystem.sweep x (P.point p x) ∧
        Q.toLink.curve i t = StrandSystem.sweep x (Q.point p x) := by
  obtain ⟨σ', pt, c, a, j⟩ := Q
  obtain rfl : σ' = P.perm := h
  exact ⟨Equiv.refl _, fun p => rfl, fun i t => ⟨_, _, rfl, rfl⟩⟩

namespace BraidGroup

variable {N : ℕ}

/-- Surgery on tubes of a link matched with a closed word, framed by the numbers of the positions,
gives the class that the word presents. -/
theorem exists_isClosureClass_of_gluing {w : BraidWord N} {φ : Fin N → ℤ}
    (hex : ∃ c, IsClosureClass (ofWord w) φ c) {L : Link} {f : Fin N → Fin L.numComponents}
    (hm : w.closedLink.IsIsotopicMatching L w.componentAt f)
    {T : Fin L.numComponents → ℝ × ℂ → V} {n : Fin L.numComponents → ℤ}
    (hT : L.HasTubeFramings T n) (hn : ∀ p, n (f p) = φ p) {M : ClosedOrientedManifold 3}
    {σ : Fin L.numComponents → Circle × ℂ → M.carrier} {χ : SphereThree → M.carrier}
    (g : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) M.orientation (sphereTube T) σ χ) :
    ∃ hM : IsIntegralHomologySphere M.carrier,
      IsClosureClass (ofWord w) φ (OrientedHomologySphere.mk M hM).toClass := by
  obtain ⟨c, hc⟩ := hex
  obtain ⟨u, hu, Mc, hφ, hMc, -⟩ := hc.exists_closedLink rfl
  obtain ⟨hg, hl⟩ := w.exists_isLabelledClosure_closedLink
  obtain ⟨e, η, k, hk, he⟩ := hm
  obtain ⟨v, hv, hnv⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L n
  obtain rfl : n = SpatialFramedLink.framingNumber ⟨L, v, hv⟩ := funext fun i => (hnv i).symm
  have hiso : SpatialFramedLink.IsIsotopic ⟨w.closedLink, u, hu⟩ ⟨L, v, hv⟩ :=
    ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨w.closedLink, u, hu⟩)
      (G := ⟨L, v, hv⟩) e η k hk fun i => by
        obtain ⟨p, rfl⟩ := w.componentAt_surjective i
        rw [he, hn, hφ]⟩
  have g' := hT.1.isSurgeryGluing_of_isFramedSurgeryGluing g
  have hdet := ClosedOrientedManifold.IsPresentedBy.isUnit_det
    (M := Mc.toClosedOrientedManifold) (F := ⟨L, v, hv⟩)
    ⟨_, hMc.of_isIsotopicUnoriented hiso.symm.isIsotopicUnoriented, .refl _⟩
    Mc.isIntegralHomologySphere
  have hM := SpatialFramedLink.isIntegralHomologySphere_of_isUnit_det
    (F := ⟨L, v, hv⟩) hT g' hdet
  have hpres : SpatialFramedLink.IsSurgeryPresentation ⟨L, v, hv⟩ M.orientation :=
    ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, T, χ, _, hT, g'⟩
  exact ⟨hM, w.closedLink, _, _, u, hu, w.componentAt, _, hl, hφ,
    hpres.of_isIsotopicUnoriented hiso.isIsotopicUnoriented, rfl⟩

end BraidGroup

namespace YGraphSurgery

/-- Surgery on the tubes of a link and of a family of Y-graphs off it is surgery on the link moved
by a gluing map of the family which gives the sphere back, with the same framing numbers. -/
theorem exists_surgery_moved (hstd : IsStandardYGraphTubes BorromeanTubes.standardTubes)
    {θ : Bool × Fin 3 → Circle × ℂ → V} (hθ : IsStandardYGraphTubes θ) {ι : Type} [Finite ι]
    {e : ι → V → SphereThree} (he : IsYGraphFamily (ManifoldOrientation.sphere 3) e)
    {σS : ι × Bool × Fin 3 → Circle × ℂ → SphereThree} {χS : SphereThree → SphereThree}
    (gS : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c : ι × Bool × Fin 3 => e c.1 ∘ θ c.2) σS χS)
    {L L' : Link} (r : Fin L'.numComponents ≃ Fin L.numComponents)
    (hnorth : ∀ y, y ≠ SphereThree.northPole →
      (∀ c : ι × Bool × Fin 3, y ∉ coreCircle (e c.1 ∘ θ c.2)) → χS y ≠ SphereThree.northPole)
    (hcurve : ∀ i t, χS (toSphereThree (L.curve (r i) t)) = toSphereThree (L'.curve i t))
    (hoff : ∀ i t a, toSphereThree (L.curve i t) ∉ e a '' yGraphDomain)
    {T : Fin L.numComponents → ℝ × ℂ → V} {m : Fin L.numComponents → ℤ}
    (hT : L.HasTubeFramings T m)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    (hdis : ∀ i (c : ι × Bool × Fin 3), Disjoint (range (sphereTube T i)) (range (e c.1 ∘ θ c.2)))
    {M : ClosedOrientedManifold 3} {σM : Fin L.numComponents → Circle × ℂ → M.carrier}
    {χM : SphereThree → M.carrier}
    (gM : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) M.orientation (sphereTube T) σM χM) :
    ∃ (MS : ClosedOrientedManifold 3) (T' : Fin L'.numComponents → ℝ × ℂ → V)
      (σ' : Fin L'.numComponents → Circle × ℂ → MS.carrier) (χ : SphereThree → MS.carrier),
      L'.HasTubeFramings T' (fun i => m (r i)) ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) MS.orientation (sphereTube T') σ' χ ∧
      IsFramedSurgery M.orientation MS.orientation
        (fun c : ι × Bool × Fin 3 => χM ∘ (e c.1 ∘ θ c.2)) := by
  set τS := fun c : ι × Bool × Fin 3 => e c.1 ∘ θ c.2
  have hlink : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (Sum.elim (sphereTube T) τS) := by
    refine ⟨Sum.rec hl.tube gS.link.tube, ?_, inferInstance⟩
    rintro (i | c) (j | c') hne
    exacts [hl.disjoint fun e => hne (congrArg _ e), hdis i c', (hdis j c).symm,
      gS.link.disjoint fun e => hne (congrArg _ e)]
  obtain ⟨MS, σ₂, χ₂, g₂⟩ := hlink.exists_isFramedSurgery
  obtain ⟨η, hη⟩ := gM.sublink g₂
  let E := (Equiv.sumCongr (Equiv.refl (ι × Bool × Fin 3)) r).trans (Equiv.sumComm _ _)
  have g₂' := g₂.reindex E
  rw [show Sum.elim (sphereTube T) τS ∘ ⇑E = Sum.elim τS (fun i => sphereTube T (r i)) from
    funext fun c => by cases c <;> rfl] at g₂'
  obtain ⟨χ, hχ⟩ := gS.sublink g₂'
  -- the moved tubes are tubes of the moved link
  have hcore : ∀ i t, χS (sphereTube T (r i) (Link.tubeCover (t, 0))) =
      toSphereThree (L'.curve i t) := fun i t => by
    rw [← hcurve]
    exact congrArg χS (congrArg toSphereThree
      ((Link.onSolidTorus_tubeCover (hT.1.periodic (r i)) (t, 0)).trans (hT.1.core (r i) t)))
  have hav : ∀ i q, (χS ∘ sphereTube T (r i)) q ≠ SphereThree.northPole := fun i q =>
    hnorth _ (toSphereThree_ne_northPole _) fun c hm =>
      disjoint_left.1 (hdis (r i) c) (mem_range_self q) (coreCircle_subset_range _ hm)
  obtain ⟨T', m', hT', hT'eq⟩ := L'.exists_tubeFramings_of_sphereTubes
    (τ := fun i => χS ∘ sphereTube T (r i)) hχ.link hav hcore
  -- the framing numbers are kept
  have hm' : m' = fun i => m (r i) := funext fun i => by
    refine framing_eq_of_gluing hstd hθ he gS hT hT' (hl.tube (r i)) ?_
      (fun a => disjoint_left.2 ?_) (hdis (r i)) (hT'eq i)
    · rw [hT'eq i]
      exact hχ.link.tube i
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hoff (r i) t a
  refine ⟨MS, T', (σ₂ ∘ ⇑E) ∘ Sum.inr, χ, hm' ▸ hT', ?_, ⟨_, η, hη⟩⟩
  rw [show sphereTube T' = fun i => χS ∘ sphereTube T (r i) from funext hT'eq]
  exact hχ

end YGraphSurgery

namespace YGraphModel

open StrandSystem BraidGroup
open BraidWord (blocksWord track)

variable {N n d : ℕ} {e : V → V} {θ σ : Bool × Fin 3 → Circle × ℂ → V} {ψ : V → V} {K : Set V}
  {U : Track 3} {J : BraidWord 3}

/-- The blocks in `S` carry the word of the model. -/
def slotWords (J : BraidWord 3) (S : Finset (Fin d)) (k : Fin d) : BraidWord 3 :=
  if k ∈ S then J else []

namespace IsBoxModel

variable (h : IsBoxModel e θ σ ψ K U J)

include h

theorem ofWord_mem_commutator : ofWord J ∈ ⁅pureBraidGroup 3, pureBraidGroup 3⁆ := by
  have hn : (pureBraidGroup 3).Normal := MonoidHom.normal_ker _
  have hb : borromeanBraid 3 ∈ ⁅pureBraidGroup 3, pureBraidGroup 3⁆ :=
    Subgroup.commutator_mem_commutator (MonoidHom.mem_ker.2 (toPerm_natGen_sq 3 0))
      (MonoidHom.mem_ker.2 (toPerm_natGen_sq 3 1))
  obtain ⟨g, hg | hg⟩ := h.exists_conj <;> rw [hg]
  · exact (inferInstance : (⁅pureBraidGroup 3, pureBraidGroup 3⁆).Normal).conj_mem _ hb g
  · exact (inferInstance : (⁅pureBraidGroup 3, pureBraidGroup 3⁆).Normal).conj_mem _ (inv_mem hb) g

theorem toPerm_slotWords (S : Finset (Fin d)) (k : Fin d) :
    toPerm (ofWord (slotWords J S k)) = 1 := by
  by_cases hk : k ∈ S
  · rw [slotWords, if_pos hk]
    exact toPerm_eq_one_of_mem_commutator h.ofWord_mem_commutator
  · simp [slotWords, hk, ofWord]

/-- The closed word with the Borromean word in the slots of `S` is isotopic to the word followed by
the track of the model in these slots. -/
theorem isIsotopicMatching_slotSystem (hN : n + 3 * d ≤ N) (v : BraidWord N)
    (S : Finset (Fin d)) :
    (v ++ blocksWord n hN (slotWords J S)).closedLink.IsIsotopicMatching
      (slotSystem hN v (h.isBlockMotion_slotMotion S)).toLink
      (v ++ blocksWord n hN (slotWords J S)).componentAt
      (slotSystem hN v (h.isBlockMotion_slotMotion S)).componentOf := by
  obtain ⟨H, hs, hrest, hinj, h₀, h₁⟩ := h.exists_family
  refine isIsotopicMatching_closedLink_slotSystem hN v _ (h.toPerm_slotWords S) _
    (fun k => if k ∈ S then H else fun _ q _ => base q) (fun k q => ?_)
    (fun k u hu q t ht => ?_) (fun k u hu t => ?_) (fun k q t => ?_) fun k q t => ?_
  all_goals by_cases hk : k ∈ S <;> simp only [hk, slotWords, slotMotion, if_true, if_false]
  exacts [hs q, contDiff_const, hrest u hu q t ht, hinj u hu t, base_injective, h₀ q t,
    by simp [track, BraidWord.strandX, BraidWord.strandY, base], h₁ q t]

omit h in
theorem ofWord_append_blocksWord (hN : n + 3 * d ≤ N) (v : BraidWord N) (S : Finset (Fin d)) :
    ofWord (v ++ blocksWord n hN (slotWords J S)) =
      ofWord v * blockBraid n hN fun k => if k ∈ S then ofWord J else 1 := by
  rw [ofWord_append, ofWord_blocksWord]
  congr 2
  funext k
  by_cases hk : k ∈ S <;> simp [slotWords, hk, ofWord]

omit h in
/-- The curves of two closed systems of slots at a time, in one period. -/
theorem exists_slotPoints_eq (hN : n + 3 * d ≤ N) (v : BraidWord N)
    {F F' : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d)
    (hF' : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F' d) :
    ∃ r : Fin (slotSystem hN v hF').toLink.numComponents ≃
        Fin (slotSystem hN v hF).toLink.numComponents,
      (∀ p, r ((slotSystem hN v hF').componentOf p) = (slotSystem hN v hF).componentOf p) ∧
      ∀ i t, ∃ p x, x ∈ Ico (0 : ℝ) 1 ∧
        (slotSystem hN v hF).toLink.curve (r i) t = sweep x (slotPoint n v F p x) ∧
        (slotSystem hN v hF').toLink.curve i t = sweep x (slotPoint n v F' p x) := by
  obtain ⟨r, hr, hc⟩ :=
    StrandSystem.exists_componentsEquiv (slotSystem hN v hF) (slotSystem hN v hF') rfl
  refine ⟨r, hr, fun i t => ?_⟩
  obtain ⟨p, x, h₁, h₂⟩ := hc i t
  exact ⟨_, Int.fract x, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    h₁.trans (sweep_slotSystem_point hN v hF p x), h₂.trans (sweep_slotSystem_point hN v hF' p x)⟩

/-- The framing numbers of a class are constant along the strands of the closed word. -/
theorem framing_componentOf (hN : n + 3 * d ≤ N) {v : BraidWord N} {φ : Fin N → ℤ}
    (hex : ∃ c, IsClosureClass (ofWord v) φ c) (p : Fin N) :
    φ ((slotSystem hN v (h.isBlockMotion_slotMotion (d := d) ∅)).componentEquiv.symm
      ((slotSystem hN v (h.isBlockMotion_slotMotion (d := d) ∅)).componentOf p)).out = φ p := by
  obtain ⟨c, hc⟩ := hex
  set P := slotSystem hN v (h.isBlockMotion_slotMotion (d := d) ∅)
  rw [StrandSystem.componentOf, Equiv.symm_apply_apply]
  have hab : P.perm.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid P.perm) p).out p :=
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid P.perm) p
  obtain ⟨i, -, hi⟩ := hab.exists_pow_eq'
  conv_rhs => rw [← hi]
  generalize (Quotient.mk (Equiv.Perm.SameCycle.setoid P.perm) p).out = a
  clear hi hab
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    set b := (P.perm ^ i) a
    have hp : P.perm b = (toPerm (ofWord v))⁻¹ b := by
      simp [P, slotSystem, Track.close, Track.appendAt, blockTrack, track]
    rw [hp]
    conv_lhs => rw [← (toPerm (ofWord v)).apply_symm_apply b]
    exact hc.apply_toPerm _

/-- The Y-graphs of a set of slots. -/
theorem isYGraphFamily_slotYGraph_subtype (v : BraidWord N) (S : Finset (Fin d)) :
    IsYGraphFamily (ManifoldOrientation.sphere 3) (fun a : S => slotYGraph e n v d a) :=
  ⟨fun a => h.isYGraph_slotYGraph v a.1, fun a b hab =>
    (h.isYGraphFamily_slotYGraph v).disjoint (i := a.1) (j := b.1) (Subtype.coe_injective.ne hab)⟩

/-- An alternating sum over the slots of closed braids with the word of the model lies in the
Y-graph filtration. -/
theorem slotSum_mem_yGraphFiltration (hstd : IsStandardYGraphTubes BorromeanTubes.standardTubes)
    (hN : n + 3 * d ≤ N) (φ : Fin N → ℤ) (β : BraidGroup N) :
    slotSum n hN φ β (ofWord J) ∈ yGraphFiltration ℚ d := by
  rw [slotSum_eq_sum_finset]
  refine Submodule.smul_mem _ _ ?_
  have hmem : ∀ S : Finset (Fin d), (blockBraid n hN fun k => if k ∈ S then ofWord J else 1) ∈
      ⁅pureBraidGroup N, pureBraidGroup N⁆ := fun S => blockBraid_mem_commutator hN fun k => by
    by_cases hk : k ∈ S
    · simpa [hk] using h.ofWord_mem_commutator
    · simp [hk]
  by_cases hex : ∃ c, IsClosureClass β φ c
  swap
  · -- no homology sphere at all
    convert (yGraphFiltration ℚ d).zero_mem
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [closureClass_of_not ((exists_isClosureClass_mul_iff (hmem S)).not.2 hex), smul_zero]
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  have hexS : ∀ S : Finset (Fin d),
      ∃ c, IsClosureClass (ofWord (v ++ blocksWord n hN (slotWords J S))) φ c := fun S => by
    rw [ofWord_append_blocksWord hN v S]
    exact (exists_isClosureClass_mul_iff (hmem S)).2 hex
  set P := fun S : Finset (Fin d) => slotSystem hN v (h.isBlockMotion_slotMotion S)
  set L := (P ∅).toLink
  -- the framing numbers of the components
  set nL : Fin L.numComponents → ℤ := fun i => φ ((P ∅).componentEquiv.symm i).out
  have hnL : ∀ p, nL ((P ∅).componentOf p) = φ p := fun p => h.framing_componentOf hN hex p
  -- tubes off the tubes of the Y-graphs
  obtain ⟨C, hC, hCd, hθC⟩ := h.exists_compact
  set Q : Set SphereThree := ⋃ k, slotYGraph e n v d k '' C
  have hQ : IsCompact Q := isCompact_iUnion fun k => hC.image_of_continuousOn fun p hp =>
    (((h.isYGraph_slotYGraph v k).isLocalDiffeomorphAt p (hCd hp)).contMDiffAt.continuousAt
      ).continuousWithinAt
  have hoff : ∀ (i : Fin L.numComponents) t k,
      toSphereThree (L.curve i t) ∉ slotYGraph e n v d k '' yGraphDomain := fun i t k => by
    obtain ⟨r, -, hc⟩ := exists_slotPoints_eq hN v (h.isBlockMotion_slotMotion (d := d) ∅)
      (h.isBlockMotion_slotMotion ∅)
    obtain ⟨p, x, hx, hcur, -⟩ := hc (r.symm i) t
    rw [Equiv.apply_symm_apply] at hcur
    rw [hcur]
    exact h.slotPoint_notMem_yGraph v hN p hx k
  have hdisQ : Disjoint L.sphereImage Q := disjoint_left.2 fun y hy hm => by
    obtain ⟨_, hy', rfl⟩ := hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact hoff i t k (image_mono hCd hk)
  obtain ⟨T, hT, hl, hTQ⟩ := L.exists_orientedTubes_disjoint nL hQ.isClosed hdisQ
  have hτQ : ∀ k c, range (slotYGraph e n v d k ∘ θ c) ⊆ Q := fun k c => by
    rw [range_comp]
    exact (image_mono (hθC c)).trans (subset_iUnion (fun k => slotYGraph e n v d k '' C) k)
  obtain ⟨M, σM, χM, gM⟩ := hl.exists_isFramedSurgery
  -- the surgery on the Y-graphs of each set of slots
  have key : ∀ S : Finset (Fin d), ∃ N' : OrientedHomologySphere,
      IsFramedSurgery M.orientation N'.orientation
        (fun c : S × Bool × Fin 3 => χM ∘ (slotYGraph e n v d c.1 ∘ θ c.2)) ∧
      IsClosureClass (ofWord (v ++ blocksWord n hN (slotWords J S))) φ N'.toClass := fun S => by
    obtain ⟨σS, χS, gS, hmove, hnorth⟩ := h.exists_slotGluing v hN S
    obtain ⟨r, hr, hc⟩ := exists_slotPoints_eq hN v (h.isBlockMotion_slotMotion (d := d) ∅)
      (h.isBlockMotion_slotMotion S)
    have hcurve : ∀ i t, χS (toSphereThree (L.curve (r i) t)) =
        toSphereThree ((P S).toLink.curve i t) := fun i t => by
      obtain ⟨p, x, hx, h₁, h₂⟩ := hc i t
      rw [h₁, hmove p x hx, h₂]
    obtain ⟨MS, T', σ', χ, hT', g', hsurg⟩ := YGraphSurgery.exists_surgery_moved hstd
      h.isStandardTubes (h.isYGraphFamily_slotYGraph_subtype v S) gS (L := L) (L' :=
          (P S).toLink) r hnorth hcurve (fun i t a => hoff i t a) hT hl
      (fun i c => (hTQ i).mono_right (hτQ _ _)) gM
    obtain ⟨hMS, hclass⟩ := exists_isClosureClass_of_gluing (hexS S)
      (h.isIsotopicMatching_slotSystem hN v S) hT' (fun p => by rw [hr]; exact hnL p) g'
    exact ⟨⟨MS, hMS⟩, hsurg, hclass⟩
  choose Ms hMs hclass using key
  -- the Y-graphs in the manifold of the braid
  obtain ⟨hMhom, -⟩ := exists_isClosureClass_of_gluing (hexS ∅)
    (h.isIsotopicMatching_slotSystem hN v ∅) hT hnL gM
  have hcompl : ∀ k, slotYGraph e n v d k '' yGraphDomain ⊆
      (⋃ i, coreCircle (sphereTube T i))ᶜ := fun k y hy hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
    obtain ⟨p, hp⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
    refine hoff i p.1 k ?_
    rwa [← hT.1.core i p.1, show (p.1, (0 : ℂ)) = p from
      Prod.ext rfl (congrArg Prod.snd hp :).symm,
      ← Link.onSolidTorus_tubeCover (hT.1.periodic i), hp]
  refine Submodule.subset_span ⟨⟨M, hMhom⟩, fun k => χM ∘ slotYGraph e n v d k,
    fun c => χM ∘ (slotYGraph e n v d c.1 ∘ θ c.2), Ms, ⟨⟨fun k => ?_, fun j k hjk => ?_⟩,
      θ, h.isStandardTubes, fun k c => rfl⟩, fun S => ?_, ?_⟩
  · exact (h.isYGraph_slotYGraph v k).comp_of_subset (hcompl k) gM.injOn
      (fun p hp => gM.isLocalDiffeomorphAt hp) fun p hp => gM.preservesOrientationAt hp
  · show Disjoint _ _
    rw [image_comp, image_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e'⟩
    obtain rfl := gM.injOn (hcompl k hy') (hcompl j hy) e'
    exact disjoint_left.1 ((h.isYGraphFamily_slotYGraph (n := n) v).disjoint hjk) hy hy'
  · let E : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} ≃ S × Bool × Fin 3 :=
      ⟨fun c => (⟨c.1.1, c.2⟩, c.1.2), fun c => ⟨(c.1.1, c.2), c.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hS := (hMs S).reindex E
    exact hS
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← ofWord_append_blocksWord hN v S, (hclass S).closureClass_eq, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- Brackets of Borromean insertions lie in the Y-graph filtration. -/
theorem insertionBrackets_subset_yGraphFiltration
    (hstd : IsStandardYGraphTubes BorromeanTubes.standardTubes) (d : ℕ) :
    insertionBrackets d ⊆ yGraphFiltration ℚ d :=
  (insertionBrackets_subset_slotBrackets d).trans <| Set.insert_subset (Submodule.zero_mem _) <|
    slotBrackets_subset_of_slotSum_mem h.exists_conj fun _ _ hN φ β _ =>
      h.slotSum_mem_yGraphFiltration hstd hN φ β

end IsBoxModel

end YGraphModel

end Canon

end
