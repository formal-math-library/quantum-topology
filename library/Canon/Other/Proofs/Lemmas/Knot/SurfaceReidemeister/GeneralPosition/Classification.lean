import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Transversality
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.MarkBase

/-!
# The events of a moving link without degenerations

The excluded degenerations are unchanged by changes of coordinates of the surface. A moving link
that avoids them in coordinates at enough points has at every interior time a generic projection
or one cusp, one tangency or one triple point, simple and unfolding with nonzero speed.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p}

/-- None of the excluded degenerations occurs in coordinates at points of `S`. -/
structure IsNondegenerate (G : SurfaceFamily A) (S : Set F) : Prop where
  flatCusp : G.Avoids S CurveFamily.flatCusp
  degenerateCusp : G.Avoids S CurveFamily.degenerateCusp
  slowCusp : G.Avoids S CurveFamily.slowCusp
  cuspOnBranch : G.Avoids S CurveFamily.cuspOnBranch
  twoCusps : G.Avoids S CurveFamily.twoCusps
  cuspWithTangency : G.Avoids S CurveFamily.cuspWithTangency
  cuspWithTriple : G.Avoids S CurveFamily.cuspWithTriple
  osculation : G.Avoids S CurveFamily.osculation
  slowTangency : G.Avoids S CurveFamily.slowTangency
  tangencyOnBranch : G.Avoids S CurveFamily.tangencyOnBranch
  twoTangencies : G.Avoids S CurveFamily.twoTangencies
  tangencyWithTriple : G.Avoids S CurveFamily.tangencyWithTriple
  quadruplePoint : G.Avoids S CurveFamily.quadruplePoint
  twoTriples : G.Avoids S CurveFamily.twoTriples
  slowTriple : G.Avoids S CurveFamily.slowTriple

variable (G : SurfaceFamily A) {τ : ℝ}

/-- Between the coordinates at two points the jets change by a linear map and a bilinear one. -/
lemma exists_jet_transition (hτ : τ ∈ Icc (0 : ℝ) 1) {b c : F} {a : Fin G.numComponents × ℝ}
    (hb : G.shadow a.1 (τ, a.2) ∈ A.base b) (hc : G.shadow a.1 (τ, a.2) ∈ A.base c) :
    ∃ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ),
      (∀ a' : Fin G.numComponents × ℝ, G.shadow a'.1 (τ, a'.2) = G.shadow a.1 (τ, a.2) →
        let j := planeJet (G.plane b a'.1) (τ, a'.2)
        let k := planeJet (G.plane c a'.1) (τ, a'.2)
        k 1 = L (j 1) ∧ k 2 = B (j 1) (j 1) + L (j 2) ∧ (j 1 = 0 → k 3 = L (j 3)) ∧
          k 4 = L (j 4) ∧ k 5 = B (j 4) (j 1) + L (j 5)) := by
  refine ⟨fderiv ℝ (A.transition b c) (G.plane b a.1 (τ, a.2)),
    fderiv ℝ (fderiv ℝ (A.transition b c)) (G.plane b a.1 (τ, a.2)), fun a' ha' => ?_⟩
  have hsh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G.shadow a'.1) :=
    A.contMDiff_proj.comp (G.contMDiff a'.1)
  have hb' : G.shadow a'.1 (τ, a'.2) ∈ A.base b := ha' ▸ hb
  have hc' : G.shadow a'.1 (τ, a'.2) ∈ A.base c := ha' ▸ hc
  set U : Set (ℝ × ℝ) := G.shadow a'.1 ⁻¹' (A.base b ∩ A.base c ∩ I.interior F)
  have hU : IsOpen U := (((A.isOpen_base b).inter (A.isOpen_base c)).inter
    (ModelWithCorners.isOpen_interior (n := ∞) (by simp))).preimage hsh.continuous
  have hmem : (τ, a'.2) ∈ U := ⟨⟨hb', hc'⟩, G.isInteriorPoint τ hτ a'.1 a'.2⟩
  have hmaps : MapsTo (G.plane b a'.1) U (A.overlap b c) := fun w hw => by
    refine ⟨(A.mem_coordImage hw.1.1).2 hw.2, ?_⟩
    show A.coordPoint b (surfaceCoord I A.model b (G.shadow a'.1 w)) ∈ A.base c
    rw [A.coordPoint_surfaceCoord hw.1.1]
    exact hw.1.2
  have hg : EqOn (G.plane c a'.1) (fun w => A.transition b c (G.plane b a'.1 w)) U := fun w hw => by
    show surfaceCoord I A.model c _ = surfaceCoord I A.model c (A.coordPoint b _)
    rw [plane, A.coordPoint_surfaceCoord hw.1.1]
  have he : G.plane b a'.1 (τ, a'.2) = G.plane b a.1 (τ, a.2) := by rw [plane, plane, ha']
  have h := planeJet_comp hU (fun w hw => (G.contDiffAt_plane hw.1.1).contDiffWithinAt)
    (A.isOpen_overlap b c) (A.contDiffOn_transition b c) hmaps hmem hg
  rw [he] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

variable {G} {S : Set F}

/-- Dependent velocities at a common point, the second nonzero, are proportional in every
coordinates there. -/
lemma exists_smul_of_dependent {a b : Fin G.numComponents × ℝ}
    (hm : G.shadow a.1 (τ, a.2) = G.shadow b.1 (τ, b.2))
    (hb : G.velocity τ b ≠ 0)
    (hd : ¬LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b]) :
    ∃ k : ℝ, ∀ c, G.shadow a.1 (τ, a.2) ∈ A.base c →
      planeJet (G.plane c a.1) (τ, a.2) 1 = k • planeJet (G.plane c b.1) (τ, b.2) 1 := by
  rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hb] at hd
  push Not at hd
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, fun c hc => ?_⟩
  show partialParam _ _ = k • partialParam _ _
  rw [G.partialParam_plane hc, G.partialParam_plane (hm ▸ hc), ← hm, ← map_smul, hk]

/-- Zero velocity is zero in every coordinates. -/
lemma planeJet_one_eq_zero {x : Fin G.numComponents × ℝ} (hx : G.velocity τ x = 0) {c : F}
    (hc : G.shadow x.1 (τ, x.2) ∈ A.base c) : planeJet (G.plane c x.1) (τ, x.2) 1 = 0 := by
  show partialParam _ _ = 0
  rw [G.partialParam_plane hc, hx, map_zero]

omit [IsManifold I ∞ F] in
/-- The coordinates of two parameters over one point agree. -/
lemma planeJet_zero_eq {a b : Fin G.numComponents × ℝ}
    (hm : G.shadow a.1 (τ, a.2) = G.shadow b.1 (τ, b.2)) (c : F) :
    planeJet (G.plane c a.1) (τ, a.2) 0 = planeJet (G.plane c b.1) (τ, b.2) 0 := by
  simp [planeJet, plane, hm]

variable (hG : G.IsNondegenerate S) (hS : ∀ x, ∃ c ∈ S, x ∈ A.base c) (hτ : τ ∈ Ioo (0 : ℝ) 1)
include hG hS hτ

/-- A parameter of zero velocity lies under no other. -/
lemma IsNondegenerate.not_isMeeting_cusp {x : Fin G.numComponents × ℝ}
    (hx : G.velocity τ x = 0) (q : Fin G.numComponents × ℝ) : ¬G.IsMeeting τ x q := fun hm => by
  obtain ⟨c, hcS, hc⟩ := hS (G.shadow x.1 (τ, x.2))
  refine hG.cuspOnBranch τ hτ ![x, q] (by simp [Fin.forall_fin_two, hm.2]) ![] ![c, c]
    (by simp [Fin.forall_fin_two, hcS, hc, ← hm.1]) ?_
  simp [Fin.forall_fin_two, CurveFamily.cuspOnBranch, planeJet_one_eq_zero hx hc,
    planeJet_zero_eq hm.1 c]

/-- At a meeting the velocity of the second branch does not vanish. -/
lemma IsNondegenerate.velocity_ne_zero {a b : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) : G.velocity τ b ≠ 0 := fun h =>
  hG.not_isMeeting_cusp hS hτ h a hm.symm

/-- At a cusp nothing else happens and it is simple. -/
lemma IsNondegenerate.isCuspAt {x : Fin G.numComponents × ℝ} (hx : G.velocity τ x = 0) :
    G.IsCuspAt τ x := by
  obtain ⟨c, hcS, hc⟩ := hS (G.shadow x.1 (τ, x.2))
  obtain ⟨L, B, h⟩ := G.exists_jet_transition (Ioo_subset_Icc_self hτ) (A.mem_base _) hc
  obtain ⟨-, e2, e3, -, e5⟩ := h x rfl
  set j := planeJet (G.plane (G.shadow x.1 (τ, x.2)) x.1) (τ, x.2) with hj
  have hj1 : j 1 = 0 := planeJet_one_eq_zero hx (A.mem_base _)
  have e1 := planeJet_one_eq_zero hx hc
  simp only [hj1, map_zero, zero_add] at e2 e5
  have he3 := e3 hj1
  have hw : j 2 ≠ 0 := fun h0 => by
    refine hG.flatCusp τ hτ ![x] (by simp) ![] ![c] (by simp [hcS, hc]) ?_
    rw [h0, map_zero] at e2
    simp only [Fin.forall_fin_two, CurveFamily.flatCusp, Matrix.cons_val, CurveFamily.jet_apply]
    exact ⟨e1, e2⟩
  have hcs : ∀ {d e}, G.IsMeeting τ d e → ¬SameParam x d := fun {d e} hm hs =>
    hG.not_isMeeting_cusp hS hτ hx e (hm.congr hs.symm ⟨rfl, 0, by simp⟩)
  refine ⟨hx, fun q hq => ?_, fun h0 => ?_, fun h0 => ?_, hG.not_isMeeting_cusp hS hτ hx,
    fun d e hm => ?_, fun d e f hde hdf => ?_⟩
  · by_contra hne
    obtain ⟨c', hcS', hc'⟩ := hS (G.shadow q.1 (τ, q.2))
    have e1' := planeJet_one_eq_zero hq hc'
    refine hG.twoCusps τ hτ ![x, q] (by simp [Fin.forall_fin_two, hne]) ![] ![c, c']
      (by simp [Fin.forall_fin_two, hcS, hc, hcS', hc']) ?_
    simp only [Fin.forall_fin_two, CurveFamily.twoCusps, Matrix.cons_val, CurveFamily.jet_apply]
    exact ⟨e1, e1'⟩
  · obtain ⟨k, hk⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero hw h0
    refine hG.degenerateCusp τ hτ ![x] (by simp) ![k] ![c] (by simp [hcS, hc]) ?_
    simp only [Fin.forall_fin_two, CurveFamily.degenerateCusp, Matrix.cons_val,
      CurveFamily.jet_apply, _root_.sub_apply, _root_.smul_apply]
    refine ⟨e1, ?_⟩
    rw [he3, e2, show j 3 = k • j 2 from hk, map_smul, sub_self]
  · obtain ⟨k, hk⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero hw h0
    refine hG.slowCusp τ hτ ![x] (by simp) ![k] ![c] (by simp [hcS, hc]) ?_
    simp only [Fin.forall_fin_two, CurveFamily.slowCusp, Matrix.cons_val,
      CurveFamily.jet_apply, _root_.sub_apply, _root_.smul_apply]
    refine ⟨e1, ?_⟩
    rw [e5, e2, show j 5 = k • j 2 from hk, map_smul, sub_self]
  · by_contra hd
    obtain ⟨c', hcS', hcd⟩ := hS (G.shadow d.1 (τ, d.2))
    obtain ⟨k, hk⟩ := exists_smul_of_dependent hm.1 (hG.velocity_ne_zero hS hτ hm) hd
    refine hG.cuspWithTangency τ hτ ![x, d, e]
      (by simp [Fin.forall_fin_succ, hcs hm, hcs hm.symm, hm.2]) ![k] ![c, c', c']
      (by simp [Fin.forall_fin_succ, hcS, hc, hcS', hcd, ← hm.1]) ?_
    simp [Fin.forall_fin_succ, CurveFamily.cuspWithTangency, e1, hk c' hcd,
      planeJet_zero_eq hm.1 c']
  · by_contra hne
    obtain ⟨c', hcS', hcd⟩ := hS (G.shadow d.1 (τ, d.2))
    refine hG.cuspWithTriple τ hτ ![x, d, e, f]
      (by simp [Fin.forall_fin_succ, hcs hde, hde.2, hdf.2, hne, hcs hde.symm, hcs hdf.symm])
      ![] ![c, c', c', c']
      (by simp [Fin.forall_fin_succ, hcS, hc, hcS', hcd, ← hde.1, ← hdf.1]) ?_
    simp [Fin.forall_fin_succ, CurveFamily.cuspWithTriple, e1, planeJet_zero_eq hde.1.symm c',
      planeJet_zero_eq hdf.1.symm c']

/-- At a tangency no third branch passes. -/
lemma IsNondegenerate.sameParam_of_isMeeting {a b q : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) (hd : ¬LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b])
    (hq : G.IsMeeting τ a q) : SameParam b q := by
  by_contra hne
  obtain ⟨c, hcS, hc⟩ := hS (G.shadow a.1 (τ, a.2))
  obtain ⟨k, hk⟩ := exists_smul_of_dependent hm.1 (hG.velocity_ne_zero hS hτ hm) hd
  exact hG.tangencyOnBranch τ hτ ![a, b, q] (by simp [Fin.forall_fin_succ, hm.2, hq.2, hne]) ![k]
    ![c, c, c] (by simp [Fin.forall_fin_succ, hcS, hc, ← hm.1, ← hq.1])
    (by simp [Fin.forall_fin_succ, CurveFamily.tangencyOnBranch, hk c hc, planeJet_zero_eq hm.1 c,
      planeJet_zero_eq (hq.1.symm.trans hm.1) c])

/-- A tangency is simple and nothing else happens. -/
lemma IsNondegenerate.isTangencyAt (himm : ∀ d, G.velocity τ d ≠ 0)
    {a b : Fin G.numComponents × ℝ} (hm : G.IsMeeting τ a b)
    (hd : ¬LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b]) : G.IsTangencyAt τ a b := by
  obtain ⟨c, hcS, hc⟩ := hS (G.shadow a.1 (τ, a.2))
  obtain ⟨k, hk⟩ := exists_smul_of_dependent hm.1 (hG.velocity_ne_zero hS hτ hm) hd
  obtain ⟨L, B, h⟩ := G.exists_jet_transition (Ioo_subset_Icc_self hτ) (A.mem_base _) hc
  obtain ⟨a1, a2, -, a4, -⟩ := h a rfl
  obtain ⟨b1, b2, -, b4, -⟩ := h b hm.1.symm
  have hd' : ¬LinearIndependent ℝ ![G.velocity τ b, G.velocity τ a] := by
    rwa [LinearIndependent.pair_symm_iff]
  have hk₀ := hk _ (A.mem_base _)
  set ja := planeJet (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) with hja
  set jb := planeJet (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) with hjb
  have hb1 : jb 1 ≠ 0 := by
    show partialParam _ _ ≠ 0
    rw [G.partialParam_plane (hm.1 ▸ A.mem_base _), map_ne_zero_iff _
      (A.injective_coordDiff (hm.1 ▸ A.mem_base _))]
    exact himm b
  -- a parameter at the tangency has one partner
  have hall : ∀ {d e}, G.IsMeeting τ d e → SameParam a d → SameParam b e := fun {d e} hde hs =>
    hG.sameParam_of_isMeeting hS hτ hm hd (hde.congr hs.symm ⟨rfl, 0, by simp⟩)
  have hall' : ∀ {d e}, G.IsMeeting τ d e → SameParam b d → SameParam a e := fun {d e} hde hs =>
    hG.sameParam_of_isMeeting hS hτ hm.symm hd' (hde.congr hs.symm ⟨rfl, 0, by simp⟩)
  refine ⟨himm, hm, hd, fun d e hde hde' => ?_, fun k' hk' h0 => ?_, fun h0 => ?_,
    fun d e f hde hdf => ?_⟩
  · by_cases had : SameParam a d
    · exact Or.inl ⟨had, hall hde had⟩
    by_cases hbd : SameParam b d
    · exact Or.inr ⟨hbd, hall' hde hbd⟩
    have hae : ¬SameParam a e := fun hs => hbd (hall hde.symm hs)
    have hbe : ¬SameParam b e := fun hs => had (hall' hde.symm hs)
    obtain ⟨c', hcS', hcd⟩ := hS (G.shadow d.1 (τ, d.2))
    obtain ⟨l, hl⟩ := exists_smul_of_dependent hde.1 (himm e) hde'
    exact (hG.twoTangencies τ hτ ![a, b, d, e]
      (by simp [Fin.forall_fin_succ, hm.2, had, hbd, hae, hbe, hde.2]) ![k, l] ![c, c, c', c']
      (by simp [Fin.forall_fin_succ, hcS, hc, ← hm.1, hcS', hcd, ← hde.1])
      (by simp [Fin.forall_fin_succ, CurveFamily.twoTangencies, hk c hc, hl c' hcd,
        planeJet_zero_eq hm.1 c, planeJet_zero_eq hde.1 c'])).elim
  · obtain rfl : k' = k := smul_left_injective ℝ hb1 ((show ja 1 = k' • jb 1 from hk').symm.trans
      hk₀)
    obtain ⟨l, hl⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero hb1 h0
    refine hG.osculation τ hτ ![a, b] (by simp [Fin.forall_fin_two, hm.2]) ![k', l] ![c, c]
      (by simp [Fin.forall_fin_two, hcS, hc, ← hm.1]) ?_
    simp [Fin.forall_fin_succ, CurveFamily.osculation, hk c hc, planeJet_zero_eq hm.1 c]
    rw [a2, b2, b1, hk₀, sub_eq_zero]
    simp only [map_smul, _root_.smul_apply]
    rw [← map_smul L, ← (show ja 2 - k' ^ 2 • jb 2 = l • jb 1 from hl)]
    simp only [map_sub, map_smul]
    module
  · obtain ⟨l, hl⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero hb1 h0
    refine hG.slowTangency τ hτ ![a, b] (by simp [Fin.forall_fin_two, hm.2]) ![k, l] ![c, c]
      (by simp [Fin.forall_fin_two, hcS, hc, ← hm.1]) ?_
    simp [Fin.forall_fin_succ, CurveFamily.slowTangency, hk c hc, planeJet_zero_eq hm.1 c]
    rw [a4, b4, b1, ← map_sub, show ja 4 - jb 4 = l • jb 1 from hl, map_smul, sub_self]
  · by_contra hne
    have hef : G.IsMeeting τ e f := ⟨hde.1.symm.trans hdf.1, hne⟩
    -- a member of the triple at the tangency would have two partners
    have hno : ∀ u v w, G.IsMeeting τ u v → G.IsMeeting τ u w → ¬SameParam v w →
        ¬SameParam a u ∧ ¬SameParam b u := fun u v w hv hw hvw =>
      ⟨fun hs => hvw ((hall hv hs).symm.trans (hall hw hs)),
        fun hs => hvw ((hall' hv hs).symm.trans (hall' hw hs))⟩
    obtain ⟨had, hbd⟩ := hno d e f hde hdf hne
    obtain ⟨hae, hbe⟩ := hno e d f hde.symm hef hdf.2
    obtain ⟨haf, hbf⟩ := hno f d e hdf.symm hef.symm hde.2
    obtain ⟨c', hcS', hcd⟩ := hS (G.shadow d.1 (τ, d.2))
    exact hG.tangencyWithTriple τ hτ ![a, b, d, e, f]
      (by simp [Fin.forall_fin_succ, hm.2, had, hbd, hae, hbe, haf, hbf, hde.2, hdf.2, hne]) ![k]
      ![c, c, c', c', c'] (by simp [Fin.forall_fin_succ, hcS, hc, ← hm.1, hcS', hcd, ← hde.1,
        ← hdf.1])
      (by simp [Fin.forall_fin_succ, CurveFamily.tangencyWithTriple, hk c hc,
        planeJet_zero_eq hm.1 c, planeJet_zero_eq hde.1.symm c', planeJet_zero_eq hdf.1.symm c'])

/-- A triple point does not persist to first order and nothing else happens. -/
lemma IsNondegenerate.isTripleAt (himm : ∀ d, G.velocity τ d ≠ 0)
    (htr : ∀ d e, G.IsMeeting τ d e → LinearIndependent ℝ ![G.velocity τ d, G.velocity τ e])
    {a b c : Fin G.numComponents × ℝ} (hab : G.IsMeeting τ a b) (hac : G.IsMeeting τ a c)
    (hbc : G.IsMeeting τ b c)
    (h₁ : G.height (G.shadow a.1 (τ, a.2)) b.1 (τ, b.2) <
      G.height (G.shadow a.1 (τ, a.2)) a.1 (τ, a.2))
    (h₂ : G.height (G.shadow a.1 (τ, a.2)) c.1 (τ, c.2) <
      G.height (G.shadow a.1 (τ, a.2)) b.1 (τ, b.2)) : G.IsTripleAt τ a b c := by
  obtain ⟨w, hwS, hw⟩ := hS (G.shadow a.1 (τ, a.2))
  have hquad : ∀ d : Fin G.numComponents × ℝ, G.shadow d.1 (τ, d.2) = G.shadow a.1 (τ, a.2) →
      SameParam a d ∨ SameParam b d ∨ SameParam c d := fun d hd => by
    by_contra! hne
    exact hG.quadruplePoint τ hτ ![a, b, c, d]
      (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2, hne]) ![] ![w, w, w, w]
      (by simp [Fin.forall_fin_succ, hwS, hw, hd, ← hab.1, ← hac.1])
      (by simp [Fin.forall_fin_succ, CurveFamily.quadruplePoint, planeJet_zero_eq hab.1.symm w,
        planeJet_zero_eq hac.1.symm w, planeJet_zero_eq hd w])
  refine ⟨himm, htr, hab, hac, hbc, h₁, h₂, fun d e f hde hdf hef => ?_, fun q hq => ?_, ?_⟩
  · refine hquad d ?_
    by_contra hne
    have hsame : ∀ {u v : Fin G.numComponents × ℝ}, G.shadow u.1 (τ, u.2) = G.shadow d.1 (τ, d.2) →
        G.shadow v.1 (τ, v.2) = G.shadow a.1 (τ, a.2) → ¬SameParam v u := fun hu hv hs =>
      hne ((hu.symm.trans (shadow_eq_of_sameParam hs τ)).trans hv)
    obtain ⟨w', hwS', hw'⟩ := hS (G.shadow d.1 (τ, d.2))
    exact hG.twoTriples τ hτ ![a, b, c, d, e, f]
      (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2, hde.2, hdf.2, hef,
        hsame rfl rfl, hsame rfl hab.1.symm, hsame rfl hac.1.symm, hsame hde.1.symm rfl,
        hsame hde.1.symm hab.1.symm, hsame hde.1.symm hac.1.symm, hsame hdf.1.symm rfl,
        hsame hdf.1.symm hab.1.symm, hsame hdf.1.symm hac.1.symm]) ![] ![w, w, w, w', w', w']
      (by simp [Fin.forall_fin_succ, hwS, hw, ← hab.1, ← hac.1, hwS', hw', ← hde.1, ← hdf.1])
      (by simp [Fin.forall_fin_succ, CurveFamily.twoTriples, planeJet_zero_eq hab.1.symm w,
        planeJet_zero_eq hac.1.symm w, planeJet_zero_eq hde.1.symm w',
        planeJet_zero_eq hdf.1.symm w'])
  · exact (hquad q hq.1.symm).resolve_left hq.2
  · rintro ⟨α, β, γ, e₁, e₂⟩
    obtain ⟨L, B, h⟩ := G.exists_jet_transition (Ioo_subset_Icc_self hτ) (A.mem_base _) hw
    obtain ⟨a1, -, -, a4, -⟩ := h a rfl
    obtain ⟨b1, -, -, b4, -⟩ := h b hab.1.symm
    obtain ⟨c1, -, -, c4, -⟩ := h c hac.1.symm
    have e₁' : planeJet (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) 4 +
        α • planeJet (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) 1 =
      planeJet (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) 4 +
        β • planeJet (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) 1 := e₁
    have e₂' : planeJet (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) 4 +
        α • planeJet (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) 1 =
      planeJet (G.plane (G.shadow a.1 (τ, a.2)) c.1) (τ, c.2) 4 +
        γ • planeJet (G.plane (G.shadow a.1 (τ, a.2)) c.1) (τ, c.2) 1 := e₂
    refine hG.slowTriple τ hτ ![a, b, c] (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2])
      ![α, β, γ] ![w, w, w] (by simp [Fin.forall_fin_succ, hwS, hw, ← hab.1, ← hac.1]) ?_
    simp [Fin.forall_fin_succ, CurveFamily.slowTriple, planeJet_zero_eq hab.1.symm w,
      planeJet_zero_eq hac.1.symm w]
    rw [a1, a4, b1, b4, c1, c4]
    simp only [← map_smul, ← map_add]
    rw [← e₂', ← e₁', sub_self]
    simp

omit hG hS hτ [IsManifold I ∞ F] in
/-- Two parameters over one point of the surface at different places have different heights. -/
lemma height_ne_of_meeting (hτ' : τ ∈ Icc (0 : ℝ) 1) {a b : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) {c : F} (hc : G.shadow a.1 (τ, a.2) ∈ A.base c) :
    G.height c a.1 (τ, a.2) ≠ G.height c b.1 (τ, b.2) := fun h => by
  refine hm.2 (G.injective τ hτ' _ _ _ _ ?_)
  have hb : G.shadow b.1 (τ, b.2) ∈ A.base c := hm.1 ▸ hc
  rw [← A.point_height c _ hc, ← A.point_height c _ hb]
  exact congrArg₂ (A.point c) hm.1 h

/-- Without the degenerations an interior time is generic or has one event. -/
theorem IsNondegenerate.isGenericAt_or_event :
    G.IsGenericAt τ ∨
      (∃ x, G.IsCuspAt τ x) ∨ (∃ a b, G.IsTangencyAt τ a b) ∨ ∃ a b c, G.IsTripleAt τ a b c := by
  by_cases himm : ∀ d, G.velocity τ d ≠ 0
  swap
  · push Not at himm
    obtain ⟨x, hx⟩ := himm
    exact Or.inr (Or.inl ⟨x, hG.isCuspAt hS hτ hx⟩)
  by_cases htr : ∀ d e, G.IsMeeting τ d e →
      LinearIndependent ℝ ![G.velocity τ d, G.velocity τ e]
  swap
  · push Not at htr
    obtain ⟨a, b, hm, hd⟩ := htr
    exact Or.inr (Or.inr (Or.inl ⟨a, b, hG.isTangencyAt hS hτ himm hm hd⟩))
  by_cases h3 : G.HasNoTriple τ
  · exact Or.inl ⟨himm, htr, h3⟩
  simp only [HasNoTriple, not_forall] at h3
  obtain ⟨d, e, f, hde, hdf, hne⟩ := h3
  have hef : G.IsMeeting τ e f := ⟨hde.1.symm.trans hdf.1, hne⟩
  refine Or.inr (Or.inr (Or.inr ?_))
  have hτ' := Ioo_subset_Icc_self hτ
  have h12 := height_ne_of_meeting hτ' hde (A.mem_base _)
  have h13 := height_ne_of_meeting hτ' hdf (A.mem_base _)
  have h23 := height_ne_of_meeting hτ' hef (show G.shadow e.1 (τ, e.2) ∈
    A.base (G.shadow d.1 (τ, d.2)) from hde.1 ▸ A.mem_base _)
  have mk : ∀ {a b c}, G.IsMeeting τ a b → G.IsMeeting τ a c → G.IsMeeting τ b c →
      G.shadow a.1 (τ, a.2) = G.shadow d.1 (τ, d.2) →
      G.height (G.shadow d.1 (τ, d.2)) b.1 (τ, b.2) <
        G.height (G.shadow d.1 (τ, d.2)) a.1 (τ, a.2) →
      G.height (G.shadow d.1 (τ, d.2)) c.1 (τ, c.2) <
        G.height (G.shadow d.1 (τ, d.2)) b.1 (τ, b.2) →
      ∃ a b c, G.IsTripleAt τ a b c := fun {a b c} hab hac hbc ha h₁ h₂ =>
    ⟨a, b, c, hG.isTripleAt hS hτ himm htr hab hac hbc (ha ▸ h₁) (ha ▸ h₂)⟩
  rcases h12.lt_or_gt with h | h <;> rcases h13.lt_or_gt with h' | h' <;>
    rcases h23.lt_or_gt with h'' | h''
  · exact mk hef.symm hdf.symm hde.symm hdf.1.symm h'' h
  · exact mk hef hde.symm hdf.symm hde.1.symm h'' h'
  · linarith
  · exact mk hde.symm hef hdf hde.1.symm h h'
  · exact mk hdf.symm hef.symm hde hdf.1.symm h' h
  · linarith
  · exact mk hdf hde hef.symm rfl h' h''
  · exact mk hde hdf hef rfl h h''

end SurfaceFamily

end Canon
