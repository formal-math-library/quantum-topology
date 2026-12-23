/-
The record of a crossing of links in the 3-sphere.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingSides
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PlainCrossing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The record of a crossing

Links in the 3-sphere with tubes give undecorated pieces with the classes one on every meridian.
A crossing link with its turn, a longitudinal filling of its circle and a gluing of the smoothed
link's exterior to a band give the geometry of a crossing of the two sides and the smoothing, in
which the cores of the auxiliary knot all have the value `k`; the meridional closings of the two
sides have one sign as soon as the two fillings of the circle keep that sign.

## Main definitions

* `SeibergWitten.TorsionSide.TubedLink`: a link in the 3-sphere with a tube.

## Main results

* `SeibergWitten.TorsionSide.IsCrossingLink.exists_crossing`: the record.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

private theorem pathConnectedSpace_sphere : PathConnectedSpace S3 :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.one_lt_ofNat)
    _ zero_le_one)

private theorem inclH_curve {E M : TorusManifold} (f : TorusFilling E M) {i : Fin E.numEnds}
    {j : Fin M.numEnds} (h : f.incl.comp (E.torus i) = M.torus j) (v : integralH1 Torus) :
    f.inclH (E.classMap (integralH1.map (E.torus i) v)) =
      M.classMap (integralH1.map (M.torus j) v) := by
  rw [TorusFilling.inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, h]

/-- A link in the 3-sphere with at least one component and a tube that preserves orientation. -/
structure TubedLink where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The link. -/
  link : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) numComponents
  /-- The tube. -/
  tube : Tube link
  preservesOrientation : tube.PreservesOrientation (Manifold.sphereOrientation 3)
  numComponents_pos : 0 < numComponents

namespace TubedLink

/-- The exterior, an undecorated piece. -/
def piece (d : TubedLink) : (geometricSystem Comparison.plain).Piece :=
  ⟨linkPiece d.tube (Manifold.sphereOrientation 3),
    ⟨have := pathConnectedSpace_sphere
     have := pathConnectedSpace_linkPiece d.tube (Manifold.sphereOrientation 3)
     inferInstance⟩⟩

/-- The class which is one on every meridian. -/
def meridianClass (d : TubedLink) : (geometricSystem Comparison.plain).H d.piece →+ ℤ :=
  (d.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose

theorem meridianClass_eq (d : TubedLink)
    {c : (linkPiece d.tube (Manifold.sphereOrientation 3)).H →+ ℤ}
    (hc : ∀ i, c (d.tube.pieceMeridian i) = 1) : d.meridianClass = c :=
  ((d.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose_spec.2 c hc).symm

/-- It is admissible. -/
theorem isAdmissible_meridianClass (d : TubedLink) :
    (linkPiece d.tube (Manifold.sphereOrientation 3)).IsAdmissible d.meridianClass :=
  have : NeZero d.numComponents := ⟨d.numComponents_pos.ne'⟩
  d.tube.isAdmissible_of_pieceMeridian _ fun i h => one_ne_zero
    (((d.tube.existsUnique_hom_pieceMeridian fun _ => 1).choose_spec.1 i).symm.trans h)

end TubedLink

variable {n : ℕ} {L : Link (𝓡 3) S3 (n + 2)} {T : Tube L} {σ : ℤˣ} {k : ℤ}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L' : Link (𝓡 3) Y (n + 1)} {T' : Tube L'}

/-- **The record of a crossing**, undecorated.  `Good` is any property of the band with the class
it gets from the meridians. -/
theorem IsCrossingLink.exists_crossing (h : IsCrossingLink T σ k) {q : ℤ} (hq : q = 1 ∨ q = -1)
    {F : S3 → S3} (hF : TubeTurn T o3 q F) {L₀ L₁ : Link (𝓡 3) S3 n}
    (e₀ : ∀ j t, L j.castSucc.castSucc t = L₀ j t)
    (e₁ : ∀ j t, F (L j.castSucc.castSucc t) = L₁ j t)
    (f : TorusFilling (linkPiece T o3) (linkPiece T' oY)) (hslot : f.slot = Fin.last (n + 1))
    (hstd : f.IsSlopeStandard)
    (hends : ∀ j : Fin (n + 1),
      f.incl.comp ((linkPiece T o3).torus j.castSucc) = (linkPiece T' oY).torus j)
    {g : C(Torus, Circle × ℂ)}
    (hg : f.solidTorus.comp g = f.incl.comp ((linkPiece T o3).torus f.slot)) (u : ℤˣ)
    (hgm : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map meridianCurve integralH1.circleGenerator) =
        (u : ℤ) • integralH1.circleGenerator)
    (hgp : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map parallelCurve integralH1.circleGenerator) = 0)
    (d₀ : TubedLink) {B : TorusManifold} (hB : ConnectedSpace B.carrier)
    (G : TorusGluing (linkPiece d₀.tube o3) B (linkPiece (TubeTurn.id T' oY).tube oY))
    (hlin : G.IsLinear) (hG : ∀ i, ∃ j, G.inclH₁ (d₀.tube.pieceMeridian i) =
      linkMeridian (TubeTurn.id T' oY).tube oY j)
    (Good : ∀ B' : TorusManifold, (B'.H →+ ℤ) → Prop)
    (hgood : ∀ c : (linkPiece (TubeTurn.id T' oY).tube oY).H →+ ℤ,
      (∀ j, c (linkMeridian (TubeTurn.id T' oY).tube oY j) = 1) → Good B (c.comp G.inclH₂))
    (hadm : ∀ (B' : TorusManifold) c, Good B' c → B'.IsAdmissible c) :
    ∃ (T₀ : Tube L₀) (T₁ : Tube L₁) (h₀ : T₀.PreservesOrientation o3)
      (h₁ : T₁.PreservesOrientation o3)
      (C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass
        ⟨n, L₀, T₀, h₀, h.pos⟩ ⟨n, L₁, T₁, h₁, h.pos⟩ d₀) (w : ℤˣ),
      k ≠ 0 ∧
      TubedLink.meridianClass ⟨n, L₀, T₀, h₀, h.pos⟩ (C.fillOld.filling.core) = k ∧
      TubedLink.meridianClass ⟨n, L₁, T₁, h₁, h.pos⟩ (C.fillNew.filling.core) = k ∧
      C.summedCls C.fillSmooth.filling.core = k ∧ C.q = (w : ℤ) ∧
      C.twisted.coreSign = C.meridional.coreSign ∧
      Good C.band.manifold (C.summedCls.comp C.gluing.gluing.inclH₂) ∧
      Nonempty C.summed.manifold.Closing ∧
      ((∀ κ₀ κ₁, IsMeridional (TubeTurn.id T o3).tube κ₀ → IsMeridional hF.tube κ₁ →
          ∀ hf₀ hf₁, (κ₀.comp (TubeTurn.id T o3).filling hf₀).sign =
            (κ₁.comp hF.filling hf₁).sign) →
        ∀ a b a' b', (((TorusManifold.Closing.ofTube T₀ o3).comp C.fillOld.filling a).comp
            C.meridional.filling.filling b).sign =
          (((TorusManifold.Closing.ofTube T₁ o3).comp C.fillNew.filling a').comp
            C.twisted.filling.filling b').sign) := by
  obtain ⟨π, hm, hc, hk₁, hk₂⟩ := h.exists_hom
  have hM := TubeTurn.id T o3
  obtain ⟨pM, T₀, fM, cM, hpM, hcoreM, hadmM, h₀, hfM, hcM, -, hcompM, hkM, hmerM⟩ :=
    h.exists_side hm hk₁ hM e₀
  obtain ⟨pT, T₁, fT, cT, hpT, hcoreT, hadmT, h₁, hfT, hcT, -, hcompT, hkT, hmerT⟩ :=
    h.exists_side hm hk₁ hF e₁
  obtain ⟨pL, cL, hpL, hcoreL, hadmL, hcompL, hkL⟩ :=
    h.exists_smoothedSide hm hc hk₁ hk₂ f hslot (hends (Fin.last n)) hg u hgm hgp
  have := pathConnectedSpace_sphere
  have hZ := pathConnectedSpace_linkPiece T o3
  have := hM.filling.pathConnectedSpace
  have := hF.filling.pathConnectedSpace
  have := f.pathConnectedSpace
  have hS := (TubeTurn.id T' oY).filling.pathConnectedSpace
  -- the class of the smoothing is one on every meridian
  have hone : ∀ j, cL (linkMeridian (TubeTurn.id T' oY).tube oY j) = 1 := fun j => by
    rw [← TubeTurn.inclH_linkMeridian_castSucc, ← AddMonoidHom.comp_apply (g := cL), hcompL]
    have hcurve : linkMeridian T' oY j.castSucc =
        f.inclH (linkMeridian T o3 j.castSucc.castSucc) :=
      (inclH_curve f (hends j.castSucc) _).symm
    rw [hcurve, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (g := pL), hpL]
    simp [hm, crossingValue]
  have hd₀ : (cL.comp G.inclH₁) = d₀.meridianClass := (d₀.meridianClass_eq fun i => by
    obtain ⟨j, hj⟩ := hG i
    rw [AddMonoidHom.comp_apply, hj, hone]).symm
  have hzero : ((0 : ℤ) * σ) • AddMonoidHom.fst ℤ ℤ = 0 := by rw [zero_mul, zero_smul]
  rw [hzero, sub_zero] at hpM
  let d : TubedLink := ⟨n, L₀, T₀, h₀, h.pos⟩
  let d' : TubedLink := ⟨n, L₁, T₁, h₁, h.pos⟩
  have hd : d.meridianClass = cM := d.meridianClass_eq hcM
  have hd' : d'.meridianClass = cT := d'.meridianClass_eq hcT
  let C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass d d' d₀ :=
  { Z := ⟨linkPiece T o3, ⟨inferInstance⟩⟩
    proj := π
    nearlyAdmissible := fun N s hs hN => h.nearlyAdmissible hm hc hk₁ hk₂ hs hN
    q := q * σ
    q_ne_zero := mul_ne_zero (by rcases hq with rfl | rfl <;> norm_num) σ.ne_zero
    meridional :=
      { piece := ⟨linkPiece hM.tube o3, ⟨inferInstance⟩⟩
        filling := ⟨hM.filling, 0, 1, hM.isSlopeStandard_filling⟩
        proj := pM
        proj_comp := hpM
        coreSign := σ
        proj_core := hcoreM
        isAdmissible := hadmM }
    twisted :=
      { piece := ⟨linkPiece hF.tube o3, ⟨inferInstance⟩⟩
        filling := ⟨hF.filling, 0, 1, hF.isSlopeStandard_filling⟩
        proj := pT
        proj_comp := hpT
        coreSign := σ
        proj_core := hcoreT
        isAdmissible := hadmT }
    longitudinal :=
      { piece := ⟨linkPiece T' oY, ⟨inferInstance⟩⟩
        filling := ⟨f, 0, 1, hstd⟩
        proj := pL
        proj_comp := hpL
        coreSign := u
        proj_core := hcoreL
        isAdmissible := hadmL }
    fillOld := ⟨fM, 0, 1, hfM⟩
    cls_fillOld := (congrArg (fun c => AddMonoidHom.comp c fM.inclH) hd).trans hcompM
    fillNew := ⟨fT, 0, 1, hfT⟩
    cls_fillNew := (congrArg (fun c => AddMonoidHom.comp c fT.inclH) hd').trans hcompT
    summed := ⟨linkPiece (TubeTurn.id T' oY).tube oY, ⟨inferInstance⟩⟩
    summedCls := cL
    fillSmooth :=
      ⟨(TubeTurn.id T' oY).filling, 0, 1, (TubeTurn.id T' oY).isSlopeStandard_filling⟩
    cls_fillSmooth := hcompL
    band := ⟨B, ⟨hB⟩⟩
    gluing := ⟨G, 0, 1, hlin⟩
    cls_gluing := hd₀
    isAdmissible_smoothed := d₀.isAdmissible_meridianClass
    isAdmissible_band := hadm _ _ (hgood cL hone) }
  obtain ⟨w, hw⟩ : ∃ w : ℤˣ, q * σ = (w : ℤ) := by
    rcases hq with rfl | rfl
    · exact ⟨σ, one_mul _⟩
    · exact ⟨-σ, by simp⟩
  exact ⟨T₀, T₁, h₀, h₁, C, w, h.linking_knot_ne_zero,
    (DFunLike.congr_fun hd _).trans hkM, (DFunLike.congr_fun hd' _).trans hkT, hkL, hw, rfl,
    hgood cL hone, ⟨TorusManifold.Closing.ofTube (TubeTurn.id T' oY).tube oY⟩,
    fun hs a b a' b' => hs _ _ (hmerM a _ (.ofTube T₀)) (hmerT a' _ (.ofTube T₁)) b b'⟩

end SeibergWitten.TorsionSide

end
