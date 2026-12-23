/-
The double covering of a locally flat surface by the sides of chosen charts is the official one.
-/
import Canon.Lemmas.Links3.Topology.TransverseCover
import Canon.Lemmas.Manifold3.FlatSides

/-!
# The two sides of a locally flat surface in a 3-manifold

`TopManifold.sideCore` glues the double covering of a locally flat surface `S` from the two sides of
one flat chart at each point of `S`; the official `Published3.TransverseCover` consists of the
points of `S` with a side.  The two coverings are homeomorphic over `S`.

## Main definitions and results

* `Published3.Links.SideCover.isFlatChart_iff`: the flat charts are the official ones.
* `Published3.Links.SideCover.homeomorph`: the coverings are homeomorphic.
* `Published3.Links.SideCover.proj_homeomorph`: the homeomorphism lies over `S`.
-/

noncomputable section

open Set Filter Topology

namespace Published3.Links.SideCover

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {Φ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- **The flat charts of a surface in a 3-manifold are the official ones.** -/
theorem isFlatChart_iff : TopManifold.IsFlatChart S Φ ↔ IsFlatChart 3 2 S Φ := by
  refine ⟨fun h => ?_, fun h p hp => h.mem_iff hp⟩
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hS⟩, rfl⟩
    exact ⟨Φ.map_source hp, mem_coordPlane_succ_iff.2 ((h p hp).1 hS)⟩
  · rintro ⟨hy, hy'⟩
    refine ⟨Φ.symm y, ⟨Φ.map_target hy, (h _ (Φ.map_target hy)).2 ?_⟩, Φ.right_inv hy⟩
    rw [Φ.right_inv hy]
    exact mem_coordPlane_succ_iff.1 hy'

/-- Two charts have one sign near a point exactly when their upper sides there agree. -/
theorem sameSideAt_iff (hΦ : TopManifold.IsFlatChart S Φ) (hΨ : TopManifold.IsFlatChart S Ψ) {y : M}
    (hyS : y ∈ S) (hy : y ∈ Φ.source) (hy' : y ∈ Ψ.source) :
    TopManifold.SameSideAt S (fun p => Φ p 2) (fun p => Ψ p 2) y ↔
      upperSide Φ y = upperSide Ψ y := by
  have key : ∀ {Θ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}, IsFlatChart 3 2 S Θ →
      y ∈ Θ.source → TopManifold.SameSideAt S (fun p => Φ p 2) (fun p => Θ p 2) y →
        upperSide Φ y = upperSide Θ y := fun {Θ} hΘ hyΘ h => by
    refine upperSide_eq_of_above_mem (isFlatChart_iff.1 hΦ) hΘ hyS hy hyΘ ?_
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h, Θ.open_source.mem_nhds hyΘ] with p hp hpΘ hpΦ
    have h0 : 0 < Φ p 2 := hpΦ.2
    exact ⟨hpΘ, (pos_iff_pos_of_mul_pos
      (hp.resolve_left fun hS => h0.ne' ((hΦ p hpΦ.1).1 hS))).1 h0⟩
  refine ⟨key (isFlatChart_iff.1 hΨ) hy', fun h => ?_⟩
  refine (hΦ.sameSideAt_or hΨ hy hy' hyS).resolve_right fun h' => ?_
  have h1 := key (Θ := flipChart Ψ) (isFlatChart_iff.1 hΨ).flip hy'
    (h'.mono fun p hp => hp.imp id fun hp => hp.trans_eq
      (congrArg (Φ p 2 * ·) (flipChart_apply_last p).symm))
  exact upperSide_ne_upperSide_flipChart hy' (((isFlatChart_iff.1 hΨ).mem_iff hy').1 hyS)
    (h.symm.trans h1)

/-- The chart itself, or the chart turned upside down. -/
def turned (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (b : Bool) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
  if b then Φ else flipChart Φ

/-- A flat chart turned upside down is flat. -/
theorem isFlatChart_turned (h : TopManifold.IsFlatChart S Φ) :
    ∀ b, IsFlatChart 3 2 S (turned Φ b)
  | true => isFlatChart_iff.1 h
  | false => (isFlatChart_iff.1 h).flip

/-- Turning a chart upside down keeps its domain. -/
theorem source_turned (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    ∀ b, (turned Φ b).source = Φ.source
  | true => rfl
  | false => rfl

open Classical in
/-- The two sides of a surface at a point in two flat charts. -/
theorem upperSide_turned (hΦ : TopManifold.IsFlatChart S Φ) (hΨ : TopManifold.IsFlatChart S Ψ)
    {y : M} (hyS : y ∈ S) (hy : y ∈ Φ.source) (hy' : y ∈ Ψ.source) (v : Bool) :
    upperSide (turned Φ v) y = upperSide (turned Ψ
      (if TopManifold.SameSideAt S (fun p => Φ p 2) (fun p => Ψ p 2) y then v else !v)) y := by
  have h1 := isFlatChart_iff.1 hΦ
  have h2 := isFlatChart_iff.1 hΨ
  have hne := upperSide_ne_upperSide_flipChart hy ((h1.mem_iff hy).1 hyS)
  have hne' := upperSide_ne_upperSide_flipChart hy' ((h2.mem_iff hy').1 hyS)
  have hlow := (isSideAt_iff h2 hyS hy').1 ⟨flipChart Φ, h1.flip, hy, rfl⟩
  simp only [sameSideAt_iff hΦ hΨ hyS hy hy']
  rcases (isSideAt_iff h2 hyS hy').1 ⟨Φ, h1, hy, rfl⟩ with h | h
  · rw [if_pos h]
    cases v
    · exact hlow.resolve_left fun e => hne (h.trans e.symm)
    · exact h
  · rw [if_neg fun e => hne' (e.symm.trans h)]
    cases v
    · exact hlow.resolve_right fun e => hne (h.trans e.symm)
    · exact h

variable (Φ : S → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
  (hx : ∀ x : S, (x : M) ∈ (Φ x).source) (hΦ : ∀ x, TopManifold.IsFlatChart S (Φ x))

/-- The side of the surface that a point of the glued covering stands for. -/
def toCover (p : (TopManifold.sideCore Φ hx hΦ).TotalSpace) : TransverseCover 2 S :=
  ⟨(p.1, upperSide (turned (Φ p.1) p.2) p.1), turned (Φ p.1) p.2, isFlatChart_turned (hΦ p.1) p.2,
    (source_turned (Φ p.1) p.2).symm ▸ hx p.1, rfl⟩

/-- The sides depend continuously on the points of the glued covering. -/
theorem continuous_toCover : Continuous (toCover Φ hx hΦ) := by
  classical
  refine continuous_iff_continuousAt.2 fun p => ?_
  let Z := TopManifold.sideCore Φ hx hΦ
  let i := p.1
  have hU : IsOpen {q : Z.TotalSpace | (q.1 : M) ∈ (turned (Φ i) p.2).source} :=
    (turned (Φ i) p.2).open_source.preimage (continuous_subtype_val.comp Z.continuous_proj)
  have hp : (p.1 : M) ∈ (turned (Φ i) p.2).source := (source_turned (Φ i) p.2).symm ▸ hx p.1
  refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1
    (((TransverseCover.continuous_sheet ⟨_, isFlatChart_turned (hΦ i) p.2⟩).comp
      ((Z.continuous_proj.comp continuous_subtype_val).subtype_mk
        fun q => q.2)).continuousAt.congr ?_)
  have hs : p ∈ (Z.localTriv i).source := (Z.localTriv i).mem_source.2 (hx i)
  have hc : ∀ᶠ q in 𝓝 p, (Z.localTriv i q).2 = p.2 := by
    have h1 : ContinuousAt (fun q => (Z.localTriv i q).2) p := continuous_snd.continuousAt.comp
      ((Z.localTriv i).continuousOn.continuousAt ((Z.localTriv i).open_source.mem_nhds hs))
    have h2 : (Z.localTriv i p).2 = p.2 := Z.coordChange_self i p.1 (hx i) p.2
    exact h1.eventually ((isOpen_discrete ({p.2} : Set Bool)).mem_nhds h2)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hc] with q hq
  have hq' : (q.1.1 : M) ∈ (Φ i).source := (source_turned (Φ i) p.2) ▸ q.2
  refine Subtype.ext (Prod.ext rfl ?_)
  exact ((upperSide_turned (hΦ q.1.1) (hΦ i) q.1.1.2 (hx q.1.1) hq' q.1.2).trans
    (congrArg (fun b => upperSide (turned (Φ i) b) (q.1.1 : M)) hq)).symm

/-- Every point has exactly two sides, those of its chart. -/
theorem bijective_toCover : Function.Bijective (toCover Φ hx hΦ) := by
  constructor
  · rintro ⟨y, v⟩ ⟨y', v'⟩ h
    obtain rfl : y = y' := congrArg (fun p : TransverseCover 2 S => p.1.1) h
    have h1 : upperSide (turned (Φ y) v) y = upperSide (turned (Φ y) v') y :=
      congrArg (fun p : TransverseCover 2 S => p.1.2) h
    have hne := upperSide_ne_upperSide_flipChart (hx y)
      (((isFlatChart_iff.1 (hΦ y)).mem_iff (hx y)).1 y.2)
    cases v <;> cases v'
    · rfl
    · exact absurd h1.symm hne
    · exact absurd h1 hne
    · rfl
  · rintro ⟨⟨y, F⟩, hF⟩
    rcases (isSideAt_iff (isFlatChart_iff.1 (hΦ y)) y.2 (hx y)).1 hF with h | h
    · exact ⟨⟨y, true⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact ⟨⟨y, false⟩, Subtype.ext (Prod.ext rfl h.symm)⟩

/-- **The glued covering is the double cover of the surface by its sides.** -/
def homeomorph : (TopManifold.sideCore Φ hx hΦ).TotalSpace ≃ₜ TransverseCover 2 S :=
  IsLocalHomeomorph.toHomeomorphOfBijective (f := toCover Φ hx hΦ)
    (IsLocalHomeomorph.of_comp (g := TransverseCover.proj)
      (FiberBundle.isCoveringMap (E := (TopManifold.sideCore Φ hx hΦ).Fiber)).isLocalHomeomorph
      (TransverseCover.isCoveringMap_proj fun x hxS =>
        ⟨Φ ⟨x, hxS⟩, isFlatChart_iff.1 (hΦ _), hx _⟩).isLocalHomeomorph
      (continuous_toCover Φ hx hΦ)) (bijective_toCover Φ hx hΦ)

/-- The homeomorphism lies over the surface. -/
theorem proj_homeomorph (p : (TopManifold.sideCore Φ hx hΦ).TotalSpace) :
    TransverseCover.proj (homeomorph Φ hx hΦ p) = p.1 :=
  rfl

end Published3.Links.SideCover
