/-
Lemmas only: the strips between two regular paths form an isomorphism of complexes with signs.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Proofs.WeightedStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Strips
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.UnitDiagonal
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps

/-!
# Signed strips between regular paths

Two regular paths of a pair of families of circles are joined by a regular family of paths.  On a
closed set of generators with an antichain of domains the signed numbers of its strips that avoid
the basepoint form a triangular matrix with units on the diagonal, and this matrix commutes with
those of the discs.

## Main definitions

* `RefinedNotions.SignedNaturality.IsRegularJoining`: regular families between regular paths.

## Main results

* `RefinedNotions.SignedNaturality.exists_isRegularJoining`: there is one.
* `RefinedNotions.SignedNaturality.IsRegularJoining.finsum_discs_mul_strips`: the chain map.
* `RefinedNotions.SignedNaturality.IsRegularJoining.hasUnitDiagonal_strips`: the triangular matrix.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Continuation (IsPathJoining IsRegularMember discs)
open FloerAnalysis.Degeneration (Disc)
open FurtherTheory.FloerNaturality (IsLowRegularJoining)
open FurtherProofs.FloerNaturality (IsDiscSetting isLowRegular_of_isRegularPath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Two families of a multi-diagram are smooth and cross. -/
theorem isSmoothFamily_and_crosses {N : ℕ} (D : MultiDiagram N) {i j : Fin N} (hij : i ≠ j) :
    IsSmoothFamily (D.curve i) ∧ IsSmoothFamily (D.curve j) ∧
      CurveFamily.Crosses (D.curve i) (D.curve j) :=
  have h := areCrossing_comp_curve (D := D) (injective_pair_iff_ne.2 hij)
  ⟨h.isSmoothFamily 0, h.isSmoothFamily 1, h.crosses 0 1 (by decide)⟩

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The paths `K t` join the regular paths `P` and `Q` of a pair, and their strips are regular. -/
structure IsRegularJoining (Δ : MultiAnalyticData D) (i j : Fin N) (hij : i ≠ j) (P Q : D.PathOn)
    (K : ℝ → D.PathOn) : Prop where
  /-- The first path is regular. -/
  bot : Δ.IsRegularPath 3 i j hij P
  /-- The second path is regular. -/
  top : Δ.IsRegularPath 3 i j hij Q
  /-- The family joins them. -/
  joins : IsPathJoining K P Q 1
  /-- It consists of paths of the data. -/
  isPath : ∀ t, (Δ.pairData i j hij).IsPath (K t)
  /-- The strips that are not constant are regular. -/
  regular : ∀ (x y : D.Generator i j) (φ : D.DiscClass x y),
    ∀ u ∈ discs K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 φ,
      (∃ z z', u z ≠ u z') →
        IsRegularMember 3 K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 u

variable {Δ : MultiAnalyticData D} {hij : i ≠ j} {P Q : D.PathOn} {K : ℝ → D.PathOn}

/-- **Regular paths are joined** by a regular family. -/
theorem exists_isRegularJoining (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 i j hij Q) : ∃ K, IsRegularJoining Δ i j hij P Q K := by
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily (Δ.pairData i j hij)
    (p := 3) (by norm_num) ENNReal.ofNat_ne_top hP.path hQ.path
  exact ⟨K, hP, hQ, hjoin, hK, hreg⟩

namespace IsRegularJoining

variable (h : IsRegularJoining Δ i j hij P Q K) (χ : ClassCharacter D.Surface D.d) {m : Fin D.k}

include h

/-- Regular families are regular in low index. -/
theorem isLowRegularJoining (S : Set (D.Generator i j)) :
    IsLowRegularJoining (Δ.pairData i j hij) 3 S K P Q 1 where
  joins := h.joins
  isPath := h.isPath
  bot := isLowRegular_of_isRegularPath h.bot S
  top := isLowRegular_of_isRegularPath h.top S
  members x _ y _ φ _ _ _ u hu hne := h.regular x y φ u hu hne

/-- **The strips are a chain map.** -/
theorem finsum_discs_mul_strips (hk : D.k = 1) {f : Flavour} {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S) {x z : D.Generator i j} (hx : x ∈ S) (hz : z ∈ S) :
    ∑ᶠ y, ((absoluteRule _ _).twist χ).discs m P x y * strips χ K (D.w m) y z =
      ∑ᶠ y, strips χ K (D.w m) x y * ((absoluteRule _ _).twist χ).discs m Q y z := by
  have hc := isSmoothFamily_and_crosses D hij
  have hs : ∀ x y : D.Generator i j, strips χ K (D.w m) x y = _ := fun _ _ => dif_pos hc
  have hd : ∀ (J : D.PathOn) (x y : D.Generator i j), ((absoluteRule _ _).twist χ).discs m J x y =
      levelCount (fun t : Disc (D.curve i) (D.curve j) J x y =>
        χ.disc t.1.1 * (discOrientation hc.1 hc.2.1 hc.2.2).diskSign (x := x) (y := y) J t.1.1
          t.2.1) (fun t => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m)
            t.1.1) 0 := fun _ _ _ => finsum_congr fun t => congrArg (_ * ·) (dif_pos hc)
  simp only [hs, hd]
  exact finsum_levelCount_mul_levelCount_comm (Δ.pairData i j hij) (p := 3) _ hk (by norm_num)
    ENNReal.ofNat_ne_top h.bot.path h.bot.isMinusRegular h.top.path h.top.isMinusRegular h.joins
    h.isPath h.regular hS (κ := fun {x y} φ => χ.disc (x := x) (x' := y) φ)
    (fun φ ψ => by rw [χ.disc_juxtapose, Units.val_mul]) hx hz

/-- **The strips form a triangular matrix** with units on the diagonal. -/
theorem hasUnitDiagonal_strips (hk : D.k = 1) {f : Flavour} {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S) :
    HasUnitDiagonal fun x y : S => strips χ K (D.w m) x.1 y.1 := by
  have hc := isSmoothFamily_and_crosses D hij
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) (D.pair i j hij).contMDiff_lower
    (D.pair i j hij).contMDiff_upper
  have hJS := Degeneration.isStraightJoining_of_family (Δ.pairData i j hij) h.joins h.isPath
  obtain ⟨wt, hwt⟩ := (Δ.pairData i j hij).exists_weight_lt_of_nonempty hk m h.joins h.isPath ⊥
    hS.antichain.eq_zero
  refine ⟨Equiv.refl _, fun x => ?_, fun x hx => lt_irrefl (wt x) ?_⟩
  · obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 ((Δ.pairData i j
      hij).natCard_counted_self_zero hp hp' hk m h.bot.path h.bot.isMinusRegular h.joins h.isPath
        hS.antichain x.2)
    have e : strips χ K (D.w m) x.1 x.1 = χ.disc t.1.1.1 * memberSign (a := x.1) (b := x.1)
        (discOrientation hc.1 hc.2.1 hc.2.2) K t.1.1.1 t.1.2.1 :=
      (dif_pos hc).trans (finsum_eq_single _ t fun b hb => absurd (hsub.elim b t) hb)
    show IsUnit (strips χ K (D.w m) x.1 x.1)
    rw [e]
    exact (χ.disc _).isUnit.mul (Int.isUnit_iff.2 (memberSign_point_eq_one_or
      (isTamedPath_complexPath (D.pair i j hij)) hF₀ hJS h.joins h.isPath hp hp' h.regular t.1))
  · have hlt := Relation.TransGen.lift (p := fun s t : Set S => t < s) wt (fun y z hyz =>
      have ⟨t, ht⟩ := exists_strip_of_strips_ne_zero hyz.2
      (hwt y z 0 (zero_mem _) ⟨⟨t, ht⟩⟩).resolve_left fun h => hyz.1 h.1.symm) _ _ hx
    rwa [Relation.transGen_eq_self] at hlt

end IsRegularJoining

end RefinedNotions.SignedNaturality
