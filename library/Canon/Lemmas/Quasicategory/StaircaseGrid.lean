import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.InfinityCat.BottomExtension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandStaircase
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Spectrum objects on the staircase and on the grid

A sequence of loop squares, each starting at the corner where the previous one ends, is a diagram on
the staircase in `ℕ × ℕ`.  In a pointed quasicategory with finite limits it extends to a diagram on
`ℤ × ℤ` with zero objects off the diagonal and pullback squares on it: first to the band
`|i - j| ≤ 1`, then by zero objects to the points with a negative coordinate that are off the
diagonal, and then by pullbacks to the negative part of the diagonal.  The two kinds of diagram are
the descriptions of spectrum objects of Lurie, *Higher algebra*, Proposition 1.4.2.24, and of Groth,
*A short course on ∞-categories*, Definition 5.20.

## Main results

* `InfinityFoundations.exists_stabilization_extension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityFoundations

open SSet FoundationalLemmas.Spectrification
open InfinityCat (Band)

/-- The point of the band on the same side of the diagonal as a point of the grid, with the same
smaller coordinate. -/
def bandPoint (p : ℤ × ℤ) : Band.{u} :=
  ⟨⟨(if p.1 ≤ p.2 then p.1.toNat else p.2.toNat + 1,
    if p.2 ≤ p.1 then p.2.toNat else p.1.toNat + 1), by split_ifs <;> omega⟩⟩

/-- The points of the band increase with the points of the grid that have no negative
coordinate. -/
theorem bandPoint_mono {p q : ℤ × ℤ} (h : p ≤ q) (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    bandPoint.{u} p ≤ bandPoint q := by
  obtain ⟨h₃, h₄⟩ := Prod.le_def.1 h
  refine (Band.le_iff _ _).2 ⟨?_, ?_⟩ <;> simp only [bandPoint] <;> split_ifs <;> omega

/-- The points of `Q_0` as points of the band with a new least element: the points with a negative
coordinate go to the least element. -/
def gridToBand : nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) ⟶ nerve (WithBot Band.{u}) :=
  nerveMap (Monotone.functor (f := fun p ↦ if 0 ≤ p.down.1.1 ∧ 0 ≤ p.down.1.2 then
    (bandPoint.{u} p.down.1 : WithBot Band.{u}) else ⊥) fun p q h ↦ by
      have hpq : p.down.1 ≤ q.down.1 := h
      obtain ⟨h₃, h₄⟩ := Prod.le_def.1 hpq
      dsimp only
      split_ifs with hp hq
      · exact WithBot.coe_le_coe.2 (bandPoint_mono hpq hp.1 hp.2)
      · exact absurd ⟨hp.1.trans h₃, hp.2.trans h₄⟩ hq
      · exact bot_le
      · exact bot_le)

variable {C : SSet.{u}} [Quasicategory C]

/-- A diagram on the staircase extends to the band. -/
theorem exists_extension_band (F : (staircase.{u} : SSet.{u}) ⟶ C) :
    ∃ G : nerve Band.{u} ⟶ C, staircaseToBand ≫ G = F := by
  let e := asIso (Subcomplex.toRange staircaseToBand.{u})
  have he : staircaseToBand.{u} = e.hom ≫ (Subcomplex.range staircaseToBand.{u}).ι :=
    (Subcomplex.toRange_ι _).symm
  have hS : innerAnodyneExtensions (Subcomplex.range staircaseToBand.{u}).ι := by
    rw [range_staircaseToBand]
    exact Band.innerAnodyne_squares
  obtain ⟨G, hG⟩ := InfinityCat.exists_inner_extension hS (e.inv ≫ F)
  exact ⟨G, by rw [he, Category.assoc, hG, Iso.hom_inv_id_assoc]⟩

/-- The square at `(n, n)` of the grid, for `n ≥ 0`, in `Q_0`. -/
def nonnegSquare (n : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶
    nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) :=
  stageSquare (n : ℤ) ≫ Subcomplex.homOfLE (belowStage_antitone n.cast_nonneg) ≫
    (belowStageIso 0).inv

/-- The square in `Q_0` is the square of the grid. -/
theorem nonnegSquare_comp_belowInclusion (n : ℕ) :
    nonnegSquare.{u} n ≫ belowInclusion 0 = squareMap (n : ℤ) := by
  rw [nonnegSquare, ← belowStageIso_hom_ι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The square in `Q_0` is the square of the staircase. -/
theorem nonnegSquare_comp_gridToBand (n : ℕ) :
    nonnegSquare.{u} n ≫ gridToBand =
      staircaseSquare n ≫ staircaseToBand ≫ InfinityCat.toWithBot Band.{u} := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  let p : ℤ × ℤ := (((nonnegSquare.{u} n).app d s).obj i).down.1
  have hp : p = ((n : ℤ) + ((stdSimplex.asOrderHom s.1 i : Fin 2) : ℤ),
      (n : ℤ) + ((stdSimplex.asOrderHom s.2 i : Fin 2) : ℤ)) := stageSquare_obj n s i
  change (if 0 ≤ p.1 ∧ 0 ≤ p.2 then (bandPoint.{u} p : WithBot Band.{u}) else ⊥) = _
  rw [if_pos (by rw [hp]; exact ⟨by positivity, by positivity⟩)]
  refine congrArg WithBot.some (ULift.ext _ _ (Subtype.ext ?_))
  have h : ∀ a b : Fin 2, (bandPoint.{u} ((n : ℤ) + (a : ℤ), (n : ℤ) + (b : ℤ))).down.1 =
      (n + a.val, n + b.val) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [bandPoint]
  rw [hp]
  exact h _ _

/-- A point off the diagonal goes to a corner off the diagonal of a square of the staircase. -/
theorem exists_corner_eq_bandPoint {p : ℤ × ℤ} (hp : p.1 ≠ p.2) :
    ∃ (n : ℕ) (a b : Fin 2), a ≠ b ∧ staircaseToBand.app (op ⦋0⦌)
      ((staircaseSquare n).app _ (unitSquareVertex a b)) = nerveEquiv.symm (bandPoint.{u} p) := by
  have key : ∀ (n : ℕ) (a b : Fin 2), (bandPoint.{u} p).down.1 = (n + a.val, n + b.val) →
      staircaseToBand.app (op ⦋0⦌) ((staircaseSquare n).app _ (unitSquareVertex a b)) =
        nerveEquiv.symm (bandPoint.{u} p) := fun n a b h ↦
    nerveEquiv.injective (ULift.ext _ _ (Subtype.ext h.symm))
  rcases lt_or_gt_of_ne hp with h | h
  · refine ⟨p.1.toNat, 0, 1, by decide, key _ _ _ ?_⟩
    simp [bandPoint, h.le, h.not_ge]
  · refine ⟨p.2.toNat, 1, 0, by decide, key _ _ _ ?_⟩
    simp [bandPoint, h.le, h.not_ge]

/-- **A spectrum object on the staircase extends to one on the grid**, with the same `Ω^∞`: in a
pointed quasicategory with finite limits, a sequence of loop squares is the part without negative
coordinates of a diagram on the grid that is terminal off the diagonal and has pullback squares on
it. -/
theorem exists_stabilization_extension (hC : HasFiniteColimits C.op) {z : C _⦋0⦌}
    (hz : IsZeroVertex C z) (E : (spectra.objects C : SSet.{u}) _⦋0⦌) :
    ∃ Z : (stabilization C : SSet.{u}) _⦋0⦌,
      (∀ n : ℕ, squareMap (n : ℤ) ≫ homOfVertex Z.1 = staircaseSquare n ≫ homOfVertex E.1) ∧
        (stabilizationOmegaInfty C).app _ Z = (spectrumObjectsOmegaInfinity C).app _ E := by
  obtain ⟨G, hG⟩ := exists_extension_band (homOfVertex E.1)
  obtain ⟨B, hB, hBz⟩ := InfinityCat.exists_extension_withBot G
    (InfinityCat.isStronglyInitial_of_isHomInitial hz.1)
  obtain ⟨Z, hZ, hsq⟩ := exists_extension_belowInclusion hC (n := 0) (gridToBand ≫ B)
  have hsquare : ∀ n : ℕ, squareMap (n : ℤ) ≫ Z = staircaseSquare n ≫ homOfVertex E.1 := fun n ↦ by
    rw [← nonnegSquare_comp_belowInclusion, Category.assoc, hZ, ← Category.assoc,
      nonnegSquare_comp_gridToBand, Category.assoc, Category.assoc, hB, hG]
  have hE : ∀ n : ℕ, (IsZeroVertex C ((staircaseSquare n ≫ homOfVertex E.1).app _
      (unitSquareVertex 0 1)) ∧ IsPullbackSquare
        ((unitSquareTriangle 0 1).map (staircaseSquare n ≫ homOfVertex E.1))
        ((unitSquareTriangle 1 0).map (staircaseSquare n ≫ homOfVertex E.1))) ∧
      IsZeroVertex C ((staircaseSquare n ≫ homOfVertex E.1).app _ (unitSquareVertex 1 0)) :=
    fun n ↦ by
      have h := (InfinityCat.mem_loopDiagrams_iff _).1
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 E.2 n)
      rwa [homOfVertex_pre_app_vertex] at h
  refine ⟨⟨diagramVertex Z, (vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_⟩, fun n ↦ ?_, ?_⟩
  · rw [homOfVertex_diagramVertex_eq]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ (hasPullbackSquaresBelow_iff (i + 1) Z).1 (fun k _ ↦ ?_) i
      (lt_add_one i)⟩
    · have e : Z.app _ (gridVertex (i, j)) = B.app _ (gridToBand.app _
          (gridVertex (I := {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) ⟨(i, j), Or.inl hij⟩)) :=
        congrArg (fun f : nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) ⟶ C ↦
          f.app (op ⦋0⦌) (gridVertex ⟨(i, j), Or.inl hij⟩)) hZ
      rw [e]
      by_cases h : 0 ≤ i ∧ 0 ≤ j
      · obtain ⟨n, a, b, hab, hn⟩ := exists_corner_eq_bandPoint.{u} (p := (i, j)) hij
        have e' : gridToBand.app _
            (gridVertex (I := {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) ⟨(i, j), Or.inl hij⟩) =
              (InfinityCat.toWithBot Band.{u}).app (op ⦋0⦌) (nerveEquiv.symm (bandPoint (i, j))) :=
          nerveEquiv.injective (if_pos h)
        rw [e', ← hn]
        have e'' := congrArg (fun f : (staircase.{u} : SSet.{u}) ⟶ C ↦
          f.app (op ⦋0⦌) ((staircaseSquare n).app _ (unitSquareVertex a b))) hG
        rw [← hB] at e''
        refine (congrArg (IsHomTerminal C) e'').mpr ?_
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact (hE n).1.1.2
        · exact (hE n).2.2
        · exact absurd rfl hab
      · have e' : gridToBand.app _
            (gridVertex (I := {p : ℤ × ℤ // p.1 ≠ p.2 ∨ 0 ≤ p.1}) ⟨(i, j), Or.inl hij⟩) =
              nerveEquiv.symm (⊥ : WithBot Band.{u}) :=
          nerveEquiv.injective (if_neg h)
        rw [e', hBz]
        exact hz.2
    · rcases lt_or_ge k 0 with hk | hk
      · exact hsq k hk
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [hsquare]
        exact (hE n).1.2
  · rw [homOfVertex_diagramVertex_eq]
    exact hsquare n
  · have e : (squareMap 0).app _ (unitSquareVertex 0 0) = gridVertex.{u} ((0 : ℤ), (0 : ℤ)) :=
      gridChain_ext fun l ↦ (stageSquare_obj 0 _ l).trans rfl
    have e' : (staircaseSquare 0).app _ (unitSquareVertex 0 0) = staircaseVertex.{u} 0 :=
      Subtype.ext (nerveEquiv.injective rfl)
    refine (evalAt_app_diagramVertex Z (gridVertex (0, 0))).trans (Eq.trans ?_
      (evalAt_app_eq_homOfVertex_app E.1 (staircaseVertex 0)).symm)
    rw [← e, ← e']
    exact congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C ↦ f.app _ (unitSquareVertex 0 0))
      (hsquare 0)

end InfinityFoundations
