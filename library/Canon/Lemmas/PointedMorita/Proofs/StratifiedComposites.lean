import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.PointedMorita.EuclideanAlgebras
import Canon.Lemmas.PointedMorita.Proofs.FactorizationComposites
import Canon.Lemmas.PointedMorita.Proofs.StratifiedFamilies

/-!
# Constructible factorization algebras are composite algebras

The hyperplanes of a stratification of `ℝⁿ` give every open box its labels: the open intervals
between hyperplanes in which its sides start and end.  Boxes with the same labels meet the same
flats.  So a constructible factorization algebra has, on the grids over the stratification, the
values of a composite algebra.

## Main results

* `FactorizationHomology.Stratification.IsEuclideanConstructible.isConstantOnBoxes`: the values at
  boxes depend on the labels.
* `FactorizationHomology.Stratification.IsEuclideanConstructible.exists_isComposite`,
  `HigherCat.PointedPresentation.exists_isComposite`: the composite algebra.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ}

theorem rightEnd_le_leftEnd (X : Stratification n m) (d : Fin n) (v v') (h : v < v') :
    X.rightEnd d v ≤ X.leftEnd d v' := by
  unfold rightEnd
  induction v using Fin.lastCases with
  | last => exact ((Fin.le_last v').not_gt h).elim
  | cast i =>
    induction v' using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ i' =>
      rw [Fin.lastCases_castSucc]
      exact strictMono_shrink.monotone
        ((X.strictMono_cut d).monotone (Fin.castSucc_lt_succ_iff.1 h))

variable {X : Stratification n m} {i j : ∀ d, Fin ((X.shape d).len + 1)}
  {lo hi lo' hi' : Fin n → ℝ} {U W : Opens (ULift.{u} (Fin n → ℝ))}

variable (X i j lo hi U) in
/-- `U` is the open box with the ends `lo` and `hi`, which lie in the open intervals with the labels
`i` and `j`. -/
structure IsRegionBox : Prop where
  mem_iff : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d
  lower : ∀ d, lo d ∈ X.region d (i d)
  upper : ∀ d, hi d ∈ X.region d (j d)
  lo_lt_hi : ∀ d, lo d < hi d

theorem IsRegionBox.isOpenBox (h : IsRegionBox X i j lo hi U) : IsOpenBox U :=
  ⟨lo, hi, h.lo_lt_hi, Set.ext fun x =>
    (h.mem_iff x).trans ⟨fun h d _ => h d, fun h d => h d trivial⟩⟩

/-- Boxes with the same labels meet the same flats. -/
theorem IsRegionBox.meetSameFlats (h : IsRegionBox X i j lo hi U) (h' : IsRegionBox X i j lo' hi' W)
    (𝒯 : Set (Set (Fin n))) : X.MeetSameFlats 𝒯 U W := by
  have key {lo hi lo' hi' : Fin n → ℝ} {U W : Opens (ULift.{u} (Fin n → ℝ))}
      (h : IsRegionBox X i j lo hi U) (h' : IsRegionBox X i j lo' hi' W) {T : Set (Fin n)}
      {x : ULift.{u} (Fin n → ℝ)} (hx : ∀ d ∈ T, x.down d ∈ Set.range (X.cut d))
      (hy : ∃ y ∈ U, ∀ d ∈ T, y.down d = x.down d) : ∃ y ∈ W, ∀ d ∈ T, y.down d = x.down d := by
    classical
    obtain ⟨y, hy, hyx⟩ := hy
    refine ⟨⟨fun d => if d ∈ T then x.down d else (lo' d + hi' d) / 2⟩,
      (h'.mem_iff _).2 fun d => ?_, fun d hd => if_pos hd⟩
    change lo' d < ite _ _ _ ∧ ite _ _ _ < hi' d
    split_ifs with hd
    · obtain ⟨c, hc⟩ := hx d hd
      have := (h.mem_iff y).1 hy d
      rw [hyx d hd, ← hc] at this
      rw [← hc]
      exact ⟨((h'.lower d) c).2 (not_lt.1 fun h'' => (((h.lower d) c).1 h'').not_gt this.1),
        ((h'.upper d) c).1 (not_le.1 fun h'' => (((h.upper d) c).2 h'').not_gt this.2)⟩
    · have := h'.lo_lt_hi d
      constructor <;> linarith
  exact fun T _ x hx => ⟨key h h' hx, key h' h hx⟩

/-- The preimage in `ℝⁿ` of a box in the open cube has the same labels. -/
theorem exists_isRegionBox (h : IsLabelledBox X.leftEnd X.rightEnd i j lo hi) :
    ∃ lo' hi', IsRegionBox.{u} X i j lo' hi' (Opens.comap (shrinkMap n) (openBox lo hi)) := by
  choose lo' h₁ h₂ using fun d => exists_mem_region_eq (h.lower d).1 (h.lower d).2
  choose hi' h₃ h₄ using fun d => exists_mem_region_eq (h.upper d).1 (h.upper d).2
  refine ⟨lo', hi', fun x => forall_congr' fun d => ?_, h₁, h₃, fun d => ?_⟩
  · rw [← h₂, ← h₄]
    exact and_congr strictMono_shrink.lt_iff_lt strictMono_shrink.lt_iff_lt
  · rw [← strictMono_shrink.lt_iff_lt, h₂, h₄]
    exact h.lo_lt_hi d

variable {𝒯 : Set (Set (Fin n))} {C : SymmetricMonoidalInfinityCategory.{u}}

/-- If `A` is constructible for `X`, its push-forward to the open cube does not change when a box
gets larger but keeps its labels. -/
theorem IsEuclideanConstructible.isConstantOnBoxes
    {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total} (hA : X.IsEuclideanConstructible 𝒯 C A)
    (i j : ∀ d, Fin ((X.shape d).len + 1)) : IsConstantOnBoxes X.leftEnd X.rightEnd i j
      (nerveMap (OpenFam.preimage (shrinkMap n)) ≫ A) := by
  intro lo hi lo' hi' h h' hlo hhi
  obtain ⟨_, _, hU⟩ := exists_isRegionBox.{u} h
  obtain ⟨_, _, hW⟩ := exists_isRegionBox.{u} h'
  exact isInvertibleEdge_of_edge_eq (congrArg (A.app _)
    (nerveMap_app_mk₁ (OpenFam.preimage (shrinkMap n))
      (OpenFam.single.map (homOfLE (openBox_mono hlo hhi)))).symm)
    (hA.2 _ _ (Opens.comap_mono (shrinkMap n) (openBox_mono hlo hhi)) hU.isOpenBox hW.isOpenBox
      (hU.meetSameFlats hW 𝒯))

variable {V D : SSet.{u}} {q : V ⟶ NFin.{u}} {G : V ⟶ C.total} {p : D ⟶ NDelta.{u} n} {t : D ⟶ V}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V}

/-- **A constructible factorization algebra gives a composite algebra** with the same values on all
grids over the stratification. -/
theorem IsEuclideanConstructible.exists_isComposite (hF : X.IsEuclideanConstructible 𝒯 C (F ≫ G))
    (h : IsPointedObjects C.proj q G) (ht : IsCutPullback q p t) (hp : IsDeltaMonoidal n p)
    (hg : ∀ (i : Fin n) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r) :
    ∃ M : NDelta.over.{u} X.shape ⟶ D, DeltaAlg.IsComposite p X.shape M ∧
      AreNaturallyEquivalentOver q (nerveMap Grid.toOver ≫ M ≫ t) (nerveMap (gridsFam X) ≫ F) :=
  FactorizationHomology.exists_isComposite X.leftEnd_lt_rightEnd X.rightEnd_le_leftEnd h
    (F' := nerveMap (OpenFam.preimage (shrinkMap n)) ≫ F) (hF.1.pushforward (shrinkMap n))
    (fun i j _ => hF.isConstantOnBoxes i j) ht hp hg

end FactorizationHomology.Stratification

namespace HigherCat.PointedPresentation

open FactorizationHomology FactorizationHomology.Stratification Checks.PointedMorita

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m} {D : SSet.{u}} {p : D ⟶ NDelta.{u} n}
  {t : D ⟶ P.pointedRows.obj (op (zeroIndex m))}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}

/-- **Constructible factorization algebras come from composite algebras**, by their values on the
grids over the stratification. -/
theorem exists_isComposite (hF : F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)))
    (ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) p t) :
    ∃ M : NDelta.over.{u} X.shape ⟶ D, DeltaAlg.IsComposite p X.shape M ∧
      AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
        (nerveMap Grid.toOver ≫ M ≫ t) (nerveMap (gridsFam X) ≫ F) := by
  have h := P.isPointedMoritaRows
  obtain ⟨A, hA, e⟩ := hF
  rw [show (toZero (op (zeroIndex m)).unop).op = 𝟙 _ from congrArg _ (hom_zeroIndex_ext _ _),
    CategoryTheory.Functor.map_id, Category.comp_id] at e
  subst e
  exact hA.exists_isComposite (h.1 _) ht (isDeltaMonoidal_of_isPullback_cut ht (h.1 _).1)
    fun _ E r hr => h.2.1 E r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, ht⟩ hr)

end HigherCat.PointedPresentation
