import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternBystanderImages
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontClasses
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.RowFamilies

/-!
# The half turn and the straightening of three standard discs

The half turn of the first two of three standard discs in the front disc is read as the half turn
of points, and the straightening of the three as the identity, so the loops of the first disc
round the handles satisfy the relations of the loops of points.

## Main results

* `Canon.GluingPattern.readClass_rowMotion`: motions of rows of one order are read as identities.
* `Canon.GluingPattern.readClass_loopTurn`, `Canon.GluingPattern.readClass_loopShift`
* `Canon.GluingPattern.isFrontLoop_discFrontLoop`
-/

open CategoryTheory Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)
open DiscCocone (loopTurn loopShift IsFrontLoop)

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

private theorem cons_two {α : Type*} (a : α) (f : Fin 2 → α) :
    (Fin.cons a f : Fin 3 → α) 2 = f 1 :=
  rfl

/-- A motion of rows in the front disc which keeps one order is read as the identity. -/
theorem readClass_rowMotion (m : DiscMotion r 1) {ν : Equiv.Perm (Fin r)}
    (hrow : ∀ t, (m.config t).IsRow) (hν : ∀ t, (m.config t).IsSortedBy ν)
    {x y : DiscEmbeddings P.orientation r} (hx : (m.config 0).precomp P.frontDisc = x)
    (hy : (m.config 1).precomp P.frontDisc = y) (h : P.order (P.shadow r x) = ν)
    (h' : P.order (P.shadow r y) = ν) :
    P.readClass (x := ⟨x⟩) (y := ⟨y⟩) h h'
      (Path.Homotopic.Quotient.mk (m.path P.frontDisc hx hy)) = 𝟙 _ := by
  have e : (FundamentalGroupoid.map (P.shadow r)).map
      (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
      (Path.Homotopic.Quotient.mk (m.path P.frontDisc hx hy)) =
        P.straightHom (P.shadow r x) (P.shadow r y) (h.trans h'.symm) := by
    refine (map_pathHom (P.shadow r) (m.path P.frontDisc hx hy)).trans
      (pathHom_eq_straightHom _ (fun i => ?_) (fun t i => ?_) fun t => ?_)
    · refine Continuous.congr (f := fun t => 1 / 2 + Complex.I + (m.config t).centre i) ?_
        fun t => (position_shadow_rowDiscs (m.config t) i).symm
      exact continuous_const.add ((continuous_apply i).comp m.continuous_centre)
    · obtain ⟨a, ha, e⟩ := framing_shadow_rowDiscs_mem (P := P) (hrow t) i
      show (P.shadow r (P.rowDiscs (m.config t))).framing i ∈ slitPlane
      rw [e]
      exact Or.inl (by simpa using ha)
    · show P.order (P.shadow r (P.rowDiscs (m.config t))) = _
      rw [order_shadow_rowDiscs (hν t), h]
  rw [readClass, IsIso.inv_comp_eq]
  refine (congrArg (· ≫ P.canonicalHom _ h') (e.trans (straightHom_eq h h'))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (P.canonicalHom _ h ≫ ·) (IsIso.inv_hom_id _)).trans
    ((Category.comp_id _).trans (Category.comp_id _).symm)

variable (P)

theorem isSortedBy_comp_pair_pair :
    ((DiscConfiguration.pair 0).comp (DiscConfiguration.pair 1)).IsSortedBy 1 :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [DiscConfiguration.comp, DiscConfiguration.pair, cons_two] <;> norm_num

/-- The half turn of the first two of three standard discs is read as that of points. -/
theorem readClass_loopTurn :
    P.readClass (P.order_shadow_standard 3) P.order_shadow_exchanged (loopTurn P.frontDisc) =
      P.frontTurn 1 (one_mul _) := by
  have key := map_shadow_halfTurn (P := P) (r := 1) (DiscConfiguration.isRow_pair 0)
    isSortedBy_comp_pair_pair (m := 0) (m' := 1) rfl rfl rfl
    ((P.order_shadow_standard 3).trans (P.order_standardFamily 1).symm)
    (P.order_shadow_exchanged.trans ((one_mul _).symm.trans (P.order_standardFamily _).symm))
  suffices ∀ (μ : Equiv.Perm (Fin 3)) (e : (1 : Equiv.Perm (Fin 3)) * Equiv.swap 0 1 = μ)
      (h : P.order (P.shadow 3 ((FundamentalGroupoid.map
        (DiscConfiguration.relabel (swapFirst 1)).precomp).obj (standard P.frontDisc 3)).as) = μ),
      P.readClass (P.order_shadow_standard 3) h (loopTurn P.frontDisc) = P.frontTurn 1 e from
    this _ (one_mul _) _
  rintro μ rfl h
  refine (IsIso.inv_comp_eq _).2 ?_
  rw [← P.straightHom_standardFamily (P.order_shadow_standard 3),
    ← P.straightHom_standardFamily h]
  exact (congrArg (· ≫ _) (map_pathHom (P.shadow 3) _)).trans key

theorem isSortedBy_assoc (t : I) : ((DiscMotion.assoc 0).config t).IsSortedBy 1 :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain ⟨t₀, t₁⟩ := t.2
    fin_cases i <;>
      simp [DiscMotion.assoc] <;>
      linarith

/-- The family with the last two discs in one stands in the order of its numbers. -/
theorem order_shadow_shifted :
    P.order (P.shadow 3
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).obj
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).obj
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).obj
            (standard P.frontDisc 2)))).as) = 1 :=
  (congrArg (fun e => P.order (P.shadow 3 e)) (DiscMotion.assoc_one P.frontDisc).symm).trans
    (order_shadow_rowDiscs (isSortedBy_assoc 1))

/-- The straightening of three standard discs is read as the identity. -/
theorem readClass_loopShift :
    P.readClass (P.order_shadow_standard 3) P.order_shadow_shifted (loopShift P.frontDisc) =
      𝟙 _ :=
  readClass_rowMotion (DiscMotion.assoc 0) (DiscMotion.isRow_assoc 0) isSortedBy_assoc
    (DiscMotion.assoc_zero _) (DiscMotion.assoc_one _) _ _

/-- The loop of the pair round a handle moves the first of three discs as the loop of three. -/
theorem isFrontLoop_discFrontLoop (a : Fin n) :
    IsFrontLoop (P.discFrontLoop a) (P.tripleFrontLoop a) := by
  refine P.isFrontLoop_tripleFrontLoop a _ P.order_shadow_shifted P.readClass_loopShift ?_
  have e : bystanderPair.precomp = ((DiscConfiguration.relabel (rotateThree 0)).precomp.comp
      ((DiscConfiguration.pair 1).precomp.comp
        (DiscConfiguration.relabel (swapFirst 0)).precomp) :
      C(DiscEmbeddings P.orientation 2, DiscEmbeddings P.orientation 3)) :=
    ContinuousMap.ext P.bystanderPair_precomp
  have h := readClass_map_congr (h := (P.order_beside_standard_zero isBesideRow_bystanderPair))
    (h' := (P.order_beside_standard_zero isBesideRow_bystanderPair)) e
    (p := P.discFrontLoop a) (k := P.order_shadow_shifted) (k' := P.order_shadow_shifted)
  refine Eq.trans ?_ (h.symm.trans ((IsIso.inv_comp_eq _).2
    (P.map_shadow_bystanderPair_discFrontLoop a)))
  refine congrArg (P.readClass _ _) ?_
  induction P.discFrontLoop a using Quotient.inductionOn
  rfl

end Canon.GluingPattern

end
