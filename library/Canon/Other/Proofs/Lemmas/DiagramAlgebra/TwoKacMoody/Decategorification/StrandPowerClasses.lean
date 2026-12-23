import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeOpposite
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeReverse
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeRotate
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.MateRing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandMaps

/-!
# Divided powers on upward and on downward strands

The maps of the quiver Hecke category to upward and to downward strands send the class of a
divided power to that of the divided power 1-arrow of the same sign. Upward the idempotent goes to
the idempotent. Downward it goes to an idempotent of the same kind with the strands numbered from
the other end and negated crossings, which absorbs the idempotent and is absorbed by it.

## Main statements

* `Canon.k0Map_upwardMap_gradedQuiverHeckeDividedPower`,
  `Canon.k0Map_downwardMap_gradedQuiverHeckeDividedPower`: in the graded algebra.
* `Canon.k0Map_upwardMap_quiverHeckeDividedPower`,
  `Canon.k0Map_downwardMap_quiverHeckeDividedPower`: in the algebra without grading.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe u w w'

namespace TwoPresentation.LetterMap

variable {k k' L L' X X' Γ Γ' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] [AddCommGroup X]
  [AddCommGroup X'] [AddCommGroup Γ] [AddCommGroup Γ']
  {S : TwoPresentation.{w} k L X Γ} {T : TwoPresentation.{w'} k' L' X' Γ'} {F : LetterMap S T}
  {lam mu : X'}

/-- The class of the summand cut out by `a` goes to that cut out by `b` when the image of `a`
and `b` absorb each other. -/
lemma k0Map_of_pathSummand (hF : F.Respects) {M : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) {N : T.ShiftedPath lam mu} (hN : F.mapPath M hM = N)
    {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k (F.obj lam) M.path M.path (M.shift - M.shift))
    (ha' : ShiftedPath.homMk a ha ≫ ShiftedPath.homMk a ha =
      (ShiftedPath.homMk a ha : M ⟶ M))
    {b : T.quiver.DiagramAlgebra k'}
    (hb : b ∈ T.quiver.homogeneousDiagrams k' lam N.path N.path (N.shift - N.shift))
    (hb' : ShiftedPath.homMk b hb ≫ ShiftedPath.homMk b hb = (ShiftedPath.homMk b hb : N ⟶ N))
    (hab : T.Congr lam N.path N.path (F.onDiagrams lam a * b) (F.onDiagrams lam a))
    (hba : T.Congr lam N.path N.path (b * F.onDiagrams lam a) b) :
    k0Map hF lam mu (K0.of (pathSummand (ShiftedPath.homMk a ha) ha')) =
      K0.of (pathSummand (ShiftedPath.homMk b hb) hb') := by
  subst hN
  set e : F.mapPath M hM ⟶ F.mapPath M hM :=
    ShiftedPath.homMk (F.onDiagrams lam a) (F.onDiagrams_mem_shifted ha)
  have he : e ≫ e = e := (onShifted_comp hF hM hM hM (ShiftedPath.homMk a ha)
    (ShiftedPath.homMk a ha)).symm.trans (congrArg (onShifted hF hM hM) ha')
  refine (k0Map_of hF _).trans ((SplitK0.of_eq_of_iso (onCompletionSummandIso hF hM
    (ShiftedPath.homMk a ha) ha' e he rfl HEq.rfl)).trans ?_)
  refine of_pathSummand_eq he hb' e (ShiftedPath.homMk b hb) he ?_ hb' ?_ ?_ ?_ <;>
    refine (ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ ?_)
  · exact hab
  · exact hba
  · exact hab
  · exact hba

end TwoPresentation.LetterMap

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation GradedTwoQuiver

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {degB : QuiverHecke.Generator I → Γ}
  {Q : I → I → MvPolynomial (Fin 2) k} (h : IsStrandGrading R deg degB)

lemma strandDuals_pathUnit_replicate (hdeg : IsBalanced R deg) (i : I) : ∀ m : ℕ,
    (strandDuals (k := k) (Q := Q) hdeg).pathUnit (List.replicate m i) =
      nestedUnit k R deg i m
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, StrandDuals.pathUnit, strandDuals_pathUnit_replicate hdeg i m,
      nestedUnit]
    simp [strandDuals, StrandDuals.dualPath, List.map_replicate]

lemma strandDuals_pathCounit_replicate (hdeg : IsBalanced R deg) (i : I) : ∀ m : ℕ,
    (strandDuals (k := k) (Q := Q) hdeg).pathCounit (List.replicate m i) =
      nestedCounit k R deg i m
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, StrandDuals.pathCounit, strandDuals_pathCounit_replicate hdeg i m,
      nestedCounit]
    rfl

/-- On parallel strands of one colour the mate along dual paths is the mate of the nested
adjunction. -/
lemma strandDuals_mate_replicate (hdeg : IsBalanced R deg) (i : I) (m : ℕ)
    (a : (quiver R deg).DiagramAlgebra k) :
    (strandDuals (k := k) (Q := Q) hdeg).mate (List.replicate m i) (List.replicate m i) a =
      (presentation R deg Q).mate (List.replicate m (neg i)) (nestedUnit k R deg i m)
        (nestedCounit k R deg i m) a := by
  rw [StrandDuals.mate_apply, strandDuals_pathUnit_replicate, strandDuals_pathCounit_replicate]
  simp [strandDuals, StrandDuals.dualPath, List.map_replicate, mateBetween, TwoPresentation.mate]

/-- The upward image of a dot among parallel strands. -/
lemma upwardMap_onStrands_dot (lam : X) (i : I) (m a : ℕ) :
    (upwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).onStrands k i (.dot i) 1 m a) =
      strandDot k R deg i m a := by
  unfold GradedTwoQuiver.onStrands strandDot
  by_cases ha : a < m
  · rw [if_pos (show a + 1 ≤ m by omega), if_pos ha]
    refine (upwardMap_slice h lam _ _ _).trans ?_
    simp [dotAt, upGenerator, List.map_replicate]
  · rw [if_neg (show ¬a + 1 ≤ m by omega), if_neg ha, map_zero]

/-- The upward image of a crossing among parallel strands. -/
lemma upwardMap_onStrands_cross (lam : X) (i : I) (m a : ℕ) :
    (upwardMap Q h).onDiagrams lam
        ((QuiverHecke.quiver degB).onStrands k i (.cross i i) 2 m a) =
      strandCrossing k R deg i m a := by
  unfold GradedTwoQuiver.onStrands strandCrossing
  by_cases ha : a + 1 < m
  · rw [if_pos (show a + 2 ≤ m by omega), if_pos ha]
    refine (upwardMap_slice h lam _ _ _).trans ?_
    simp [upGenerator, List.map_replicate]
  · rw [if_neg (show ¬a + 2 ≤ m by omega), if_neg ha, map_zero]

/-- The upward image of the idempotent of a divided power. -/
lemma upwardMap_dividedIdempotent (lam : X) (i : I) (m : ℕ) :
    (upwardMap Q h).onDiagrams lam (QuiverHecke.dividedIdempotent k degB i m) =
      dividedIdempotentPos k R deg i m := by
  show ((upwardMap Q h).onDiagrams lam).toRingHom (_ * _) = _
  rw [map_mul, map_staircase, map_longestWord]
  exact congrArg₂ (fun x t => staircase x m * longestWord t m)
    (funext (upwardMap_onStrands_dot h lam i m)) (funext (upwardMap_onStrands_cross h lam i m))

/-- The downward image of a generator among parallel strands is the signed mate of the generator
in the opposite position. -/
lemma downwardMap_onStrands {i : I} {g : QuiverHecke.Generator I} {n m a : ℕ} (hn : a + n ≤ m)
    (hs : QuiverHecke.Generator.source g = List.replicate n i)
    (ht : QuiverHecke.Generator.target g = List.replicate n i) (lam : X) :
    (presentation R deg Q).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
      ((downwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).onStrands k i g n m a))
      (QuiverHecke.rotationSign k g • (presentation R deg Q).mate (List.replicate m (neg i))
        (nestedUnit k R deg i m) (nestedCounit k R deg i m)
        ((quiver R deg).slice k (List.replicate (m - n - a) (pos i)) (upGenerator g)
          (List.replicate a (pos i)))) := by
  rw [GradedTwoQuiver.onStrands, if_pos hn]
  have hd : (QuiverHecke.quiver degB).slice k (List.replicate a i) g
      (List.replicate (m - n - a) i) ∈
      (QuiverHecke.quiver degB).diagrams k (List.replicate m i) (List.replicate m i) :=
    slice_mem_diagrams_of_eq _ _ _
      (by simp [hs, List.replicate_append_replicate]; omega)
      (by simp [ht, List.replicate_append_replicate]; omega)
  have := downwardMap_onDiagrams (Q := Q) h (lam := lam) hd
  simp only [List.map_replicate, List.reverse_replicate, QuiverHecke.rotate_slice, map_smul]
    at this
  rw [upwardMap_slice h lam, strandDuals_mate_replicate] at this
  simpa only [List.map_replicate] using this

/-- Downward the idempotent of a divided power goes to an idempotent that absorbs that of the
divided power and is absorbed by it. -/
lemma downwardMap_dividedIdempotent (lam : X) (i : I) (m : ℕ) (hQ : Q i i = 0) :
    (presentation R deg Q).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
        ((downwardMap Q h).onDiagrams lam (QuiverHecke.dividedIdempotent k degB i m) *
          dividedIdempotent k R deg Q (neg i) m)
        ((downwardMap Q h).onDiagrams lam (QuiverHecke.dividedIdempotent k degB i m)) ∧
      (presentation R deg Q).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
        (dividedIdempotent k R deg Q (neg i) m *
          (downwardMap Q h).onDiagrams lam (QuiverHecke.dividedIdempotent k degB i m))
        (dividedIdempotent k R deg Q (neg i) m) := by
  set S := presentation R deg Q
  set w := List.replicate m (neg i)
  have hp := isDualPair_nested (k := k) (Q := Q) h.balanced i m
  have hN := nilHeckeRelations (deg := deg) (k := k) (Q := Q) (R := R)
    (lam + (quiver R deg).pathWeight w) i m hQ
  let ψ := ((downwardMap Q h).onDiagrams lam).toRingHom
  let G := fun (g : QuiverHecke.Generator I) (n a : ℕ) =>
    (QuiverHecke.quiver degB).onStrands k i g n m a
  have hψ : ∀ g n a, QuiverHecke.Generator.source g = List.replicate n i →
      QuiverHecke.Generator.target g = List.replicate n i → ψ (G g n a) ∈ S.endDiagrams w := by
    intro g n a hs ht
    have := LetterMap.onDiagrams_mem (F := downwardMap Q h) (lam := lam)
      (onStrands_mem (k := k) (S := QuiverHecke.presentation degB Q) hs ht m a)
    rw [List.map_replicate] at this
    exact this
  let τ : ℕ → S.endDiagrams w := fun a => ⟨_, hψ (.cross i i) 2 a rfl rfl⟩
  let y : ℕ → S.endDiagrams w := fun a => ⟨_, hψ (.dot i) 1 a rfl rfl⟩
  let t₀ : ℕ → S.endDiagrams w := fun a => ⟨_, hp.mate_mem (strandCrossing_mem (Q := Q) i m a)⟩
  let y₀ : ℕ → S.endDiagrams w := fun a => ⟨_, hp.mate_mem (strandDot_mem (Q := Q) i m a)⟩
  have hN₀ : NilHeckeRelations m (fun a => S.toEndRing lam w (t₀ a))
      (fun a => S.toEndRing lam w (y₀ a)) := hN.unop_map (hp.mateHom lam)
  have hτ : ∀ a, a + 1 < m →
      -S.toEndRing lam w (t₀ (m - 2 - a)) = S.toEndRing lam w (τ a) := fun a ha => by
    rw [← map_neg, toEndRing_eq_iff]
    refine ((downwardMap_onStrands h (show a + 2 ≤ m by omega) rfl rfl lam).trans
      (Congr.of_eq ?_)).symm
    show _ = -(presentation R deg Q).mate _ _ _ (strandCrossing k R deg i m (m - 2 - a))
    rw [QuiverHecke.rotationSign_cross_self, neg_one_smul, strandCrossing,
      if_pos (show m - 2 - a + 1 < m by omega), show m - 2 - (m - 2 - a) = a by omega]
    rfl
  have hy : ∀ a, a < m → S.toEndRing lam w (y₀ (m - 1 - a)) = S.toEndRing lam w (y a) :=
    fun a ha => by
      rw [toEndRing_eq_iff]
      refine ((downwardMap_onStrands h (show a + 1 ≤ m by omega) rfl rfl lam).trans
        (Congr.of_eq ?_)).symm
      show _ = (presentation R deg Q).mate _ _ _ (strandDot k R deg i m (m - 1 - a))
      rw [QuiverHecke.rotationSign_dot, one_smul, strandDot,
        if_pos (show m - 1 - a < m by omega), show m - 1 - (m - 1 - a) = a by omega]
      rfl
  have hN₁ : NilHeckeRelations m (fun a => S.toEndRing lam w (τ a))
      (fun a => S.toEndRing lam w (y a)) := hN₀.rotate.congr hτ hy
  have hw : longestWord (fun a => S.toEndRing lam w (τ a)) m =
      (-1 : ℤ) ^ m.choose 2 • longestWord (fun a => S.toEndRing lam w (t₀ a)) m :=
    (longestWord_congr fun p hp => (hτ p hp).symm).trans hN₀.longestWord_rotate
  have hc : (-1 : ℤ) ^ m.choose 2 * (-1 : ℤ) ^ m.choose 2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hv : longestWord (fun a => S.toEndRing lam w (t₀ a)) m =
      (-1 : ℤ) ^ m.choose 2 • longestWord (fun a => S.toEndRing lam w (τ a)) m := by
    rw [hw, smul_smul, hc, one_smul]
  let x₀ := fun a => (⟨_, strandDot_mem (Q := Q) i m a⟩ :
    S.endDiagrams (List.replicate m (pos i)))
  let z₀ := fun a => (⟨_, strandCrossing_mem (Q := Q) i m a⟩ :
    S.endDiagrams (List.replicate m (pos i)))
  let E : S.endDiagrams w := ⟨_, hp.mate_mem (longestWord z₀ m * staircase x₀ m).2⟩
  have hE : S.toEndRing lam w E = staircase (fun a => S.toEndRing lam w (y₀ a)) m *
      longestWord (fun a => S.toEndRing lam w (t₀ a)) m := by
    have e := hN.unop_map_longestWord_mul_staircase (hp.mateHom lam)
    rw [← map_longestWord (S.toEndRing _ _) z₀ m, ← map_staircase (S.toEndRing _ _) x₀ m,
      ← map_mul, hp.mateHom_toEndRing] at e
    exact e
  have hE' : (E : (quiver R deg).DiagramAlgebra k) = dividedIdempotent k R deg Q (neg i) m := by
    show (presentation R deg Q).mate _ _ _ _ = _
    rw [dividedIdempotent, MulMemClass.coe_mul, coe_longestWord, coe_staircase]
  let D : S.endDiagrams w := staircase y m * longestWord τ m
  have hD : S.toEndRing lam w D = staircase (fun a => S.toEndRing lam w (y a)) m *
      longestWord (fun a => S.toEndRing lam w (τ a)) m := by
    rw [map_mul, map_staircase, map_longestWord]
  have hD' : (D : (quiver R deg).DiagramAlgebra k) =
      (downwardMap Q h).onDiagrams lam (QuiverHecke.dividedIdempotent k degB i m) := by
    show (S.endDiagrams w).val.toRingHom (_ * _) = ψ (_ * _)
    rw [map_mul, map_mul, map_staircase, map_staircase, map_longestWord, map_longestWord]
    rfl
  constructor
  · rw [← hD', ← hE', ← MulMemClass.coe_mul]
    refine (toEndRing_eq_iff _).1 ?_
    rw [map_mul, hD, hE]
    exact NilHeckeRelations.staircase_longestWord_absorb hN₀ hc hv
  · rw [← hD', ← hE', ← MulMemClass.coe_mul]
    refine (toEndRing_eq_iff _).1 ?_
    rw [map_mul, hD, hE]
    exact NilHeckeRelations.staircase_longestWord_absorb hN₁ hc hw

variable {lam mu : X} {i : I} (hB : degB (.cross i i) = -degB (.dot i)) (t : Γ) (m : ℕ)

/-- The upward map sends divided powers to divided powers. -/
theorem k0Map_upwardMap_dividedSummand (hQ : ∀ i, Q i i = 0)
    (hw : lam + (quiver R deg).pathWeight (List.replicate m (pos i)) = mu) :
    (upwardMap Q h).k0Map (respects_upwardMap h) lam mu
        (K0.of (QuiverHecke.dividedSummand hQ i m hB t)) =
      K0.of (dividedSummand h.balanced hQ (pos i) m t hw) := by
  refine LetterMap.k0Map_of_pathSummand (respects_upwardMap h)
    (M := ⟨List.replicate m i, Subsingleton.elim _ _, t⟩)
    (a := QuiverHecke.dividedIdempotent k degB i m)
    (b := dividedIdempotent k R deg Q (pos i) m)
    (N := ⟨List.replicate m (pos i), hw, t⟩) ?_ ?_ _
    ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _
      ((QuiverHecke.isNilHeckeStrand hQ i).isIdempotent_staircaseLongest _ m))) _
    ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _
      (isIdempotent_dividedIdempotent h.balanced lam (pos i) m hQ))) ?_ ?_
  · simpa [LetterMap.Lands, upwardMap, List.map_replicate] using hw
  · exact ShiftedPath.ext' (List.map_replicate ..) rfl
  · rw [upwardMap_dividedIdempotent]
    exact isIdempotent_dividedIdempotentPos lam i m (hQ i)
  · rw [upwardMap_dividedIdempotent]
    exact isIdempotent_dividedIdempotentPos lam i m (hQ i)

/-- The downward map sends divided powers to divided powers. -/
theorem k0Map_downwardMap_dividedSummand (hQ : ∀ i, Q i i = 0)
    (hsymm : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)
    (hw : lam + (quiver R deg).pathWeight (List.replicate m (neg i)) = mu) :
    (downwardMap Q h).k0Map (respects_downwardMap h hsymm) lam mu
        (K0.of (QuiverHecke.dividedSummand hQ i m hB t)) =
      K0.of (dividedSummand h.balanced hQ (neg i) m t hw) := by
  refine LetterMap.k0Map_of_pathSummand (respects_downwardMap h hsymm)
    (M := ⟨List.replicate m i, Subsingleton.elim _ _, t⟩)
    (a := QuiverHecke.dividedIdempotent k degB i m)
    (b := dividedIdempotent k R deg Q (neg i) m)
    (N := ⟨List.replicate m (neg i), hw, t⟩) ?_ ?_ _
    ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _
      ((QuiverHecke.isNilHeckeStrand hQ i).isIdempotent_staircaseLongest _ m))) _
    ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _
      (isIdempotent_dividedIdempotent h.balanced lam (neg i) m hQ))) ?_ ?_
  · simpa [LetterMap.Lands, downwardMap, List.map_replicate] using hw
  · exact ShiftedPath.ext' (List.map_replicate ..) rfl
  · exact (downwardMap_dividedIdempotent h lam i m (hQ i)).1
  · exact (downwardMap_dividedIdempotent h lam i m (hQ i)).2

end TwoKacMoody

open TwoKacMoody TwoPresentation

variable {I : Type u} {X k : Type*} [AddCommGroup X] [CommRing k] {lam mu : X} (i : I) (r : ℕ)

section Plain

variable {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C X)
  (P : TwoKacMoodyParameters C k)

/-- Upward strands of a 2-Kac–Moody algebra send divided powers to divided powers. -/
theorem k0Map_upwardMap_quiverHeckeDividedPower
    (h : lam + R.seqWeight (List.replicate r (.pos i)) = mu) :
    (upwardMap P.Q (isStrandGrading_zero (R := R) (Γ := PUnit.{1}))).k0Map
        (respects_upwardMap _) lam mu (K0.of (quiverHeckeDividedPower P i r)) =
      K0.of (twoKacMoodyDividedPower R P (.pos i) r h) :=
  k0Map_upwardMap_dividedSummand _ _ 0 r P.Q_self h

/-- Downward strands of a 2-Kac–Moody algebra send divided powers to divided powers. -/
theorem k0Map_downwardMap_quiverHeckeDividedPower
    (h : lam + R.seqWeight (List.replicate r (.neg i)) = mu) :
    (downwardMap P.Q (isStrandGrading_zero (R := R) (Γ := PUnit.{1}))).k0Map
        (respects_downwardMap _ P.Q_swap) lam mu (K0.of (quiverHeckeDividedPower P i r)) =
      K0.of (twoKacMoodyDividedPower R P (.neg i) r h) :=
  k0Map_downwardMap_dividedSummand _ _ 0 r P.Q_self P.Q_swap h

end Plain

section Graded

variable [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} (R : RootDatum D X)
  (P : KLRParameters D k)

/-- Upward strands of a graded 2-Kac–Moody algebra send divided powers to divided powers. -/
theorem k0Map_upwardMap_gradedQuiverHeckeDividedPower
    (h : lam + R.seqWeight (List.replicate r (.pos i)) = mu) :
    (upwardMap P.Q (isStrandGrading_degree R)).k0Map (respects_upwardMap _) lam mu
        (K0.of (gradedQuiverHeckeDividedPower P i r)) =
      K0.of (gradedTwoKacMoodyDividedPower R P (.pos i) r h) :=
  k0Map_upwardMap_dividedSummand _ _ _ r P.Q_self _

/-- Downward strands of a graded 2-Kac–Moody algebra send divided powers to divided powers. -/
theorem k0Map_downwardMap_gradedQuiverHeckeDividedPower
    (h : lam + R.seqWeight (List.replicate r (.neg i)) = mu) :
    (downwardMap P.Q (isStrandGrading_degree R)).k0Map (respects_downwardMap _ P.Q_swap) lam mu
        (K0.of (gradedQuiverHeckeDividedPower P i r)) =
      K0.of (gradedTwoKacMoodyDividedPower R P (.neg i) r h) :=
  k0Map_downwardMap_dividedSummand _ _ _ r P.Q_self P.Q_swap _

end Graded

end Canon

end
