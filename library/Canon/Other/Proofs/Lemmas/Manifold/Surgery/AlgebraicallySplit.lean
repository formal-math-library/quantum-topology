import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Diagonal
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LinkingParity
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# Making a unimodular framed link algebraically split

A blow-up adds a split entry `±1` to the linking matrix and reversing a component changes the sign
of a coordinate. A transitive relation of framed links that contains these two moves and, for
each elementary transvection, some link with the congruent matrix therefore relates every framed
link with unimodular linking matrix to one with diagonal linking matrix, all entries `±1`.

## Main results

* `Canon.SpatialFramedLink.exists_isBlowUp_linkingMatrix`
* `Canon.SpatialFramedLink.exists_related_diagonal`
-/

noncomputable section

open Matrix
open scoped ContDiff

namespace Canon.SpatialFramedLink

/-- A framed link can be translated out of a ball. -/
theorem exists_isIsotopic_outside_ball (L : SpatialFramedLink) (R : ℝ) :
    ∃ (A : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin A.numComponents),
      L.IsIsotopicVia A e ∧ ∀ k t, R < ‖A.curve k t‖ := by
  obtain ⟨B, hB, -, -⟩ := (isIsotopic_refl L).exists_join
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (|R| + |B| + 1)
  refine ⟨L.moved one_ne_zero c, Equiv.refl _,
    ⟨CapMoves.translate c, fun _ => .id, fun i t => ?_, fun i => ?_⟩, fun k t => ?_⟩
  · show (CapMoves.translate c).toFun 1 (L.curve i t) = c + (1 : ℝ) • L.curve i t
    rw [CapMoves.translate_apply, one_smul, add_comm]
  · have h : (CapMoves.translate c).toFun 1 = fun p => p + c :=
      funext (CapMoves.translate_apply c)
    show AreFramingsHomotopic ((L.moved one_ne_zero c).curve i) _ (L.framing i)
    simp only [h, fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    exact ((L.moved one_ne_zero c).isFraming i).homotopic_refl
  · have h1 := norm_sub_le_norm_add c (L.curve k t)
    have h2 : ‖c‖ = |R| + |B| + 1 := by
      simp only [c, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    simp only [moved, one_smul]
    linarith [hB k t, le_abs_self R, le_abs_self B]

/-- Every framed link has a blow-up by either sign, whose linking matrix has the new entry split
off. -/
theorem exists_isBlowUp_linkingMatrix (L : SpatialFramedLink) (σ : ℤˣ) :
    ∃ (B : SpatialFramedLink) (e : Option (Fin L.numComponents) ≃ Fin B.numComponents),
      L.IsBlowUp B ∧
        (∀ i j, B.linkingMatrix (e (some i)) (e (some j)) = L.linkingMatrix i j) ∧
        (∀ i, B.linkingMatrix (e none) (e (some i)) = 0) ∧
        B.linkingMatrix (e none) (e none) = σ := by
  obtain ⟨A, f, hf, hout⟩ := L.exists_isIsotopic_outside_ball 2
  obtain ⟨U, hn, hc, hσ⟩ : ∃ U : SpatialFramedLink, U.numComponents = 1 ∧
      (∀ i, U.curve i = HopfPair.horizontalCircle) ∧ ∀ i, U.framingNumber i = σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨CircleFraming.plusUnknot, rfl, CircleFraming.curve_unlink_one,
        fun i => by rw [CircleFraming.framingNumber_plusUnknot]; rfl⟩
    · exact ⟨CircleFraming.twistedUnknot, rfl, CircleFraming.curve_unlink_one,
        fun i => by rw [CircleFraming.framingNumber_twistedUnknot]; rfl⟩
  have hnorm : ∀ i t, ‖U.curve i t‖ = 1 := fun i t => by
    rw [hc, HopfPair.horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [sq_abs]
  have hap : A.IsApart U := fun i j s t h => by
    have := hout i s
    rw [h, hnorm] at this
    norm_num at this
  let g : Option (Fin A.numComponents) ≃ Fin (A.join U hap).numComponents :=
    finSuccEquivLast.symm.trans (finCongr (congrArg (A.numComponents + ·) hn).symm)
  let u : Fin U.numComponents := ⟨0, by omega⟩
  have hg0 : g none = Fin.natAdd A.numComponents u := Fin.ext (by
    simp [g, u, finSuccEquivLast_symm_none]; rfl)
  have hgs : ∀ k, g (some k) = Fin.castAdd U.numComponents k := fun k => Fin.ext (by
    simp [g, finSuccEquivLast_symm_some]; rfl)
  have hkeep : ∀ k, (A.join U hap).curve (g (some k)) = A.curve k ∧
      (A.join U hap).framing (g (some k)) = A.framing k := fun k => by
    rw [hgs]; exact ⟨join_curve_left hap k, join_framing_left hap k⟩
  have hcirc : (A.join U hap).curve (g none) = U.curve u := by
    rw [hg0]; exact join_curve_right hap u
  have hself : (A.join U hap).linkingMatrix (g none) (g none) = σ := by
    rw [linkingMatrix_eq_of_curves (L := U) (i := u) (k := u) (by simp) hcirc hcirc
      (by rw [hg0]; exact join_framing_right hap u)]
    exact (dif_pos rfl).trans (hσ u)
  have hadd : A.IsUnitCircleAdded (A.join U hap) := by
    refine ⟨g, ?_, ?_, fun k => ⟨(hkeep k).1, (hkeep k).2, hout k⟩⟩
    · rw [hcirc, hc, SurgeryExamples.range_horizontalCircle]
      rfl
    · have : (A.join U hap).framingNumber (g none) = σ := (dif_pos rfl).symm.trans hself
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [.inl this, .inr this]
  refine ⟨A.join U hap, f.optionCongr.trans g, ⟨A, A.join U hap,
    ⟨fun _ => false, f, ?_⟩, hadd, isIsotopicUnoriented_refl _⟩, fun i j => ?_, fun i => ?_, ?_⟩
  · simp only [IsIsotopicVia, reverseComponents, Link.reverseComponents, Bool.false_eq_true,
      if_false]
    exact hf
  · refine (linkingMatrix_eq_of_curves (L := A) (i := f i) (k := f j) ?_ (hkeep _).1 (hkeep _).1
      (hkeep _).2).trans (hf.linkingMatrix_eq i j)
    simp [f.injective.eq_iff, g.injective.eq_iff]
  · have hne : g (some (f i)) ≠ g none := g.injective.ne (Option.some_ne_none _)
    rw [(A.join U hap).isSymm_linkingMatrix.apply]
    refine (dif_neg hne).trans (linkingNumber_eq_zero_of_ball _ (R := 2) ?_ fun t => ?_)
    · show ∀ t, 2 < ‖(A.join U hap).curve (g (some (f i))) t‖
      rw [(hkeep (f i)).1]; exact hout (f i)
    · show ‖(A.join U hap).curve (g none) t‖ ≤ 2
      rw [hcirc, hnorm]; norm_num
  · exact hself

variable {R : SpatialFramedLink → SpatialFramedLink → Prop}

/-- Blow-ups add any diagonal of signs. -/
theorem exists_related_fromBlocks (htrans : ∀ {A B C}, R A B → R B C → R A C)
    (hiso : ∀ {A B : SpatialFramedLink}, A.IsIsotopicUnoriented B → R A B)
    (hblow : ∀ {A B : SpatialFramedLink}, A.IsBlowUp B → R A B) (L : SpatialFramedLink) :
    ∀ (n : ℕ) (d : Fin n → ℤ), (∀ i, IsUnit (d i)) →
      ∃ (B : SpatialFramedLink) (f : Fin L.numComponents ⊕ Fin n ≃ Fin B.numComponents),
        R L B ∧ B.linkingMatrix.submatrix f f = fromBlocks L.linkingMatrix 0 0 (diagonal d) := by
  intro n
  induction n with
  | zero =>
    refine fun d _ => ⟨L, Equiv.sumEmpty _ _, hiso (isIsotopicUnoriented_refl L), ?_⟩
    ext (a | a) (b | b) <;> first | exact a.elim0 | exact b.elim0 | simp
  | succ n ih =>
    intro d hd
    obtain ⟨B, f, hB, hf⟩ := ih (fun i => d i.succ) fun i => hd _
    obtain ⟨C, g, hC, h₁, h₂, h₃⟩ := B.exists_isBlowUp_linkingMatrix (hd 0).unit
    refine ⟨C, ((Equiv.refl _).sumCongr ((finSuccEquiv n).trans
      (Equiv.optionEquivSumPUnit.{0} (Fin n)))).trans ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.optionEquivSumPUnit.{0} _).symm.trans (f.optionCongr.trans g))),
      htrans hB (hblow hC), ?_⟩
    have h₄ : ∀ a, C.linkingMatrix (g (some (f a))) (g none) = 0 := fun a =>
      (C.isSymm_linkingMatrix.apply _ _).trans (h₂ _)
    have hfa : ∀ a b, B.linkingMatrix (f a) (f b) =
        fromBlocks L.linkingMatrix 0 0 (diagonal fun i => d i.succ) a b :=
      fun a b => congrFun (congrFun hf a) b
    ext (a | a) (b | b)
    · simp [h₁, hfa]
    · induction b using Fin.cases <;> simp [h₁, h₄, hfa]
    · induction a using Fin.cases <;> simp [h₁, h₂, hfa]
    · induction a using Fin.cases <;> induction b using Fin.cases <;>
        simp [h₁, h₂, h₃, h₄, hfa, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
          Fin.succ_inj]

/-- Reversing one component changes the sign of that coordinate. -/
theorem exists_isIsotopicUnoriented_negCoordinate (L : SpatialFramedLink)
    (i : Fin L.numComponents) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      L.IsIsotopicUnoriented L' ∧ L'.linkingMatrix.submatrix e e =
        (negCoordinate i)ᵀ * L.linkingMatrix * negCoordinate i := by
  refine ⟨L.reverseComponents fun k => decide (k = i), Equiv.refl _,
    ⟨fun k => decide (k = i), isIsotopic_refl _⟩, ?_⟩
  ext a b
  rw [negCoordinate, diagonal_transpose, mul_diagonal, diagonal_mul]
  refine (L.linkingMatrix_reverseComponents _ a b).trans ?_
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [reversalSign, ha, hb]

/-- The transvection by `-1` is that by `1` between two changes of sign. -/
lemma negCoordinate_mul_transvection_mul {m : Type*} [Fintype m] [DecidableEq m] {i j : m}
    (h : i ≠ j) :
    negCoordinate j * transvection i j (1 : ℤ) * negCoordinate j = transvection i j (-1) := by
  ext a b
  rw [negCoordinate, mul_diagonal, diagonal_mul]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp [transvection, single, h]
  · rcases eq_or_ne a b with rfl | hne
    · have : ¬(i = a ∧ j = a) := fun e => h (e.1.trans e.2.symm)
      by_cases haj : a = j <;> simp [transvection, single, this, haj, h]
    · simp [transvection, single, hab, hne]

/-- The linking matrices, in a fixed numbering, of the framed links related to `L`. -/
private def Realises {m : Type} (R : SpatialFramedLink → SpatialFramedLink → Prop)
    (L : SpatialFramedLink) (X : Matrix m m ℤ) : Prop :=
  ∃ (B : SpatialFramedLink) (f : m ≃ Fin B.numComponents),
    R L B ∧ B.linkingMatrix.submatrix f f = X

/-- A move that changes the matrix of every link by a congruence carries over to any numbering. -/
private lemma Realises.congr {m : Type} [Fintype m] [DecidableEq m] {L : SpatialFramedLink}
    {X P : Matrix m m ℤ} (htrans : ∀ {A B C}, R A B → R B C → R A C) (hX : Realises R L X)
    (h : ∀ (B : SpatialFramedLink) (f : m ≃ Fin B.numComponents),
      ∃ (B' : SpatialFramedLink) (e : Fin B.numComponents ≃ Fin B'.numComponents),
        R B B' ∧ B'.linkingMatrix.submatrix e e =
          (P.submatrix f.symm f.symm)ᵀ * B.linkingMatrix * P.submatrix f.symm f.symm) :
    Realises R L (Pᵀ * X * P) := by
  obtain ⟨B, f, hB, rfl⟩ := hX
  obtain ⟨B', e, hB', he⟩ := h B f
  refine ⟨B', f.trans e, htrans hB hB', ?_⟩
  rw [show B'.linkingMatrix.submatrix (f.trans e) (f.trans e) =
    (B'.linkingMatrix.submatrix e e).submatrix f f from rfl, he]
  simp only [← submatrix_mul_equiv _ _ f f f, transpose_submatrix, submatrix_submatrix,
    Equiv.symm_comp_self, submatrix_id_id]

/-- If a transitive relation contains unoriented isotopy and blow-ups and realises the congruences
by the transvections `1 + E_ij`, it relates every framed link with unimodular linking matrix to
one with diagonal linking matrix, all entries `±1`. -/
theorem exists_related_diagonal (htrans : ∀ {A B C}, R A B → R B C → R A C)
    (hiso : ∀ {A B : SpatialFramedLink}, A.IsIsotopicUnoriented B → R A B)
    (hblow : ∀ {A B : SpatialFramedLink}, A.IsBlowUp B → R A B)
    (hslide : ∀ (L : SpatialFramedLink) (i j : Fin L.numComponents), i ≠ j →
      ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
        R L L' ∧ L'.linkingMatrix.submatrix e e =
          (transvection i j (1 : ℤ))ᵀ * L.linkingMatrix * transvection i j (1 : ℤ))
    (L : SpatialFramedLink) (hu : IsUnit L.linkingMatrix.det) :
    ∃ (L' : SpatialFramedLink) (g : Fin L'.numComponents → ℤ),
      R L L' ∧ (∀ i, IsUnit (g i)) ∧ L'.linkingMatrix = diagonal g := by
  obtain ⟨n, d, g, P, hd, hg, hP, hPg⟩ :=
    exists_stable_diagonal_of_unimodular L.isSymm_linkingMatrix hu
  obtain ⟨B, f, hB, hf⟩ := exists_related_fromBlocks @htrans @hiso @hblow L n d hd
  have sign : ∀ i X, Realises R L X →
      Realises (m := Fin L.numComponents ⊕ Fin n) R L
        ((negCoordinate i)ᵀ * X * negCoordinate i) :=
    fun i X hX => hX.congr @htrans fun B f => by
      obtain ⟨B', e, hB', he⟩ := B.exists_isIsotopicUnoriented_negCoordinate (f i)
      refine ⟨B', e, hiso hB', he.trans ?_⟩
      have : (negCoordinate i).submatrix f.symm f.symm = negCoordinate (f i) := by
        rw [negCoordinate, negCoordinate, submatrix_diagonal_equiv]
        congr 1
        ext a
        simp [Function.update_apply, f.symm_apply_eq]
      rw [this]
  have plus : ∀ i j, i ≠ j → ∀ X, Realises (m := Fin L.numComponents ⊕ Fin n) R L X →
      Realises R L ((transvection i j (1 : ℤ))ᵀ * X * transvection i j (1 : ℤ)) :=
    fun i j hij X hX => hX.congr @htrans fun B f => by
      obtain ⟨B', e, hB', he⟩ := hslide B (f i) (f j) (f.injective.ne hij)
      refine ⟨B', e, hB', he.trans ?_⟩
      have : (transvection i j (1 : ℤ)).submatrix f.symm f.symm =
          transvection (f i) (f j) (1 : ℤ) := by
        simp [transvection, submatrix_add, single, submatrix_one_equiv, ← Matrix.ext_iff,
          Equiv.eq_symm_apply]
      rw [this]
  have h := congruence_induction (p := Realises R L) (fun i j hij σ X hX => ?_) sign
    (A := fromBlocks L.linkingMatrix 0 0 (diagonal d)) ⟨B, f, hB, hf⟩ P hP
  · obtain ⟨L', q, hL', hq⟩ := hPg ▸ h
    refine ⟨L', g ∘ q.symm, hL', fun i => hg _, ?_⟩
    ext a b
    have := congrFun (congrFun hq (q.symm a)) (q.symm b)
    simpa [diagonal_apply, q.symm.injective.eq_iff] using this
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact plus i j hij X hX
    · rw [Units.val_neg, Units.val_one, ← negCoordinate_mul_transvection_mul hij]
      simpa [transpose_mul, Matrix.mul_assoc] using sign j _ (plus i j hij _ (sign j X hX))

end Canon.SpatialFramedLink

end
