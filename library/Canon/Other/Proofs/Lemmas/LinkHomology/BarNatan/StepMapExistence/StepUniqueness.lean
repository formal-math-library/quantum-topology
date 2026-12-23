import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Uniqueness
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleParts

/-!
# The formal maps of a step are unique up to homotopy

The entries of the formal map of a relabelling, a birth, a death, a saddle or of the inclusion of
a first or second Reidemeister move determine it. The retraction of a first or second move splits
that inclusion, so it is determined up to homotopy. A map of a third move is so determined once
the links of the move span the inclusion of, or projection onto, a retract.

## Main results

* `Canon.LinkHomology.eq_of_chainEntry_eq`;
* `Canon.LinkHomology.nonempty_homotopy_of_split`;
* `Canon.LinkHomology.nonempty_homotopy_of_rows`, `Canon.LinkHomology.nonempty_homotopy_of_columns`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory VirtualTangleDiagram

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- Chain maps with the same entries are equal. -/
theorem eq_of_chainEntry_eq
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    (h : ∀ r B B', chainEntry k hD hD' φ r B B' = chainEntry k hD hD' ψ r B B') : φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B' => h r B B'

/-- Two chain maps that split the inclusion of a retract of their source are homotopic. -/
theorem nonempty_homotopy_of_split (R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD))
    (hR : IsDegreeZero k hD hD' R.g)
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : ∀ r B B₁, ∑ A, R.g (layerState B) (layerState A) ≫ chainEntry k hD' hD φ r A B₁ =
      chainEntry k hD hD (𝟙 _) r B B₁)
    (hψ : ∀ r B B₁, ∑ A, R.g (layerState B) (layerState A) ≫ chainEntry k hD' hD ψ r A B₁ =
      chainEntry k hD hD (𝟙 _) r B B₁) : Nonempty (Homotopy φ ψ) := by
  refine nonempty_homotopy_of_comp_left R fun i r B₁ => ?_
  by_cases hi : (ofLinkDiagram D).stateDegree i = r
  · exact (hφ r ⟨i, hi⟩ B₁).trans (hψ r ⟨i, hi⟩ B₁).symm
  · refine Finset.sum_congr rfl fun A _ => ?_
    have h0 := hR i A.1 fun e => hi ((e.trans (add_zero _)).symm.trans A.2)
    exact ((congrArg (· ≫ _) h0).trans Limits.zero_comp).trans
      ((congrArg (· ≫ _) h0).trans Limits.zero_comp).symm

namespace ReidemeisterMove

variable {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}

/-- The entries of the inclusion of a first move determine it. -/
theorem IsFormalMoveMap.eq_of_one {M : ReidemeisterOneData D D'}
    (hφ : (one M).IsFormalMoveMap k hD hD' φ) (hψ : (one M).IsFormalMoveMap k hD hD' ψ) : φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

/-- The entries of the inclusion of a second move determine it. -/
theorem IsFormalMoveMap.eq_of_two {M : ReidemeisterTwoData D D'}
    (hφ : (two M).IsFormalMoveMap k hD hD' φ) (hψ : (two M).IsFormalMoveMap k hD hD' ψ) : φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

/-- The entries of the map back of a first move determine it. -/
theorem IsFormalInverseMoveMap.nonempty_homotopy_one {M : ReidemeisterOneData D D'}
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (one M).IsFormalInverseMoveMap k hD hD' φ)
    (hψ : (one M).IsFormalInverseMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) :=
  ⟨Homotopy.ofEq (eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm)⟩

/-- The entries of the map back of a second move determine it. -/
theorem IsFormalInverseMoveMap.nonempty_homotopy_two {M : ReidemeisterTwoData D D'}
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (two M).IsFormalInverseMoveMap k hD hD' φ)
    (hψ : (two M).IsFormalInverseMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) :=
  ⟨Homotopy.ofEq (eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm)⟩

end ReidemeisterMove

namespace MovieStep

/-- The entries of the map of a relabelling determine it. -/
theorem IsFormalStepMap.eq_of_relabel {M : D.Relabelling D'}
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    (hφ : (relabel M).IsFormalStepMap k hD hD' φ)
    (hψ : (relabel M).IsFormalStepMap k hD hD' ψ) : φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

/-- The entries of the map of a birth determine it. -/
theorem IsFormalStepMap.eq_of_birth {hD' : (ofLinkDiagram D.addCircle).IsPlanar}
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D.addCircle).bracket k hD'}
    (hφ : (birth D).IsFormalStepMap k hD hD' φ) (hψ : (birth D).IsFormalStepMap k hD hD' ψ) :
    φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

/-- The entries of the map of a death determine it. -/
theorem IsFormalStepMap.eq_of_death {hD' : (ofLinkDiagram D.addCircle).IsPlanar}
    {φ ψ : (ofLinkDiagram D.addCircle).bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (death D).IsFormalStepMap k hD' hD φ) (hψ : (death D).IsFormalStepMap k hD' hD ψ) :
    φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

/-- The entries of the map of a saddle determine it. -/
theorem IsFormalStepMap.eq_of_saddle {band : D.SaddleBand}
    {hD' : (ofLinkDiagram (D.saddle band)).IsPlanar}
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram (D.saddle band)).bracket k hD'}
    (hφ : (saddle D band).IsFormalStepMap k hD hD' φ)
    (hψ : (saddle D band).IsFormalStepMap k hD hD' ψ) : φ = ψ :=
  eq_of_chainEntry_eq fun r B B' => (hφ r B B').trans (hψ r B B').symm

end MovieStep

section Rows

variable {E : LinkDiagram} {hE : (ofLinkDiagram E).IsPlanar}
  {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}

/-- Chain maps that agree on the states of some rows are homotopic if the inclusion of a retract
of their source lies in the span of these rows. -/
theorem nonempty_homotopy_of_rows {X : Mat_ (UndottedCob k 0)} {d : X ⟶ X}
    (R : DeformationRetraction (edgeMatrix k hD) d) (P : Finset (Fin E.numCrossings) → Prop)
    [DecidablePred P] (L : ∀ B A, StateHom k hE hD B A)
    (hL : ∀ B A, P B → (ofLinkDiagram D).stateDegree A ≠ (ofLinkDiagram E).stateDegree B →
      L B A = 0)
    (hg : ∀ i, ∃ c : ∀ B, X.X i ⟶ (⟨stateSmoothing hE B⟩ : UndottedCob k 0),
      ∀ A, R.g i A = ∑ B with P B, c B ≫ L B A)
    (h : ∀ r (B : (ofLinkDiagram E).Layer r) B', P (layerState B) →
      ∑ A, L (layerState B) (layerState A) ≫ chainEntry k hD hD' φ r A B' =
        ∑ A, L (layerState B) (layerState A) ≫ chainEntry k hD hD' ψ r A B') :
    Nonempty (Homotopy φ ψ) := by
  refine nonempty_homotopy_of_comp_left R fun i r B' => ?_
  obtain ⟨c, hc⟩ := hg i
  have key : ∀ (χ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'),
      ∑ A : (ofLinkDiagram D).Layer r, R.g i A.1 ≫ χ.f r A B' =
        ∑ B with P B, ∑ A : (ofLinkDiagram D).Layer r,
          c B ≫ L B A.1 ≫ chainEntry k hD hD' χ r A B' :=
    fun χ => (Finset.sum_congr rfl fun A _ => (congrArg (· ≫ _) (hc A.1)).trans
      ((Preadditive.sum_comp _ _ _).trans
        (Finset.sum_congr rfl fun B _ => Category.assoc _ _ _))).trans Finset.sum_comm
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  refine Finset.sum_congr rfl fun B hB => ?_
  have hP := (Finset.mem_filter.1 hB).2
  by_cases hr : (ofLinkDiagram E).stateDegree B = r
  · refine (Preadditive.comp_sum _ _ _).symm.trans (Eq.trans ?_ (Preadditive.comp_sum _ _ _))
    exact congrArg (c B ≫ ·) (h r ⟨B, hr⟩ B' hP)
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [hL B A.1 hP fun e => hr (e.symm.trans A.2), Limits.zero_comp, Limits.zero_comp]

/-- Chain maps that agree on the states of some columns are homotopic if the projection onto a
retract of their target lies in the span of these columns. -/
theorem nonempty_homotopy_of_columns {X : Mat_ (UndottedCob k 0)} {d : X ⟶ X}
    (R : DeformationRetraction (edgeMatrix k hD') d) (P : Finset (Fin E.numCrossings) → Prop)
    [DecidablePred P] (L : ∀ A J, StateHom k hD' hE A J)
    (hL : ∀ A J, P J → (ofLinkDiagram D').stateDegree A ≠ (ofLinkDiagram E).stateDegree J →
      L A J = 0)
    (hf : ∀ i, ∃ c : ∀ J, (⟨stateSmoothing hE J⟩ : UndottedCob k 0) ⟶ X.X i,
      ∀ A, R.f A i = ∑ J with P J, L A J ≫ c J)
    (h : ∀ r B (J : (ofLinkDiagram E).Layer r), P (layerState J) →
      ∑ A, chainEntry k hD hD' φ r B A ≫ L (layerState A) (layerState J) =
        ∑ A, chainEntry k hD hD' ψ r B A ≫ L (layerState A) (layerState J)) :
    Nonempty (Homotopy φ ψ) := by
  refine nonempty_homotopy_of_comp_right R fun r B i => ?_
  obtain ⟨c, hc⟩ := hf i
  have key : ∀ (χ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'),
      ∑ A : (ofLinkDiagram D').Layer r, χ.f r B A ≫ R.f A.1 i =
        ∑ J with P J, ∑ A : (ofLinkDiagram D').Layer r,
          (chainEntry k hD hD' χ r B A ≫ L A.1 J) ≫ c J :=
    fun χ => (Finset.sum_congr rfl fun A _ => (congrArg (_ ≫ ·) (hc A.1)).trans
      ((Preadditive.comp_sum _ _ _).trans
        (Finset.sum_congr rfl fun J _ => (Category.assoc _ _ _).symm))).trans Finset.sum_comm
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hP := (Finset.mem_filter.1 hJ).2
  by_cases hr : (ofLinkDiagram E).stateDegree J = r
  · refine (Preadditive.sum_comp _ _ _).symm.trans (Eq.trans ?_ (Preadditive.sum_comp _ _ _))
    exact congrArg (· ≫ c J) (h r B ⟨J, hr⟩ hP)
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [hL A.1 J hP fun e => hr (e.symm.trans A.2), Limits.comp_zero, Limits.comp_zero]

namespace ReidemeisterThreeData

/-- The links of both inclusions of the common retract keep the number of `1`-smoothings. -/
theorem card_eq_of_link (M : ReidemeisterThreeData D D') {B : Finset (Fin D.numCrossings)}
    (hB : M.InSummand B) :
    (∀ A, M.leftLink B A ≠ none → A.card = B.card) ∧
      ∀ B', M.rightLink B B' ≠ none → B'.card = B.card := by
  have key : M.crossingC ∉ B → M.crossingA ∈ B ∧ M.crossingB ∉ B := fun h => hB.resolve_left h
  refine ⟨fun A h => ?_, fun B' h => ?_⟩
  · unfold leftLink at h
    split_ifs at h with h₁ h₂
    · exact congrArg Finset.card h₁
    · obtain ⟨ha, hb⟩ := key h₂.1
      rw [h₂.2, Finset.card_insert_of_notMem fun e => hb (Finset.mem_of_mem_erase e),
        Finset.card_erase_add_one ha]
    · exact absurd rfl h
  · have hs : (B.image M.samePlace).card = B.card :=
      Finset.card_image_of_injective _ M.samePlace_injective
    unfold rightLink at h
    simp only at h
    split_ifs at h with h₁ h₂ h₃ h₄
    · exact (congrArg Finset.card h₂).trans hs
    · exact absurd rfl h
    · obtain ⟨ha, hb⟩ := key h₁
      rw [h₃, Finset.card_insert_of_notMem fun e =>
          hb (M.samePlace_injective.mem_finset_image.1 (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one (M.samePlace_injective.mem_finset_image.2 ha), hs]
    · exact (congrArg Finset.card h₄).trans hs
    · exact absurd rfl h

theorem numNegative_eq_mirror (M : ReidemeisterThreeData D.mirror D'.mirror) :
    D'.numNegative = D.numNegative := by
  have h : ∀ E : LinkDiagram, E.mirror.numPositive = E.numNegative := fun E => by
    rw [LinkDiagram.numNegative, LinkDiagram.numPositive, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun (c : Fin E.numCrossings) _ => by
      show (if (!E.isPositive c) = true then 1 else 0) = _
      cases E.isPositive c <;> rfl
  rw [← h, ← h]
  exact M.numSigns_eq.1

end ReidemeisterThreeData

namespace ReidemeisterMove

open ReidemeisterThreeData

variable {X : Mat_ (UndottedCob k 0)} {d : X ⟶ X}

/-- The formal maps of a third move are homotopic. -/
theorem IsFormalMoveMap.nonempty_homotopy_three {M : ReidemeisterThreeData D D'}
    (hφ : (three M).IsFormalMoveMap k hD hD' φ) (hψ : (three M).IsFormalMoveMap k hD hD' ψ) :
    Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_retraction_pair k hD hD'
  refine nonempty_homotopy_of_rows R M.InSummand _ (fun B A hB hne => ?_)
    (fun z => (hZ z).imp fun _ h => h.1) fun r B B' hB => (hφ r B B' hB).trans (hψ r B B' hB).symm
  cases hl : M.leftLink B A with
  | none => rfl
  | some l =>
    exact absurd (congrArg (fun n : ℕ => (n : ℤ) - _)
      ((M.card_eq_of_link hB).1 A fun e => Option.some_ne_none l (hl.symm.trans e))) hne

/-- The formal inverses of a third move are homotopic. -/
theorem IsFormalInverseMoveMap.nonempty_homotopy_three {M : ReidemeisterThreeData D D'}
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (three M).IsFormalInverseMoveMap k hD hD' φ)
    (hψ : (three M).IsFormalInverseMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_retraction_pair k hD hD'
  refine nonempty_homotopy_of_rows R' M.InSummand _ (fun B A hB hne => ?_)
    (fun z => (hZ z).imp fun _ h => h.2) fun r B B₁ hB => (hφ r B B₁ hB).trans (hψ r B B₁ hB).symm
  cases hl : M.rightLink B A with
  | none => rfl
  | some l =>
    exact absurd (congrArg₂ (fun m n : ℕ => (m : ℤ) - n)
      ((M.card_eq_of_link hB).2 A fun e => Option.some_ne_none l (hl.symm.trans e))
      M.numSigns_eq.2) hne

open Classical in
/-- A formal map of the other third move is unique up to homotopy, if the columns of the
projection span that of a retract. -/
theorem IsFormalMoveMap.nonempty_homotopy_mirrorThree {M : ReidemeisterThreeData D.mirror D'.mirror}
    (R : DeformationRetraction (edgeMatrix k hD') d)
    (hf : ∀ i, ∃ c : ∀ J, (⟨stateSmoothing hD J⟩ : UndottedCob k 0) ⟶ X.X i,
      ∀ A, R.f A i = ∑ J with M.InSummand Jᶜ,
        mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ) ≫ c J)
    (hφ : (mirrorThree M).IsFormalMoveMap k hD hD' φ)
    (hψ : (mirrorThree M).IsFormalMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) := by
  refine nonempty_homotopy_of_columns (hE := hD) R (fun J => M.InSummand Jᶜ)
    (fun A J => mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ)) (fun A J hJ hne => ?_) hf
    fun r B J hJ => (hφ r B J hJ).trans (hψ r B J hJ).symm
  cases hl : M.rightLink Jᶜ Aᶜ with
  | none => simp [mirrorEntry, linkEntry]
  | some l =>
    have hc : Aᶜ.card = Jᶜ.card := (M.card_eq_of_link hJ).2 _ fun e =>
      Option.some_ne_none l (hl.symm.trans e)
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at hc
    have hn : D.numCrossings = D'.numCrossings := M.numCrossings_eq
    have h₁ := Finset.card_le_univ A
    have h₂ := Finset.card_le_univ J
    rw [Fintype.card_fin] at h₁ h₂
    refine absurd (congrArg₂ (fun m n : ℕ => (m : ℤ) - n) (?_ : A.card = J.card)
      M.numNegative_eq_mirror) hne
    change D'.numCrossings - A.card = D.numCrossings - J.card at hc
    change A.card ≤ D'.numCrossings at h₁
    omega

open Classical in
/-- A formal inverse of the other third move is unique up to homotopy in the same way. -/
theorem IsFormalInverseMoveMap.nonempty_homotopy_mirrorThree
    {M : ReidemeisterThreeData D.mirror D'.mirror}
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (R : DeformationRetraction (edgeMatrix k hD) d)
    (hf : ∀ i, ∃ c : ∀ J, (⟨stateSmoothing hD J⟩ : UndottedCob k 0) ⟶ X.X i,
      ∀ A, R.f A i = ∑ J with M.InSummand Jᶜ,
        mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ) ≫ c J)
    (hφ : (mirrorThree M).IsFormalInverseMoveMap k hD hD' φ)
    (hψ : (mirrorThree M).IsFormalInverseMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) := by
  refine nonempty_homotopy_of_columns (hE := hD) R (fun J => M.InSummand Jᶜ)
    (fun A J => mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ)) (fun A J hJ hne => ?_) hf
    fun r B J hJ => (hφ r B J hJ).trans (hψ r B J hJ).symm
  cases hl : M.leftLink Jᶜ Aᶜ with
  | none => simp [mirrorEntry, linkEntry]
  | some l =>
    have hc : Aᶜ.card = Jᶜ.card := (M.card_eq_of_link hJ).1 _ fun e =>
      Option.some_ne_none l (hl.symm.trans e)
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at hc
    have h₁ := Finset.card_le_univ A
    have h₂ := Finset.card_le_univ J
    rw [Fintype.card_fin] at h₁ h₂
    refine absurd (congrArg (fun n : ℕ => (n : ℤ) - _) (?_ : A.card = J.card)) hne
    change D.numCrossings - A.card = D.numCrossings - J.card at hc
    change A.card ≤ D.numCrossings at h₁
    omega

end ReidemeisterMove

end Rows

end Canon.LinkHomology
