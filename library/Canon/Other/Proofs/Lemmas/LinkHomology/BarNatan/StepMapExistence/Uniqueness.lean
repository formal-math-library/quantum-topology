import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices

/-!
# Chain maps that agree on a retract

Two chain maps of brackets that agree after the inclusion of a deformation retract of their
source, or before the projection onto one of their target, are homotopic: their difference is the
boundary of its product with the homotopy of the retraction, and only the part of degree `-1` of
that product matters.

## Main results

* `Canon.LinkHomology.nonempty_homotopy_of_comp_left`;
* `Canon.LinkHomology.nonempty_homotopy_of_comp_right`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory VirtualTangleDiagram

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- The differential of a bracket is the block of the matrix of all edges. -/
theorem bracket_d_eq_block (r : ℤ) :
    ((ofLinkDiagram D).bracket k hD).d r (r + 1) =
      Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D).stateDegree (edgeMatrix k hD) r
        (r + 1) :=
  Mat_.hom_ext _ _ fun B C => bracket_d k hD r B C

/-- A chain map is a matrix between all states that keeps the degree and commutes with the
edges. -/
theorem exists_matrix_of_hom
    (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD') :
    ∃ F : allStates k hD ⟶ allStates k hD', IsDegreeZero k hD hD' F ∧
      edgeMatrix k hD ≫ F = F ≫ edgeMatrix k hD' ∧
      ∀ r, φ.f r =
        Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree F r r := by
  classical
  let deg := (ofLinkDiagram D).stateDegree
  let deg' := (ofLinkDiagram D').stateDegree
  let e : ∀ B B', deg B = deg' B' → StateHom k hD hD' B B' := fun B B' h =>
    φ.f (deg' B') ⟨B, h⟩ ⟨B', rfl⟩
  let F : allStates k hD ⟶ allStates k hD' := fun B B' =>
    if h : deg B = deg' B' then e B B' h else 0
  have hF : IsDegreeZero k hD hD' F := fun B B' h =>
    dif_neg fun e => h (e.symm.trans (add_zero _).symm)
  have hf : ∀ r, φ.f r = Mat_.block deg deg' F r r := fun r => Mat_.hom_ext _ _ fun B B' => by
    obtain ⟨B, hB⟩ := B
    obtain ⟨B', hB'⟩ := B'
    subst hB'
    exact (dif_pos (c := deg B = deg' B') (t := e B B') (e := fun _ => (0 : StateHom k hD hD' B B'))
      hB).symm
  refine ⟨F, hF, ?_, hf⟩
  have hd := supportedIn_edgeMatrix (k := k) hD ((ofLinkDiagram D).numNegative : ℤ)
  have hd' := supportedIn_edgeMatrix (k := k) hD' ((ofLinkDiagram D').numNegative : ℤ)
  refine Mat_.hom_ext _ _ fun B C' => ?_
  by_cases hr : deg' C' = deg B + 1
  · let i : (ofLinkDiagram D).Layer (deg B) := ⟨B, rfl⟩
    let j : (ofLinkDiagram D').Layer (deg B + 1) := ⟨C', hr⟩
    have h : Mat_.block deg deg' F (deg B) (deg B) ≫
          Mat_.block deg' deg' (edgeMatrix k hD') (deg B) (deg B + 1) =
        Mat_.block deg deg (edgeMatrix k hD) (deg B) (deg B + 1) ≫
          Mat_.block deg deg' F (deg B + 1) (deg B + 1) :=
      (congrArg₂ (· ≫ ·) (hf _) (bracket_d_eq_block _)).symm.trans
        ((φ.comm _ _).trans (congrArg₂ (· ≫ ·) (bracket_d_eq_block _) (hf _)))
    have h₁ := Mat_.block_comp (M := allStates k hD) (N := allStates k hD') (K := allStates k hD')
      deg deg' deg' F (edgeMatrix k hD') (r := deg B) (t := deg B + 1) hF (add_zero _)
    have h₂ := Mat_.block_comp (M := allStates k hD) (N := allStates k hD) (K := allStates k hD')
      deg deg deg' (edgeMatrix k hD) F (r := deg B) (t := deg B + 1) hd rfl
    exact (congrFun (congrFun ((h₁.trans h).trans h₂.symm) i) j).symm
  · exact (Mat_.SupportedIn.comp hd hF (add_zero 1) B C' hr).trans
      (Mat_.SupportedIn.comp hF hd' (zero_add 1) B C' hr).symm

/-- Chain maps whose matrices differ by a boundary are homotopic. -/
theorem nonempty_homotopy_of_matrix
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    {F G H : allStates k hD ⟶ allStates k hD'}
    (hF : ∀ r, φ.f r =
      Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree F r r)
    (hG : ∀ r, ψ.f r =
      Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree G r r)
    (h : F = edgeMatrix k hD ≫ H + H ≫ edgeMatrix k hD' + G) :
    Nonempty (Homotopy φ ψ) := by
  classical
  let deg := (ofLinkDiagram D).stateDegree
  let deg' := (ofLinkDiagram D').stateDegree
  have hd := supportedIn_edgeMatrix (k := k) hD ((ofLinkDiagram D).numNegative : ℤ)
  have hd' := supportedIn_edgeMatrix (k := k) hD' ((ofLinkDiagram D').numNegative : ℤ)
  -- only the part of degree `-1` matters between states of one degree
  let K : allStates k hD ⟶ allStates k hD' := fun B B' =>
    if deg' B' = deg B + -1 then H B B' else 0
  have hK : Mat_.SupportedIn deg deg' (-1) K := fun B B' hB => if_neg hB
  have hpart : ∀ r,
      Mat_.block deg deg' (edgeMatrix k hD ≫ H + H ≫ edgeMatrix k hD' + G) r r =
        Mat_.block deg deg' (edgeMatrix k hD ≫ K + K ≫ edgeMatrix k hD' + G) r r := by
    intro r
    refine Mat_.hom_ext _ _ fun B B' => ?_
    have e : deg' B'.1 = deg B.1 := B'.2.trans B.2.symm
    show (edgeMatrix k hD ≫ H) B.1 B'.1 + (H ≫ edgeMatrix k hD') B.1 B'.1 + G B.1 B'.1 =
      (edgeMatrix k hD ≫ K) B.1 B'.1 + (K ≫ edgeMatrix k hD') B.1 B'.1 + G B.1 B'.1
    rw [Mat_.comp_apply, Mat_.comp_apply, Mat_.comp_apply, Mat_.comp_apply]
    refine congrArg (· + _) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun C _ => ?_)
      (Finset.sum_congr rfl fun A _ => ?_))
    · by_cases hC : deg C = deg B.1 + 1
      · rw [show K C B'.1 = H C B'.1 from if_pos (show deg' B'.1 = deg C + -1 by omega)]
      · rw [hd B.1 C hC, Limits.zero_comp, Limits.zero_comp]
    · by_cases hA : deg' A = deg B.1 + -1
      · rw [show K B.1 A = H B.1 A from if_pos hA]
      · rw [hd' A B'.1 (show deg' B'.1 ≠ deg' A + 1 by omega), Limits.comp_zero, Limits.comp_zero]
  let T : ∀ i j, ((ofLinkDiagram D).bracket k hD).X i ⟶ ((ofLinkDiagram D').bracket k hD').X j :=
    fun i j => Mat_.block (M := allStates k hD) (N := allStates k hD') deg deg' K i j
  refine ⟨⟨fun i j => if j + 1 = i then T i j else 0, fun i j hij => if_neg hij, fun r => ?_⟩⟩
  obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (r + 1) (r + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl)]
  refine Eq.trans ?_ (congrArg (· + _) (congrArg₂ (· + ·)
    (congrArg (_ ≫ ·) (if_pos rfl :
      (if r + 1 + 1 = r + 1 + 1 then T (r + 1 + 1) (r + 1) else 0) = _))
    (congrArg (· ≫ _) (if_pos rfl : (if r + 1 = r + 1 then T (r + 1) r else 0) = _)))).symm
  refine (hF _).trans ((congrArg (fun E => Mat_.block deg deg' E (r + 1) (r + 1)) h).trans
    ((hpart _).trans ?_))
  refine (show _ = Mat_.block deg deg' (edgeMatrix k hD ≫ K) (r + 1) (r + 1) +
      Mat_.block deg deg' (K ≫ edgeMatrix k hD') (r + 1) (r + 1) +
        Mat_.block deg deg' G (r + 1) (r + 1) from rfl).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    ((Mat_.block_comp deg deg deg' (edgeMatrix k hD) K hd rfl).trans
      (congrArg (· ≫ _) (bracket_d_eq_block _).symm))
    ((Mat_.block_comp deg deg' deg' K (edgeMatrix k hD') hK (show r + 1 + -1 = r by omega)).trans
      (congrArg (_ ≫ ·) (bracket_d_eq_block _).symm))) (hG _).symm

variable {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}

/-- Chain maps that agree after the inclusion of a retract of their source are homotopic. -/
theorem nonempty_homotopy_of_comp_left {X : Mat_ (UndottedCob k 0)} {d : X ⟶ X}
    (R : DeformationRetraction (edgeMatrix k hD) d)
    (h : ∀ i r B', ∑ A : (ofLinkDiagram D).Layer r, R.g i A.1 ≫ φ.f r A B' =
      ∑ A : (ofLinkDiagram D).Layer r, R.g i A.1 ≫ ψ.f r A B') :
    Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨F, hF, hcF, hfF⟩ := exists_matrix_of_hom φ
  obtain ⟨G, hG, hcG, hfG⟩ := exists_matrix_of_hom ψ
  have hgF : R.g ≫ F = R.g ≫ G := Mat_.hom_ext _ _ fun i B' => by
    have key : ∀ (E : allStates k hD ⟶ allStates k hD')
        (χ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'),
        IsDegreeZero k hD hD' E →
        (∀ r, χ.f r =
          Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree E r r) →
        (R.g ≫ E) i B' = ∑ A : (ofLinkDiagram D).Layer ((ofLinkDiagram D').stateDegree B'),
          R.g i A.1 ≫ χ.f _ A ⟨B', rfl⟩ := by
      intro E χ hE hχ
      simp only [hχ]
      refine (Mat_.comp_apply R.g E i B').trans ?_
      refine (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_).symm.trans
        (Finset.sum_subtype (Finset.univ.filter fun A => (ofLinkDiagram D).stateDegree A =
          (ofLinkDiagram D').stateDegree B') (fun _ => Finset.mem_filter_univ _)
          fun A => R.g i A ≫ E A B')
      rw [hE A B' fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (e.trans (add_zero _)).symm⟩), Limits.comp_zero]
    rw [key F φ hF hfF, key G ψ hG hfG]
    exact h i _ _
  refine nonempty_homotopy_of_matrix (H := R.h ≫ (F - G)) hfF hfG ?_
  have hc : edgeMatrix k hD ≫ (F - G) = (F - G) ≫ edgeMatrix k hD' := by
    rw [Preadditive.comp_sub, Preadditive.sub_comp, hcF, hcG]
  have hR := congrArg (· ≫ (F - G)) R.homotopy
  simp only [Preadditive.add_comp, Category.assoc, Category.id_comp, hc,
    Preadditive.comp_sub R.g, hgF, sub_self, Limits.comp_zero, zero_add] at hR
  rw [Category.assoc, hR, sub_add_cancel]

/-- Chain maps that agree before the projection onto a retract of their target are homotopic. -/
theorem nonempty_homotopy_of_comp_right {X : Mat_ (UndottedCob k 0)} {d : X ⟶ X}
    (R : DeformationRetraction (edgeMatrix k hD') d)
    (h : ∀ r B i, ∑ A : (ofLinkDiagram D').Layer r, φ.f r B A ≫ R.f A.1 i =
      ∑ A : (ofLinkDiagram D').Layer r, ψ.f r B A ≫ R.f A.1 i) :
    Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨F, hF, hcF, hfF⟩ := exists_matrix_of_hom φ
  obtain ⟨G, hG, hcG, hfG⟩ := exists_matrix_of_hom ψ
  have hfF' : F ≫ R.f = G ≫ R.f := Mat_.hom_ext _ _ fun B i => by
    have key : ∀ (E : allStates k hD ⟶ allStates k hD')
        (χ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'),
        IsDegreeZero k hD hD' E →
        (∀ r, χ.f r =
          Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree E r r) →
        (E ≫ R.f) B i = ∑ A : (ofLinkDiagram D').Layer ((ofLinkDiagram D).stateDegree B),
          χ.f _ ⟨B, rfl⟩ A ≫ R.f A.1 i := by
      intro E χ hE hχ
      simp only [hχ]
      refine (Mat_.comp_apply E R.f B i).trans ?_
      refine (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_).symm.trans
        (Finset.sum_subtype (Finset.univ.filter fun A => (ofLinkDiagram D').stateDegree A =
          (ofLinkDiagram D).stateDegree B) (fun _ => Finset.mem_filter_univ _)
          fun A => E B A ≫ R.f A i)
      rw [hE B A fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        e.trans (add_zero _)⟩), Limits.zero_comp]
    rw [key F φ hF hfF, key G ψ hG hfG]
    exact h _ _ i
  refine nonempty_homotopy_of_matrix (H := (F - G) ≫ R.h) hfF hfG ?_
  have hc : (F - G) ≫ edgeMatrix k hD' = edgeMatrix k hD ≫ (F - G) := by
    rw [Preadditive.comp_sub, Preadditive.sub_comp, hcF, hcG]
  have hR := congrArg ((F - G) ≫ ·) R.homotopy
  simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc, hc,
    Preadditive.sub_comp F G R.f, hfF', sub_self, Limits.zero_comp, zero_add] at hR
  rw [← Category.assoc, hR, sub_add_cancel]

end Canon.LinkHomology
