import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.BothWideSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Cancellation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates

/-!
# The square of an antiparallel bigon contracts

For `n ≥ 2` the complex with one wide edge at both ends and, between them, two pairs of arcs and
two wide edges is homotopy equivalent to the two arcs of the strands pulled apart, in degree zero.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable (ρ : Bool) (n : ℕ)

/-- A map of copies from a matrix, as a map in `hmf_w`. -/
abbrev copiesMap {κ κ' : ℤ} {d d' : ℕ}
    (Φ : (Fin d → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Fin d' → MvPolynomial (Fin 4) ℚ))
    (h : HasShiftDegree (copiesDegree κ d) (copiesDegree κ' d') Φ) :
    (⟨⟨copies ρ n κ d⟩, copies_hasFiniteCohomology ρ n κ d⟩ :
        HMF n (boundaryPotential n (inward ρ))) ⟶
      ⟨⟨copies ρ n κ' d'⟩, copies_hasFiniteCohomology ρ n κ' d'⟩ :=
  HMF.mapOfHom _ _ ((arcs ρ n false).tupleHom 1 _ _ Φ h)

variable {ρ n}

section

variable {κ κ' κ'' : ℤ} {d d' d'' : ℕ}
  {Φ Φ' : (Fin d → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Fin d' → MvPolynomial (Fin 4) ℚ)}
  {Ψ : (Fin d' → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Fin d'' → MvPolynomial (Fin 4) ℚ)}

/-- Products of matrices go to composites. -/
lemma copiesMap_comp (hΦ : HasShiftDegree (copiesDegree κ d) (copiesDegree κ' d') Φ)
    (hΨ : HasShiftDegree (copiesDegree κ' d') (copiesDegree κ'' d'') Ψ) :
    copiesMap ρ n Φ hΦ ≫ copiesMap ρ n Ψ hΨ = copiesMap ρ n (Ψ ∘ₗ Φ) (hΦ.comp hΨ) := by
  exact (HMF.mapOfHom_comp _ _).symm.trans (congrArg _ (tupleHom_comp _ _ hΦ hΨ))

/-- Equal matrices give equal maps. -/
lemma copiesMap_congr (e : Φ = Φ')
    (h : HasShiftDegree (copiesDegree κ d) (copiesDegree κ' d') Φ) :
    copiesMap ρ n Φ h = copiesMap ρ n Φ' (e ▸ h) := by
  subst e
  rfl

/-- Sums of matrices go to sums. -/
lemma copiesMap_add (h : HasShiftDegree (copiesDegree κ d) (copiesDegree κ' d') Φ)
    (h' : HasShiftDegree (copiesDegree κ d) (copiesDegree κ' d') Φ') :
    copiesMap ρ n (Φ + Φ') (h.add h') = copiesMap ρ n Φ h + copiesMap ρ n Φ' h' := by
  rw [copiesMap, tupleHom_add _ _ h h']
  exact (HMF.mapOfHomAdd (hM := copies_hasFiniteCohomology ρ n κ d)
    (hN := copies_hasFiniteCohomology ρ n κ' d')).map_add _ _

/-- The identity matrix gives the identity. -/
lemma copiesMap_id : copiesMap ρ n (κ := κ) (κ' := κ) (d := d) LinearMap.id
    (hasShiftDegree_id _) = 𝟙 _ := by
  rw [copiesMap, tupleHom_id]
  exact ObjectProperty.hom_ext _ ((CategoryTheory.Quotient.functor _).map_id _)

/-- The zero matrix gives zero. -/
lemma copiesMap_zero : copiesMap ρ n (κ := κ) (κ' := κ') (d := d) (d' := d') 0
    (hasShiftDegree_zero _ _) = 0 := by
  rw [copiesMap, tupleHom_zero]
  exact (HMF.mapOfHomAdd (hM := copies_hasFiniteCohomology ρ n κ d)
    (hN := copies_hasFiniteCohomology ρ n κ' d')).map_zero

end

variable (ρ)

/-- The matrices by which multiplication by the step splits `d + 1` copies. -/
def stepSplitting (κ : ℤ) (d : ℕ) :
    TupleSplitting (Fin 4) (copiesDegree (κ + 2) d) (copiesDegree κ (d + 1)) (Fin.elim0 (α := ℤ))
      (copiesDegree κ 1) (stepMatrix ρ d) 0 :=
  linearSplitting (CurlData.smoothDivisor (d + 1)) (stepValue_degree ρ)
    (fun i => by simp [copiesDegree]) fun i => by simp [copiesDegree]

/-- Multiplication by the step is split injective, with cokernel the copy at the constants. -/
lemma exists_step_inverse (κ κ' : ℤ) (h : κ = κ' + 2) (d : ℕ) :
    ∃ (H : (⟨⟨copies ρ n κ' (d + 1)⟩, copies_hasFiniteCohomology ρ n κ' (d + 1)⟩ :
          HMF n (boundaryPotential n (inward ρ))) ⟶
          ⟨⟨copies ρ n κ d⟩, copies_hasFiniteCohomology ρ n κ d⟩)
      (ev : (⟨⟨copies ρ n κ' (d + 1)⟩, copies_hasFiniteCohomology ρ n κ' (d + 1)⟩ :
          HMF n (boundaryPotential n (inward ρ))) ⟶
          ⟨⟨copies ρ n κ' 1⟩, copies_hasFiniteCohomology ρ n κ' 1⟩),
      copiesMap ρ n (stepMatrix ρ d) (hasShiftDegree_stepMatrix ρ h d) ≫ H = 𝟙 _ ∧
      copiesMap ρ n (stepMatrix ρ d) (hasShiftDegree_stepMatrix ρ h d) ≫ ev = 0 ∧
      copiesMap ρ n (constantMatrix d) (hasShiftDegree_constantMatrix κ' d) ≫ ev = 𝟙 _ ∧
      copiesMap ρ n (constantMatrix d) (hasShiftDegree_constantMatrix κ' d) ≫ H = 0 ∧
      H ≫ copiesMap ρ n (stepMatrix ρ d) (hasShiftDegree_stepMatrix ρ h d) +
        ev ≫ copiesMap ρ n (constantMatrix d) (hasShiftDegree_constantMatrix κ' d) = 𝟙 _ := by
  subst h
  let S := stepSplitting ρ κ' d
  have hc : S.c = constantMatrix d := rfl
  have hdec : stepMatrix ρ d ∘ₗ S.r + constantMatrix d ∘ₗ S.l = LinearMap.id := by
    have h := S.decomposition
    rwa [show S.s = 0 from rfl, LinearMap.zero_comp, add_zero, hc] at h
  have hrc : S.r ∘ₗ constantMatrix d = 0 := LinearMap.ext fun x => by
    have h := congrArg (fun f => S.r (f (constantMatrix d x))) hdec
    have h₁ : ∀ y, S.r (stepMatrix ρ d y) = y := LinearMap.congr_fun S.r_comp
    have h₂ : S.l (constantMatrix d x) = x := LinearMap.congr_fun S.l_comp_c x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, h₁,
      h₂] at h
    show S.r (constantMatrix d x) = 0
    exact left_eq_add.1 h.symm |>.trans rfl
  refine ⟨copiesMap ρ n S.r S.r_degree, copiesMap ρ n S.l S.l_degree, ?_, ?_, ?_, ?_, ?_⟩
  · exact (copiesMap_comp _ _).trans ((copiesMap_congr S.r_comp _).trans copiesMap_id)
  · exact (copiesMap_comp _ _).trans ((copiesMap_congr S.l_comp _).trans copiesMap_zero)
  · exact (copiesMap_comp _ _).trans ((copiesMap_congr S.l_comp_c _).trans copiesMap_id)
  · exact (copiesMap_comp _ _).trans ((copiesMap_congr hrc _).trans copiesMap_zero)
  · rw [copiesMap_comp, copiesMap_comp, ← copiesMap_add, copiesMap_congr hdec, copiesMap_id]

/-- A map that is an isomorphism up to homotopy is one in `hmf_w`. -/
lemma isIso_mapOfHom {M N : MatrixFactorization n (boundaryPotential n (inward ρ))}
    (hM : M.HasFiniteCohomology) (hN : N.HasFiniteCohomology) (f : M ⟶ N)
    [hf : IsIso ((classFunctor ρ n).map f)] : IsIso (HMF.mapOfHom hM hN f) := by
  refine ⟨ObjectProperty.homMk (inv ((classFunctor ρ n).map f)), ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (IsIso.hom_inv_id ((classFunctor ρ n).map f))
  · exact ObjectProperty.hom_ext _ (IsIso.inv_hom_id ((classFunctor ρ n).map f))

/-- For `n = l + 2` the square of an antiparallel bigon contracts to the strands pulled apart. -/
theorem nonempty_homotopyEquiv_arcs {l : ℕ}
    {K L : CochainComplex (HMF (l + 2) (boundaryPotential (l + 2) (inward ρ))) ℤ}
    (hK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i ≠ 0 → IsZero (L.X i))
    (hs : ∀ s, (state ρ (l + 2) s).HasFiniteCohomology)
    (fXA : state ρ (l + 2) {0} ⟶ state ρ (l + 2) ∅)
    (hfXA : ∀ v, fXA.1 v = edge ρ (l + 2) ∅ 0 v)
    (fAY : state ρ (l + 2) ∅ ⟶ state ρ (l + 2) {1})
    (hfAY : ∀ v, fAY.1 v = edge ρ (l + 2) {1} 1 v)
    (fWY : state ρ (l + 2) Finset.univ ⟶ state ρ (l + 2) {1})
    (hfWY : ∀ v, fWY.1 v = edge ρ (l + 2) {1} 0 v)
    (eX : K.X (-1) ≅ ⟨⟨state ρ (l + 2) {0}⟩, hs _⟩)
    (eY : K.X 1 ≅ ⟨⟨state ρ (l + 2) {1}⟩, hs _⟩)
    (inA : (⟨⟨state ρ (l + 2) ∅⟩, hs _⟩ : HMF (l + 2) (boundaryPotential (l + 2) (inward ρ))) ⟶
      K.X 0)
    (prA : K.X 0 ⟶ ⟨⟨state ρ (l + 2) ∅⟩, hs _⟩)
    (inW : (⟨⟨state ρ (l + 2) Finset.univ⟩, hs _⟩ :
      HMF (l + 2) (boundaryPotential (l + 2) (inward ρ))) ⟶ K.X 0)
    (prW : K.X 0 ⟶ ⟨⟨state ρ (l + 2) Finset.univ⟩, hs _⟩)
    (hA : inA ≫ prA = 𝟙 _) (hW : inW ≫ prW = 𝟙 _) (hAW : inA ≫ prW = 0)
    (hWA : inW ≫ prA = 0) (htotal : prA ≫ inA + prW ≫ inW = 𝟙 _)
    (hXA : eX.inv ≫ K.d (-1) 0 ≫ prA = HMF.mapOfHom (hs _) (hs _) fXA)
    (hAY : inA ≫ K.d 0 1 ≫ eY.hom = HMF.mapOfHom (hs _) (hs _) fAY)
    (hWY : inW ≫ K.d 0 1 ≫ eY.hom = HMF.mapOfHom (hs _) (hs _) fWY)
    (hC : (arcs ρ (l + 2) true).HasFiniteCohomology)
    (eL : L.X 0 ≅ ⟨⟨arcs ρ (l + 2) true⟩, hC⟩) :
    Nonempty (HomotopyEquiv K L) := by
  have hc := fun κ d => copies_hasFiniteCohomology ρ (l + 1 + 1) κ d
  obtain ⟨pa₀, ps₀, pp₀, ha, hap, hps, hsum⟩ := exists_both_splitting (ρ := ρ) (l := l)
  obtain ⟨H₁, ev₁, hH₁, -, -, hcH₁, hdec₁⟩ :=
    exists_step_inverse ρ (n := l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) (-((l + 1 : ℕ) : ℤ)) (by ring)
      (l + 1)
  obtain ⟨H₂, ev₂, hH₂, hev₂, hcev₂, hcH₂, hdec₂⟩ :=
    exists_step_inverse ρ (n := l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) (-((l + 1 : ℕ) : ℤ)) (by ring) l
  let gA := HMF.mapOfHom (hc _ _) (hs ∅) (arcsHom ρ (l + 1) (l + 1 + 1))
  let gX := HMF.mapOfHom (hc _ _) (hs {0}) (leftHom ρ (l + 1) (l + 1))
  let gY := HMF.mapOfHom (hc _ _) (hs {1}) (rightHom ρ (l + 1) (l + 1))
  let gZ := HMF.mapOfHom (hc _ _) (hs Finset.univ) (bothHom ρ (l + 1) l)
  have : IsIso gA := @isIso_mapOfHom _ _ _ _ _ _ _ isIso_map_arcsHom
  have : IsIso gX := @isIso_mapOfHom _ _ _ _ _ _ _ isIso_map_leftHom
  have : IsIso gY := @isIso_mapOfHom _ _ _ _ _ _ _ isIso_map_rightHom
  let pa : (⟨⟨state ρ (l + 1 + 1) Finset.univ⟩, hs _⟩ :
      HMF (l + 1 + 1) (boundaryPotential (l + 1 + 1) (inward ρ))) ⟶
      ⟨⟨copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l⟩, hc _ _⟩ := ObjectProperty.homMk pa₀
  let pp : (⟨⟨state ρ (l + 1 + 1) Finset.univ⟩, hs _⟩ :
      HMF (l + 1 + 1) (boundaryPotential (l + 1 + 1) (inward ρ))) ⟶
      ⟨⟨arcs ρ (l + 1 + 1) true⟩, hC⟩ := ObjectProperty.homMk pp₀
  let ps : (⟨⟨arcs ρ (l + 1 + 1) true⟩, hC⟩ :
      HMF (l + 1 + 1) (boundaryPotential (l + 1 + 1) (inward ρ))) ⟶
      ⟨⟨state ρ (l + 1 + 1) Finset.univ⟩, hs _⟩ := ObjectProperty.homMk ps₀
  let step₁ := copiesMap ρ (l + 1 + 1) (stepMatrix ρ (l + 1))
    (hasShiftDegree_stepMatrix ρ (κ := 2 - ((l + 1 : ℕ) : ℤ)) (κ' := -((l + 1 : ℕ) : ℤ))
      (by ring) (l + 1))
  let step₂ := copiesMap ρ (l + 1 + 1) (stepMatrix ρ l)
    (hasShiftDegree_stepMatrix ρ (κ := 2 - ((l + 1 : ℕ) : ℤ)) (κ' := -((l + 1 : ℕ) : ℤ))
      (by ring) l)
  let const₁ := copiesMap ρ (l + 1 + 1) (constantMatrix (l + 1))
    (hasShiftDegree_constantMatrix (-((l + 1 : ℕ) : ℤ)) (l + 1))
  let const₂ := copiesMap ρ (l + 1 + 1) (constantMatrix l)
    (hasShiftDegree_constantMatrix (-((l + 1 : ℕ) : ℤ)) l)
  have kXA : gX ≫ HMF.mapOfHom (hs _) (hs _) fXA = step₁ ≫ gA :=
    ObjectProperty.hom_ext _ (((classFunctor ρ (l + 1 + 1)).map_comp _ _).symm.trans
      ((map_leftHom_comp (l + 1) fXA hfXA).trans ((classFunctor ρ (l + 1 + 1)).map_comp _ _)))
  have kAY : (const₁ ≫ gA) ≫ HMF.mapOfHom (hs _) (hs _) fAY = const₂ ≫ gY := by
    have h : const₁ ≫ gA = HMF.mapOfHom (hc _ _) (hs _) (arcsHom ρ (l + 1) 1) :=
      ObjectProperty.hom_ext _ (((classFunctor ρ (l + 1 + 1)).map_comp _ _).symm.trans
        (map_constantHom_arcsHom (l + 1)))
    rw [h]
    exact ObjectProperty.hom_ext _ (((classFunctor ρ (l + 1 + 1)).map_comp _ _).symm.trans
      ((map_arcsHom_comp l fAY hfAY).trans ((classFunctor ρ (l + 1 + 1)).map_comp _ _)))
  have kWY : gZ ≫ HMF.mapOfHom (hs _) (hs _) fWY = step₂ ≫ gY :=
    ObjectProperty.hom_ext _ (((classFunctor ρ (l + 1 + 1)).map_comp _ _).symm.trans
      ((map_bothHom_comp l fWY hfWY).trans ((classFunctor ρ (l + 1 + 1)).map_comp _ _)))
  have hd₁ : K.d (-1) 0 ≫ prA = eX.hom ≫ inv gX ≫ step₁ ≫ gA := by
    rw [← kXA, IsIso.inv_hom_id_assoc, ← hXA, Iso.hom_inv_id_assoc]
  have hdA : (const₁ ≫ gA) ≫ inA ≫ K.d 0 1 = const₂ ≫ gY ≫ eY.inv := by
    rw [← Category.assoc const₂, ← kAY, Category.assoc, ← hAY]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hdW : gZ ≫ inW ≫ K.d 0 1 = step₂ ≫ gY ≫ eY.inv := by
    rw [← Category.assoc step₂, ← kWY, Category.assoc, ← hWY]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Canon.ThreeTermComplex.nonempty_homotopyEquiv_of_square hK hL inA prA inW prW hA hW hAW
    hWA htotal (inv gA ≫ H₁ ≫ gX ≫ eX.inv) (const₁ ≫ gA) (inv gA ≫ ev₁) ?_ ?_ ?_
    gZ pa (eL.hom ≫ ps) (pp ≫ eL.inv) ?_ ?_ ?_
    (eY.hom ≫ inv gY ≫ ev₂) (eY.hom ≫ inv gY ≫ H₂) ?_ ?_ ?_ ?_ ?_
  · rw [hd₁]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc step₁ H₁, hH₁, Category.id_comp, IsIso.inv_hom_id_assoc, Iso.hom_inv_id]
  · simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc const₁, hcH₁, zero_comp]
  · rw [hd₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc H₁, ← Category.assoc ev₁, ← Preadditive.comp_add,
      ← Preadditive.add_comp, hdec₁, Category.id_comp, IsIso.inv_hom_id]
  · rw [← Category.assoc, show gZ ≫ pp = 0 from
      ObjectProperty.hom_ext _ hap, zero_comp]
  · rw [Category.assoc, show ps ≫ pp ≫ eL.inv =
      eL.inv from (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eL.inv)
        (ObjectProperty.hom_ext _ hps)).trans (Category.id_comp _)), Iso.hom_inv_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact ObjectProperty.hom_ext _ hsum
  · rw [hdA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    exact hcev₂
  · rw [hdA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    exact hcH₂
  · rw [hdW]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    exact hev₂
  · rw [hdW]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    exact hH₂
  · rw [hdA, hdW]
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← Category.assoc ev₂,
      ← Category.assoc H₂, ← Preadditive.add_comp, add_comm (ev₂ ≫ const₂), hdec₂,
      Category.id_comp, IsIso.inv_hom_id_assoc, Iso.hom_inv_id]

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
