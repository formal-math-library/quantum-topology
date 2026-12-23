import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Letters
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalClause
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.CompressedLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerMap

/-!
# Traces of compressed words at the formal parameter

Let a representation `Y` at the formal parameter be isomorphic to the formal deformation of a
module, so that the projections on two summands and given morphisms come from equivariant
operators, and let a braiding of `Y` come from the one that the exchanged twist conjugates to the
exchange after `exp (ℏt/2)`. Then a word in the letters at the tensor power of `Y` comes from its
classical series. So the trace of a compressed word on singular vectors is the series of the traces
of the coefficients of the classical series on the space of the letters.

## Main results

* `Canon.WeightRepresentation.trace_singularMap_compressedLetter`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower FormalQuantumGroup SerreAlgebra KZ

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]
  {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
  {G : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
  {Y : WeightRepresentation D.weightLattice q} (e : formalDeformation V τ hD hq ≅ Y)

variable (G) in
/-- The series acting on the classical power, as maps of the power of `Y`. -/
def seriesPower (n : ℕ) :
    PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)) →*
      Module.End (PowerSeries ℂ) (Y.tensorPower n).space :=
  ((LinearEquiv.conjAlgEquiv (PowerSeries ℂ) ((twistedPowerEquiv V τ hD hq G n).trans
    ((LinearEquiv.ofLinearMap (tensorPowerIso e n).hom.toLinearMap
      (tensorPowerIso e n).inv.toLinearMap
      (congrArg Hom.toLinearMap (tensorPowerIso e n).inv_hom_id)
      (congrArg Hom.toLinearMap (tensorPowerIso e n).hom_inv_id)) :
      ((formalDeformation V τ hD hq).tensorPower n).space ≃ₗ[PowerSeries ℂ]
        (Y.tensorPower n).space))).toAlgHom.toRingHom.comp
    (seriesEnd ℂ _).toRingHom).toMonoidHom

/-- A series gives a morphism if the isomorphism of powers carries its action to that morphism. -/
theorem seriesPower_eq {n : ℕ} {U : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    {f₀ : CategoryTheory.End ((formalDeformation V τ hD hq).tensorPower n)}
    {f : CategoryTheory.End (Y.tensorPower n)}
    (hf : tensorPowerHom e.hom n ≫ f = f₀ ≫ tensorPowerHom e.hom n)
    (hU : ∀ y, twistedPowerEquiv V τ hD hq G n (seriesEnd ℂ _ U y) =
      f₀.toLinearMap (twistedPowerEquiv V τ hD hq G n y)) :
    seriesPower τ hD hq G e n U = endHom (Y.tensorPower n) f := by
  refine LinearMap.ext fun z => ?_
  set P := tensorPowerIso e n
  obtain ⟨x, rfl⟩ : ∃ x, P.hom.toLinearMap x = z :=
    ⟨_, LinearMap.congr_fun (congrArg Hom.toLinearMap P.inv_hom_id) z⟩
  obtain ⟨y, rfl⟩ := (twistedPowerEquiv V τ hD hq G n).surjective x
  refine (congrArg (fun w => P.hom.toLinearMap (twistedPowerEquiv V τ hD hq G n
    (seriesEnd ℂ _ U ((twistedPowerEquiv V τ hD hq G n).symm w))))
    (LinearMap.congr_fun (congrArg Hom.toLinearMap P.hom_inv_id) _)).trans ?_
  rw [id_toLinearMap, LinearMap.id_apply, LinearEquiv.symm_apply_apply, hU]
  exact (congrArg (fun m => m.toLinearMap (twistedPowerEquiv V τ hD hq G n y)) hf).symm

/-- An exchange after the bracketed exchange becomes the braiding at those factors. -/
theorem seriesPower_exchange {n : ℕ}
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val) {c : Y.tensor Y ⟶ Y.tensor Y}
    {c₀ : (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq) ⟶
      (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq)}
    (hec : tensorHom e.hom e.hom ≫ c = c₀ ≫ tensorHom e.hom e.hom)
    (hc : c₀.toLinearMap ∘ₗ squareAction V G.val = squareAction V G.val ∘ₗ
      (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val)
    (i : Fin (n - 1)) :
    seriesPower τ hD hq G e n (PowerSeries.C (exchange V i) *
        seriesAction V n (bracketedExchange Φ E n i).val) =
      endHom (Y.tensorPower n) (pairSeq c n i) := by
  refine seriesPower_eq τ hD hq e (tensorPowerHom_comp_pairSeq hec n i) fun y => ?_
  rw [pairSeq, dif_pos (by omega)]
  exact twistedPowerEquiv_exchange τ hD hq hG hS hE hΦ c₀
    (eq_conj_seriesEnd_squareSeries (V := V) hS hc) i y

/-- An equivariant operator at a place becomes its morphism at that factor. -/
theorem seriesPower_place {n : ℕ} {f : Module.End ℂ V}
    (hf : ∀ x, Commute f (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x)) {g : Y ⟶ Y}
    (he : formalDeformationHom V τ hD hq f hf ≫ e.hom = e.hom ≫ g) (j : Fin n) :
    seriesPower τ hD hq G e n (PowerSeries.C (placeEnd V j f)) =
      endHom (Y.tensorPower n) (singleSeq g n j) := by
  refine seriesPower_eq τ hD hq e (tensorPowerHom_comp_singleSeq he.symm n j) fun y => ?_
  rw [seriesEnd_C, placeEnd_eq_map, singleSeq, dif_pos j.isLt]
  exact twistedPowerEquiv_place τ hD hq hf _ rfl j y


variable {U : Type} {γ : U → Module.End ℂ V} {N : ℕ}

/-- A word in the letters becomes the product of the letters of `Y`. -/
theorem seriesPower_wordSeries_flatMap
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val) {c : Y.tensor Y ⟶ Y.tensor Y}
    {c₀ : (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq) ⟶
      (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq)}
    (hec : tensorHom e.hom e.hom ≫ c = c₀ ≫ tensorHom e.hom e.hom)
    (hc : c₀.toLinearMap ∘ₗ squareAction V G.val = squareAction V G.val ∘ₗ
      (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val)
    (hγ : ∀ u x, Commute (γ u) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x)) {g : U → (Y ⟶ Y)}
    (heg : ∀ u, formalDeformationHom V τ hD hq (γ u) (hγ u) ≫ e.hom = e.hom ≫ g u)
    (w : List (TwistLetter N U)) :
    seriesPower τ hD hq G e (N + 1) (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord)) =
      endHom (Y.tensorPower (N + 1)) (w.map (ambientLetter c g N)).prod := by
  have hB := fun i : Fin (N + 1 - 1) =>
    seriesPower_exchange τ hD hq e hG hS hE hΦ hec hc (n := N + 1) i
  induction w with
  | nil => exact (map_one _).trans (map_one _).symm
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ← ih, List.flatMap_cons, wordSeries,
      List.map_append, List.prod_append, map_mul]
    refine congrArg (· * _) ?_
    cases a with
    | loop =>
      unfold letterWord
      split_ifs with h
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Sum.elim_inl, ambientLetter, TwistLetter.value]
        exact (map_mul _ _ _).trans
          ((congrArg₂ (· * ·) (hB ⟨0, h⟩) (hB ⟨0, h⟩)).trans (map_mul _ _ _).symm)
      · simp only [List.map_nil, List.prod_nil, map_one, ambientLetter, TwistLetter.value, pairSeq,
          dif_neg (show ¬ (0 + 1 < N + 1) by omega), mul_one]
    | pair i =>
      simp only [letterWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Sum.elim_inl, ambientLetter, TwistLetter.value]
      exact hB ⟨i + 1, by omega⟩
    | place j u =>
      simp only [letterWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Sum.elim_inr, ambientLetter, TwistLetter.value, letterPlace]
      exact seriesPower_place τ hD hq e (hγ u) (heg u) j.succ

variable {L Z : WeightRepresentation D.weightLattice q} {iL : L ⟶ Y} {iZ : Z ⟶ Y} {pL : Y ⟶ L}
  {pZ : Y ⟶ Z} {π₀ πZ : Module.End ℂ V}

/-- The operators at the places become the projection on the summand and the inclusion. -/
theorem seriesPower_placesMap
    (h₀ : ∀ x, Commute π₀ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (hZ : ∀ x, Commute πZ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (he₀ : formalDeformationHom V τ hD hq π₀ h₀ ≫ e.hom = e.hom ≫ pL ≫ iL)
    (heZ : formalDeformationHom V τ hD hq πZ hZ ≫ e.hom = e.hom ≫ pZ ≫ iZ) :
    seriesPower τ hD hq G e (N + 1) (PowerSeries.C (placesMap π₀ πZ N)) =
      endHom (Y.tensorPower (N + 1)) (prefixRet pL pZ N ≫ prefixIncl iL iZ N) := by
  have h : placesMap π₀ πZ N = (List.ofFn fun j : Fin (N + 1) =>
      placeEnd V j ((Fin.cons π₀ fun _ => πZ : Fin (N + 1) → Module.End ℂ V) j)).prod := by
    simp only [← colourAt_eq_placeEnd]
    have := prod_ofFn_colourAt (n := N + 1)
      (Fin.cons π₀ fun _ => πZ : Fin (N + 1) → Module.End ℂ V) 0
    simp only [zero_add] at this
    rw [this, placesMap]
    exact congrArg _ (funext fun a => by rw [dif_pos (by omega)]; simp)
  rw [prefixRet_comp_prefixIncl, h, map_list_prod, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  cases j using Fin.cases with
  | zero => exact seriesPower_place τ hD hq e h₀ he₀ 0
  | succ j => exact seriesPower_place τ hD hq e hZ heZ j.succ

variable {F : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}

/-- The trace of a compressed word on singular vectors is the series of the traces of the
coefficients of the series of the word on the space of the letters. -/
theorem trace_singularMap_compressedLetter
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hG : legUnit ![some 0, some 1, none] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] F) =
      legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 1, some 1] (legUnit ![some 1, some 0] F) * Φ)
    (hS : S * legUnit ![some 1, some 0] F =
      legUnit ![some 1, some 0] (legUnit ![some 1, some 0] F) * E)
    (hE : IsInvariantSeries E.val) (hΦ : IsInvariantSeries Φ.val)
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
      (D.lieAlgebra ℂ)) F))
    (hF : ∀ (i : I) m, Commute
      (leg (0 : Fin 2) (Classical.serreGen D ℂ (.H i)) + leg 1 (Classical.serreGen D ℂ (.H i)))
      (PowerSeries.coeff m F.val))
    (hτ : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
      UniversalEnvelopingAlgebra.ι ℂ (Classical.serreGen D ℂ (.E i)))
    {c : Y.tensor Y ⟶ Y.tensor Y} {cZ : Z.tensor Z ⟶ Z.tensor Z}
    {c₂ : L.tensor Z ⟶ L.tensor Z} {g : U → (Y ⟶ Y)} {gZ : U → (Z ⟶ Z)}
    (hL : iL ≫ pL = 𝟙 L) (hiZ : iZ ≫ pZ = 𝟙 Z)
    (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
    (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ) (hg : ∀ u, iZ ≫ g u = gZ u ≫ iZ)
    {c₀ : (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq) ⟶
      (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq)}
    (hec : tensorHom e.hom e.hom ≫ c = c₀ ≫ tensorHom e.hom e.hom)
    (hc : c₀.toLinearMap ∘ₗ squareAction V (legUnit ![some 1, some 0] F).val =
      squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
        (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
          (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val)
    (h₀ : ∀ x, Commute π₀ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (hZ : ∀ x, Commute πZ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (hγ : ∀ u x, Commute (γ u) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (hi₀ : IsIdempotentElem π₀) (hiπ : IsIdempotentElem πZ)
    (he₀ : formalDeformationHom V τ hD hq π₀ h₀ ≫ e.hom = e.hom ≫ pL ≫ iL)
    (heZ : formalDeformationHom V τ hD hq πZ hZ ≫ e.hom = e.hom ≫ pZ ≫ iZ)
    (heg : ∀ u, formalDeformationHom V τ hD hq (γ u) (hγ u) ≫ e.hom = e.hom ≫ g u)
    (w : List (TwistLetter N U)) (ν : I → ℤ)
    (hA : ∀ k, ∀ v ∈ letterSpace D π₀ πZ N ν,
      PowerSeries.coeff k (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord)) v ∈
        letterSpace D π₀ πZ N ν) :
    LinearMap.trace (PowerSeries ℂ) _
        (singularMap ((w.map (compressedLetter iL iZ pL pZ c cZ gZ N)).prod :
          CategoryTheory.End (L.tensor (Z.tensorPower N))) ν) =
      PowerSeries.mk fun k => LinearMap.trace ℂ (letterSpace D π₀ πZ N ν)
        ((PowerSeries.coeff k
          (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord))).restrict (hA k)) := by
  rw [trace_singularMap_compressed hL hiZ hcL hcZ hg]
  set p := prefixRet pL pZ N ≫ prefixIncl iL iZ N
  set W := (w.map (ambientLetter c g N)).prod
  set T := twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) (N + 1)
  set P := tensorPowerIso e (N + 1)
  set A := wordSeries (letterPlace γ) Φ E (w.flatMap letterWord) *
    PowerSeries.C (placesMap π₀ πZ N)
  have hAf : seriesPower τ hD hq (legUnit ![some 1, some 0] F) e (N + 1) A =
      endHom (Y.tensorPower (N + 1)) W * endHom (Y.tensorPower (N + 1)) p := by
    rw [map_mul, seriesPower_wordSeries_flatMap τ hD hq e hG hS hE hΦ hec hc hγ heg w,
      seriesPower_placesMap τ hD hq e h₀ hZ he₀ heZ]
  have hU : ∀ y, T (seriesEnd ℂ _ A y) = (P.hom ≫ (p ≫ W) ≫ P.inv).toLinearMap (T y) := by
    intro y
    have h := LinearMap.congr_fun hAf (P.hom.toLinearMap (T y))
    have e₁ : P.inv.toLinearMap (P.hom.toLinearMap (T y)) = T y :=
      LinearMap.congr_fun (congrArg Hom.toLinearMap P.hom_inv_id) _
    have e₂ : ∀ x, P.inv.toLinearMap (P.hom.toLinearMap x) = x := fun x =>
      LinearMap.congr_fun (congrArg Hom.toLinearMap P.hom_inv_id) x
    change P.hom.toLinearMap (T (seriesEnd ℂ _ A (T.symm
      (P.inv.toLinearMap (P.hom.toLinearMap (T y)))))) = _ at h
    rw [e₁, LinearEquiv.symm_apply_apply] at h
    exact (e₂ _).symm.trans (congrArg P.inv.toLinearMap h)
  have htr : LinearMap.trace (PowerSeries ℂ) _ (singularMap (P.hom ≫ (p ≫ W) ≫ P.inv) ν) =
      LinearMap.trace (PowerSeries ℂ) _ (singularMap (p ≫ W) ν) := by
    rw [singularMap_comp P.hom, LinearMap.trace_comp_comm', ← singularMap_comp, Category.assoc,
      P.inv_hom_id, Category.comp_id]
  rw [← htr, trace_singularMap_eq_mk_trace τ hD hq hs hF hτ _ hU]
  refine congrArg PowerSeries.mk (funext fun k => ?_)
  have hk : PowerSeries.coeff k A = PowerSeries.coeff k
      (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord)) * placesMap π₀ πZ N :=
    PowerSeries.coeff_mul_C _ _ _
  have hAP := coeff_mem_classicalSingular_of_intertwine τ hD hq hs hF hτ (μ := ν) _ hU k
  rw [hk] at hAP
  have hP : ∀ v ∈ classicalSingular D V (N + 1) ν,
      placesMap π₀ πZ N v ∈ classicalSingular D V (N + 1) ν := by
    intro v hv
    have hd : ∀ x, Commute (placesMap π₀ πZ N) (blockLie D V Finset.univ x) := fun x => by
      rw [blockLie_apply]
      refine Commute.sum_right _ _ _ fun a _ => ?_
      rw [placeLie_apply]
      refine map_commute_placeEnd ?_
      cases a using Fin.cases with
      | zero => simpa using h₀ x
      | succ a => simpa using hZ x
    refine mem_classicalSingular.2 ⟨fun i => ?_, fun i => ?_⟩
    · rw [← Module.End.mul_apply, ← (hd _).eq, Module.End.mul_apply,
        (mem_classicalSingular.1 hv).1 i, map_smul]
    · rw [← Module.End.mul_apply, ← (hd _).eq, Module.End.mul_apply,
        (mem_classicalSingular.1 hv).2 i, map_zero]
  refine Eq.trans ?_ (trace_restrict_letterSpace hi₀ hiπ (hA k) hP hAP)
  exact congrArg (LinearMap.trace ℂ _)
    (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hk v))

end Canon.WeightRepresentation

end
