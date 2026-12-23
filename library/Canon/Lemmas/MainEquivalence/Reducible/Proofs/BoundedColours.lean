import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.LeviDatum.CentralWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviColours

/-!
# Colours of representations with bounded weights

Let `P` be a parabolic subgroup of an affine group `G` with Levi subgroup `M`, and `σ` a family of
`P`-local systems on a proper curve.  The products of the values of `σ` in representations of `G`
with bounded weights are built from those in simple representations of `M` with the same bounds, and
so are the colours.

## Main results

* `SatakeTheory.MainEquivalence.prop_values_of_levi`: products of values.
* `SatakeTheory.MainEquivalence.IsColour.prop_of_levi`: colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T BG BM : Prestack k} {κ : Type u} [Fintype κ] {H Λ A B : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  [Algebra.FiniteType k A] (hD : IsLeviDatum φ l π ι ρ ζ) (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) {V : κ → FDComod.{u, u} k H} {w : κ → ℤ} {v : κ → SheafClasses BG}
  (hv : ∀ i, IsRepresentationClass η (degreeZero (V i)) (v i))
  (hw : ∀ i, HasWeightsLE (ζ.comp (ι.comp π)) (w i) (V i).toComod)

include hD hηM hv hw

/-- **Values of representations of the group** are built from those of the Levi
subgroup, with the same bounds on the weights. -/
theorem prop_values_of_levi (f : κ → (T ⟶ D.stack)) (M : StableHomotopy (isStableCategory_qcoh T))
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒬.IsLocalizing.{u}]
    (h𝒬 : ∀ (U : κ → FDComod.{u, u} k B) (d : κ → ℤ) (c : κ → SheafClasses BM),
      (∀ i, Simple (U i) ∧ HasWeight ζ (d i) (U i) ∧
        IsRepresentationClass ηM (degreeZero (U i)) (c i) ∧ d i ≤ w i) →
      𝒬 ((tensorClass (∏ i, pullbackClass (f i ≫ D.toLevi) (c i))).obj M)) :
    𝒬 ((tensorClass (∏ i, pullbackClass (f i ≫ D.toWhole) (v i))).obj M) := by
  classical
  suffices hs : ∀ (s : Finset κ) (v : κ → SheafClasses D.stack),
      (∀ i ∈ s, ∃ V, IsRepresentationClass D.toStack (degreeZero V) (v i) ∧
        HasWeightsLE (ζ.comp ι) (w i) V.toComod) →
      (∀ i ∉ s, ∃ U d c, (Simple U ∧ HasWeight ζ d U ∧
        IsRepresentationClass ηM (degreeZero U) c ∧ d ≤ w i) ∧ pullbackClass D.toLevi c = v i) →
        𝒬 ((tensorClass (∏ j, pullbackClass (f j) (v j))).obj M) by
    have h := hs Finset.univ (fun i => pullbackClass D.toWhole (v i)) (fun i _ =>
      ⟨restrictRep π (V i), isRepresentationClass_restrictRep D.isInduced_toWhole (hv i),
        fun n hn x => (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans (hw i n hn x)⟩)
        fun i hi => absurd (Finset.mem_univ i) hi
    simpa only [pullbackClass_pullbackClass] using h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    choose U d c hU hc using fun i => hv i (Finset.notMem_empty i)
    simpa only [← hc, pullbackClass_pullbackClass] using h𝒬 U d c hU
  | insert i s hi ih =>
    intro v hv hv'
    obtain ⟨V, hV, hVw⟩ := hv i (Finset.mem_insert_self i s)
    obtain ⟨Φ, hΦ, -, hΦV⟩ := exists_exactValues f M v i D.isClassifyingStack
    let Q : ObjectProperty (Comod.{u, u, u} k A) := fun V => 𝒬 (Φ.obj V)
    have : Q.IsClosedUnderIsomorphisms := ⟨fun e hM => 𝒬.prop_of_iso (Φ.mapIso e) hM⟩
    have : Q.IsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ => by
      obtain ⟨δ, hδ⟩ := hΦ S hS
      exact 𝒬.ext_of_isTriangulatedClosed₂ _ hδ h₁ h₃⟩
    have : Q.ContainsZero := by
      have hz := isZero_zero (Comod.{u, u, u} k A)
      obtain ⟨δ, hδ⟩ := hΦ (.mk (𝟙 0) (𝟙 0) (hz.eq_of_src _ _))
        { exact := ShortComplex.exact_of_isZero_X₂ _ hz
          mono_f := inferInstanceAs (Mono (𝟙 _))
          epi_g := inferInstanceAs (Epi (𝟙 _)) }
      have h : Φ.map (𝟙 0) ≫ Φ.map (𝟙 0) = 0 := comp_distTriang_mor_zero₁₂ _ hδ
      rw [Φ.map_id, Category.id_comp] at h
      exact ⟨0, hz, 𝒬.prop_of_isZero ((IsZero.iff_id_eq_zero _).2 h)⟩
    have hQ : Q V.toComod := hD.prop_of_hasWeightsLE Q (fun U d hU hd hdw => by
      obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hηM
      obtain ⟨e⟩ := hΦV (restrictRep ρ U) _
        (isRepresentationClass_restrictRep D.isInduced_toLevi (hc (degreeZero U)))
      refine 𝒬.prop_of_iso e (ih _ (fun j hj => ?_) fun j hj => ?_)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hv j (Finset.mem_insert_of_mem hj)
      · by_cases hj' : j = i
        · subst hj'
          exact ⟨U, d, c (degreeZero U), ⟨hU, hd, hc _, hdw⟩, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hj']
          exact hv' j (by simp [hj, hj'])) hVw
    obtain ⟨e⟩ := hΦV V _ hV
    rw [Function.update_eq_self] at e
    exact 𝒬.prop_of_iso e.symm hQ

/-- **Colours of representations of the group** are built from those of the Levi
subgroup. -/
theorem IsColour.prop_of_levi [IsProper X.hom] {σ : prod T (schemeDeRham X) ⟶ D.stack}
    {N : qcohHo.obj (op (tuplesDeRham X κ))} {E : StableHomotopy (isStableCategory_qcoh T)}
    (h : IsColour (σ ≫ D.toWhole) v N E)
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒬.IsLocalizing.{u}]
    (h𝒬 : ∀ (U : κ → FDComod.{u, u} k B) (d : κ → ℤ) (c : κ → SheafClasses BM) (E' : _),
      (∀ i, Simple (U i) ∧ HasWeight ζ (d i) (U i) ∧
        IsRepresentationClass ηM (degreeZero (U i)) (c i) ∧ d i ≤ w i) →
      IsColour (σ ≫ D.toLevi) c N E' → 𝒬 E') : 𝒬 E := by
  obtain ⟨θ, hθ⟩ := h
  let G := StableHomotopy.map (isStableCategory_qcoh T) (isStableCategory_qcoh _)
    (underlyingPullback (prod.fst T (tuplesDeRham X κ)))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh T)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (prod.fst T (tuplesDeRham X κ)))
  have hG (M : _) : ∃ (N : _) (η : M ⟶ G.obj N), G.IsUniversalArrowTo η :=
    have ⟨E, η, h, _⟩ := (isUniversallyLeftAdjointable_prodFst_tuplesDeRham
      (S := T) X κ).exists_isKeptUniversal (isEquivalence_toAnimated k) M
    ⟨E, η, h⟩
  have := Functor.IsUniversalArrowTo.isRightAdjoint hG
  let adj := Adjunction.ofIsRightAdjoint G
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := ObjectProperty.isLocalizing_inverseImage 𝒬 G.leftAdjoint
  have h := prop_values_of_levi hD hηM D hv hw (fun i => prod.map (𝟙 T) (entryPoint X i) ≫ σ)
    ((sheafPullback (prod.snd T (tuplesDeRham X κ))).obj N) (𝒬.inverseImage G.leftAdjoint)
    fun U d c hU => by
      obtain ⟨E', hE'⟩ := exists_isColour (σ ≫ D.toLevi) c N
      obtain ⟨θ', hθ'⟩ := id hE'
      obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo (R := G) (Iso.refl _) hθ'
        (adj.isUniversalArrowTo_unit _)
      have h := 𝒬.prop_of_iso e (h𝒬 U d c E' hU hE')
      simp only [valuesClass, ← Category.assoc] at h
      exact h
  simp only [Category.assoc] at h
  obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo (R := G) (Iso.refl _) hθ
    (adj.isUniversalArrowTo_unit _)
  exact 𝒬.prop_of_iso e.symm h

end SatakeTheory.MainEquivalence
