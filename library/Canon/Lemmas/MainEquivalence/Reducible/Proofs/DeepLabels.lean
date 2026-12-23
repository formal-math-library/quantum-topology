import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.LowestValues
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.DeepCoweights.ProportionalWeights
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleParts
import Canon.Lemmas.MainEquivalence.HighestParts.ProductWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordConditions

/-!
# Room for words with a label that grows

A word whose label at the point `x` grows in the direction of a coweight takes the bundles of a deep
type to those of a later type: there is room for the other labels.

## Main results

* `SatakeTheory.MainEquivalence.eventually_isDeepWord_labels`: the room.
* `SatakeTheory.MainEquivalence.eventually_isDeepWord`: words times representations of the highest
  weights `n μ`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod Filter HopfAlgebra
  LanglandsStatement MainEquivalence MonoidalCategory SatakeTheory.Parabolic TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Words with a label that grows** in the direction of a coweight have room between the deep
types for this coweight. -/
theorem eventually_isDeepWord_labels {k Hd H I Y Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X}
    [CommRing Hd] [HopfAlgebra k Hd] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite I] {C : CellDatum k H I Λ Y}
    {b : C.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, C.FundamentalRep b i (n i)}
    {q : Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {j₀ : b.support}
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    (β : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀) {l : Module.Dual ℤ Λ →+ ℤ} {p s : ℤ}
    (hp : 0 < p) (hs : 0 < s)
    (hl : ∀ ν : Module.Dual ℤ Λ, p * ν ((V j₀).weight 0) = -(s * l ν))
    {a : LabelWord x (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)).FullSubcategory} {r : ℤ}
    {t : Fin a.length → ℤ} {w : ℕ}
    (ht : ∀ i, HasWeight (degreeCocharacter k Hd) (t i) (a.labels.2 i).obj)
    (h : r + ∑ i, t i = w * l μ) (hP : compactCrystals X _ a.crystal) (N : ℕ) {m : ℕ}
    {T : ℕ → (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)).FullSubcategory}
    (hT : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) ((m + n) * l μ + r) (T n).obj)
    (hT' : ∀ n ν, weightSpace Pd.torus ((levelValues _).obj (T n)) ν ≠ ⊥ →
      ∃ χ, weightSpace Pd.torus ((levelValues _).obj a.labels.1) χ ≠ ⊥ ∧
        ∀ i, (m + n) * μ ((V i).weight 0) + χ ((V i).weight 0) ≤ ν ((V i).weight 0)) :
    ∀ᶠ n in atTop, IsDeepWord Pd β (l μ) N (w + m + n)
      ({ a with labels := (T n, a.labels.2) } : LabelWord x _) := by
  classical
  have hB (U : FDComod.{u, u} k Hd) : ∃ B : b.support → ℤ, ∀ ν, weightSpace Pd.torus U ν ≠ ⊥ →
      ∀ i, -ν ((V i).weight 0) ≤ B i := by
    choose B hB using fun i : b.support ↦ ((finite_setOf_weightSpace_ne_bot Pd.torus U).image
      fun ν ↦ -ν ((V i).weight 0)).bddAbove
    exact ⟨B, fun ν hν i ↦ hB i ⟨ν, hν, rfl⟩⟩
  have hdeg {U : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory} {d : ℤ} (hU : HasWeight (degreeCocharacter k Hd) d U.obj) {ν}
      (hν : weightSpace Pd.torus ((levelValues _).obj U) ν ≠ ⊥) :
      -ν ((V j₀).weight 0) ≤ s * d / p := by
    have h₁ : l ν ≤ d := not_lt.1 fun h₁ ↦
      hν (hasWeightsLE_comp_iff.1 (hasWeightsLE_of_degree hU) ν h₁)
    refine (Int.le_ediv_iff_mul_le hp).2 ?_
    have := hl ν
    nlinarith
  obtain ⟨B, hB₁⟩ := hB ((levelValues _).obj a.labels.1)
  choose B' hB' using fun j ↦ hB ((levelValues _).obj (a.labels.2 j))
  obtain ⟨D, hD⟩ := (Set.finite_range fun i ↦
    β.room N i + B i + ∑ j, B' j i + w * μ ((V i).weight 0)).bddAbove
  obtain ⟨M, hM⟩ := eventually_atTop.1 (β.eventually_le_room D)
  filter_upwards [eventually_ge_atTop M] with n hn
  refine ⟨⟨_, t, hT n, ht, ?_⟩, ⟨fun i ↦ if i = j₀ then s * ((m + n) * l μ + r) / p else
    B i - (m + n) * μ ((V i).weight 0), fun j i ↦ if i = j₀ then s * t j / p else B' j i, fun i ↦
      hasWeightsLE_comp_iff.2 fun ν hν ↦ by_contra fun h ↦ hν.not_ge ?_, fun j i ↦
        hasWeightsLE_comp_iff.2 fun ν hν ↦ by_contra fun h ↦ hν.not_ge ?_, fun i ↦ ?_⟩, hP⟩
  · rw [add_assoc, h]
    push_cast
    ring
  · change -ν ((V i).weight 0) ≤ _
    dsimp only
    split_ifs with hi
    · exact hi ▸ hdeg (hT n) h
    · obtain ⟨χ, hχ, h₁⟩ := hT' n ν h
      have := h₁ i
      have := hB₁ χ hχ i
      linarith
  · change -ν ((V i).weight 0) ≤ _
    dsimp only
    split_ifs with hi
    · exact hi ▸ hdeg (ht j) h
    · exact hB' j ν h i
  · obtain rfl | hi := eq_or_ne i j₀
    · have h₁ : p * (s * ((m + n) * l μ + r) / p + ∑ j, s * t j / p) ≤
          p * -((w + m + n) * μ ((V i).weight 0)) := by
        have h₂ := hl μ
        calc _ = p * (s * ((m + n) * l μ + r) / p) + ∑ j, p * (s * t j / p) := by
              rw [mul_add, Finset.mul_sum]
          _ ≤ s * ((m + n) * l μ + r) + ∑ j, s * t j :=
            add_le_add (Int.mul_ediv_self_le hp.ne') (Finset.sum_le_sum fun j _ ↦
              Int.mul_ediv_self_le hp.ne')
          _ = s * ((m + n) * l μ + (r + ∑ j, t j)) := by rw [← Finset.mul_sum]; ring
          _ = _ := by rw [h]; linear_combination (w + m + n : ℤ) * h₂
      have h₃ := le_of_mul_le_mul_left h₁ hp
      simp only [if_true, β.type_self]
      push_cast
      change _ - N * μ _ + _ ≤ _ - (N + (w + m + n)) * μ _
      linarith
    · have h₁ := hM (N + (w + m + n)) (by omega) i hi
      have h₂ := hD ⟨i, rfl⟩
      simp only [if_neg hi, CellDatum.DeepTypes.type]
      push_cast
      change _ - N * μ _ + _ + _ ≤ _ - (N + (w + m + n)) * μ _ + _
      dsimp only at h₂
      linarith

/-- **There is room** for a word times representations of the highest weights `n μ`. -/
theorem eventually_isDeepWord {k H Hd Λ A B : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X}
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
    [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    (hGd : IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    -- the parabolic subgroup of the dual group
    [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {l : Module.Dual ℤ Λ →+ ℤ}
    {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum Pd.torus l π ι ρ ζ) {μ : Module.Dual ℤ Λ}
    (hμ : P.IsDominant μ.toAddMonoidHom) (hlr : Pd.toBorelTorus.radicalCoroots l = l)
    {α : Module.Dual ℤ Λ} (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0)) {d : Hd}
    (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
    -- deep types
    {I : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
    (hev : ∀ x l, C₀.P.toLinearMap x l = l x) {b : C₀.P.Base} {n : b.support → ℕ}
    {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} (R : RootDecomposition P.torus C₀.P)
    (hC₀ : C₀.torus = P.torus) {j₀ : b.support} (hj₀ : μ (C₀.P.root j₀) < 0)
    (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0) {q : Λ →+ ℤ}
    (β : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀)
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
    -- representations of highest weights `n μ`
    {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
    [Simple V₀.obj] (hV₁ : Pd.IsHighestWeight ((levelValues _).obj V₀) μ)
    (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)
    {W₀ : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory}
    (hW₀ : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj) [∀ n, Simple (W₀ n).obj]
    (hW₁ : ∀ n, Pd.IsHighestWeight ((levelValues _).obj (W₀ n)) (n • μ))
    -- the word
    {a : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory} {b₀ : ℤ} {c₀ : Fin a.length → ℤ} {w : ℕ}
    (ha : HasWeight (degreeCocharacter k Hd) b₀ a.labels.1.obj)
    (ha' : ∀ j, HasWeight (degreeCocharacter k Hd) (c₀ j) (a.labels.2 j).obj)
    (hw : b₀ + ∑ j, c₀ j = w * m) (hP : compactCrystals X _ a.crystal) (N : ℕ) : ∀ᶠ n in atTop,
    IsDeepWord Pd β m N (w + n) ((LabelWord.mul (W₀ n)).obj a) ∧
      IsDeepWord Pd β m N (w + n + 1)
        ((LabelWord.mul V₀).obj ((LabelWord.mul (W₀ n)).obj a)) := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain rfl := D₀.apply_eq_of_iso_characterObj hD hdμ hg hV₀ i₀
  have hl : Pd.IsDominant l := BorelTorus.isDominant_of_forall_simpleRoots hGd Pd.toBorelTorus
    fun β hβ ↦ by
      obtain rfl | h₁ := eq_or_ne β α
      · exact h₀.le
      · exact (h β hβ h₁).ge
  obtain ⟨p, s, hp, hs, hps⟩ := (V j₀).exists_mul_apply_weight_eq hG hGd hdual hμ hl hlr hlμ R hj₀
    hj₀'
  have key {U : FDComod.{u, u} k Hd} [Simple U] {n : ℕ} (hU : Pd.IsHighestWeight U (n • μ)) {ν}
      (hν : weightSpace Pd.torus U ν ≠ ⊥) (i) : n * μ ((V i).weight 0) ≤ ν ((V i).weight 0) := by
    have h₁ := (V i).apply_le_of_weightSpace_ne_bot hG hC₀ hev R hGd hdual (μ := n • μ)
      (fun j hj ↦ ?_) hU hν
    · simpa using h₁
    · obtain rfl | h₂ := eq_or_ne j j₀
      · simpa using mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hj₀.le
      · simp [hj₀' j hj h₂]
  have : Simple ((levelValues _).obj V₀) := simple_of_hasWeight (V := V₀.obj) hV₀
  have (n : ℕ) : Simple ((levelValues _).obj (W₀ n)) :=
    simple_of_hasWeight (V := (W₀ n).obj) (hW₀ n)
  have hadd {U V} {ν} := exists_add_eq_of_weightSpace_obj_tensor (φ := Pd.torus) (U := U) (V := V)
    (ν := ν) (levelValues ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus))
  refine (eventually_isDeepWord_labels β hp hs hps ha' hw hP N (m := 0)
    (T := fun n ↦ W₀ n ⊗ a.labels.1) (fun n ↦ ?_) fun n ν hν ↦ ?_).and
      ((eventually_isDeepWord_labels β hp hs hps ha' hw hP N (m := 1)
        (T := fun n ↦ V₀ ⊗ W₀ n ⊗ a.labels.1) (fun n ↦ ?_) fun n ν hν ↦ ?_).mono fun n hn ↦ ?_)
  · rw [Nat.cast_zero, zero_add]
    exact (hW₀ n).tensor ha
  · obtain ⟨ν', χ, h₁, h₂, rfl⟩ := hadd hν
    refine ⟨χ, h₂, fun i ↦ ?_⟩
    rw [Nat.cast_zero, zero_add]
    exact add_le_add_left (key (hW₁ n) h₁ i) _
  · rw [Nat.cast_one, add_mul, one_mul, add_assoc]
    exact hV₀.tensor ((hW₀ n).tensor ha)
  · obtain ⟨ν'', χ', h₁, h₂, rfl⟩ := hadd hν
    obtain ⟨ν', χ, h₃, h₄, rfl⟩ := hadd h₂
    refine ⟨χ, h₄, fun i ↦ ?_⟩
    have h₅ := key (n := 1) (by rwa [one_smul]) h₁ i
    have h₆ := key (hW₁ n) h₃ i
    simp only [LinearMap.add_apply]
    push_cast at h₅ ⊢
    linarith
  · rw [add_right_comm w]
    exact hn

end SatakeTheory.MainEquivalence

end
