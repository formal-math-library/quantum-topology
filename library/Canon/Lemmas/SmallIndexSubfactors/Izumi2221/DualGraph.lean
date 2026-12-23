import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DualGraph
import Canon.Lemmas.SmallIndexSubfactors.Foundations.InducedCombination
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.PrincipalGraph

/-!
# The graph 2221 as a dual principal graph

Inducing four even bimodules with the table of 2221 to bimodules over `M` and `N` gives simple
bimodules for the unit and the ends of the other long arms, and taking these three out of the
bimodule induced from the centre leaves a fourth one. Their numbers of maps after tensoring with
`M` are those of the paths of length two between the odd vertices, so 2221 is also the dual
principal graph.

## Main statements

* `SmallIndexSubfactors.Izumi2221.exists_four`: the four induced bimodules.
* `SmallIndexSubfactors.Izumi2221.isDualPrincipalGraph_izumi2221`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor

universe u

namespace SmallIndexSubfactors

namespace Izumi2221

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : Fin 4 → BimodCatB ℂ ↥N}

/-- The odd vertices: the middles of the long arms and the short arm. -/
def dualVertex : Fin 4 → OddVertex :=
  ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]

/-- The paths of length two between the odd vertices. -/
def dualTable (i j : Fin 4) : ℕ :=
  ∑ x, PointedGraph.izumi2221.adj (dualVertex i).1 x *
    PointedGraph.izumi2221.adj (dualVertex j).1 x

/-- The four bimodules as combinations of the four induced ones. -/
def inducedCoeff : Fin 4 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 1, -1, -1]]

/-- The four combinations are orthonormal. -/
theorem sum_inducedCoeff_evenPathTable : ∀ i j : Fin 4,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff j a' * (evenPathTable a a' : ℤ) =
      if i = j then 1 else 0 := by
  decide +kernel

/-- The four combinations after tensoring with `M` have the paths of length two of 2221. -/
theorem sum_inducedCoeff_stepTable : ∀ i j : Fin 4,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff j a' *
      ((∑ c, evenPathTable a c * evenPathTable c a' : ℕ) : ℤ) = (dualTable i j : ℤ) := by
  decide +kernel

/-- The four combinations after tensoring with `M` are sums of the four. -/
theorem sum_inducedCoeff_endTable : ∀ i : Fin 4,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff i a' *
      ((∑ c, evenPathTable a c * ∑ c', evenPathTable a' c' * evenPathTable c' c : ℕ) : ℤ) =
        ((∑ j, dualTable i j ^ 2 : ℕ) : ℤ) := by
  decide +kernel

omit [Fintype ι] in
/-- Morphisms between induced bimodules of the four. -/
theorem finrank_inductionTop_four (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 4) :
    finrank ℂ ((inductionTop N).obj (T a) ⟶ (inductionTop N).obj (T a')) = evenPathTable a a' := by
  rw [finrank_inductionTop_hom, ← hK'.finrank_tensorLeft (hT.prop a) (hT.prop a'), hT.left]

omit [Fintype ι] in
/-- Morphisms from an induced product with `M` into an induced bimodule. -/
theorem finrank_inductionTop_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 4) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶ (inductionTop N).obj (T a')) =
      ∑ c, evenPathTable a c * evenPathTable c a' := by
  rw [finrank_inductionTop_hom,
    (hT.right a).2 _ (hK'.prop_tensor hK'.prop_gen (hT.prop a'))]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← hK'.finrank_tensorLeft (hT.prop c) (hT.prop a'), hT.left]

omit [Fintype ι] in
/-- Morphisms between induced products with `M`. -/
theorem finrank_inductionTop_tensor_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 4) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶
        (inductionTop N).obj (T a' ⊗ inclusionBimodule N)) =
      ∑ c, evenPathTable a c * ∑ c', evenPathTable a' c' * evenPathTable c' c := by
  have hG := hK'.prop_gen
  have ha' : K' (T a' ⊗ inclusionBimodule N) := hK'.prop_tensor (hT.prop a') hG
  rw [finrank_inductionTop_hom, (hT.right a).2 _ (hK'.prop_tensor hG ha')]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← hK'.finrank_tensorLeft (hT.prop c) ha',
      hK'.finrank_comm (hK'.prop_tensor hG (hT.prop c)) ha', ← finrank_inductionTop_hom,
      finrank_inductionTop_tensor hK' hT]

omit [Fintype ι] in
/-- **The four induced bimodules.** -/
theorem exists_four (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    ∃ W : Fin 4 → ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ),
      (∀ i, IsInducedBimodule N (W i)) ∧ Nonempty (W 0 ≅ (inductionTop N).obj (T 0)) ∧
      (∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ W j) = dualTable i j) ∧
      ∀ (i : Fin 4) (X : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)),
        IsInducedBimodule N X → finrank ℂ (X ⟶ X) = 1 →
          finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ X) ≠ 0 → ∃ j, Nonempty (X ≅ W j) := by
  have hI := isInduction_inductionTop hTN
  have hs : (IsInducedBimodule N).IsSchurClass ℂ := hI.schur
  let J := fun a => (inductionTop N).obj (T a)
  let S := tensorInclusionTop N
  have hLJ : ∀ a, IsInducedBimodule N (J a) := fun a =>
    (hT.isEvenBimodule hK' a).isInducedBimodule
  have G1 : ∀ a a', finrank ℂ (J a ⟶ J a') = evenPathTable a a' :=
    finrank_inductionTop_four hK' hT
  have G2 : ∀ a a', finrank ℂ (S.obj (J a) ⟶ J a') = ∑ c, evenPathTable a c * evenPathTable c a' :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (T a)) (Iso.refl _)).trans
      (finrank_inductionTop_tensor hK' hT a a')
  have G3 : ∀ a a', finrank ℂ (S.obj (J a) ⟶ S.obj (J a')) =
      ∑ c, evenPathTable a c * ∑ c', evenPathTable a' c' * evenPathTable c' c :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (T a)) (tensorInclusionTopInductionIso N (T a'))).trans
      (finrank_inductionTop_tensor_tensor hK' hT a a')
  have hend : ∀ a : Fin 4, a ≠ 1 → finrank ℂ (J a ⟶ J a) = 1 := fun a ha => by
    rw [G1]; revert a; decide +kernel
  -- the three splittings of the bimodule induced from the centre
  obtain ⟨r₁, hr₁, ⟨e₁⟩⟩ := hs.exists_iso_biprod (hLJ 0) (hLJ 1) (hend 0 (by decide))
    (by rw [G1]; decide +kernel)
  have hr₁2 : finrank ℂ (J 2 ⟶ r₁) ≠ 0 ∧ finrank ℂ (J 3 ⟶ r₁) = 1 := by
    have h2 := hs.finrank_hom_biprod (hLJ 0) hr₁ (hLJ 2)
    have h3 := hs.finrank_hom_biprod (hLJ 0) hr₁ (hLJ 3)
    rw [← ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _) e₁, G1, G1,
      show evenPathTable 2 1 = 1 by decide +kernel,
      show evenPathTable 2 0 = 0 by decide +kernel] at h2
    rw [← ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _) e₁, G1, G1,
      show evenPathTable 3 1 = 1 by decide +kernel,
      show evenPathTable 3 0 = 0 by decide +kernel] at h3
    omega
  obtain ⟨r₂, hr₂, ⟨e₂⟩⟩ := hs.exists_iso_biprod (hLJ 2) hr₁ (hend 2 (by decide)) hr₁2.1
  obtain ⟨r₃, hr₃, ⟨e₃⟩⟩ := hs.exists_iso_biprod (hLJ 3) hr₂ (hend 3 (by decide)) (by
    have h3 := hs.finrank_hom_biprod (hLJ 2) hr₂ (hLJ 3)
    rw [← ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _) e₂, hr₁2.2, G1,
      show evenPathTable 3 2 = 0 by decide +kernel] at h3
    omega)
  let W := ![J 0, J 2, J 3, r₃]
  have hLW : ∀ i, IsInducedBimodule N (W i) := fun i =>
    match i with
    | 0 => hLJ 0
    | 1 => hLJ 2
    | 2 => hLJ 3
    | 3 => hr₃
  -- numbers that add up along the three splittings
  have hlin : ∀ φ : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) → ℕ,
      (∀ {P Q B}, IsInducedBimodule N P → IsInducedBimodule N Q → (B ≅ P ⊞ Q) →
        φ B = φ P + φ Q) →
      ∀ i, (φ (W i) : ℤ) = ∑ a, inducedCoeff i a * (φ (J a) : ℤ) := fun φ hφ i => by
    have q₁ := hφ (hLJ 0) hr₁ e₁
    have q₂ := hφ (hLJ 2) hr₂ e₂
    have q₃ := hφ (hLJ 3) hr₃ e₃
    fin_cases i <;> simp [Fin.sum_univ_succ, inducedCoeff, W]
    omega
  obtain ⟨t1, t2, t3⟩ := orth_gram_closed_of_combination hs S hI.prop_step hI.step_biprod hLJ hLW
    inducedCoeff hlin G1 G2 G3 sum_inducedCoeff_evenPathTable sum_inducedCoeff_stepTable
    sum_inducedCoeff_endTable
  exact ⟨W, hLW, ⟨Iso.refl _⟩, t1, t2, t3⟩

include hEN hEl hEr hb hbs

/-- **2221 as the dual principal graph of four even bimodules.** -/
theorem isDualPrincipalGraph_izumi2221
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsDualPrincipalGraph N PointedGraph.izumi2221 := by
  obtain ⟨W, hW, ⟨u₀⟩, horth, hgram, hclos⟩ := exists_four hTN hK' hT
  choose A hA hAiso using fun i => (hW i).exists_subBimodule_iso hTN (by rw [horth, if_pos rfl])
  have e : ∀ i, (A i).obj ≅ W i := fun i => (hAiso i).some.symm
  let v : Fin 4 ≃ OddVertex := Equiv.ofBijective dualVertex (by decide)
  have hv0 : v.symm ⟨1, by decide⟩ = 0 := (Equiv.symm_apply_eq v).2 rfl
  obtain ⟨i₀⟩ := hT.unit
  have g : ↥(A 0).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1 :=
    (e 0 ≪≫ u₀ ≪≫ (inductionTop N).mapIso i₀ ≪≫ inductionTopUnitIso N).toLinearEquiv
  refine isDualPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hTN hTT hZ
    PointedGraph.izumi2221 (fun w => w ∈ ({1, 3, 5, 7} : Finset (Fin 8)))
    (fun w => A (v.symm w)) (fun w => hA _) ?_ ⟨1, by decide⟩ (hv0 ▸ g) ?_ ?_
    izumi2221_bipartite_odd izumi2221_rigid_odd ?_
  · rintro w w' ⟨q⟩
    by_contra hne
    have h1 : finrank ℂ (W (v.symm w) ⟶ W (v.symm w')) =
        finrank ℂ (W (v.symm w) ⟶ W (v.symm w)) :=
      (Linear.homCongr ℂ (Iso.refl _)
        ((e _).symm ≪≫ q.symm.toModuleIso ≪≫ e _)).finrank_eq
    rw [horth, horth, if_pos rfl, if_neg fun h => hne (v.symm.injective h)] at h1
    exact zero_ne_one h1
  · rintro w R hR ⟨f, hf⟩
    have hLR := R.isInducedBimodule hTN
    have hR1 := R.finrank_end_obj_eq_one hR ((hTN R.1.natPred).2.2 R.2 hR)
    have hne : finrank ℂ ((tensorInclusionTop N).obj (W (v.symm w)) ⟶ R.obj) ≠ 0 := by
      intro h0
      have := (isSchurClass_isInducedBimodule hTN).finite (hW (v.symm w)).tensorInclusionTop hLR
      have : Subsingleton ((tensorInclusionTop N).obj (W (v.symm w)) ⟶ R.obj) :=
        Module.finrank_zero_iff.1 h0
      apply hf
      rw [← cancel_epi (bimodTensor.mapIso (e (v.symm w)) (Iso.refl _)).inv, comp_zero]
      exact Subsingleton.elim (α := (tensorInclusionTop N).obj (W (v.symm w)) ⟶ R.obj) _ _
    obtain ⟨j, ⟨q⟩⟩ := hclos (v.symm w) R.obj hLR hR1 hne
    exact ⟨v j, by rw [Equiv.symm_apply_apply]; exact ⟨(q ≪≫ (e j).symm).toLinearEquiv⟩⟩
  · intro w w'
    obtain ⟨i, rfl⟩ := v.surjective w
    obtain ⟨j, rfl⟩ := v.surjective w'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ((Linear.homCongr ℂ (bimodTensor.mapIso (e i) (Iso.refl _)) (e j)).finrank_eq).trans ?_
    exact hgram i j
  · have key : ∀ w : Fin 8, w ∉ ({1, 3, 5, 7} : Finset (Fin 8)) →
        PointedGraph.izumi2221.adj w 3 = 0 → PointedGraph.izumi2221.adj w 5 = 0 →
        PointedGraph.izumi2221.adj w 7 = 0 → w = 0 := by decide
    exact fun w hw hz => key w hw (hz ⟨3, by decide⟩ (by decide)) (hz ⟨5, by decide⟩ (by decide))
      (hz ⟨7, by decide⟩ (by decide))

end Izumi2221

end SmallIndexSubfactors
