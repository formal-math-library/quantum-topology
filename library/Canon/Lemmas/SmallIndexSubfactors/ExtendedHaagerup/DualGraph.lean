import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.PrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.Foundations.DualPrincipalGraphOfTable
import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.HaagerupRecognition
import Canon.Lemmas.Subfactor.TopInduction

/-!
# The second extended Haagerup graph as a dual principal graph

Inducing the eight even bimodules of the extended Haagerup subfactor to bimodules over `M` and `N`
and splitting off complements gives six simple bimodules. Their numbers of maps after tensoring
with `M` are those of the paths of length two between the odd vertices of the second extended
Haagerup graph, so this is the dual principal graph.

## Main statements

* `SmallIndexSubfactors.ExtendedHaagerup.exists_six`: the six induced bimodules.
* `SmallIndexSubfactors.ExtendedHaagerup.isDualPrincipalGraph_extendedHaagerupDual`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor

universe u

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : Fin 8 → BimodCatB ℂ ↥N}

/-- The odd vertices of the second graph. -/
def dualVertex : Fin 6 → DualOddVertex :=
  ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩,
    ⟨11, by decide⟩]

/-- The paths of length two between the odd vertices of the second graph. -/
def dualTable (i j : Fin 6) : ℕ :=
  ∑ x, PointedGraph.extendedHaagerupDual.adj (dualVertex i).1 x *
    PointedGraph.extendedHaagerupDual.adj (dualVertex j).1 x

/-- Morphisms between two induced bimodules, as a table. -/
def inducedTable (a a' : Fin 8) : ℕ :=
  evenTable (swap a) (swap a')

/-- The six bimodules as combinations of the eight induced ones: the first, three successive
complements along the long arm, and the two induced from the ends of the short arms. -/
def inducedCoeff : Fin 6 → Fin 8 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0, 0, 0],
    ![-1, 1, -1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 0]]

/-- The six combinations are orthonormal. -/
theorem sum_inducedCoeff_inducedTable : ∀ i j : Fin 6,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff j a' * (inducedTable a a' : ℤ) =
      if i = j then 1 else 0 := by
  decide +kernel

/-- The six combinations after tensoring with `M` have the paths of length two of the second
graph. -/
theorem sum_inducedCoeff_stepTable : ∀ i j : Fin 6,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff j a' *
      ((∑ c, evenTable a c * inducedTable c a' : ℕ) : ℤ) = (dualTable i j : ℤ) := by
  decide +kernel

/-- The six combinations after tensoring with `M` are sums of the six. -/
theorem sum_inducedCoeff_endTable : ∀ i : Fin 6,
    ∑ a, ∑ a', inducedCoeff i a * inducedCoeff i a' *
      ((∑ c, evenTable a c * ∑ c', evenTable a' c' * inducedTable c' c : ℕ) : ℤ) =
        ((∑ j, dualTable i j ^ 2 : ℕ) : ℤ) := by
  decide +kernel

omit [Fintype ι] in
/-- Morphisms between induced bimodules of the eight. -/
theorem finrank_inductionTop_eight (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 8) :
    finrank ℂ ((inductionTop N).obj (T a) ⟶ (inductionTop N).obj (T a')) = inducedTable a a' := by
  rw [finrank_inductionTop_hom, ← hK'.finrank_tensorLeft (hT.prop a) (hT.prop a'), hT.left]
  rfl

omit [Fintype ι] in
/-- Morphisms from an induced product with `M` into an induced bimodule. -/
theorem finrank_inductionTop_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 8) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶ (inductionTop N).obj (T a')) =
      ∑ c, evenTable a c * inducedTable c a' := by
  rw [finrank_inductionTop_hom,
    (hT.right a).2 _ (hK'.prop_tensor hK'.prop_gen (hT.prop a'))]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← hK'.finrank_tensorLeft (hT.prop c) (hT.prop a'), hT.left]; rfl

omit [Fintype ι] in
/-- Morphisms between induced products with `M`. -/
theorem finrank_inductionTop_tensor_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 8) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶
        (inductionTop N).obj (T a' ⊗ inclusionBimodule N)) =
      ∑ c, evenTable a c * ∑ c', evenTable a' c' * inducedTable c' c := by
  have hG := hK'.prop_gen
  have ha' : K' (T a' ⊗ inclusionBimodule N) := hK'.prop_tensor (hT.prop a') hG
  rw [finrank_inductionTop_hom, (hT.right a).2 _ (hK'.prop_tensor hG ha')]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← hK'.finrank_tensorLeft (hT.prop c) ha',
      hK'.finrank_comm (hK'.prop_tensor hG (hT.prop c)) ha', ← finrank_inductionTop_hom,
      finrank_inductionTop_tensor hK' hT]

omit [Fintype ι] in
/-- **The six induced bimodules.** -/
theorem exists_six (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    ∃ W : Fin 6 → ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ),
      (∀ i, IsInducedBimodule N (W i)) ∧ Nonempty (W 0 ≅ (inductionTop N).obj (T 0)) ∧
      (∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ W j) = dualTable i j) ∧
      ∀ (i : Fin 6) (X : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)),
        IsInducedBimodule N X → finrank ℂ (X ⟶ X) = 1 →
          finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ X) ≠ 0 → ∃ j, Nonempty (X ≅ W j) := by
  have hI := isInduction_inductionTop hTN
  have hs : (IsInducedBimodule N).IsSchurClass ℂ := hI.schur
  let J := fun a => (inductionTop N).obj (T a)
  let S := tensorInclusionTop N
  have hLJ : ∀ a, IsInducedBimodule N (J a) := fun a =>
    (hT.isEvenBimodule hK' a).isInducedBimodule
  have G1 : ∀ a a', finrank ℂ (J a ⟶ J a') = inducedTable a a' :=
    finrank_inductionTop_eight hK' hT
  have G2 : ∀ a a', finrank ℂ (S.obj (J a) ⟶ J a') = ∑ c, evenTable a c * inducedTable c a' :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (T a)) (Iso.refl _)).trans
      (finrank_inductionTop_tensor hK' hT a a')
  have G3 : ∀ a a', finrank ℂ (S.obj (J a) ⟶ S.obj (J a')) =
      ∑ c, evenTable a c * ∑ c', evenTable a' c' * inducedTable c' c :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (T a)) (tensorInclusionTopInductionIso N (T a'))).trans
      (finrank_inductionTop_tensor_tensor hK' hT a a')
  -- the four counts are additive
  have add₁ : ∀ {P Q B : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)},
      IsInducedBimodule N P → IsInducedBimodule N Q → (B ≅ P ⊞ Q) → ∀ X, IsInducedBimodule N X →
      finrank ℂ (B ⟶ X) = finrank ℂ (P ⟶ X) + finrank ℂ (Q ⟶ X) := fun hP hQ e X hX => by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) e (Iso.refl X),
      hs.finrank_biprod_hom hP hQ hX]
  have add₂ : ∀ {P Q B : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)},
      IsInducedBimodule N P → IsInducedBimodule N Q → (B ≅ P ⊞ Q) → ∀ X, IsInducedBimodule N X →
      finrank ℂ (X ⟶ B) = finrank ℂ (X ⟶ P) + finrank ℂ (X ⟶ Q) := fun hP hQ e X hX => by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl X) e,
      hs.finrank_hom_biprod hP hQ hX]
  have add₃ : ∀ {P Q B : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)},
      IsInducedBimodule N P → IsInducedBimodule N Q → (B ≅ P ⊞ Q) → ∀ X, IsInducedBimodule N X →
      finrank ℂ (S.obj B ⟶ X) = finrank ℂ (S.obj P ⟶ X) + finrank ℂ (S.obj Q ⟶ X) :=
    fun {P Q B} hP hQ e X hX => by
      obtain ⟨e'⟩ := hI.step_biprod P Q
      exact add₁ (hI.prop_step hP) (hI.prop_step hQ) (S.mapIso e ≪≫ e') X hX
  have add₄ : ∀ {P Q B : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)},
      IsInducedBimodule N P → IsInducedBimodule N Q → (B ≅ P ⊞ Q) → ∀ X, IsInducedBimodule N X →
      finrank ℂ (X ⟶ S.obj B) = finrank ℂ (X ⟶ S.obj P) + finrank ℂ (X ⟶ S.obj Q) :=
    fun {P Q B} hP hQ e X hX => by
      obtain ⟨e'⟩ := hI.step_biprod P Q
      exact add₂ (hI.prop_step hP) (hI.prop_step hQ) (S.mapIso e ≪≫ e') X hX
  -- the complements along the long arm
  have h00 : inducedTable 0 0 = 1 := by decide +kernel
  have h01 : inducedTable 0 1 = 1 := by decide +kernel
  have h02 : inducedTable 0 2 = 0 := by decide +kernel
  have h03 : inducedTable 0 3 = 0 := by decide +kernel
  have h11 : inducedTable 1 1 = 2 := by decide +kernel
  have h12 : inducedTable 1 2 = 1 := by decide +kernel
  have h13 : inducedTable 1 3 = 0 := by decide +kernel
  have h22 : inducedTable 2 2 = 2 := by decide +kernel
  have h23 : inducedTable 2 3 = 1 := by decide +kernel
  obtain ⟨c₃, hc₃, ⟨e₁⟩⟩ := hs.exists_iso_biprod (hLJ 0) (hLJ 1) ((G1 0 0).trans h00)
    (by rw [G1, h01]; exact one_ne_zero)
  have h₃ : finrank ℂ (c₃ ⟶ c₃) = 1 ∧ finrank ℂ (c₃ ⟶ J 2) = 1 ∧
      finrank ℂ (c₃ ⟶ J 3) = 0 := by
    have := add₁ (hLJ 0) hc₃ e₁ _ (hLJ 1)
    have := add₁ (hLJ 0) hc₃ e₁ _ (hLJ 2)
    have := add₁ (hLJ 0) hc₃ e₁ _ (hLJ 3)
    have := add₂ (hLJ 0) hc₃ e₁ _ hc₃
    have := add₂ (hLJ 0) hc₃ e₁ _ (hLJ 0)
    have := hs.finrank_comm (hLJ 0) hc₃
    simp only [G1, h00, h01, h02, h03, h11, h12, h13] at *
    omega
  obtain ⟨c₅, hc₅, ⟨e₂⟩⟩ := hs.exists_iso_biprod hc₃ (hLJ 2) h₃.1
    (by rw [h₃.2.1]; exact one_ne_zero)
  have h₅ : finrank ℂ (c₅ ⟶ c₅) = 1 ∧ finrank ℂ (c₅ ⟶ J 3) = 1 := by
    have := add₁ hc₃ hc₅ e₂ _ (hLJ 2)
    have := add₁ hc₃ hc₅ e₂ _ (hLJ 3)
    have := add₂ hc₃ hc₅ e₂ _ hc₃
    have := add₂ hc₃ hc₅ e₂ _ hc₅
    have := hs.finrank_comm hc₃ hc₅
    obtain ⟨_, _, _⟩ := h₃
    simp only [G1, h22, h23] at *
    omega
  obtain ⟨c₇, hc₇, ⟨e₃⟩⟩ := hs.exists_iso_biprod hc₅ (hLJ 3) h₅.1
    (by rw [h₅.2]; exact one_ne_zero)
  let W := ![J 0, c₃, c₅, c₇, J 7, J 5]
  have hLW : ∀ i, IsInducedBimodule N (W i) := fun i =>
    match i with
    | 0 => hLJ 0
    | 1 => hc₃
    | 2 => hc₅
    | 3 => hc₇
    | 4 => hLJ 7
    | 5 => hLJ 5
  -- numbers that add up along the three splittings
  have hlin : ∀ φ : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) → ℕ,
      φ (J 1) = φ (J 0) + φ c₃ → φ (J 2) = φ c₃ + φ c₅ → φ (J 3) = φ c₅ + φ c₇ →
      ∀ i, (φ (W i) : ℤ) = ∑ a, inducedCoeff i a * (φ (J a) : ℤ) := fun φ q₁ q₂ q₃ i => by
    fin_cases i <;> simp [Fin.sum_univ_succ, inducedCoeff, W] <;> omega
  have c1 := fun i X (hX : IsInducedBimodule N X) => hlin (fun Y => finrank ℂ (Y ⟶ X))
    (add₁ (hLJ 0) hc₃ e₁ X hX) (add₁ hc₃ hc₅ e₂ X hX) (add₁ hc₅ hc₇ e₃ X hX) i
  have c2 := fun i X (hX : IsInducedBimodule N X) => hlin (fun Y => finrank ℂ (X ⟶ Y))
    (add₂ (hLJ 0) hc₃ e₁ X hX) (add₂ hc₃ hc₅ e₂ X hX) (add₂ hc₅ hc₇ e₃ X hX) i
  have c3 := fun i X (hX : IsInducedBimodule N X) => hlin (fun Y => finrank ℂ (S.obj Y ⟶ X))
    (add₃ (hLJ 0) hc₃ e₁ X hX) (add₃ hc₃ hc₅ e₂ X hX) (add₃ hc₅ hc₇ e₃ X hX) i
  have c4 := fun i X (hX : IsInducedBimodule N X) => hlin (fun Y => finrank ℂ (X ⟶ S.obj Y))
    (add₄ (hLJ 0) hc₃ e₁ X hX) (add₄ hc₃ hc₅ e₂ X hX) (add₄ hc₅ hc₇ e₃ X hX) i
  have t1 : ∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0 := by
    intro i j
    have h : (finrank ℂ (W i ⟶ W j) : ℤ) = if i = j then 1 else 0 := by
      rw [c1 i _ (hLW j), ← sum_inducedCoeff_inducedTable i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hLJ a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G1 a a']
      ring
    exact_mod_cast h
  have t2 : ∀ i j, finrank ℂ (S.obj (W i) ⟶ W j) = dualTable i j := by
    intro i j
    have h : (finrank ℂ (S.obj (W i) ⟶ W j) : ℤ) = (dualTable i j : ℤ) := by
      rw [c3 i _ (hLW j), ← sum_inducedCoeff_stepTable i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G2 a a']
      ring
    exact_mod_cast h
  have t3 : ∀ i, finrank ℂ (S.obj (W i) ⟶ S.obj (W i)) = ∑ j, dualTable i j ^ 2 := by
    intro i
    have h : (finrank ℂ (S.obj (W i) ⟶ S.obj (W i)) : ℤ) =
        ((∑ j, dualTable i j ^ 2 : ℕ) : ℤ) := by
      rw [c3 i _ (hI.prop_step (hLW i)), ← sum_inducedCoeff_endTable i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c4 i _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G3 a a']
      ring
    exact_mod_cast h
  refine ⟨W, hLW, ⟨Iso.refl _⟩, t1, t2, fun i X hX hX1 hne => ?_⟩
  refine hs.exists_iso_of_finrank_end_eq hLW t1 (hI.prop_step (hLW i)) ?_ hX hX1 hne
  rw [t3 i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs.finrank_comm (hLW j) (hI.prop_step (hLW i)), t2 i j]

include hEN hEl hEr hb hbs

/-- **The second extended Haagerup graph as the dual principal graph of eight even bimodules.** -/
theorem isDualPrincipalGraph_extendedHaagerupDual
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsDualPrincipalGraph N PointedGraph.extendedHaagerupDual := by
  obtain ⟨W, hW, ⟨u₀⟩, horth, hgram, hclos⟩ := exists_six hTN hK' hT
  choose A hA hAiso using fun i => (hW i).exists_subBimodule_iso hTN (by rw [horth, if_pos rfl])
  have e : ∀ i, (A i).obj ≅ W i := fun i => (hAiso i).some.symm
  let v : Fin 6 ≃ DualOddVertex := Equiv.ofBijective dualVertex (by decide)
  have hv0 : v.symm ⟨1, by decide⟩ = 0 := (Equiv.symm_apply_eq v).2 rfl
  obtain ⟨i₀⟩ := hT.unit
  have g : ↥(A 0).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1 :=
    (e 0 ≪≫ u₀ ≪≫ (inductionTop N).mapIso i₀ ≪≫ inductionTopUnitIso N).toLinearEquiv
  refine isDualPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hTN hTT hZ
    PointedGraph.extendedHaagerupDual
    (fun w => w ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))) (fun w => A (v.symm w))
    (fun w => hA _) ?_ ⟨1, by decide⟩ (hv0 ▸ g) ?_ ?_ extendedHaagerupDual_bipartite
    extendedHaagerupDual_rigid_odd ?_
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
  · have key : ∀ w : Fin 12, w ∉ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12)) →
        PointedGraph.extendedHaagerupDual.adj w 3 = 0 →
        PointedGraph.extendedHaagerupDual.adj w 5 = 0 →
        PointedGraph.extendedHaagerupDual.adj w 7 = 0 → w = 0 := by decide
    exact fun w hw hz => key w hw (hz ⟨3, by decide⟩ (by decide)) (hz ⟨5, by decide⟩ (by decide))
      (hz ⟨7, by decide⟩ (by decide))

end ExtendedHaagerup

end SmallIndexSubfactors
