/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Subfactor.AsaedaHaagerupEven
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Bimodules
import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.HaagerupRecognition
import Canon.Lemmas.Subfactor.TopInduction

/-!
# A dual principal graph from the tables of the even bimodules

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index and let an
orthonormal family of even bimodules multiply with `M` by two tables. Choose some of the induced
bimodules and replace one of them by the complement in it of another. The tables count the maps
between these before and after tensoring with `M`. If they are orthonormal, the numbers after
tensoring are the paths of length two of a graph that these determine, and the base of the graph
is determined up to a symmetry, then the graph is the dual principal graph.

## Main definitions

* `FarTopology.Subfactor.splitCombination`: the induced simples as combinations.

## Main statements

* `FarTopology.Subfactor.isDualPrincipalGraph_of_table_of_symm`
* `FarTopology.Subfactor.exists_induced_of_table`
* `FarTopology.Subfactor.isDualPrincipalGraph_of_induced_table`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

variable {κ ν : Type*} [DecidableEq κ] [DecidableEq ν]

/-- The member `i` is the induced bimodule at `point i`, less that at `q` for `i = i₀`. -/
def splitCombination (point : ν → κ) (i₀ : ν) (q : κ) (i : ν) (a : κ) : ℤ :=
  (if a = point i then 1 else 0) - if i = i₀ ∧ a = q then 1 else 0

/-- A sum against a combination. -/
theorem sum_splitCombination_mul [Fintype κ] (point : ν → κ) (i₀ : ν) (q : κ) (i : ν)
    (f : κ → ℤ) :
    ∑ a, splitCombination point i₀ q i a * f a = f (point i) - if i = i₀ then f q else 0 := by
  simp [splitCombination, sub_mul, Finset.sum_sub_distrib, ite_and]

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **A dual principal graph from its bimodules over `M` and `N`.** Simple bimodules for one
colour of `Γ`, the one at `v₁` being `M`, closed under tensoring with `M`, with the paths of
length two of `Γ` as numbers of maps, make `Γ` the dual principal graph, when these numbers
determine `Γ` and every vertex joined to no vertex of that colour but `v₁` is the image of the
base under a symmetry of `Γ`. -/
theorem isDualPrincipalGraph_of_table_of_symm
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop)
    (A : {v // ev v} → SubBimodule N ⊤ N)
    (hA : ∀ w, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (A w).2)
    (hAinj : ∀ w w', Nonempty (↥(A w).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2) →
      w = w')
    (v₁ : {v // ev v})
    (g : ↥(A v₁).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1)
    (hstep : ∀ w (R : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) R.2 →
      (∃ f : bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ R.obj, f ≠ 0) →
      ∃ w', Nonempty (↥R.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2))
    (hgram : ∀ w w',
      Module.finrank ℂ (bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ (A w').obj) =
        ∑ x, Γ.adj w.1 x * Γ.adj w'.1 x)
    (hbip : ∀ v w, Γ.adj v w ≠ 0 → (ev v ↔ ¬ ev w))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {v // ev v} → ℕ), (∀ j, ∃ v, e j v ≠ 0) →
      (∀ v v', ∑ j, e j v * e j v' = ∑ w, Γ.adj v w * Γ.adj v' w) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j v, e j v = Γ.adj (σ j) v)
    (hkey : ∀ w, ¬ ev w → (∀ x : {v // ev v}, x ≠ v₁ → Γ.adj w x = 0) →
      ∃ σ : V ≃ V, σ Γ.base = w ∧ ∀ a a', Γ.adj (σ a) (σ a') = Γ.adj a a') :
    IsDualPrincipalGraph N Γ := by
  have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
    haveI := hA v₁
    IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
      (N := ↥(A v₁).2) g.symm
  have hnt : Nontrivial M := by
    have : Nontrivial (TensorPowerSucc N 0) :=
      IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)
    exact (TensorPowerSucc.zeroEquiv N).symm.toEquiv.nontrivial
  have := (hTT 0).1
  refine Exists.elim (exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hTN hTT
    Γ ev A hA hAinj ?_ hstep hgram hbip hrigid) ?_
  · rintro ⟨k, S⟩ (hk : k = 1) hS
    subst hk
    refine ⟨v₁, ?_⟩
    have hS' : S = ⊤ := by
      rcases hs1.toIsSimpleOrder.eq_bot_or_eq_top S with h | h
      · exfalso
        subst h
        have := IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1))
        exact not_subsingleton
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)) inferInstance
      · exact h
    exact ⟨((LinearEquiv.ofEq _ _ hS').trans Submodule.topEquiv).trans g.symm⟩
  · rintro X ⟨hX, hXe⟩
    obtain ⟨w, hw⟩ := hX.2.2.1 (Sum.inr (unitSubBimodule N ⊤ ⊤))
      (isSimpleModule_unitSubBimodule_top_top hZ)
    have hwev : ¬ ev w := fun hmem => by
      rw [hXe ⟨w, hmem⟩] at hw
      exact hw
    obtain ⟨σ, hσ₀, hσ⟩ := hkey w hwev fun x hx => by
      rw [hX.2.2.2 w x.1, ← Label.edges_congr hw, hXe x, edges_unitSubBimodule_top_inl]
      have hne : ¬ Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) := fun ⟨g'⟩ => hx (hAinj v₁ x ⟨g.trans g'⟩).symm
      have := hA x
      have hsub : Subsingleton (TensorPower N 1 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) :=
        ⟨fun f f' => (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f).trans
          (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f').symm⟩
      exact Module.finrank_zero_of_subsingleton
    refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X ∘ σ,
      ⟨fun a => hX.1 _, fun a a' h => σ.injective (hX.2.1 _ _ h), fun L hL => ?_,
        fun a a' => (hσ a a').symm.trans (hX.2.2.2 _ _)⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hX.2.2.1 L hL
      exact ⟨σ.symm a, by rwa [Function.comp_apply, σ.apply_symm_apply]⟩
    · rw [Function.comp_apply, hσ₀]
      exact Label.iso_symm hw

omit hEN hEl hEr hb hbs

variable [Fintype κ] [Fintype ν] {K' : ObjectProperty (BimodCatB ℂ ↥N)} {X : κ → BimodCatB ℂ ↥N}

omit [Fintype ι] in
/-- **The simple induced bimodules of a table.** -/
theorem exists_induced_of_table (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hev : ∀ a, IsEvenBimodule N (X a))
    (horth : ∀ a a', finrank ℂ (X a ⟶ X a') = if a = a' then 1 else 0)
    {R L : κ → κ → ℕ} (hr : ∀ a, K'.HasMultiplicity ℂ X (R a) (X a ⊗ inclusionBimodule N))
    (hl : ∀ a, K'.HasMultiplicity ℂ X (L a) (inclusionBimodule N ⊗ X a))
    (point : ν → κ) (i₀ : ν) (q : κ) (hq : L q q = 1) (hqp : L q (point i₀) ≠ 0)
    (Q : ν → ν → ℕ)
    (h₁ : ∀ i j, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q j a' *
      (L a a' : ℤ) = if i = j then 1 else 0)
    (h₂ : ∀ i j, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q j a' *
      ((∑ c, R a c * L c a' : ℕ) : ℤ) = (Q i j : ℤ))
    (h₃ : ∀ i, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q i a' *
      ((∑ c, R a c * ∑ c', R a' c' * L c' c : ℕ) : ℤ) = ((∑ j, Q i j ^ 2 : ℕ) : ℤ)) :
    ∃ W : ν → ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ),
      (∀ i, IsInducedBimodule N (W i)) ∧
      (∀ i, i ≠ i₀ → Nonempty (W i ≅ (inductionTop N).obj (X (point i)))) ∧
      (∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ W j) = Q i j) ∧
      ∀ (i : ν) (Y : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)),
        IsInducedBimodule N Y → finrank ℂ (Y ⟶ Y) = 1 →
          finrank ℂ ((tensorInclusionTop N).obj (W i) ⟶ Y) ≠ 0 → ∃ j, Nonempty (Y ≅ W j) := by
  have hI := isInduction_inductionTop hTN
  have hs : (IsInducedBimodule N).IsSchurClass ℂ := hI.schur
  have hF : ∀ a, K' (X a) := fun a => isEvenBimodule_le_of_isFrobeniusClass hK' (hev a)
  let J := fun a => (inductionTop N).obj (X a)
  let σM := tensorInclusionTop N
  have hLJ : ∀ a, IsInducedBimodule N (J a) := fun a => (hev a).isInducedBimodule
  have left : ∀ a a', finrank ℂ ((inclusionBimodule N ⊗ X a : BimodCatB ℂ ↥N) ⟶ X a') =
      L a a' := fun a a' => by
    rw [hK'.finrank_comm (hK'.prop_tensor hK'.prop_gen (hF a)) (hF a')]
    exact (hl a).finrank_hom_left hK'.toIsSchurClass hF horth a'
  have G1 : ∀ a a', finrank ℂ (J a ⟶ J a') = L a a' := fun a a' => by
    rw [finrank_inductionTop_hom, ← hK'.finrank_tensorLeft (hF a) (hF a'), left]
  have G2' : ∀ a a',
      finrank ℂ ((inductionTop N).obj (X a ⊗ inclusionBimodule N) ⟶ J a') =
        ∑ c, R a c * L c a' := fun a a' => by
    rw [finrank_inductionTop_hom, (hr a).2 _ (hK'.prop_tensor hK'.prop_gen (hF a'))]
    exact Finset.sum_congr rfl fun c _ => by rw [← hK'.finrank_tensorLeft (hF c) (hF a'), left]
  have G3' : ∀ a a', finrank ℂ ((inductionTop N).obj (X a ⊗ inclusionBimodule N) ⟶
      (inductionTop N).obj (X a' ⊗ inclusionBimodule N)) =
        ∑ c, R a c * ∑ c', R a' c' * L c' c := fun a a' => by
    have hG := hK'.prop_gen
    have ha' := hK'.prop_tensor (hF a') hG
    rw [finrank_inductionTop_hom, (hr a).2 _ (hK'.prop_tensor hG ha')]
    exact Finset.sum_congr rfl fun c _ => by
      rw [← hK'.finrank_tensorLeft (hF c) ha',
        hK'.finrank_comm (hK'.prop_tensor hG (hF c)) ha', ← finrank_inductionTop_hom, G2']
  have G2 : ∀ a a', finrank ℂ (σM.obj (J a) ⟶ J a') = ∑ c, R a c * L c a' :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (X a)) (Iso.refl _)).trans (G2' a a')
  have G3 : ∀ a a', finrank ℂ (σM.obj (J a) ⟶ σM.obj (J a')) =
      ∑ c, R a c * ∑ c', R a' c' * L c' c :=
    fun a a' => (ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ)
      (tensorInclusionTopInductionIso N (X a))
      (tensorInclusionTopInductionIso N (X a'))).trans (G3' a a')
  obtain ⟨c, hc, ⟨e⟩⟩ := hs.exists_iso_biprod (hLJ q) (hLJ (point i₀))
    ((G1 q q).trans hq) (by rw [G1]; exact hqp)
  obtain ⟨e'⟩ := hI.step_biprod (J q) c
  let W := fun i => if i = i₀ then c else J (point i)
  have hLW : ∀ i, IsInducedBimodule N (W i) := fun i => by
    by_cases hi : i = i₀ <;> simp only [W, hi, if_true, if_false]
    · exact hc
    · exact hLJ _
  -- numbers that add up along the splitting
  have hlin : ∀ φ : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) → ℕ,
      φ (J (point i₀)) = φ (J q) + φ c →
        ∀ i, (φ (W i) : ℤ) = ∑ a, splitCombination point i₀ q i a * (φ (J a) : ℤ) :=
    fun φ hφ i => by
      rw [sum_splitCombination_mul]
      by_cases hi : i = i₀
      · subst hi
        simp only [W, if_true]
        omega
      · simp [W, hi]
  have c1 := fun i Y' (hX : IsInducedBimodule N Y') => hlin (fun Y => finrank ℂ (Y ⟶ Y'))
    (by rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) e (Iso.refl Y'),
      hs.finrank_biprod_hom (hLJ q) hc hX]) i
  have c2 := fun i Y' (hX : IsInducedBimodule N Y') => hlin (fun Y => finrank ℂ (Y' ⟶ Y))
    (by rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl Y') e,
      hs.finrank_hom_biprod (hLJ q) hc hX]) i
  have c3 := fun i Y' (hX : IsInducedBimodule N Y') => hlin (fun Y => finrank ℂ (σM.obj Y ⟶ Y'))
    (by rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (σM.mapIso e ≪≫ e')
      (Iso.refl Y'), hs.finrank_biprod_hom (hI.prop_step (hLJ q)) (hI.prop_step hc) hX]) i
  have c4 := fun i Y' (hX : IsInducedBimodule N Y') => hlin (fun Y => finrank ℂ (Y' ⟶ σM.obj Y))
    (by rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl Y')
      (σM.mapIso e ≪≫ e'), hs.finrank_hom_biprod (hI.prop_step (hLJ q)) (hI.prop_step hc) hX]) i
  have t1 : ∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0 := by
    intro i j
    have h : (finrank ℂ (W i ⟶ W j) : ℤ) = if i = j then 1 else 0 := by
      rw [c1 i _ (hLW j), ← h₁ i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hLJ a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G1 a a']
      ring
    exact_mod_cast h
  have t2 : ∀ i j, finrank ℂ (σM.obj (W i) ⟶ W j) = Q i j := by
    intro i j
    have h : (finrank ℂ (σM.obj (W i) ⟶ W j) : ℤ) = (Q i j : ℤ) := by
      rw [c3 i _ (hLW j), ← h₂ i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G2 a a']
      ring
    exact_mod_cast h
  have t3 : ∀ i, finrank ℂ (σM.obj (W i) ⟶ σM.obj (W i)) = ∑ j, Q i j ^ 2 := by
    intro i
    have h : (finrank ℂ (σM.obj (W i) ⟶ σM.obj (W i)) : ℤ) =
        ((∑ j, Q i j ^ 2 : ℕ) : ℤ) := by
      rw [c3 i _ (hI.prop_step (hLW i)), ← h₃ i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c4 i _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [G3 a a']
      ring
    exact_mod_cast h
  refine ⟨W, hLW, fun i hi => ⟨eqToIso (if_neg hi)⟩, t1, t2, fun i Y hX hX1 hne => ?_⟩
  refine hs.exists_iso_of_finrank_end_eq hLW t1 (hI.prop_step (hLW i)) ?_ hX hX1 hne
  rw [t3 i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs.finrank_comm (hLW j) (hI.prop_step (hLW i)), t2 i j]

include hEN hEl hEr hb hbs

/-- **A dual principal graph from the tables of the even bimodules.** -/
theorem isDualPrincipalGraph_of_induced_table
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hev : ∀ a, IsEvenBimodule N (X a))
    (horth : ∀ a a', finrank ℂ (X a ⟶ X a') = if a = a' then 1 else 0)
    {R L : κ → κ → ℕ} (hr : ∀ a, K'.HasMultiplicity ℂ X (R a) (X a ⊗ inclusionBimodule N))
    (hl : ∀ a, K'.HasMultiplicity ℂ X (L a) (inclusionBimodule N ⊗ X a))
    (point : ν → κ) (i₀ : ν) (q : κ) (hq : L q q = 1) (hqp : L q (point i₀) ≠ 0)
    {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop) (v : ν ≃ {w // ev w})
    (i₁ : ν) (hi₁ : i₁ ≠ i₀) (hunit : Nonempty (X (point i₁) ≅ 𝟙_ (BimodCatB ℂ ↥N)))
    (h₁ : ∀ i j, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q j a' *
      (L a a' : ℤ) = if i = j then 1 else 0)
    (h₂ : ∀ i j, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q j a' *
      ((∑ c, R a c * L c a' : ℕ) : ℤ) = ((∑ x, Γ.adj (v i).1 x * Γ.adj (v j).1 x : ℕ) : ℤ))
    (h₃ : ∀ i, ∑ a, ∑ a', splitCombination point i₀ q i a * splitCombination point i₀ q i a' *
      ((∑ c, R a c * ∑ c', R a' c' * L c' c : ℕ) : ℤ) =
        ((∑ j, (∑ x, Γ.adj (v i).1 x * Γ.adj (v j).1 x) ^ 2 : ℕ) : ℤ))
    (hbip : ∀ a a', Γ.adj a a' ≠ 0 → (ev a ↔ ¬ ev a'))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {w // ev w} → ℕ), (∀ j, ∃ w, e j w ≠ 0) →
      (∀ w w', ∑ j, e j w * e j w' = ∑ x, Γ.adj w x * Γ.adj w' x) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j w, e j w = Γ.adj (σ j) w)
    (hkey : ∀ w, ¬ ev w → (∀ x : {w // ev w}, x ≠ v i₁ → Γ.adj w x = 0) →
      ∃ σ : V ≃ V, σ Γ.base = w ∧ ∀ a a', Γ.adj (σ a) (σ a') = Γ.adj a a') :
    IsDualPrincipalGraph N Γ := by
  obtain ⟨W, hW, hWJ, horthW, hgram, hclos⟩ :=
    exists_induced_of_table hTN hK' hev horth hr hl point i₀ q hq hqp _ h₁ h₂ h₃
  obtain ⟨u₀⟩ := hWJ i₁ hi₁
  obtain ⟨u₁⟩ := hunit
  choose A hA hAiso using fun i =>
    (hW i).exists_subBimodule_iso hTN (by rw [horthW, if_pos rfl])
  have e : ∀ i, (A i).obj ≅ W i := fun i => (hAiso i).some.symm
  have g : ↥(A i₁).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1 :=
    (e i₁ ≪≫ u₀ ≪≫ (inductionTop N).mapIso u₁ ≪≫ inductionTopUnitIso N).toLinearEquiv
  refine isDualPrincipalGraph_of_table_of_symm hEN hEl hEr b bs hb hbs hTN hTT hZ Γ ev
    (fun w => A (v.symm w)) (fun w => hA _) ?_ (v i₁) ((v.symm_apply_apply i₁).symm ▸ g)
    ?_ ?_ hbip hrigid hkey
  · rintro w w' ⟨q⟩
    by_contra hne
    have h1 : finrank ℂ (W (v.symm w) ⟶ W (v.symm w')) =
        finrank ℂ (W (v.symm w) ⟶ W (v.symm w)) :=
      (Linear.homCongr ℂ (Iso.refl _)
        ((e _).symm ≪≫ q.symm.toModuleIso ≪≫ e _)).finrank_eq
    rw [horthW, horthW, if_pos rfl, if_neg fun h => hne (v.symm.injective h)] at h1
    exact zero_ne_one h1
  · rintro w R' hR ⟨f, hf⟩
    have hLR := R'.isInducedBimodule hTN
    have hR1 := R'.finrank_end_obj_eq_one hR ((hTN R'.1.natPred).2.2 R'.2 hR)
    have hne : finrank ℂ ((tensorInclusionTop N).obj (W (v.symm w)) ⟶ R'.obj) ≠ 0 := by
      intro h0
      have := (isSchurClass_isInducedBimodule hTN).finite (hW (v.symm w)).tensorInclusionTop hLR
      have : Subsingleton ((tensorInclusionTop N).obj (W (v.symm w)) ⟶ R'.obj) :=
        Module.finrank_zero_iff.1 h0
      apply hf
      rw [← cancel_epi (bimodTensor.mapIso (e (v.symm w)) (Iso.refl _)).inv, comp_zero]
      exact Subsingleton.elim (α := (tensorInclusionTop N).obj (W (v.symm w)) ⟶ R'.obj) _ _
    obtain ⟨j, ⟨q⟩⟩ := hclos (v.symm w) R'.obj hLR hR1 hne
    exact ⟨v j, by rw [Equiv.symm_apply_apply]; exact ⟨(q ≪≫ (e j).symm).toLinearEquiv⟩⟩
  · intro w w'
    obtain ⟨i, rfl⟩ := v.surjective w
    obtain ⟨j, rfl⟩ := v.surjective w'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ((Linear.homCongr ℂ (bimodTensor.mapIso (e i) (Iso.refl _)) (e j)).finrank_eq).trans ?_
    exact hgram i j

end FarTopology.Subfactor
