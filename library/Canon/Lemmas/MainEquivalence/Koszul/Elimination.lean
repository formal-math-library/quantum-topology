import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Canon.Lemmas.ClassicalLanglands.Koszul.ScalarLocalisation
import Canon.Lemmas.Homology.KoszulExternal
import Canon.Lemmas.MainEquivalence.Koszul.ShiftedVariables

/-!
# Leaving a regular family out of a Koszul complex

If commuting endomorphisms `g_i` of `M` are a regular family with quotient `N`, the Koszul complex
of the `g_i` and further endomorphisms is that of the endomorphisms they induce on `N`.

## Main results

* `CochainComplex.exists_quasiIso_koszulComplex_append`
* `MvPolynomialModule.exists_quasiIso_koszulComplex`: for endomorphisms `σ_i`, `s_i` of `M` with
  `[σ_i, s_j] = δ_{ij}`, the Koszul complex of the `s_j` is that of `t_i + σ_i` and `∂/∂t_j + s_j`.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {R : Type u} [Ring R] {n m : ℕ} {M N : ModuleCat.{v} R}

/-- **A regular family may be left out of a Koszul complex.** -/
theorem exists_quasiIso_koszulComplex_append {g : Fin n → (M ⟶ M)} {f : Fin m → (M ⟶ M)}
    {f' : Fin m → (N ⟶ N)} {a : M ⟶ N}
    (hreg : IsRegularFamily (fun i => (g i).hom) a.hom) (hf : ∀ i, f i ≫ a = a ≫ f' i)
    (h : ∀ i j, Fin.append g f i ≫ Fin.append g f j = Fin.append g f j ≫ Fin.append g f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) :
    ∃ φ : koszulComplex (n + m) (Fin.append g f) h ⟶ koszulComplex m f' h', QuasiIso φ := by
  have hg : ∀ i j, g i ≫ g j = g j ≫ g i := fun i j => by
    simpa using h (Fin.castAdd m i) (Fin.castAdd m j)
  have hff : ∀ i j, f i ≫ f j = f j ≫ f i := fun i j => by
    simpa using h (Fin.natAdd n i) (Fin.natAdd n j)
  have hgf : ∀ i j, g i ≫ f j = f j ≫ g i := fun i j => by
    simpa using h (Fin.castAdd m i) (Fin.natAdd n j)
  have hga : ∀ i, g i ≫ a = 0 := fun i => ModuleCat.hom_ext <| LinearMap.ext fun x => by
    have : (g i).hom x ∈ LinearMap.ker a.hom :=
      hreg.2.1 ▸ Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)
    simpa using this
  have happ : ∀ i, Fin.append (endInDegreeZero g) (endInDegreeZero f) i =
      endInDegreeZero (Fin.append g f) i := fun i => by
    induction i using Fin.addCases <;> simp [endInDegreeZero]
  have hE : ∀ {M M' M'' : ModuleCat.{v} R} {x : M ⟶ M'} {y : M' ⟶ M''} {z : M ⟶ M''}, x ≫ y = z →
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map x ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map y =
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map z := fun h => by
    rw [← Functor.map_comp, h]
  obtain ⟨e⟩ := nonempty_iteratedCone_append n m (endInDegreeZero g) (endInDegreeZero f)
    (fun i j => (hE (hg i j)).trans (hE rfl).symm) (fun i j => (hE (hff i j)).trans (hE rfl).symm)
    (fun i j => (hE (hgf i j)).trans (hE rfl).symm) (fun i j => by
      rw [happ, happ]
      exact (hE (h i j)).trans (hE rfl).symm)
  obtain ⟨e₀⟩ := nonempty_iteratedCone_congr rfl (endInDegreeZero (Fin.append g f))
    (Fin.append (endInDegreeZero g) (endInDegreeZero f))
    (fun i j => (hE (h i j)).trans (hE rfl).symm) (fun i j => by
      rw [happ, happ]
      exact (hE (h i j)).trans (hE rfl).symm) happ
  have hq := quasiIso_iteratedConeAug_of_regular n g hg a hga hreg
  have hcomm : ∀ i, iteratedConeMap n (endInDegreeZero g) (endInDegreeZero g)
      (fun i j => (hE (hg i j)).trans (hE rfl).symm) (fun i j => (hE (hg i j)).trans (hE rfl).symm)
      (endInDegreeZero f i) (fun j => (hE (hgf j i)).trans (hE rfl).symm) ≫
        iteratedConeAug n (endInDegreeZero g) (single_map_comm g hg)
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a) (fun i => by
            rw [hE (hga i), Functor.map_zero]) =
      iteratedConeAug n (endInDegreeZero g) (single_map_comm g hg)
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a) (fun i => by
            rw [hE (hga i), Functor.map_zero]) ≫ endInDegreeZero f' i := fun i => by
    rw [iteratedConeMap_aug, iteratedConeAug_comp]
    exact iteratedConeAug_congr n _ _ ((hE (hf i)).trans (hE rfl).symm)
  refine ⟨e₀.hom ≫ e.hom ≫ iteratedConeMap m _ _ _ (fun i j => (hE (h' i j)).trans (hE rfl).symm)
    _ hcomm, ?_⟩
  have := quasiIso_iteratedConeMap m _ _ (fun i j => iteratedConeMap_comm n (endInDegreeZero g)
    (single_map_comm g hg) _ _ ((hE (hff i j)).trans (hE rfl).symm))
    (fun i j => (hE (h' i j)).trans (hE rfl).symm) _ hcomm hq
  infer_instance

end CochainComplex

namespace MvPolynomialModule

open CochainComplex

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M] {n m : ℕ}

/-- **Shifted variables may be left out of a Koszul complex.** Let `f_i` be endomorphisms of
`M[t_i]` that commute with the `t_i + σ_i` and take constants `x` to constants `f'_i x`. Then the
Koszul complex of the `t_i + σ_i` and the `f_i` is that of the `f'_i`. -/
theorem exists_quasiIso_koszulComplex {σ : Fin n → Module.End A M}
    (hσ : ∀ i j, Commute (σ i) (σ j)) {f : Fin m → Module.End A (MvPolynomialModule (Fin n) M)}
    {f' : Fin m → Module.End A M} (hf : ∀ i j, Commute (f i) (shiftedVar σ j))
    (hff' : ∀ i x, f i (Finsupp.single 0 x) = Finsupp.single 0 (f' i x))
    (h : ∀ i j, Fin.append (fun i => ModuleCat.ofHom (shiftedVar σ i))
        (fun i => ModuleCat.ofHom (f i)) i ≫ Fin.append (fun i => ModuleCat.ofHom (shiftedVar σ i))
        (fun i => ModuleCat.ofHom (f i)) j =
      Fin.append (fun i => ModuleCat.ofHom (shiftedVar σ i)) (fun i => ModuleCat.ofHom (f i)) j ≫
        Fin.append (fun i => ModuleCat.ofHom (shiftedVar σ i)) (fun i => ModuleCat.ofHom (f i)) i)
    (h' : ∀ i j, ModuleCat.ofHom (f' i) ≫ ModuleCat.ofHom (f' j) =
      ModuleCat.ofHom (f' j) ≫ ModuleCat.ofHom (f' i)) :
    ∃ φ : koszulComplex (n + m) _ h ⟶ koszulComplex m _ h', QuasiIso φ := by
  obtain ⟨a, ha, hreg⟩ := exists_isRegularFamily_shiftedVar hσ
  have hle : ⨆ i, LinearMap.range (shiftedVar σ i) ≤ LinearMap.ker a := hreg.2.1.ge
  refine exists_quasiIso_koszulComplex_append (a := ModuleCat.ofHom a) hreg (fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_)) h h'
  obtain ⟨y, hy⟩ := exists_sub_single_mem σ x
  have h₁ : a x = y := by
    have := hle hy
    rwa [LinearMap.mem_ker, map_sub, ha, sub_eq_zero] at this
  have h₂ : f i (x - Finsupp.single 0 y) ∈ LinearMap.ker a := by
    refine hle ((?_ : (⨆ j, LinearMap.range (shiftedVar σ j)) ≤
      (⨆ j, LinearMap.range (shiftedVar σ j)).comap (f i)) hy)
    refine iSup_le fun j => ?_
    rintro _ ⟨z, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨f i z, (LinearMap.congr_fun (hf i j).eq z).symm⟩
  rw [LinearMap.mem_ker, map_sub, map_sub, hff', ha, sub_eq_zero] at h₂
  exact h₂.trans (congrArg (f' i) h₁).symm

end MvPolynomialModule

end
