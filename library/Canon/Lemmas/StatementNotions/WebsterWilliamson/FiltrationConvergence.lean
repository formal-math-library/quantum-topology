import Canon.StatementNotions.WebsterWilliamson.FiltrationSpectralSequence
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Convergence of the spectral sequence of a filtration

The images of the cohomology of the steps of a filtration filter the cohomology of the whole object.
For a finite filtration the graded pieces of this filtration are the objects on the late pages of
the spectral sequence.

## Main definitions

* `WebsterWilliamson.SpectralObject.filtration`: the filtration of the cohomology.

## Main results

* `WebsterWilliamson.SpectralObject.nonempty_E_iso_cokernel`: its graded pieces.
* `WebsterWilliamson.SpectralObject.nonempty_page_iso_cokernel`,
  `WebsterWilliamson.SpectralObject.exists_filtration`: the spectral sequence of a finite
  filtration converges.
-/

open CategoryTheory Limits ComposableArrows Abelian Abelian.SpectralObject

noncomputable section

namespace WebsterWilliamson.SpectralObject

/-- The last object of a short exact sequence of subobjects is their quotient. -/
theorem nonempty_iso_cokernel_ofLE {A : Type*} [Category* A] [Abelian A] {A₁ A₂ Q B : A}
    {f : A₁ ⟶ A₂} {g : A₂ ⟶ Q} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) {m₁ : A₁ ⟶ B} {m₂ : A₂ ⟶ B} [Mono m₁] [Mono m₂]
    (h : f ≫ m₂ = m₁) {U V : Subobject B} (hU : U = .mk m₁) (hV : V = .mk m₂) (hUV : U ≤ V) :
    Nonempty (Q ≅ cokernel (U.ofLE V hUV)) := by
  subst hU hV
  refine ⟨hS.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel f) ≪≫
    cokernel.mapIso _ _ (Subobject.underlyingIso m₁).symm (Subobject.underlyingIso m₂).symm ?_⟩
  rw [Subobject.ofLE_mk_le_mk_of_comm f h]
  simp

variable {A : Type*} [Category* A] [Abelian A]

theorem opcyclesMap_threeδ₂Toδ₁_fromOpcycles {ι : Type*} [Category* ι] (X : SpectralObject A ι)
    {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l) (f₁₂ : i ⟶ k) (f₂₃ : j ⟶ l) (f : i ⟶ l)
    (h₁₂ : f₁ ≫ f₂ = f₁₂) (h₂₃ : f₂ ≫ f₃ = f₂₃) (h : f₁₂ ≫ f₃ = f) (h' : f₁ ≫ f₂₃ = f) (n : ℤ) :
    X.opcyclesMap _ _ _ _ (threeδ₂Toδ₁ f₁ f₂ f₃ f₁₂ f₂₃ h₁₂ h₂₃) n ≫ X.fromOpcycles f₁₂ f₃ f h n =
      X.fromOpcycles f₁ f₂₃ f h' n := by
  refine (X.opcyclesMap_fromOpcycles f₁ f₂₃ f₁₂ f₃ f h' f h _ (𝟙 _) n rfl rfl).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

section Filtration

variable {ι : Type*} [Preorder ι] [BoundedOrder ι] (X : SpectralObject A ι) (n : ℤ)

/-- The filtration of the cohomology of an object by the images of the cohomology of the steps. -/
def filtration (i : ι) : Subobject ((X.H n).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ (⊤ : ι))))) :=
  imageSubobject ((X.H n).map (twoδ₂Toδ₁' ⊥ i ⊤ bot_le le_top))

theorem filtration_eq_mk (i : ι) : filtration X n i = Subobject.mk
    (X.fromOpcycles (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE le_top) (homOfLE bot_le) rfl n) :=
  have := strongEpi_of_epi (X.pOpcycles (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE le_top) n)
  (Subobject.mk_eq_mk_of_comm _ _
    (image.isoStrongEpiMono _ _ (X.p_fromOpcycles (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE le_top)
      (homOfLE bot_le) rfl n)) (image.isoStrongEpiMono_hom_comp_ι _ _ _)).symm

theorem filtration_mono {i j : ι} (h : i ≤ j) : filtration X n i ≤ filtration X n j := by
  rw [filtration_eq_mk, filtration_eq_mk]
  exact Subobject.mk_le_mk_of_comm _ (opcyclesMap_threeδ₂Toδ₁_fromOpcycles X (homOfLE bot_le)
    (homOfLE h) (homOfLE le_top) _ _ _ rfl rfl rfl rfl n)

theorem filtration_eq_bot {i : ι} (h : IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ i))))) :
    filtration X n i = ⊥ := by
  rw [filtration_eq_mk, Subobject.mk_eq_bot_iff_zero]
  exact (X.isZero_opcycles _ _ n h).eq_of_src _ _

theorem filtration_eq_top {i : ι} (h : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : i ≤ ⊤))))) :
    filtration X n i = ⊤ := by
  have := X.isIso_fromOpcycles (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE le_top) (homOfLE bot_le) rfl n h
  rw [filtration_eq_mk, Subobject.mk_eq_top_of_isIso]

/-- The quotients of the filtration of the cohomology. -/
theorem nonempty_E_iso_cokernel {i j : ι} (h : i ≤ j) :
    Nonempty (X.E (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE h) (homOfLE (le_top : j ≤ ⊤))
      (n - 1) n (n + 1) ≅ cokernel (Subobject.ofLE _ _ (filtration_mono X n h))) := by
  have h₁ := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE h)
    (homOfLE (le_top : j ≤ ⊤)) (homOfLE bot_le) (homOfLE le_top) rfl rfl (n - 1) n (n + 1)
  have h₂ := opcyclesMap_threeδ₂Toδ₁_fromOpcycles X (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE h)
    (homOfLE (le_top : j ≤ ⊤)) (homOfLE bot_le) (homOfLE le_top) (homOfLE bot_le) rfl rfl rfl rfl n
  exact nonempty_iso_cokernel_ofLE h₁ h₂ (filtration_eq_mk X n i) (filtration_eq_mk X n j)
    (filtration_mono X n h)

end Filtration

/-- **The spectral sequence of a finite filtration converges**: the objects with `p + q = n` on the
late pages are the graded pieces of the filtration of `H ^ n`. -/
theorem nonempty_page_iso_cokernel (X : SpectralObject A EInt) {a b : ℤ}
    (ha : ∀ m, ∀ i ≤ a, IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ (i : EInt))))))
    (hb : ∀ m, ∀ i ≥ b, IsZero ((X.H m).obj (mk₁ (homOfLE (le_top : (i : EInt) ≤ ⊤)))))
    {r : ℤ} (hr : 1 ≤ r) (hab : b - a < r) (n p : ℤ) :
    Nonempty (((X.spectralSequence coreE₁).page r).X (p, n - p) ≅
      cokernel (Subobject.ofLE (filtration X n (-p - 1 : ℤ)) (filtration X n (-p : ℤ))
        (filtration_mono X n (WithBotTop.coe_le_coe.2 (sub_one_lt (-p)).le)))) := by
  have h₁₂ := coreE₁.le₁₂ (p, n - p)
  obtain ⟨e⟩ := nonempty_E_iso_cokernel X n h₁₂
  let e' := X.spectralSequencePageXIso coreE₁ r hr (p, n - p) _ _ _ _ rfl rfl rfl rfl (n - 1) n
    (n + 1) (by simp [coreE₁])
  by_cases h : -p - r ≤ a ∧ b ≤ -p + r - 1
  · exact ⟨e' ≪≫ (X.isoMapFourδ₁Toδ₀' ⊥ _ _ _ _ bot_le (coreE₁.le₀₁ r (p, n - p)) h₁₂
      (coreE₁.le₂₃ r (p, n - p)) (n - 1) n (n + 1) (ha _ _ h.1)).symm ≪≫
        X.isoMapFourδ₄Toδ₃' ⊥ _ _ _ ⊤ bot_le h₁₂ (coreE₁.le₂₃ r (p, n - p)) le_top (n - 1) n
          (n + 1) (hb _ _ h.2) ≪≫ e⟩
  · have h₀ : IsZero ((X.H n).obj (mk₁ (homOfLE h₁₂))) := by
      by_cases h' : -p ≤ a
      · exact (X.exact₃ (homOfLE bot_le) (homOfLE h₁₂) (homOfLE bot_le) rfl n
          (n + 1)).isZero_of_both_zeros ((ha _ _ h').eq_of_src _ _)
            ((ha _ _ (by lia)).eq_of_tgt _ _)
      · exact (X.exact₁ (homOfLE h₁₂) (homOfLE le_top) (homOfLE le_top) rfl (n - 1)
          n).isZero_of_both_zeros ((hb _ _ (by lia)).eq_of_src _ _)
            ((hb _ _ (by lia)).eq_of_tgt _ _)
    exact ⟨e' ≪≫ (X.isZero_E_of_isZero_H _ _ _ _ _ _ h₀).iso
      (X.isZero_E_of_isZero_H _ _ _ _ _ _ h₀) ≪≫ e⟩

/-- **The spectral sequence of a finite filtration of an object converges** to the values of the
homological functor on this object. -/
theorem exists_filtration {C A : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological]
    {W : Triangulated.SpectralObject C EInt} {K : C} (e : W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) (m : ℤ) :
    letI := Functor.ShiftSequence.tautological H ℤ
    ∃ (X : A) (V : ℤ →o Subobject X) (r₀ : ℤ), Nonempty (X ≅ H.obj (K⟦m⟧)) ∧
      (∃ a b, V a = ⊥ ∧ V b = ⊤) ∧ ∀ r, r₀ ≤ r → ∀ (hr : 1 ≤ r) (p : ℤ),
        Nonempty ((((W.mapHomologicalFunctor H).spectralSequence
          Abelian.SpectralObject.coreE₁).page r).X (p, m - p) ≅
            cokernel ((V (-p - 1)).ofLE (V (-p)) (V.monotone (sub_one_lt (-p)).le))) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  let := Functor.ShiftSequence.tautological H ℤ
  let X := W.mapHomologicalFunctor H
  exact ⟨_, ⟨fun i : ℤ ↦ filtration X m i, fun i j h ↦
    filtration_mono X m (WithBotTop.coe_le_coe.2 h)⟩, b - a + 1, ⟨(H.shift m).mapIso e⟩,
    ⟨a, b, filtration_eq_bot X m ((H.shift m).map_isZero (ha a le_rfl)),
      filtration_eq_top X m ((H.shift m).map_isZero (hb b le_rfl))⟩,
    fun r h hr p ↦ nonempty_page_iso_cokernel X (fun m i hi ↦ (H.shift m).map_isZero (ha i hi))
      (fun m i hi ↦ (H.shift m).map_isZero (hb i hi)) hr (by lia) m p⟩

end WebsterWilliamson.SpectralObject
