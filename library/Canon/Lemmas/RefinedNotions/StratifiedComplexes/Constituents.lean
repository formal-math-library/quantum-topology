import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Constituents in an abelian category

Let `P` be an abelian subcategory that is closed under extensions, and `L` a family of simple
objects of `P`. The objects with constituents in `L` are closed under subobjects and quotients that
lie in `P`, and under extensions.

## Main results

* `RefinedNotions.StratifiedComplexes.isIteratedExtension_of_shortExact`
* `RefinedNotions.StratifiedComplexes.isIteratedExtension_of_mono`,
  `RefinedNotions.StratifiedComplexes.isIteratedExtension_of_epi`
* `RefinedNotions.StratifiedComplexes.prop_of_exact`: the middle term of an exact sequence of five.
-/

universe v u

open CategoryTheory Limits

namespace RefinedNotions.StratifiedComplexes

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An extension of zero is an iterated extension. -/
theorem isIteratedExtension_of_isZero {P : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : P.IsIteratedExtension S.X₁) (h₃ : IsZero S.X₃) :
    P.IsIteratedExtension S.X₂ := by
  have := hS.mono_f
  have : Epi S.f := (S.exact_iff_epi (h₃.eq_of_tgt _ _)).1 hS.exact
  have := isIso_of_mono_of_epi S.f
  exact isIteratedExtension_of_iso (asIso S.f) h₁

/-- Iterated extensions are closed under extensions. -/
theorem isIteratedExtension_of_shortExact {P : ObjectProperty C} {A : C}
    (hA : P.IsIteratedExtension A) : ∀ {S : ShortComplex C}, S.ShortExact →
      P.IsIteratedExtension S.X₁ → (S.X₃ ≅ A) → P.IsIteratedExtension S.X₂ := by
  induction hA with
  | zero hA => exact fun hS h₁ e => isIteratedExtension_of_isZero hS h₁ (hA.of_iso e)
  | extension T hT h₁' h₃' ih =>
    intro S hS h₁ e
    have := hS.mono_f
    have := hS.epi_g
    have := hT.mono_f
    have := hT.epi_g
    let g := S.g ≫ e.hom
    have hg : S.f ≫ g = 0 ≫ T.f := by rw [S.zero_assoc, zero_comp, zero_comp]
    let U : ShortComplex C := .mk (pullback.lift S.f 0 hg) (pullback.snd g T.f)
      (pullback.lift_snd _ _ _)
    let V : ShortComplex C := .mk (pullback.fst g T.f) (g ≫ T.g) (by
      rw [pullback.condition_assoc, T.zero, comp_zero])
    have hU : U.ShortExact := by
      have : Mono U.f := mono_of_mono_fac (pullback.lift_fst _ _ _ : _ = S.f)
      have : Epi U.g := inferInstanceAs (Epi (pullback.snd g T.f))
      refine ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {W} k hk => ?_)⟩
      have hk' : (k ≫ pullback.fst g T.f) ≫ S.g = 0 := by
        rw [← cancel_mono e.hom, Category.assoc, Category.assoc, zero_comp]
        refine (k ≫= pullback.condition).trans ?_
        rw [← Category.assoc]
        exact (hk =≫ T.f).trans zero_comp
      refine ⟨hS.exact.lift _ hk', pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, pullback.lift_fst, hS.exact.lift_f]
      · rw [Category.assoc, pullback.lift_snd, comp_zero]
        exact hk.symm
    have hV : V.ShortExact := by
      have : Mono V.f := inferInstanceAs (Mono (pullback.fst g T.f))
      have : Epi V.g := inferInstanceAs (Epi (g ≫ T.g))
      refine ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {W} k hk => ?_)⟩
      have hk' : (k ≫ g) ≫ T.g = 0 := (Category.assoc _ _ _).trans hk
      exact ⟨pullback.lift k (hT.exact.lift _ hk') (hT.exact.lift_f _ hk').symm,
        pullback.lift_fst _ _ _⟩
    exact .extension V hV (ih hU h₁ (Iso.refl _)) h₃'

variable {P : ObjectProperty C}

/-- A subobject of a simple object of `P` is zero or everything. -/
theorem isZero_or_isIso_of_mono {L : C} (hL : P L) [Simple (C := P.FullSubcategory) ⟨L, hL⟩]
    {A : C} (hA : P A) (i : A ⟶ L) [Mono i] : IsZero A ∨ IsIso i := by
  let f : (⟨A, hA⟩ : P.FullSubcategory) ⟶ ⟨L, hL⟩ := ObjectProperty.homMk i
  have : Mono f := P.ι.mono_of_mono_map (inferInstanceAs (Mono i))
  by_cases h : i = 0
  · exact .inl (IsZero.of_mono_eq_zero i h)
  · have : IsIso f := isIso_of_mono_of_nonzero fun h' => h (congrArg (fun g => g.hom) h')
    exact .inr (inferInstanceAs (IsIso (P.ι.map f)))

/-- A quotient of a simple object of `P` is zero or everything. -/
theorem isZero_or_isIso_of_epi (hk : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (kernel f)) {L : C}
    (hL : P L) [Simple (C := P.FullSubcategory) ⟨L, hL⟩] {A : C} (hA : P A) (p : L ⟶ A) [Epi p] :
    IsZero A ∨ IsIso p := by
  obtain h | h := isZero_or_isIso_of_mono hL (hk p hL hA) (kernel.ι p)
  · have := Preadditive.mono_of_kernel_zero (h.eq_of_src (kernel.ι p) 0)
    exact .inr (isIso_of_mono_of_epi p)
  · exact .inl (IsZero.of_epi_eq_zero p ((cancel_epi (kernel.ι p)).1 (by simp)))

variable {ι : Type*} {L : ι → C} {hL : ∀ j, P (L j)}

/-- The constituents of a subobject are constituents. -/
theorem isIteratedExtension_of_mono (hk : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (kernel f))
    (hc : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (cokernel f))
    (hs : ∀ j, Simple (C := P.FullSubcategory) ⟨L j, hL j⟩) {B : C}
    (hB : ObjectProperty.IsIteratedExtension (fun G => ∃ j, Nonempty (G ≅ L j)) B) :
    ∀ {A : C}, P A → ∀ (i : A ⟶ B) [Mono i],
      ObjectProperty.IsIteratedExtension (fun G => ∃ j, Nonempty (G ≅ L j)) A := by
  induction hB with
  | zero hB => exact fun _ i _ => .zero (hB.of_mono i)
  | extension S hS h₁ h₃ ih =>
    intro A hA i _
    obtain ⟨j, ⟨e⟩⟩ := h₃
    have := hS.mono_f
    let g : A ⟶ L j := i ≫ S.g ≫ e.hom
    have hK : P (kernel g) := hk g hA (hL j)
    have hg : (kernel.ι g ≫ i) ≫ S.g = 0 := by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, zero_comp]
      exact kernel.condition g
    have : Mono (hS.exact.lift _ hg) := mono_of_mono_fac (hS.exact.lift_f _ hg)
    have h := ih hK (hS.exact.lift _ hg)
    have hT : (ShortComplex.mk (kernel.ι g) (cokernel.π (kernel.ι g))
      (cokernel.condition _)).ShortExact := ⟨ShortComplex.exact_cokernel _⟩
    obtain hI | hI := isZero_or_isIso_of_mono (hL j) (hc (kernel.ι g) hK hA)
      (Abelian.factorThruCoimage g)
    · exact isIteratedExtension_of_isZero hT h hI
    · exact .extension _ hT h ⟨j, ⟨asIso (Abelian.factorThruCoimage g)⟩⟩

/-- The constituents of a quotient are constituents. -/
theorem isIteratedExtension_of_epi (hk : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (kernel f))
    (hc : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (cokernel f))
    (hs : ∀ j, Simple (C := P.FullSubcategory) ⟨L j, hL j⟩)
    (hP : ∀ ⦃A⦄, ObjectProperty.IsIteratedExtension (fun G => ∃ j, Nonempty (G ≅ L j)) A → P A)
    {B : C} (hB : ObjectProperty.IsIteratedExtension (fun G => ∃ j, Nonempty (G ≅ L j)) B) :
    ∀ {D : C}, P D → ∀ (q : B ⟶ D) [Epi q],
      ObjectProperty.IsIteratedExtension (fun G => ∃ j, Nonempty (G ≅ L j)) D := by
  induction hB with
  | zero hB => exact fun _ q _ => .zero (hB.of_epi q)
  | extension S hS h₁ h₃ ih =>
    intro D hD q _
    obtain ⟨j, ⟨e⟩⟩ := h₃
    have := hS.epi_g
    let f : S.X₁ ⟶ D := S.f ≫ q
    have hC : P (cokernel f) := hc f (hP h₁) hD
    have h := ih (hk (cokernel.π f) hD hC) (Abelian.factorThruImage f)
    have hf : S.f ≫ q ≫ cokernel.π f = 0 := (Category.assoc _ _ _).symm.trans (cokernel.condition f)
    have : Epi (hS.exact.desc _ hf) := epi_of_epi_fac (hS.exact.g_desc _ hf)
    have hT : (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f)
      (kernel.condition _)).ShortExact := ⟨ShortComplex.exact_kernel _⟩
    obtain hI | hI := isZero_or_isIso_of_epi hk (hL j) hC (e.inv ≫ hS.exact.desc _ hf)
    · exact isIteratedExtension_of_isZero hT h hI
    · exact .extension _ hT h ⟨j, ⟨(asIso (e.inv ≫ hS.exact.desc _ hf)).symm⟩⟩

omit hL in
/-- The middle term of an exact sequence lies in a subcategory that is closed under isomorphisms,
kernels, cokernels and extensions, if the four other terms do. -/
theorem prop_of_exact [P.IsClosedUnderIsomorphisms]
    (hk : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (kernel f))
    (hc : ∀ ⦃A B : C⦄ (f : A ⟶ B), P A → P B → P (cokernel f))
    (he : ∀ ⦃S : ShortComplex C⦄, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) {A B E D D' : C}
    {a : A ⟶ B} {b : B ⟶ E} {c : E ⟶ D} {d : D ⟶ D'} {w₁ : a ≫ b = 0} {w₂ : b ≫ c = 0}
    {w₃ : c ≫ d = 0} (h₁ : (ShortComplex.mk a b w₁).Exact) (h₂ : (ShortComplex.mk b c w₂).Exact)
    (h₃ : (ShortComplex.mk c d w₃).Exact) (hA : P A) (hB : P B) (hD : P D) (hD' : P D') : P E := by
  have hT : (ShortComplex.mk (kernel.ι c) (cokernel.π (kernel.ι c))
    (cokernel.condition _)).ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have := (ShortComplex.exact_iff_epi_kernel_lift _).1 h₂
  let S : ShortComplex C := .mk a (kernel.lift c b w₂) (by
    rw [← cancel_mono (kernel.ι c), Category.assoc, kernel.lift_ι, w₁, zero_comp])
  let φ : S ⟶ .mk a b w₁ := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι c }
  have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₁
  have : Epi S.g := this
  let S' : ShortComplex C := .mk (Abelian.factorThruCoimage c) d (by
    rw [← cancel_epi (Abelian.coimage.π c), ← Category.assoc, Abelian.coimage.fac, w₃, comp_zero])
  let φ' : .mk c d w₃ ⟶ S' := { τ₁ := Abelian.coimage.π c, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have hS' : S'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ').1 h₃
  have : Mono S'.f := inferInstanceAs (Mono (Abelian.factorThruCoimage c))
  exact he hT
    (P.prop_of_iso ((cokernelIsCokernel a).coconePointUniqueUpToIso hS.gIsCokernel) (hc a hA hB))
    (P.prop_of_iso ((kernelIsKernel d).conePointUniqueUpToIso hS'.fIsKernel) (hk d hD hD'))

end RefinedNotions.StratifiedComplexes
