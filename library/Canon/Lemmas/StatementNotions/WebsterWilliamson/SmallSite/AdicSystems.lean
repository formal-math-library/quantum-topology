import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Projective systems with quotients by powers of `ℓ`

A system in the sense of `AdicSystem` is the same as a projective system, where the `m`-th object is
the quotient by `ℓ ^ m` of the next one.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] {ℓ : ℕ}

/-- A projective system is determined by the maps between adjacent objects. -/
def ofOpSequenceIso {C : Type*} [Category* C] (H : ℕᵒᵖ ⥤ C) :
    Functor.ofOpSequence (X := fun m ↦ H.obj (op m)) (fun m ↦ H.map (homOfLE m.le_succ).op) ≅ H :=
  let φ : Functor.ofOpSequence (X := fun m ↦ H.obj (op m)) _ ⟶ H :=
    NatTrans.ofOpSequence (fun m ↦ 𝟙 _) fun m ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have (m : ℕᵒᵖ) : IsIso (φ.app m) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  asIso φ

/-- A projective system, where the `m`-th object is the quotient by `ℓ ^ m` of the next one. -/
def IsAdic (ℓ : ℕ) : ObjectProperty (ℕᵒᵖ ⥤ A) := fun H ↦ ∀ m : ℕ,
  ∃ h : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))

namespace IsAdic

variable {H : ℕᵒᵖ ⥤ A}

/-- A power of `ℓ` kills the objects of such a system. -/
theorem pow_smul_id (h : IsAdic ℓ H) (m : ℕ) : ℓ ^ m • 𝟙 (H.obj (op m)) = 0 := by
  obtain ⟨w, ⟨hc⟩⟩ := h m
  have : Epi (H.map (homOfLE m.le_succ).op) := epi_of_isColimit_cofork hc
  rw [← cancel_epi (H.map (homOfLE m.le_succ).op), Preadditive.comp_nsmul, Category.comp_id,
    comp_zero, ← w, Preadditive.nsmul_comp, Category.id_comp]

/-- Exact functors preserve such systems. -/
theorem comp (h : IsAdic ℓ H) (T : A ⥤ B) [T.Additive] [PreservesFiniteColimits T] :
    IsAdic ℓ (H ⋙ T) := fun m ↦ by
  obtain ⟨w, ⟨hw⟩⟩ := h m
  have e : ℓ ^ m • 𝟙 (T.obj (H.obj (op (m + 1)))) = T.map (ℓ ^ m • 𝟙 _) := by
    rw [T.map_nsmul, T.map_id]
  change ∃ h : (ℓ ^ m • 𝟙 (T.obj (H.obj (op (m + 1))))) ≫ T.map (H.map (homOfLE m.le_succ).op) = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))
  rw [e]
  exact ⟨(T.map_comp _ _).symm.trans ((congrArg T.map w).trans (T.map_zero _ _)),
    ⟨CokernelCofork.mapIsColimit _ hw T⟩⟩

/-- The system as a sequence of objects. -/
@[simps]
def toAdicSystem (h : IsAdic ℓ H) : AdicSystem A ℓ where
  obj m := H.obj (op m)
  transition m := H.map (homOfLE m.le_succ).op
  torsion m := by
    rw [← Nat.cast_pow, natCast_zsmul, h.pow_smul_id]
  transition_w m := by
    rw [← Nat.cast_pow, natCast_zsmul, (h m).choose]
  exact m := by
    obtain ⟨w, ⟨hw⟩⟩ := h m
    simp only [← Nat.cast_pow, natCast_zsmul]
    exact ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ w) hw
  epi m := epi_of_isColimit_cofork (h m).choose_spec.some

end IsAdic

/-- Such systems in terms of exact sequences. -/
theorem isAdic_iff {H : ℕᵒᵖ ⥤ A} : IsAdic ℓ H ↔ ∀ m : ℕ, Epi (H.map (homOfLE m.le_succ).op) ∧
    ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
      (ShortComplex.mk _ _ w).Exact :=
  forall_congr' fun _ ↦ ⟨fun ⟨w, h⟩ ↦
    have h := (ShortComplex.mk _ _ w).exact_and_epi_g_iff_g_is_cokernel.2 h
    ⟨h.2, w, h.1⟩, fun ⟨h, w, h'⟩ ↦
      ⟨w, (ShortComplex.mk _ _ w).exact_and_epi_g_iff_g_is_cokernel.1 ⟨h', h⟩⟩⟩

/-- Exact and faithful functors reflect systems with quotients by powers of `ℓ`. -/
theorem IsAdic.of_comp {H : ℕᵒᵖ ⥤ A} (T : A ⥤ B) [T.Additive] [T.Faithful] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (h : IsAdic ℓ (H ⋙ T)) : IsAdic ℓ H := isAdic_iff.2 fun m ↦ by
  obtain ⟨h₁, w, h₂⟩ := isAdic_iff.1 h m
  have : Epi (T.map (H.map (homOfLE m.le_succ).op)) := h₁
  have w' : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0 :=
    T.map_injective <| by
      rw [T.map_comp, T.map_nsmul, T.map_id, T.map_zero]
      exact w
  refine ⟨T.epi_of_epi_map this, w', (ShortComplex.exact_map_iff_of_faithful _ T).1 ?_⟩
  refine ShortComplex.exact_of_iso (S₁ := .mk _ _ w) (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_) h₂
  · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (T.map_nsmul ..).trans (congrArg _ (T.map_id _))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

instance : (IsAdic (A := A) ℓ).IsClosedUnderIsomorphisms where
  of_iso {H H'} e h := isAdic_iff.2 fun m ↦ by
    obtain ⟨h₁, w, h₂⟩ := isAdic_iff.1 h m
    have e₁ : H'.map (homOfLE m.le_succ).op =
      e.inv.app _ ≫ H.map (homOfLE m.le_succ).op ≫ e.hom.app _ := by simp
    have w' : (ℓ ^ m • 𝟙 (H'.obj (op (m + 1)))) ≫ H'.map (homOfLE m.le_succ).op = 0 := by
      have e₂ : (ℓ ^ m • 𝟙 (H'.obj (op (m + 1)))) ≫ H'.map (homOfLE m.le_succ).op =
        e.inv.app _ ≫ ((ℓ ^ m • 𝟙 _) ≫ H.map (homOfLE m.le_succ).op) ≫ e.hom.app _ := by simp
      rw [e₂, w, zero_comp, comp_zero]
    refine ⟨by rw [e₁]; infer_instance, w', ShortComplex.exact_of_iso (ShortComplex.isoMk
      (e.app _) (e.app _) (e.app _) ?_ ?_) h₂⟩
    · simp
    · simp

/-- The projective system of a sequence of objects. -/
theorem isAdic_ofOpSequence (M : AdicSystem A ℓ) :
    IsAdic ℓ (Functor.ofOpSequence M.transition) := isAdic_iff.2 fun m ↦ by
  have h := M.exact m
  have := M.epi m
  have e : (Functor.ofOpSequence M.transition).map (homOfLE m.le_succ).op = M.transition m :=
    Functor.ofOpSequence_map_homOfLE_succ _ _
  rw [e]
  have w := M.transition_w m
  simp only [← Nat.cast_pow, natCast_zsmul] at h w
  exact ⟨this, w, h⟩

end WebsterWilliamson
