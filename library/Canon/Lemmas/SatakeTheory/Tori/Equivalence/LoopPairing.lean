import Canon.Lemmas.LanglandsSpectral.RK1.ComonadicClasses
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Classes that pair to zero with loops

Let `F` be a triangulated functor with a right adjoint whose counit is naturally split with kernel
the shift by minus one, as for the point of the classifying stack of the multiplicative group. A
morphism between values of `F` is compatible with the comonad up to a morphism of degree minus one,
which is natural. So if `O` represents the values of `F` after `R`, then it is given by a morphism
`O⟦1⟧ ⟶ O`.

A class of degree two on the values of `R`, not zero, has fibre a value of the right adjoint, and
no morphism to it is compatible. So if the lift of a morphism from `O` to the fibre of a class is
killed by all morphisms `O⟦1⟧ ⟶ O`, then the value of `R` on the class is zero.

## Main results

* `SatakeTheory.Tori.map_eq_zero_of_forall_comp_eq_zero`: classes that pair to zero with loops.

See more: Lurie, *Higher algebra*, Section 4.7.3.
-/

open CategoryTheory Category Limits Pretriangulated LanglandsSpectral.RK1

namespace SatakeTheory.Tori

variable {E C : Type*} [Category* E] [Category* C] {F : E ⥤ C} {G : C ⥤ E} (adj : F ⊣ G)

/-- The two ways to compare `φ` with the comonad agree. -/
def IsCompatible {a b : E} (φ : F.obj a ⟶ F.obj b) : Prop :=
  φ ≫ F.map (adj.unit.app b) = F.map (adj.unit.app a) ≫ F.map (G.map φ)

variable {adj}

/-- A compatible morphism may be composed with values of `F`. -/
theorem IsCompatible.comp_map {a b c : E} {φ : F.obj a ⟶ F.obj b} (h : IsCompatible adj φ)
    (g : b ⟶ c) : IsCompatible adj (φ ≫ F.map g) := by
  have hg : F.map g ≫ F.map (adj.unit.app c) =
      F.map (adj.unit.app b) ≫ F.map (G.map (F.map g)) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (adj.unit.naturality g)
  rw [IsCompatible, assoc, hg, ← assoc, h, assoc, ← F.map_comp, ← G.map_comp]

/-- A compatible morphism to a value of the right adjoint is determined by its component. -/
theorem IsCompatible.eq_zero [HasZeroMorphisms E] [HasZeroMorphisms C] [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] {a : E} {Y : C} {φ : F.obj a ⟶ F.obj (G.obj Y)}
    (h : IsCompatible adj φ) (hY : ∀ θ : F.obj a ⟶ Y, θ = 0) : φ = 0 := by
  have h₁ : φ = (φ ≫ F.map (adj.unit.app (G.obj Y))) ≫ F.map (G.map (adj.counit.app Y)) := by
    rw [assoc, ← F.map_comp, adj.right_triangle_components, F.map_id, comp_id]
  rw [h₁, h, assoc, ← F.map_comp, ← G.map_comp, hY (φ ≫ _), G.map_zero, F.map_zero, comp_zero]

variable [HasZeroObject E] [HasZeroObject C] [Preadditive E] [Preadditive C] [HasShift E ℤ]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated E] [Pretriangulated C] [F.CommShift ℤ] [F.IsTriangulated]
  {ι : shiftFunctor C (-1 : ℤ) ⟶ G ⋙ F} {w : ∀ y, ι.app y ≫ adj.counit.app y = 0}
  (hs : ∀ y, Nonempty (ShortComplex.mk _ _ (w y)).Splitting)

include hs in
/-- **The fibre of a class of degree two** is a value of the right adjoint if the class is not
zero. -/
theorem exists_iso_obj_of_fibre {a b N : E} (hdown : ∀ (a' b' : E) (i i' : ℤ), i' < i →
      Nonempty (F.obj a' ≅ (F.obj a)⟦i⟧) → Nonempty (F.obj b' ≅ (F.obj a)⟦i'⟧) →
      ∀ φ : a' ⟶ b', φ = 0)
    (h₀ : ∀ θ : F.obj a ⟶ F.obj a, θ ≠ 0 → IsIso θ)
    (h₂ : ∀ θ : F.obj a ⟶ (F.obj a)⟦(2 : ℤ)⟧, θ = 0)
    (hb : Nonempty (F.obj b ≅ (F.obj a)⟦(2 : ℤ)⟧)) {p : N ⟶ a} {t : a ⟶ b} {δ : b ⟶ N⟦(1 : ℤ)⟧}
    (hT : Triangle.mk p t δ ∈ distTriang E) (ht : t ≠ 0) :
    ∃ Y : C, Nonempty (Y ≅ (F.obj a)⟦(1 : ℤ)⟧) ∧ Nonempty (N ≅ G.obj Y) := by
  obtain ⟨eb⟩ := hb
  obtain ⟨K, β, δ', hK⟩ := distinguished_cocone_triangle (adj.unit.app b)
  have hM' : ∀ y : C, Nonempty ((shiftFunctor C (-1 : ℤ)).obj y ≅ y⟦(-1 : ℤ)⟧) :=
    fun _ => ⟨Iso.refl _⟩
  obtain ⟨eK⟩ := nonempty_iso_cone_unit adj hM' hs hK
  let T := (Triangle.mk (adj.unit.app b) β δ').invRotate
  have hT' : T ∈ distTriang E := inv_rot_of_distTriang _ hK
  have := adj.right_adjoint_additive
  -- the class comes from the fibre of the unit
  have hFt : F.map t = 0 := by
    rw [← cancel_mono eb.hom, zero_comp]
    exact h₂ _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : a ⟶ T.obj₁, t = ψ ≫ T.mor₁ := Triangle.coyoneda_exact₂ T hT' t
    ((adj.unit.naturality t).trans (by rw [Functor.comp_map, hFt, G.map_zero]; exact comp_zero))
  have e : F.obj T.obj₁ ≅ F.obj a :=
    (F.commShiftIso (-1 : ℤ)).app K ≪≫
      (shiftFunctor C (-1 : ℤ)).mapIso (eK ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso eb) ≪≫
      ((shiftFunctorAdd' C (-1 : ℤ) (-1) (-2) (by omega)).app _).symm ≪≫
      ((shiftFunctorAdd' C (2 : ℤ) (-2) 0 (by omega)).app _).symm ≪≫ (shiftFunctorZero C ℤ).app _
  have hbij := fun {p q : E} (hp : Nonempty (F.obj p ≅ F.obj a))
    (hq : Nonempty (F.obj q ≅ F.obj a)) =>
      bijective_map_of_splitting_counit adj hM' hs hdown hp hq
  have : IsIso ψ := by
    have hψ₀ : F.map ψ ≫ e.hom ≠ 0 := fun h => ht (by
      have h' : F.map ψ = F.map 0 := by
        rw [← cancel_mono e.hom, h, F.map_zero, zero_comp]
      rw [hψ, (hbij ⟨Iso.refl _⟩ ⟨e⟩).1 h']
      exact zero_comp)
    have := h₀ _ hψ₀
    have : IsIso (F.map ψ) := IsIso.of_isIso_comp_right _ e.hom
    obtain ⟨χ, hχ⟩ := (hbij ⟨e⟩ ⟨Iso.refl _⟩).2 (inv (F.map ψ))
    exact ⟨χ, (hbij ⟨Iso.refl _⟩ ⟨Iso.refl _⟩).1 (by simp [hχ]),
      (hbij ⟨e⟩ ⟨e⟩).1 (by simp [hχ])⟩
  let := adj.rightAdjointCommShift ℤ
  let iψ : a ≅ T.obj₁ := asIso ψ
  let i := isoTriangleOfIso₁₂ _ T (rot_of_distTriang _ hT) hT' iψ (Iso.refl b)
    ((comp_id _).trans hψ)
  let j : N⟦(1 : ℤ)⟧ ≅ G.obj (F.obj b) := Triangle.π₃.mapIso i
  refine ⟨(F.obj b)⟦(-1 : ℤ)⟧, ⟨(shiftFunctor C (-1 : ℤ)).mapIso eb ≪≫
    ((shiftFunctorAdd' C (2 : ℤ) (-1) 1 (by omega)).app _).symm⟩, ⟨?_⟩⟩
  exact ((shiftFunctorZero E ℤ).app N).symm ≪≫
    (shiftFunctorAdd' E (1 : ℤ) (-1) 0 (by omega)).app N ≪≫
    (shiftFunctor E (-1 : ℤ)).mapIso j ≪≫ ((G.commShiftIso (-1 : ℤ)).app (F.obj b)).symm

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {R : D ⥤ E} [R.CommShift ℤ]
  [R.IsTriangulated] {O M : D}

include hs in
/-- If `κ` represents the values of `F` after `R` at `O`, and a morphism from `O` is killed by all
morphisms `O⟦1⟧ ⟶ O`, then its value is compatible. -/
theorem isCompatible_of_forall_comp_eq_zero {a : E} {κ : F.obj a ⟶ F.obj (R.obj O)}
    (hκ : ∀ {N : D} (φ : F.obj a ⟶ F.obj (R.obj N)), ∃ f : O ⟶ N, κ ≫ F.map (R.map f) = φ)
    {f : O ⟶ M} (hf : ∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ f = 0) :
    IsCompatible adj (κ ≫ F.map (R.map f)) := by
  obtain ⟨S⟩ := hs (F.obj (R.obj O))
  -- the defect of compatibility at `O` and its component of degree minus one
  let V₁ : F.obj a ⟶ F.obj (G.obj (F.obj (R.obj O))) := κ ≫ F.map (adj.unit.app (R.obj O))
  let V₂ : F.obj a ⟶ F.obj (G.obj (F.obj (R.obj O))) := F.map (adj.unit.app a) ≫ F.map (G.map κ)
  have h₁ : V₁ ≫ adj.counit.app (F.obj (R.obj O)) = κ := by
    rw [assoc]
    exact (congrArg (κ ≫ ·) (adj.left_triangle_components _)).trans (comp_id _)
  have h₂ : V₂ ≫ adj.counit.app (F.obj (R.obj O)) = κ := by
    rw [assoc]
    refine (congrArg (_ ≫ ·) (adj.counit.naturality κ)).trans ?_
    rw [← assoc]
    exact (congrArg (· ≫ κ) (adj.left_triangle_components _)).trans (id_comp _)
  obtain ⟨V, hV⟩ : ∃ V : F.obj a ⟶ (F.obj (R.obj O))⟦(-1 : ℤ)⟧,
      V ≫ ι.app (F.obj (R.obj O)) = V₁ - V₂ := by
    obtain ⟨V, hV⟩ := KernelFork.IsLimit.lift' S.fIsKernel (V₁ - V₂)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 (h₁.trans h₂.symm)))
    exact ⟨V, hV⟩
  -- it comes from a morphism of degree minus one
  let c : F.obj (R.obj (O⟦(-1 : ℤ)⟧)) ≅ (F.obj (R.obj O))⟦(-1 : ℤ)⟧ :=
    F.mapIso ((R.commShiftIso (-1 : ℤ)).app O) ≪≫ (F.commShiftIso (-1 : ℤ)).app (R.obj O)
  obtain ⟨v, hv⟩ := hκ (V ≫ c.inv)
  have hvf : v ≫ f⟦(-1 : ℤ)⟧' = 0 := by
    let i : shiftFunctor D (-1 : ℤ) ⋙ shiftFunctor D (1 : ℤ) ≅ 𝟭 D :=
      shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [Functor.map_zero, Functor.map_comp, ← cancel_mono (i.hom.app M), assoc, zero_comp]
    refine (congrArg (_ ≫ ·) (i.hom.naturality f)).trans ?_
    rw [← assoc]
    exact hf _
  have hVf : V ≫ (F.map (R.map f))⟦(-1 : ℤ)⟧' = 0 := by
    have hV' : V = κ ≫ F.map (R.map v) ≫ c.hom := by
      rw [← assoc, hv, assoc, c.inv_hom_id, comp_id]
    have hc : c.hom ≫ (F.map (R.map f))⟦(-1 : ℤ)⟧' = F.map (R.map (f⟦(-1 : ℤ)⟧' )) ≫
        F.map ((R.commShiftIso (-1 : ℤ)).hom.app M) ≫
          (F.commShiftIso (-1 : ℤ)).hom.app (R.obj M) := by
      have h₁ := (R.commShiftIso (-1 : ℤ)).hom.naturality f
      have h₂ := (F.commShiftIso (-1 : ℤ)).hom.naturality (R.map f)
      refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
      rw [← assoc]
      refine Eq.trans ?_ (assoc _ _ _)
      refine congrArg (· ≫ (F.commShiftIso (-1 : ℤ)).hom.app (R.obj M)) ?_
      exact (F.map_comp _ _).symm.trans ((congrArg F.map h₁.symm).trans (F.map_comp _ _))
    rw [hV', assoc, assoc, hc, ← assoc (F.map _), ← F.map_comp, ← R.map_comp, hvf, R.map_zero,
      F.map_zero, zero_comp, comp_zero]
  have h₃ : V₁ ≫ F.map (G.map (F.map (R.map f))) = V₂ ≫ F.map (G.map (F.map (R.map f))) := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp, ← hV, assoc]
    refine (congrArg (V ≫ ·) (ι.naturality (F.map (R.map f))).symm).trans ?_
    rw [← assoc, hVf, zero_comp]
  have h₄ : F.map (R.map f) ≫ F.map (adj.unit.app (R.obj M)) =
      F.map (adj.unit.app (R.obj O)) ≫ F.map (G.map (F.map (R.map f))) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (adj.unit.naturality (R.map f))
  rw [IsCompatible, assoc, h₄, ← assoc]
  refine h₃.trans ?_
  rw [assoc, ← F.map_comp, ← G.map_comp]

include hs in
/-- **Classes that pair to zero with loops.**  Let `κ` represent the values of `F` after `R` at
`O`, let `t` be a class of degree two on `A` and let a morphism `f` from `O` to its fibre, not zero
in `A`, be killed by all morphisms `O⟦1⟧ ⟶ O`.  Then `R` takes `t` to zero. -/
theorem map_eq_zero_of_forall_comp_eq_zero {A A₂ : D}
    (hdown : ∀ (a b : E) (i i' : ℤ), i' < i → Nonempty (F.obj a ≅ (F.obj (R.obj A))⟦i⟧) →
      Nonempty (F.obj b ≅ (F.obj (R.obj A))⟦i'⟧) → ∀ φ : a ⟶ b, φ = 0)
    (h₀ : ∀ θ : F.obj (R.obj A) ⟶ F.obj (R.obj A), θ ≠ 0 → IsIso θ)
    (h : ∀ n : ℤ, 0 < n → ∀ θ : F.obj (R.obj A) ⟶ (F.obj (R.obj A))⟦n⟧, θ = 0)
    (hA₂ : Nonempty (A₂ ≅ A⟦(2 : ℤ)⟧)) {κ : F.obj (R.obj A) ⟶ F.obj (R.obj O)}
    (hκ : ∀ N : D, Function.Bijective fun f : O ⟶ N => κ ≫ F.map (R.map f))
    {p : M ⟶ A} {t : A ⟶ A₂} {δ : A₂ ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk p t δ ∈ distTriang D)
    {f : O ⟶ M} (hfp : f ≫ p ≠ 0) (hf : ∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ f = 0) : R.map t = 0 := by
  by_contra ht
  obtain ⟨e⟩ := hA₂
  obtain ⟨Y, ⟨eY⟩, ⟨eN⟩⟩ : ∃ Y : C, Nonempty (Y ≅ (F.obj (R.obj A))⟦(1 : ℤ)⟧) ∧
      Nonempty (R.obj M ≅ G.obj Y) := exists_iso_obj_of_fibre hs hdown h₀ (h 2 two_pos)
    ⟨F.mapIso (R.mapIso e ≪≫ (R.commShiftIso (2 : ℤ)).app A) ≪≫
      (F.commShiftIso (2 : ℤ)).app (R.obj A)⟩ (R.map_distinguished _ hT) ht
  have := adj.right_adjoint_additive
  have h₁ := ((isCompatible_of_forall_comp_eq_zero hs (fun φ => (hκ _).2 φ) hf).comp_map
    eN.hom).eq_zero fun θ => by
      rw [← cancel_mono eY.hom, zero_comp]
      exact h 1 one_pos _
  have h₂ : κ ≫ F.map (R.map f) = κ ≫ F.map (R.map 0) := by
    rw [← cancel_mono (F.map eN.hom), R.map_zero, F.map_zero, comp_zero, zero_comp]
    exact h₁
  exact hfp (by rw [(hκ _).1 h₂, zero_comp])

end SatakeTheory.Tori
