import Canon.Lemmas.MainEquivalence.Action.KernelReduction

/-!
# Orthogonal parts with respect to the kernel of a functor

Let `c` be an exact functor that preserves coproducts and has a left adjoint, with compactly
generated target.  Each object of its source has a part in the kernel of `c`.  Functors keep these
parts, naturally in parameters, if they agree with functors of the targets, along `c` and along the
left adjoints.

## Main results

* `CategoryTheory.Triangulated.leftOrthogonal_kernel`: what is orthogonal to the kernel.
* `CategoryTheory.Triangulated.exists_isLocalisation_kernel`: parts in the kernel.
* `CategoryTheory.Triangulated.nonempty_whiskering_iso`, with
  `CategoryTheory.Triangulated.nonempty_kernelPart_iso`: functors that keep them.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

namespace CategoryTheory.Triangulated

variable {D D' : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category* D'] [Preadditive D']
  [HasShift D' ℤ] [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

/-- **Exact functors keep orthogonal parts**, naturally in parameters, if they keep the two
subcategories and their orthogonals. -/
theorem IsLocalisation.nonempty_whiskering_iso {T : ObjectProperty D} {T' : ObjectProperty D'}
    [T'.IsTriangulated] [T'.IsClosedUnderIsomorphisms] {ℓ : D ⥤ D} {u : 𝟭 D ⟶ ℓ}
    (h : IsLocalisation T u) {ℓ' : D' ⥤ D'} {u' : 𝟭 D' ⟶ ℓ'} (h' : IsLocalisation T' u')
    {K : Type*} [Category* K] (F : K ⥤ D ⥤ D') [∀ i, (F.obj i).CommShift ℤ]
    [∀ i, (F.obj i).IsTriangulated] (hT : ∀ i, T ≤ T'.inverseImage (F.obj i))
    (hT' : ∀ i, T.rightOrthogonal ≤ T'.rightOrthogonal.inverseImage (F.obj i)) :
    Nonempty (F ⋙ (Functor.whiskeringRight _ _ _).obj ℓ' ≅
      F ⋙ (Functor.whiskeringLeft _ _ _).obj ℓ) := by
  let α := Functor.whiskerRight (Functor.whiskerLeft F ((Functor.whiskeringLeft D D D').map u))
    ((Functor.whiskeringRight D D' D').obj ℓ')
  let β := Functor.whiskerLeft (F ⋙ (Functor.whiskeringLeft D D D').obj ℓ)
    ((Functor.whiskeringRight D D' D').map u')
  have hα (i : K) (X) : IsIso ((α.app i).app X) :=
    h'.isIso_map ((T'.inverseImage_trW_iff (F.obj i) _).1 (ObjectProperty.trW_monotone (hT i) _
      (h.trW_app X)))
  have hβ (i : K) (X) : IsIso ((β.app i).app X) :=
    h'.isIso_app (hT' i _ (h.rightOrthogonal_obj X))
  have hα' (i : K) : IsIso (α.app i) := NatIso.isIso_of_isIso_app _
  have hβ' (i : K) : IsIso (β.app i) := NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app α
  have := NatIso.isIso_of_isIso_app β
  exact ⟨asIso α ≪≫ (asIso β).symm⟩

/-- A map to an orthogonal object with cone in the subcategory identifies it with the orthogonal
part. -/
theorem IsLocalisation.nonempty_iso {T : ObjectProperty D} [T.IsTriangulated] {ℓ : D ⥤ D}
    {u : 𝟭 D ⟶ ℓ} (h : IsLocalisation T u) {X Z : D} {f : X ⟶ Z} (hf : T.trW f)
    (hZ : T.rightOrthogonal Z) : Nonempty (ℓ.obj X ≅ Z) :=
  have := h.isIso_map hf
  have := h.isIso_app hZ
  ⟨asIso (ℓ.map f) ≪≫ (asIso (u.app Z)).symm⟩

/-- What is left orthogonal to a subcategory is localizing. -/
theorem isLocalizing_leftOrthogonal (P : ObjectProperty D) [P.IsStableUnderShift ℤ] :
    P.leftOrthogonal.IsLocalizing.{w} where
  toIsTriangulated := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  isClosedUnderCoproducts _ := ⟨fun _ ⟨p⟩ _ _ hY => p.isColimit.hom_ext fun j =>
    (p.prop_diag_obj j _ hY).trans comp_zero.symm⟩

variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [HasShift C ℤ] [Preadditive C']
  [HasShift C' ℤ] {c : D ⥤ C} {e : C ⥤ D} (adj : e ⊣ c) [c.CommShift ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [c.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) c] [IsTriangulated D] [HasCoproducts.{w} D]
  [LocallySmall.{w} D] [HasCoproducts.{w} C] {ι : Type w} {G : ι → C}
  (hc : ∀ i, factorsFiniteSums.{w} C (G i))
  (hG : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)

include adj hc hG in
/-- **What is orthogonal to the kernel** is what the values of the left adjoint generate. -/
theorem leftOrthogonal_kernel : c.kernel.leftOrthogonal = localizing fun i => e.obj (G i) := by
  have := isLocalizing_kernel.{w} c
  have := isLocalizing_leftOrthogonal.{w} c.kernel
  refine le_antisymm (le_localizing _ (fun i => ?_) _ (fun i Y f hY => ?_) fun Z hZ h => ?_)
    (localizing_le _ _ fun i Y f hY => ?_)
  · exact (factorsFiniteSums.{w} D).prop_of_iso ((shiftFunctorZero D ℤ).app _)
      (factorsFiniteSums_shift_of_universal c _ (adj.isUniversalArrowTo_unit (G i)) (n := 0)
        ((factorsFiniteSums.{w} C).prop_of_iso ((shiftFunctorZero C ℤ).app _).symm (hc i)))
  · exact (adj.homEquiv _ _).injective (hY.eq_of_tgt _ _)
  · exact (IsZero.iff_id_eq_zero _).2 (hZ (𝟙 Z) ((rightOrthogonal_leftAdjoint_iff adj hG Z).1
      ((rightOrthogonal_localizing_iff _ Z).2 h)))
  · exact (adj.homEquiv _ _).injective (hY.eq_of_tgt _ _)

include adj hc hG in
/-- The kernel is its own double orthogonal. -/
theorem rightOrthogonal_leftOrthogonal_kernel :
    c.kernel.leftOrthogonal.rightOrthogonal = c.kernel := by
  rw [leftOrthogonal_kernel adj hc hG]
  exact funext fun Z => propext (rightOrthogonal_leftAdjoint_iff adj hG Z)

include adj hc hG in
/-- **Parts in the kernel** of an exact functor form an exact functor that preserves coproducts. -/
theorem exists_isLocalisation_kernel :
    ∃ (ℓ : D ⥤ D) (u : 𝟭 D ⟶ ℓ) (_ : ℓ.CommShift ℤ), ℓ.IsTriangulated ∧
      (∀ J : Type w, PreservesColimitsOfShape (Discrete J) ℓ) ∧
      IsLocalisation c.kernel.leftOrthogonal u := by
  have := isLocalizing_kernel.{w} c
  have h := hasLocalTriangles_leftAdjoint adj hc
  rw [← leftOrthogonal_kernel adj hc hG] at h
  have (J : Type w) : c.kernel.leftOrthogonal.rightOrthogonal.IsClosedUnderColimitsOfShape
      (Discrete J) := by
    rw [rightOrthogonal_leftOrthogonal_kernel adj hc hG]
    infer_instance
  exact h.exists_isLocalisation

include adj hc hG in
/-- **Functors keep the parts in the kernels** of two exact functors, naturally in parameters, if
they agree with functors of the targets, along the two functors and along their left adjoints. -/
theorem nonempty_whiskering_iso [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
    [Pretriangulated C'] {c' : D' ⥤ C'} {e' : C' ⥤ D'} (adj' : e' ⊣ c') [c'.CommShift ℤ]
    [c'.IsTriangulated] {ℓ : D ⥤ D} {u : 𝟭 D ⟶ ℓ} (h : IsLocalisation c.kernel.leftOrthogonal u)
    {ℓ' : D' ⥤ D'} {u' : 𝟭 D' ⟶ ℓ'} (h' : IsLocalisation c'.kernel.leftOrthogonal u')
    {K : Type*} [Category* K] (F : K ⥤ D ⥤ D') [∀ i, (F.obj i).CommShift ℤ]
    [∀ i, (F.obj i).IsTriangulated]
    [∀ i (J : Type w), PreservesColimitsOfShape (Discrete J) (F.obj i)]
    (hF : ∀ i, ∃ τ : C ⥤ C', τ.PreservesZeroMorphisms ∧ Nonempty (F.obj i ⋙ c' ≅ c ⋙ τ) ∧
      Nonempty (τ ⋙ e' ≅ e ⋙ F.obj i)) :
    Nonempty (F ⋙ (Functor.whiskeringRight _ _ _).obj ℓ' ≅
      F ⋙ (Functor.whiskeringLeft _ _ _).obj ℓ) := by
  have := isTriangulated_kernel c'
  refine h.nonempty_whiskering_iso h' F (fun i => ?_) fun i X hX Y f hY => ?_
  · obtain ⟨τ, -, -, ⟨a⟩⟩ := hF i
    have := isLocalizing_leftOrthogonal.{w} c'.kernel
    have := c'.kernel.leftOrthogonal.isLocalizing_inverseImage (F.obj i)
    rw [leftOrthogonal_kernel adj hc hG]
    refine localizing_le _ _ fun j => (c'.kernel.leftOrthogonal).prop_of_iso (a.app (G j))
      fun Y f hY => (adj'.homEquiv _ _).injective (hY.eq_of_tgt _ _)
  · obtain ⟨τ, _, ⟨a⟩, -⟩ := hF i
    rw [rightOrthogonal_leftOrthogonal_kernel adj hc hG] at hX
    exact hY f (((τ.map_isZero hX).of_iso (a.app X)))

include adj hc hG in
/-- **A functor keeps the parts in the kernels** of two exact functors if it agrees with a functor
of the targets, along the two functors and along their left adjoints. -/
theorem nonempty_kernelPart_iso [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
    [Pretriangulated C'] {c' : D' ⥤ C'} {e' : C' ⥤ D'} (adj' : e' ⊣ c') [c'.CommShift ℤ]
    [c'.IsTriangulated] {ℓ : D ⥤ D} {u : 𝟭 D ⟶ ℓ} (h : IsLocalisation c.kernel.leftOrthogonal u)
    {ℓ' : D' ⥤ D'} {u' : 𝟭 D' ⟶ ℓ'} (h' : IsLocalisation c'.kernel.leftOrthogonal u')
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {τ : C ⥤ C'} [τ.PreservesZeroMorphisms]
    (a : F ⋙ c' ≅ c ⋙ τ) (b : τ ⋙ e' ≅ e ⋙ F) : Nonempty (F ⋙ ℓ' ≅ ℓ ⋙ F) := by
  let K : Discrete PUnit.{1} ⥤ D ⥤ D' := Functor.fromPUnit F
  let _ (i) : (K.obj i).CommShift ℤ := ‹F.CommShift ℤ›
  have _ (i) : (K.obj i).IsTriangulated := ‹F.IsTriangulated›
  have _ (i) (J : Type w) : PreservesColimitsOfShape (Discrete J) (K.obj i) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) F)
  obtain ⟨v⟩ := nonempty_whiskering_iso adj hc hG adj' h h' K fun _ => ⟨τ, ‹_›, ⟨a⟩, ⟨b⟩⟩
  exact ⟨v.app ⟨⟨⟩⟩⟩

end CategoryTheory.Triangulated
