import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures along equivalences that keep shifts of objects

Let `E` be an equivalence of categories between triangulated categories that commutes with shifts
on objects.  A t-structure on the source then gives one on the target: no triangle has to be kept by
`E`, since the truncations of an object are detected by morphisms.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_of_equivalence`: the statement.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.CoarseFunctor

/-- A morphism to the suspension of an object is zero if its composite with a suspended morphism is
and no morphism from the desuspended source is killed by that morphism. -/
theorem eq_zero_of_comp_shift {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] {X Y Z : D} (f : Y ⟶ Z)
    (h : ∀ b : X⟦(-1 : ℤ)⟧ ⟶ Y, b ≫ f = 0 → b = 0) (a : X ⟶ Y⟦(1 : ℤ)⟧)
    (ha : a ≫ f⟦(1 : ℤ)⟧' = 0) : a = 0 := by
  let s := shiftFunctorCompIsoId D (1 : ℤ) (-1) (by omega)
  have h₀ := h (a⟦(-1 : ℤ)⟧' ≫ s.hom.app Y) (by
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) (s.hom.naturality f).symm).trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) ((shiftFunctor D (-1 : ℤ)).map_comp a _).symm).trans ?_
    rw [ha, Functor.map_zero, zero_comp])
  refine (shiftFunctor D (-1 : ℤ)).map_injective (((cancel_mono (s.hom.app Y)).1 ?_).trans
    (Functor.map_zero _ _ _).symm)
  rw [h₀, zero_comp]

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- The cone of the image of a truncation is coconnective. -/
theorem isGE_of_distTriang_map (t : TStructure C) (E : C ⥤ D) [E.IsEquivalence]
    (hE : ∀ K : C, Nonempty (E.obj (K⟦(-1 : ℤ)⟧) ≅ (E.obj K)⟦(-1 : ℤ)⟧)) {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang C) (hZ : t.IsGE Z 1)
    {Q : D} {q : E.obj Y ⟶ Q} {d : Q ⟶ (E.obj X)⟦(1 : ℤ)⟧}
    (h : Triangle.mk (E.map f) q d ∈ distTriang D) {K : C} (e : E.obj K ≅ Q) : t.IsGE K 1 := by
  have : E.Additive := Functor.additive_of_preserves_binary_products E
  rw [t.isGE_iff_orthogonal 0 1 rfl]
  intro P a hP
  refine E.map_injective ((cancel_mono e.hom).1 ?_)
  rw [E.map_zero, zero_comp]
  have h₀ : (E.map a ≫ e.hom) ≫ d = 0 := by
    refine eq_zero_of_comp_shift (E.map f) (fun b hb => ?_) _ ?_
    · obtain ⟨i⟩ := hE P
      obtain ⟨b', hb'⟩ := E.map_surjective (i.hom ≫ b)
      have h₁ : b' ≫ f = 0 := E.map_injective (by
        rw [E.map_comp, hb', Category.assoc, hb, comp_zero, E.map_zero])
      obtain ⟨c, hc⟩ : ∃ c : P⟦(-1 : ℤ)⟧ ⟶ Z⟦(-1 : ℤ)⟧, b' = c ≫ _ :=
        Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) b' h₁
      have := t.isLE_shift P 0 (-1) 1
      have := t.isGE_shift Z 1 (-1) 2
      have h₂ : b' = 0 := hc.trans ((congrArg (· ≫ _) (t.zero c 1 2)).trans zero_comp)
      rw [← cancel_epi i.hom, ← hb', h₂, E.map_zero, comp_zero]
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₃₁ _ h)).trans comp_zero
  obtain ⟨b, hb⟩ : ∃ b : E.obj P ⟶ E.obj Y, E.map a ≫ e.hom = b ≫ q :=
    Triangle.coyoneda_exact₃ _ h _ h₀
  obtain ⟨b', rfl⟩ := E.map_surjective b
  obtain ⟨r, rfl⟩ : ∃ r : P ⟶ X, b' = r ≫ f :=
    Triangle.coyoneda_exact₂ _ hT b' (t.zero (b' ≫ g) 0 1)
  rw [hb, E.map_comp, Category.assoc, show E.map f ≫ q = 0 from comp_distTriang_mor_zero₁₂ _ h,
    comp_zero]

/-- **A t-structure along an equivalence** that commutes with shifts on objects. -/
theorem exists_tStructure_of_equivalence (t : TStructure C) (E : C ⥤ D) [E.IsEquivalence]
    (hE : ∀ (K : C) (n : ℤ), Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧)) :
    ∃ t' : TStructure D, ∀ (K : C) (n : ℤ),
      (t'.le n (E.obj K) ↔ t.le n K) ∧ (t'.ge n (E.obj K) ↔ t.ge n K) := by
  have hs (M : D) (n : ℤ) : Nonempty (E.inv.obj (M⟦n⟧) ≅ (E.inv.obj M)⟦n⟧) := by
    obtain ⟨i⟩ := hE (E.inv.obj M) n
    exact ⟨E.inv.mapIso ((shiftFunctor D n).mapIso (E.asEquivalence.counitIso.app M).symm ≪≫
      i.symm) ≪≫ (E.asEquivalence.unitIso.app _).symm⟩
  let t' : TStructure D :=
    { le n := (t.le n).inverseImage E.inv
      ge n := (t.ge n).inverseImage E.inv
      le_isClosedUnderIsomorphisms n := inferInstance
      ge_isClosedUnderIsomorphisms n := inferInstance
      le_shift n a n' h M hM := (t.le n').prop_of_iso (hs M a).some.symm
        (t.le_shift n a n' h _ hM)
      ge_shift n a n' h M hM := (t.ge n').prop_of_iso (hs M a).some.symm
        (t.ge_shift n a n' h _ hM)
      zero' M N f hM hN := E.inv.map_injective ((t.zero' _ hM hN).trans (t.zero' _ hM hN).symm)
      le_zero_le M hM := t.le_zero_le _ hM
      ge_one_le M hM := t.ge_one_le _ hM
      exists_triangle_zero_one M := by
        obtain ⟨X, Y, hX, hY, f, g, δ, hT⟩ := t.exists_triangle_zero_one (E.objPreimage M)
        obtain ⟨Q, q, d, h⟩ := distinguished_cocone_triangle (E.map f)
        let e := E.asEquivalence.counitIso.app Q
        have hQ := isGE_of_distTriang_map t E (fun K => hE K _) hT ⟨hY⟩ h e
        let i := E.objObjPreimageIso M
        exact ⟨E.obj X, Q, (t.le 0).prop_of_iso (E.asEquivalence.unitIso.app X) hX, hQ.ge,
          E.map f ≫ i.hom, i.inv ≫ q, d, isomorphic_distinguished _ h _
            (Triangle.isoMk _ _ (Iso.refl _) i.symm (Iso.refl _) (by simp [Triangle.mk])
              (by simp [Triangle.mk]) (by simp [Triangle.mk]))⟩ }
  exact ⟨t', fun K n => ⟨(t.le n).prop_iff_of_iso (E.asEquivalence.unitIso.app K).symm,
    (t.ge n).prop_iff_of_iso (E.asEquivalence.unitIso.app K).symm⟩⟩

end SatakeTheory.CoarseFunctor
