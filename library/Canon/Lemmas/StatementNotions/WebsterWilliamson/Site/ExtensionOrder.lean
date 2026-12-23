import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Purity

/-!
# The order of iterated extensions

Complexes of sheaves on a quotient stack are extended, one after the other, from the open substacks
where semi-invariant functions are invertible: some by zero, some by the derived direct image. Two
extensions of the same kind commute. If the functions are smooth coordinates of each other's zeros,
then all extensions of a constant sheaf commute, because purity is natural.

## Main results

* `WebsterWilliamson.QuotientStack.nonempty_extension_false_comm_iso`,
  `WebsterWilliamson.QuotientStack.nonempty_extension_true_comm_iso`: extensions of the same kind.
* `WebsterWilliamson.QuotientStack.nonempty_foldr_iso_of_perm`: extensions of a constant sheaf.
-/

open CategoryTheory Limits DerivedCategory StatementNotions WebsterWilliamson Pretriangulated

noncomputable section

namespace StatementNotions.WebsterWilliamson.IsLocalisation

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)

include h

theorem isIso_app {X : D} (hX : IsZero (C.obj X)) : IsIso (τ.app X) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hX

variable (W : D ⥤ D) [W.CommShift ℤ] [W.IsTriangulated]

theorem isIso_map_app {X : D} (hX : IsZero (W.obj (C.obj X))) : IsIso (W.map (τ.app X)) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Triangle.isZero₃_iff_isIso₁ _ (W.map_distinguished _ hδ)).1 hX

variable [A.CommShift ℤ] [A.IsTriangulated]

/-- A functor commutes with the first functor of a localisation at an object. -/
theorem nonempty_comm_iso {X : D} (h₁ : IsZero (C.obj (W.obj (A.obj X))))
    (h₂ : IsZero (A.obj (W.obj (C.obj X)))) : Nonempty (W.obj (A.obj X) ≅ A.obj (W.obj X)) := by
  have := h.isIso_app h₁
  have : IsIso (A.map (W.map (τ.app X))) := h.isIso_map_app (W ⋙ A) h₂
  exact ⟨(asIso (τ.app (W.obj (A.obj X)))).symm ≪≫ asIso (A.map (W.map (τ.app X)))⟩

/-- A functor commutes with the first functor of a localisation. -/
theorem nonempty_comp_comm_iso (h₁ : ∀ X, IsZero (C.obj (W.obj (A.obj X))))
    (h₂ : ∀ X, IsZero (A.obj (W.obj (C.obj X)))) : Nonempty (A ⋙ W ≅ W ⋙ A) := by
  let t : A ⋙ W ⋙ A ⟶ A ⋙ W := Functor.whiskerLeft (A ⋙ W) τ
  let t' : A ⋙ W ⋙ A ⟶ W ⋙ A := Functor.whiskerRight τ (W ⋙ A)
  have (X : D) : IsIso (t.app X) := h.isIso_app (h₁ X)
  have (X : D) : IsIso (t'.app X) := h.isIso_map_app (W ⋙ A) (h₂ X)
  have := NatIso.isIso_of_isIso_app t
  have := NatIso.isIso_of_isIso_app t'
  exact ⟨(asIso t).symm ≪≫ asIso t'⟩

omit [A.CommShift ℤ] [A.IsTriangulated] [W.CommShift ℤ] [W.IsTriangulated] in
/-- A condition for the second functor of a localisation to keep the values of the first functor of
another one. -/
theorem isZero_obj_obj [C.CommShift ℤ] [C.IsTriangulated] {K U : D ⥤ D} [K.CommShift ℤ]
    [K.IsTriangulated] {κ : K ⟶ 𝟭 D} {ε : 𝟭 D ⟶ U} (hK : IsLocalisation κ ε) {Y Y' : D} (f : Y ⟶ Y')
    (hY' : IsZero (A.obj Y')) [IsIso (C.map f)] [IsIso (C.map (K.map f))] :
    IsZero (C.obj (U.obj (A.obj Y))) := by
  obtain ⟨δ, hδ⟩ := h.1 Y
  obtain ⟨δ', hδ'⟩ := h.1 Y'
  obtain ⟨ω, hω⟩ := hK.1 (A.obj Y)
  have : IsIso (η.app Y') := (Triangle.isZero₁_iff_isIso₂ _ hδ').1 hY'
  have h₀ : η.app Y = f ≫ η.app Y' ≫ inv (C.map f) :=
    ((IsIso.eq_comp_inv _).2 (η.naturality f).symm).trans (Category.assoc _ _ _)
  have h₁ : (K ⋙ C).map (η.app Y) =
      C.map (K.map f) ≫ (K ⋙ C).map (η.app Y' ≫ inv (C.map f)) := by
    rw [h₀]
    exact (K ⋙ C).map_comp _ _
  have h₂ : IsIso ((K ⋙ C).map (η.app Y)) := h₁ ▸ inferInstance
  have h₃ : IsZero (C.obj (K.obj (A.obj Y))) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((K ⋙ C).map_distinguished _ hδ)).2 h₂
  exact Triangle.isZero₃_of_isZero₁₂ _ (C.map_distinguished _ hω) h₃ (h.2.2 Y)

end StatementNotions.WebsterWilliamson.IsLocalisation

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (a b : SemiInvariant S)

variable (F R) in
/-- The restriction of complexes to the zeros of a semi-invariant function. -/
abbrev zeroPart : Plus (WeilSheaf S F R) ⥤ Plus (WeilSheaf S F R) :=
  (cokernel (extensionByZeroAdjunction F R a.openPart).counit).rightDerivedFunctorPlus

instance (s : Bool) : (extension F R a.openPart s).CommShift ℤ := match s with
  | true => (restriction F R a.openPart ⋙ directImage F R a.openPart).rightDerivedPlusCommShift
  | false => (restriction F R a.openPart ⋙ extensionByZero F R a.openPart).rightDerivedPlusCommShift

instance (s : Bool) : (extension F R a.openPart s).IsTriangulated := match s with
  | true => (restriction F R a.openPart ⋙
      directImage F R a.openPart).isTriangulated_rightDerivedFunctorPlus
  | false => (restriction F R a.openPart ⋙
      extensionByZero F R a.openPart).isTriangulated_rightDerivedFunctorPlus

variable {b} in
theorem isZero_zeroPart_extension {X : Plus (WeilSheaf S F R)}
    (h : IsZero ((zeroPart F R b).obj X)) :
    IsZero ((zeroPart F R b).obj ((extension F R a.openPart false).obj X)) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R b.openPart)
    (restrictionAdjunction F R b.openPart)
  rw [isZero_rightDerived_iff] at h ⊢
  exact fun n ↦ isZero_homology_extension (extensionByZeroAdjunction F R a.openPart)
    (restrictionAdjunction F R a.openPart) (h n)

variable {b} in
theorem isZero_extension_extension {X : Plus (WeilSheaf S F R)}
    (h : IsZero ((extension F R b.openPart false).obj X)) :
    IsZero ((extension F R b.openPart false).obj ((extension F R a.openPart false).obj X)) := by
  refine (isZero_extension_iff (extensionByZeroAdjunction F R b.openPart)
    (restrictionAdjunction F R b.openPart) _).2
    fun n ↦ isZero_homology_extension (extensionByZeroAdjunction F R a.openPart)
      (restrictionAdjunction F R a.openPart) ?_
  exact (isZero_extension_iff (extensionByZeroAdjunction F R b.openPart)
    (restrictionAdjunction F R b.openPart) _).1 h n

variable (F R) in
theorem nonempty_extension_false_comm_iso :
    Nonempty (extension F R b.openPart false ⋙ extension F R a.openPart false ≅
      extension F R a.openPart false ⋙ extension F R b.openPart false) :=
  have h := isLocalisation_extension (extensionByZeroAdjunction F R b.openPart)
    (restrictionAdjunction F R b.openPart)
  h.nonempty_comp_comm_iso (A := extension F R b.openPart false) (extension F R a.openPart false)
    (fun X ↦ isZero_zeroPart_extension a (h.2.2 X)) fun X ↦ isZero_extension_extension a (h.2.1 X)

variable (F R) in
theorem nonempty_extension_true_comm_iso :
    Nonempty (extension F R b.openPart true ⋙ extension F R a.openPart true ≅
      extension F R a.openPart true ⋙ extension F R b.openPart true) := by
  let e (c : SemiInvariant S) : extension F R c.openPart false ⊣ extension F R c.openPart true :=
    openExtensionAdjunction (extensionByZeroAdjunction F R c.openPart)
      (restrictionAdjunction F R c.openPart)
  obtain ⟨i⟩ := nonempty_extension_false_comm_iso F R a b
  exact ⟨(((e a).comp (e b)).ofNatIsoLeft i.symm).rightAdjointUniq ((e b).comp (e a))⟩

/-- A direct image does not see the complement of another open substack. -/
theorem isZero_extension_directImage_zeroPart (X : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R b.openPart false).obj
      ((extension F R a.openPart true).obj ((zeroPart F R b).obj X))) := by
  obtain ⟨-, -, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso
    (extensionByZeroAdjunction F R b.openPart) (restrictionAdjunction F R b.openPart)
  obtain ⟨i⟩ := nonempty_extension_true_comm_iso F R a b
  let Y := (zeroPart F R b).obj X
  have h : IsZero ((extension F R b.openPart true).obj Y) :=
    isZero_directImage_closed (extensionByZeroAdjunction F R b.openPart)
      (restrictionAdjunction F R b.openPart) X
  exact ((extension F R b.openPart false).map_isZero
    (((extension F R a.openPart true).map_isZero h).of_iso
    (i.app Y).symm)).of_iso (e.app ((extension F R a.openPart true).obj Y)).symm

/-- An extension by zero and a direct image commute if the direct image of the extension by zero is
an extension by zero. -/
theorem nonempty_extension_iso_of_isZero {X : Plus (WeilSheaf S F R)} (h : IsZero
    ((zeroPart F R b).obj ((extension F R a.openPart true).obj
      ((extension F R b.openPart false).obj X)))) :
    Nonempty ((extension F R a.openPart true).obj ((extension F R b.openPart false).obj X) ≅
      (extension F R b.openPart false).obj ((extension F R a.openPart true).obj X)) :=
  (isLocalisation_extension (extensionByZeroAdjunction F R b.openPart)
    (restrictionAdjunction F R b.openPart)).nonempty_comm_iso (A := extension F R b.openPart false)
      (extension F R a.openPart true) h (isZero_extension_directImage_zeroPart a b X)


section Constant

variable {Z Z' : Set (SemiInvariant S)} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable {a b}

theorem isIso_zeroPart_map (h : Z ⊆ Z') (hb : Z' = insert b Z) (n : ℤ) :
    IsIso ((zeroPart F ℤ_[ℓ] b).map
      ((Plus.singleFunctor _ 0).map (constantRestriction F ℓ h n))) := by
  subst hb
  exact isIso_map_single _ (restrictionAdjunction F ℤ_[ℓ] b.openPart)
    (isIso_cokernel_map (F := F) _ (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-n))) Z b)

/-- The extension by zero of a constant sheaf has a direct image from the complement of the zeros of
a smooth coordinate that is an extension by zero. -/
theorem isZero_zeroPart_constantSheaf [IsAlgClosed F] (ha : ∀ p : Chart S F,
      EtaleCohomology.IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (a.value p.point)))
    (ha' : ∀ p : Chart S F, EtaleCohomology.IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (insert b Z)) (a.value p.point))) (n : ℤ) :
    IsZero ((zeroPart F ℤ_[ℓ] b).obj ((extension F ℤ_[ℓ] a.openPart true).obj
      ((extension F ℤ_[ℓ] b.openPart
      false).obj ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z n))))) := by
  let C := zeroPart F ℤ_[ℓ] b
  let K := (kernel (restrictionAdjunction F ℤ_[ℓ] a.openPart).unit).rightDerivedFunctorPlus
  let _ (G : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSheaf S F ℤ_[ℓ]) [G.Additive] := G.rightDerivedPlusCommShift
  have (G : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSheaf S F ℤ_[ℓ]) [G.Additive] :=
    G.isTriangulated_rightDerivedFunctorPlus
  let ρ := (Plus.singleFunctor _ 0).map (constantRestriction F ℓ (Set.subset_insert b Z) n)
  have h₁ : IsIso (C.map ρ) := isIso_zeroPart_map (Set.subset_insert b Z) rfl n
  have h₂ : IsIso (C.map (K.map ρ)) := by
    obtain ⟨e, he⟩ := exists_support_constantSheaf_iso F a ℓ n
    have h := he Z (insert b Z) (Set.subset_insert b Z) ha ha'
    let ρ' := (Plus.singleFunctor _ 0).map
      (constantRestriction F ℓ (Set.insert_subset_insert (a := a) (Set.subset_insert b Z)) (n - 1))
    have h₃ : IsIso (C.map ρ') := isIso_zeroPart_map _ (Set.insert_comm a b Z) _
    have h₄ : IsIso (C.map ((shiftFunctor _ (-2 : ℤ)).map ρ')) :=
      (NatIso.isIso_map_iff (C.commShiftIso (-2 : ℤ)) ρ').2
        (inferInstanceAs (IsIso ((shiftFunctor _ (-2 : ℤ)).map (C.map ρ'))))
    have h₅ : K.map ρ = ((e Z ha).hom ≫ (shiftFunctor _ (-2 : ℤ)).map ρ') ≫ (e _ ha').inv :=
      (Iso.eq_comp_inv _).2 h
    rw [h₅, C.map_comp, C.map_comp]
    infer_instance
  exact (isLocalisation_extension (extensionByZeroAdjunction F ℤ_[ℓ] b.openPart)
    (restrictionAdjunction F ℤ_[ℓ] b.openPart)).isZero_obj_obj (isLocalisation_directImage
      (extensionByZeroAdjunction F ℤ_[ℓ] a.openPart) (restrictionAdjunction F ℤ_[ℓ] a.openPart)) ρ
        ((isZero_extension_iff (extensionByZeroAdjunction F ℤ_[ℓ] b.openPart)
          (restrictionAdjunction F ℤ_[ℓ] b.openPart) _).2 (isZero_restriction_single b
            (isZero_restriction _ _ b (Set.mem_insert b Z))))

variable {ι : Type*} {c : ι → SemiInvariant S} {s : ι → Bool}

section

variable (W : Plus (WeilSheaf S F ℤ_[ℓ]) ⥤ Plus (WeilSheaf S F ℤ_[ℓ])) [W.CommShift ℤ]
  [W.IsTriangulated]

/-- A functor that kills the constant sheaves on the zeros of a function kills the extensions from
its complement. -/
theorem isZero_obj_extension [IsAlgClosed F] (ha : ∀ p : Chart S F,
      EtaleCohomology.IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (a.value p.point)))
    (h : ∀ n, IsZero (W.obj ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z n))))
    (h' : ∀ n, IsZero (W.obj ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (insert a Z) n))))
    (t : Bool) (n : ℤ) : IsZero (W.obj ((extension F ℤ_[ℓ] a.openPart t).obj
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z n)))) := by
  let Y := (Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z n)
  cases t
  · obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F ℤ_[ℓ] a.openPart)
      (restrictionAdjunction F ℤ_[ℓ] a.openPart)).1 Y
    have h₁ := isIso_zeroPart_map (F := F) (ℓ := ℓ) (Set.subset_insert a Z) rfl n
    have h₂ := isIso_app_single (extensionByZeroAdjunction F ℤ_[ℓ] a.openPart)
      (restrictionAdjunction F ℤ_[ℓ] a.openPart) (X := constantSheaf F ℓ (insert a Z) n)
      (isIso_cokernel_π_app _ _ a (Set.mem_insert a Z))
    exact Triangle.isZero₁_of_isZero₂₃ _ (W.map_distinguished _ hδ) (h n)
      ((h' n).of_iso (W.mapIso (@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm)))
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F ℤ_[ℓ] a.openPart)
      (restrictionAdjunction F ℤ_[ℓ] a.openPart)).1 Y
    obtain ⟨e, -⟩ := exists_support_constantSheaf_iso F a ℓ n
    exact Triangle.isZero₃_of_isZero₁₂ _ (W.map_distinguished _ hδ)
      (((shiftFunctor _ (-2 : ℤ)).map_isZero (h' (n - 1))).of_iso
        (W.mapIso (e Z ha) ≪≫ (W.commShiftIso (-2 : ℤ)).app _)) (h n)

variable (hc : ∀ (Z : Finset ι) (i : ι), i ∉ Z → ∀ p : Chart S F,
  EtaleCohomology.IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Z)) ((c i).value p.point)))

include hc

/-- A functor that kills the constant sheaves on all intersections of the zeros of some functions
kills their iterated extensions. -/
theorem isZero_obj_foldr [IsAlgClosed F] {L : List ι} (hL : L.Nodup)
    (h : ∀ Z : Finset ι, (∀ i ∈ Z, i ∈ L) → ∀ n,
      IsZero (W.obj ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (c '' Z) n)))) (n : ℤ) :
    IsZero (W.obj (L.foldr (fun i ↦ (extension F ℤ_[ℓ] (c i).openPart (s i)).obj)
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ n)))) := by
  classical
  induction L generalizing W with
  | nil => simpa using h ∅ (by simp) n
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    refine ih (extension F ℤ_[ℓ] (c i).openPart (s i) ⋙ W) hL fun Z hZ n ↦ ?_
    refine isZero_obj_extension W (hc Z i fun h ↦ hi (hZ i h))
      (h Z fun j hj ↦ List.mem_cons_of_mem _ (hZ j hj)) ?_ (s i) n
    rw [← Set.image_insert_eq, ← Finset.coe_insert]
    exact h _ fun j hj ↦ List.mem_cons.2 ((Finset.mem_insert.1 hj).imp_right (hZ j))

end

variable (hc : ∀ (Z : Finset ι) (i : ι), i ∉ Z → ∀ p : Chart S F,
  EtaleCohomology.IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Z)) ((c i).value p.point)))

include hc

/-- An extension by zero and a direct image of an iterated extension commute. -/
theorem nonempty_extension_foldr_iso [IsAlgClosed F] {i j : ι} {L : List ι}
    (hL : (i :: j :: L).Nodup) (n : ℤ) :
    let X := L.foldr (fun i ↦ (extension F ℤ_[ℓ] (c i).openPart (s i)).obj)
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ n))
    Nonempty ((extension F ℤ_[ℓ] (c i).openPart true).obj
      ((extension F ℤ_[ℓ] (c j).openPart false).obj X) ≅
      (extension F ℤ_[ℓ] (c j).openPart false).obj
        ((extension F ℤ_[ℓ] (c i).openPart true).obj X)) := by
  classical
  obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
  obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
  let _ (G : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSheaf S F ℤ_[ℓ]) [G.Additive] := G.rightDerivedPlusCommShift
  have (G : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSheaf S F ℤ_[ℓ]) [G.Additive] :=
    G.isTriangulated_rightDerivedFunctorPlus
  refine nonempty_extension_iso_of_isZero _ _
    (isZero_obj_foldr (extension F ℤ_[ℓ] (c j).openPart false ⋙
    extension F ℤ_[ℓ] (c i).openPart true ⋙ zeroPart F ℤ_[ℓ] (c j)) hc hL (fun Z hZ n ↦ ?_) n)
  refine isZero_zeroPart_constantSheaf (hc Z i fun h ↦ hi (List.mem_cons_of_mem _ (hZ i h))) ?_ n
  rw [← Set.image_insert_eq, ← Finset.coe_insert]
  exact hc _ i fun h ↦ hi (List.mem_cons.2 ((Finset.mem_insert.1 h).imp_right (hZ i)))

/-- The order of the functions does not change an iterated extension of a constant sheaf. -/
theorem nonempty_foldr_iso_of_perm [IsAlgClosed F] {L L' : List ι} (h : L.Perm L') (hL : L.Nodup)
    (n : ℤ) : Nonempty
      (L.foldr (fun i ↦ (extension F ℤ_[ℓ] (c i).openPart (s i)).obj)
          ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ n)) ≅
        L'.foldr (fun i ↦ (extension F ℤ_[ℓ] (c i).openPart (s i)).obj)
          ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ n))) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons i _ ih =>
    obtain ⟨e⟩ := ih (List.nodup_cons.1 hL).2
    exact ⟨(extension F ℤ_[ℓ] (c i).openPart (s i)).mapIso e⟩
  | trans h _ ih ih' =>
    obtain ⟨e⟩ := ih hL
    obtain ⟨e'⟩ := ih' (h.nodup_iff.1 hL)
    exact ⟨e ≪≫ e'⟩
  | swap i j L =>
    have hL' : (i :: j :: L).Nodup := (List.Perm.swap ..).nodup_iff.1 hL
    let X := L.foldr (fun i ↦ (extension F ℤ_[ℓ] (c i).openPart (s i)).obj)
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ n))
    change Nonempty ((extension F ℤ_[ℓ] (c j).openPart (s j)).obj
      ((extension F ℤ_[ℓ] (c i).openPart (s i)).obj X) ≅
      (extension F ℤ_[ℓ] (c i).openPart (s i)).obj ((extension F ℤ_[ℓ] (c j).openPart (s j)).obj X))
    cases s i <;> cases s j
    · exact (nonempty_extension_false_comm_iso F ℤ_[ℓ] (c j) (c i)).map fun e ↦ e.app X
    · exact nonempty_extension_foldr_iso hc hL n
    · exact (nonempty_extension_foldr_iso hc hL' n).map Iso.symm
    · exact (nonempty_extension_true_comm_iso F ℤ_[ℓ] (c j) (c i)).map fun e ↦ e.app X

end Constant

end WebsterWilliamson.QuotientStack
