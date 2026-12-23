import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Cohomology and functors that are exact up to the kernel of a homological functor

Let `H` be a homological functor on a triangulated category with a t-structure, such that the
objects in one degree have cohomology in one degree only, and let `V` be a triangulated endofunctor
that does not move the degrees of this cohomology.  A homological functor that kills the objects
without cohomology does not see the difference between `V` of the cohomology of an object and the
cohomology of its image under `V`.

## Main results

* `SatakeTheory.MainEquivalence.isIso_map_of_isHomological`: maps that `H` inverts in all degrees are
  inverted by every homological functor that kills the objects without cohomology.
* `SatakeTheory.MainEquivalence.isIso_map_truncGELE`: the cohomology in one degree of a map that `H`
  inverts in this degree.
* `SatakeTheory.MainEquivalence.nonempty_iso_truncGELE_of_isHomological`: cohomology and `V`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

/-- Natural transformations that are isomorphisms at both ends of a map. -/
theorem isIso_map_iff_of_isIso_app {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) (hX : IsIso (α.app X)) (hY : IsIso (α.app Y)) :
    IsIso (F.map f) ↔ IsIso (G.map f) := by
  rw [← isIso_comp_right_iff (F.map f) (α.app Y), α.naturality, isIso_comp_left_iff]

variable {C A E : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
  [Category* E] [Abelian E] {H : C ⥤ A} [H.IsHomological]

/-- **Maps that a homological functor inverts in all degrees** are inverted by all homological
functors that kill the objects without cohomology. -/
theorem isIso_map_of_isHomological (K : C ⥤ E) [K.IsHomological]
    (hK : ∀ X, (∀ m : ℤ, IsZero (H.obj (X⟦m⟧))) → IsZero (K.obj X)) {X Y : C} {f : X ⟶ Y}
    (hf : ∀ m : ℤ, IsIso (H.map (f⟦m⟧' ))) : IsIso (K.map f) := by
  let := Functor.ShiftSequence.tautological H ℤ
  let := Functor.ShiftSequence.tautological K ℤ
  have h : H.homologicalKernel ≤ K.homologicalKernel := fun Z hZ n ↦
    hK _ (H.homologicalKernel.le_shift n Z hZ)
  exact (NatIso.isIso_map_iff (K.isoShiftZero ℤ) f).1 ((K.mem_homologicalKernel_trW_iff f).1
    (ObjectProperty.trW_monotone h _ ((H.mem_homologicalKernel_trW_iff f).2 hf)) 0)

variable {t : TStructure C} {a : ℤ}
  (hLE : ∀ X n m, t.IsLE X n → n + a < m → IsZero (H.obj (X⟦m⟧)))
  (hGE : ∀ X n m, t.IsGE X n → m < n + a → IsZero (H.obj (X⟦m⟧)))

include hLE in
/-- Truncations from below do not change the cohomology in large degrees. -/
theorem isIso_map_truncGEπ_app (X : C) {j m : ℤ} (h : j + a ≤ m) :
    IsIso (H.map (((t.truncGEπ j).app X)⟦m⟧' )) :=
  have h₀ := hLE ((t.truncLT j).obj X) (j - 1)
  isIso_map_mor₂ H (t.triangleLTGE_distinguished j X) (h₀ m inferInstance (by lia))
    (h₀ (m + 1) inferInstance (by lia))

include hGE in
/-- Truncations from above do not change the cohomology in small degrees. -/
theorem isIso_map_truncLEι_app (X : C) {j m : ℤ} (h : m ≤ j + a) :
    IsIso (H.map (((t.truncLEι j).app X)⟦m⟧' )) :=
  have h₀ := hGE ((t.truncGT j).obj X) (j + 1)
  isIso_map_mor₁ H (t.triangleLEGT_distinguished j X) (h₀ (m - 1) inferInstance (by lia))
    (h₀ m inferInstance (by lia))

include hLE hGE

/-- The cohomology in one degree of a map that `H` inverts in this degree. -/
theorem isIso_map_truncGELE {X Y : C} {f : X ⟶ Y} {j : ℤ} (hf : IsIso (H.map (f⟦j + a⟧' )))
    (m : ℤ) : IsIso (H.map (((t.truncGELE j j).map f)⟦m⟧' )) := by
  obtain h | h := lt_or_ge m (j + a)
  · exact ⟨0, (hGE _ j m inferInstance h).eq_of_src _ _, (hGE _ j m inferInstance h).eq_of_src _ _⟩
  have hπ := isIso_map_truncGEπ_app hLE
  refine (isIso_map_iff_of_isIso_app (Functor.whiskerRight (t.truncGEπ j) (shiftFunctor C m ⋙ H))
    ((t.truncLE j).map f) (hπ _ h) (hπ _ h)).1 ?_
  obtain rfl | h := h.eq_or_lt
  · have hι := isIso_map_truncLEι_app hGE
    exact (isIso_map_iff_of_isIso_app (Functor.whiskerRight (t.truncLEι j)
      (shiftFunctor C (j + a) ⋙ H)) f (hι _ le_rfl) (hι _ le_rfl)).2 hf
  · have h₀ (P : C) : IsZero (H.obj (((t.truncLE j).obj P)⟦m⟧)) := hLE _ j m inferInstance h
    exact ⟨0, (h₀ X).eq_of_src _ _, (h₀ Y).eq_of_src _ _⟩

/-- **Cohomology commutes with a functor that is exact up to the kernel of a homological functor**,
for homological functors that kill this kernel. -/
theorem nonempty_iso_truncGELE_of_isHomological {V : C ⥤ C} [V.CommShift ℤ] [V.IsTriangulated]
    (hLE' : ∀ X n m, t.IsLE X n → n + a < m → IsZero (H.obj ((V.obj X)⟦m⟧)))
    (hGE' : ∀ X n m, t.IsGE X n → m < n + a → IsZero (H.obj ((V.obj X)⟦m⟧)))
    (K : C ⥤ E) [K.IsHomological] (hK : ∀ X, (∀ m : ℤ, IsZero (H.obj (X⟦m⟧))) → IsZero (K.obj X))
    (X : C) (j : ℤ) :
    Nonempty (K.obj (V.obj ((t.truncGELE j j).obj X)) ≅
      K.obj ((t.truncGELE j j).obj (V.obj X))) := by
  let Y := (t.truncLE j).obj X
  let Z := (t.truncGE j).obj Y
  have hZ : t.IsLE Z j := by
    have := t.isLE_shift ((t.truncLT j).obj Y) (j - 1) 1 (j - 2)
    exact t.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished j Y)) j
      (t.isLE_truncLE_obj X j j) (t.isLE_of_le (((t.truncLT j).obj Y)⟦(1 : ℤ)⟧) (j - 2) j)
  -- the truncations of `V Z`
  let ι := (t.truncLEι j).app (V.obj Z)
  let π := (t.truncGEπ j).app ((t.truncLE j).obj (V.obj Z))
  have hι (m : ℤ) : IsIso (H.map (ι⟦m⟧' )) := by
    obtain h | h := le_or_gt m (j + a)
    · exact isIso_map_truncLEι_app hGE _ h
    · exact ⟨0, (hLE ((t.truncLE j).obj (V.obj Z)) j m inferInstance h).eq_of_src _ _,
        (hLE' Z j m hZ h).eq_of_src _ _⟩
  have hπ (m : ℤ) : IsIso (H.map (π⟦m⟧' )) := by
    obtain h | h := le_or_gt (j + a) m
    · exact isIso_map_truncGEπ_app hLE _ h
    · have := hι m
      exact ⟨0, ((hGE' Z j m inferInstance h).of_iso (asIso (H.map (ι⟦m⟧' )))).eq_of_src _ _,
        (hGE ((t.truncGE j).obj ((t.truncLE j).obj (V.obj Z))) j m inferInstance h).eq_of_src _ _⟩
  -- the maps from `V Y`
  let f := V.map ((t.truncGEπ j).app Y)
  let g := V.map ((t.truncLEι j).app X)
  have hf : IsIso (H.map (f⟦j + a⟧' )) :=
    have h₀ := hLE' ((t.truncLT j).obj Y) (j - 1)
    isIso_map_mor₂ H (V.map_distinguished _ (t.triangleLTGE_distinguished j Y))
      (h₀ _ inferInstance (by lia)) (h₀ _ inferInstance (by lia))
  have hg : IsIso (H.map (g⟦j + a⟧' )) :=
    have h₀ := hGE' ((t.truncGT j).obj X) (j + 1)
    isIso_map_mor₁ H (V.map_distinguished _ (t.triangleLEGT_distinguished j X))
      (h₀ _ inferInstance (by lia)) (h₀ _ inferInstance (by lia))
  have := isIso_map_of_isHomological K hK hι
  have := isIso_map_of_isHomological K hK hπ
  have := isIso_map_of_isHomological K hK (isIso_map_truncGELE hLE hGE hf)
  have := isIso_map_of_isHomological K hK (isIso_map_truncGELE hLE hGE hg)
  exact ⟨(asIso (K.map ι)).symm ≪≫ asIso (K.map π) ≪≫
    (asIso (K.map ((t.truncGELE j j).map f))).symm ≪≫ asIso (K.map ((t.truncGELE j j).map g))⟩

end SatakeTheory.MainEquivalence
