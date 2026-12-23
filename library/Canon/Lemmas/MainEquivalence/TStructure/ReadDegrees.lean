import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CompactDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Canon.Lemmas.Triangulated.FiniteFactorization
import Mathlib.Algebra.Category.Grp.Zero

/-!
# t-structures read on homological functors

Let the degrees of an object for a t-structure be those in which some homological functors do not
vanish on it, and let these functors preserve coproducts.  Then the truncations preserve coproducts,
a telescope of objects of degrees at least `n` is one of them, and every object is the telescope of
its truncations from above.  Compact objects are bounded above.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsReadOn`: the property of a t-structure.
* `SatakeTheory.MainEquivalence.IsReadOn.isIso`: isomorphisms are seen by the functors.
* `SatakeTheory.MainEquivalence.IsReadOn.ge_telescope`: telescopes.
* `SatakeTheory.MainEquivalence.IsReadOn.exists_telescope_truncLE`: the telescope of the truncations.
* `SatakeTheory.MainEquivalence.IsReadOn.preservesColimitsOfShape_truncLE`: coproducts.
* `SatakeTheory.MainEquivalence.IsReadOn.exists_isLE_of_factorsFiniteSums`: compact objects.
-/

universe w v v' u

open CategoryTheory Category Limits Pretriangulated Triangulated Triangulated.CompactThick
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Triangle

variable {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological]

/-- A homological functor is homological in all degrees. -/
theorem isHomological_shift (m : ℤ) : (shiftFunctor C m ⋙ H).IsHomological :=
  let _ := Functor.ShiftSequence.tautological H ℤ
  .mk fun T hT => H.homologySequence_exact₂ T hT m

variable {T : Triangle C} (hT : T ∈ distTriang C) {m : ℤ}
include hT

/-- A homological functor is bijective on the first map of a triangle in the degrees in which it
vanishes at the third object. -/
theorem isIso_map_mor₁ (h₀ : IsZero (H.obj (T.obj₃⟦m - 1⟧))) (h₁ : IsZero (H.obj (T.obj₃⟦m⟧))) :
    IsIso (H.map (T.mor₁⟦m⟧' )) := by
  let _ := Functor.ShiftSequence.tautological H ℤ
  have := (H.homologySequence_mono_shift_map_mor₁_iff T hT (m - 1) m (by lia)).2 (h₀.eq_of_src _ _)
  have := (H.homologySequence_epi_shift_map_mor₁_iff T hT m).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H.shift m).map T.mor₁)

/-- A homological functor is bijective on the second map of a triangle in the degrees in which it
vanishes at the first object. -/
theorem isIso_map_mor₂ (h₀ : IsZero (H.obj (T.obj₁⟦m⟧))) (h₁ : IsZero (H.obj (T.obj₁⟦m + 1⟧))) :
    IsIso (H.map (T.mor₂⟦m⟧' )) := by
  let _ := Functor.ShiftSequence.tautological H ℤ
  have := (H.homologySequence_mono_shift_map_mor₂_iff T hT m).2 (h₀.eq_of_src _ _)
  have := (H.homologySequence_epi_shift_map_mor₂_iff T hT m (m + 1) rfl).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H.shift m).map T.mor₂)

end Triangle

/-- **The degrees of objects** for a t-structure are those in which some functors do not vanish. -/
structure IsReadOn (t : TStructure C) {ι : Type*} (H : ι → C ⥤ AddCommGrpCat.{v'}) : Prop where
  /-- The functors vanish in the degrees above `n` at the objects of degrees at most `n`. -/
  le_iff (n : ℤ) (X : C) : t.le n X ↔ ∀ i (m : ℤ), n < m → IsZero ((H i).obj (X⟦m⟧))
  /-- The functors vanish in the degrees below `n` at the objects of degrees at least `n`. -/
  ge_iff (n : ℤ) (X : C) : t.ge n X ↔ ∀ i (m : ℤ), m < n → IsZero ((H i).obj (X⟦m⟧))

namespace IsReadOn

variable {t : TStructure C} {ι : Type*} {H : ι → C ⥤ AddCommGrpCat.{v'}} (h : IsReadOn t H)
include h

/-- **The degrees in a second category**, if an exact functor to the first one keeps them and they
are defined by it. -/
theorem comp {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ C) [F.CommShift ℤ]
    {s : TStructure D} (hs : ∀ n X, (s.le n X ↔ t.le n (F.obj X)) ∧ (s.ge n X ↔ t.ge n (F.obj X))) :
    IsReadOn s fun i => F ⋙ H i :=
  have e (X : D) (i : ι) (m : ℤ) :
      IsZero ((F ⋙ H i).obj (X⟦m⟧)) ↔ IsZero ((H i).obj ((F.obj X)⟦m⟧)) :=
    ((H i).mapIso ((F.commShiftIso m).app X)).isZero_iff
  ⟨fun n X => by simp only [e, (hs n X).1, h.le_iff],
    fun n X => by simp only [e, (hs n X).2, h.ge_iff]⟩

/-- The functors detect zero objects. -/
theorem isZero {X : C} (hX : ∀ i (m : ℤ), IsZero ((H i).obj (X⟦m⟧))) : IsZero X :=
  have : t.IsLE X 0 := ⟨(h.le_iff 0 X).2 fun i m _ => hX i m⟩
  have : t.IsGE X 1 := ⟨(h.ge_iff 1 X).2 fun i m _ => hX i m⟩
  t.isZero X 0 1

/-- Objects that lie in arbitrarily large degrees are zero. -/
theorem isZero_of_ge {X : C} (hX : ∀ n, t.ge n X) : IsZero X :=
  h.isZero fun i m => (h.ge_iff (m + 1) X).1 (hX _) i m (by lia)

/-- Objects that lie in arbitrarily small degrees are zero. -/
theorem isZero_of_le {X : C} (hX : ∀ n, t.le n X) : IsZero X :=
  h.isZero fun i m => (h.le_iff (m - 1) X).1 (hX _) i m (by lia)

/-- **Coproducts of objects of degrees at least `n`** are of degrees at least `n`. -/
theorem isClosedUnderColimitsOfShape_ge (J : Type w)
    [∀ i, PreservesColimitsOfShape (Discrete J) (H i)] (n : ℤ) :
    (t.ge n).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun X ⟨p⟩ => (h.ge_iff n X).2 fun i m hm => (IsZero.iff_id_eq_zero _).2
    ((isColimitOfPreserves (shiftFunctor C m ⋙ H i) p.isColimit).hom_ext fun j =>
      ((h.ge_iff n _).1 (p.prop_diag_obj j) i m hm).eq_of_src _ _)⟩

variable [∀ i, (H i).IsHomological]

/-- **The functors detect isomorphisms.** -/
theorem isIso {X Y : C} {f : X ⟶ Y} (hf : ∀ i (m : ℤ), IsIso ((H i).map (f⟦m⟧' ))) : IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h.isZero fun i => ?_)
  let _ := Functor.ShiftSequence.tautological (H i) ℤ
  exact ((H i).mem_homologicalKernel_iff Z).1 (((H i).homologicalKernel.trW_iff_of_distinguished _
    hT).1 (((H i).mem_homologicalKernel_trW_iff f).2 (hf i)))

/-- In the degrees up to `n` the functors do not change under truncation from above at `n`. -/
theorem isIso_map_truncLEι (X : C) {n m : ℤ} (hm : m ≤ n) (i : ι) :
    IsIso ((H i).map (((t.truncLEι n).app X)⟦m⟧' )) :=
  have hz := (h.ge_iff (n + 1) _).1 (t.isGE_truncGE_obj X _ _ le_rfl).ge i
  isIso_map_mor₁ (H i) (t.triangleLEGE_distinguished n (n + 1) rfl X) (hz _ (by lia))
    (hz _ (by lia))

/-- In the degrees from `n` the functors do not change under truncation from below at `n`. -/
theorem isIso_map_truncGEπ (X : C) {n m : ℤ} (hm : n ≤ m) (i : ι) :
    IsIso ((H i).map (((t.truncGEπ n).app X)⟦m⟧' )) :=
  have hz := (h.le_iff (n - 1) _).1 (t.isLE_truncLT_obj X n (n - 1)).le i
  isIso_map_mor₂ (H i) (t.triangleLTGE_distinguished n X) (hz _ (by lia)) (hz _ (by lia))

section Telescope

variable [HasCoproducts.{w} C] [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
  {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)} {Z : C} {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
  {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C)
include hT

/-- **Telescopes of objects of degrees at least `n`** are of degrees at least `n`. -/
theorem ge_telescope {n : ℤ} (hW : ∀ j, t.ge n (W j)) : t.ge n Z :=
  (h.ge_iff n Z).2 fun i m hm => by
    have := isHomological_shift (H i) m
    have : Subsingleton ((H i).obj (Z⟦m⟧)) := subsingleton_of_forall_eq 0 fun z => by
      obtain ⟨j, y, rfl⟩ := exists_map_telescope_eq hT (shiftFunctor C m ⋙ H i) z
      have := AddCommGrpCat.subsingleton_of_isZero ((h.ge_iff n _).1 (hW j) i m hm)
      exact (congrArg _ (Subsingleton.elim (α := (H i).obj ((W j)⟦m⟧)) y 0)).trans (map_zero _)
    exact AddCommGrpCat.isZero_of_subsingleton _

/-- **An object is the telescope** of a sequence that maps to it if the functors are eventually
bijective on these maps. -/
theorem isIso_of_telescope {X : C} {f : Z ⟶ X} (hf : ∀ i (m : ℤ), ∃ N, ∀ n, N ≤ n →
      Function.Bijective ((shiftFunctor C m ⋙ H i).map
        ((Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ f))) :
    IsIso f := by
  refine h.isIso fun i m => ?_
  obtain ⟨N, hN⟩ := hf i m
  let F := shiftFunctor C m ⋙ H i
  let Y : ULift.{w} ℕ → C := fun n => W n.down
  have : F.IsHomological := isHomological_shift (H i) m
  refine (ConcreteCategory.isIso_iff_bijective (F.map f)).2 ⟨?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero (F.map f).hom).2 fun z hz => ?_
    obtain ⟨j, y, rfl⟩ := exists_map_telescope_eq hT F z
    have e : stepTo W s j (max j N) ≫ Sigma.ι Y ⟨max j N⟩ ≫ a = Sigma.ι Y ⟨j⟩ ≫ a :=
      stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) (le_max_left j N)
    have h₀ : F.map (stepTo W s j (max j N)) y = 0 := by
      refine (hN _ (le_max_right j N)).1 ((Eq.trans ?_ hz).trans (map_zero _).symm)
      change F.map _ (F.map _ y) = F.map f (F.map _ y)
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ConcreteCategory.comp_apply, ← F.map_comp,
        ← assoc, e]
    change F.map (Sigma.ι Y ⟨j⟩ ≫ a) y = 0
    rw [← e, F.map_comp, ConcreteCategory.comp_apply, h₀, map_zero]
  · obtain ⟨y, hy⟩ := (hN N le_rfl).2 x
    exact ⟨F.map (Sigma.ι Y ⟨N⟩ ≫ a) y, by
      rw [← hy, ← ConcreteCategory.comp_apply, ← F.map_comp]⟩

end Telescope

variable [HasCoproducts.{w} C]

/-- **Every object is the telescope of its truncations** from above. -/
theorem exists_telescope_truncLE [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
    (X : C) : ∃ b, Triangle.mk (telescopeMap.{w} (fun n : ℕ => (t.truncLE n).obj X)
      fun n => (t.natTransTruncLEOfLE n (n + 1 : ℕ) (by lia)).app X)
        (Sigma.desc fun n => (t.truncLEι n.down).app X) b ∈ distTriang C := by
  let W : ℕ → C := fun n => (t.truncLE n).obj X
  let s (n : ℕ) : W n ⟶ W (n + 1) := (t.natTransTruncLEOfLE n (n + 1 : ℕ) (by lia)).app X
  let p : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ X := Sigma.desc fun n => (t.truncLEι n.down).app X
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (telescopeMap.{w} W s)
  have hp : telescopeMap.{w} W s ≫ p = 0 := Sigma.hom_ext _ _ fun ⟨n⟩ => by
    simp [telescopeMap, p, s, Preadditive.sub_comp]
  obtain ⟨f, hf⟩ : ∃ f : Z ⟶ X, p = a ≫ f := Triangle.yoneda_exact₂ _ hT p hp
  have : IsIso f := h.isIso_of_telescope hT fun i m => ⟨m.toNat, fun n hn => by
    rw [assoc, ← hf, Sigma.ι_desc]
    have := h.isIso_map_truncLEι X (n := n) (m := m) (by lia) i
    exact (ConcreteCategory.isIso_iff_bijective _).1 this⟩
  exact ⟨inv f ≫ b, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso f).symm ((comp_id _).trans (id_comp _).symm)
      (((IsIso.comp_inv_eq f).2 hf).trans (id_comp a).symm)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (comp_id _)))⟩

omit [∀ i, (H i).IsHomological] in
/-- **Truncations commute with coproducts.** -/
theorem preservesColimitsOfShape_truncLE {J : Type w}
    [∀ i, PreservesColimitsOfShape (Discrete J) (H i)] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (t.truncLE n) := by
  have := h.isClosedUnderColimitsOfShape_ge J (n + 1)
  have (Y : J → C) : PreservesColimit (Discrete.functor Y) (t.truncLE n) := by
    let T (j : J) := (t.triangleLEGE n (n + 1) rfl).obj (Y j)
    obtain ⟨δ, -, hT⟩ := exists_distinguished_sigma T fun j => t.triangleLEGE_distinguished _ _ _ _
    have h₁ : t.IsLE (∐ fun j => (t.truncLE n).obj (Y j)) n := by
      refine (t.isLE_iff_orthogonal n (n + 1) rfl _).2 fun Z f hZ => Sigma.hom_ext _ _ fun j => ?_
      have := t.isLE_truncLE_obj (Y j) n n le_rfl
      exact (t.zero (X := (t.truncLE n).obj (Y j)) _ n (n + 1)).trans comp_zero.symm
    have h₃ : t.IsGE (∐ fun j => (T j).obj₃) (n + 1) :=
      ⟨(t.ge (n + 1)).prop_colimit _ fun j => (t.isGE_truncGE_obj (Y j.as) _ _ le_rfl).ge⟩
    obtain ⟨e, he⟩ := t.triangle_iso_exists hT (t.triangleLEGE_distinguished n (n + 1) rfl (∐ Y))
      (Iso.refl _) n (n + 1) h₁ h₃ (t.isLE_truncLE_obj _ _ _) (t.isGE_truncGE_obj _ _ _)
    let i : (∐ fun j => (t.truncLE n).obj (Y j)) ≅ (t.truncLE n).obj (∐ Y) := Triangle.π₁.mapIso e
    have hi : i.hom ≫ (t.truncLEι n).app (∐ Y) =
        Limits.Sigma.map fun j => (t.truncLEι n).app (Y j) :=
      e.hom.comm₁.symm.trans ((congrArg (_ ≫ ·) he).trans (comp_id _))
    have : sigmaComparison (t.truncLE n) Y = i.hom := t.to_truncLE_obj_ext <| by
      rw [hi]
      refine Sigma.hom_ext _ _ fun j => ?_
      rw [ι_comp_sigmaComparison_assoc, Sigma.ι_map]
      exact (t.truncLEι n).naturality _
    have : IsIso (sigmaComparison (t.truncLE n) Y) := this ▸ inferInstance
    exact PreservesCoproduct.of_iso_comparison _ _
  exact preservesColimitsOfShape_of_discrete _

omit [∀ i, (H i).IsHomological] in
/-- **Compact objects are bounded above.** -/
theorem exists_isLE_of_factorsFiniteSums [IsTriangulated C]
    [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)] {X : C}
    (hX : factorsFiniteSums.{w} C X) : ∃ n, t.IsLE X n := by
  have := h.isClosedUnderColimitsOfShape_ge (ULift.{w} ℕ) 0
  obtain ⟨a, ha⟩ := exists_forall_isGE_hom_eq_zero.{w} t (fun X => h.isZero_of_ge) hX
  exact ⟨a - 1, (t.isLE_iff_orthogonal (a - 1) a (by lia) X).2 fun Y f hY => ha Y hY f⟩

end IsReadOn

end SatakeTheory.MainEquivalence
