/-
The characters of the Hecke algebras.
-/
import Canon.BraidRep.AtPair
import Canon.Lemmas.Published5.PathIdempotent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The characters of the Hecke algebras

The Hecke algebra `H_m(q)` has a character that sends all generators to `q` and one that sends them
to `-1`. They are the seminormal representations of the Young diagrams with one row and with one
column.

* `Published5.rootCharacter`: the character that sends all generators to a root of the quadratic
  relation.
* `Published5.seminormalRep_of_row_eq_zero_iff`, `seminormalRep_of_column_eq_zero_iff`: the kernels
  of the two characters.
* `Published5.rootAction`: the action of the Hecke algebra on a tensor power through a character.
* `Published5.isGeneric_of_pos`: every positive element of an ordered field is generic.
* `Published5.exists_tensorPow_line_eq_smul`: the tensor powers of the line, as a vector space, have
  only scalar endomorphisms.
-/

namespace Published5

open CategoryTheory MonoidalCategory BraidRep HeckeAlgebraB.Seminormal

universe w v u

/-- Every positive element of an ordered field is generic. -/
theorem isGeneric_of_pos {k : Type w} [Field k] [LinearOrder k] [IsStrictOrderedRing k] {q : k}
    (hq : 0 < q) : IsGeneric q := by
  refine ⟨hq.ne', fun d hd => ?_⟩
  rw [qInt]
  split_ifs with h
  · exact_mod_cast hd
  · exact div_ne_zero (sub_ne_zero.2 fun h1 => hd ((zpow_eq_one_iff_right₀ hq.le h).1 h1))
      (sub_ne_zero.2 h)

section Character

variable {k : Type w} [Field k] {q r : k}

/-- The character of the Hecke algebra that sends all generators to the root `r` of the quadratic
relation. -/
noncomputable def rootCharacter (hr : r * r = (q - 1) * r + q) (m : ℕ) :
    HeckeAlgebraB k (q - 1) q m →ₐ[k] k :=
  HeckeAlgebraB.lift (q - 1) q (fun _ => r) (fun _ => hr) (fun _ _ _ => rfl) fun _ _ _ => rfl

variable {m : ℕ} {μ : YoungDiagram}

/-- The value of the character on a generator. -/
theorem rootCharacter_T (hr : r * r = (q - 1) * r + q) (i : Fin (m - 1)) :
    rootCharacter hr m (HeckeAlgebraB.T (q - 1) q i) = r :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- If the generators act on all path idempotents of a shape as `r`, then its seminormal
representation is the character. -/
theorem seminormalRep_eq_rootCharacter (hr : r * r = (q - 1) * r + q) (hq : IsGeneric q)
    (hμ : μ.card = m) (h : ∀ (T : StandardYoungTableau μ) (i : Fin (m - 1)),
      HeckeAlgebraB.T (q - 1) q i * matrixUnit hq.isUnit hμ T T = r • matrixUnit hq.isUnit hμ T T)
    (x : HeckeAlgebraB k (q - 1) q m) :
    seminormalRep hq hμ x = rootCharacter hr m x • LinearMap.id := by
  have h1 : seminormalRep hq hμ =
      (Algebra.ofId k (Module.End k (StandardYoungTableau μ →₀ k))).comp (rootCharacter hr m) := by
    refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
    refine Finsupp.lhom_ext' fun T => LinearMap.ext_ring ?_
    have h3 := congrArg (fun y => seminormalRep hq hμ y (Finsupp.single T 1)) (h T i)
    simp only [map_mul, map_smul, seminormalRep_matrixUnit_self] at h3
    simpa [rootCharacter_T, Algebra.ofId_apply, Module.algebraMap_end_apply] using h3
  rw [h1]
  rfl

/-- The element `q` is a root of the quadratic relation. -/
theorem row_root (q : k) : q * q = (q - 1) * q + q := by ring

/-- The element `-1` is a root of the quadratic relation. -/
theorem column_root (q : k) : (-1) * (-1) = (q - 1) * (-1) + q := by ring

/-- An element of the Hecke algebra acts by zero in the seminormal representations of the Young
diagrams with at most one row exactly when the character that sends the generators to `q` is zero
on it. -/
theorem seminormalRep_of_row_eq_zero_iff (hq : IsGeneric q) (x : HeckeAlgebraB k (q - 1) q m) :
    (∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ 1 → seminormalRep hq hμ x = 0) ↔
      rootCharacter (row_root q) m x = 0 := by
  constructor
  · intro h
    have h1 : (YoungDiagram.Std.row m).shape.colLen 0 ≤ 1 := by
      by_contra h2
      obtain ⟨j, hj⟩ :=
        YoungDiagram.Std.mem_shape.1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h2))
      exact zero_ne_one (congrArg Prod.fst hj)
    have h2 := h _ (YoungDiagram.Std.row m).card_shape h1
    rw [seminormalRep_eq_rootCharacter (row_root q) hq _ (T_mul_matrixUnit_of_row hq _ h1)] at h2
    have h3 := LinearMap.congr_fun h2
      (Finsupp.single (Tableau.ofCellSeq (YoungDiagram.Std.row m)) 1)
    simpa using h3
  · intro h μ hμ hn
    rw [seminormalRep_eq_rootCharacter (row_root q) hq hμ (T_mul_matrixUnit_of_row hq hμ hn), h,
      zero_smul]

/-- An element of the Hecke algebra acts by zero in the seminormal representations of the Young
diagrams with at most one column exactly when the character that sends the generators to `-1` is
zero on it. -/
theorem seminormalRep_of_column_eq_zero_iff (hq : IsGeneric q) (x : HeckeAlgebraB k (q - 1) q m) :
    (∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.rowLen 0 ≤ 1 → seminormalRep hq hμ x = 0) ↔
      rootCharacter (column_root q) m x = 0 := by
  have hT : ∀ {μ : YoungDiagram} (hμ : μ.card = m), μ.rowLen 0 ≤ 1 →
      ∀ (T : StandardYoungTableau μ) (i : Fin (m - 1)),
        HeckeAlgebraB.T (q - 1) q i * matrixUnit hq.isUnit hμ T T =
          (-1 : k) • matrixUnit hq.isUnit hμ T T :=
    fun hμ h T i => (T_mul_matrixUnit_of_column hq hμ h T i).trans (neg_one_smul k _).symm
  constructor
  · intro h
    have h1 : (YoungDiagram.Std.column m).shape.rowLen 0 ≤ 1 := by
      by_contra h2
      exact one_ne_zero (YoungDiagram.Std.mem_shape_column.1
        (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 h2))).1
    have h2 := h _ (YoungDiagram.Std.column m).card_shape h1
    rw [seminormalRep_eq_rootCharacter (column_root q) hq _ (hT _ h1)] at h2
    have h3 := LinearMap.congr_fun h2
      (Finsupp.single (Tableau.ofCellSeq (YoungDiagram.Std.column m)) 1)
    simpa using h3
  · intro h μ hμ hn
    rw [seminormalRep_eq_rootCharacter (column_root q) hq hμ (hT hμ hn), h, zero_smul]

end Character

section Scalars

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {q r : k}

variable (X) in
/-- The action of the Hecke algebra on a tensor power through the character that sends all
generators to `r`. -/
noncomputable def rootAction (hr : r * r = (q - 1) * r + q) (m : ℕ) :
    HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m) :=
  (Algebra.ofId k (End (tensorPow X m))).comp (rootCharacter hr m)

/-- An element of the Hecke algebra acts through its character. -/
theorem rootAction_apply (hr : r * r = (q - 1) * r + q) (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    rootAction X hr m x = rootCharacter hr m x • 𝟙 (tensorPow X m) :=
  Algebra.algebraMap_eq_smul_one (A := End (tensorPow X m)) (rootCharacter hr m x)

/-- A scalar on `X ⊗ X`, placed on two neighbouring factors of a tensor power, is this scalar. -/
theorem atPair_of_smul [MonoidalPreadditive C] [MonoidalLinear k C] (J : X ⊗ X ≅ X ⊗ X) (c : k)
    (hJ : J.hom = c • 𝟙 (X ⊗ X)) :
    ∀ (m : ℕ) (i : Fin m), (atPair J m i).hom = c • 𝟙 (tensorPow X (m + 1))
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change (α_ X X _).inv ≫ J.hom ▷ _ ≫ (α_ X X _).hom = c • 𝟙 (X ⊗ (X ⊗ tensorPow X m))
      simp [hJ, MonoidalLinear.smul_whiskerRight]
    | succ i =>
      change X ◁ (atPair J m i).hom = c • 𝟙 (X ⊗ tensorPow X (m + 1))
      rw [atPair_of_smul J c hJ m i, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id]

/-- If the generators act by an automorphism of `X ⊗ X` that is a scalar, then the Hecke algebras
act through the character. -/
theorem eq_rootAction [MonoidalPreadditive C] [MonoidalLinear k C] (hr : r * r = (q - 1) * r + q)
    {J : X ⊗ X ≅ X ⊗ X} (hJ : J.hom = r • 𝟙 (X ⊗ X))
    {f : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m)}
    (hT : ∀ (m : ℕ) (i : Fin m),
      f (m + 1) (HeckeAlgebraB.T (q - 1) q (n := m + 1) i) = (atPair J m i).hom) (m : ℕ) :
    f m = rootAction X hr m := by
  refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
  cases m with
  | zero => exact i.elim0
  | succ m =>
    exact (hT m i).trans (by rw [rootAction_apply, atPair_of_smul J r hJ, rootCharacter_T])

end Scalars

section Unit

/-- The tensor powers of the unit object are isomorphic to it. -/
theorem nonempty_tensorPow_unit_iso (C : Type u) [Category.{v} C] [MonoidalCategory C] (m : ℕ) :
    Nonempty (tensorPow (𝟙_ C) m ≅ 𝟙_ C) := by
  induction m with
  | zero => exact ⟨Iso.refl _⟩
  | succ m ih => exact ⟨λ_ (tensorPow (𝟙_ C) m) ≪≫ ih.some⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] {P Q : C}

omit [Linear k C] in
/-- An object that is isomorphic to one that is not zero is not zero. -/
theorem id_ne_zero_of_iso (e : P ≅ Q) (h : 𝟙 Q ≠ 0) : 𝟙 P ≠ 0 := by
  intro h1
  refine h ?_
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, h1, Limits.zero_comp, Limits.comp_zero]

/-- An object that is isomorphic to one with only scalar endomorphisms has only scalar
endomorphisms. -/
theorem exists_eq_smul_of_iso (e : P ≅ Q) (h : ∀ f : Q ⟶ Q, ∃ c : k, f = c • 𝟙 Q) (f : P ⟶ P) :
    ∃ c : k, f = c • 𝟙 P := by
  obtain ⟨c, hc⟩ := h (e.inv ≫ f ≫ e.hom)
  refine ⟨c, ?_⟩
  have h1 := congrArg (fun g => e.hom ≫ g ≫ e.inv) hc
  simpa using h1

end Unit

section Line

variable {k : Type u} [Field k]

/-- The line is not zero. -/
theorem id_line_ne_zero : 𝟙 (𝟙_ (ModuleCat.{u} k)) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun f => f.hom (1 : k)) h)

/-- The endomorphisms of the line are scalars. -/
theorem exists_line_eq_smul (f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (ModuleCat.{u} k)) :=
  ⟨f.hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring (mul_one (f.hom (1 : k) : k)).symm)⟩

/-- The tensor powers of the line are not zero. -/
theorem id_tensorPow_line_ne_zero (m : ℕ) : 𝟙 (tensorPow (𝟙_ (ModuleCat.{u} k)) m) ≠ 0 :=
  id_ne_zero_of_iso (nonempty_tensorPow_unit_iso _ m).some id_line_ne_zero

/-- The endomorphisms of the tensor powers of the line are scalars. -/
theorem exists_tensorPow_line_eq_smul (m : ℕ)
    (f : tensorPow (𝟙_ (ModuleCat.{u} k)) m ⟶ tensorPow (𝟙_ (ModuleCat.{u} k)) m) :
    ∃ c : k, f = c • 𝟙 (tensorPow (𝟙_ (ModuleCat.{u} k)) m) :=
  exists_eq_smul_of_iso (nonempty_tensorPow_unit_iso _ m).some exists_line_eq_smul f

/-- The plane has an endomorphism that is not a scalar. -/
theorem exists_plane_ne_smul (k : Type u) [Field k] :
    ∃ f : ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k), ∀ c : k, f ≠ c • 𝟙 _ := by
  refine ⟨ModuleCat.ofHom (LinearMap.inl k k k ∘ₗ LinearMap.fst k k k), fun c hc => ?_⟩
  have h1 : (1 : k) = c * 1 := congrArg (fun f => (f.hom ((1, 0) : k × k) : k × k).1) hc
  have h2 : (0 : k) = c * 1 := congrArg (fun f => (f.hom ((0, 1) : k × k) : k × k).2) hc
  exact one_ne_zero (h1.trans h2.symm)

end Line

end Published5
