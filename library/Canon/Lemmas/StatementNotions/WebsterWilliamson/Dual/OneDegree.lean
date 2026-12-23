import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Cohomology

/-!
# Complexes with cohomology in one degree, with coefficients in a larger field

A direct summand of a bounded complex, with coefficients in a larger field, is a direct summand of
the cohomology of the complex in one degree, if it has no cohomology in the other degrees.

## Main results

* `WebsterWilliamson.ScalarExtension.nonempty_retract_homology`
-/

open CategoryTheory Limits Idempotents DerivedCategory Pretriangulated Triangulated
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (L : Plus A) {c e : ℤ}

/-- The truncation in degrees up to `c` has the same cohomology in these degrees. -/
theorem nonempty_homology_truncLE_iso (h : e ≤ c) :
    Nonempty ((Plus.homologyFunctor A e).obj ((Plus.TStructure.t.truncLE c).obj L) ≅
      (Plus.homologyFunctor A e).obj L) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have hT := Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished c L)
  have : Plus.IsGE ((t.truncGT c).obj L) (c + 1) := inferInstanceAs (t.IsGE _ _)
  have h₁ (j : ℤ) (hj : j ≤ c) : IsZero ((Plus.homologyFunctor A j).obj ((t.truncGT c).obj L)) :=
    Plus.isZero_homology_of_isGE _ (c + 1) j (by lia)
  have h₂ := (HomologySequence.epi_homologyMap_mor₁_iff _ hT e).2 ((h₁ e h).eq_of_tgt _ _)
  have h₃ := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (e - 1) e).2
    ((h₁ (e - 1) (by lia)).eq_of_src _ _)
  exact ⟨@asIso _ _ _ _ _ (@isIso_of_mono_of_epi _ _ _ _ _ _ h₃ h₂)⟩

/-- The truncation in degrees above `c` has the same cohomology in these degrees. -/
theorem nonempty_homology_truncGT_iso (h : c < e) :
    Nonempty ((Plus.homologyFunctor A e).obj ((Plus.TStructure.t.truncGT c).obj L) ≅
      (Plus.homologyFunctor A e).obj L) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have hT := Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished c L)
  have : Plus.IsLE ((t.truncLE c).obj L) c := inferInstanceAs (t.IsLE _ _)
  have h₁ (j : ℤ) (hj : c < j) : IsZero ((Plus.homologyFunctor A j).obj ((t.truncLE c).obj L)) :=
    Plus.isZero_homology_of_isLE _ c j hj
  have h₂ := (HomologySequence.mono_homologyMap_mor₂_iff _ hT e).2 ((h₁ e h).eq_of_src _ _)
  have h₃ := (HomologySequence.epi_homologyMap_mor₂_iff _ hT e (e + 1)).2
    ((h₁ (e + 1) (by lia)).eq_of_tgt _ _)
  exact ⟨(@asIso _ _ _ _ _ (@isIso_of_mono_of_epi _ _ _ _ _ _ h₂ h₃)).symm⟩

end

namespace ScalarExtension

variable {R K A : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [CharZero K]
  [Algebra.IsAlgebraic R K] [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  {M : Karoubi (ScalarExtension R K (Plus A))}

/-- A direct summand of a complex in degrees up to `d` is a direct summand of the truncation in
smaller degrees, if it has no cohomology in degree `d`. -/
theorem nonempty_retract_truncLE {L : Plus A} {c d : ℤ} (hcd : d = c + 1) [L.IsLE d]
    (r : Retract M ((of R K _ ⋙ toKaroubi _).obj L))
    (h : IsZero ((mapKaroubi R K (Plus.homologyFunctor A d)).obj M)) :
    Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj ((Plus.TStructure.t.truncLE c).obj L))) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have : Plus.IsGE ((t.truncGT c).obj L) d := t.isGE_truncGT_obj L c d
  have h1 : r.r ≫ r.i ≫ (of R K _ ⋙ toKaroubi _).map ((t.truncGTπ c).app L) = 0 := by
    refine eq_zero_of_map_homologyFunctor d ?_
    rw [Functor.map_comp, h.eq_of_tgt ((mapKaroubi R K _).map r.r) 0, zero_comp]
  exact nonempty_retract_obj₁ _ (t.triangleLEGT_distinguished c L) r h1

/-- A direct summand of a bounded complex is a direct summand of its cohomology in degree `e`, if it
has no cohomology in the other degrees. The functors `T j` are the cohomology. -/
theorem nonempty_retract_homology {L : Plus A} {b : ℤ} (hb : L.IsLE b)
    (r : Retract M ((of R K _ ⋙ toKaroubi _).obj L))
    {T : ℤ → Karoubi (ScalarExtension R K (Plus A)) ⥤ Karoubi (ScalarExtension R K A)}
    (hT : ∀ j, T j = mapKaroubi R K (Plus.homologyFunctor A j)) {e : ℤ}
    (h : ∀ j ≠ e, IsZero ((T j).obj M)) : Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj
      (((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A e).obj L))⟦-e⟧))) := by
  obtain rfl : T = fun j ↦ mapKaroubi R K (Plus.homologyFunctor A j) := funext hT
  let t : TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨a, ha, hae⟩ : ∃ a ≤ e, L.IsGE a := by
    obtain ⟨a, ha⟩ := L.property
    have : t.IsGE L a := (L.isGE_ι_obj_iff a).1 ha
    exact ⟨min a e, min_le_right _ _, t.isGE_of_ge L (min a e) a (min_le_left _ _)⟩
  have h₁ (n : ℕ) (hn : a + n ≤ e) : ∃ L' : Plus A, L'.IsLE b ∧ L'.IsGE (a + n) ∧
      Nonempty ((Plus.homologyFunctor A e).obj L' ≅ (Plus.homologyFunctor A e).obj L) ∧
        Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj L')) := by
    induction n with
    | zero => exact ⟨L, hb, by simpa using hae, ⟨.refl _⟩, ⟨r⟩⟩
    | succ n ih =>
      obtain ⟨L', h1, h2, ⟨i⟩, ⟨r⟩⟩ := ih (by lia)
      obtain ⟨i'⟩ := nonempty_homology_truncGT_iso L' (c := a + n) (e := e) (by lia)
      refine ⟨(t.truncGT (a + n)).obj L', inferInstanceAs (t.IsLE _ _), ?_, ⟨i' ≪≫ i⟩,
        nonempty_retract_truncGT _ r (h _ (by lia))⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact inferInstanceAs (t.IsGE _ _)
  obtain ⟨L₁, hb, ha, ⟨i⟩, ⟨r⟩⟩ := h₁ (e - a).toNat (by lia)
  have h₂ (n : ℕ) (hn : e ≤ max b e - n) : ∃ L' : Plus A, L'.IsLE (max b e - n) ∧ L'.IsGE e ∧
      Nonempty ((Plus.homologyFunctor A e).obj L' ≅ (Plus.homologyFunctor A e).obj L) ∧
        Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj L')) := by
    induction n with
    | zero =>
      refine ⟨L₁, ?_, ?_, ⟨i⟩, ⟨r⟩⟩
      · have : t.IsLE L₁ b := hb
        exact t.isLE_of_le L₁ b _ (by simp)
      · rwa [Int.toNat_of_nonneg (by lia), add_sub_cancel] at ha
    | succ n ih =>
      obtain ⟨L', h1, h2, ⟨i⟩, ⟨r⟩⟩ := ih (by lia)
      obtain ⟨i'⟩ := nonempty_homology_truncLE_iso L' hn
      have : t.IsGE L' e := h2
      exact ⟨(t.truncLE (max b e - (n + 1 : ℕ))).obj L', inferInstanceAs (t.IsLE _ _),
        inferInstanceAs (t.IsGE _ _), ⟨i' ≪≫ i⟩,
          nonempty_retract_truncLE (by lia) r (h (max b e - n) (by lia))⟩
  obtain ⟨L₂, hb, _, ⟨i⟩, ⟨r⟩⟩ := h₂ (max b e - e).toNat (by lia)
  rw [Int.toNat_of_nonneg (by lia), sub_sub_cancel] at hb
  obtain ⟨W, ⟨i'⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj L₂) e
  let s : W ≅ (Plus.homologyFunctor A e).obj L :=
    ((singleFunctorCompHomologyFunctorIso _ e).app W).symm ≪≫
      ((homologyFunctor _ e).mapIso i').symm ≪≫ i
  exact ⟨r.trans (.ofIso ((of R K _ ⋙ toKaroubi _).mapIso
    (Plus.ι.preimageIso (Y := (Plus.singleFunctor _ e).obj W) i' ≪≫
      (Plus.singleFunctor _ e).mapIso s ≪≫
        ((Plus.singleFunctors _).shiftIso (-e) e 0 (by lia)).symm.app _)))⟩

end WebsterWilliamson.ScalarExtension
