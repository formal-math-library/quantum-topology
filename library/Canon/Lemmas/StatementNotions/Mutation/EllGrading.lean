/-
The grading of Wehrli's category of dotted cobordisms.
-/
import Canon.Khovanov.Mutation

/-!
# Wehrli's cobordism category is graded

The sphere, dot and neck-cutting relations over the field with two elements relate formal
combinations of one degree.  Hence the morphisms of `KhovanovB.Wehrli.CobEll` between two
smoothings are the direct sum of their homogeneous parts, and a nonzero cobordism is homogeneous
of its own degree only.

## Main results

* `StatementNotions.WehrliGrading.degPart_mem_localIdeal`: the local relations are homogeneous.
* `StatementNotions.WehrliGrading.isInternal_homogeneous`: the direct sum decomposition.
* `StatementNotions.WehrliGrading.homMk_mem_homogeneous_iff`: the degree of a nonzero cobordism.
-/

open CategoryTheory BarNatan KhovanovB.Wehrli

noncomputable section

namespace StatementNotions.WehrliGrading

variable {k : ℕ} {O O' P Q : Smoothing k}

/-- A formal combination that a local relation sets to zero is homogeneous. -/
theorem exists_mem_homogeneous {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'}
    (hx : x ∈ KhovanovB.Wehrli.localGen O O') : ∃ d, x ∈ Cob3Dot.homogeneous (ZMod 2) O O' d := by
  refine Cob3Dot.exists_mem_homogeneous_of_mem_dottedGen (ZMod 2) ?_
  rcases hx with hx | hx | ⟨D, rfl⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inr ⟨D, (sub_sub _ _ _).symm⟩))

/-- The part of degree `d` of a composite with one of the local relations is a consequence of
the local relations. -/
theorem degPart_comp_mem_localIdeal (d : ℤ)
    {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'} (hx : x ∈ KhovanovB.Wehrli.localGen O O')
    (a : Cob3Dot.freeOf (ZMod 2) P ⟶ Cob3Dot.freeOf (ZMod 2) O)
    (b : Cob3Dot.freeOf (ZMod 2) O' ⟶ Cob3Dot.freeOf (ZMod 2) Q) :
    Cob3Dot.degPart (ZMod 2) d (a ≫ x ≫ b) ∈ KhovanovB.Wehrli.localIdeal _ _ := by
  obtain ⟨e, he⟩ := exists_mem_homogeneous hx
  revert b
  induction a using Cob3Dot.hom_induction with
  | zero => intro b; rw [Limits.zero_comp, Cob3Dot.degPart_zero]; exact zero_mem _
  | add a₁ a₂ h₁ h₂ =>
    intro b
    rw [Preadditive.add_comp, Cob3Dot.degPart_add]
    exact add_mem (h₁ b) (h₂ b)
  | smul c a h =>
    intro b
    rw [Linear.smul_comp, Cob3Dot.degPart_smul, ← ZMod.natCast_zmod_val c,
      Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (h b) _
  | freeMk A =>
    intro b
    induction b using Cob3Dot.hom_induction with
    | zero => rw [Limits.comp_zero, Limits.comp_zero, Cob3Dot.degPart_zero]; exact zero_mem _
    | add b₁ b₂ h₁ h₂ =>
      rw [Preadditive.comp_add, Preadditive.comp_add, Cob3Dot.degPart_add]
      exact add_mem h₁ h₂
    | smul c b h =>
      rw [Linear.comp_smul, Linear.comp_smul, Cob3Dot.degPart_smul, ← ZMod.natCast_zmod_val c,
        Nat.cast_smul_eq_nsmul]
      exact nsmul_mem h _
    | freeMk B =>
      have hy := Cob3Dot.comp_mem_homogeneous (ZMod 2)
        (Cob3Dot.freeMk_mem_homogeneous (ZMod 2) A) (Cob3Dot.comp_mem_homogeneous (ZMod 2) he
          (Cob3Dot.freeMk_mem_homogeneous (ZMod 2) B))
      by_cases hd : A.degree + (e + B.degree) = d
      · rw [Cob3Dot.degPart_of_mem (ZMod 2) (hd ▸ hy)]
        exact AddSubgroup.subset_closure ⟨O, O', _, x, _, hx, rfl⟩
      · rw [Cob3Dot.degPart_of_mem_of_ne (ZMod 2) hd hy]
        exact zero_mem _

/-- **The local relations are homogeneous**: with a formal combination, each of its parts of one
degree is a consequence of the local relations. -/
theorem degPart_mem_localIdeal (d : ℤ)
    {f : Cob3Dot.freeOf (ZMod 2) P ⟶ Cob3Dot.freeOf (ZMod 2) Q} (h : f ∈ KhovanovB.Wehrli.localIdeal _ _) :
    Cob3Dot.degPart (ZMod 2) d f ∈ KhovanovB.Wehrli.localIdeal _ _ := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => Cob3Dot.degPart (ZMod 2) d y ∈ KhovanovB.Wehrli.localIdeal _ _) ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', a, x, b, hx, rfl⟩
    exact degPart_comp_mem_localIdeal d hx a b
  · rw [Cob3Dot.degPart_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [Cob3Dot.degPart_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [Cob3Dot.degPart_neg]
    exact neg_mem hy

/-- The classes of dotted cobordisms span the morphisms between two smoothings. -/
theorem iSup_homogeneous (O O' : Smoothing k) : ⨆ d, CobEll.homogeneous O O' d = ⊤ := by
  refine top_unique fun f _ => ?_
  obtain ⟨c, rfl⟩ := (CobEll.quotient k).map_surjective f
  clear ‹_ ∈ (⊤ : Submodule _ _)›
  induction c using Cob3Dot.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add a b ha hb => rw [Functor.map_add]; exact add_mem ha hb
  | smul r a ha =>
    obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
    · rw [zero_smul, Functor.map_zero]
      exact zero_mem _
    · rwa [one_smul]
  | freeMk C => exact Submodule.mem_iSup_of_mem C.deg (Submodule.subset_span ⟨C, rfl, rfl⟩)

/-- A homogeneous morphism is the class of a homogeneous formal combination. -/
theorem exists_map_eq {d : ℤ} {f : CobEll.of O ⟶ CobEll.of O'}
    (hf : f ∈ CobEll.homogeneous O O' d) :
    ∃ c ∈ Cob3Dot.homogeneous (ZMod 2) O O' d, (CobEll.quotient k).map c = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl, rfl⟩ := hx
    exact ⟨_, C.deg_eq_degree ▸ Cob3Dot.freeMk_mem_homogeneous (ZMod 2) C, rfl⟩
  | zero => exact ⟨0, zero_mem _, (CobEll.quotient k).map_zero _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, (CobEll.quotient k).map_add⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
    · exact ⟨0, zero_mem _, ((CobEll.quotient k).map_zero _ _).trans (zero_smul _ _).symm⟩
    · exact ⟨a, ha, (one_smul _ _).symm⟩

/-- The homogeneous morphisms of distinct degrees are independent. -/
theorem iSupIndep_homogeneous (O O' : Smoothing k) : iSupIndep (CobEll.homogeneous O O') := by
  intro d
  rw [Submodule.disjoint_def]
  intro f hf hf'
  obtain ⟨c, hc, rfl⟩ := exists_map_eq hf
  obtain ⟨c', hc', hcc'⟩ : ∃ c' : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O',
      Cob3Dot.degPart (ZMod 2) d c' = 0 ∧
        (CobEll.quotient k).map c' = (CobEll.quotient k).map c := by
    refine Submodule.iSup_induction (fun e => ⨆ (_ : e ≠ d), CobEll.homogeneous O O' e)
      (motive := fun f => ∃ c' : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O',
        Cob3Dot.degPart (ZMod 2) d c' = 0 ∧ (CobEll.quotient k).map c' = f) hf' ?_ ?_ ?_
    · intro e x hx
      by_cases he : e = d
      · rw [iSup_neg (fun h => h he), Submodule.mem_bot] at hx
        exact ⟨0, Cob3Dot.degPart_zero _ d, ((CobEll.quotient k).map_zero _ _).trans hx.symm⟩
      · rw [iSup_pos he] at hx
        obtain ⟨c', hc', rfl⟩ := exists_map_eq hx
        exact ⟨c', Cob3Dot.degPart_of_mem_of_ne _ he hc', rfl⟩
    · exact ⟨0, Cob3Dot.degPart_zero _ d, (CobEll.quotient k).map_zero _ _⟩
    · rintro x y ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
      exact ⟨c₁ + c₂, by rw [Cob3Dot.degPart_add, h₁, h₂, add_zero],
        (CobEll.quotient k).map_add⟩
  have h1 : c - c' ∈ KhovanovB.Wehrli.localIdeal _ _ :=
    (CategoryTheory.Quotient.functor_map_eq_iff (KhovanovB.Wehrli.localRel k) c c').1 hcc'.symm
  have h2 := degPart_mem_localIdeal d h1
  rw [sub_eq_add_neg, Cob3Dot.degPart_add, Cob3Dot.degPart_neg, hc', neg_zero, add_zero,
    Cob3Dot.degPart_of_mem _ hc] at h2
  exact ((CategoryTheory.Quotient.functor_map_eq_iff (KhovanovB.Wehrli.localRel k) c 0).2
    (show c - 0 ∈ KhovanovB.Wehrli.localIdeal _ _ by rwa [sub_zero])).trans ((CobEll.quotient k).map_zero _ _)

/-- **Wehrli's category is graded**: the morphisms between two smoothings are the direct sum of
those of the various degrees. -/
theorem isInternal_homogeneous (O O' : Smoothing k) :
    DirectSum.IsInternal (CobEll.homogeneous O O') :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_homogeneous O O')
    (iSup_homogeneous O O')

/-- A dotted cobordism whose class is not zero has its own degree only. -/
theorem homMk_mem_homogeneous_iff (C : DottedCobordism O O') (d : ℤ) :
    CobEll.homMk C ∈ CobEll.homogeneous O O' d ↔ CobEll.homMk C = 0 ∨ C.deg = d := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact hne.1 (Submodule.disjoint_def.1
      ((iSupIndep_homogeneous O O').pairwiseDisjoint hne.2) _
        (Submodule.subset_span ⟨C, rfl, rfl⟩) h)
  · rintro (h | h)
    · rw [h]
      exact zero_mem _
    · exact Submodule.subset_span ⟨C, h, rfl⟩

end StatementNotions.WehrliGrading

end
