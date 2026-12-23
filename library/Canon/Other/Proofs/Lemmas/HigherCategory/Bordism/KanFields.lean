import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# The spaces of bordisms with fields are Kan complexes

Fields on families glue along finite closed covers of the simplex, so a horn of families with
fields is filled as one of families. Framed and structured bordisms are cases.

## Main results

* `Canon.kanComplex_fieldStructure`: bordisms with fields of any kind form Kan complexes.
* `Canon.kanComplex_pBordFr`, `Canon.kanComplex_pBordStructured`: the framed and structured cases.
-/

open CategoryTheory Opposite Simplicial Set

namespace Canon.Bordism.StructuredFamily

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- Two families with fields have the same member, with the same values, over a pair of
parameters. -/
def SameFieldMember (x : StructuredFamily (fieldStructure D) m k a) (s : TopologicalSimplex a.len)
    (y : StructuredFamily (fieldStructure D) m k b) (s' : TopologicalSimplex b.len) : Prop :=
  x.family.SameMember s y.family s' ∧ ∀ e (he : (e, s) ∈ x.family.total)
    (he' : (e, s') ∈ y.family.total),
    (x.str : TangentField D x.family.total).value ⟨_, he⟩ =
      (y.str : TangentField D y.family.total).value ⟨_, he'⟩

variable {x : StructuredFamily (fieldStructure D) m k a} {s : TopologicalSimplex a.len}
  {y : StructuredFamily (fieldStructure D) m k b} {s' : TopologicalSimplex b.len}

/-- Having the same member is symmetric. -/
theorem SameFieldMember.symm (h : x.SameFieldMember s y s') : y.SameFieldMember s' x s :=
  ⟨h.1.symm, fun e he he' ↦ (h.2 e he' he).symm⟩

/-- Having the same member is transitive. -/
theorem SameFieldMember.trans {c : SimplexCategory} {z : StructuredFamily (fieldStructure D) m k c}
    {s'' : TopologicalSimplex c.len} (h : x.SameFieldMember s y s')
    (h' : y.SameFieldMember s' z s'') : x.SameFieldMember s z s'' :=
  ⟨h.1.trans h'.1, fun e he he' ↦ (h.2 e he ((h.1.mem_total_iff e).1 he)).trans (h'.2 e _ he')⟩

/-- A family pulled back has the members of the family. -/
theorem sameFieldMember_reindex (y : StructuredFamily (fieldStructure D) m k b) (f : a ⟶ b)
    (s : TopologicalSimplex a.len) :
    (y.reindex some (fun _ ↦ OrderHom.id) f).SameFieldMember s y (TopologicalSimplex.map f s) :=
  ⟨BordismFamily.sameMember_reindex y.family f s, fun _ _ _ ↦ rfl⟩

/-- Families with fields with the same members and values are equal. -/
theorem eq_of_sameFieldMember {x y : StructuredFamily (fieldStructure D) m k a}
    (h : ∀ s, x.SameFieldMember s y s) : x = y :=
  eq_of_value_eq (BordismFamily.eq_of_sameMember fun s ↦ (h s).1)
    fun p hp hp' ↦ (h p.2).2 p.1 hp hp'

variable {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex b.len)}

/-- Fields given on families glued along a finite closed cover glue when they agree. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex a.len))
    (s : ι → StructuredFamily (fieldStructure D) m k a)
    (τ : BordismFamily n m k b.len)
    (hτ : ∀ j (x : C j), τ.SameMember x (s j).family (r j x))
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j') e
      (he : (e, r j ⟨x, h⟩) ∈ (s j).family.total) (he' : (e, r j' ⟨x, h'⟩) ∈ (s j').family.total),
      ((s j).str : TangentField D (s j).family.total).value ⟨_, he⟩ =
        ((s j').str : TangentField D (s j').family.total).value ⟨_, he'⟩) :
    ∃ φ : TangentField D τ.total, ∀ j (x : C j) e (he : (e, x.1) ∈ τ.total)
      (he' : (e, r j x) ∈ (s j).family.total),
      φ.value ⟨_, he⟩ = ((s j).str : TangentField D (s j).family.total).value ⟨_, he'⟩ := by
  choose sel hsel using hcov
  have hmem : ∀ p : τ.total,
      (p.1.1, r (sel p.1.2) ⟨p.1.2, hsel p.1.2⟩) ∈ (s (sel p.1.2)).family.total := fun p ↦
    ((hτ _ ⟨p.1.2, hsel p.1.2⟩).mem_total_iff p.1.1).1 p.2
  let v : τ.total → D.Value := fun p ↦
    ((s (sel p.1.2)).str : TangentField D (s (sel p.1.2)).family.total).value ⟨_, hmem p⟩
  have hval : ∀ j (x : C j) e (he : (e, x.1) ∈ τ.total)
      (he' : (e, r j x) ∈ (s j).family.total),
      v ⟨_, he⟩ = ((s j).str : TangentField D (s j).family.total).value ⟨_, he'⟩ :=
    fun j x e he he' ↦
    hagree _ j x.1 (hsel x.1) x.2 e (hmem ⟨_, he⟩) he'
  have hcont : Continuous v := by
    refine (locallyFinite_of_finite fun j ↦ {p | (p : τ.total).1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p.1.2, hsel p.1.2⟩)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val))
      fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    have hm : ∀ x : {p | (p : τ.total).1.2 ∈ C j},
        (x.1.1.1, r j ⟨x.1.1.2, x.2⟩) ∈ (s j).family.total := fun x ↦
      ((hτ j ⟨_, x.2⟩).mem_total_iff x.1.1.1).1 x.1.2
    have hmap : Continuous fun x : {p | (p : τ.total).1.2 ∈ C j} ↦
        (⟨_, hm x⟩ : (s j).family.total) :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((r j).continuous.comp ((continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk _))).subtype_mk _
    exact ((TangentField.continuous_value (D := D) _).comp hmap).congr fun x ↦
      (hval j ⟨x.1.1.2, x.2⟩ x.1.1.1 x.1.2 (hm x)).symm
  exact ⟨{ value := v
           continuous_value := hcont
           isAdmissible := fun p ↦ by
             rw [(hτ _ ⟨p.1.2, hsel p.1.2⟩).verticalTangent_total p.1.1]
             exact ((s (sel p.1.2)).str : TangentField D _).isAdmissible ⟨_, hmem p⟩ }, hval⟩

end Canon.Bordism.StructuredFamily

namespace Canon

open Bordism

variable {n : ℕ}

/-- The values of the Gamma-space of bordisms with fields of any kind are Kan complexes. -/
theorem kanComplex_fieldStructure (D : FieldType n) (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((StructuredFamily.gammaSpace (fieldStructure D)).obj A) := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  let s : {j // j ≠ i} →
      StructuredFamily (fieldStructure D) A.1.card (fun i ↦ (A.2.unop i).len) ⦋l⦌ := fun j ↦
    SSet.yonedaEquiv (f j.1 j.2)
  have hs : ∀ j k a b, TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k.1) b →
        (s j).SameFieldMember a (s k) b :=
    horn_face_agree hf (fun x a y b ↦ StructuredFamily.SameFieldMember x a y b)
      (fun _ _ ↦ ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩)
      (fun _ _ _ _ ↦ .symm)
      fun q _ x x' g g' he c ↦ by
        have he' : StructuredFamily.reindex x some (fun _ ↦ OrderHom.id) g =
            StructuredFamily.reindex x' some (fun _ ↦ OrderHom.id) g' := he
        have hfam : x.family.reindex some (fun _ ↦ OrderHom.id) g =
            x'.family.reindex some (fun _ ↦ OrderHom.id) g' := congrArg Sigma.fst he'
        have h₁ := BordismFamily.sameMember_reindex x.family g c
        have h₂ := BordismFamily.sameMember_reindex x'.family g' c
        refine ⟨h₁.symm.trans (hfam ▸ h₂), fun e hp hp' ↦ ?_⟩
        exact StructuredFamily.value_congr he' (p := (e, c)) ((h₁.mem_total_iff e).2 hp)
          ((h₂.mem_total_iff e).2 hp')
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := TopologicalSimplex.exists_hornRetraction i
  obtain ⟨τ, hτ⟩ := BordismFamily.exists_glue hC hcov r (fun j ↦ (s j).family)
    fun j k x h h' ↦ (hs j k _ _ (hov j k x h h')).1
  obtain ⟨φ, hφ⟩ := StructuredFamily.exists_glue (b := ⦋l + 1⦌) hC hcov r s τ hτ
    fun j k x h h' e ↦ (hs j k _ _ (hov j k x h h')).2 e
  refine ⟨SSet.yonedaEquiv.symm (⟨τ, φ⟩ : StructuredFamily (fieldStructure D) A.1.card
    (fun i ↦ (A.2.unop i).len) ⦋l + 1⦌), fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  refine StructuredFamily.eq_of_value_eq (y := s ⟨j, hj⟩)
    (BordismFamily.eq_of_sameMember fun u ↦ ?_) fun p hp hp' ↦ ?_
  · obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
    have h := hτ ⟨j, hj⟩ ⟨_, hu⟩
    rw [hr] at h
    exact (BordismFamily.sameMember_reindex τ (SimplexCategory.δ j) u).trans h
  · obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ p.2
    have hp₀ := ((BordismFamily.sameMember_reindex τ (SimplexCategory.δ j) p.2).mem_total_iff
      p.1).1 hp
    have hp₁ : (p.1, r ⟨j, hj⟩ ⟨_, hu⟩) ∈ (s ⟨j, hj⟩).family.total := hr.symm ▸ hp'
    refine (hφ ⟨j, hj⟩ ⟨_, hu⟩ p.1 hp₀ hp₁).trans ?_
    congr 2
    exact Prod.ext rfl hr

/-- The values of the Gamma-space of framed bordisms are Kan complexes. -/
theorem kanComplex_pBordFr (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((PBordFr n).obj A) :=
  have := isIso_ofFraming n
  have := kanComplex_fieldStructure (frameType n n) A
  kanComplex_of_iso ((asIso (ofFraming n)).app A).symm

/-- The values of the Gamma-space of structured bordisms are Kan complexes. -/
theorem kanComplex_pBordStructured (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
    (A : SegalGamma × (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((PBordStructured n P).obj A) :=
  have := isIso_ofTangentialStructure (n := n) (P := P)
  have := kanComplex_fieldStructure (structureClassType n P) A
  kanComplex_of_iso ((asIso (ofTangentialStructure n P)).app A).symm

end Canon
