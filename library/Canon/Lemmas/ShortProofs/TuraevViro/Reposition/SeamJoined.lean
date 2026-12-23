/-
The spine of three parts joined one after the other, read on the parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.JoinedSpine
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns

/-!
# Spines joined twice

A spine joined from a part and a surface, whose spine is itself joined from two parts, holds the
spine darts of the three parts off the two seams and the two edges between the marks.  This is
the shape in which the rims of the seamed trees take their spine.

## Main results

* `IsJoinedSpine.edge_mem_iff_parts`: **the twice joined spine read on the parts.**
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex CombinatorialMapB Set Function

variable {n n' na nb n₃ : ℕ} {ι ι' ιa ιb ι₃ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {Ka : PreAbstractSimplicialComplex (Fin na)}
  {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na} {Kb : PreAbstractSimplicialComplex (Fin nb)}
  {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb} {K₃ : PreAbstractSimplicialComplex (Fin n₃)}
  {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃} {S : _root_.TuraevViro.DiscClosure K P v}
  {T₁ : _root_.TuraevViro.DiscClosure K' P' v'} {Ua : _root_.TuraevViro.DiscClosure Ka Pa va}
  {Ub : _root_.TuraevViro.DiscClosure Kb Pb vb} {U₃ : _root_.TuraevViro.DiscClosure K₃ P₃ v₃}
  {Γ : Set K.OrdEdge} {Γ₁ : Set K'.OrdEdge} {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge}
  {Γ₃ : Set K₃.OrdEdge} {i : Fin n' → Fin n} {ea : Fin na → Fin n} {eb : Fin nb → Fin n}
  {e₃ : Fin n₃ → Fin n} {aA : ιa} {bB : ιb} {cA cB : ι₃} {c : ι'}

/-- **The twice joined spine read on the parts.**  An edge is in it when it is a spine edge of
the outer part or of one of the two others off the seams, or one of the edges between marks. -/
theorem IsJoinedSpine.edge_mem_iff_parts
    (h₁ : IsJoinedSpine T₁ Γ₁ i Ua Γa aA ea U₃ Γ₃ cA e₃)
    (h : IsJoinedSpine S Γ id Ub Γb bB eb T₁ Γ₁ c i)
    (f₃ : IsTurnPart S U₃ e₃) (fa : IsTurnPart S Ua ea) (fb : IsTurnPart S Ub eb)
    (hside : ∀ x, T₁.toMap.face x = Sum.inr c →
      ∃ z, U₃.toMap.face z = Sum.inr cB ∧ Prod.map i i x.1 = Prod.map e₃ e₃ z.1)
    (hface : ∀ x z, U₃.toMap.face z = Sum.inr cB → Prod.map i i x.1 = Prod.map e₃ e₃ z.1 →
      T₁.toMap.face x = Sum.inr c)
    (hm : i (v' c) = e₃ (v₃ cB)) {u₁ u₂ : K.Dart} (hu₁ : u₁.1 = (e₃ (v₃ cA), ea (va aA)))
    (hu₂ : u₂.1 = (e₃ (v₃ cB), eb (vb bB))) (x : K.Dart) :
    S.toMap.edge x ∈ Γ ↔
      (∃ z, (U₃.toMap.edge z ∈ offCircle U₃.toMap Γ₃ (Sum.inr cA) ∧
          U₃.toMap.edge z ∈ offCircle U₃.toMap Γ₃ (Sum.inr cB)) ∧ f₃.dart z = x) ∨
        (∃ z, Ua.toMap.edge z ∈ offCircle Ua.toMap Γa (Sum.inr aA) ∧ fa.dart z = x) ∨
        (∃ z, Ub.toMap.edge z ∈ offCircle Ub.toMap Γb (Sum.inr bB) ∧ fb.dart z = x) ∨
        x ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂] := by
  have hflip : ∀ d : K.Dart, (S.toMap.flip d).1 = d.1.swap := fun d => rfl
  constructor
  · intro hx
    rcases (h.mem_iff x).1 hx with ⟨z, hz, e⟩ | ⟨y, hy, e⟩ | e | e
    · exact Or.inr (Or.inr (Or.inl ⟨z, hz, Subtype.ext e.symm⟩))
    · obtain ⟨hyΓ, hy₁, hy₂⟩ := edge_mem_offCircle.1 hy
      rcases (h₁.mem_iff y).1 hyΓ with ⟨z, hz, e'⟩ | ⟨z, hz, e'⟩ | e' | e'
      · exact Or.inr (Or.inl ⟨z, hz, Subtype.ext (e.trans e').symm⟩)
      · refine Or.inl ⟨z, ⟨hz, edge_mem_offCircle.2 ⟨hz.1, fun hf => hy₁ ?_, fun hf => hy₂ ?_⟩⟩,
          Subtype.ext (e.trans e').symm⟩
        · exact hface y z hf e'
        · exact hface _ _ hf (congrArg Prod.swap e')
      · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl
          (Subtype.ext ((e.trans e').trans (by rw [hflip, hu₁]; rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (List.mem_cons.2 (Or.inl
          (Subtype.ext ((e.trans e').trans hu₁.symm))))))
    · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton.2 (Subtype.ext (e.trans (by
          rw [hflip, hu₂, hm]; rfl)))))))))
    · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons.2 (Or.inl (Subtype.ext (e.trans (by rw [hu₂, hm])))))))))
  · -- an edge of the inner surface off the circle `c`
    have key : ∀ y : K'.Dart, T₁.toMap.edge y ∈ Γ₁ →
        (∀ z, U₃.toMap.face z = Sum.inr cB → Prod.map i i y.1 ≠ Prod.map e₃ e₃ z.1 ∧
          Prod.map i i y.1.swap ≠ Prod.map e₃ e₃ z.1) →
        ∀ x : K.Dart, x.1 = Prod.map i i y.1 → S.toMap.edge x ∈ Γ := fun y hy hoff x e => by
      refine (h.mem_iff x).2 (Or.inr (Or.inl ⟨y, edge_mem_offCircle.2
        ⟨hy, fun hf => ?_, fun hf => ?_⟩, e⟩))
      · obtain ⟨z, hz, e'⟩ := hside y hf
        exact (hoff z hz).1 e'
      · obtain ⟨z, hz, e'⟩ := hside _ hf
        exact (hoff z hz).2 e'
    rintro (⟨z, ⟨hA, hB⟩, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hx)
    · obtain ⟨y, hy⟩ := h₁.exists_right z
      obtain ⟨-, hB₁, hB₂⟩ := edge_mem_offCircle.1 hB
      refine key y ((h₁.mem_iff y).2 (Or.inr (Or.inl ⟨z, hA, hy⟩))) (fun w hw => ⟨fun e' => ?_,
        fun e' => ?_⟩) _ hy.symm
      · exact hB₁ (by rwa [show z = w from Subtype.ext
          (h₁.injective_right.prodMap h₁.injective_right (hy.symm.trans e'))])
      · exact hB₂ (by rwa [show U₃.toMap.flip z = w from Subtype.ext
          (h₁.injective_right.prodMap h₁.injective_right
            ((congrArg Prod.swap hy).symm.trans e'))])
    · obtain ⟨y, hy⟩ := h₁.exists_left z
      refine key y ((h₁.mem_iff y).2 (Or.inl ⟨z, hz, hy⟩)) (fun w _ => ⟨fun e' => ?_,
        fun e' => ?_⟩) _ hy.symm
      · exact h₁.disjoint _ _ (congrArg Prod.fst (hy.symm.trans e'))
      · exact h₁.disjoint _ _ (congrArg Prod.fst ((congrArg Prod.swap hy).symm.trans e'))
    · exact (h.mem_iff _).2 (Or.inl ⟨z, hz, rfl⟩)
    · obtain ⟨y, hy⟩ := h₁.exists_cut
      have hcut : ∀ w, Prod.map i i y.1 ≠ Prod.map e₃ e₃ w ∧
          Prod.map i i y.1.swap ≠ Prod.map e₃ e₃ w := fun w =>
        ⟨fun e' => h₁.disjoint _ _ (congrArg Prod.fst (hy.symm.trans e')),
          fun e' => h₁.disjoint _ _ (congrArg Prod.snd ((congrArg Prod.swap hy).symm.trans e'))⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine key y.swap ((h₁.mem_iff _).2 (Or.inr (Or.inr (Or.inr (congrArg Prod.swap hy)))))
          (fun w _ => (hcut w.1).symm) _ ?_
        exact hu₁.trans (congrArg Prod.swap hy).symm
      · refine key y ((h₁.mem_iff _).2 (Or.inr (Or.inr (Or.inl hy)))) (fun w _ => hcut w.1) _ ?_
        rw [hflip, hu₁]
        exact hy.symm
      · exact (h.mem_iff _).2 (Or.inr (Or.inr (Or.inr (hu₂.trans (by rw [hm])))))
      · refine (h.mem_iff _).2 (Or.inr (Or.inr (Or.inl ?_)))
        show (S.toMap.flip u₂).1 = _
        rw [hflip, hu₂, hm]
        rfl

end ShortProofs.TuraevViroExtended
