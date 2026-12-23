import Canon.StatementNotions.WebsterWilliamson.OpenPart

/-!
# Intersections and unions of open substacks

## Main results

* `WebsterWilliamson.QuotientStack.OpenPart.exists_inter`: the intersection of two open substacks.
* `WebsterWilliamson.QuotientStack.OpenPart.exists_union`: the union of a set of open substacks.
-/

namespace WebsterWilliamson.QuotientStack.OpenPart

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The intersection of two open substacks is an open substack. -/
theorem exists_inter (U V : OpenPart S) : ∃ W : OpenPart S,
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A := by
  refine ⟨⟨fun A _ _ ↦ ⟨{x | x ∈ U.1 A ∧ x ∈ V.1 A}, fun g _ h ↦
    ⟨(U.1 A).smul_mem g h.1, (V.1 A).smul_mem g h.2⟩⟩, fun A _ _ x ↦ ?_⟩, fun _ _ _ _ ↦ .rfl⟩
  obtain ⟨I, hI⟩ := U.2 A x
  obtain ⟨J, hJ⟩ := V.2 A x
  refine ⟨I * J, fun B _ _ f ↦ (and_congr (hI B f) (hJ B f)).trans ?_⟩
  rw [Ideal.map_mul]
  exact ⟨fun h ↦ by rw [h.1, h.2, Ideal.top_mul],
    fun h ↦ inf_eq_top_iff.1 (top_le_iff.1 (h ▸ Ideal.mul_le_inf))⟩

/-- The union of open substacks is an open substack. -/
theorem exists_union (T : Set (OpenPart S)) : ∃ W : OpenPart S, (∀ V ∈ T, V.1 ≤ W.1) ∧
    ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L → ∃ V ∈ T, x ∈ V.1 L := by
  refine ⟨⟨fun A _ _ ↦ ⟨{x | ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L),
    ∃ V ∈ T, mapPoint f x ∈ V.1 L}, fun g x h L _ _ f ↦ ?_⟩, fun A _ _ x ↦ ?_⟩,
      fun V hV A _ _ x hx L _ _ f ↦ ⟨V, hV, map f hx⟩, fun L _ _ x hx ↦ ?_⟩
  · obtain ⟨V, hV, h⟩ := h L f
    exact ⟨V, hV, mapPoint_smul f g x ▸ (V.1 L).smul_mem _ h⟩
  · choose I hI using fun V : OpenPart S ↦ V.2 A x
    have key {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L) :
        (∀ V ∈ T, mapPoint f x ∉ V.1 L) ↔ ⨆ V ∈ T, I V ≤ RingHom.ker f := by
      simp only [hI, iSup_le_iff, ← Ideal.map_eq_bot_iff_le_ker]
      exact forall₂_congr fun V _ ↦
        ⟨(Ideal.eq_bot_or_top _).resolve_right, fun h ↦ h ▸ bot_ne_top⟩
    refine ⟨⨆ V ∈ T, I V, fun B _ _ f ↦ ⟨fun h ↦ ?_, fun h L _ _ g ↦ ?_⟩⟩
    · by_contra hf
      obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ hf
      let := Ideal.Quotient.field M
      obtain ⟨V, hV, h⟩ := h (B ⧸ M) (Ideal.Quotient.mkₐ k M)
      exact (key ((Ideal.Quotient.mkₐ k M).comp f)).2 (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2
        (hM' (Ideal.mem_map_of_mem f ha))) V hV
          (mapPoint_comp (Ideal.Quotient.mkₐ k M) f x ▸ h)
    · by_contra! h'
      simp only [← mapPoint_comp] at h'
      have h₁ : (⨆ V ∈ T, I V).map f ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.2 ((key _).1 h')
      exact RingHom.ker_ne_top g (top_le_iff.1 (h ▸ h₁))
  · simpa using hx L (AlgHom.id k L)

end WebsterWilliamson.QuotientStack.OpenPart
