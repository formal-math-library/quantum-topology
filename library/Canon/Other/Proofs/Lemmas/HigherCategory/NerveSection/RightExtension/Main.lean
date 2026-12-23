import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.InnerExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CriticalCells

/-!
# Extending a section from the pieces of a cut

When the values at an object outside both pieces of a cut, at its units and at their common part
are up to homotopy products over cells, a section on a subcomplex holding the chains in the pieces
extends to the whole nerve, units going to equivalences.

The chains are added in the order of their last object outside both pieces: first those whose
later objects are reached by units, then, pairing by reflection, those with later objects in the
common part, the first and the second piece.

## Main results

* `Canon.IsReflectiveCut.exists_extension`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.IsReflectiveCut

open NerveReflection (IsReflection)

variable {I E : Type} [SmallCategory I] [SmallCategory E] {PL PR : E → Prop} {G : E ⥤ I}
  {F : I ⥤ SSet.{u}} {S : (nerve E).Subcomplex} {p : ℕ}

/-- The allowed arrows with those into a class. -/
def allow (P : E → Prop) (W : Arrow E → Prop) (a : Arrow E) : Prop :=
  W a ∨ P a.right

/-- A unit is in the stage of its source. -/
theorem mem_stage_of_isUnit {k : ℕ} {e : (nerve E) _⦋1⦌}
    (he : IsUnit PL PR (Arrow.mk (e : ComposableArrows E 1).hom))
    {W : Arrow E → Prop} (hW : ∀ a, IsUnit PL PR a → W a) :
    e ∈ (stage S fun _ x ↦ IsTailed PL PR W k x).obj _ := by
  let w : ComposableArrows E 1 := e
  refine mem_stage_of (isFaceClosed_isTailed W k) ⟨fun i hi ↦ ?_, fun j i hji hj hi _ _ ↦ ?_⟩
  · obtain rfl : i = 1 := by fin_cases i <;> simp at hi ⊢
    rcases he with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
    exacts [Or.inl he.1, Or.inr he.1, Or.inl he.1.1]
  · obtain rfl : i = 1 := by fin_cases i <;> simp at hi ⊢
    obtain rfl : j = 0 := by fin_cases j <;> simp at hj hi ⊢; omega
    exact hW _ he

/-- One reflection step keeps units going to equivalences. -/
theorem exists_extension_part (h : IsReflectiveCut PL PR) (hS : IsDeletionInvariant PL PR S)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) {P : E → Prop} (hP : IsPart PL PR P)
    {W : Arrow E → Prop} (hW : ∀ a, IsUnit PL PR a → W a)
    (hentry : ∀ {y e z : E} (f : y ⟶ e) (g : e ⟶ z), ¬PL y → ¬PR y → ¬P e → (PL e ∨ PR e) →
      W (Arrow.mk f) → IsReflection P g → W (Arrow.mk (f ≫ g)))
    (s : NerveSection ((stage S fun _ x ↦ IsTailed PL PR W p x).ι ≫ nerveMap G) F)
    (hs : HasUnitEquivalences PL PR s) :
    ∃ t : NerveSection ((stage S fun _ x ↦ IsTailed PL PR (allow P W) p x).ι ≫ nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ}
        (x : (stage S fun _ x ↦ IsTailed PL PR W p x : SSet).obj m),
        t.app ⟨x.1, stage_mono S (fun _ _ hx ↦ ⟨hx.1, fun j i h hj hi hl hr ↦
          Or.inl (hx.2 j i h hj hi hl hr)⟩) m x.2⟩ = s.app x) ∧
      HasUnitEquivalences PL PR t := by
  obtain ⟨t, ht⟩ := NerveSection.exists_extension_reflection (p := nerveMap G) hF
    (h.data_stage (p := p) hS hP (W := W) (W' := allow P W) (fun a ha hn ↦ ha.resolve_left hn)
      (fun _ ha ↦ Or.inr ha)
      (fun η hl hr hη ↦ hW _ (isUnit_of_isReflection hP (fun hy ↦ by
        rcases hP with rfl | rfl | rfl
        exacts [hl hy, hr hy, hl hy.1]) hη))
      (fun f g hl hr he he' hf hg ↦ hentry f g hl hr he he'
        (hf.resolve_right he) hg))
    (stage_mono S fun _ _ hx ↦ ⟨hx.1, fun j i h hj hi hl hr ↦
      Or.inl (hx.2 j i h hj hi hl hr)⟩) s
  refine ⟨t, fun {_} x ↦ ht x, fun e he ↦ ?_⟩
  exact SSet.isEquivalenceEdge_of_edge_eq
    (e := SSet.Edge.mk' (s.app ⟨e.1, mem_stage_of_isUnit he hW⟩)) (ht _).symm (hs _ he)

/-- The chains inside from one vertex later extend a section on those inside from one vertex. -/
theorem exists_extension_succ (h : IsReflectiveCut PL PR) (hS : IsDeletionInvariant PL PR S)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hG : HasSegalCorners PL PR G F)
    (s : NerveSection ((stage S fun _ x ↦ IsInsideFrom PL PR p x).ι ≫ nerveMap G) F)
    (hs : HasUnitEquivalences PL PR s) :
    ∃ t : NerveSection ((stage S fun _ x ↦ IsInsideFrom PL PR (p + 1) x).ι ≫ nerveMap G) F,
      HasUnitEquivalences PL PR t ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : (stage S fun _ x ↦ IsInsideFrom PL PR p x : SSet).obj m),
        t.app ⟨x.1, stage_mono S (fun _ _ hx i hi ↦ hx i (Nat.le_of_succ_le hi)) m x.2⟩ =
          s.app x := by
  obtain ⟨t₀, h₀, he₀⟩ := exists_extension_critical h hS hG s hs
  obtain ⟨t₁, h₁, he₁⟩ := exists_extension_part h hS hF (P := cutMid PL PR) (Or.inr (Or.inr rfl))
    (W := IsUnit PL PR) (fun _ ha ↦ ha)
    (fun {y e z} f g hl _ he _ hf hg ↦ by
      refine isUnit_of_isReflection (Or.inr (Or.inr rfl)) (fun hy ↦ hl hy.1) ?_
      rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩ | ⟨-, hf⟩
      exacts [isReflection_comp (fun _ hz ↦ hz.1) hf hg, isReflection_comp (fun _ hz ↦ hz.2) hf hg,
        absurd hf.1 he]) t₀ he₀
  let W₁ : Arrow E → Prop := allow (cutMid PL PR) (IsUnit PL PR)
  obtain ⟨t₂, h₂, he₂⟩ := exists_extension_part h hS hF (P := PL) (Or.inl rfl) (W := W₁)
    (fun _ ha ↦ Or.inl ha)
    (fun f g _ _ he he' _ hg ↦ Or.inr ⟨hg.1, h.mem_right g (he'.resolve_left he)⟩) t₁ he₁
  obtain ⟨t₃, h₃, he₃⟩ := exists_extension_part h hS hF (P := PR) (Or.inr (Or.inl rfl))
    (W := allow PL W₁) (fun _ ha ↦ Or.inl (Or.inl ha))
    (fun f g _ _ he he' _ hg ↦ Or.inl (Or.inr ⟨h.mem_left g (he'.resolve_right he), hg.1⟩)) t₂ he₂
  have hle : (stage S fun _ x ↦ IsInsideFrom PL PR (p + 1) x) ≤
      stage S fun _ x ↦ IsTailed PL PR (allow PR (allow PL W₁)) p x :=
    stage_mono S fun _ x hx ↦ ⟨fun i hi ↦ hx i hi, fun _ i _ _ hi _ _ ↦
      (hx i hi).elim (fun hm ↦ Or.inl (Or.inr hm)) Or.inr⟩
  refine ⟨t₃.pullback (Subfunctor.homOfLe hle), fun e he ↦ he₃ ⟨e.1, hle _ e.2⟩ he,
    fun {m} x ↦ ?_⟩
  exact (h₃ _).trans ((h₂ _).trans ((h₁ _).trans (h₀ x)))

/-- A section on a subcomplex holding the chains in the pieces of a cut extends to the nerve when
the values have Segal corners, units going to equivalences. -/
theorem exists_extension (h : IsReflectiveCut PL PR) (hS : IsDeletionInvariant PL PR S)
    (hin : ∀ {k : ℕ} (x : (nerve E) _⦋k⦌), IsInsideFrom PL PR 0 (x : ComposableArrows E k) →
      x ∈ S.obj _)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hG : HasSegalCorners PL PR G F)
    (s : NerveSection (S.ι ≫ nerveMap G) F) (hs : HasUnitEquivalences PL PR s) :
    ∃ t : NerveSection (nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m), t.app x.1 = s.app x) ∧
      ∀ e : (nerve E) _⦋1⦌, IsUnit PL PR (Arrow.mk (e : ComposableArrows E 1).hom) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)) := by
  let P : ℕ → (nerve E).Subcomplex := fun n ↦ stage S fun _ x ↦ IsInsideFrom PL PR n x
  have h₀ : P 0 ≤ S := fun m x hx ↦ by
    rcases hx with hx | ⟨k, y, g, hy, rfl⟩
    exacts [hx, S.map g.op (hin y.1 hy)]
  obtain ⟨t, ht, ht'⟩ := NerveSection.exists_of_stages (p := nerveMap G) (F := F) P
    (fun n ↦ stage_mono S fun _ _ hx i hi ↦ hx i (Nat.le_of_succ_le hi)) (Q := ⊤)
    (fun _ _ _ _ ↦ trivial)
    (fun {m} x _ ↦ ⟨m.unop.len + 1, mem_stage_of (k := m.unop.len) (isFaceClosed_isInsideFrom _)
      fun i hi ↦ absurd hi (not_le.2 i.isLt)⟩)
    (fun _ t ↦ HasUnitEquivalences PL PR t) (s.pullback (Subfunctor.homOfLe h₀))
    (fun e he ↦ hs ⟨e.1, h₀ _ e.2⟩ he)
    fun n t ht ↦ exists_extension_succ h hS hF hG t ht
  refine ⟨{ app := fun x ↦ t.app ⟨x, trivial⟩, compat := fun g x ↦ t.compat g ⟨x, trivial⟩ },
    fun {m} x ↦ ht ⟨x.1, le_stage S _ m x.2⟩, fun e he ↦ ?_⟩
  obtain ⟨u, hu, htu⟩ := ht' 2
  have heP : e ∈ (P 2).obj _ := mem_stage_of (k := 1) (isFaceClosed_isInsideFrom _)
    fun i hi ↦ absurd hi (not_le.2 i.isLt)
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' (u.app ⟨e, heP⟩)) (htu _).symm
    (hu _ he)

end Canon.IsReflectiveCut
