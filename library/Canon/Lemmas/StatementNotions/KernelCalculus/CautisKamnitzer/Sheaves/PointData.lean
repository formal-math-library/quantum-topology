/-
What a point of a product sees of the line bundles of the factors.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepTransfer
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ZigzagPairing
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientPoints

/-!
# What a point of a product sees of the line bundles of the factors

A point sees the data of a line bundle of a factor as two neighbouring members of its chain and
those of the dual bundle as their annihilators.  A point of a triple product restricts to one of
each factor, the same along both projections to pairs.

## Main results

* `KernelCalculus.CautisKamnitzer.isSeenAs_lineData`,
  `KernelCalculus.CautisKamnitzer.isSeenAs_dualLineData`
* `KernelCalculus.CautisKamnitzer.exists_isTrivialisedBy_lineData`,
  `exists_isTrivialisedBy_dualLineData`
* `KernelCalculus.CautisKamnitzer.firstPoint`, `midPoint`, `lastPoint`: the restrictions to the
  factors. -/

noncomputable section

open AlgebraicGeometry GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) {C : Type} [CommRing C] {U : ChartSet n}
  (χ : chartOverlap hn U →+* C) (k : Fin n)

/-- A point sees a line bundle as two members of its chain. -/
theorem isSeenAs_lineData :
    (lineData hn d w k).IsSeenAs U χ (((chartChain hn U).map χ).member ((k : ℕ) + 1))
      (((chartChain hn U).map χ).member k) :=
  ⟨(member_map _ _ _).symm, (member_map _ _ _).symm⟩

/-- A point sees a dual line bundle as two annihilators. -/
theorem isSeenAs_dualLineData :
    (dualLineData hn d w k).IsSeenAs U χ
      (annihilatorVectors (((chartChain hn U).map χ).member k))
      (annihilatorVectors (((chartChain hn U).map χ).member ((k : ℕ) + 1))) := by
  have key (l : ℕ) : Submodule.span C ((χ ∘ ·) ''
      (annihilatorVectors ((chartChain hn U).member l) : Set _)) =
      annihilatorVectors (((chartChain hn U).map χ).member l) := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun c hc => mem_span_annihilator_of_mem_map χ l hc
    rintro _ ⟨c, hc, rfl⟩
    rw [member_map]
    exact comp_mem_annihilatorVectors χ hc
  exact ⟨key _, key _⟩

omit χ in
/-- Line bundles are trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_lineData (V : ChartSet n) :
    ∃ g φ η, (lineData hn d w k).IsTrivialisedBy V g φ η := by
  obtain ⟨c, e, η, h, he, hc⟩ := exists_isStepBasis_homogeneous hn d w V k.2
  exact ⟨e, c, η, isTrivialisedBy_lineData hn d w h he hc⟩

omit χ in
/-- Dual line bundles are trivialised on every intersection of charts. -/
theorem exists_isTrivialisedBy_dualLineData (V : ChartSet n) :
    ∃ g φ η, (dualLineData hn d w k).IsTrivialisedBy V g φ η := by
  obtain ⟨c, e, η, h, he, hc⟩ := exists_isStepBasis_homogeneous hn d w V k.2
  exact ⟨c, e, -η, isTrivialisedBy_dualLineData hn d w h he hc⟩

section Triple

variable {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
  {V : ChartSet b × ChartSet a × ChartSet c}
  (θ : ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring V →+* C)

/-- The restriction of a point of a triple product to the first factor. -/
@[reducible] def firstPoint : chartOverlap ha V.2.1 →+* C :=
  (θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
    (chartDiagram hc d w))).app V).toRingHom).comp
      ((Map.fst (chartDiagram ha d w) (chartDiagram hc d w)).app V.2).toRingHom

/-- The restriction of a point of a triple product to the middle factor. -/
@[reducible] def midPoint : chartOverlap hb V.1 →+* C :=
  θ.comp ((Map.fst (chartDiagram hb d w) ((chartDiagram ha d w).prod
    (chartDiagram hc d w))).app V).toRingHom

/-- The restriction of a point of a triple product to the last factor. -/
@[reducible] def lastPoint : chartOverlap hc V.2.2 →+* C :=
  (θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
    (chartDiagram hc d w))).app V).toRingHom).comp
      ((Map.snd (chartDiagram ha d w) (chartDiagram hc d w)).app V.2).toRingHom

omit χ k in
/-- The first factor along the first projection. -/
theorem comp_proj₁₂_fst :
    (θ.comp ((Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w)
      (chartDiagram hc d w)).app V).toRingHom).comp
        ((Map.fst (chartDiagram ha d w) (chartDiagram hb d w)).app _).toRingHom =
      firstPoint d w ha hb hc θ :=
  congrArg (fun g => θ.comp g.toRingHom) (Map.proj₁₂_app_comp_fst V)

omit χ k in
/-- The middle factor along the first projection. -/
theorem comp_proj₁₂_snd :
    (θ.comp ((Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w)
      (chartDiagram hc d w)).app V).toRingHom).comp
        ((Map.snd (chartDiagram ha d w) (chartDiagram hb d w)).app _).toRingHom =
      midPoint d w ha hb hc θ :=
  congrArg (fun g => θ.comp g.toRingHom) (Map.proj₁₂_app_comp_snd V)

omit χ k in
/-- The middle factor along the second projection. -/
theorem comp_proj₂₃_fst :
    (θ.comp ((Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w)
      (chartDiagram hc d w)).app V).toRingHom).comp
        ((Map.fst (chartDiagram hb d w) (chartDiagram hc d w)).app _).toRingHom =
      midPoint d w ha hb hc θ :=
  congrArg (fun g => θ.comp g.toRingHom) (Map.proj₂₃_app_comp_fst V)

omit χ k in
/-- The last factor along the second projection. -/
theorem comp_proj₂₃_snd :
    (θ.comp ((Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w)
      (chartDiagram hc d w)).app V).toRingHom).comp
        ((Map.snd (chartDiagram hb d w) (chartDiagram hc d w)).app _).toRingHom =
      lastPoint d w ha hb hc θ :=
  congrArg (fun g => θ.comp g.toRingHom) (Map.proj₂₃_app_comp_snd V)

variable {κ : Type}

omit χ k in
/-- A point sees data of the first factor along the first projection as its restriction does. -/
theorem isSeenAs_firstOf₁ {S : (chartDiagram ha d w).Subquotient κ} {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.2.1 (firstPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.fst (chartDiagram ha d w) (chartDiagram hb d w))).pullbackSpan
      (Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ (comp_proj₁₂_fst d w ha hb hc θ) h

omit χ k in
/-- A point sees data of the middle factor along the first projection as its restriction does. -/
theorem isSeenAs_midOf₁ {S : (chartDiagram hb d w).Subquotient κ} {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.1 (midPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.snd (chartDiagram ha d w) (chartDiagram hb d w))).pullbackSpan
      (Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ (comp_proj₁₂_snd d w ha hb hc θ) h

omit χ k in
/-- A point sees data of the middle factor along the second projection as its restriction does. -/
theorem isSeenAs_midOf₂ {S : (chartDiagram hb d w).Subquotient κ} {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.1 (midPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.fst (chartDiagram hb d w) (chartDiagram hc d w))).pullbackSpan
      (Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ (comp_proj₂₃_fst d w ha hb hc θ) h

omit χ k in
/-- A point sees data of the last factor along the second projection as its restriction does. -/
theorem isSeenAs_lastOf₂ {S : (chartDiagram hc d w).Subquotient κ} {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.2.2 (lastPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.snd (chartDiagram hb d w) (chartDiagram hc d w))).pullbackSpan
      (Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ (comp_proj₂₃_snd d w ha hb hc θ) h

omit χ k in
/-- A point sees data of the first of the outer factors as its restriction does. -/
theorem isSeenAs_firstOuter {S : (chartDiagram ha d w).Subquotient κ}
    {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.2.1 (firstPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.fst (chartDiagram ha d w) (chartDiagram hc d w))).pullbackSpan
      (Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod (chartDiagram hc d w)))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ rfl h

omit χ k in
/-- A point sees data of the last of the outer factors as its restriction does. -/
theorem isSeenAs_lastOuter {S : (chartDiagram hc d w).Subquotient κ} {num den : Submodule C (κ → C)}
    (h : S.IsSeenAs V.2.2 (lastPoint d w ha hb hc θ) num den) :
    ((S.pullbackSpan (Map.snd (chartDiagram ha d w) (chartDiagram hc d w))).pullbackSpan
      (Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod (chartDiagram hc d w)))).IsSeenAs
        V θ num den :=
  Subquotient.IsSeenAs.pullback_pullback _ _ rfl h

end Triple

end KernelCalculus.CautisKamnitzer

end
