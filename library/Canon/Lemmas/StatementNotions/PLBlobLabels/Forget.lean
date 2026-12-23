import Canon.Lemmas.StatementNotions.PLBlobLabels.Diagrams

/-!
# Forgetting a blob of a labelled diagram

## Main results

* `PLBlob.LocalRelations.exists_isForget`: the linear map that forgets a blob.
-/

open Function Set

universe w

noncomputable section

namespace PLBlob

variable {k n : ℕ}

open SystemOfFields

namespace LocalRelations

variable {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]

section

variable {P Q : Finset (Blob X)} {a b : Blob X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
include hQ

theorem subset_of_forall : P ⊆ Q := fun b hb => (hQ b).2 (.inr hb)

theorem minimal_of_not_lt (hb : Minimal (· ∈ P) b) (h : ¬a < b) : Minimal (· ∈ Q) b :=
  ⟨(hQ b).2 (.inr hb.1), fun c hc hcb => by
    obtain rfl | hc := (hQ c).1 hc
    · exact (hcb.eq_or_lt.resolve_right h).symm.le
    · exact hb.2 hc hcb⟩

theorem minimal_of_ne (hb : Minimal (· ∈ Q) b) (h : b ≠ a) : Minimal (· ∈ P) b :=
  ⟨((hQ b).1 hb.1).resolve_left h, fun _ hc hcb => hb.2 ((hQ _).2 (.inr hc)) hcb⟩

theorem minimal_of_lt (hb : Minimal (· ∈ P) b) (h : a < b) : Minimal (· ∈ Q) a :=
  ⟨(hQ a).2 (.inl rfl), fun c hc hca => by
    obtain rfl | hc := (hQ c).1 hc
    · exact le_rfl
    · exact absurd (hca.trans_lt h) (hb.not_lt hc)⟩

variable {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {x : S.Field X}
  {v v' : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C Q x v)
include hx

theorem isDiagram_gluedLabels : U.IsDiagram C P x (gluedLabels a x v) :=
  ⟨⟨hx.1.1.mono (subset_of_forall hQ), hx.1.2⟩, fun t ht => by
    rw [gluedLabels]
    split_ifs with h
    · exact U.mapDomain_mem_relOn hx.1.1 (minimal_of_lt hQ ht h) ((hQ t).2 (.inr ht.1)) h.le
        (hx.2 a (minimal_of_lt hQ ht h))
    · exact hx.2 t (minimal_of_not_lt hQ ht h)⟩

theorem isDiagram_of_not_minimal (h : ¬Minimal (· ∈ Q) a) : U.IsDiagram C P x v :=
  ⟨(isDiagram_gluedLabels hQ hx).1, fun t ht =>
    hx.2 t (minimal_of_not_lt hQ ht fun hat => h (minimal_of_lt hQ ht hat))⟩

theorem isDiagram_replace (ha' : Minimal (· ∈ Q) a) (h : ∀ b, Minimal (· ∈ P) b → ¬a < b)
    (e : S.Field a.ball) : U.IsDiagram C P (S.replace a e x) v :=
  ⟨⟨(hx.1.1.replace ha' e).mono (subset_of_forall hQ), (bd_replace a e x).symm ▸ hx.1.2⟩,
    fun t ht => by
      rw [U.relOn_replace hx.1.1 ha' ((hQ t).2 (.inr ht.1))]
      exact hx.2 t (minimal_of_not_lt hQ ht (h t ht))⟩

theorem diagram_gluedLabels_replace {t : Blob X} (h : ∃ b, Minimal (· ∈ P) b ∧ a < b)
    (ht : Minimal (· ∈ Q) t) (e : S.Field t.ball) :
    U.diagram C P (S.replace t e x) (gluedLabels a (S.replace t e x) v) =
      U.diagram C P x (gluedLabels a x v) := by
  obtain ⟨b, hb, hab⟩ := h
  have ha' := minimal_of_lt hQ hb hab
  have key : ∃ s, Minimal (· ∈ P) s ∧ ∃ f, S.replace t e x = S.replace s f x := by
    obtain rfl | hta := eq_or_ne t a
    · exact ⟨b, hb, _, (hx.1.1.replace_restrict ha' ((hQ b).2 (.inr hb.1)) hab.le e).symm⟩
    · exact ⟨t, minimal_of_ne hQ ht hta, e, rfl⟩
  obtain ⟨s, hs, f, hf⟩ := key
  refine (diagram_congr fun c hc => ?_).trans
    ((congrArg (U.diagram C P · _) hf).trans (diagram_replace (isDiagram_gluedLabels hQ hx) hs f))
  simp only [gluedLabels]
  split_ifs with hac
  · refine Finsupp.mapDomain_congr fun g hg => ?_
    have hg' := (U.bd_eq_of_mem (hx.2 a ha') g hg).symm
    obtain rfl | hta := eq_or_ne t a
    · rw [hx.1.1.replace_replace ha' hg']
    · rw [hx.1.1.replace_comm ha' ht hta.symm, (hx.1.1.replace ha' g).restrict_replace ht
        ((hQ c).2 (.inr hc.1)) fun h => ?_]
      obtain rfl := hc.eq_of_le ((minimal_of_ne hQ ht hta).1) h
      exact ht.not_lt ha'.1 hac
  · rfl

end

section

variable {P Q : Finset (Blob X)} {a b : Blob X} (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)}
include hQ

/-- Gluing the label of a twig into the label of the blob that becomes a twig. -/
theorem isMultilinear_gluedLabels (hP : Minimal (· ∈ Q) a → ∃ b, Minimal (· ∈ P) b ∧ a < b) :
    U.IsMultilinear C Q fun x v => U.diagram C P x (gluedLabels a x v) := by
  classical
  refine fun x v hx => ⟨fun v' h => diagram_congr fun b hb => ?_, fun t ht => ⟨fun e => ?_, ?_⟩⟩
  · simp only [gluedLabels]
    split_ifs with hab
    · rw [h a (minimal_of_lt hQ hb hab)]
    · exact h b (minimal_of_not_lt hQ hb hab)
  · by_cases ha' : Minimal (· ∈ Q) a
    · exact diagram_gluedLabels_replace hQ hx (hP ha') ht e
    · have hab : ∀ b, Minimal (· ∈ P) b → ¬a < b := fun b hb h => ha' (minimal_of_lt hQ hb h)
      have ht' := minimal_of_ne hQ ht fun h => ha' (h ▸ ht)
      refine (diagram_congr fun b hb => ?_).trans
        (diagram_replace (isDiagram_gluedLabels hQ hx) ht' e)
      rw [gluedLabels, gluedLabels, if_neg (hab b hb), if_neg (hab b hb)]
  · obtain rfl | hta := eq_or_ne t a
    · obtain ⟨b, hb, hab⟩ := hP ht
      obtain ⟨g, hg⟩ := exists_linearMap (isDiagram_gluedLabels hQ hx) hb
      refine ⟨g ∘ₗ (Finsupp.lmapDomain K K fun e => S.restrict b (S.replace t e x)).restrict
        fun u hu => U.mapDomain_mem_relOn hx.1.1 ht ((hQ b).2 (.inr hb.1)) hab.le hu,
        fun u => (hg _).trans (diagram_congr fun c hc => ?_)⟩
      obtain rfl | hcb := eq_or_ne c b
      · rw [update_self, gluedLabels, if_pos hab, update_self]
        rfl
      · rw [update_of_ne hcb, gluedLabels, gluedLabels, if_neg, if_neg, update_of_ne]
        · rintro rfl
          exact hb.not_lt hc.1 hab
        all_goals
          intro h
          obtain h | h := hx.1.1.le_or_le ((hQ b).2 (.inr hb.1)) ((hQ c).2 (.inr hc.1)) hab.le h.le
          exacts [hcb (hc.eq_of_le hb.1 h).symm, hcb (hb.eq_of_le hc.1 h)]
    · have ht' := minimal_of_ne hQ ht hta
      obtain ⟨g, hg⟩ := exists_linearMap (isDiagram_gluedLabels hQ hx) ht'
      refine ⟨g, fun u => (hg u).trans (diagram_congr fun c hc => ?_)⟩
      obtain rfl | hct := eq_or_ne c t
      · rw [update_self, gluedLabels, if_neg (ht.not_lt ((hQ a).2 (.inl rfl))), update_self]
      · rw [update_of_ne hct, gluedLabels, gluedLabels, update_of_ne (Ne.symm hta),
          update_of_ne hct]

/-- Gluing the label of a twig into the field. -/
theorem isMultilinear_sum (haP : a ∉ P) (ha : Minimal (· ∈ Q) a)
    (hab : ∀ b, Minimal (· ∈ P) b → ¬a < b) :
    U.IsMultilinear C Q fun x v => (v a).sum fun e c => c • U.diagram C P (S.replace a e x) v := by
  classical
  refine fun x v hx => ⟨fun v' h => ?_, fun t ht => ⟨fun e => ?_, ?_⟩⟩
  · dsimp only
    rw [h a ha]
    refine Finsupp.sum_congr fun e _ => ?_
    rw [diagram_congr fun b hb => h b (minimal_of_not_lt hQ hb (hab b hb))]
  · refine Finsupp.sum_congr fun f hf => ?_
    have hf' := (U.bd_eq_of_mem (hx.2 a ha) f hf).symm
    obtain rfl | hta := eq_or_ne t a
    · rw [hx.1.1.replace_replace ha hf']
    · rw [hx.1.1.replace_comm ha ht hta.symm,
        diagram_replace (isDiagram_replace hQ hx ha hab f) (minimal_of_ne hQ ht hta)]
  · obtain rfl | hta := eq_or_ne t a
    · refine ⟨Finsupp.linearCombination K (fun e => U.diagram C P (S.replace t e x) v) ∘ₗ
        (U.relOn t x).subtype, fun u => ?_⟩
      dsimp only
      rw [update_self]
      refine (Finsupp.linearCombination_apply K u.1).trans (Finsupp.sum_congr fun e _ =>
        congrArg (u.1 e • ·) (diagram_congr fun b hb => ?_))
      rw [update_of_ne]
      rintro rfl
      exact haP hb.1
    · have ht' := minimal_of_ne hQ ht hta
      choose g hg using fun e => exists_linearMap (isDiagram_replace hQ hx ha hab e) ht'
      have hr (e) : U.relOn t x = U.relOn t (S.replace a e x) :=
        (U.relOn_replace hx.1.1 ha ht.1 e).symm
      refine ⟨∑ e ∈ (v a).support, v a e • g e ∘ₗ (LinearEquiv.ofEq _ _ (hr e)).toLinearMap,
        fun u => ?_⟩
      dsimp only
      rw [update_of_ne (Ne.symm hta), LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (v a e • ·) (hg e _)

/-- Forgetting a blob is linear in the labels. -/
theorem isMultilinear_forgetDiagram (haP : a ∉ P) :
    U.IsMultilinear C Q (U.forgetDiagram C P Q a) := by
  by_cases h : Minimal (· ∈ Q) a ∧ ∀ b, Minimal (· ∈ P) b → ¬a < b
  · convert isMultilinear_sum hQ haP h.1 h.2 using 3
    exact if_pos h
  · convert isMultilinear_gluedLabels hQ fun ha => by simpa [ha] using h using 3
    exact if_neg h

/-- The linear map that forgets a blob. -/
theorem exists_isForget (haP : a ∉ P) : ∃ f : U.Labels C Q →ₗ[K] U.Labels C P, IsForget a f :=
  (isMultilinear_forgetDiagram hQ haP).exists_lift.imp fun _ h => ⟨haP, hQ, h⟩

end

section

variable {P Q : Finset (Blob X)} {a : Blob X} {U : LocalRelations S K}
  {C : Set (S.Field X.boundary)} {f : U.Labels C Q →ₗ[K] U.Labels C P} (hf : IsForget a f)
  {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C Q x v)
include hf hx

/-- Forgetting a twig whose label is glued into the field. -/
theorem IsForget.sum (ha : Minimal (· ∈ Q) a) (h : ∀ b, Minimal (· ∈ P) b → ¬a < b) :
    f (U.diagram C Q x v) = (v a).sum fun e c => c • U.diagram C P (S.replace a e x) v :=
  (hf.2.2 x v hx).trans (if_pos ⟨ha, h⟩)

/-- Forgetting a twig whose label is glued into that of another blob. -/
theorem IsForget.glue (h : Minimal (· ∈ Q) a → ∃ b, Minimal (· ∈ P) b ∧ a < b) :
    f (U.diagram C Q x v) = U.diagram C P x (gluedLabels a x v) :=
  (hf.2.2 x v hx).trans <| if_neg fun ⟨ha, h'⟩ => by
    obtain ⟨b, hb, hab⟩ := h ha
    exact h' b hb hab

/-- Forgetting a blob that is no twig. -/
theorem IsForget.eq (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) (h : ¬Minimal (· ∈ Q) a) :
    f (U.diagram C Q x v) = U.diagram C P x v := by
  rw [hf.glue hx fun ha => absurd ha h]
  exact diagram_congr fun t ht => if_neg fun hat => h (minimal_of_lt hQ ht hat)

end

end LocalRelations

end PLBlob

end
