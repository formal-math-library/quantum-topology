import Canon.Lemmas.StatementNotions.PLBlobLabels.Forget

/-!
# The order in which two blobs are forgotten does not matter

## Main results

* `PLBlob.LocalRelations.IsForget.comm`.
-/

open Function Set

universe w

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {P₁ P₂ Q R : Finset (Blob X)}
  {a b : Blob X} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- At most one innermost blob contains a given blob. -/
theorem eq_of_minimal {s t : Blob X} (hQ : S.IsCut Q x) (hRQ : R ⊆ Q) (hs : Minimal (· ∈ R) s)
    (ht : Minimal (· ∈ R) t) (has : a < s) (hat : a < t) : s = t := by
  rcases hQ.le_or_le (hRQ hs.1) (hRQ ht.1) has.le hat.le with h | h
  exacts [ht.eq_of_le hs.1 h, (hs.eq_of_le ht.1 h).symm]

open Classical in
/-- The first of two twigs inside a blob is glued into the field, the second one into the label. -/
theorem IsForget.diagram_replace {g₁ : U.Labels C P₁ →ₗ[K] U.Labels C R} (hg₁ : IsForget b g₁)
    (h₁ : ∀ c, c ∈ Q ↔ c = a ∨ c ∈ P₁) (k₁ : ∀ c, c ∈ P₁ ↔ c = b ∨ c ∈ R)
    (hx : U.IsDiagram C Q x v) (haQ : Minimal (· ∈ Q) a) (hA : ∀ t, Minimal (· ∈ P₁) t → ¬a < t)
    {t : Blob X} (ht : Minimal (· ∈ R) t) (hat : a < t) (hbt : b < t) (e : S.Field a.ball) :
    (v b).mapDomain (fun f => S.restrict t (S.replace b f (S.replace a e x))) ∈ U.relOn t x ∧
      g₁ (U.diagram C P₁ (S.replace a e x) v) = U.diagram C R x
        (update v t ((v b).mapDomain fun f => S.restrict t (S.replace b f (S.replace a e x)))) := by
  have hRQ : R ⊆ Q := fun c hc => (h₁ c).2 (.inr ((k₁ c).2 (.inr hc)))
  have hx₁ := isDiagram_gluedLabels k₁ (isDiagram_replace h₁ hx haQ hA e)
  have hx₂ : U.IsDiagram C R x (gluedLabels b (S.replace a e x) v) :=
    ⟨⟨hx.1.1.mono hRQ, hx.1.2⟩, fun r hr =>
      U.relOn_replace hx.1.1 haQ (hRQ hr.1) e ▸ hx₁.2 r hr⟩
  refine ⟨by simpa only [gluedLabels, if_pos hbt] using hx₂.2 t ht, ?_⟩
  have key := LocalRelations.diagram_replace hx₂ ht (S.restrict t (S.replace a e x))
  rw [hx.1.1.replace_restrict haQ (hRQ ht.1) hat.le e] at key
  rw [hg₁.glue (isDiagram_replace h₁ hx haQ hA e) fun _ => ⟨t, ht, hbt⟩, key]
  refine diagram_congr fun r hr => ?_
  obtain rfl | hrt := eq_or_ne r t
  · rw [gluedLabels, if_pos hbt, update_self]
  · rw [gluedLabels, if_neg fun h => hrt (eq_of_minimal hx.1.1 hRQ hr ht h hbt), update_of_ne hrt]

variable {f₁ : U.Labels C Q →ₗ[K] U.Labels C P₁} {f₂ : U.Labels C Q →ₗ[K] U.Labels C P₂}
  {g₁ : U.Labels C P₁ →ₗ[K] U.Labels C R} {g₂ : U.Labels C P₂ →ₗ[K] U.Labels C R}
  (hf₁ : IsForget a f₁) (hf₂ : IsForget b f₂) (hg₁ : IsForget b g₁) (hg₂ : IsForget a g₂)
  (h₁ : ∀ c, c ∈ Q ↔ c = a ∨ c ∈ P₁) (h₂ : ∀ c, c ∈ Q ↔ c = b ∨ c ∈ P₂)
  (k₁ : ∀ c, c ∈ P₁ ↔ c = b ∨ c ∈ R) (k₂ : ∀ c, c ∈ P₂ ↔ c = a ∨ c ∈ R)
include hf₁ hf₂ hg₁ hg₂

section

variable (hx : U.IsDiagram C Q x v)
include h₁ h₂ k₁ hx

/-- The blob `b` is a twig neither before nor after forgetting `a`. -/
theorem IsForget.comm_of_not_minimal (hbQ : ¬Minimal (· ∈ Q) b) (hb₁ : ¬Minimal (· ∈ P₁) b) :
    g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  have hx₂ := isDiagram_of_not_minimal h₂ hx hbQ
  rw [hf₂.eq hx h₂ hbQ]
  by_cases hI : Minimal (· ∈ Q) a ∧ ∀ t, Minimal (· ∈ P₁) t → ¬a < t
  · rw [hf₁.sum hx hI.1 hI.2, map_finsuppSum, hg₂.sum hx₂]
    · refine Finsupp.sum_congr fun e _ => ?_
      rw [map_smul, hg₁.eq (isDiagram_replace h₁ hx hI.1 hI.2 e) k₁ hb₁]
    · exact minimal_of_ne h₂ hI.1 fun h => hbQ (h ▸ hI.1)
    · exact fun t ht => hI.2 t (minimal_of_not_lt k₁ ht fun hbt => hb₁ (minimal_of_lt k₁ ht hbt))
  · have key : Minimal (· ∈ Q) a → ∃ t, Minimal (· ∈ P₁) t ∧ a < t := fun h => by simpa [h] using hI
    rw [hf₁.glue hx key, hg₁.eq (isDiagram_gluedLabels h₁ hx) k₁ hb₁, hg₂.glue hx₂]
    intro haP
    obtain ⟨t, ht, hat⟩ := key <| minimal_of_not_lt h₂ haP fun hba => hbQ (minimal_of_lt h₂ haP hba)
    exact ⟨t, minimal_of_ne k₁ ht fun h => hb₁ (h ▸ ht), hat⟩

/-- The blob `b` becomes a twig when `a` is forgotten. -/
theorem IsForget.comm_of_minimal (hb : b ∉ R) (hbQ : ¬Minimal (· ∈ Q) b)
    (hb₁ : Minimal (· ∈ P₁) b) : g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  have hx₂ := isDiagram_of_not_minimal h₂ hx hbQ
  have hab : a < b := by_contra fun h => hbQ (minimal_of_not_lt h₁ hb₁ h)
  have haQ := minimal_of_lt h₁ hb₁ hab
  have hbQ' := (h₁ b).2 (.inr hb₁.1)
  rw [hf₂.eq hx h₂ hbQ, hf₁.glue hx fun _ => ⟨b, hb₁, hab⟩]
  by_cases hR : ∀ t, Minimal (· ∈ R) t → ¬b < t
  · have hR' : ∀ t, Minimal (· ∈ R) t → ¬a < t := fun t ht hat => by
      have htP := (k₁ t).2 (.inr ht.1)
      rcases hx.1.1.le_or_le hbQ' ((h₁ t).2 (.inr htP)) hab.le hat.le with h | h
      · exact hR t ht (h.lt_of_ne fun h => hb (h ▸ ht.1))
      · exact hb (hb₁.eq_of_le htP h ▸ ht.1)
    rw [hg₁.sum (isDiagram_gluedLabels h₁ hx) hb₁ hR, hg₂.sum hx₂ (minimal_of_ne h₂ haQ hab.ne) hR',
      gluedLabels, if_pos hab, Finsupp.sum_mapDomain_index]
    · refine Finsupp.sum_congr fun e _ => congrArg _ ?_
      rw [hx.1.1.replace_restrict haQ hbQ' hab.le]
      exact diagram_congr fun t ht => if_neg (hR' t ht)
    · simp
    · simp [add_smul]
  · push Not at hR
    obtain ⟨t, ht, hbt⟩ := hR
    rw [hg₁.glue (isDiagram_gluedLabels h₁ hx) fun _ => ⟨t, ht, hbt⟩,
      hg₂.glue hx₂ fun _ => ⟨t, ht, hab.trans hbt⟩]
    refine diagram_congr fun s hs => ?_
    rw [gluedLabels]
    split_ifs with hbs
    · rw [gluedLabels, if_pos hab, gluedLabels, if_pos (hab.trans hbs), ← Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_congr fun e _ => ?_
      rw [comp_apply, hx.1.1.replace_restrict haQ hbQ' hab.le]
    · rfl

variable (haQ : Minimal (· ∈ Q) a) (hbQ : Minimal (· ∈ Q) b)
include haQ hbQ

/-- Two twigs inside different blobs that become twigs. -/
theorem IsForget.comm_of_lt_of_lt (k₂ : ∀ c, c ∈ P₂ ↔ c = a ∨ c ∈ R) {s t : Blob X}
    (ht : Minimal (· ∈ P₁) t) (hat : a < t) (hs : Minimal (· ∈ P₂) s) (hbs : b < s) :
    g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  have hab : ¬a < b := hbQ.not_lt haQ.1
  have hba : ¬b < a := haQ.not_lt hbQ.1
  have htR : Minimal (· ∈ R) t := minimal_of_ne k₁ ht fun h => hab (h ▸ hat)
  have hsR : Minimal (· ∈ R) s := minimal_of_ne k₂ hs fun h => hba (h ▸ hbs)
  have hRQ : R ⊆ Q := fun c hc => (h₁ c).2 (.inr ((k₁ c).2 (.inr hc)))
  rw [hf₁.glue hx fun _ => ⟨t, ht, hat⟩,
    hg₁.glue (isDiagram_gluedLabels h₁ hx) fun _ => ⟨s, hsR, hbs⟩,
    hf₂.glue hx fun _ => ⟨s, hs, hbs⟩,
    hg₂.glue (isDiagram_gluedLabels h₂ hx) fun _ => ⟨t, htR, hat⟩]
  refine diagram_congr fun r hr => ?_
  by_cases har : a < r
  · obtain rfl := eq_of_minimal hx.1.1 hRQ hr htR har hat
    have hbr : ¬b < r := ht.not_lt ((k₁ b).2 (.inl rfl))
    simp only [gluedLabels, if_pos har, if_neg hbr, if_neg hba]
  · simp only [gluedLabels, if_neg har, if_neg hab]

variable (hab : a ≠ b)
include hab

/-- Two twigs of which one is glued into the field and the other one into the label of a blob. -/
theorem IsForget.comm_of_lt (k₂ : ∀ c, c ∈ P₂ ↔ c = a ∨ c ∈ R) (hb : b ∉ R) {t : Blob X}
    (ht : Minimal (· ∈ P₁) t) (hat : a < t) (hB : ∀ s, Minimal (· ∈ P₂) s → ¬b < s) :
    g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  have hab' : ¬a < b := hbQ.not_lt haQ.1
  have htR : Minimal (· ∈ R) t := minimal_of_ne k₁ ht fun h => hab' (h ▸ hat)
  have hRQ : R ⊆ Q := fun c hc => (h₁ c).2 (.inr ((k₁ c).2 (.inr hc)))
  have hR : ∀ s, Minimal (· ∈ R) s → ¬b < s := fun s hs hbs => by
    by_cases has : a < s
    · obtain rfl := eq_of_minimal hx.1.1 hRQ hs htR has hat
      exact ht.not_lt ((k₁ b).2 (.inl rfl)) hbs
    · exact hB s (minimal_of_not_lt k₂ hs has) hbs
  rw [hf₁.glue hx fun _ => ⟨t, ht, hat⟩,
    hg₁.sum (isDiagram_gluedLabels h₁ hx) (minimal_of_ne h₁ hbQ hab.symm) hR, hf₂.sum hx hbQ hB,
    map_finsuppSum, gluedLabels, if_neg hab']
  refine Finsupp.sum_congr fun f _ => ?_
  rw [map_smul, hg₂.glue (isDiagram_replace h₂ hx hbQ hB f) fun _ => ⟨t, htR, hat⟩]
  refine congrArg _ (diagram_congr fun r hr => ?_)
  simp only [gluedLabels]
  split_ifs with har
  · refine Finsupp.mapDomain_congr fun e _ => ?_
    rw [hx.1.1.replace_comm haQ hbQ hab, (hx.1.1.replace haQ e).restrict_replace hbQ (hRQ hr.1)]
    exact fun h => hR r hr (h.lt_of_ne fun h => hb (h ▸ hr.1))
  · rfl

variable (hA : ∀ t, Minimal (· ∈ P₁) t → ¬a < t) (hB : ∀ s, Minimal (· ∈ P₂) s → ¬b < s)
include hA hB

/-- Two twigs that are glued into the field, so that no blob becomes a twig. -/
theorem IsForget.comm_of_not_lt (hR : ∀ t, Minimal (· ∈ R) t → ¬b < t) :
    g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  have hR' : ∀ t, Minimal (· ∈ R) t → ¬a < t := fun t ht =>
    hA t (minimal_of_not_lt k₁ ht (hR t ht))
  have h3 (e) := hg₁.sum (isDiagram_replace h₁ hx haQ hA e) (minimal_of_ne h₁ hbQ hab.symm) hR
  have h4 (f) := hg₂.sum (isDiagram_replace h₂ hx hbQ hB f) (minimal_of_ne h₂ haQ hab) hR'
  rw [hf₁.sum hx haQ hA, hf₂.sum hx hbQ hB, map_finsuppSum, map_finsuppSum]
  simp only [map_smul, h3, h4, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [smul_comm, hx.1.1.replace_comm haQ hbQ hab]

/-- Two twigs inside a blob that becomes a twig when both are forgotten. -/
theorem IsForget.comm_of_lt_lt (k₂ : ∀ c, c ∈ P₂ ↔ c = a ∨ c ∈ R) {t : Blob X}
    (ht : Minimal (· ∈ R) t) (hbt : b < t) :
    g₁ (f₁ (U.diagram C Q x v)) = g₂ (f₂ (U.diagram C Q x v)) := by
  classical
  have hat : a < t := by_contra fun h => hB t (minimal_of_not_lt k₂ ht h) hbt
  have hRQ : R ⊆ Q := fun c hc => (h₁ c).2 (.inr ((k₁ c).2 (.inr hc)))
  have hw : U.IsDiagram C R x (update v t 0) :=
    ⟨⟨hx.1.1.mono hRQ, hx.1.2⟩, fun r hr => by
      obtain rfl | hrt := eq_or_ne r t
      · rw [update_self]
        exact zero_mem _
      · rw [update_of_ne hrt]
        exact hx.2 r (minimal_of_not_lt h₁ (minimal_of_not_lt k₁ hr fun h =>
          hrt (eq_of_minimal hx.1.1 hRQ hr ht h hbt)) fun h =>
            hrt (eq_of_minimal hx.1.1 hRQ hr ht h hat))⟩
  obtain ⟨g, hg⟩ := exists_linearMap hw ht
  choose m hm using hg₁.diagram_replace h₁ k₁ hx haQ hA ht hat hbt
  choose m' hm' using hg₂.diagram_replace h₂ k₂ hx hbQ hB ht hbt hat
  have e1 : g₁ (f₁ (U.diagram C Q x v)) = g (∑ e ∈ (v a).support, v a e • ⟨_, m e⟩) := by
    rw [hf₁.sum hx haQ hA, map_finsuppSum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [map_smul, map_smul, hm, hg, update_idem]
  have e2 : g₂ (f₂ (U.diagram C Q x v)) = g (∑ f ∈ (v b).support, v b f • ⟨_, m' f⟩) := by
    rw [hf₂.sum hx hbQ hB, map_finsuppSum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [map_smul, map_smul, hm', hg, update_idem]
  rw [e1, e2]
  refine congrArg g (Subtype.ext ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finsupp.mapDomain, Finsupp.sum,
    Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm, hx.1.1.replace_comm haQ hbQ hab]

end

/-- The order in which two blobs are forgotten does not matter. -/
theorem IsForget.comm : g₁ ∘ₗ f₁ = g₂ ∘ₗ f₂ := by
  have h₁ := hf₁.2.1
  have h₂ := hf₂.2.1
  have k₁ := hg₁.2.1
  have k₂ := hg₂.2.1
  have ha := hg₂.1
  have hb := hg₁.1
  have hab : a ≠ b := fun h => hf₁.1 (h ▸ (k₁ b).2 (.inl rfl))
  refine labels_hom_ext fun x v hx => ?_
  simp only [LinearMap.comp_apply]
  by_cases hbQ : Minimal (· ∈ Q) b
  · by_cases haQ : Minimal (· ∈ Q) a
    · by_cases hA : ∃ t, Minimal (· ∈ P₁) t ∧ a < t
      · obtain ⟨t, ht, hat⟩ := hA
        by_cases hB : ∃ s, Minimal (· ∈ P₂) s ∧ b < s
        · obtain ⟨s, hs, hbs⟩ := hB
          exact hf₁.comm_of_lt_of_lt hf₂ hg₁ hg₂ h₁ h₂ k₁ hx haQ hbQ k₂ ht hat hs hbs
        · exact hf₁.comm_of_lt hf₂ hg₁ hg₂ h₁ h₂ k₁ hx haQ hbQ hab k₂ hb ht hat (by simpa using hB)
      · have hA' : ∀ t, Minimal (· ∈ P₁) t → ¬a < t := by simpa using hA
        by_cases hB : ∃ s, Minimal (· ∈ P₂) s ∧ b < s
        · obtain ⟨s, hs, hbs⟩ := hB
          exact (hf₂.comm_of_lt hf₁ hg₂ hg₁ h₂ h₁ k₂ hx hbQ haQ hab.symm k₁ ha hs hbs hA').symm
        · have hB' : ∀ s, Minimal (· ∈ P₂) s → ¬b < s := by simpa using hB
          by_cases hR : ∃ t, Minimal (· ∈ R) t ∧ b < t
          · obtain ⟨t, ht, hbt⟩ := hR
            exact hf₁.comm_of_lt_lt hf₂ hg₁ hg₂ h₁ h₂ k₁ hx haQ hbQ hab hA' hB' k₂ ht hbt
          · exact hf₁.comm_of_not_lt hf₂ hg₁ hg₂ h₁ h₂ k₁ hx haQ hbQ hab hA' hB' (by simpa using hR)
    · by_cases ha₂ : Minimal (· ∈ P₂) a
      · exact (hf₂.comm_of_minimal hf₁ hg₂ hg₁ h₂ h₁ k₂ hx ha haQ ha₂).symm
      · exact (hf₂.comm_of_not_minimal hf₁ hg₂ hg₁ h₂ h₁ k₂ hx haQ ha₂).symm
  · by_cases hb₁ : Minimal (· ∈ P₁) b
    · exact hf₁.comm_of_minimal hf₂ hg₁ hg₂ h₁ h₂ k₁ hx hb hbQ hb₁
    · exact hf₁.comm_of_not_minimal hf₂ hg₁ hg₂ h₁ h₂ k₁ hx hbQ hb₁

end PLBlob.LocalRelations
