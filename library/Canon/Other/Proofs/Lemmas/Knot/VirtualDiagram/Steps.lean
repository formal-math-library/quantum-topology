import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Trail
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Ends
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Kink
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.LiftSteps

/-!
# Carrying labels along a step

From a diagram with flat labels a step that keeps the complexity leads, after changes of gauge, to
flat labels on the other side, and a step that lowers it to labels that still fit. In both cases
the two sides are joined by a trail.
-/

noncomputable section

open Function Relation

namespace Canon.PairedPoints

variable {P : Type} [DecidableEq P] {τ : Equiv.Perm P} {Γ : Type} [Group Γ] {ℓ : P → Γ}

variable (τ ℓ) in
/-- The diagrams with gauges that every pairing fitting `A₁` fits. -/
def fitSet (A₁ : PairedPoints P) : Set (PairedPoints P × (P → Γ)) :=
  {t | ∀ (Ω : Type) [MulAction Γ Ω] (A : Type) [AddCommGroup A] [Module ℚ A] (Φ : Γ → Ω → A)
    (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ), IsActionCocycle Φ → A₁.Fits τ ℓ Φ B →
      t.1.Fits τ (gaugeLabel τ ℓ t.2) Φ B}

variable {A₁ X Y : PairedPoints P} {γ : P → Γ}

/-- A change of gauge of a diagram with flat fitting labels. -/
lemma change_gauge (hflat : X.IsFlat τ (gaugeLabel τ ℓ γ)) (hfit : (X, γ) ∈ fitSet τ ℓ A₁)
    {g : P → Γ} (hg : ∀ p, g (X.mate p) = g p) :
    X.IsFlat τ (gaugeLabel τ ℓ (g * γ)) ∧ (X, g * γ) ∈ fitSet τ ℓ A₁ ∧
      Trail τ ℓ (fitSet τ ℓ A₁) (X, γ) (X, g * γ) := by
  have hfit' : (X, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h => by
    show X.Fits τ (gaugeLabel τ ℓ (g * γ)) Φ B
    rw [← gaugeLabel_gaugeLabel]
    exact (hfit Ω A Φ B hΦ h).gauge hΦ hg
  refine ⟨by rw [← gaugeLabel_gaugeLabel]; exact hflat.gauge hg, hfit',
    ReflTransGen.single ⟨hfit, hfit', fun Ω _ w _ m _ _ => ?_⟩⟩
  have : liftAt (X, g * γ) w = liftAt (X, γ) w := X.liftKeep_congr fun p => by
    simp [mul_smul, hg]
  rw [this]
  exact ReflTransGen.refl

omit [DecidableEq P] in
/-- Labels one make the elements over the two ends of an edge agree. -/
lemma smul_next_eq {Ω : Type} [MulAction Γ Ω] {w : P → Ω} (hw : ∀ p, w (τ p) = ℓ p • w p) {m : P}
    (h : gaugeLabel τ ℓ γ m = 1) : γ (τ m) • w (τ m) = γ m • w m := by
  have := congrArg (fun a : Γ => a * γ m) h
  simp only [gaugeLabel, inv_mul_cancel_right, one_mul] at this
  rw [hw, smul_smul, this]

/-- A path between lifts, no higher than its two ends, gives a step of a trail. -/
lemma trail_of_paths (hX : (X, γ) ∈ fitSet τ ℓ A₁) (hY : (Y, γ) ∈ fitSet τ ℓ A₁)
    (h : ∀ (Ω : Type) [MulAction Γ Ω] (w : P → Ω), (∀ p, w (τ p) = ℓ p • w p) →
      ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
        C.complexity τ ≤ max ((liftAt (X, γ) w).complexity τ) ((liftAt (Y, γ) w).complexity τ) ∧
        D.complexity τ ≤ max ((liftAt (X, γ) w).complexity τ) ((liftAt (Y, γ) w).complexity τ))
        (liftAt (X, γ) w) (liftAt (Y, γ) w)) :
    Trail τ ℓ (fitSet τ ℓ A₁) (X, γ) (Y, γ) :=
  ReflTransGen.single ⟨hX, hY, fun Ω _ w hw _ hsm htm => ReflTransGen.mono
    (fun _ _ e => ⟨e.1, e.2.1.trans_lt (max_lt hsm htm), e.2.2.trans_lt (max_lt hsm htm)⟩) _ _
    (h Ω w hw)⟩

variable [Finite P]

/-- A step that lowers the complexity erases a bigon, whose sides can get label one, and carries
fitting labels along a trail. -/
theorem exists_descent (hflat : X.IsFlat τ (gaugeLabel τ ℓ γ)) (hfit : (X, γ) ∈ fitSet τ ℓ A₁)
    (hadj : X.Adjacent Y τ) (hlt : Y.complexity τ < X.complexity τ) :
    ∃ γ', (Y, γ') ∈ fitSet τ ℓ A₁ ∧ Trail τ ℓ (fitSet τ ℓ A₁) (X, γ) (Y, γ') := by
  rcases hadj with (h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩) |
    (h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩)
  · exact absurd h.complexity_eq hlt.ne
  · exact absurd h.complexity_eq hlt.ne
  · obtain ⟨U, V, m, hb, rfl, hm, hl⟩ := h.exists_bigonFace (Γ := Γ)
    obtain ⟨g, hg, hU, hV⟩ := hb.exists_gauge hflat
    obtain ⟨-, hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hU hV
    have hY : (X.eraseBigon U V, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      hb.fits_erase hU hV (hfit' Ω A Φ B hΦ h₁)
    obtain ⟨e₁, e₂⟩ := (hl _).1 ⟨hU, hV⟩
    exact ⟨g * γ, hY, htr.trans (trail_of_paths hfit' hY fun Ω _ w hw =>
      h.liftKeep_path (smul_next_eq hw e₁) hm (smul_next_eq hw e₂))⟩
  · exact absurd h.complexity_eq hlt.ne
  · exact absurd h.complexity_eq hlt.ne
  · exact absurd h.complexity_eq.symm hlt.ne
  · exact absurd h.complexity_eq.symm hlt.ne
  · obtain ⟨U, V, m, hb, rfl, -, -⟩ := h.exists_bigonFace (Γ := Γ)
    exact absurd hb.complexity_erase_le hlt.not_ge
  · exact absurd h.complexity_eq.symm hlt.ne
  · exact absurd h.complexity_eq.symm hlt.ne

/-- A step that keeps the complexity carries flat fitting labels along a trail. -/
theorem exists_level (hflat : X.IsFlat τ (gaugeLabel τ ℓ γ)) (hfit : (X, γ) ∈ fitSet τ ℓ A₁)
    (hadj : X.Adjacent Y τ) (heq : Y.complexity τ = X.complexity τ) :
    ∃ γ', Y.IsFlat τ (gaugeLabel τ ℓ γ') ∧ (Y, γ') ∈ fitSet τ ℓ A₁ ∧
      Trail τ ℓ (fitSet τ ℓ A₁) (X, γ) (Y, γ') := by
  rcases hadj with (h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩) |
    (h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩)
  · have hY : (Y, γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      h.fits_iff.2 (hfit Ω A Φ B hΦ h₁)
    exact ⟨γ, h.isFlat_iff.2 hflat, hY, trail_of_paths hfit hY fun Ω _ w _ => h.liftKeep_path⟩
  · have hone := h.label_eq_one hflat
    have hY : (Y, γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h.fits_iff hone hΦ).2 (hfit Ω A Φ B hΦ h₁)
    exact ⟨γ, (h.isFlat_iff hone).2 hflat, hY,
      trail_of_paths hfit hY fun Ω _ w hw => h.liftKeep_path (smul_next_eq hw hone)⟩
  · obtain ⟨U, V, m, hb, rfl, hm, hl⟩ := h.exists_bigonFace (Γ := Γ)
    have hne := fun e => (hb.complexity_erase_lt e).ne heq
    obtain ⟨g, hg, hU, hV⟩ := hb.exists_gauge hflat
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hU hV
    have hY : (X.eraseBigon U V, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      hb.fits_erase hU hV (hfit' Ω A Φ B hΦ h₁)
    obtain ⟨e₁, e₂⟩ := (hl _).1 ⟨hU, hV⟩
    exact ⟨g * γ, hb.isFlat_erase hU hV hne hflat', hY,
      htr.trans (trail_of_paths hfit' hY fun Ω _ w hw =>
        h.liftKeep_path (smul_next_eq hw e₁) hm (smul_next_eq hw e₂))⟩
  · obtain ⟨g, hg, hone⟩ := h.exists_gauge (gaugeLabel τ ℓ γ)
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hone
    have hY : (Y, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h.fits_iff hone hΦ).2 (hfit' Ω A Φ B hΦ h₁)
    exact ⟨g * γ, (h.isFlat_iff hone).2 hflat', hY,
      htr.trans (trail_of_paths hfit' hY fun Ω _ w hw => h.liftKeep_path (smul_next_eq hw hone))⟩
  · obtain ⟨g, hg, hone⟩ := h.exists_gauge hflat
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hone
    have hY : (Y, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h.fits_iff hone hΦ).2 (hfit' Ω A Φ B hΦ h₁)
    exact ⟨g * γ, (h.isFlat_iff hone).2 hflat', hY, htr.trans (trail_of_paths hfit' hY
      fun Ω _ w hw => h.liftKeep_path fun a ha => smul_next_eq hw (hone a ha))⟩
  · have h' := h.symm
    have hY : (Y, γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      h'.fits_iff.2 (hfit Ω A Φ B hΦ h₁)
    exact ⟨γ, h'.isFlat_iff.2 hflat, hY, trail_of_paths hfit hY fun Ω _ w _ => h'.liftKeep_path⟩
  · obtain ⟨g, hg, hone⟩ := h.exists_gauge (gaugeLabel τ ℓ γ)
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hone
    have hY : (Y, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h.fits_iff hone hΦ).1 (hfit' Ω A Φ B hΦ h₁)
    exact ⟨g * γ, (h.isFlat_iff hone).1 hflat', hY, htr.trans (trail_of_paths hY hfit'
      fun Ω _ w hw => h.liftKeep_path (smul_next_eq hw hone)).symm⟩
  · obtain ⟨U, V, m, hb, hX, hm, hl⟩ := h.exists_bigonFace (Γ := Γ)
    subst hX
    have hne := fun e => (hb.complexity_erase_lt e).ne heq.symm
    obtain ⟨g, hg, hU, hV⟩ := hb.exists_gauge_erase (ℓ := gaugeLabel τ ℓ γ)
    obtain ⟨hflat₁, hfit₁, htr₁⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hU hV
    obtain ⟨g', hg', hU', hV', hflat'⟩ := hb.exists_isFlat_of_erase hU hV hflat₁
    obtain ⟨-, hfit', htr₂⟩ := change_gauge hflat₁ hfit₁ hg'
    rw [gaugeLabel_gaugeLabel] at hU' hV' hflat'
    have hY : (Y, g' * (g * γ)) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      hb.fits_of_erase hU' hV' hflat' hΦ hne (hfit' Ω A Φ B hΦ h₁)
    obtain ⟨e₁, e₂⟩ := (hl _).1 ⟨hU', hV'⟩
    exact ⟨_, hflat', hY, (htr₁.trans htr₂).trans (trail_of_paths hY hfit' fun Ω _ w hw =>
      h.liftKeep_path (smul_next_eq hw e₁) hm (smul_next_eq hw e₂)).symm⟩
  · obtain ⟨g, hg, hone⟩ := h.exists_gauge' (gaugeLabel τ ℓ γ)
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hone
    have hY : (Y, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h.fits_iff hone hΦ).1 (hfit' Ω A Φ B hΦ h₁)
    exact ⟨g * γ, (h.isFlat_iff hone).1 hflat', hY, htr.trans (trail_of_paths hY hfit'
      fun Ω _ w hw => h.liftKeep_path (smul_next_eq hw hone)).symm⟩
  · have h' := h.symm
    obtain ⟨g, hg, hone⟩ := h'.exists_gauge hflat
    obtain ⟨hflat', hfit', htr⟩ := change_gauge hflat hfit hg
    rw [gaugeLabel_gaugeLabel] at hone
    have hY : (Y, g * γ) ∈ fitSet τ ℓ A₁ := fun Ω _ A _ _ Φ B hΦ h₁ =>
      (h'.fits_iff hone hΦ).2 (hfit' Ω A Φ B hΦ h₁)
    exact ⟨g * γ, (h'.isFlat_iff hone).2 hflat', hY, htr.trans (trail_of_paths hfit' hY
      fun Ω _ w hw => h'.liftKeep_path fun a ha => smul_next_eq hw (hone a ha))⟩

/-- A diagram with a lower neighbour has flat labels in a group of its own, fitting ones on the
neighbour, and a trail between them. -/
theorem exists_top (hadj : X.Adjacent Y τ) (hlt : Y.complexity τ < X.complexity τ) :
    ∃ γ γ' : P → X.FaceGroup τ, X.IsFlat τ (gaugeLabel τ (X.faceLabel τ) γ) ∧
      (X, γ) ∈ fitSet τ (X.faceLabel τ) X ∧ (Y, γ') ∈ fitSet τ (X.faceLabel τ) X ∧
      Trail τ (X.faceLabel τ) (fitSet τ (X.faceLabel τ) X) (Y, γ') (X, γ) := by
  have hfit : (X, (1 : P → X.FaceGroup τ)) ∈ fitSet τ (X.faceLabel τ) X :=
    fun Ω _ A _ _ Φ B _ h => by simpa using h
  have hflat : X.IsFlat τ (gaugeLabel τ (X.faceLabel τ) 1) := by simpa using X.isFlat_faceLabel τ
  obtain ⟨γ', h', ht⟩ := exists_descent hflat hfit hadj hlt
  exact ⟨1, γ', hflat, hfit, h', ht.symm⟩

end Canon.PairedPoints
