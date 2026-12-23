import Canon.Models.TangleStacking.StackIsotopic
import Canon.Models.TangleStacking.CompactSupportMoves

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

/-- The glued isotopy of a stacking has compact support when the two isotopies have: it is the
identity outside the lower squeeze of the first support and the upper squeeze of the second. -/
theorem stackIso_hasCompactSupport {φ₁ φ₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (h₁ : IsotopyHasCompactSupport φ₁) (h₂ : IsotopyHasCompactSupport φ₂) :
    IsotopyHasCompactSupport (stackIso φ₁ φ₂) := by
  obtain ⟨K₁, hK₁, hfix₁⟩ := h₁
  obtain ⟨K₂, hK₂, hfix₂⟩ := h₂
  refine ⟨lowSq '' K₁ ∪ upSq '' K₂,
    (hK₁.image contDiff_lowSq.continuous).union (hK₂.image contDiff_upSq.continuous),
    fun t p hp => ?_⟩
  have hp₁ : lowUnsq p ∉ K₁ := fun hm => hp (Or.inl ⟨lowUnsq p, hm, lowSq_lowUnsq p⟩)
  have hp₂ : upUnsq p ∉ K₂ := fun hm => hp (Or.inr ⟨upUnsq p, hm, upSq_upUnsq p⟩)
  show lowSq (φ₁ (t, lowUnsq (upSq (φ₂ (t, upUnsq p))))) = p
  rw [hfix₂ t _ hp₂, upSq_upUnsq, hfix₁ t _ hp₁, lowSq_lowUnsq]

variable {Lab : Type w}

/-- Two tangles with the same labelled points and the same ends are isotopic through the
constant isotopy, whose support is empty, when every reparametrisation between annuli with the
same image keeps the side `s = 0` and turns once. -/
theorem isotopic_of_labelledPoints_eqCS {A B : RibbonTangle Lab}
    (h : labelledPoints A = labelledPoints B) (hs : A.source = B.source)
    (ht : A.target = B.target)
    (hann : ∀ (j : Fin A.annuli) (j' : Fin B.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) →
      (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
        (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    IsotopicCS A B :=
  isotopicCS_of_range_eq_of_side hs ht (range_eq_of_labelledPoints_eq h)
    (label_sumMap_of_labelledPoints_eq h) (fun j ρ hρ => hann j _ ρ hρ)

/-- Given the annulus clause, two stackings (with the ends of their factors) of reparametrised
factors are isotopic through the constant isotopy, whose support is empty. -/
theorem isotopic_of_isStacking_of_isReparamCS (hC : StackAnnulusClause Lab)
    {A₁ A₂ A B₁ B₂ B : RibbonTangle Lab} (h₁ : IsReparam A₁ B₁) (h₂ : IsReparam A₂ B₂)
    (hs : A.source = A₁.source) (ht : A.target = A₂.target)
    (hs' : B.source = B₁.source) (ht' : B.target = B₂.target)
    (h : A₁.IsStacking A₂ A) (h' : B₁.IsStacking B₂ B) : IsotopicCS A B :=
  isotopic_of_labelledPoints_eqCS (labelledPoints_eq_of_isStacking h₁ h₂ h h')
    (by rw [hs, hs', h₁.1]) (by rw [ht, ht', h₂.2.1]) (hC h₁ h₂ h h')

/-- **Stacking respects isotopy with compact support**: if `T₁ ~ T₁'` and `T₂ ~ T₂'` through
isotopies with compact support, `T` is a stacking of `T₁` and `T₂` and `T'` one of `T₁'` and
`T₂'` (with the ends of their factors), then `T` and `T'` are isotopic through an isotopy with
compact support. -/
theorem IsStacking.isotopic_of_isotopicCS {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source) (ht : T.target = T₂.target)
    (hs' : T'.source = T₁'.source) (ht' : T'.target = T₂'.target)
    (h : T₁.IsStacking T₂ T) (h' : T₁'.IsStacking T₂' T') : IsotopicCS T T' := by
  obtain ⟨hs₁, ht₁, φ₁, eb₁, ea₁, ρb₁, ρa₁, hφ₁, hinv₁, h0₁, ⟨ε₁, hε₁, hfix₁⟩, hl₁, hb₁, ha₁,
    hann₁, hcs₁⟩ := h₁
  obtain ⟨hs₂, ht₂, φ₂, eb₂, ea₂, ρb₂, ρa₂, hφ₂, hinv₂, h0₂, ⟨ε₂, hε₂, hfix₂⟩, hl₂, hb₂, ha₂,
    hann₂, hcs₂⟩ := h₂
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hm₁ := min_le_left ε₁ ε₂
  have hm₂ := min_le_right ε₁ ε₂
  have hf₁ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < min ε₁ ε₂ ∨ 1 - min ε₁ ε₂ < p.2.2 →
      φ₁ (t, p) = p := fun t p hp => hfix₁ t p (by
    rcases hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith))
  have hf₂ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < min ε₁ ε₂ ∨ 1 - min ε₁ ε₂ < p.2.2 →
      φ₂ (t, p) = p := fun t p hp => hfix₂ t p (by
    rcases hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith))
  obtain ⟨ψ₁, hψ₁, l₁, -⟩ := hinv₁ 1
  obtain ⟨ψ₂, hψ₂, l₂, -⟩ := hinv₂ 1
  obtain ⟨Ψ, hΨ, lΨ, -⟩ := stackIso_inverse hinv₁ hinv₂ 1
  have hΦ := contDiff_stackIso hφ₁ hφ₂
  have hone : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ × ℝ => ((1 : ℝ), p) :=
    contDiff_const.prodMk contDiff_id
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => stackIso φ₁ φ₂ (1, p) := hΦ.comp hone
  have hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => φ₁ (1, p) := hφ₁.comp hone
  have hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => φ₂ (1, p) := hφ₂.comp hone
  have hε2 : 0 < min ε₁ ε₂ / 2 := by linarith
  have hfixF : ∀ p : ℝ × ℝ × ℝ, p.2.2 < min ε₁ ε₂ / 2 ∨ 1 - min ε₁ ε₂ / 2 < p.2.2 →
      stackIso φ₁ φ₂ (1, p) = p := fun p hp => stackIso_fix hf₁ hf₂ 1 p hp
  have hinj₂ : Function.Injective fun p => φ₂ (1, p) :=
    Function.LeftInverse.injective (g := ψ₂) l₂
  have hTM : IsotopicCS T (moveBy T _ Ψ hF hΨ lΨ _ hε2 hfixF) :=
    isotopicCS_moveBy T _ Ψ hF hΨ lΨ _ hε2 hfixF (stackIso φ₁ φ₂) hΦ
      (stackIso_inverse hinv₁ hinv₂) (stackIso_zero h0₁ h0₂)
      (fun t p hp => stackIso_fix hf₁ hf₂ t p hp) (fun p => rfl)
      (stackIso_hasCompactSupport hcs₁ hcs₂)
  have hM := isStacking_moveBy h _ ψ₁ hF₁ hψ₁ l₁ ε₁ hε₁ (fun p hp => hfix₁ 1 p hp)
    _ ψ₂ hF₂ hψ₂ l₂ ε₂ hε₂ (fun p hp => hfix₂ 1 p hp) _ Ψ hF hΨ lΨ _ hε2 hfixF
    (fun p hp => stackIso_one_lowSq hε hf₂ p hp.2)
    (fun p hp => stackIso_one_upSq hε hf₁ hf₂ hinj₂ p hp.1)
  have hR₁ : IsReparam (moveBy T₁ _ ψ₁ hF₁ hψ₁ l₁ ε₁ hε₁ (fun p hp => hfix₁ 1 p hp)) T₁' :=
    ⟨hs₁, ht₁, eb₁, ea₁, ρb₁, ρa₁, hl₁, hb₁, ha₁, hann₁⟩
  have hR₂ : IsReparam (moveBy T₂ _ ψ₂ hF₂ hψ₂ l₂ ε₂ hε₂ (fun p hp => hfix₂ 1 p hp)) T₂' :=
    ⟨hs₂, ht₂, eb₂, ea₂, ρb₂, ρa₂, hl₂, hb₂, ha₂, hann₂⟩
  exact hTM.trans
    (isotopic_of_isStacking_of_isReparamCS stackAnnulusClause hR₁ hR₂ hs ht hs' ht' hM h')

end TangleStacking
