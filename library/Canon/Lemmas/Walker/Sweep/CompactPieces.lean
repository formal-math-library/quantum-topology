/-
The intersection number with a map that is made of two pieces, without transversality.
-/
import Canon.Lemmas.Walker.Exchange.CompactNumber
import Canon.Lemmas.Walker.Sweep.Pieces

/-!
# Compact intersection numbers with a map made of two pieces

Let `k` agree on two disjoint open sets with `g₁` and `g₂` after orientation preserving changes of
variable.  If a compactly supported isotopy makes `f` transverse to `g₁` and `g₂`, and afterwards
these open sets contain all points in which `f` meets the three maps, then `f` is transverse to `k`
as well, and its intersection number with `k` is the sum of those with `g₁` and `g₂`.

## Main results

* `ComparisonTheorems.Walker.Sweep.transverse_of_pieces`
* `ComparisonTheorems.Walker.Sweep.compactIntersectionNumber_eq_add_of_pieces`
-/

open scoped Manifold ContDiff Topology
open Module Function Set Manifold

namespace ComparisonTheorems.Walker.Sweep

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N} {f : A → N} {k g₁ g₂ : B → N} {U₁ U₂ : Set B}

/-- **Transversality with a map made of two pieces.** -/
theorem transverse_of_pieces (oA : Manifold.Orientation IA A) (oN : Manifold.Orientation IN N)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {φ₁ φ₂ : B ≃ₘ⟮IB, IB⟯ B}
    (hφ₁ : oB.Preserves oB φ₁) (hφ₂ : oB.Preserves oB φ₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : EqOn k (g₁ ∘ φ₁) U₁) (h₂ : EqOn k (g₂ ∘ φ₂) U₂) (hk : ∀ a b, f a = k b → b ∈ U₁ ∪ U₂)
    (ht₁ : Transverse IA IB IN f g₁) (ht₂ : Transverse IA IB IN f g₂) :
    Transverse IA IB IN f k := by
  intro a b hab
  have key : ∀ {g : B → N} {φ : B ≃ₘ⟮IB, IB⟯ B} {U : Set B}, oB.Preserves oB φ → IsOpen U →
      EqOn k (g ∘ φ) U → Transverse IA IB IN f g → b ∈ U →
        Surjective (sumDeriv IA IB IN f k a b) := by
    intro g φ U hφ hU h ht hb
    have h1 : f a = g (φ b) := hab.trans (h hb)
    rw [surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN hdim hab,
      intersectionSign_eq_of_eventuallyEq_comp φ hφ (h.eventuallyEq_of_mem (hU.mem_nhds hb)),
      ← surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN hdim h1]
    exact ht _ _ h1
  exact (hk a b hab).elim (key hφ₁ hU₁ h₁ ht₁) (key hφ₂ hU₂ h₂ ht₂)

variable [IA.Boundaryless] [IB.Boundaryless] [IN.Boundaryless] [T2Space A] [T2Space B] [T2Space N]
  {ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N}

/-- **The compact intersection number with a map made of two pieces** is the sum of two compact
intersection numbers, if the pieces contain all meetings after an isotopy that makes `f` transverse
to `g₁` and `g₂`. -/
theorem compactIntersectionNumber_eq_add_of_pieces
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (hf : ContMDiff IA IN ∞ f)
    (hks : ContMDiff IB IN ∞ k) (hgs₁ : ContMDiff IB IN ∞ g₁) (hgs₂ : ContMDiff IB IN ∞ g₂)
    (hfp : IsProperMap f) (hkp : IsProperMap k) (hgp₁ : IsProperMap g₁) (hgp₂ : IsProperMap g₂)
    (hc₁ : IsCompact {p : A × B | f p.1 = g₁ p.2}) (hc₂ : IsCompact {p : A × B | f p.1 = g₂ p.2})
    (hψ : IsCompactlySupportedIsotopy IN ψ) (ht₁ : Transverse IA IB IN (ψ 1 ∘ f) g₁)
    (ht₂ : Transverse IA IB IN (ψ 1 ∘ f) g₂) {φ₁ φ₂ : B ≃ₘ⟮IB, IB⟯ B} (hφ₁ : oB.Preserves oB φ₁)
    (hφ₂ : oB.Preserves oB φ₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : Disjoint U₁ U₂)
    (h₁ : EqOn k (g₁ ∘ φ₁) U₁) (h₂ : EqOn k (g₂ ∘ φ₂) U₂)
    (hk : ∀ a b, ψ 1 (f a) = k b → b ∈ U₁ ∪ U₂) (hg₁ : ∀ a b, ψ 1 (f a) = g₁ b → φ₁.symm b ∈ U₁)
    (hg₂ : ∀ a b, ψ 1 (f a) = g₂ b → φ₂.symm b ∈ U₂) :
    compactIntersectionNumber oA oB oN f k =
      compactIntersectionNumber oA oB oN f g₁ + compactIntersectionNumber oA oB oN f g₂ := by
  have hc₁' := isCompact_setOf_isotopy_eq hψ hfp hgp₁ hc₁
  have hc₂' := isCompact_setOf_isotopy_eq hψ hfp hgp₂ hc₂
  have hψf : ContMDiff IA IN ∞ (ψ 1 ∘ f) := (ψ 1).contMDiff.comp hf
  -- the pairs of `f` and `k` form a compact set
  have hc : IsCompact {p : A × B | f p.1 = k p.2} := by
    obtain ⟨-, -, S, hS, hψS⟩ := hψ
    have hφ : ∀ φ : B ≃ₘ⟮IB, IB⟯ B, Continuous fun p : A × B => (p.1, φ.symm p.2) := fun φ =>
      continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)
    refine (((hc₁'.image (hφ φ₁)).union (hc₂'.image (hφ φ₂))).union
      ((hfp.isCompact_preimage hS).prod (hkp.isCompact_preimage hS))).of_isClosed_subset
        (isClosed_eq (hf.continuous.comp continuous_fst) (hks.continuous.comp continuous_snd)) ?_
    rintro ⟨a, b⟩ (hab : f a = k b)
    by_cases ha : f a ∈ S
    · exact Or.inr ⟨ha, (hab ▸ ha : k b ∈ S)⟩
    · have h : ψ 1 (f a) = k b := (hψS 1 _ ha).trans hab
      refine Or.inl ((hk a b h).imp (fun hb => ⟨(a, φ₁ b), h.trans (h₁ hb), ?_⟩) fun hb =>
        ⟨(a, φ₂ b), h.trans (h₂ hb), ?_⟩) <;> simp
  have fin : ∀ {g : B → N}, ContMDiff IB IN ∞ g → Transverse IA IB IN (ψ 1 ∘ f) g →
      IsCompact {p : A × B | ψ 1 (f p.1) = g p.2} → {p : A × B | (ψ 1 ∘ f) p.1 = g p.2}.Finite :=
    fun hg ht hC => (ht.finite_inter_of_isCompact (hψf.of_le (by simp)) (hg.of_le (by simp)) hdim
      hC).subset fun _ hp => ⟨hp, hp⟩
  rw [compactIntersectionNumber_eq_of_isotopy hdim hf hks hfp hkp hc hψ
      (transverse_of_pieces oA oN hdim hφ₁ hφ₂ hU₁ hU₂ h₁ h₂ hk ht₁ ht₂),
    compactIntersectionNumber_eq_of_isotopy hdim hf hgs₁ hfp hgp₁ hc₁ hψ ht₁,
    compactIntersectionNumber_eq_of_isotopy hdim hf hgs₂ hfp hgp₂ hc₂ hψ ht₂]
  exact intersectionNumber_eq_add_of_pieces φ₁ φ₂ hφ₁ hφ₂ hU₁ hU₂ hU h₁ h₂ hk hg₁ hg₂
    (fin hgs₁ ht₁ hc₁') (fin hgs₂ ht₂ hc₂')

end ComparisonTheorems.Walker.Sweep
