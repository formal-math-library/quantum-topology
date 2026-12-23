/-
Zero data for a pair, from discs in essential position.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.PairPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ZeroCircle

/-!
# The zero data of a pair

Of framed discs with fewest crossings at the bottom, some have the top circle in essential position
at the dividing circle, or off it. In every frame along them the top circle then gives two zero
pieces, or, if it misses the dividing circle and does not separate, a part in which each piece of
the bottom circle of the pair meets it as often as it turns.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_zero_data_of_pair`
-/

open Set Function Topology MarkedSurface
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- **Zero data.** If each framed dividing circle meets that of the top disc, or this does not
separate, some framed discs with fewest crossings are in position against the bottom circle of the
pair and have zero data, from the top disc of a pair with it, in every frame along them. -/
theorem exists_zero_data_of_pair (X : LevelBlocks o L A A') (hE : IsPair L A A' E E')
    (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hdiv : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) :
    ∃ D₁ F₁ K, X.IsFramed D₁ F₁ ∧ (D₁ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard ∧
      (∀ D₂ F₂, X.IsFramed D₂ F₂ → (D₁ ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard) ∧
      IsPair L A A' E K ∧ (F₁ ∩ E ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F₁) ∧
      (∀ D₂ F₂, X.IsFramed D₂ F₂ →
        (Subtype.val ⁻¹' D₂ : Set L) = Subtype.val ⁻¹' D →
        (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D → (x : M) ∉ E) →
        (F₁ ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard) ∧
      (∀ x : L, (x : M) ∈ F₁ → (x : M) ∈ D₁ → (x : M) ∉ E) ∧
      ∀ Φ : LevelFrame L A A' D₁ F₁ X.α X.β, Φ.HasEssentialPieces E ∧
        ∀ γ : ℝ → M, Continuous γ → Periodic γ 1 → InjOn γ (Ico 0 1) → range γ = E ∩ L →
          ((F₁ ∩ K ∩ L).Nonempty ∧
          ∃ (γ' : ℝ → M) (u v u' v' : ℝ) (i i' : Fin 3) (W W' : M → Circle),
            range γ' ⊆ K ∧ i ≠ 0 ∧ i' ≠ 0 ∧ Φ.IsPartTurn i W ∧ Φ.IsPartTurn i' W' ∧
            Disjoint (γ' '' Ioo u v) (γ' '' Ioo u' v') ∧
            (∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ k →
              (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u v).Nonempty) ∧
            ∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i' t₁ t₂ → HasWinding W' γ t₁ t₂ k →
              (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u' v').Nonempty) ∨
          ∃ (i : Fin 3) (W : M → Circle), i ≠ 0 ∧ Φ.IsPartTurn i W ∧
            ∀ t₁ t₂ n, Φ.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ n →
              (n.natAbs : ℕ∞) ≤ (γ '' Ioo t₁ t₂ ∩ (K ∩ L)).encard := by
  obtain ⟨D₁, F₁, K, h₁, heq, hK, hdK, hfE, htE, hfK, htK, hminE, htriE, hess⟩ :=
    X.exists_pair_position hE hDF hleast hdiv
  refine ⟨D₁, F₁, K, h₁, heq, fun D₂ F₂ h₂ => heq ▸ hleast D₂ F₂ h₂, hK, hfE, htE, hminE, htriE,
    fun Φ => ⟨(hess Φ).1, fun γ hγ hper hinj hr => ?_⟩⟩
  rcases (F₁ ∩ K ∩ L).eq_empty_or_nonempty with hoff | hne
  · exact Or.inr (X.exists_circle_of_disjoint hK.2.1
      ((hdK D₁ F₁ h₁).resolve_left (not_nonempty_iff_eq_empty.2 hoff)).1 Φ
      (disjoint_left.2 fun x hx hx' =>
        eq_empty_iff_forall_notMem.1 hoff x ⟨⟨hx.1, hx'.1⟩, hx.2⟩) γ hγ hper hinj)
  · exact Or.inl ⟨hne, X.exists_zero_data hK.2.1 Φ hfK htK hne (hess Φ).2 γ hγ hper hinj hr⟩

end Manifold3.SeifertIsotopy.LevelBlocks

end
