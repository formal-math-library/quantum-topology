/-
Surfaces with all filling systems that contain one of them.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Flagged
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagChains
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.PieceFillings

/-!
# Upper sets of filling systems

A family of filling systems on a surface is an upper set if it consists of all filling systems that
contain one of its members. Gluing a surface with one filling system respects this, if no seam cuts
off a disc.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.IsUpper`

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.IsUpper.comp`: gluing a surface with one filling system.
* `StatementNotions.OpenModuli.FlaggedFamily.isUpper_iff_of_joined`: surfaces of one component.
-/

open ChainFactorization Set
open scoped Manifold

universe u

namespace StatementNotions.OpenModuli.FlaggedFamily

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {T : OrientationTheory L} {P : Type} [Preorder P]

section Upper

variable {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- The filling systems are all those that contain one of them, ordered like the indices. -/
structure IsUpper (x : FlaggedFamily T α β n P) : Prop where
  le_of_subset : ∀ {k l}, x.flag k ⊆ x.flag l → k ≤ l
  exists_flag_eq : ∀ {k A}, x.surface.IsFilling A → x.flag k ⊆ A → ∃ l, x.flag l = A

/-- **Gluing a surface with one filling system** respects upper sets of filling systems if no seam
cuts off a disc. -/
theorem IsUpper.comp {u : FlaggedFamily T α γ n P} {y : FlaggedFamily T γ β n P}
    {z : FlaggedFamily T α β n P} {i j} (hy : y.IsUpper) (h : u.IsComposite y z i j)
    (hu : ∀ k, u.flag k = univ)
    (hu' : ∀ p : u.surface.carrier, SimplyConnectedSpace (connectedComponent p))
    (hy' : ∀ p : y.surface.carrier, SimplyConnectedSpace (connectedComponent p))
    (hs : ∀ k, u.surface.next (.inr k) ≠ .inr k) (hs' : ∀ k, y.surface.next (.inl k) ≠ .inl k) :
    z.IsUpper := by
  obtain ⟨h, -, hf⟩ := h
  have hf' : ∀ k, z.flag k = range h.left.isEmbeddingFamily.arcs ∪
      h.right.isEmbeddingFamily.arcs '' y.flag k := fun k => by rw [hf, hu, image_univ]
  have key : ∀ {k A}, y.surface.IsFilling A → z.flag k ⊆ range h.left.isEmbeddingFamily.arcs ∪
      h.right.isEmbeddingFamily.arcs '' A → y.flag k ⊆ A := fun hA hk =>
    h.subset_of_image_subset hu' hy' (fun k _ hk => (hs' k hk).elim) hs hA.leastArcs_subset
      (subset_union_right.trans ((hf' _).ge.trans hk))
  refine ⟨fun {k l} hkl => hy.le_of_subset (key (y.isFilling_flag l) (hf' l ▸ hkl)),
    fun {k A} hA hk => ?_⟩
  obtain ⟨A, hA', rfl⟩ :=
    h.exists_isFilling hu' hy' hA (subset_union_left.trans ((hf' k).ge.trans hk))
  obtain ⟨l, hl⟩ := hy.exists_flag_eq hA' (key hA' hk)
  exact ⟨l, by rw [hf', hl]⟩

end Upper

/-- The surfaces of one component of the moduli of filling systems have upper sets of filling
systems, or none of them has. -/
theorem isUpper_iff_of_joined {α β : OpenBoundary L} {x y : FlaggedFamily T α.1 β.1 0 P}
    (h : (flagSystem T).joined α β (.of P) x y) : x.IsUpper ↔ y.IsUpper := by
  refine iff_of_joined (Q := IsUpper) (fun {n x y φ} h hx => ?_) (fun x θ => ?_) h
  · obtain ⟨h, -, hf⟩ := h
    have hi := (h.isEmbeddingFamily.bijective_arcs h.surjective).1
    refine ⟨fun hkl => hx.le_of_subset ?_, fun {k A} hA hk => ?_⟩
    · rwa [hf, hf, image_subset_image_iff hi] at hkl
    · obtain ⟨⟨A, hA'⟩, h'⟩ := h.isSmoothIso.fillings.surjective ⟨A, hA⟩
      obtain rfl := congrArg Subtype.val h'
      rw [hf] at hk
      obtain ⟨l, rfl⟩ := hx.exists_flag_eq hA' ((image_subset_image_iff hi).1 hk)
      exact ⟨l, hf l⟩
  · exact ⟨fun h => ⟨h.le_of_subset, fun hA hk => h.exists_flag_eq (hA.comap θ) hk⟩,
      fun h => ⟨h.le_of_subset, fun hA hk => h.exists_flag_eq
        ((isFilling_iff (ExtendedSimplex.map θ default)).2 (hA default)) hk⟩⟩

end StatementNotions.OpenModuli.FlaggedFamily
