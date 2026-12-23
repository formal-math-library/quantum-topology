/-
Strips glued to thick surfaces and to unions of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.IsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Renumber
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Gluing

/-!
# Renumbering the boundaries of thick surfaces and of unions of discs

Gluing strips to a surface renumbers its boundaries. So thick surfaces remain thick, and unions of
discs remain unions of discs.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.isThick_left`, `IsStrip.isThick_right`
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.isDiscs_left`, `IsStrip.isDiscs_right`
-/

open ChainFactorization Set Function

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' β β' : OpenClosedBoundary L}

section Embedding

variable {X : SurfaceFamily α β 0} {Y : SurfaceFamily α' β' 0}
  {φ : ExtendedSimplex 0 → X.carrier → Y.carrier} (hφ : IsSmoothEmbedding X Y φ)
  (σ : Fin α.numOpen ≃ Fin α'.numOpen) (τ : Fin β.numOpen ≃ Fin β'.numOpen)
  (h : ∀ b k z, (Y.collarStrip b (σ.sumCongr τ k)).toFun z = φ b ((X.collarStrip b k).toFun z))

include h in
/-- The ends of a surface with renumbered boundaries. -/
theorem ends_sumCongr (b : ExtendedSimplex 0) (k : Fin α.numOpen ⊕ Fin β.numOpen)
    (z : EuclideanHalfSpace 2) : Y.ends b (σ.sumCongr τ k) z = φ b (X.ends b k z) := by
  rcases k with k | k
  exacts [h b (.inl k) _, h b (.inr k) _]

include hφ h

/-- A thick surface remains thick when its boundaries are renumbered. -/
theorem IsThick.renumber (hX : X.IsThick) : Y.IsThick := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨p, hp⟩ := Y.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  let ρ := σ.sumCongr τ
  have hE : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → φ b (e (ρ.symm k) z) = Y.ends b k z :=
    fun k z hz hz' => by
      obtain ⟨k, rfl⟩ := ρ.surjective k
      rw [ρ.symm_apply_apply, ← hXe _ z hz hz', ends_sumCongr σ τ h]
  refine ⟨R, p, fun k => φ b ∘ e (ρ.symm k), hR, (isEnds hp).of_eqOn one_lt_two
    (fun k z hz hz' => hE k z hz (hz'.trans (by norm_num)))
    (fun k z hz hz' => (hφ.comp_end ho hp he _ hz hz').1)
    (fun k z hz hz' => (hφ.comp_end ho hp he _ hz hz').2) fun k k' z w hz hz' hw hw' hzw =>
      (he.eq_of_eq _ _ _ _ hz hz' hw hw' (hφ.injective b hzw)).imp_left fun h => ρ.symm.injective h,
    fun b' k z hz hz' => ?_⟩
  obtain rfl := Subsingleton.elim b b'
  exact (hE k z hz hz').symm

/-- A union of discs remains one when its boundaries are renumbered. -/
theorem IsDiscs.renumber (hs : ∀ b, Surjective (φ b))
    {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L} (hX : X.IsDiscs π s) :
    Y.IsDiscs ((σ.sumCongr τ).permCongr π) s := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  let e : X.carrier ≃ₜ Y.carrier :=
    (hφ.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective (hs b)
  have h1 : ∀ x, e '' connectedComponent x = connectedComponent (φ b x) := fun x => by
    have h2 := e.image_connectedComponentIn (mem_univ x)
    rwa [image_univ, e.range_coe, connectedComponentIn_univ, connectedComponentIn_univ] at h2
  have h2 : ∀ x y, φ b y ∈ connectedComponent (φ b x) ↔ y ∈ connectedComponent x := fun x y => by
    rw [← h1]
    exact e.injective.mem_set_image
  refine ⟨fun y => ?_, Equiv.ext fun k => next_eq_iff.2 ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hs b y
    have := hX.simplyConnectedSpace x
    exact ((e.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (h1 x))).symm.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨k, rfl⟩ := (σ.sumCongr τ).surjective k
    have h3 : ∀ k s, Y.side (σ.sumCongr τ k) s = hφ.isEmbeddingFamily.mapParts (X.side k s) :=
      fun k s => (mapParts_side hφ.isEmbeddingFamily (fun b z => h b k z) s).symm
    have h4 : ∀ k, (σ.sumCongr τ k).isRight = k.isRight ∧ (σ.sumCongr τ k).isLeft = k.isLeft := by
      rintro (k | k) <;> exact ⟨rfl, rfl⟩
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, h3, h3, (h4 _).1, (h4 _).2, ← hX.next_eq,
      side_next]
  · obtain ⟨n, x, hx, hx', rfl⟩ := hX.exists_free
    refine ⟨n, fun k => ⟨φ b (x k), (hφ.isEmbeddingFamily.mem_boundary_iff b).2 (x k).2⟩,
      fun k l hkl => hx k l ((h2 _ _).1 hkl), fun y => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := hs b y
      have h3 : Y.endsAt (φ b y) = ∅ ↔ X.endsAt y = ∅ := by
        rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, not_iff_not]
        refine (σ.sumCongr τ).surjective.exists.trans (exists_congr fun k => ?_)
        refine exists_congr fun b' => exists_congr fun z => and_congr_right fun _ => ?_
        obtain rfl := Subsingleton.elim b b'
        rw [ends_sumCongr σ τ h, h2]
      rw [h3, hx']
      exact exists_congr fun k => (h2 _ _).symm
    · exact Multiset.map_congr rfl fun k _ => (hφ.label b (x k) ⟨_, _⟩ rfl).symm

end Embedding

namespace IsStrip

section Left

variable {f : BoundaryIso α α'} {S : SurfaceFamily α α' 0} (hS : IsStrip f S)
  {X : SurfaceFamily α' β 0} {Y : SurfaceFamily α β 0} {i : ExtendedSimplex 0 → S.carrier →
  Y.carrier} {j : ExtendedSimplex 0 → X.carrier → Y.carrier} (h : IsComposite S X Y i j)

include hS h

/-- The collars of a surface after gluing strips to its incoming boundaries. -/
theorem collarStrip_left (b : ExtendedSimplex 0) (k : Fin α'.numOpen ⊕ Fin β.numOpen)
    (z : halfAnnulus) : (Y.collarStrip b (f.intervals.symm.sumCongr (.refl _) k)).toFun z =
      j b ((X.collarStrip b k).toFun z) := by
  rcases k with k | k
  · obtain ⟨k, rfl⟩ := f.intervals.surjective k
    rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
    exact hS.incoming_eq h k b z
  · exact h.outgoing k b z

/-- Thick surfaces remain thick when strips are glued to their incoming boundaries. -/
theorem isThick_left (hX : X.IsThick) : Y.IsThick :=
  hX.renumber h.right.isSmoothEmbedding _ _ (hS.collarStrip_left h)

/-- Unions of discs remain such when strips are glued to their incoming boundaries. -/
theorem isDiscs_left {π : Equiv.Perm (Fin α'.numOpen ⊕ Fin β.numOpen)} {s : Multiset L}
    (hX : X.IsDiscs π s) : Y.IsDiscs ((f.intervals.symm.sumCongr (.refl _)).permCongr π) s :=
  hX.renumber h.right.isSmoothEmbedding _ _ (hS.collarStrip_left h) (hS.surjective_right h)

end Left

section Right

variable {f : BoundaryIso β β'} {S : SurfaceFamily β β' 0} (hS : IsStrip f S)
  {X : SurfaceFamily α β 0} {Y : SurfaceFamily α β' 0} {i : ExtendedSimplex 0 → X.carrier →
  Y.carrier} {j : ExtendedSimplex 0 → S.carrier → Y.carrier} (h : IsComposite X S Y i j)

include hS h

/-- The collars of a surface after gluing strips to its outgoing boundaries. -/
theorem collarStrip_right (b : ExtendedSimplex 0) (k : Fin α.numOpen ⊕ Fin β.numOpen)
    (z : halfAnnulus) : (Y.collarStrip b ((Equiv.refl _).sumCongr f.intervals k)).toFun z =
      i b ((X.collarStrip b k).toFun z) := by
  rcases k with k | k
  exacts [h.incoming k b z, hS.outgoing_eq h k b z]

/-- Thick surfaces remain thick when strips are glued to their outgoing boundaries. -/
theorem isThick_right (hX : X.IsThick) : Y.IsThick :=
  hX.renumber h.left.isSmoothEmbedding _ _ (hS.collarStrip_right h)

/-- Unions of discs remain such when strips are glued to their outgoing boundaries. -/
theorem isDiscs_right {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L}
    (hX : X.IsDiscs π s) : Y.IsDiscs (((Equiv.refl _).sumCongr f.intervals).permCongr π) s :=
  hX.renumber h.left.isSmoothEmbedding _ _ (hS.collarStrip_right h) (hS.surjective_left h)

end Right

end IsStrip

end StatementNotions.OpenModuli.SurfaceFamily

