/-
The common part of two composable surfaces.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.MayerVietoris
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine

/-!
# The outgoing collars of a family of surfaces

## Main statements

* `RefinedNotions.DetGluing.subsingleton_outgoingPart`: their first cohomology vanishes.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set StatementNotions
  StatementNotions.OpenModuli Topology

universe u

namespace RefinedNotions.DetGluing

section Collars

variable {k n : ℕ} {T : Type} [TopologicalSpace T]
  {a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)} {A : Set T}

/-- A union of disjoint open collars has the cohomology of the collars. -/
theorem nonempty_res_collars (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    Nonempty (Res (relCoboundary (∅ : Set A))) ∧
      Subsingleton (relativeCohomology ℤ A ℤ ∅ 1) := by
  have h := isPairGluing_collarMap ha hne hA
  have hW : A = ∅ ∪ range (collarMap a) := Set.ext h.mem_left
  subst hW
  have h₁ := nonempty_res_of_bijective h.bijective_right₀ h.bijective_right₁
    (CollarSpace.nonempty_res k n).some
  have h₂ := (bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁) 1
    one_lt_two).1.subsingleton
  rw [preimage_empty] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Collars

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n)

theorem nonempty_res_outgoingPart : Nonempty (Res (relCoboundary (∅ : Set X.outgoingPart))) :=
  (nonempty_res_collars X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart).1

/-- The outgoing open collars are contractible. -/
theorem subsingleton_outgoingPart : Subsingleton (relativeCohomology ℤ X.outgoingPart ℤ ∅ 1) :=
  (nonempty_res_collars X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart).2

theorem isOpen_outgoingPart : IsOpen X.outgoingPart := by
  have h : X.outgoingPart = ⋃ k, range (X.outgoingMap k) := ext fun q => by
    simp [X.mem_outgoingPart]
  rw [h]
  exact isOpen_iUnion fun k => (X.isOpenEmbedding_outgoingMap k).isOpen_range

/-- The total space of a family of surfaces has finitely generated cohomology. -/
theorem nonempty_res_total :
    Nonempty (Res (relCoboundary (∅ : Set (ExtendedSimplex n × X.carrier)))) := by
  have := subsingleton_outgoingPart X
  have h := isPairGluing_restrict (q := .id X.outgoingPart) (isOpen_outgoingPart X)
    surjective_relCoboundary .id surjective_id
  obtain ⟨a⟩ := X.nonempty_res
  obtain ⟨b⟩ := nonempty_res_outgoingPart X
  obtain ⟨o⟩ := Orientation.nonempty_of_res a
  obtain ⟨o'⟩ := Orientation.nonempty_of_res b
  exact (Orientation.exists_isProduct h.isShortExact o o').choose.nonempty_res

theorem finite_total : ∀ {m : ℕ}, m < 2 →
    Module.Finite ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ m)
  | 0, _ => finite_relativeCohomology_zero (nonempty_res_total X).some
  | 1, _ => finite_relativeCohomology_one (nonempty_res_total X).some

theorem finite_outgoingPart : Module.Finite ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0) :=
  finite_relativeCohomology_zero (nonempty_res_outgoingPart X).some

section Composites

variable {α β γ : OpenBoundary L} {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
  {Z : OpenClosedFamily α.1 γ.1 n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- The outgoing boundaries of a composite lie in the later piece. -/
theorem outgoingPart_subset_range (h : OpenClosedFamily.IsComposite X Y Z i j) :
    Z.outgoingPart ⊆ range (totalMap h.right.1.1) := by
  rintro ⟨b, z⟩ ⟨k, w, hw⟩
  exact ⟨(b, Y.outgoing (.inr k) b w), Prod.ext rfl ((h.outgoing _ b w).symm.trans hw)⟩

/-- The total space of a composite is glued from those of its pieces along the outgoing collars of
the earlier one. -/
theorem isPairGluing_composite (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing X.outgoingPart (∅ : Set (ExtendedSimplex n × Y.carrier))
      (∅ : Set (ExtendedSimplex n × Z.carrier)) (totalMap h.left.1.1) (totalMap h.right.1.1) :=
  have := subsingleton_outgoingPart X
  isPairGluing_empty (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing
    (outgoingPart_subset_range h) surjective_relCoboundary

/-- The outgoing collars of the earlier piece as a part of the later one. -/
theorem exists_common (h : OpenClosedFamily.IsComposite X Y Z i j) :
    ∃ k : C(X.outgoingPart, ExtendedSimplex n × Y.carrier),
      ∀ a, totalMap h.right.1.1 (k a) = totalMap h.left.1.1 a :=
  exists_overlap (isOpenEmbedding_totalMap _) fun x hx =>
    (((isPairGluing_composite h).mem_left x).1 hx).elim False.elim id

/-- The later piece has the outgoing collars of a composite. -/
theorem surjective_restrictPair (h : OpenClosedFamily.IsComposite X Y Z i j)
    (h' : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart) :
    Surjective (OpenModuli.restrictPair _ h') := fun z => by
  obtain ⟨y, hy⟩ := outgoingPart_subset_range h z.2
  exact ⟨⟨y, ((OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing.mem_right y).2
    (hy ▸ z.2)⟩, Subtype.ext hy⟩

theorem isOpenEmbedding_restrictPair (h : OpenClosedFamily.IsComposite X Y Z i j)
    (h' : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart) :
    IsOpenEmbedding (OpenModuli.restrictPair _ h') :=
  (isOpenEmbedding_totalMap _).restrict h' (isOpen_outgoingPart Y)

theorem bijective_map_restrictPair (h : OpenClosedFamily.IsComposite X Y Z i j)
    (h' : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart) :
    Bijective (relativeCohomology.map ℤ ℤ 0 (OpenModuli.restrictPair _ h') (mapsTo_empty _ ∅)) :=
  bijective_map_of_isQuis (isQuis_relRestrict (A := ∅) (B := ∅) (isOpenEmbedding_restrictPair h h')
    (surjective_restrictPair h h') fun _ => .rfl) 0 two_pos

theorem isPairGluing_outgoingPart (h : OpenClosedFamily.IsComposite X Y Z i j)
    (h' : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart) :
    IsPairGluing Z.outgoingPart (∅ : Set Y.outgoingPart) (∅ : Set (ExtendedSimplex n × Z.carrier))
      (ContinuousMap.id (ExtendedSimplex n × Z.carrier))
      (((ContinuousMap.id _).restrict Z.outgoingPart).comp (OpenModuli.restrictPair _ h')) :=
  have := subsingleton_outgoingPart Z
  isPairGluing_restrict (isOpen_outgoingPart Z) surjective_relCoboundary
    (isOpenEmbedding_restrictPair h h') (surjective_restrictPair h h')

end Composites

end RefinedNotions.DetGluing
