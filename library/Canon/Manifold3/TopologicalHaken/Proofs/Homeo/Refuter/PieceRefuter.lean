/-
The refuter of the piece problem from the refuters of the kinds.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ClosedKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitRefuter

/-!
# The refuter of the piece problem

Every piece is closed special, an interval bundle over a closed surface, or split.  Split pieces
are refuted through choices and witnesses, the other kinds are decided on their codes, and pieces
of different kinds have no signed homeomorphism.  So the absence of a signed homeomorphism of
pieces has certificates.

## Main results

* `LowDimensionalTopology.Refuter.exists_pieceRefuter`.
-/

open LowDimensionalTopology.GraphSystems
open LowDimensionalTopology.ListedGroup (sideList treeTest)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {σ ν ω β : Type} [Primcodable σ] [Primcodable ν] [Primcodable ω] [Primcodable β]

/-- A split piece: it has a tested side. -/
theorem hasRefutation_split (I : SplitInterface σ ν ω)
    (htable : ∀ (p : SignQuestion) (s t : SplitSide σ), IsPiece p.1.1 → IsPiece p.1.2 →
      sideTest I.vertexTest p.1.1 s = true → sideTest I.vertexTest p.1.2 t = true →
        ∃ T, I.tableTest (s, t) T = true) :
    HasRefutation (fun p : SignQuestion => IsPiece p.1.1 ∧ IsPiece p.1.2)
      (fun p => SignedHomeo p.1.1 p.1.2 p.2)
      fun p => (∃ s, sideTest I.vertexTest p.1.1 s = true) ∧
        ∃ t, sideTest I.vertexTest p.1.2 t = true := by
  obtain ⟨refute, hr, hsound, hcomplete⟩ := exists_splitRefuter I
  refine ⟨_, inferInstance, refute, hr, fun p a hH => hsound p a hH.1 hH.2, ?_⟩
  rintro p hH ⟨⟨s, hs⟩, t, ht⟩ hP
  obtain ⟨T, hT⟩ := htable p s t hH.1 hH.2 hs ht
  exact hcomplete p hH.1 hH.2 ⟨((s, t), T), by simp [splitTest, hs, ht, hT]⟩ hP

/-- **The refuter of the piece problem**, from the split interface, the kind of interval bundles,
the cover by the kinds and the lemmas that tell the kinds apart. -/
theorem exists_pieceRefuter (I : SplitInterface σ ν ω)
    (htable : ∀ (p : SignQuestion) (s t : SplitSide σ), IsPiece p.1.1 → IsPiece p.1.2 →
      sideTest I.vertexTest p.1.1 s = true → sideTest I.vertexTest p.1.2 t = true →
        ∃ T, I.tableTest (s, t) T = true)
    (hclosed : ∀ (x y : PieceInput) (e : Bool) (a b : ℕ) (P Q : List (List ℕ)),
      IsPiece x → IsPiece y → sideList x.1 = [] → sideList y.1 = [] →
      treeTest x.1 a P = true → treeTest y.1 b Q = true →
      (SignedHomeo x y e ↔
        Nonempty (listedGroup (piecePresentation x P) ≃* listedGroup (piecePresentation y Q))))
    {bundleTest : PieceInput → β → Bool} {bundleSame : β → β → Bool}
    (hbundle : Primrec₂ bundleTest) (hsame : Primrec₂ bundleSame)
    (hdecide : ∀ (p : SignQuestion) a b, IsPiece p.1.1 → IsPiece p.1.2 →
      bundleTest p.1.1 a = true → bundleTest p.1.2 b = true →
      (bundleSame a b = true ↔ SignedHomeo p.1.1 p.1.2 p.2))
    (hcover : ∀ x, IsPiece x → (∃ s, closedKindTest x s = true) ∨
      (∃ b, bundleTest x b = true) ∨ ∃ s, sideTest I.vertexTest x s = true)
    (hclosedBundle : ∀ x y e s b, IsPiece x → IsPiece y → closedKindTest x s = true →
      bundleTest y b = true → ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e)
    (hclosedSplit : ∀ x y e s t, IsPiece x → IsPiece y → closedKindTest x s = true →
      sideTest I.vertexTest y t = true → ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e)
    (hbundleSplit : ∀ x y e b t, IsPiece x → IsPiece y → bundleTest x b = true →
      sideTest I.vertexTest y t = true → ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e) :
    ∃ (κ : Type) (_ : Primcodable κ) (refute : SignQuestion → κ → Bool), Primrec₂ refute ∧
      (∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true → ¬ SignedHomeo x y e) ∧
      ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
        ∃ a, refute ((x, y), e) a = true := by
  let H : SignQuestion → Prop := fun p => IsPiece p.1.1 ∧ IsPiece p.1.2
  let P : SignQuestion → Prop := fun p => SignedHomeo p.1.1 p.1.2 p.2
  have hsplit := hasRefutation_split I htable
  have hcc := hasRefutation_closed hclosed
  have hbb := HasRefutation.within (H := H) (P := P) hbundle hsame
    fun p a b hH => hdecide p a b hH.1 hH.2
  have hcb := HasRefutation.cross (H := H) (P := P) primrec_closedKindTest hbundle
    fun p s b hH h => h.elim (fun h => (hclosedBundle _ _ p.2 s b hH.1 hH.2 h.1 h.2).1)
      fun h => (hclosedBundle _ _ p.2 s b hH.2 hH.1 h.2 h.1).2
  have hcs := HasRefutation.cross (H := H) (P := P) primrec_closedKindTest (primrec_sideTest I)
    fun p s t hH h => h.elim (fun h => (hclosedSplit _ _ p.2 s t hH.1 hH.2 h.1 h.2).1)
      fun h => (hclosedSplit _ _ p.2 s t hH.2 hH.1 h.2 h.1).2
  have hbs := HasRefutation.cross (H := H) (P := P) hbundle (primrec_sideTest I)
    fun p b t hH h => h.elim (fun h => (hbundleSplit _ _ p.2 b t hH.1 hH.2 h.1 h.2).1)
      fun h => (hbundleSplit _ _ p.2 b t hH.2 hH.1 h.2 h.1).2
  have hall : HasRefutation H P fun _ => True :=
    (((((hsplit.union hcc).union hbb).union hcb).union hcs).union hbs).mono fun p hH _ => by
      rcases hcover _ hH.1 with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;>
        rcases hcover _ hH.2 with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
      · exact .inl (.inl (.inl (.inl (.inr ⟨⟨s, hs⟩, t, ht⟩))))
      · exact .inl (.inl (.inr (.inl ⟨s, t, hs, ht⟩)))
      · exact .inl (.inr (.inl ⟨s, t, hs, ht⟩))
      · exact .inl (.inl (.inr (.inr ⟨t, s, hs, ht⟩)))
      · exact .inl (.inl (.inl (.inr ⟨⟨s, hs⟩, t, ht⟩)))
      · exact .inr (.inl ⟨s, t, hs, ht⟩)
      · exact .inl (.inr (.inr ⟨t, s, hs, ht⟩))
      · exact .inr (.inr ⟨t, s, hs, ht⟩)
      · exact .inl (.inl (.inl (.inl (.inl ⟨⟨s, hs⟩, t, ht⟩))))
  obtain ⟨κ, i, refute, hr, hsound, hcomplete⟩ := hall
  exact ⟨κ, i, refute, hr, fun x y e a hx hy => hsound ((x, y), e) a ⟨hx, hy⟩,
    fun x y e hx hy => hcomplete ((x, y), e) ⟨hx, hy⟩ trivial⟩

end LowDimensionalTopology.Refuter
