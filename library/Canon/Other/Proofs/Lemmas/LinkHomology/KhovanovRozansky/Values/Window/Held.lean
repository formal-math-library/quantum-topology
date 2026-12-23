import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ListedPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.DiscCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.UpToFactor

/-!
# Values held outside a disc

Two maps in homology into drawn diagrams are held outside a disc when one map into a diagram cut
along an outer picture common to both, with anything over the disc, followed by the maps induced
by two pure chain maps relative to the outside of the disc gives both, the two chain maps standing
in a given relation.

## Main definitions

* `DiscCut.IsPureMap`: a pure chain map between diagrams cut alike round a disc;
* `OuterPicture.ListedSection.discCut`;
* `LinkHomology.KhovanovRozansky.IsHeldValue`.

## Main results

* `DiscCut.IsPureMap.comp`, `DiscCut.IsPureMap.induces_comp`.
-/

noncomputable section

open Set

namespace Canon

namespace OuterPicture.ListedSection

open LinkHomology.KhovanovRozansky

variable {n : ℕ} {P : OuterPicture n} {l : P.Listing} {c : ℝ × ℝ} {r ρ : ℝ} {X X' : DrawnDiagram}
  (S : P.ListedSection l c r ρ X) (S' : P.ListedSection l c r ρ X')

/-- The drawn diagram cut round the disc. -/
def discCut : DiscCut l.code X.diagram where
  tangle := S.tangle
  cut := S.cut
  isDirected := by
    convert (S.fits.isPiece.of_reindexing l.reindexing).isDirected using 1
    funext i o
    exact (S.fits.parts S.filling (P.discFirst i)).isFilling.isInward_eq o

/-- Two sections of one listing differ over the disc only. -/
theorem sharesPieces_discCut : S.discCut.SharesPieces S'.discCut :=
  ⟨fun x => (S'.tangle_natAdd S.filling.code x).trans (S.tangle_natAdd S.filling.code x).symm,
    S.isInward_disc S'⟩

end OuterPicture.ListedSection

namespace LinkHomology.KhovanovRozansky

namespace DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' D'' : LinkDiagram}
  {C : DiscCut A D} {C' : DiscCut A D'} {C'' : DiscCut A D''} {m : ℕ} {q q' : ℤ}

/-- A chain map between diagrams cut alike round a disc, of the parity by which their resolutions
change and quantum degree `q`, that is pure over the disc. -/
def IsPureMap (m : ℕ) (q : ℤ) (h : C.SharesPieces C')
    (f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain) : Prop :=
  (replacement h).IsChainMap m (resolutionParity D' - resolutionParity D) q f ∧
    (innerTangle h).source.IsPure (innerTangle h).target f

variable {h : C.SharesPieces C'} {h' : C'.SharesPieces C''}
  {f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain}
  {g : (replacement h').marking.Chain →ₗ[ℚ] (replacement h').marking'.Chain}

/-- Pure maps compose. -/
theorem IsPureMap.comp (hg : IsPureMap m q' h' g) (hf : IsPureMap m q h f) :
    IsPureMap m (q + q') (h.trans h') (g ∘ₗ f) := by
  refine ⟨?_, TangleEmbedding.IsPure.comp (ι' := (innerTangle h).target) hg.2 hf.2⟩
  have t := hg.1.comp rfl hf.1
  rw [sub_add_sub_cancel' (resolutionParity D') (resolutionParity D) (resolutionParity D'')] at t
  exact t.restrict (L := (replacement h).trans (replacement h') rfl)
    (hσ := (crossings_trans_replacement h h').ge) (hslot := (replacement (h.trans h')).slot_eq)
    (harc := (replacement (h.trans h')).arc_eq) (marks_trans_replacement h h').ge
    (arcs_trans_replacement h h').ge

/-- What a composite of pure maps induces is the composite of what they induce. -/
theorem IsPureMap.induces_comp (hg : IsPureMap m q' h' g) (hf : IsPureMap m q h f)
    {φ : GradedMap m D D'} {ψ : GradedMap m D' D''} (hφ : (replacement h).Induces m q f φ)
    (hψ : (replacement h').Induces m q' g ψ) :
    (replacement (h.trans h')).Induces m (q + q') (g ∘ₗ f) (GradedMap.comp φ ψ) := by
  have t := hψ.comp rfl hφ hg.1 hf.1 (add_sub_cancel _ _) (add_sub_cancel _ _)
  erw [LinkMarking.castChain_rfl] at t
  exact t

end DiscCut

/-- The maps are held outside the disc: one map into a diagram cut along an outer picture with
crossings for holes, its piece over the disc running as the picture, followed by maps induced by
pure maps in the relation `R` at the time `t` and the numbered rim, gives both. -/
def IsHeldValue (n m : ℕ) (c : ℝ × ℝ) (r ρ : ℝ)
    (R : ℝ → (Fin n → PictureEnd) → ∀ {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}
      {D D' D'' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'} {C'' : DiscCut A D''}
      (h : C.SharesPieces C') (h' : C.SharesPieces C''),
      ((DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain) →
      ((DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain) →
        Prop)
    (t : ℝ) {U X X' : DrawnDiagram} (φ : UpToFactor.of m U.diagram ⟶ UpToFactor.of m X.diagram)
    (φ' : UpToFactor.of m U.diagram ⟶ UpToFactor.of m X'.diagram) : Prop :=
  ∃ (P : OuterPicture n) (_ : ∀ i, ∃ Q, P.place i = .crossing Q) (l : P.Listing)
    (S : P.ListedSection l c r ρ X) (S' : P.ListedSection l c r ρ X') (H : LinkDiagram)
    (C : DiscCut l.code H) (h : C.SharesPieces S.discCut) (h' : C.SharesPieces S'.discCut)
    (θ : GradedMap m U.diagram H) (q q' : ℤ)
    (f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain)
    (f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain)
    (ψ : GradedMap m H X.diagram) (ψ' : GradedMap m H X'.diagram),
    R t P.rim h h' f f' ∧ DiscCut.IsPureMap m q h f ∧ DiscCut.IsPureMap m q' h' f' ∧
      (DiscCut.replacement h).Induces m q f ψ ∧ (DiscCut.replacement h').Induces m q' f' ψ' ∧
      φ = (GradedMap.comp θ ψ).upToFactor ∧ φ' = (GradedMap.comp θ ψ').upToFactor

end LinkHomology.KhovanovRozansky

end Canon

end
