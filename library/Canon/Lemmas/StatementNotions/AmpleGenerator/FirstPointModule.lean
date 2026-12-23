import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.StatementNotions.AmpleGenerator.ManyPoints

/-!
# The structure sheaf of one of infinitely many points

On the disjoint union of countably many copies of `Spec k` the direct image of the structure sheaf
of the first point is not a line bundle, but it restricts to the structure sheaf of this point.

## Main definitions

* `StatementNotions.firstPointModule`: the direct image, as a module on the stack of points.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

variable (k : Type) [Field k]

/-- The direct image of the structure sheaf of the first point. -/
def firstPointSheaf : (manyPoints k).left.Modules :=
  (pushforward (firstPoint k).left).obj (structureModule _)

/-- It is quasi-coherent. -/
instance : (firstPointSheaf k).IsQuasicoherent :=
  have : QuasiCompact (firstPoint k).left :=
    ⟨fun _ _ _ => (Set.subsingleton_of_subsingleton (α := Spec (CommRingCat.of k))).isCompact⟩
  isQuasicoherent_pushforward_obj _

/-- The direct image, as a module on the stack of points. -/
def firstPointModule : StackModule (Over.forget (manyPoints k)) :=
  schemeModule _ (firstPointSheaf k)

/-- At the first point it is the structure sheaf. -/
theorem nonempty_firstPointModule_obj_iso :
    Nonempty ((firstPointModule k).obj (Over.mk (firstPoint k)) ≅ structureModule _) :=
  ⟨(Scheme.Modules.pullback (firstPoint k).left).mapIso (eqToIso (firstPointSheaf k).orZero_eq) ≪≫
    (restrictFunctorIsoPullback (firstPoint k).left).symm.app _ ≪≫
      (asIso (restrictAdjunction (firstPoint k).left).counit).app _⟩

/-- Its value at the universal point is the direct image. -/
def firstPointModuleObjIso : (firstPointModule k).obj (Over.mk (𝟙 _)) ≅ firstPointSheaf k :=
  (pullbackId _).app _ ≪≫ eqToIso (firstPointSheaf k).orZero_eq

/-- It is not a line bundle. -/
theorem not_isLineBundle_firstPointModule : ¬ (firstPointModule k).IsLineBundle := fun h => by
  let i (n : ℕ) : Spec (CommRingCat.of k) ⟶ (manyPoints k).left :=
    Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n
  have (n : ℕ) : IsOpenImmersion (i n) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n))
  obtain ⟨U, hU, e, he⟩ := ((isInvertible_of_rank_one (h.isLocallyFree _)).of_iso
    (firstPointModuleObjIso k)).exists_isGenerator (i 1 default)
  obtain ⟨V, hV⟩ : ∃ V, V = U ⊓ (i 1).opensRange := ⟨_, rfl⟩
  have hV0 : (firstPoint k).left ⁻¹ᵁ V = ⊥ := bot_unique fun x hx =>
    (disjoint_opensRange_sigmaι (fun _ : ℕ => Spec (CommRingCat.of k)) 0 1 zero_ne_one).le_bot
      ⟨⟨x, rfl⟩, (hV.le hx).2⟩
  have h0 : Subsingleton Γ(Spec (CommRingCat.of k), (firstPoint k).left ⁻¹ᵁ V) := by
    rw [hV0]
    infer_instance
  have : Nonempty V := ⟨⟨i 1 default, hV.ge ⟨hU, ⟨default, rfl⟩⟩⟩⟩
  exact one_ne_zero ((he V (hV.le.trans inf_le_left)).1 (h0.elim _ _))

/-- It has a non-zero section. -/
theorem sections_firstPointModule_ne_bot : ((firstPointModule k).tensorPow 1).sections ≠ ⊥ :=
  (sections_tensorPow_ne_bot_iff _ 1).2 <|
    exists_ne_zero_of_iso ((firstPointModuleObjIso k).symm ≪≫ (tensorUnitIso _).symm)
      (exists_structureModule_ne_zero (Spec (CommRingCat.of k)))

end StatementNotions

end
