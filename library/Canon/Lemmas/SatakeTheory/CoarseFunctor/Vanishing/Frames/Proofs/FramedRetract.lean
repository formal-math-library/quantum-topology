import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Sheaves that are unital at a point come from framed bundles

Let `x` be a point of a curve and `M` a sheaf on the pairs of a finite subset of the curve and a
bundle near it, for a connected reductive group.  If `M` is the sheaf of its sections over the
extensions of the bundle to `x`, it is a direct summand of the sections over the extensions with a
frame at `x`.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_retract_of_couniversal`: the formal part.
* `SatakeTheory.CoarseFunctor.nonempty_retract_of_torsor`: the same for a torsor.
* `SatakeTheory.CoarseFunctor.FramedFamily.nonempty_retract_framedSections`: the direct summand.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Formal

variable {C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₂] [Category* C₃] [Category* D₁] [Category* D₂]
  [Category* D₃]

/-- Let `M` be a direct summand of the object that classifies maps to `Q M` out of values of `Q`.
Then an object that classifies maps to `M` is a direct summand of one that classifies maps to
`Q M`. -/
theorem nonempty_retract_of_couniversal {F : D₁ ⥤ D₂} {Q : D₂ ⥤ D₃} {M : D₂}
    (τ : ∀ Z, (Q.obj Z ⟶ Q.obj M) → (Z ⟶ M))
    (hτ : ∀ {Z Z'} (f : Z ⟶ Z') g, τ _ (Q.map f ≫ g) = f ≫ τ _ g) {j : Q.obj M ⟶ Q.obj M}
    (hj : τ _ j = 𝟙 M) {N L : D₁} {θ : F.obj N ⟶ M}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ N => F.map φ ≫ θ) {ε : Q.obj (F.obj L) ⟶ Q.obj M}
    (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ L => Q.map (F.map φ) ≫ ε) :
    Nonempty (Retract N L) := by
  obtain ⟨i, hi : Q.map (F.map i) ≫ ε = Q.map θ ≫ j⟩ := (hε N).2 (Q.map θ ≫ j)
  obtain ⟨r, hr : F.map r ≫ θ = τ _ ε⟩ := (hθ L).2 (τ _ ε)
  refine ⟨⟨i, r, (hθ N).1 ?_⟩⟩
  dsimp only
  rw [F.map_comp, Category.assoc, hr, ← hτ, hi, hτ, hj, F.map_id, Category.comp_id,
    Category.id_comp]

/-- The hypothesis of the formal part, from a functor on equivalent categories with a right
adjoint. -/
theorem exists_splitting_of_retract {Q : D₂ ⥤ D₃} {Q' : C₂ ⥤ C₃} {K₂ : D₂ ⥤ C₂} {K₃ : D₃ ⥤ C₃}
    [K₂.Full] [K₂.Faithful] [K₃.Full] [K₃.Faithful] (ν : Q ⋙ K₃ ≅ K₂ ⋙ Q') {Γ : C₃ ⥤ C₂}
    (adj : Q' ⊣ Γ) (h : Retract (𝟭 C₂) (Q' ⋙ Γ)) (M : D₂) :
    ∃ τ : ∀ Z, (Q.obj Z ⟶ Q.obj M) → (Z ⟶ M),
      (∀ {Z Z'} (f : Z ⟶ Z') g, τ _ (Q.map f ≫ g) = f ≫ τ _ g) ∧ ∃ j, τ _ j = 𝟙 M := by
  refine ⟨fun Z g => K₂.preimage (adj.homEquiv _ _ (ν.inv.app Z ≫ K₃.map g ≫ ν.hom.app M) ≫
    h.r.app _), fun {Z Z'} f g => K₂.map_injective ?_,
      K₃.preimage (ν.hom.app M ≫ (adj.homEquiv _ _).symm (h.i.app _) ≫ ν.inv.app M),
      K₂.map_injective ?_⟩
  · have hf := ν.inv.naturality f
    dsimp at hf
    simp only [Functor.map_preimage, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hf, adj.homEquiv_naturality_left, Category.assoc]
  · simp [← NatTrans.comp_app]

end Formal

open FramedFamily

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)

include hH hη

/-- **Sections are direct summands of sections over a torsor.**  Here `N` consists of the sections
of `M` along a map, and `L` of those over the torsor. -/
theorem nonempty_retract_of_torsor {Y Z : Prestack k} (v : Y ⟶ B) (r : Y ⟶ Z)
    {M : qcohHo.obj (op Y)} {N L : qcohHo.obj (op Z)} {θ : (sheafPullback r).obj N ⟶ M}
    (hθ : ∀ T, Function.Bijective fun φ : T ⟶ N => (sheafPullback r).map φ ≫ θ)
    {M' : qcohHo.obj (op (torsor η v))} (i : M' ≅ (sheafPullback (torsor.proj η v)).obj M)
    {ε : (sheafPullback (torsor.proj η v ≫ r)).obj L ⟶ M'}
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ L =>
      (sheafPullback (torsor.proj η v ≫ r)).map φ ≫ ε) : Nonempty (Retract N L) := by
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction v hη
  obtain ⟨h⟩ := nonempty_retract_torsor v hη hH adj
  have := Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have := Operators.isEquivalence_underlyingToColours (sheafTensor (torsor η v))
  obtain ⟨τ, hτ, j, hj⟩ := exists_splitting_of_retract
    (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (torsor.proj η v))).symm
      adj h M
  have key : ∀ T, T = sheafPullback r ⋙ sheafPullback (torsor.proj η v) →
      ∀ ε : T.obj L ⟶ M', (∀ Z, Function.Bijective fun φ : Z ⟶ L => T.map φ ≫ ε) →
        Nonempty (Retract N L) := by
    rintro _ rfl ε hε
    have hi Z := (show Function.Bijective (· ≫ i.hom) from i.homToEquiv.bijective).comp (hε Z)
    simp only [Function.comp_def, Category.assoc] at hi
    exact nonempty_retract_of_couniversal τ hτ hj hθ hi
  exact key _ (sheafPullback_comp _ _) ε hε

/-- **Sheaves that are unital at a point are direct summands of sections over framed bundles.**
Here `N` consists of the sections of `M` over the extensions of a bundle to the point, and `L` of
those over the extensions with a frame. -/
theorem FramedFamily.nonempty_retract_framedSections
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (x : (Prestack.algebraPoints X).sections) {A : SubsetFamily X} {R : Prestack k}
    (a : (spreads X B).obj (.ofKind ⊤) ⟶ R) {N L : qcohHo.obj (op ((spreads X B).obj A))}
    {M : qcohHo.obj (op R)}
    {θ : (sheafPullback ((spreads X B).map
        (SubsetFamily.union.snd : (withPoint x A).obj ⟶ A))).obj N ⟶
      (sheafPullback ((spreads X B).map (toSubsets (withPoint x A).obj) ≫ a)).obj M}
    (hθ : ∀ T, Function.Bijective fun φ : T ⟶ N => (sheafPullback _).map φ ≫ θ)
    {ε : (sheafPullback (forgetPoint x _ (pointSlice.leftFibrations_points B
        (η.left.app _ (trivialTorsor k H))) A)).obj L ⟶
      (sheafPullback ((framedSpreads x _ _).map (toAll (withPoint x A)))).obj
        ((sheafPullback (forgetAll x _ _ ≫ a)).obj M)}
    (hε : ∀ T, Function.Bijective fun φ : T ⟶ L => (sheafPullback _).map φ ≫ ε) :
    Nonempty (Retract N L) := by
  have w := map_toAll_forgetAll x _ (pointSlice.leftFibrations_points B
    (η.left.app _ (trivialTorsor k H))) (withPoint x A)
  exact nonempty_retract_of_torsor hH hη ((pointValue x B).app (withPoint x A)) _ hθ
    (eqToIso (Functor.congr_obj (sheafPullback_square ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) w).trans (Category.assoc _ _ _)))) M)) hε

end SatakeTheory.CoarseFunctor

end
