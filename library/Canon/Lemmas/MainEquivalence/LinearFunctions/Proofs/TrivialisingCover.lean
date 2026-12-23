import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Torsors become trivial on a cover

Finitely many torsors of a connected reductive group on a prestack become trivial on the product of
their total spaces.  Inverse images of sheaves along this cover detect isomorphisms.

## Main result

* `MainEquivalence.exists_trivialising_cover`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

/-- A functor detects isomorphisms if the identity is a direct summand of its composite with another
functor. -/
theorem isIso_of_retract_id {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (r : Retract (𝟭 C) (F ⋙ G)) {M N : C} (φ : M ⟶ N) [IsIso (F.map φ)] : IsIso φ :=
  (MorphismProperty.isomorphisms C).of_retract (g := (F ⋙ G).map φ)
    { i := Arrow.homMk (r.i.app M) (r.i.app N) (r.i.naturality φ).symm
      r := Arrow.homMk (r.r.app M) (r.r.app N) (r.r.naturality φ).symm
      retract := Arrow.hom_ext _ _ (congr_app r.retract M) (congr_app r.retract N) }
    (inferInstanceAs (IsIso (G.map (F.map φ))))

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Torsors become trivial** on a cover that detects isomorphisms of sheaves. -/
theorem exists_trivialising_cover (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {Y : Prestack k} {K : Type u} [Finite K] (v : K → (Y ⟶ B)) :
    ∃ (T : Prestack k) (t : T ⟶ Y) (a : K → (T ⟶ pointSlice B (η.left.app _ (trivialTorsor k H)))),
      (∀ i, a i ≫ pointSlice.toBase B _ = t ≫ v i) ∧
        ∀ {M N : sheafColours Y} (φ : M ⟶ N), IsIso ((colourPullback t).map φ) → IsIso φ := by
  induction K using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨T, t, a, ha, hφ⟩ := h (v ∘ e)
    exact ⟨T, t, a ∘ e.symm, fun i => (ha _).trans (by simp), hφ⟩
  | h_empty =>
    obtain ⟨e, -⟩ := exists_colourPullback_id (Category.id_comp (𝟙 Y))
    exact ⟨Y, 𝟙 Y, PEmpty.elim, fun i => i.elim, fun φ _ => (NatIso.isIso_map_iff e φ).1
      (inferInstanceAs (IsIso ((colourPullback (𝟙 Y)).map ((colourPullback (𝟙 Y)).map φ))))⟩
  | h_option h =>
    obtain ⟨T, t, a, ha, hφ⟩ := h (v ∘ some)
    obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction (t ≫ v none) hη
    obtain ⟨r⟩ := nonempty_retract_torsor (t ≫ v none) hη hH adj
    refine ⟨_, torsor.proj η (t ≫ v none) ≫ t, fun i => i.rec (strictPullback.snd _ _ _)
      fun i => torsor.proj η (t ≫ v none) ≫ a i, fun i => ?_, fun φ h => hφ φ ?_⟩
    · cases i with
      | none => exact (strictPullback.condition _ _ _).symm.trans (Category.assoc _ _ _).symm
      | some i => exact (Category.assoc _ _ _).trans ((congrArg _ (ha i)).trans
          (Category.assoc _ _ _).symm)
    · rw [colourPullback_comp rfl] at h
      have : IsIso ((colourPullback (torsor.proj η (t ≫ v none))).map ((colourPullback t).map φ)) :=
        h
      exact isIso_of_retract_id r _

end MainEquivalence

end
