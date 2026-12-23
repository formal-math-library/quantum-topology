import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Centre
import Canon.Lemmas.QuantumTorus.FlipRelations
import Canon.Lemmas.Surface.PuncturedTriangulationCount
import Canon.QuantumTeichmuller.CuspElements
import Canon.QuantumTeichmuller.Representation

/-!
# The Chekhov–Fock algebra of a punctured surface and of the lifted triangulation

An ideal triangulation `T₀` of a closed surface punctured at `p` points lifts to a triangulation
`T` on the Farey set.  The library attaches a Chekhov–Fock algebra to each, with an element `H` of
the surface and an element `P` for every puncture.  These agree.

## Main results

* `FareySet.IdealTriangulation.IsPatternUnder.exists_equiv_chekhovFock`: the algebras are
  isomorphic, with the generators and the elements `H` and `P` in correspondence.
-/

open Surface Skein

noncomputable section

namespace FareySet.IdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {g₀ p₀ n : ℕ} {v : Fin p₀ → Sbar}
  {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → ((Set.range v)ᶜ : Set Sbar)}
  {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {T₀ : PuncturedIdealTriangulation Sbar (Set.range v) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- The number of ends of an edge at the puncture under a cusp is the number of its ends at that
point of the closed surface. -/
theorem IsPatternUnder.cuspEndCount_eq (h : T.IsPatternUnder T₀.toIdealTriangulation π)
    (hS : IsOfType Sbar g₀ 0 0) (hv : Function.Injective v) {a x y : C}
    (hc : IsCorner T.label a x y) (i : ι) :
    T.cuspEndCount a i = T₀.endCount (T₀.cornerPoint (π (a, x, y)).1 (π (a, x, y)).2) i := by
  classical
  obtain ⟨e, he⟩ := T₀.exists_equiv_vertices hS hv
  obtain ⟨vtx, hvtx, -, hiff⟩ := h.exists_vertexMap
  obtain ⟨f, k, hi⟩ := T₀.side_surjective i
  obtain ⟨b, x', y', hb, hπ⟩ := h.surjective (f, k)
  have hl := h.label_eq b x' y' hb
  rw [hπ] at hl
  have key : ∀ (c x₁ y₁ : C) (f' : Fin n) (k' : Fin 3), IsCorner T.label c x₁ y₁ →
      π (c, x₁, y₁) = (f', k') → (c ∈ MulAction.orbit G a ↔
        T₀.cornerPoint f' k' = T₀.cornerPoint (π (a, x, y)).1 (π (a, x, y)).2) := by
    intro c x₁ y₁ f' k' hc' hc''
    rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_iff, ← hiff c a, hvtx c x₁ y₁ hc',
      hvtx a x y hc, hc'']
    simp only [PuncturedIdealTriangulation.cornerPoint, ← he, hv.eq_iff, e.injective.eq_iff]
    rfl
  have h1 := key b x' y' f k hb hπ
  have h2 := key x' y' b f (k + 1) hb.rotate (by rw [h.map_rotate b x' y' hb, hπ])
  rw [T.cuspEndCount_eq a (hl.trans (congrArg some hi)), T₀.endCount_eq _ hi]
  simp only [h1, h2]

/-- **The two Chekhov–Fock algebras agree.** -/
theorem IsPatternUnder.exists_equiv_chekhovFock [Fintype ι] [DecidableEq ι]
    (h : T.IsPatternUnder T₀.toIdealTriangulation π)
    (hS : IsOfType Sbar g₀ 0 0) (hv : Function.Injective v) {R : Type*} [CommRing R] (q : Rˣ) :
    ∃ φ : T.InnerChekhovFock R q ≃ₐ[R] Skein.ChekhovFock R q T₀.side,
      (∀ i, φ (InnerChekhovFock.gen q T i (h.isInnerEdge i)) = Skein.ChekhovFock.gen q T₀.side i) ∧
      φ (surfaceElement q T) = T₀.totalElement q ∧
      ∀ a x y, IsCorner T.label a x y → φ (cuspElement q T a) =
        T₀.punctureElement q (T₀.cornerPoint (π (a, x, y)).1 (π (a, x, y)).2) := by
  let N : ({i // T.IsInnerEdge i} → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun a i => a ⟨i, h.isInnerEdge i⟩
      invFun := fun a i => a i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hN : ∀ a b, Surface.edgeForm T₀.side (N a) (N b) = T.edgeFormInner a b := fun a b => by
    have e : ∀ c, T.innerExtend c = N c := fun c => funext fun i => T.innerExtend_apply c i _
    rw [edgeFormInner_apply, h.edgeForm_eq, e, e]
    rfl
  refine ⟨QuantumTorus.FractionField.mapEquiv N hN, fun i => ?_, ?_, fun a x y hc => ?_⟩
  · rw [InnerChekhovFock.gen, QuantumTorus.FractionField.mapEquiv_e]
    refine congrArg (QuantumTorus.e _ _) (funext fun j => ?_)
    simp [N, Pi.single_apply]
  · rw [surfaceElement, QuantumTorus.FractionField.mapEquiv_e,
      PuncturedIdealTriangulation.totalElement, ChekhovFock.monomial_eq_e]
    rfl
  · rw [cuspElement, QuantumTorus.FractionField.mapEquiv_e,
      PuncturedIdealTriangulation.punctureElement, ChekhovFock.monomial_eq_e]
    refine congrArg _ (funext fun i => ?_)
    exact congrArg Nat.cast (h.cuspEndCount_eq hS hv hc i)

end FareySet.IdealTriangulation
