/-
Balanced quantum traces of the two skein algebras of a marked surface.
-/
import Canon.Bridge.Proofs.Export.Skein.BalancedTrace
import Canon.Export.Skein.ShiftedEdgeExponent

/-!
# Balanced quantum traces of links and of marked tangles

A marked surface has two skein algebras, one of links given by curves and one of marked tangles
given by bands, and a triangulation has two Chekhov–Fock algebras.  Both pairs are isomorphic, the
classes of an edge correspond, and so do its monomials.  So an algebra map between the algebras of
the first kind is injective, has balanced values or sends an edge to a multiple of its monomial
exactly when the corresponding map between those of the second kind does.

## Main results

* `Links5.exists_chekhovFockEquiv`: the Chekhov–Fock algebras.
* `Links5.exists_mullerEquiv`: the skein algebras.
* `Links5.exists_balancedTrace_iff`: the quantum traces.
* `Links5.hasBalancedTrace_iff`: the two properties of a triangulation to have such a trace.
-/

noncomputable section

open MulOpposite Skein.MullerSkein Canon.MarkedSurface
open scoped Manifold ContDiff

namespace Links5

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The opposite of the Chekhov–Fock algebra of gluing data at `v⁻¹` is the Chekhov–Fock algebra of
the labelling at `v`; monomials and balanced elements correspond. -/
theorem exists_chekhovFockEquiv {E F E' F' : Type*} [Fintype E] [Fintype F] [Fintype F']
    (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'} (eE : E ≃ E') (eF : F ≃ F')
    (h : ∀ f k, eE (G.side f k) = side (eF f) k) :
    ∃ θ : (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ ≃ₐ[R] Skein.ChekhovFock R v side,
      (∀ a, θ (op (Canon.BasedQuantumTorus.monomial v⁻¹ _ a)) =
        Skein.ChekhovFock.monomial v side (a ∘ eE.symm)) ∧
      ∀ x, unop x ∈ G.balancedAlgebra v⁻¹ ↔ θ x ∈ Skein.ChekhovFock.balanced v side := by
  obtain ⟨θ, hθ, hm⟩ := Export.exists_chekhovFockHom (R := R) G eE eF h v
  have hspan : ∀ (A : Set (E → ℤ)) (B : Set (E' → ℤ)), (∀ a, a ∈ A ↔ a ∘ eE.symm ∈ B) →
      (Submodule.span R (Canon.BasedQuantumTorus.monomial v⁻¹ G.skewAdjacency '' A)).map
        (θ.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) =
      Submodule.span R (Skein.QuantumTorus.e v (Surface.edgeForm side) '' B) := fun A B hAB => by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, (hAB a).1 ha, (Skein.ChekhovFock.monomial_eq_e ..).symm.trans (hm a).symm⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : (b ∘ eE) ∘ eE.symm = b := funext fun i => by simp
      refine ⟨_, ⟨b ∘ eE, (hAB _).2 (by rwa [hb']), rfl⟩, ?_⟩
      refine (hm _).trans ?_
      rw [hb', Skein.ChekhovFock.monomial_eq_e]
  have hsurj : Function.Surjective θ := fun y => by
    have hy : y ∈ Submodule.span R (Skein.QuantumTorus.e v (Surface.edgeForm side) ''
        Set.univ) := by
      rw [Set.image_univ, ← show _ = Skein.QuantumTorus.e v (Surface.edgeForm side) from
        funext fun a => Skein.QuantumTorus.basis_apply a, Module.Basis.span_eq]
      trivial
    rw [← hspan Set.univ Set.univ fun _ => by simp] at hy
    obtain ⟨x, -, rfl⟩ := hy
    exact ⟨op x, rfl⟩
  refine ⟨AlgEquiv.ofBijective θ ⟨hθ, hsurj⟩, hm, fun x => ?_⟩
  have hbal := hspan {k | G.IsBalanced k} (Surface.balancedExponents side) fun a => by
    refine ⟨fun ha f => ?_, fun ha f => ?_⟩
    · obtain ⟨g, rfl⟩ := eF.surjective f
      simpa only [Function.comp_apply, ← h, eE.symm_apply_apply] using ha g
    · simpa only [Function.comp_apply, ← h, eE.symm_apply_apply] using ha (eF f)
  change _ ↔ θ x ∈ Submodule.span R _
  rw [show (Skein.QuantumTorus.e v (Surface.edgeForm side) ''
    ((Surface.balancedExponents side).toAddSubmonoid : Set (E' → ℤ))) =
      Skein.QuantumTorus.e v (Surface.edgeForm side) '' (Surface.balancedExponents side) from rfl,
    ← hbal]
  constructor
  · exact fun hx => ⟨unop x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    obtain rfl : y = unop x := congrArg unop (hθ hyx)
    exact hy

variable {M : Canon.MarkedSurface} (hM : M.BoundaryMarked) {F E : Type*}
  {Δ : Surface.IdealTriangulation M.punctured F E}
  (hΔ : IsTriangulation (Manifold.Orientation.ofOther M.orientation) Δ)
  {T : Canon.IdealTriangulation M} (eE : Fin T.numEdges ≃ E) (eF : Fin T.numFaces ≃ F)
  (hside : ∀ f k, eE (T.side f k) = Δ.side (eF f) k) (hface : ∀ f, T.face f = Δ.markedFace (eF f))
include hM hΔ hside hface

/-- The skein algebra of links is that of marked tangles; the classes of an edge are the classes of
the links on this edge. -/
theorem exists_mullerEquiv :
    ∃ ψ : MullerAlgebra M R v ≃ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
        (M.punctured : Set M.carrier)ᶜ R (v ^ 2),
      ∀ i x, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (eE i) x ↔
        ∃ L, T.IsEdgeLink i L ∧ ψ (MullerAlgebra.mk R v L) = x := by
  obtain ⟨ψ, hψ, hval⟩ := T.exists_bijective_algHom_liftValue hM v
  obtain ⟨o', ho', hs⟩ := hΔ.2.2.2.1
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  have hmap : Function.Bijective (map hid R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) (v ^ 2)),
      Function.LeftInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) (v ^ 2))⟩
  have hlink : ∀ i x, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (eE i) x →
      ∃ L, T.IsEdgeLink i L ∧ map hid R (v ^ 2) (ψ (MullerAlgebra.mk R v L)) = x := fun i x hx => by
    obtain ⟨L, hL, rfl⟩ := Δ.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
      (hasLiftExchange hM v) hid (fun _ => rfl) hx
    exact ⟨L, hL, congrArg _ (hval L)⟩
  refine ⟨AlgEquiv.ofBijective ((map hid R (v ^ 2)).comp ψ) (hmap.comp hψ),
    fun i x => ⟨hlink i x, ?_⟩⟩
  rintro ⟨L, hL, rfl⟩
  obtain ⟨x, hx⟩ := Δ.exists_isEdgeClass v hΔ (eE i)
  obtain ⟨L', hL', rfl⟩ := hlink i x hx
  rwa [hL'.mk_eq_mk hL hM v] at hx

/-- **Balanced quantum traces** of the algebra of links and of the algebra of marked tangles
correspond: under the isomorphisms of the skein algebras and of the Chekhov–Fock algebras a map is
injective, has balanced values, and sends an edge to a given multiple of its monomial in one form
exactly when it does in the other. -/
theorem exists_balancedTrace_iff [Fintype F] :
    ∃ (ψ : MullerAlgebra M R v ≃ₐ[R] Skein.MullerSkein
          (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ R (v ^ 2))
      (θ : (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ ≃ₐ[R] Skein.ChekhovFock R v Δ.side),
      ∀ (μ : MullerAlgebra M R v →ₐ[R] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
        (μ' : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
          (M.punctured : Set M.carrier)ᶜ R (v ^ 2) →ₐ[R] Skein.ChekhovFock R v Δ.side),
        (∀ x, μ' (ψ x) = θ (μ x)) →
        (Function.Injective μ ↔ Function.Injective μ') ∧
        ((∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ↔
          ∀ x, μ' x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
        ∀ i (c : R),
          (∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk R v L) = op (c •
            Canon.BasedQuantumTorus.monomial v⁻¹ T.gluing.skewAdjacency
              (T.gluing.edgeVector i))) ↔
          ∀ x, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ (eE i) x →
            μ' x = c • Skein.ChekhovFock.monomial v Δ.side
              (Export.shiftedEdgeExponent Δ (eE i)) := by
  obtain ⟨ψ, hψ⟩ := exists_mullerEquiv v hM hΔ eE eF hside hface (R := R)
  obtain ⟨θ, hm, hbal⟩ := exists_chekhovFockEquiv v T.gluing eE eF hside (R := R)
  refine ⟨ψ, θ, fun μ μ' h => ⟨?_, ?_, fun i c => ?_⟩⟩
  · have h' : μ' ∘ ψ = θ ∘ μ := funext h
    rw [← θ.injective.of_comp_iff μ, ← h', Function.Injective.of_comp_iff' _ ψ.bijective]
  · simp only [hbal, ← h]
    exact (ψ.surjective.forall (p := fun y => μ' y ∈ Skein.ChekhovFock.balanced v Δ.side)).symm
  · have hedge : Skein.ChekhovFock.monomial v Δ.side (Export.shiftedEdgeExponent Δ (eE i)) =
        θ (op (Canon.BasedQuantumTorus.monomial v⁻¹ T.gluing.skewAdjacency
          (T.gluing.edgeVector i))) := by
      rw [hm, Export.edgeVector_comp_symm T.gluing eE eF hside]
      rfl
    simp only [hψ, hedge, ← map_smul, ← op_smul]
    constructor
    · rintro hL _ ⟨L, hi, rfl⟩
      rw [h, hL L hi]
    · exact fun hx L hi => θ.injective ((h _).symm.trans (hx _ ⟨L, hi, rfl⟩))

/-- A triangulation has a balanced quantum trace of the algebra of links that sends each edge to a
unit multiple of its monomial, as `Canon.MarkedSurface.HasBalancedTraces` asks of all
triangulations, exactly when it has one of the algebra of marked tangles.  In the theorem on marked
tangles, `Export.exists_balanced_quantumTrace`, these units are one. -/
theorem hasBalancedTrace_iff [Fintype F] :
    (∃ μ : MullerAlgebra M R v →ₐ[R] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
      Function.Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
      ∀ i, ∃ c : Rˣ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk R v L) = op ((c : R) •
        Canon.BasedQuantumTorus.monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) ↔
    ∃ μ' : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
        (M.punctured : Set M.carrier)ᶜ R (v ^ 2) →ₐ[R] Skein.ChekhovFock R v Δ.side,
      Function.Injective μ' ∧ (∀ x, μ' x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      ∀ e, ∃ c : Rˣ, ∀ x, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v Δ e x →
        μ' x = (c : R) • Skein.ChekhovFock.monomial v Δ.side (Export.shiftedEdgeExponent Δ e) := by
  obtain ⟨ψ, θ, h⟩ := exists_balancedTrace_iff v hM hΔ eE eF hside hface (R := R)
  constructor
  · rintro ⟨μ, hi, hb, he⟩
    obtain ⟨h1, h2, h3⟩ := h μ ((θ.toAlgHom.comp μ).comp ψ.symm.toAlgHom) fun x =>
      congrArg (θ ∘ μ) (ψ.symm_apply_apply x)
    refine ⟨_, h1.1 hi, h2.1 hb, fun e => ?_⟩
    obtain ⟨i, rfl⟩ := eE.surjective e
    obtain ⟨c, hc⟩ := he i
    exact ⟨c, (h3 i c).1 hc⟩
  · rintro ⟨μ', hi, hb, he⟩
    obtain ⟨h1, h2, h3⟩ := h ((θ.symm.toAlgHom.comp μ').comp ψ.toAlgHom) μ' fun x =>
      (θ.apply_symm_apply _).symm
    refine ⟨_, h1.2 hi, h2.2 hb, fun i => ?_⟩
    obtain ⟨c, hc⟩ := he (eE i)
    exact ⟨c, (h3 i c).2 hc⟩

end Links5
