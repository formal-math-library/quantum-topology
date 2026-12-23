/-
The SL3 quantum trace at 1 is the trace of the representation with given root coordinates.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeUnique
import Canon.Lemmas.QuantumTrace.SLn.Representation.Coordinates
import Canon.Lemmas.QuantumTrace.SLn.Representation.FramedLift
import Canon.Lemmas.QuantumTrace.SLn.Representation.SnakeTransfer
import Canon.QuantumTrace.SLn.Trace
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Topology.Homotopy.Contractible

/-!
# The quantum trace and the representations of the fundamental group

Nonzero numbers at the small vertices of a triangulated surface are the Fock–Goncharov coordinates
of a framed `PGLₘ` local system, and roots of these numbers determine an `SLₘ` local system that
lifts it.  For odd `m` its monodromy, a representation of the fundamental group, is well defined up
to conjugation, and its traces are those of the products of snake matrices along tight curves.  So
at `ω = 1` the `SL₃` quantum trace of a knot is the trace of this representation at the projection
of the knot.

## Main definitions and results

* `FockGoncharov.LiftsCoordinates`, `FockGoncharov.HasRootCoordinates`: the local system and the
  representation with given roots of the coordinates.
* `FockGoncharov.exists_liftsCoordinates`, `FockGoncharov.exists_hasRootCoordinates`: they exist.
* `FockGoncharov.HasRootCoordinates.exists_conj`, `FockGoncharov.HasRootCoordinates.trace_eq`: the
  representation is unique up to conjugation, and its traces.
* `Skein.slThreeQuantumTrace_eq_trace`: the quantum trace at `1`.
-/

open CategoryTheory
open scoped Manifold ContDiff MatrixGroups

universe u v t w

noncomputable section

namespace FockGoncharov

open Skein.SnakePaths

section Surface

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {K : Type w} [Field K] {m : ℕ}

/-- The `SLₘ` local system `R` on the punctured surface `S` **lifts the coordinates `z ^ m`**: it
lifts a framed `PGLₘ` local system whose Fock–Goncharov coordinates, read clockwise, are the `m`-th
powers of the numbers `z` at the small vertices.  Here `S` is identified with a compact surface `M`
without finitely many points `P`. -/
def LiftsCoordinates (lam : Surface.IdealTriangulation S F E) (z : lam.smallVertices m → Kˣ)
    (R : FundamentalGroupoid S ⥤ SingleObj SL(m, K)) : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M) (P : Finset M)
    (e : S ≃ₜ ↥((P : Set M)ᶜ)) (z' : (lam.congr e).smallVertices m → Kˣ) (σ : E → F × Fin 3)
    (X : ChartIndex F E m → K) (L : FramedLocalSystem K m P),
    (∀ f b, z' ((lam.congr e).smallVertex f b) = z (lam.smallVertex f b)) ∧
    IsInverseRoot (lam.congr e) σ X z' ∧ HasCoordinates (lam.congr e) σ L X ∧
    ∀ {a b : S} (p : Path a b), Matrix.SpecialLinearGroup.toPGL (transport R p) =
      transport L.localSystem (p.map e.continuous)

/-- The representation `ρ` of the fundamental group at `s` in `SLₘ` **has the root coordinates
`z`**: it is the monodromy of a local system that lifts the coordinates `z ^ m` and is given by the
snake matrices in `z`.  The product in the fundamental group runs through the left loop first, but
transports compose from right to left, so the monodromy is the inverse of the transport. -/
def HasRootCoordinates (lam : Surface.IdealTriangulation S F E) (z : lam.smallVertices m → Kˣ)
    {s : S} (ρ : FundamentalGroup.Concat S s →* SL(m, K)) : Prop :=
  ∃ (R : FundamentalGroupoid S ⥤ SingleObj SL(m, K)) (N : F × Fin 3 → SL(m, K)),
    LiftsCoordinates lam z R ∧ IsSnakeSystem z R N ∧ ∀ p : Path s s, ρ (.mk p) = (transport R p)⁻¹

variable {lam : Surface.IdealTriangulation S F E} {z : lam.smallVertices m → Kˣ} {s : S}
  {ρ ρ' : FundamentalGroup.Concat S s →* SL(m, K)}

/-- **Every family of root coordinates has a local system** that lifts the coordinates and is given
by the snake matrices. -/
theorem exists_liftsCoordinates [IsAlgClosed K] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    (hb : (𝓡∂ 2).boundary S = ∅) (hm : 0 < m) (z : lam.smallVertices m → Kˣ) :
    ∃ (R : FundamentalGroupoid S ⥤ SingleObj SL(m, K)) (N : F × Fin 3 → SL(m, K)),
      LiftsCoordinates lam z R ∧ IsSnakeSystem z R N := by
  obtain ⟨M, _, _, _, P, ⟨e⟩⟩ := hS.exists_homeomorph
  obtain ⟨z', hz⟩ := lam.exists_smallVertices_congr e z
  obtain ⟨σ, X, L, hL, hx⟩ := exists_hasCoordinates_isInverseRoot (T := lam.congr e) hm
    (lam.exists_isMate_of_boundary_eq_empty hb) z'
  obtain ⟨R, N, hR, hN⟩ := hL.exists_lift hm hx
  exact ⟨FundamentalGroupoid.map (e : C(S, ↥((P : Set M)ᶜ))) ⋙ R, N, ⟨M, _, ‹_›, ‹_›, P, e, z', σ,
    X, L, hz, hx, hL, fun p => hR (.mk (p.map e.continuous))⟩, hN.comap e hz⟩

/-- **Every family of root coordinates has a representation.** -/
theorem exists_hasRootCoordinates [IsAlgClosed K] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    (hb : (𝓡∂ 2).boundary S = ∅) (hm : 0 < m) (z : lam.smallVertices m → Kˣ) (s : S) :
    ∃ ρ : FundamentalGroup.Concat S s →* SL(m, K), HasRootCoordinates lam z ρ := by
  obtain ⟨R, N, h, hN⟩ := exists_liftsCoordinates hS hb hm z
  exact ⟨(PathTransport.ofFunctor R).loopHom s, R, N, h, hN, fun p => rfl⟩

/-- **The representation with given root coordinates is well defined up to conjugation.** -/
theorem HasRootCoordinates.exists_conj (hm : Odd m) (hlam : ∀ q, ∃ r, lam.IsMate q r)
    (h : HasRootCoordinates lam z ρ) (h' : HasRootCoordinates lam z ρ') :
    ∃ g : SL(m, K), ∀ γ, ρ' γ = g * ρ γ * g⁻¹ := by
  obtain ⟨R, N, -, hN, hρ⟩ := h
  obtain ⟨R', N', -, hN', hρ'⟩ := h'
  obtain ⟨κ, hκ⟩ := hN.exists_gauge hm hlam hN'
  refine ⟨κ s, fun γ => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ.unop)
  obtain rfl : FundamentalGroup.Concat.mk p = γ := MulOpposite.unop_injective hp
  have h1 : transport R' p = κ s * transport R p * (κ s)⁻¹ := hκ (.mk p)
  rw [hρ, hρ', h1]
  group

/-- The monodromies of a local system along homotopic closed curves have the same trace. -/
theorem trace_transport_inv_eq {A : Type*} [CommRing A] {n : ℕ}
    (R : FundamentalGroupoid S ⥤ SingleObj SL(n, A)) {α β : C(AddCircle (1 : ℝ), S)}
    (h : α.Homotopic β) {a b : S} {p : Path a a} {q : Path b b}
    (hp : ∀ t : unitInterval, α (t : ℝ) = p t) (hq : ∀ t : unitInterval, β (t : ℝ) = q t) :
    (transport R p)⁻¹.1.trace = (transport R q)⁻¹.1.trace := by
  let τ := PathTransport.ofFunctor R
  have key : ∀ (γ : C(AddCircle (1 : ℝ), S)) {a : S} {p : Path a a},
      (∀ t : unitInterval, γ (t : ℝ) = p t) →
      τ.alongCurve (γ.continuous.comp (AddCircle.continuous_mk' 1)) 0 1 = (transport R p)⁻¹ :=
    fun γ _ p hp => τ.toFun_congr _ p fun t =>
      (congrArg (fun r : ℝ => γ r) (by simp [AffineMap.lineMap_apply])).trans (hp t)
  obtain ⟨c, hc⟩ := isConj_iff.1 (τ.isConj_alongCurve_of_loopHomotopic
    (α.continuous.comp (AddCircle.continuous_mk' 1))
    (β.continuous.comp (AddCircle.continuous_mk' 1)) (AddCircle.loopHomotopic_of_homotopic h))
  rw [← key β hq, ← hc, key α hp, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- **The traces of the representation with given root coordinates**: at a loop `γ` the trace is
that of the product of snake matrices along every tight curve freely homotopic to `γ`, and `m` if
`γ` is contractible. -/
theorem HasRootCoordinates.trace_eq (hm : Odd m) (h : HasRootCoordinates lam z ρ) (p : Path s s)
    {γ : C(AddCircle (1 : ℝ), S)} (hp : ∀ t : unitInterval, γ (t : ℝ) = p t) :
    (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)), γ.Homotopic β →
      lam.IsTightLoop β l →
        (lam.monodromy m z (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace =
          (ρ (.mk p)).1.trace) ∧
    (γ.Nullhomotopic → (ρ (.mk p)).1.trace = m) := by
  obtain ⟨R, N, -, hN, hρ⟩ := h
  have hs : γ 0 = s := by simpa using hp 0
  subst hs
  refine ⟨fun β l hβ hl => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨g, ε, hε, h⟩ := hN.exists_monodromy_eq hβ hl p fun t => (hp t).symm
    rw [h, hε hm, Units.val_one, Int.cast_one, one_smul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, hρ]
    rfl
  · rw [hρ, trace_transport_inv_eq R hy hp (q := Path.refl y) fun _ => rfl,
      show transport R (Path.refl y) = 1 from R.map_id _, inv_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]

end Surface

end FockGoncharov

namespace Skein

/-- **The classical limit of the `SL₃` quantum trace is the trace of a representation of the
fundamental group.**  Let `Tr` be a quantum trace with the classical limit that
`Skein.exists_slThreeQuantumTrace` gives by snake matrices.  For all nonzero numbers `z` at the
small vertices and every point `s` there is a representation `ρ` of the fundamental group at `s` in
`SL₃(ℂ)` with the root coordinates `z`, it is well defined up to conjugation, and every vertically
framed knot over a loop `γ` at `s` has at `ω = 1` and `Z = z` the value `tr ρ(γ)`. -/
theorem slThreeQuantumTrace_eq_trace {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    (hb : (𝓡∂ 2).boundary S = ∅)
    {F : Type v} {E : Type t} [Fintype F] {lam : Surface.IdealTriangulation S F E}
    {Tr : SLnSkeinAlgebra 3 o (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit ^ 3) →ₐ[LaurentPolynomial ℤ]
        QuantumTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
          (lam.exchangeForm 3)}
    (hTr : ∀ (γ : C(AddCircle (1 : ℝ), S)) (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed}),
      W.1.IsVerticalKnot γ →
      (γ.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), γ.Homotopic β ∧
        ∃ l, lam.IsTightLoop β l) ∧
      ∀ (z : lam.smallVertices 3 → ℂˣ)
        (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
        Tr (SLnSkeinAlgebra.mk o _ _ W) =
            k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
        (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
          γ.Homotopic β → lam.IsTightLoop β l →
          k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
              ∏ v, (z v : ℂ) ^ a v) = (lam.monodromy 3 z
                (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace) ∧
        (γ.Nullhomotopic →
          k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
              ∏ v, (z v : ℂ) ^ a v) = 3))
    (z : lam.smallVertices 3 → ℂˣ) (s : S) :
    ∃ ρ : FundamentalGroup.Concat S s →* SL(3, ℂ),
      FockGoncharov.HasRootCoordinates lam z ρ ∧
      (∀ ρ' : FundamentalGroup.Concat S s →* SL(3, ℂ),
        FockGoncharov.HasRootCoordinates lam z ρ' → ∃ g, ∀ γ, ρ' γ = g * ρ γ * g⁻¹) ∧
      ∀ (p : Path s s) (γ : C(AddCircle (1 : ℝ), S))
        (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed})
        (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
        (∀ t : unitInterval, γ (t : ℝ) = p t) → W.1.IsVerticalKnot γ →
        Tr (SLnSkeinAlgebra.mk o _ _ W) =
            k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
        k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
            ∏ v, (z v : ℂ) ^ a v) = (ρ (.mk p)).1.trace := by
  obtain ⟨ρ, hρ⟩ := FockGoncharov.exists_hasRootCoordinates hS hb (by decide) z s
  refine ⟨ρ, hρ, fun ρ' hρ' => hρ.exists_conj (by decide)
    (lam.exists_isMate_of_boundary_eq_empty hb) hρ', fun p γ W k hp hW hk => ?_⟩
  obtain ⟨hcase, hval⟩ := hTr γ W hW
  obtain ⟨h1, h2⟩ := hval z k hk
  obtain ⟨h3, h4⟩ := hρ.trace_eq (by decide) p hp
  rcases hcase with h0 | ⟨β, hβ, l, hl⟩
  · rw [h2 h0, h4 h0]
    simp
  · rw [h1 β l hβ hl, h3 β l hβ hl]

end Skein
