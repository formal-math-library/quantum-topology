/-
The SLn quantum trace at q = 1 is, up to sign, the trace of a local system.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.LimitValues
import Canon.Lemmas.QuantumTrace.SLn.Representation
import Canon.Lemmas.QuantumTrace.SLn.Representation.BaseChange
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem
import Canon.QuantumTrace.SLn.DoublePointSign

/-!
# The classical limit of the `SLₙ` quantum trace and local systems

For every choice of nonzero numbers at the small vertices of a triangulated surface there is an
`SLₙ` local system that lifts the framed `PGLₙ` local system with the `n`-th powers as its
coordinates.  At `q = 1` the quantum trace of a vertically framed knot is the trace of its monodromy
along the projection, up to a sign that does not depend on the numbers.

## Main results

* `FockGoncharov.LiftsCoordinates.exists_gauge`: local systems of the snake matrices lift the
  coordinates after a change of trivialisation.
* `Skein.SnakePaths.exists_isSnakeSystem_family`: local systems for all numbers at once, with common
  signs.
* `Skein.slnQuantumTrace_eq_trace`: the quantum trace at `1`.
-/

open CategoryTheory Surface
open FockGoncharov (classTransport transport trace_transport_inv_eq)
open scoped Manifold ContDiff MatrixGroups

universe u v t w

noncomputable section

namespace FockGoncharov

open Skein.SnakePaths

/-- **A local system of the snake matrices lifts the coordinates** after a change of
trivialisation, if one of them does. -/
theorem LiftsCoordinates.exists_gauge {S : Type u} [TopologicalSpace S] {F E : Type*} {K : Type w}
    [Field K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) {lam : Surface.IdealTriangulation S F E}
    (hmate : ∀ q, ∃ r, lam.IsMate q r) {z : lam.smallVertices m → Kˣ}
    {R R' : FundamentalGroupoid S ⥤ SingleObj SL(m, K)} {N N' : F × Fin 3 → SL(m, K)}
    (h' : LiftsCoordinates lam z R') (hN' : IsSnakeSystem z R' N') (hN : IsSnakeSystem z R N) :
    ∃ (Q : FundamentalGroupoid S ⥤ SingleObj SL(m, K)) (κ : S → SL(m, K)),
      LiftsCoordinates lam z Q ∧ ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
        classTransport Q φ = κ b * classTransport R φ * (κ a)⁻¹ := by
  let p : SL(m, K) →* PGL(m, K) := Matrix.SpecialLinearGroup.toPGL
  have hp : ∀ {a b : SL(m, K)}, (a : SL(m, K) ⧸ signGroup m K) = b → p a = p b := toPGL_eq_of_mk_eq
  have hc : ∀ {q r}, lam.IsMate q r → p ((N' q)⁻¹ * N q) = p ((N' r)⁻¹ * N r) := fun {q r} hq => by
    have e := hp ((hN.uTurn hq).symm.trans (hN'.uTurn hq))
    simp only [map_mul, map_inv] at e ⊢
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, inv_mul_cancel_right]
  obtain ⟨κ₀, hκ₀⟩ := IdealTriangulation.exists_gauge_of_sides (T := lam) (ρ := R ⋙ p.toFunctor)
    (ρ' := R' ⋙ p.toFunctor) (c := fun q => p ((N' q)⁻¹ * N q)) hc fun f a b hab => by
      obtain ⟨left, rfl⟩ : ∃ left, b = exitSide a left := by
        revert a b
        decide
      obtain ⟨q, hq⟩ := hmate (f, exitSide a left)
      have e := hp ((hN.turn hq).symm.trans (hN'.turn hq))
      change p (classTransport R' _) * _ = _ * p (classTransport R _)
      rw [hc hq]
      simp only [map_mul, map_inv] at e ⊢
      generalize p (classTransport R _) = t at e ⊢
      generalize p (classTransport R' _) = t' at e ⊢
      rw [← mul_inv_cancel_right (p (N (f, a))) t⁻¹, ← mul_inv_cancel_right (p (N (f, a)) * t⁻¹)
        (p (N q))⁻¹, e]
      group
  choose κ hκ using fun a => toPGL_surjective (K := K) hm (κ₀ a)
  obtain ⟨M, _, _, _, P, e, z', σ, X, L, hz, hx, hL, hR⟩ := h'
  let i : ∀ a : FundamentalGroupoid S, R.obj a ≅ R.obj a := fun a =>
    ⟨κ a.as, (κ a.as)⁻¹, inv_mul_cancel (κ a.as), mul_inv_cancel (κ a.as)⟩
  have hQ : ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
      classTransport (R.copyObj _ i) φ = κ b * classTransport R φ * (κ a)⁻¹ := fun _ => rfl
  refine ⟨R.copyObj _ i, κ, ⟨M, _, ‹_›, ‹_›, P, e, z', σ, X, L, hz, hx, hL, fun {a b} q => ?_⟩, hQ⟩
  rw [← hR q]
  refine Eq.trans ?_ (hκ₀ (.mk q)).symm
  rw [← hκ, ← hκ]
  refine (congrArg p (hQ (.mk q))).trans ?_
  rw [map_mul, map_mul, map_inv]
  rfl

end FockGoncharov

namespace Skein.SnakePaths

/-- **Local systems for all numbers at once.**  There are local systems `ρ x`, one for each choice
of nonzero numbers `x` at the small vertices, that are given by the snake matrices in `x` and whose
traces along closed curves homotopic to a tight one agree with those of the products of snake
matrices up to a sign that does not depend on `x`. -/
theorem exists_isSnakeSystem_family {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (n : ℕ) (K : Type*) [Field K] :
    ∃ ρ : (lam.smallVertices n → Kˣ) → FundamentalGroupoid S ⥤ SingleObj SL(n, K),
      (∀ x, ∃ N, IsSnakeSystem x (ρ x) N) ∧
      ∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)), lam.IsTightLoop β l →
        ∃ ε : ℤˣ, (Odd n → ε = 1) ∧ ∀ (x : lam.smallVertices n → Kˣ)
          (α : C(AddCircle (1 : ℝ), S)) (s : S) (p : Path s s), α.Homotopic β →
          (∀ t : unitInterval, α (t : ℝ) = p t) →
            (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace =
              ((ε : ℤ) : K) * (transport (ρ x) p)⁻¹.1.trace := by
  let A := (lam.smallVertices n → Kˣ) → K
  let ev : (lam.smallVertices n → Kˣ) → A →+* K := Pi.evalRingHom fun _ => K
  let X : lam.smallVertices n → Aˣ := fun v =>
    ⟨fun x => x v, fun x => ((x v)⁻¹ : Kˣ), funext fun x => (x v).mul_inv,
      funext fun x => (x v).inv_mul⟩
  have hX : ∀ x, (fun v => Units.map (ev x : A →* K) (X v)) = x := fun x =>
    funext fun v => Units.ext rfl
  obtain ⟨R, N, hN⟩ := exists_isSnakeSystem X
  refine ⟨fun x => R ⋙ (Matrix.SpecialLinearGroup.map (n := Fin n) (ev x)).toFunctor,
    fun x => ⟨_, hX x ▸ hN.map (ev x)⟩, fun β l hl => ?_⟩
  let q : Path (β 0) (β 0) :=
    { toFun := fun t => β ((t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := β.continuous.comp
        ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
      source' := by simp
      target' := congrArg β (AddCircle.coe_period 1) }
  obtain ⟨g, ε, hε, h⟩ := hN.exists_monodromy_eq (.refl β) hl q fun _ => rfl
  refine ⟨ε, hε, fun x α s p hαβ hp => ?_⟩
  have h1 := congrArg Matrix.trace h
  rw [Matrix.trace_smul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, smul_eq_mul] at h1
  have h2 := congrArg (ev x) h1
  rw [map_mul, map_intCast, AddMonoidHom.map_trace, AddMonoidHom.map_trace] at h2
  have h3 := lam.monodromy_map (ev x) X (l.map fun s => (s.1, s.2.1, some s.2.2, 0))
  rw [hX] at h3
  rw [← h3, trace_transport_inv_eq _ hαβ hp (q := q) fun _ => rfl]
  exact h2.trans (congrArg (fun g : SL(n, K) => ((ε : ℤ) : K) * g.1.trace)
    (map_inv (Matrix.SpecialLinearGroup.map (n := Fin n) (ev x)) (transport R q)))

end Skein.SnakePaths

namespace Skein

open SnakePaths

/-- **The classical limit of the `SLₙ` quantum trace is the trace of a local system.**  Let `Tr` be
an `SLₙ` quantum trace at `q = 1` and `lam` an ideal triangulation of a punctured bordered surface.
There are `SLₙ` local systems `ρ x`, one for each choice of nonzero numbers `x` at the small
vertices, and signs `ε α`, one for each closed curve `α` and independent of `x`, such that

* `ρ x` is given by the snake matrices in `x` and lifts, on a surface without boundary, the framed
  `PGLₙ` local system with the coordinates `x ^ n`;
* every vertically framed knot over a generically immersed closed curve `α` has at `x` the value
  `ε α` times the trace of the monodromy of `ρ x` along `α`, the inverse of the transport, as
  transports compose from right to left;
* `ε α` is `1` for odd `n` and `(-1) ^ (n - 1)` for contractible simple curves, and for homotopic
  curves it differs by `(-1) ^ (n - 1)` for each double point. -/
theorem slnQuantumTrace_eq_trace {n : ℕ} (hn : 2 ≤ n)
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n)}
    (hTr : IsSLnQuantumTrace n 1 Tr) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    {F : Type v} {E : Type t} [Fintype F] {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (ρ : (lam.smallVertices n → ℂˣ) → FundamentalGroupoid S ⥤ SingleObj SL(n, ℂ))
      (ε : C(AddCircle (1 : ℝ), S) → ℤˣ),
      (∀ x, (∃ N, IsSnakeSystem x (ρ x) N) ∧
        ((𝓡∂ 2).boundary S = ∅ → FockGoncharov.LiftsCoordinates lam x (ρ x))) ∧
      (∀ (α : C(AddCircle (1 : ℝ), S)) (W : FramedWeb (𝓡∂ 2) S n) (x : lam.smallVertices n → ℂˣ)
        (s : S) (p : Path s s), Surface.IsGenericLoop (𝓡∂ 2) α → W.IsVerticalKnot α →
        (∀ t : unitInterval, α (t : ℝ) = p t) →
          FockGoncharovTorus.eval x
              (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
            ((ε α : ℤ) : ℂ) * (transport (ρ x) p)⁻¹.1.trace) ∧
      (Odd n → ∀ α, ε α = 1) ∧
      (∀ α : C(AddCircle (1 : ℝ), S), α.Nullhomotopic → Function.Injective α →
        ε α = (-1) ^ (n - 1)) ∧
      ∀ α β : C(AddCircle (1 : ℝ), S), α.Homotopic β →
        ε α * Surface.doublePointSign n α = ε β * Surface.doublePointSign n β := by
  obtain ⟨ρ₀, hρ₀, hsign⟩ := exists_isSnakeSystem_family lam n ℂ
  have hρ : ∀ x, ∃ (Q : FundamentalGroupoid S ⥤ SingleObj SL(n, ℂ)) (κ : S → SL(n, ℂ)),
      ((∃ N, IsSnakeSystem x Q N) ∧
        ((𝓡∂ 2).boundary S = ∅ → FockGoncharov.LiftsCoordinates lam x Q)) ∧
      ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
        classTransport Q φ = κ b * classTransport (ρ₀ x) φ * (κ a)⁻¹ := fun x => by
    obtain ⟨N, hN⟩ := hρ₀ x
    by_cases hb : (𝓡∂ 2).boundary S = ∅
    · obtain ⟨R, N', hR, hN'⟩ := FockGoncharov.exists_liftsCoordinates (lam := lam) hS hb
        (by omega : 0 < n) x
      obtain ⟨Q, κ, hQ, hκ⟩ := hR.exists_gauge (by omega)
        (lam.exists_isMate_of_boundary_eq_empty hb) hN' hN
      exact ⟨Q, κ, ⟨⟨_, hN.gauge hκ⟩, fun _ => hQ⟩, hκ⟩
    · exact ⟨ρ₀ x, 1, ⟨⟨N, hN⟩, fun e => absurd e hb⟩, fun φ => by simp⟩
  choose ρ κ hρ hκ using hρ
  have htr : ∀ (x : lam.smallVertices n → ℂˣ) {a : S} (p : Path a a),
      (transport (ρ x) p)⁻¹.1.trace = (transport (ρ₀ x) p)⁻¹.1.trace := fun x a p => by
    have h1 : transport (ρ x) p = κ x a * transport (ρ₀ x) p * (κ x a)⁻¹ := hκ x (.mk p)
    rw [h1, mul_inv_rev, mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc, inv_mul_cancel,
      mul_one]
  have key := fun {β : C(AddCircle (1 : ℝ), S)} hβ => classicalLimit_of_splitting (by omega)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.existsUnique_isSLnSplittingHom hn ((1 : ℂˣ) ^ n))
    Tr hTr o lam h (α := β) hβ
  -- the sign of a homotopy class
  let P : Prop → (C(AddCircle (1 : ℝ), S) → Prop) → ℤˣ → Prop := fun c H δ =>
    (Odd n → δ = 1) ∧ (c → δ = (-1) ^ (n - 1)) ∧
    ∀ (β : C(AddCircle (1 : ℝ), S)) (W : FramedWeb (𝓡∂ 2) S n) (x : lam.smallVertices n → ℂˣ)
      (s : S) (p : Path s s), H β → Surface.IsGenericLoop (𝓡∂ 2) β →
      W.IsVerticalKnot β → (∀ t : unitInterval, β (t : ℝ) = p t) →
        FockGoncharovTorus.eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
          ((δ * Surface.doublePointSign n β : ℤˣ) : ℤ) * (transport (ρ x) p)⁻¹.1.trace
  have hodd : Odd n → ∀ k : ℕ, ((-1 : ℤˣ)) ^ ((n - 1) * k) = 1 := fun ho k => by
    rw [pow_mul, (Nat.Odd.sub_odd ho odd_one).neg_one_pow, one_pow]
  have hP : ∀ α : C(AddCircle (1 : ℝ), S), ∃ δ, P α.Nullhomotopic α.Homotopic δ := fun α => by
    by_cases h0 : α.Nullhomotopic
    · refine ⟨(-1) ^ (n - 1), fun ho => by simpa using hodd ho 1, fun _ => rfl,
        fun β W x s p hαβ hβ hW hp => ?_⟩
      obtain ⟨y, hy⟩ := h0
      have hy' := hαβ.symm.trans hy
      rw [((key hβ).2 W x hW).2 ⟨y, hy'⟩, trace_transport_inv_eq (ρ x) hy' hp
        (q := Path.refl y) fun _ => rfl, show transport (ρ x) (Path.refl y) = 1 from (ρ x).map_id _,
        inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
        Surface.doublePointSign, Surface.doublePoints]
      push_cast
      ring
    · by_cases hex : ∃ β, α.Homotopic β ∧ Surface.IsGenericLoop (𝓡∂ 2) β
      · obtain ⟨β₀, hαβ₀, hβ₀⟩ := hex
        obtain ⟨β₁, hβ₀₁, hβ₁, l, hl⟩ := (key hβ₀).1.resolve_left fun ⟨y, hy⟩ =>
          h0 ⟨y, hαβ₀.trans hy⟩
        obtain ⟨ε, hε, hl'⟩ := hsign β₁ l hl
        refine ⟨ε * Surface.doublePointSign n β₁, fun ho => ?_, fun e => absurd e h0,
          fun β W x s p hαβ hβ hW hp => ?_⟩
        · rw [hε ho, one_mul]
          exact hodd ho _
        · have hβ₁' := hαβ.symm.trans (hαβ₀.trans hβ₀₁)
          rw [((key hβ).2 W x hW).1 β₁ l hβ₁' hβ₁ hl, hl' x β s p hβ₁' hp, htr,
            Surface.doublePointSign, Surface.doublePointSign, Surface.doublePoints,
            Surface.doublePoints]
          push_cast
          ring
      · exact ⟨1, fun _ => rfl, fun e => absurd e h0,
          fun β _ _ _ _ hαβ hβ => absurd ⟨β, hαβ, hβ⟩ hex⟩
  refine ⟨ρ, fun α => Classical.epsilon (P α.Nullhomotopic α.Homotopic) *
    Surface.doublePointSign n α, hρ, fun α W x s p hα hW hp =>
      (Classical.epsilon_spec (hP α)).2.2 α W x s p (.refl α) hα hW hp,
    fun ho α => ?_, fun α h0 hα => ?_, fun α β hαβ => ?_⟩
  · simp only [(Classical.epsilon_spec (hP α)).1 ho, one_mul]
    exact hodd ho _
  · have h1 : Surface.doublePoints α = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hne, ha, hb⟩ => hne (hα (ha.trans hb.symm))
    simp [(Classical.epsilon_spec (hP α)).2.1 h0, Surface.doublePointSign, h1]
  · have h1 : α.Nullhomotopic = β.Nullhomotopic := propext
      ⟨fun ⟨y, hy⟩ => ⟨y, hαβ.symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, hαβ.trans hy⟩⟩
    have h2 : α.Homotopic = β.Homotopic := funext fun _ => propext ⟨hαβ.symm.trans, hαβ.trans⟩
    simp only [mul_assoc, Int.units_mul_self, mul_one, h1, h2]

end Skein
