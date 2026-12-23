/-
The local system of the snake matrices of a triangulated surface.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeCrossing
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeGroup
import Canon.Lemmas.QuantumTrace.SLn.Holonomy

/-!
# The local system of the snake matrices

Given roots of the Fock–Goncharov coordinates, there is one `SLₙ` local system on the surface whose
transport through the faces is given by the snake matrices, in frames at the sides: a curve that
enters a face and turns left, right or back has the transport given by the matrices of the crossing
and the turn.  So the product of snake matrices along any route is a transport, for even `n` up to
sign.

## Main definitions and statements

* `Skein.SnakePaths.IsSnakeSystem x ρ N`: the local system `ρ` is given by the snake matrices in the
  frames `N`.
* `Skein.SnakePaths.exists_isSnakeSystem`: it exists.
* `Skein.SnakePaths.IsSnakeSystem.exists_monodromy_eq`: its holonomy along tight curves.
-/

open CategoryTheory Surface
open FockGoncharov (classTransport)
open scoped MatrixGroups

noncomputable section

namespace Skein.SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {A : Type*} [CommRing A] {n : ℕ} {σ : E → F × Fin 3} {x : lam.smallVertices n → Aˣ}
  {ρ : FundamentalGroupoid S ⥤ SingleObj SL(n, A)} {N : F × Fin 3 → SL(n, A)}

/-- The local system `ρ` is **given by the snake matrices** in the frames `N`, one for each side by
which a face can be entered: entering a face through a side and leaving it to the left or to the
right has as its matrix the inverse of the transport between the midpoints of the sides, as
transports compose from right to left, and crossing an edge and turning back is the change between
the two frames of the edge; all this up to sign if `n` is even. -/
structure IsSnakeSystem (x : lam.smallVertices n → Aˣ)
    (ρ : FundamentalGroupoid S ⥤ SingleObj SL(n, A)) (N : F × Fin 3 → SL(n, A)) : Prop where
  /-- A left or right turn. -/
  turn : ∀ {f a left q}, lam.IsMate (f, exitSide a left) q →
    ((crossingSL x (f, a) * turnSL x f a left : SL(n, A)) : SL(n, A) ⧸ signGroup n A) =
      (N (f, a) * (classTransport ρ (lam.segClass f a (exitSide a left)))⁻¹ * (N q)⁻¹ : SL(n, A))
  /-- A U-turn. -/
  uTurn : ∀ {p q}, lam.IsMate p q →
    ((crossingSL x p * uTurnSL : SL(n, A)) : SL(n, A) ⧸ signGroup n A) =
      (N p * (N q)⁻¹ : SL(n, A))

/-- Elements of the edges whose crossings are, up to sign, those of the snake matrices in frames `P`
at the sides. -/
theorem exists_edgeCrossing_eq [Fintype F] (hσ : ∀ e, lam.side (σ e).1 (σ e).2 = e)
    (x : lam.smallVertices n → Aˣ) (P : F × Fin 3 → SL(n, A)) :
    ∃ J : E → SL(n, A), ∀ p q, lam.IsMate p q →
      ((lam.edgeCrossing σ J p : SL(n, A)) : SL(n, A) ⧸ signGroup n A) =
        ((crossingSL x q * P q)⁻¹ * uTurnSL * P p : SL(n, A)) := by
  classical
  let Z : F × Fin 3 → F × Fin 3 → SL(n, A) := fun p q => (crossingSL x q * P q)⁻¹ * uTurnSL * P p
  let J : E → SL(n, A) := fun e => if h : ∃ q, lam.IsMate (σ e) q then Z (σ e) h.choose else 1
  have hJ : ∀ {e q}, lam.IsMate (σ e) q → J e = Z (σ e) q := fun {e q} h => by
    have hex : ∃ q, lam.IsMate (σ e) q := ⟨q, h⟩
    simp only [J, dif_pos hex, hex.choose_spec.unique h]
  refine ⟨J, fun p q h => ?_⟩
  rcases IdealTriangulation.eq_or_eq_of_isMate hσ h with hp | hq
  · rw [IdealTriangulation.edgeCrossing_of_eq hp]
    have h1 : lam.IsMate (σ (lam.side p.1 p.2)) q := hp ▸ h
    rw [hJ h1, ← hp]
  · have hne : p ≠ σ (lam.side p.1 p.2) := fun hp => h.1 (by rw [hp, h.2, ← hq])
    rw [IdealTriangulation.edgeCrossing_of_ne hne, h.2]
    have h1 : lam.IsMate (σ (lam.side q.1 q.2)) p := hq ▸ h.symm
    rw [hJ h1, ← hq]
    let π := QuotientGroup.mk' (signGroup n A)
    have h2 : π (crossingSL x q) * π uTurnSL * π (crossingSL x p) = π uTurnSL :=
      congrArg π (crossingSL_mul_uTurnSL_mul_crossingSL x h.symm)
    have h3 : π uTurnSL * π uTurnSL = 1 := mk_uTurnSL_mul_self
    show π (Z q p)⁻¹ = π (Z p q)
    simp only [Z, map_mul, map_inv]
    generalize π (crossingSL x q) = c at h2 ⊢
    generalize π (crossingSL x p) = d at h2 ⊢
    generalize π uTurnSL = w at h2 h3 ⊢
    have h4 : w⁻¹ * d = c⁻¹ * w := by
      rw [inv_eq_of_mul_eq_one_left h3, eq_inv_mul_iff_mul_eq, ← mul_assoc, h2]
    calc ((d * π (P p))⁻¹ * w * π (P q))⁻¹ = (π (P q))⁻¹ * (w⁻¹ * d) * π (P p) := by group
      _ = (c * π (P q))⁻¹ * w * π (P p) := by rw [h4]; group

/-- **A local system with the crossings of the snake matrices is given by them.** -/
theorem isSnakeSystem_of_gauge {P : F × Fin 3 → SL(n, A)}
    (hP : ∀ f a left, (turnSL x f a left : SL(n, A) ⧸ signGroup n A) =
      (P (f, a) * (P (f, exitSide a left))⁻¹ * uTurnSL : SL(n, A)))
    {J : E → SL(n, A)} (hJ : ∀ p q, lam.IsMate p q →
      ((lam.edgeCrossing σ J p : SL(n, A)) : SL(n, A) ⧸ signGroup n A) =
        ((crossingSL x q * P q)⁻¹ * uTurnSL * P p : SL(n, A)))
    {η : F → idealTriangle → SL(n, A)} (hη : lam.IsGauge (lam.edgeCrossing σ J) η)
    (hρ : ∀ f y z, classTransport ρ (lam.faceClass f y z) = (η f z)⁻¹ * η f y) :
    IsSnakeSystem x ρ fun q => crossingSL x q * P q * η q.1 (triangleMid q.2) := by
  let π := QuotientGroup.mk' (signGroup n A)
  have h3 : π uTurnSL * π uTurnSL = 1 := mk_uTurnSL_mul_self
  have hmid : ∀ {p q : F × Fin 3}, lam.IsMate p q →
      η q.1 (triangleMid q.2) = lam.edgeCrossing σ J p * η p.1 (triangleMid p.2) := fun hq =>
    hη hq (sideAt_add_two _ _) (sideAt_add_two _ _) (lam.sideMid_eq hq.1 hq.2)
  refine ⟨fun {f a left q} hq => ?_, fun {p q} hq => ?_⟩
  · have h1 : π (turnSL x f a left) =
        π (P (f, a)) * (π (P (f, exitSide a left)))⁻¹ * π uTurnSL := hP f a left
    have h2 : π (lam.edgeCrossing σ J (f, exitSide a left)) =
        (π (crossingSL x q) * π (P q))⁻¹ * π uTurnSL * π (P (f, exitSide a left)) := hJ _ _ hq
    have h4 : classTransport ρ (lam.segClass f a (exitSide a left)) =
        (η f (triangleMid (exitSide a left)))⁻¹ * η f (triangleMid a) := hρ _ _ _
    show π (crossingSL x (f, a) * turnSL x f a left) = π _
    simp only [hmid hq, h4, map_mul, map_inv, h1, h2]
    conv_lhs => rw [← inv_eq_of_mul_eq_one_left h3]
    group
  · have h2 : π (lam.edgeCrossing σ J p) =
        (π (crossingSL x q) * π (P q))⁻¹ * π uTurnSL * π (P p) := hJ _ _ hq
    show π (crossingSL x p * uTurnSL) = π _
    simp only [hmid hq, map_mul, map_inv, h2]
    conv_lhs => rw [← inv_eq_of_mul_eq_one_left h3]
    group

/-- **The local system of the snake matrices exists**, for all roots of the coordinates. -/
theorem exists_isSnakeSystem [Fintype F] (x : lam.smallVertices n → Aˣ) :
    ∃ (ρ : FundamentalGroupoid S ⥤ SingleObj SL(n, A)) (N : F × Fin 3 → SL(n, A)),
      IsSnakeSystem x ρ N := by
  choose σ hσ using fun e => (by
    obtain ⟨f, k, h⟩ := lam.side_surjective e
    exact ⟨(f, k), h⟩ : ∃ q : F × Fin 3, lam.side q.1 q.2 = e)
  obtain ⟨P, hP⟩ := exists_turnSL_eq x
  obtain ⟨J, hJ⟩ := exists_edgeCrossing_eq hσ x P
  have hη : lam.IsGauge (lam.edgeCrossing σ J) (lam.edgeGauge σ J 1 fun _ _ => 1) :=
    IdealTriangulation.isGauge_edgeGauge hσ IdealTriangulation.isGauge_one
  exact ⟨_, _, isSnakeSystem_of_gauge hP hJ hη
    (IdealTriangulation.classTransport_gaugeFunctor hη hσ)⟩

/-- **The holonomy of the local system of the snake matrices**: along every closed curve homotopic
to a tight one it is the product of snake matrices over the itinerary, up to conjugation and, for
even `n`, up to sign. -/
theorem IsSnakeSystem.exists_monodromy_eq (h : IsSnakeSystem x ρ N)
    {α β : C(AddCircle (1 : ℝ), S)} (hαβ : α.Homotopic β) {l : List (F × Fin 3 × Bool)}
    (hβ : lam.IsTightLoop β l) (p : Path (α 0) (α 0))
    (hp : ∀ t : unitInterval, p t = α ((t : ℝ) : AddCircle (1 : ℝ))) :
    ∃ (g : SL(n, A)) (ε : ℤˣ), (Odd n → ε = 1) ∧
      lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) =
        ((ε : ℤ) : A) • (g * (classTransport ρ (.mk p))⁻¹ * g⁻¹ : SL(n, A)).1 := by
  let π := QuotientGroup.mk' (signGroup n A)
  let K : F × Fin 3 × Bool → SL(n, A) := fun s =>
    crossingSL x (s.1, s.2.1) * turnSL x s.1 s.2.1 s.2.2
  let η : F → idealTriangle → SL(n, A) := fun f y =>
    classTransport ρ (lam.faceClass f y FockGoncharov.triangleCentre)
  have hη : ∀ f y z, classTransport ρ (lam.faceClass f y z) = (η f z)⁻¹ * η f y := fun f y z => by
    rw [eq_inv_mul_iff_mul_eq, ← FockGoncharov.classTransport_trans, lam.faceClass_trans]
  have hconj : IsConj (π (classTransport ρ (.mk p)))⁻¹ (l.map fun s => π (K s)).prod := by
    refine hβ.isConj_prod (ρ := ρ ⋙ π.toFunctor) (η := fun f y => π (η f y)) (N := fun q => π (N q))
      (fun f y z => ?_) (fun f a left q hq => ?_) hαβ p hp
    · exact (congrArg π (hη f y z)).trans (by rw [map_mul, map_inv])
    · have h1 : classTransport ρ (lam.segClass f a (exitSide a left)) =
          (η f (triangleMid (exitSide a left)))⁻¹ * η f (triangleMid a) := hη _ _ _
      refine (h.turn hq).trans ?_
      rw [h1, mul_inv_rev, inv_inv]
      rfl
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ c
  have hprod : π (l.map K).prod = (l.map fun s => π (K s)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  obtain ⟨ε, ho, hε⟩ := exists_sign_of_mk_eq (a := g * (classTransport ρ (.mk p))⁻¹ * g⁻¹)
    (b := (l.map K).prod) (by
      show π _ = π _
      rw [hprod, ← hc, map_mul, map_mul, map_inv, map_inv])
  refine ⟨g, ε, ho, Eq.trans ?_ hε⟩
  let κ : SL(n, A) →* Matrix (Fin n) (Fin n) A :=
    { toFun := fun g => g.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  rw [monodromy_turns]
  show _ = κ (l.map K).prod
  rw [map_list_prod, List.map_map]
  rfl

end Skein.SnakePaths
