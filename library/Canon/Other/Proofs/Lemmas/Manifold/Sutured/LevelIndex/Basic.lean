import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# The index of a level in a sutured piece

A level meets the side of a pattern of sutures in faces and its edge in curves. A curve is trivial
when it bounds a disc of the edge that avoids the filled sutures. The crossings of a curve are
counted minimally among the loops to which it moves in the edge with its points on the filled
sutures fixed. A face is planar when the level is a sphere, so the crossings less twice the Euler
characteristic, with the trivial curves capped, are the crossings plus two for each essential
curve less four for each face; faces with trivial curves alone are omitted. A piece is read
through its pattern, so that pieces with corners have an index too.

Original definition: the invariant in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.Pattern`, `Canon.Sutured.Pattern.index`
* `Canon.Sutured.Piece.pattern`, `Canon.Sutured.Piece.levelIndex`
* `Canon.Sutured.Piece.IsRegularLevel`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

/-- The four sets of a sutured piece, which may have corners. -/
structure Pattern (N : Type*) where
  /-- The piece. -/
  side : Set N
  /-- Its edge. -/
  edge : Set N
  /-- The sutures. -/
  sutures : Set N
  /-- The sutures that are to be filled. -/
  filled : Set N

namespace Pattern

variable {N : Type*} [TopologicalSpace N] (p : Pattern N) (L : Set N)

/-- The curves of the level on the edge. -/
def curves : Set (Set N) := connectedComponentIn (p.edge ∩ L) '' (p.edge ∩ L)

/-- The faces of the level in the piece. -/
def faces : Set (Set N) := connectedComponentIn (p.side ∩ L) '' (p.side ∩ L)

/-- A curve that bounds a disc of the edge free of filled sutures. -/
def IsTrivial (c : Set N) : Prop :=
  ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) (p.edge \ p.filled) ∧
    f '' sphere 0 1 = c

/-- `γ` is the curve `c` moved in the edge with its points on the filled sutures fixed and no
further point taken to them. -/
def IsMoved (c : Set N) (γ : C(Circle, N)) : Prop :=
  ∃ H : C(I × Circle, N), Injective (fun θ => H (0, θ)) ∧ range (fun θ => H (0, θ)) = c ∧
    (∀ θ, H (1, θ) = γ θ) ∧ ∀ t θ, H (t, θ) ∈ p.edge ∧
      (H (t, θ) ∈ p.filled ↔ H (0, θ) ∈ p.filled) ∧
      (H (0, θ) ∈ p.filled → H (t, θ) = H (0, θ))

/-- The least finite number of crossings with the sutures of the moves of a curve; zero when all
moves cross infinitely often, which no curve transverse to the sutures does. -/
def minCrossing (c : Set N) : ℕ :=
  sInf {n | ∃ γ, p.IsMoved c γ ∧ (γ ⁻¹' p.sutures).Finite ∧ (γ ⁻¹' p.sutures).ncard = n}

/-- The curves that are not trivial. -/
def essential : Set (Set N) := {c ∈ p.curves L | ¬ p.IsTrivial c}

/-- The faces with an essential curve. -/
def kept : Set (Set N) := {F ∈ p.faces L | ∃ c ∈ p.essential L, c ⊆ F}

/-- Crossings plus two for each essential curve, less four for each face that has one. -/
def index : ℤ := (∑ᶠ c ∈ p.essential L, ((p.minCrossing c : ℤ) + 2)) - 4 * (p.kept L).ncard

variable {p} {c : Set N} {γ : C(Circle, N)}

theorem minCrossing_le (h : p.IsMoved c γ) (hfin : (γ ⁻¹' p.sutures).Finite) :
    p.minCrossing c ≤ (γ ⁻¹' p.sutures).ncard :=
  Nat.sInf_le ⟨γ, h, hfin, rfl⟩

theorem exists_isMoved_minCrossing (h : p.IsMoved c γ) (hfin : (γ ⁻¹' p.sutures).Finite) :
    ∃ δ, p.IsMoved c δ ∧ (δ ⁻¹' p.sutures).Finite ∧
      (δ ⁻¹' p.sutures).ncard = p.minCrossing c :=
  Nat.sInf_mem (s := {n | ∃ δ, p.IsMoved c δ ∧ (δ ⁻¹' p.sutures).Finite ∧
    (δ ⁻¹' p.sutures).ncard = n}) ⟨_, γ, h, hfin, rfl⟩

/-- A parametrisation of a curve in the edge is a move of it. -/
theorem isMoved_self (hγ : Injective γ) (hc : range γ = c) (he : c ⊆ p.edge) : p.IsMoved c γ :=
  ⟨γ.comp ContinuousMap.snd, hγ, hc, fun _ => rfl,
    fun _ θ => ⟨he (hc ▸ mem_range_self θ), Iff.rfl, fun _ => rfl⟩⟩

/-- A curve crosses at least as often as its least count, if it crosses finitely often. -/
theorem minCrossing_le_ncard_inter (hγ : Injective γ) (hc : range γ = c) (he : c ⊆ p.edge)
    (hfin : (c ∩ p.sutures).Finite) : p.minCrossing c ≤ (c ∩ p.sutures).ncard := by
  have h : γ '' (γ ⁻¹' p.sutures) = c ∩ p.sutures := by
    rw [image_preimage_eq_inter_range, hc, inter_comm]
  have hf : (γ ⁻¹' p.sutures).Finite := Finite.of_finite_image (h ▸ hfin) hγ.injOn
  exact (minCrossing_le (isMoved_self hγ hc he) hf).trans
    (by rw [← h, ncard_image_of_injective _ hγ])

/-- A curve lies in the edge and on the level. -/
theorem subset_of_mem_curves (hc : c ∈ p.curves L) : c ⊆ p.edge ∩ L := by
  obtain ⟨x, -, rfl⟩ := hc
  exact connectedComponentIn_subset _ _

/-- Each curve lies in a face when the edge is in the side. -/
theorem exists_face_superset (he : p.edge ⊆ p.side) (hc : c ∈ p.curves L) :
    ∃ F ∈ p.faces L, c ⊆ F := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact ⟨_, ⟨x, ⟨he hx.1, hx.2⟩, rfl⟩,
    connectedComponentIn_mono x (inter_subset_inter_left _ he)⟩

/-- Two faces at a common point are one face. -/
theorem eq_of_mem_faces {F G : Set N} (hF : F ∈ p.faces L) (hG : G ∈ p.faces L) {x : N}
    (hxF : x ∈ F) (hxG : x ∈ G) : F = G := by
  obtain ⟨a, -, rfl⟩ := hF
  obtain ⟨b, -, rfl⟩ := hG
  rw [connectedComponentIn_eq hxF, connectedComponentIn_eq hxG]

end Pattern

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N) (z : N → ℝ) (r : ℝ)

/-- The sets of a piece. -/
def pattern : Pattern N := ⟨P.side, P.edge, P.sutures, P.filled⟩

/-- The level is regular and is transverse to the edge of the piece. -/
structure IsRegularLevel : Prop where
  regular : ∀ x, z x = r → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0
  transverse : ∀ x, P.height x = 0 → z x = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x)

/-- The curves of the level on the edge. -/
abbrev levelCurves : Set (Set N) := P.pattern.curves (z ⁻¹' {r})

/-- A curve that bounds a disc of the edge free of filled sutures. -/
abbrev IsTrivialCurve (c : Set N) : Prop := P.pattern.IsTrivial c

/-- A loop to which the curve moves in the edge with its points on the filled sutures fixed. -/
abbrev IsMovedCurve (c : Set N) (γ : C(Circle, N)) : Prop := P.pattern.IsMoved c γ

/-- The least crossings of the moves of a curve with the sutures. -/
abbrev minCrossing (c : Set N) : ℕ := P.pattern.minCrossing c

/-- The curves of the level that are not trivial. -/
abbrev essentialCurves : Set (Set N) := P.pattern.essential (z ⁻¹' {r})

/-- The index of the level in the piece. -/
abbrev levelIndex : ℤ := P.pattern.index (z ⁻¹' {r})

end Piece

end Canon.Sutured

end
