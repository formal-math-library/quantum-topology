/-
The wall and twist relations as equations between classes of stated webs.
-/
import Canon.Lemmas.SLnSkein.RTensor
import Canon.Lemmas.Skein.SLnCut.Descent

/-!
# The relations of stated `SLₙ` skein algebras as equations

Each relator of the stated `SLₙ` skein algebra gives an equation between the classes of the webs
of a move.  The coefficients are the local weights of `Canon.Lemmas.SLnSkein.RTensor`.

## Main results

* `Skein.StatedSLnSkein.mk_vertexNearWall`, `mk_capAtWall`, `mk_capNearWall`,
  `mk_crossingAtWall`: the four relations at a wall.
* `Skein.StatedSLnSkein.mk_twist`: the twist relation.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- The constant of a trivial arc at a wall is the wall weight of the vector representation. -/
theorem FramedWeb.arcConstant_eq_wallConst {R : Type*} [CommRing R] (v : Rˣ) (i : Fin n) :
    FramedWeb.arcConstant n v i = SLnSkein.wallConst v i := rfl

namespace StatedSLnSkein

variable {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v : Rˣ}

/-- The classes of the webs of a relator satisfy its equation. -/
theorem linearCombination_mk_eq_zero {c : FramedWeb I S n →₀ R}
    (hc : c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v) :
    (c.sum fun W r => r • mk o R v W) = 0 := by
  have h := RingQuot.mkAlgHom_rel R
    (show statedSLnSkeinRel n o R v (Finsupp.linearCombination R (FreeAlgebra.ι R) c) 0 from
      .inr (.inl ⟨c, hc, rfl, rfl⟩))
  simpa [Finsupp.linearCombination_apply, map_finsuppSum, mk] using h

/-- An `n`-valent vertex next to a wall is the weighted sum of `n` strands ending on the wall. -/
theorem mk_vertexNearWall {b : Bool} {W₀ : FramedWeb I S n}
    {W : Equiv.Perm (Fin n) → FramedWeb I S n}
    (h : FramedWeb.IsWallMove o (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (vertexNearWall n b) fun _ => wallStrands n b)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k))) :
    mk o R v W₀ = ∑ σ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • mk o R v (W σ) := by
  classical
  have h0 := linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single W₀ 1 - ∑ σ : Equiv.Perm (Fin n), Finsupp.single (W σ)
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ))
    (.inr (.inl (.inl (.inl ⟨b, W₀, W, h, rfl⟩))))
  rw [← Finsupp.linearCombination_apply] at h0
  simpa [sub_eq_zero] using h0

/-- A trivial arc at a wall is `c i` when its states are conjugate, and zero otherwise. -/
theorem mk_capAtWall {b : Bool} {i j : Fin n} {W : Fin 2 → FramedWeb I S n}
    (h : FramedWeb.IsWallMove o W ![capAtWall b, ∅] (fun _ => ∅)
      ![wallStates ![i, j], fun _ => ∅]) :
    mk o R v (W 0) =
      (if i = Fin.rev j then (SLnSkein.wallConst v i : R) else 0) • mk o R v (W 1) := by
  classical
  have h0 := linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single (W 0) 1 - Finsupp.single (W 1)
      (if i = Fin.rev j then (FramedWeb.arcConstant n v i : R) else 0))
    (.inr (.inl (.inl (.inr ⟨b, i, j, W, h, rfl⟩))))
  rw [← Finsupp.linearCombination_apply] at h0
  simpa [sub_eq_zero, FramedWeb.arcConstant_eq_wallConst] using h0

/-- An arc turning back in front of a wall is a sum of two strands ending on it. -/
theorem mk_capNearWall {b : Bool} {W₀ : FramedWeb I S n} {W : Fin n → FramedWeb I S n}
    (h : FramedWeb.IsWallMove o (fun i : Option (Fin n) => i.elim W₀ W)
      (fun i => i.elim (capNearWall b) fun _ => twoAtWall (!b) b) (fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k])) :
    mk o R v W₀ =
      ∑ k : Fin n, (((SLnSkein.wallConst v (Fin.rev k))⁻¹ : Rˣ) : R) • mk o R v (W k) := by
  classical
  have h0 := linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single W₀ 1 - ∑ k : Fin n, Finsupp.single (W k)
      (((FramedWeb.arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R))
    (.inr (.inl (.inr ⟨b, W₀, W, h, rfl⟩)))
  rw [← Finsupp.linearCombination_apply] at h0
  simpa [sub_eq_zero, FramedWeb.arcConstant_eq_wallConst] using h0

/-- A crossing next to a wall has the two terms of a positive crossing of parallel strands: with
the states `i` below and `j` above, the states stay or are exchanged. -/
theorem mk_crossingAtWall {b : Bool} {i j : Fin n} {W : Fin 3 → FramedWeb I S n}
    (h : FramedWeb.IsWallMove o W ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]]) :
    mk o R v (W 0) = SLnSkein.posStay v i j • mk o R v (W 1) +
      SLnSkein.posSwap v i j • mk o R v (W 2) := by
  classical
  have h0 := linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single (W 0) 1 -
      Finsupp.single (W 1) (if j < i then ((v ^ 2)⁻¹ : Rˣ) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0) -
      Finsupp.single (W 2) (if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R)
        else (((v ^ 2)⁻¹ : Rˣ) : R)))
    (.inr (.inr ⟨b, i, j, W, h, rfl⟩))
  rw [← Finsupp.linearCombination_apply] at h0
  simp only [map_sub, Finsupp.linearCombination_single, one_smul] at h0
  have h1 : SLnSkein.posStay v i j = if j < i then ((v ^ 2)⁻¹ : Rˣ) *
      (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0 := by
    simp [SLnSkein.posStay, SLnSkein.qParam, inv_pow, mul_ite]
  have h2 : SLnSkein.posSwap v i j = if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R)
      else (((v ^ 2)⁻¹ : Rˣ) : R) := by
    simp [SLnSkein.posSwap, SLnSkein.qParam, inv_pow, mul_ite]
  rw [h1, h2, ← sub_eq_zero]
  abel_nf at h0 ⊢
  exact h0

/-- A full positive twist of the framing is the curl constant. -/
theorem mk_twist {W : Fin 2 → FramedWeb I S n}
    (h : FramedWeb.IsBallMove o W ![twist, straight] (fun _ => ∅)) :
    mk o R v (W 0) =
      ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • mk o R v (W 1) := by
  classical
  have h0 := linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single (W 0) 1 -
      Finsupp.single (W 1) ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)))
    (.inl (.inl (.inl (.inr ⟨W, h, rfl⟩))))
  rw [← Finsupp.linearCombination_apply] at h0
  simpa [sub_eq_zero] using h0

end StatedSLnSkein

end Skein
