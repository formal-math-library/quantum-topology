import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.AxisForm
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.CloseRings
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.KernelExp
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.RingValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.UnionPasses
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.CabledKernel

/-!
# The value of a link round an axis as a series with free legs

The first component is a ring of two edges round a band of the strands of the other components.
If the element cabled to the ring and the band is the kernel up to rotations, the value on circles
is the closed symmetrization of the wheels at the axis times the series with free legs of the
turned halves of the strands, marked with the windings.

## Main definitions

* `SkeinStructure.LoopExpansion.axisHalves k r A B`: the terms of the series on the halves.
* `SkeinStructure.LoopExpansion.axisSeries k hc w hy`: the series whose closed symmetrization
  is the value.

## Main results

* `SkeinStructure.LoopExpansion.edgesValue_axis`: the comparison.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace StrandChord GradedCompletion Beads Finset
open scoped Nat

variable (k : Type*) [Field k] [CharZero k] {T : Type} [Fintype T] [DecidableEq T] {m : ℕ}

/-- The terms of the series on the halves of the strands, as diagrams. -/
def axisHalves (r : T → Bool) (A B : CompletedChordAlgebra k T) (j : ℕ) :
    TangleSpace k fun _ : T × Bool => SiteKind.interval :=
  strandClassHom k (T × Bool)
    (component (ChordAlgebra.degreePart k (T × Bool)) j (halvesSeries k r A B))

omit [CharZero k] in
/-- Their degrees. -/
theorem axisHalves_mem (r : T → Bool) (A B : CompletedChordAlgebra k T) (j : ℕ) :
    axisHalves k r A B j ∈ degreePart k (fun _ : T × Bool => SiteKind.interval) j :=
  strandClass_mem_degreePart k _ (fun _ => Or.inl rfl) (component_mem j _)

/-- The wheels at the colour times the series with free legs of the halves of the strands, marked
with the windings. -/
def axisSeries {c : Fin m → List T} (hc : IsCutting c) (r : T → Bool) (w : T → k)
    (A B : CompletedChordAlgebra k T) (d : ℕ) :
    TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk) :=
  castKinds k (ringKinds_asterisk SiteKind.asterisk).symm
    (∑ q ∈ antidiagonal d, union k _ none (Or.inl rfl) (component _ q.1 (wheelsElement k))
      (component _ q.2 (freeSeries k (isCutting_componentHalves r hc) (windingBefore r w hc)
        (axisHalves_mem k r A B))))

variable {k} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Bool} {comp : ι → Fin (m + 1)}
  {o : Fin (m + 1) → List ι} {e : T → ι} {p : ι → Option T} {l r : ι} {b : T → Option (Fin 1)}
  {cab : ι → Option (Fin 3)}

/-- **The value round an axis.** -/
theorem edgesValue_axis (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o 0)) (hP : (o 0).IsRotated [l, r]) (hul : u l = false)
    (hur : u r = true) (hcl : cab l = some 1) (hcr : cab r = some 2)
    (hce : ∀ t, cab (e t) = (b t).map fun _ => 0) (X : CompletedChordAlgebra k (Fin 3))
    (hX : ∀ d, ringClass (component (ChordAlgebra.degreePart k (Fin 3)) d X) -
      colourToStrand (component (degreePart k (besideColour (Fin 1))) d
        (kernel k (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
          (besideColour_none (Fin 1)))) ∈
        rotationDefects k (fun _ : Option (Fin 1) => SiteKind.interval) none)
    {c : Fin m → List T} (hcut : IsCutting c)
    (hcp : ∀ i : Fin m, (o i.succ).map p = (c i).map some) {w : T → k}
    (hwb : ∀ t, w t = if b t = some 0 then 1 else 0)
    (hw : ∀ i, ((componentHalves (fun t => u (e t)) c i).map
      (halfWinding (fun t => u (e t)) w)).sum = 0)
    (A B : CompletedChordAlgebra k T) (d : ℕ) :
    edgesValue u comp o d (CompletedChordAlgebra.pull k p A * CompletedChordAlgebra.pull k cab X *
        CompletedChordAlgebra.pull k p B) =
      closedSymmetrization k m (axisSeries k hcut (fun t => u (e t)) w A B d) := by
  set rT : T → Bool := fun t => u (e t) with hrT
  have hY : ∀ j, TangleSpace.join k _ _ (ringPieces e (o 0)) h.isJoining
      (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
        (fun _ => by decide) (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) j
          (CompletedChordAlgebra.pull k cab X)))) -
      colourToStrand (component (degreePart k (besideColour T)) j (bandKernel k b)) ∈
        rotationDefects k (fun _ : Option T => SiteKind.interval) none := by
    intro j
    rw [bandKernel, component_mapL, CompletedChordAlgebra.component_pull]
    have h1 := join_reverseSites_pull_sub_mem (h.of_isRotated hP) hul hur hcl hcr hce _ _ (hX j)
    have h2 := join_ringPieces_sub_mem h hP (reverseSites k (fun _ : ι => SiteKind.interval)
      (reversedInRing p u) (fun _ => by decide)
      (strandClassHom k ι (ChordAlgebra.pull k cab
        (component (ChordAlgebra.degreePart k (Fin 3)) j X))))
    simpa using add_mem h2 h1
  rw [edgesValue_pull_ring hc ho h A B _ hY, closedSymmetrization_ringSymm_symm hc h hcut hcp]
  refine congrArg (fun f => closedSymmetrization k m (castKinds k _ f)) ?_
  rw [LinearEquiv.symm_apply_eq, map_sum]
  have hrev : reverseOffRing e u = (reverseColour k rT : _ →ₗ[k] _) := by
    have h' : reversedOffRing e u = fun s : Option T => s.elim false rT := by
      funext s
      cases s <;> rfl
    unfold reverseOffRing reverseColour
    congr 1
  have hWb : colourWinding k (fun _ : T => SiteKind.interval)
      (fun t => if b t = some 0 then (1 : k) else 0) =
        colourWinding k (fun _ : T => SiteKind.interval) w := by
    rw [funext hwb]
  -- the wheels pass both sides
  have hside : ∀ q ∈ antidiagonal d,
      ringSymm k m (union k _ none (Or.inl rfl) (component _ q.1 (wheelsElement k))
        (component _ q.2 (freeSeries k (isCutting_componentHalves rT hcut)
          (windingBefore rT w hcut) (axisHalves_mem k rT A B)))) =
        ∑ s ∈ antidiagonal q.2, ∑ t ∈ antidiagonal s.1,
          union k _ none (Or.inl rfl) (component _ q.1 (wheelsElement k))
            (joinColours k (isColouredJoining_cutColour hcut) (reverseColour k rT
              ((s.2 ! : k)⁻¹ • (Beads.besideColour k _ (strandClassHom k T
                  (component (ChordAlgebra.degreePart k T) t.1 A)) *
                colourWinding k (fun _ : T => SiteKind.interval) w ^ s.2 *
                Beads.besideColour k _ (strandClassHom k T
                  (component (ChordAlgebra.degreePart k T) t.2 B)))))) := by
    intro q _
    rw [ringSymm_union, ringSymm_component_freeSeries, component_closureSeries]
    have hform := joinColours_reverse_exp_winding (r := rT) (w := w) hcut
      (P := windingBefore rT w hcut) (fun i u z v => windingBefore_eq rT w hcut) hw A B q.2
    simp only [map_sum] at hform
    refine (congrArg _ hform.symm).trans ?_
    simp only [map_sum]
  rw [Finset.sum_congr rfl hside, hrev]
  simp only [component_mul, component_bandKernel, component_besideColourSeries, hWb,
    Finset.mul_sum, Finset.sum_mul, map_sum, mul_union (besideColour_none T),
    ← union_mul k (besideColour T) none (besideColour_none T)]
  have hone : ∀ (a bb : TangleSpace k fun _ : T => SiteKind.interval) (i n : ℕ),
      joinColours k (isColouredJoining_cutColour hcut) (reverseColour k rT
          (union k (besideColour T) none (Or.inl (besideColour_none T))
            (component _ i (wheelsElement k))
            (besideColourHom k T a *
              ((n ! : k)⁻¹ • colourWinding k (fun _ : T => SiteKind.interval) w ^ n) *
              besideColourHom k T bb))) =
        union k _ none (Or.inl rfl) (component _ i (wheelsElement k))
          (joinColours k (isColouredJoining_cutColour hcut) (reverseColour k rT
            ((n ! : k)⁻¹ • (Beads.besideColour k _ a *
              colourWinding k (fun _ : T => SiteKind.interval) w ^ n *
              Beads.besideColour k _ bb)))) := by
    intro a bb i n
    rw [mul_smul_comm, smul_mul_assoc, reverseColour,
      reverseSites_union (x := none) _ rfl (besideColour_none T),
      joinColours_union (s₀ := none) (t₀ := none) _ rfl (besideColour_none T) rfl]
    rfl
  simp only [hone]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun z => ⟨⟨(z.2.1, z.1.2.1 + z.1.1.2 + z.2.2),
      (z.1.2.1 + z.1.1.2, z.2.2)⟩, (z.1.2.1, z.1.1.2)⟩)
    (fun z => ⟨⟨(z.2.1 + (z.1.1.1 + z.1.2.2), z.2.2), (z.2.1, z.1.1.1 + z.1.2.2)⟩,
      (z.1.1.1, z.1.2.2)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    rintro ⟨⟨⟨q, q'⟩, ⟨s, s'⟩⟩, ⟨t, t'⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Sigma.mk.injEq, heq_eq_eq,
      Prod.mk.injEq, true_and, and_true] at hq ⊢
    omega

end SkeinStructure.LoopExpansion

end
