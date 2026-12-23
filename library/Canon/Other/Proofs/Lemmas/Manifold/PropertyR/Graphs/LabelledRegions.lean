import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphCycles
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.GreatWeb

/-!
# The regions of a labelled graph drawn in the sphere

A labelled graph drawn as a fat-vertex graph, its labels read in the order of the rotation, has
the regions of the sphere as faces: they obey Euler's formula, every simple cycle separates them,
and they are linked across the edges.

## Main definitions

* `Canon.PropertyR.SphereGraph.cornerRegion`: the region of a corner.

## Main results

* `Canon.PropertyR.SphereGraph.exists_regions`, `Canon.PropertyR.SphereGraph.cyclesSeparate`,
  `Canon.PropertyR.SphereGraph.reflTransGen_cross`
-/

noncomputable section

open Set Function Relation

namespace Canon.PropertyR.SphereGraph

variable {V : Type} {m : ℕ} {Γ : LabelledGraph V m} (G : SphereGraph V (GraphDart V m))

/-- The region of the sector at a corner, the corner being named by the two labels beside it. -/
def cornerRegion (Γ : LabelledGraph V m) (c : GraphDart V m) : range G.sector :=
  ⟨G.sector (Γ.after.symm c), mem_range_self _⟩

theorem cornerRegion_after (d : GraphDart V m) :
    (G.cornerRegion Γ (Γ.after d) : Set Sphere2) = G.sector d := by
  simp [cornerRegion]

variable (hrot : ∀ d, Γ.before (G.rotation d) = Γ.after d)
include hrot

theorem cornerRegion_before (d : GraphDart V m) :
    (G.cornerRegion Γ (Γ.before d) : Set Sphere2) = G.sector (G.rotation.symm d) := by
  conv_lhs => rw [← G.rotation.apply_symm_apply d, hrot]
  exact G.cornerRegion_after _

theorem cyclesSeparate [Finite V] [NeZero m] (hbase : ∀ d, G.base d = d.1)
    (hflip : ∀ d, G.flip d = Γ.edge d) : Γ.CyclesSeparate (G.cornerRegion Γ) := by
  intro p _ d hinj hnext hne
  obtain ⟨h, hh⟩ := G.exists_separation (d := d) (by simpa only [hbase] using hinj)
    (fun i => by rw [hbase, hbase, hflip]; exact hnext i) (fun i => by rw [hflip]; exact hne i)
  refine ⟨fun R => h R, fun e => ?_⟩
  dsimp only
  rw [G.cornerRegion_after, G.cornerRegion_before hrot]
  simpa only [hflip] using hh e

/-- The faces are linked across the edges. -/
theorem reflTransGen_cross [Finite V] [NeZero m] (hbase : ∀ d, G.base d = d.1)
    (c c' : GraphDart V m) :
    ReflTransGen (Γ.Cross (G.cornerRegion Γ) univ) (G.cornerRegion Γ c)
      (G.cornerRegion Γ c') := by
  have : Nonempty V := ⟨c.1⟩
  let Q : Set Sphere2 → Prop := fun T =>
    ∀ h : T ∈ range G.sector, ReflTransGen (Γ.Cross (G.cornerRegion Γ) univ) (G.cornerRegion Γ c)
      ⟨T, h⟩
  have hstep : ∀ e, Q (G.sector e) ↔ Q (G.sector (G.rotation.symm e)) := fun e =>
    ⟨fun h hT => (h (mem_range_self e)).tail
      ⟨e, trivial, Or.inl ⟨Subtype.ext (G.cornerRegion_after e).symm,
        Subtype.ext (G.cornerRegion_before hrot e).symm⟩⟩,
    fun h hT => (h (mem_range_self _)).tail
      ⟨e, trivial, Or.inr ⟨Subtype.ext (G.cornerRegion_before hrot e).symm,
        Subtype.ext (G.cornerRegion_after e).symm⟩⟩⟩
  exact G.sector_induction (fun v => ⟨(v, 0), hbase _⟩) hstep
    (a := Γ.after.symm c) (fun _ => ReflTransGen.refl) (Γ.after.symm c') _

/-- **The regions of the drawing**, with their Euler characteristics; those of characteristic one
have connected complement. -/
theorem exists_regions [Fintype V] [Nonempty V] [NeZero m] [Fintype (range G.sector)]
    (hbase : ∀ d, G.base d = d.1) (hflip : ∀ d, G.flip d = Γ.edge d) :
    ∃ R : Γ.Regions Finset.univ (range G.sector), R.region = G.cornerRegion Γ ∧
      ∀ x, R.euler x = 1 → IsPreconnected (x : Set Sphere2)ᶜ := by
  obtain ⟨e, he1, hsum, hcompl, hcycle⟩ := G.exists_eulerChar fun v => ⟨(v, 0), hbase _⟩
  refine ⟨{
    region := G.cornerRegion Γ
    euler := e
    mem_edge := fun d => by simp
    region_side := fun d => Subtype.ext ?_
    region_removed := fun d hd => absurd (Finset.mem_univ d) hd
    euler_le_one := he1
    euler_formula := by rw [Finset.card_univ]; exact hsum
    eq_of_euler_eq_one := ?_ }, rfl, hcompl⟩
  · rw [G.cornerRegion_after, G.cornerRegion_before hrot, ← hflip]
    exact G.sector_side d
  intro x hx h _ hside c c' hc hc'
  set d := Γ.after.symm c
  set d' := Γ.after.symm c'
  have hd : G.sector d = x := congrArg Subtype.val hc
  have hd' : G.sector d' = x := congrArg Subtype.val hc'
  obtain ⟨n, hn⟩ := (hcycle d d' ((congrArg e (Subtype.ext hd)).trans hx)
    (hd.trans hd'.symm)).exists_nat_pow_eq
  have key : ∀ k, h (Γ.after ((G.sideStep ^ k) d)) = h c ∧
      G.sector ((G.sideStep ^ k) d) = x := by
    intro k
    induction k with
    | zero => exact ⟨congrArg h (Γ.after.apply_symm_apply c), hd⟩
    | succ k ih =>
      set a := (G.sideStep ^ k) d
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨?_, (G.sector_sideStep a).trans ih.2⟩
      have hs := hside a (Finset.mem_univ a) (Subtype.ext ((G.cornerRegion_after a).trans ih.2))
      rw [LabelledGraph.SideSwitches, not_not] at hs
      rw [SphereGraph.sideStep_apply, ← hrot, G.rotation.apply_symm_apply, hflip, ← hs]
      exact ih.1
  simpa [hn, d'] using (key n).1.symm

end Canon.PropertyR.SphereGraph

end
