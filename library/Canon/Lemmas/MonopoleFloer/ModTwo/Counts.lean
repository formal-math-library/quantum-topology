/-
Signed counts of trajectories modulo two.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.Matrix
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.Signs.TrajectorySigns

/-!
# Signed counts of trajectories modulo two

Each of the trajectories which are counted in monopole Floer theory has one sign.  So the signed
counts are modulo two the numbers of the trajectories, and the matrices of the complexes modulo two
are the reductions of the integral ones.

## Main results

* `MonopoleFloer.intCast_integralRigid`, `MonopoleFloer.intCast_integralRigidReducible`,
  `MonopoleFloer.intCast_integralCut`, `MonopoleFloer.intCast_integralCutReducible`: **the counts**
  modulo two.
* `MonopoleFloer.checkMatrix_modTwo`: **the differential** of the “to” complex modulo two.
* `MonopoleFloer.checkMapMatrix_modTwo`: **the map `U`** modulo two.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Signs are units. -/
private theorem isUnit_of_isSignOf {d : OrientationData he u q}
    {B : (ℝ → BlownUp Y) → SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    {a b : CriticalClass he u q} {P : Set (ℝ → BlownUp Y)} {s : ℤ} (h : d.IsSignOf B a b P s) :
    IsUnit s := by
  obtain ⟨_, -, _, -, -, -, _, -, -, _, rfl, h, -⟩ := h
  exact (isUnit_one.neg.pow _).mul h

/-- Signs do not matter modulo two. -/
private theorem intCast_borderParity {U T : Type*} (b : SingularInstanton.Border U T) :
    (borderParity b : ZMod 2) = 1 := by
  rw [borderParity, Int.cast_pow, Int.cast_neg, Int.cast_one, ZModModule.neg_eq_self, one_pow]

variable (hq : IsTame he u q) (ha : IsAdmissiblePerturbation he u q)
  (d : OrientationData he u q) {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})
  {a b : CriticalClass he u q}

include hq ha

section Kinds

include d

/-- A class to which a path in the boundary tends is stable or unstable. -/
private theorem mem_stableClasses_or_mem_unstableClasses {γ : ℝ → BlownUp Y}
    (hr : ∀ t, (γ t).radius = 0) {l : Filter ℝ} [l.NeBot]
    (h : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
    a ∈ stableClasses he u q ∨ a ∈ unstableClasses he u q := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain ⟨c, hc, h⟩ := h
  have h1 : c.radius = 0 := tendsto_nhds_unique h.2.1 (by simp [hr])
  have h2 : a ∈ irreducibleClasses he u q ∪ stableClasses he u q ∪ unstableClasses he u q :=
    union_classes_eq_univ hu hu0 hq ha.1 ▸ mem_univ a
  exact h2.imp_left fun h2 => h2.resolve_left fun h3 =>
    ((mem_irreducibleClasses_iff hu0 hc).1 h3).ne' h1

/-- The ends of a trajectory in the boundary are of one kind, or one is stable and the other
unstable. -/
private theorem mem_stableClasses_iff_of_radius_eq_zero {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (h : ¬(a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q))
    (h' : ¬(a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q)) :
    a ∈ stableClasses he u q ↔ b ∈ stableClasses he u q := by
  have h1 := mem_stableClasses_or_mem_unstableClasses hq ha d hr hγ.2.2.2.1
  have h2 := mem_stableClasses_or_mem_unstableClasses hq ha d hr hγ.2.2.2.2
  tauto

end Kinds

variable [ConnectedSpace Y]

/-- **The signed count of rigid reducible trajectories** modulo two. -/
theorem intCast_integralRigidReducible :
    (integralRigidReducible d a b : ZMod 2) = parity (rigidReducibleTrajectories he u q a b) := by
  have key {P} (hP : P ∈ rigidReducibleTrajectories he u q a b) :=
    existsUnique_isSignOf_of_mem_rigidReducibleTrajectories hq ha d hP
  have hab {P} (hP : P ∈ rigidReducibleTrajectories he u q a b) :=
    hP.elim fun _ h => mem_stableClasses_iff_of_radius_eq_zero hq ha d h.1 h.2.2.1
  rw [integralRigidReducible]
  by_cases h : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · rw [if_pos h, Int.cast_mul, intCast_borderParity, one_mul]
    exact intCast_signedCount (fun P hP => (key hP).1 h) fun P _ s hs => isUnit_of_isSignOf hs
  rw [if_neg h]
  by_cases h' : a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q
  · rw [if_pos h']
    exact intCast_signedCount (fun P hP => (key hP).2.1 h') fun P _ s hs => isUnit_of_isSignOf hs
  rw [if_neg h']
  have h1 := intCast_signedCount (fun P hP => (key hP).2.2 (hab hP h h')) fun P _ s hs =>
    isUnit_of_isSignOf hs
  split_ifs
  exacts [by rw [Int.cast_neg, ZModModule.neg_eq_self]; exact h1, h1]

/-- **The signed count of rigid trajectories** modulo two. -/
theorem intCast_integralRigid :
    (integralRigid d a b : ZMod 2) = parity (rigidTrajectories he u q a b) := by
  rw [integralRigid]
  by_cases h : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · rw [if_pos h, intCast_integralRigidReducible hq ha,
      rigidTrajectories_eq_rigidReducibleTrajectories d.contMDiff_field d.field_ne_zero hq
        (.inl h.1)]
  · rw [if_neg h]
    exact intCast_signedCount
      (fun P hP => existsUnique_isSignOf_of_mem_rigidTrajectories hq ha d h hP)
        fun P _ s hs => isUnit_of_isSignOf hs

/-- **The signed count of reducible trajectories at zeros of a section** modulo two. -/
theorem intCast_integralCutReducible :
    (integralCutReducible d σ a b : ZMod 2) =
      parity (cutReducibleTrajectories he u q σ a b) := by
  have key {P} (hP : P ∈ cutReducibleTrajectories he u q σ a b) :=
    existsUnique_isSignOf_of_mem_cutReducibleTrajectories hq ha d σ hP
  rw [integralCutReducible]
  by_cases h : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · rw [if_pos h, Int.cast_mul, Int.cast_neg, intCast_borderParity, ZModModule.neg_eq_self,
      one_mul]
    exact intCast_signedCount (fun P hP => (key hP).1 h) fun P _ s hs => isUnit_of_isSignOf hs
  rw [if_neg h]
  by_cases h' : a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q
  · rw [if_pos h']
    exact intCast_signedCount (fun P hP => (key hP).2.1 h') fun P _ s hs => isUnit_of_isSignOf hs
  · rw [if_neg h']
    exact intCast_signedCount (fun P hP => (key hP).2.2 (hP.elim fun _ h1 =>
      mem_stableClasses_iff_of_radius_eq_zero hq ha d h1.1 h1.2.1 h h'))
        fun P _ s hs => isUnit_of_isSignOf hs

/-- **The signed count of trajectories at zeros of a section** modulo two. -/
theorem intCast_integralCut :
    (integralCut d σ a b : ZMod 2) = parity (cutTrajectories he u q σ a b) := by
  rw [integralCut]
  by_cases h : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · rw [if_pos h, intCast_integralCutReducible hq ha,
      cutTrajectories_eq_cutReducibleTrajectories d.contMDiff_field d.field_ne_zero hq (.inl h.1)]
  · rw [if_neg h]
    exact intCast_signedCount (fun P hP => existsUnique_isSignOf_of_mem_cutTrajectories hq ha d σ h
      hP) fun P _ s hs => isUnit_of_isSignOf hs

/-- **The differential modulo two** is the reduction of the integral one. -/
theorem checkMatrix_modTwo
    (h : ∀ a b, {c | integralRigidReducible d a c * integralRigid d c b ≠ 0}.Finite) :
    checkMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
      (fun a b => parity (rigidTrajectories he u q a b))
      (fun a b => parity (rigidReducibleTrajectories he u q a b)) = fun x y =>
    ((checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) x y : ℤ) : ZMod 2) :=
  funext fun x => funext fun y => (map_checkMatrix (n := integralRigid d)
    (nb := integralRigidReducible d) (Int.castRingHom (ZMod 2))
    (fun _ _ _ _ => intCast_integralRigid hq ha d)
    (fun _ _ _ _ => intCast_integralRigidReducible hq ha d)
    x y ((h x y).subset fun _ hc => hc.2)).symm

/-- **The map `U` modulo two** is the reduction of the integral one. -/
theorem checkMapMatrix_modTwo
    (h : ∀ a b, {c | integralRigidReducible d a c * integralCut d σ c b +
      integralCutReducible d σ a c * integralRigid d c b ≠ 0}.Finite) :
    checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
      (fun a b => parity (rigidTrajectories he u q a b))
      (fun a b => parity (rigidReducibleTrajectories he u q a b))
      (fun a b => parity (cutTrajectories he u q σ a b))
      (fun a b => parity (cutReducibleTrajectories he u q σ a b)) = fun x y =>
    ((checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) (integralCut d σ)
      (integralCutReducible d σ) x y : ℤ) : ZMod 2) :=
  funext fun x => funext fun y => (map_checkMapMatrix (n := integralRigid d)
    (nb := integralRigidReducible d) (m := integralCut d σ) (mb := integralCutReducible d σ)
    (Int.castRingHom (ZMod 2)) (fun _ _ _ _ => intCast_integralRigid hq ha d)
    (fun _ _ _ _ => intCast_integralRigidReducible hq ha d)
    (fun _ _ _ _ => intCast_integralCut hq ha d σ)
    (fun _ _ _ _ => intCast_integralCutReducible hq ha d σ)
    x y ((h x y).subset fun _ hc => hc.2)).symm

end MonopoleFloer
