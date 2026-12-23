import Canon.Tangle.Higher.TangInSimplex
import Canon.Lemmas.Tangle.Higher.TangInVertical
import Canon.Lemmas.Tangle.Higher.Point

/-!
# Straight tangles over finitely many points

Over a finite set of points of a framed manifold the straight segments form a framed tangle at
every level, framed by the constant homotopy at the base plane.

## Main definitions

* `HigherTangle.TangInSimplex.straight τ S hS I`: the straight tangle.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]

variable [IsManifold (𝓡 r) ∞ V] {k l : ℕ} {q : Fin (0 + k) → ℕ}

/-- The straight tangle over a finite set `S` of points of `V`, with intervals `I`. -/
noncomputable def TangInSimplex.straight
    (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))) (S : Set V) (hS : S.Finite)
    (I : ∀ i : Fin (0 + k), IntSimplex (q i) l) : TangInSimplex τ k q l where
  I := I
  M := straightSet S I
  subset_box _ hx := hx.2
  isBounded := by
    have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
    refine hS.isCompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  isClosed x hx hbox := by
    have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
    exact ⟨hS.isClosed.closure_subset (map_mem_closure continuous_fst hx fun y hy => hy.1), hbox⟩
  proper K hK hKc := by
    convert hS.isCompact.prod hKc using 1
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
  submersion x hx := by
    have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
    have h := isSubmersiveOnAt_straightSet (r := r) I (fun _ h => (hS.subset h).isClosed) hx (simplexProj r (0 + k) l)
      (simplexDirection l) (fun _ hv => (mem_simplexDirection _).2 (congrArg Prod.snd hv))
      fun w hw =>
        ⟨(0, 0, w), Prod.ext rfl ((mem_simplexDirection w).1 hw), rfl⟩
    rwa [show 0 + k + l = k + l by omega] at h
  cut_submersive i j x hx _ _ := by
    have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
    have h := isSubmersiveOnAt_straightSet (r := r) I (fun _ h => (hS.subset h).isClosed) hx (cutProj r (0 + k) l i)
      (Submodule.prod ⊤ (simplexDirection l))
      (fun _ hv => ⟨trivial, (mem_simplexDirection _).2 (congrArg Prod.snd hv)⟩) fun w hw =>
        ⟨(0, fun j' => if h' : i ≤ j' then w.1 ⟨j', h'⟩ else 0, w.2),
          Prod.ext rfl ((mem_simplexDirection w.2).1 (Submodule.mem_prod.1 hw).2),
          Prod.ext (funext fun j' => by simp [cutProj, j'.2]) rfl⟩
    rwa [show 0 + k + l = k + l by omega] at h
  framing s :=
    have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
    { isSubmanifold := fun x hx => ⟨_, isLocalEquationAt_member_straightSet I (fun _ h => (hS.subset h).isClosed) s x hx⟩
      toFun := fun _ _ => RealGrassmannian.ofSubmodule (basePlane r 0 k)
        (finrank_basePlane.trans (Nat.add_zero r))
      continuous_toFun := continuous_const
      map_zero := fun x => by
        rw [RealGrassmannian.toSubmodule_ofSubmodule]
        ext u
        refine Iff.trans ?_ (mem_gaussPlane_straightSet_iff I τ (fun _ h => (hS.subset h).isClosed) s x.1 x.2 u).symm
        refine ⟨fun h j => ?_, fun h j => h _⟩
        obtain ⟨j, rfl⟩ : ∃ j' : Fin k, Fin.natAdd 0 j' = j :=
          ⟨Fin.cast (Nat.zero_add k) j, by ext; simp⟩
        exact h j
      map_one := fun _ => RealGrassmannian.toSubmodule_ofSubmodule _ _ }
  continuous_framing := continuous_const

end HigherTangle
