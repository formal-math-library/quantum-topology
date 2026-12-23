/-
Simultaneous surgery of a bordism on a given family of circle tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Surgery
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# Surgery on a family of circle tubes

Every family of disjoint circle tubes in a bordism of dimension four is the family of a
simultaneous surgery: one surgers on the tubes one after another, carrying the tubes still to come
into each new bordism.

## Main results

* `SimplyConnectedFour.exists_isSurgerySystem`: the simultaneous surgery.
-/

open Set Function
open HandleCalculus.Wall (CircleModel SphereModel)
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {A B : BordismB.ClosedOrientedManifold 3}

/-- The core of a tube as an image. -/
private theorem image_core {α E F : Type*} [Zero E] (T : E × F → α) :
    T '' {p | p.1 = 0} = range fun θ => T (0, θ) := by
  ext y
  constructor
  · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨(0, θ), rfl, rfl⟩

/-- The core of a sphere tube as an image. -/
private theorem image_core' {α E F : Type*} [Zero F] (T : E × F → α) :
    T '' {p | p.2 = 0} = range fun s => T (s, 0) := by
  ext y
  constructor
  · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s, 0), rfl, rfl⟩

/-- **Surgery on a family of circles**: disjoint circle tubes in a bordism are those of a
simultaneous surgery, which leaves the ends fixed. -/
theorem exists_isSurgerySystem {X : BordismB A B} : ∀ {n : ℕ}
    {U : Fin n → CircleModel → X.carrier}, (∀ i, IsCircleTubeIn X (U i)) →
    (Pairwise fun i j => Disjoint (range (U i)) (range (U j))) →
    ∃ (P : BordismB A B) (G : Fin n → SphereModel → P.carrier) (K : X.carrier → P.carrier),
      IsSurgerySystem X P U G K := by
  intro n
  induction n with
  | zero =>
    intro U _ _
    exact ⟨X, fun i => i.elim0, id,
      { circleTube := fun i => i.elim0
        sphereTube := fun i => i.elim0
        disjoint_circles := fun i => i.elim0
        disjoint_spheres := fun i => i.elim0
        isLocalDiffeomorphAt := fun x _ =>
          (Diffeomorph.refl (𝓡∂ 4) X.carrier ∞).isLocalDiffeomorph x
        preservesAt := fun x _ => X.orientation.preservesAt_id x
        injOn := injective_id.injOn
        image_eq := by simp [circleCores, sphereCores]
        map_tube := fun i => i.elim0
        map_inEnd := fun _ => rfl
        map_outEnd := fun _ => rfl }⟩
  | succ n ih =>
    intro U hU hd
    obtain ⟨V, G, K, h⟩ := ih (U := fun i => U i.succ) (fun i => hU i.succ)
      fun i j hij => hd fun e => hij (Fin.succ_injective _ e)
    -- the first tube is carried into the surgery on the others
    have hoff : ∀ p, U 0 p ∉ circleCores fun i => U i.succ := fun p hc => by
      obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hc
      exact disjoint_left.1 (hd (Fin.succ_ne_zero i)) ⟨_, hθ⟩ (mem_range_self p)
    have hT : IsCircleTubeIn V (K ∘ U 0) := (hU 0).comp
      (fun p => h.isLocalDiffeomorphAt _ (hoff p)) (fun p => h.preservesAt _ (hoff p))
      (h.injOn.mono (range_subset_iff.2 hoff))
    have hTG : ∀ i, Disjoint (range (K ∘ U 0)) (range (G i)) := fun i => disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      rcases eq_or_ne q.2 0 with hq0 | hq0
      · refine h.apply_notMem (hoff p) (mem_iUnion.2 ⟨i, q.1, ?_⟩)
        show G i (q.1, 0) = K (U 0 p)
        rw [← hq0]
        exact hq
      · obtain ⟨a, ha, θ, hθ⟩ := HandleCalculus.Wall.exists_meridian_coords hq0
        rw [← hθ, ← h.map_tube i a ha θ] at hq
        exact disjoint_left.1 (hd (Fin.succ_ne_zero i))
          ⟨(a, θ), h.injOn (h.notMem_circleCores i (p := (a, θ)) ha) (hoff p) hq⟩
          (mem_range_self p))
    -- the surgery along it
    obtain ⟨M, F, k, ⟨hFd, hFi, hFo⟩, hk, hinj, himg, htube, hin, hout⟩ :=
      HandleCalculus.Wall.exists_bordismSurgery hT.isLocalDiffeomorph hT.injective hT.preserves
    rw [image_core] at hk hinj himg
    rw [image_core'] at himg
    obtain ⟨T', hT', h'⟩ := h.exists_cons hT ⟨hFd, hFi, hFo⟩ (k := k)
      (fun y hy => hk y fun ⟨θ, hθ⟩ => hy θ hθ) hinj himg htube hin hout hTG
    have hU0 : T' = U 0 := funext fun p => h.injOn (hT' p).1 (hoff p) (hT' p).2
    refine ⟨M, Fin.cons F fun i => k ∘ G i, k ∘ K, ?_⟩
    have hcons : (Fin.cons T' fun i => U i.succ : Fin (n + 1) → CircleModel → X.carrier) = U := by
      rw [hU0]
      exact Fin.cons_self_tail U
    exact hcons ▸ h'

end SimplyConnectedFour
