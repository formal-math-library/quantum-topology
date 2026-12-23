import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Supplements.CobordismAction.FlatTuple

/-!
# Moving the intervals of flat bordisms

When the times of a flat bordism from one direction on are independent at all its points, not only
over the intervals of this direction, these intervals can be moved.  So a path of framed bordisms
leads to the bordism with all intervals of the direction equal, which is degenerate.

## Main definitions

* `Supplements.FlatTuple.framed`: the framed bordisms of flat data.
* `Supplements.FlatTuple.IsIdle`: the times from a direction on are independent everywhere.

## Main results

* `Supplements.FlatTuple.IsIdle.exists_edge`: the intervals of this direction can be moved.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {J : Cell} {m m' l l' r : ℕ} {k k' : Fin 3 → ℕ}

/-- Without strands every function of the coordinates gives a picture. -/
theorem isStraightPicture_empty (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (I : ∀ i : Fin 3, IntSimplex (k i) l) (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ)
    (D : Set (SpacePoint l)) : IsStraightPicture J θ I τ D (fun _ _ => 0) ∅ := by
  constructor <;> simp [contDiff_const]

namespace FlatTuple

variable (X : FlatTuple J m k l r)

/-- The framed bordisms of flat data. -/
abbrev framed : FramedTuple m k l :=
  X.toTuple.1.2.1

/-- The times from the direction `i` on are independent at all points over the box. -/
def IsIdle (i : Fin 3) : Prop :=
  ∀ q ∈ timeDomain X.I X.time (⋃ β, X.part β), ∀ w : Fin 3 → ℝ, ∃ v : Fin 3 → ℝ, ∀ j, i ≤ j →
    fderiv ℝ X.time (q.1, q.2.1) (v, 0) j = w j

end FlatTuple

/-- Intervals that move to others among them stay in the box. -/
theorem boxFamily_conv_subset (c : Fin (l + 1) → ℝ) (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (e : ∀ i : Fin 3, Fin (k i + 1) →o Fin (k i + 1)) :
    boxFamily (fun i => IntSimplex.conv c (I i) ((I i).reindex (e i))) ⊆ boxFamily I := by
  intro q hq i
  have h₀ := Real.smoothTransition.nonneg (ExtSimplex.affine c q.2)
  have h₁ := (I i).a_mono 0 (e i 0) (Fin.zero_le _) q.2
  have h₂ := (I i).b_mono (e i (Fin.last _)) (Fin.last _) (Fin.le_last _) q.2
  refine ⟨lt_of_le_of_lt ?_ (hq i).1, (hq i).2.trans_le ?_⟩
  · change _ ≤ (1 - _) * (I i).a 0 q.2 + _ * (I i).a (e i 0) q.2
    nlinarith
  · change (1 - _) * (I i).b (Fin.last _) q.2 + _ * (I i).b (e i (Fin.last _)) q.2 ≤ _
    nlinarith

namespace FlatTuple

variable (X : FlatTuple J m k 0 r) (e : ∀ i : Fin 3, Fin (k i + 1) →o Fin (k i + 1))

/-- The path of flat data that moves the intervals to others among them. -/
def move (h : ∀ i, e i = OrderHom.id ∨ X.IsIdle i) : FlatTuple J m k 1 r :=
  let Y := X.spatial (OrderHom.const (Fin 2) (0 : Fin 1))
  let I' := fun i => IntSimplex.conv ![0, 1] (Y.I i) ((Y.I i).reindex (e i))
  have hI : ∀ D, timeDomain I' Y.time D ⊆ timeDomain Y.I Y.time D := fun _ _ hq =>
    ⟨hq.1, boxFamily_conv_subset _ _ e hq.2⟩
  { Y with
    I := I'
    coord := fun _ _ => 0
    tube := ∅
    isTimeMap := ⟨Y.isTimeMap.smooth, Y.isTimeMap.isOpen, fun q hq hbox =>
      Y.isTimeMap.isClosed q hq (boxFamily_conv_subset _ _ e hbox),
      Y.isTimeMap.bounded.subset (Set.image_mono (hI _)), fun i j q hq h₁ h₂ w => by
        rcases h i with he | he
        · have hc : I' i = Y.I i := by
            change IntSimplex.conv ![0, 1] (Y.I i) ((Y.I i).reindex (e i)) = _
            rw [he]
            exact IntSimplex.conv_self _ _
          rw [hc] at h₁ h₂
          exact Y.isTimeMap.cut i j q (hI _ hq) h₁ h₂ w
        · obtain ⟨hD, hbox⟩ := hI _ hq
          rw [Set.mem_iUnion] at hD
          obtain ⟨v, hv⟩ := he (moveParam _ q) ⟨Set.mem_iUnion.2 hD, hbox⟩ w
          exact ⟨v, fun j hj => (congrFun (fderiv_pullParam _ X.isTimeMap.smooth _ _) j).trans
            (hv j hj)⟩⟩
    isPositionMap := Y.isPositionMap.mono (hI _)
    isStraightPicture := isStraightPicture_empty _ _ _ _ }

/-- The bordisms of the path are the parts of the constant ones over the moving box. -/
theorem framed_move (h : ∀ i, e i = OrderHom.id ∨ X.IsIdle i) (β : Fin m) :
    (X.move e h).framed.1.2 β =
      GraphInf.map (OrderHom.const (Fin 2) (0 : Fin 1)) ⁻¹' X.framed.1.2 β ∩
        {z | z.1.1.2 ∈ boxFamily (X.move e h).I} := by
  have hX : GraphInf.map (OrderHom.const (Fin 2) (0 : Fin 1)) ⁻¹' X.framed.1.2 β =
      (X.spatial (OrderHom.const (Fin 2) (0 : Fin 1))).framed.1.2 β :=
    (congrArg (fun p : PictureTuple J m k 1 => p.1.2.1.1.2 β) (X.toTuple_spatial _)).symm
  rw [hX]
  change ((X.move e h).bordism β).graphInf = ((X.spatial _).bordism β).graphInf ∩ _
  rw [bordism, bordism, StrSimplex.graphInf_flat, StrSimplex.graphInf_flat]
  ext z
  constructor
  · rintro ⟨q, hq, v, rfl⟩
    exact ⟨⟨q, ⟨hq.1, boxFamily_conv_subset _ _ e hq.2⟩, v, rfl⟩, hq.2⟩
  · rintro ⟨⟨q, hq, v, rfl⟩, hbox⟩
    exact ⟨q, ⟨hq.1, hbox⟩, v, rfl⟩

/-- **The intervals of a direction can be moved** when the times from this direction on are
independent everywhere: a path of framed bordisms leads to the bordisms with other intervals
selected. -/
theorem exists_edge (h : ∀ i, e i = OrderHom.id ∨ X.IsIdle i) : ∃ p : FramedTuple m k 1,
    p.spatial (OrderHom.const (Fin 1) (0 : Fin 2)) = X.framed ∧
      p.spatial (OrderHom.const (Fin 1) (1 : Fin 2)) = X.framed.reindex e := by
  have key : ∀ j : Fin 2, (OrderHom.const (Fin 2) (0 : Fin 1) ∘ OrderHom.const (Fin 1) j :
      Fin 1 → Fin 1) = id := fun j => Subsingleton.elim _ _
  have hG : ∀ (j : Fin 2) (G : Set (FramedGraph 0)),
      GraphInf.map (OrderHom.const (Fin 1) j) ⁻¹'
        (GraphInf.map (OrderHom.const (Fin 2) (0 : Fin 1)) ⁻¹' G) = G := fun j G => by
    ext z
    change GraphInf.map _ (GraphInf.map _ z) ∈ G ↔ z ∈ G
    rw [← GraphInf.map_comp, key, GraphInf.map_id]
  have hI : ∀ (j : Fin 2) i, ((X.I i).spatial (OrderHom.const (Fin 2) (0 : Fin 1))).spatial
      (OrderHom.const (Fin 1) j) = X.I i := fun j i => by
    rw [← IntSimplex.spatial_comp, key, IntSimplex.spatial_id]
  have hM : ∀ (j : Fin 2) i, ((X.move e h).I i).spatial (OrderHom.const (Fin 1) j) =
      IntSimplex.conv (fun _ => ![0, 1] j) (X.I i) ((X.I i).reindex (e i)) := fun j i =>
    (IntSimplex.conv_spatial _ _ _ _).trans (congrArg₂ _ (hI j i)
      (congrArg (fun A => A.reindex (e i)) (hI j i)))
  have hM₀ : (fun i => ((X.move e h).I i).spatial (OrderHom.const (Fin 1) (0 : Fin 2))) = X.I :=
    funext fun i => (hM 0 i).trans (IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  have hM₁ : (fun i => ((X.move e h).I i).spatial (OrderHom.const (Fin 1) (1 : Fin 2))) =
      fun i => (X.I i).reindex (e i) :=
    funext fun i => (hM 1 i).trans (IntSimplex.conv_eq_right (fun _ => rfl) _ _)
  have hβ : ∀ (j : Fin 2) β, GraphInf.map (OrderHom.const (Fin 1) j) ⁻¹'
      (X.move e h).framed.1.2 β = X.framed.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
        ((X.move e h).I i).spatial (OrderHom.const (Fin 1) j)} := fun j β => by
    rw [framed_move, Set.preimage_inter, hG]
    rfl
  refine ⟨(X.move e h).framed, Subtype.ext (Prod.ext hM₀ (funext fun β => ?_)),
    Subtype.ext (Prod.ext hM₁ (funext fun β => ?_))⟩
  · refine (hβ 0 β).trans ?_
    rw [hM₀]
    exact congrArg (fun p : FramedTuple m k 0 => p.1.2 β) X.framed.reindex_id
  · refine (hβ 1 β).trans ?_
    rw [hM₁]
    rfl

end FlatTuple

end Supplements
