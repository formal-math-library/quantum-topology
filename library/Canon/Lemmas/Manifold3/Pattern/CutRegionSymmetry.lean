/-
The symmetries of the children of a cut region.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionTree

/-!
# Symmetries of the children of a cut region

The sign of the children is invariant, and the stabiliser of a new face is abelian: that of a face
of the region is trivial and that of a line moves its positions along the boundary.

## Main results

* `Manifold3.Pattern.CutRegion.childSign_smul`.
* `Manifold3.Pattern.CutRegion.stabiliser_comm`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The action on labels and faces of the region. -/
def baseMap (g : G) : (F ⊕ L) ⊕ S.region.Face → (F ⊕ L) ⊕ S.region.Face :=
  Sum.map (Sum.map (g • ·) (g • ·)) (S.region.faceHom g)

/-- The action on labels and faces is an action. -/
theorem baseMap_inv_baseMap (g : G) (a : (F ⊕ L) ⊕ S.region.Face) :
    S.baseMap g⁻¹ (S.baseMap g a) = a := by
  obtain (u | l) | p := a <;> simp [baseMap]

/-- The view on the surfaces moves with the face. -/
theorem base_smul (g : G) (a : σ.Kept ⊕ S.New) :
    S.base (Sum.map (g • ·) (g • ·) a) = S.baseMap g (S.base a) := by
  obtain k | ⟨l | p, s⟩ := a <;> rfl

/-- The orientation of the fine pattern is invariant. -/
theorem facePositive_map (g : G) {p q r : S.region.Face} (h : S.facePositive p q r) :
    S.facePositive (S.region.faceHom g p) (S.region.faceHom g q) (S.region.faceHom g r) :=
  finePositive_map S.region.fineRegion.act S.region.fineRegion.act_mem
    (fun g {_ _ _} h => finePositive_map S.region.subdivide.act S.region.subdivide.act_mem
      (fun g {_ _ _} h => finePositive_map S.region.act S.region.act_mem S.positive_act g h) g h)
    g h

/-- Positive triples on the surfaces stay positive. -/
theorem positiveAt_map (g : G) {a b c : (F ⊕ L) ⊕ S.region.Face} (h : S.PositiveAt a b c) :
    S.PositiveAt (S.baseMap g a) (S.baseMap g b) (S.baseMap g c) := by
  rcases a with t | p <;> rcases b with t' | q <;> rcases c with t'' | r <;>
    simp only [PositiveAt] at h
  · obtain ⟨x, rfl, rfl, rfl⟩ := h
    exact ⟨S.region.fineRegion.actDouble g x, by rw [← S.actDouble_next, S.faceBoundary_map],
      S.faceLabel_map g x, by rw [← S.actDouble_next, S.faceLabel_map]⟩
  · obtain ⟨x, rfl, rfl, rfl⟩ := h
    exact ⟨S.region.fineRegion.actDouble g x, by rw [← S.actDouble_next, S.faceBoundary_map],
      S.faceBoundary_map g x, S.faceLabel_map g x⟩
  · exact S.facePositive_map g h

/-- The sign on the surfaces is invariant. -/
theorem surfaceSign_map (g : G) (a b c : (F ⊕ L) ⊕ S.region.Face) :
    S.surfaceSign (S.baseMap g a) (S.baseMap g b) (S.baseMap g c) = S.surfaceSign a b c := by
  have key : ∀ a b c, S.PositiveAt (S.baseMap g a) (S.baseMap g b) (S.baseMap g c) ↔
      S.PositiveAt a b c := fun a b c =>
    ⟨fun h => by simpa only [S.baseMap_inv_baseMap] using S.positiveAt_map g⁻¹ h,
      S.positiveAt_map g⟩
  unfold surfaceSign
  classical
  exact if_congr (or_congr (key a b c) (or_congr (key b c a) (key c a b))) rfl rfl

/-- **The sign of the children is invariant** if that of the parent is. -/
theorem childSign_smul {s : F → F → F → SignType}
    (hs : ∀ (g : G) u v w, D.Adj u v → D.Adj v w → D.Adj w u →
      s (g • u) (g • v) (g • w) = s u v w)
    (g : G) {a b c : σ.Kept ⊕ S.New} (hab : S.newFaces.childAdj.Adj a b)
    (hbc : S.newFaces.childAdj.Adj b c) (hca : S.newFaces.childAdj.Adj c a) :
    S.childSign s (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b)
      (Sum.map (g • ·) (g • ·) c) = S.childSign s a b c := by
  have hmap := fun a b c => S.surfaceSign_map g (S.base a) (S.base b) (S.base c)
  simp only [← S.base_smul] at hmap
  rcases a with k | n
  · rcases b with k' | n
    · rcases c with k'' | n
      · exact hs g _ _ _ (S.newFaces.childAdj_inl_inl.1 hab).2
          (S.newFaces.childAdj_inl_inl.1 hbc).2 (S.newFaces.childAdj_inl_inl.1 hca).2
      · exact congrArg (S.sideSign n * ·) (hmap (.inl k) (.inl k') (.inr n))
    · exact congrArg (S.sideSign n * ·) (hmap (.inl k) (.inr n) c)
  · exact congrArg (S.sideSign n * ·) (hmap (.inr n) b c)

/-- Positions with the label and surface of a given one are its translates along the boundary. -/
theorem exists_zpow_next_eq {y z : S.region.Pos} (h : S.label y = S.label z)
    (hp : S.plane (S.region.bd y) = S.plane (S.region.bd z)) :
    ∃ i : ℤ, (S.region.next ^ i) y = z := by
  have hyz := S.connected_label y z h hp
  clear h hp
  induction hyz with
  | refl => exact ⟨0, rfl⟩
  | @tail a c _ hac ih =>
    obtain ⟨i, rfl⟩ := ih
    rcases hac.2 with e | e
    · exact ⟨1 + i, by rw [e, zpow_one_add]; rfl⟩
    · refine ⟨-1 + i, S.region.next.injective ?_⟩
      rw [← e, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      simp

/-- **The stabiliser of a new face is abelian.** -/
theorem stabiliser_comm (n : S.New) (g g' : G) (hg : g • n = n) (hg' : g' • n = n) :
    g * g' = g' * g := by
  obtain ⟨l | p, s⟩ := n
  · let n₀ : S.New := (.inl l, s)
    have move : ∀ {h : G}, h • n₀ = n₀ → ∃ i : ℤ,
        (S.region.next ^ i) (S.exists_line l).choose = S.region.actPos h (S.exists_line l).choose := by
      intro h e
      have hl : h • l = l := Sum.inl_injective (congrArg Prod.fst e)
      have hy := (S.exists_line l).choose_spec
      have hy' : S.label (S.region.actPos h (S.exists_line l).choose) = .inr l := by
        rw [S.label_act, hy, Sum.map_inr, hl]
      exact S.exists_zpow_next_eq (hy.trans hy'.symm) (S.plane_eq_of_line hy hy')
    obtain ⟨i, hi⟩ := move hg
    obtain ⟨j, hj⟩ := move hg'
    set y := (S.exists_line l).choose
    have hcomm : ∀ (h : G) (k : ℤ) z, S.region.actPos h ((S.region.next ^ k) z) =
        (S.region.next ^ k) (S.region.actPos h z) := fun h k z => by
      have : Commute (S.region.actPos h) S.region.next :=
        Equiv.ext fun z => S.region.actPos_next h z
      exact Equiv.congr_fun (this.zpow_right k) z
    have e : S.region.actPos (g * g') y = S.region.actPos (g' * g) y := by
      simp only [map_mul, Equiv.Perm.mul_apply, ← hj, hcomm, ← hi]
      simp only [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
    refine mul_inv_eq_one.1 (S.region.free _ (S.region.act (g' * g) (S.region.bd y)) ?_)
    rw [map_mul _ (g * g'), Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, ← S.region.bd_actPos, e, S.region.bd_actPos]
  · let n₀ : S.New := (.inr p, s)
    have free : ∀ {h : G}, h • n₀ = n₀ → h = 1 := fun e =>
      S.region.fineRegion.subdivide.free _ p (Sum.inr_injective (congrArg Prod.fst e))
    rw [free hg, free hg']

end CutRegion

end Manifold3.Pattern

end
