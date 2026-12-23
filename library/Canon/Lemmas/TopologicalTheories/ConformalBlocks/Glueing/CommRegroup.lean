/-
Tensors of sewing at two pairs of points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRelabel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommTensor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapTensor

/-!
# Double sewing

The tensors of double sewing put the sewing elements of both glueings at the two pairs of points
of the surface which is glued.  They do not depend on the order of the two glueings.

## Main definitions

* `FarTopology.ConformalBlocks.IsUnder`: compatible tensors of one label.
* `FarTopology.ConformalBlocks.doubleTensor`: the tensors.

## Main results

* `FarTopology.ConformalBlocks.moduleCast_eq_of_isUnder`: the two orders agree off the pairs.
* `FarTopology.ConformalBlocks.relabelTensor_doubleTensor`: the order does not matter.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB BordismB.MarkedSurface CFT

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Insert

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] {i j k l : ι}

/-- Tensors put at two pairs depend only on the other factors. -/
theorem insertTwoPairs_congr (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l)
    {u u' : ∀ n, H n} (h : ∀ n, n ≠ i → n ≠ j → n ≠ k → n ≠ l → u n = u' n) :
    insertTwoPairs hij hkl hd u = insertTwoPairs hij hkl hd u' := by
  refine TensorProduct.ext' fun a b => TensorProduct.ext' fun x y => ?_
  rw [insertTwoPairs_tmul, insertTwoPairs_tmul]
  congr 1
  funext n
  simp only [Function.update]
  split_ifs <;> first | rfl | exact h n ‹_› ‹_› ‹_› ‹_›

/-- Maps of the factors carry tensors put at two pairs in one order to those in the other. -/
theorem map_insertTwoPairs_eq {H' : ι → Type*} [∀ i, AddCommGroup (H' i)] [∀ i, Module ℂ (H' i)]
    (f : ∀ n, H n →ₗ[ℂ] H' n) (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l)
    (hd' : PairsDisjoint k l i j) {v : ∀ n, H n} {u : ∀ n, H' n}
    (hv : ∀ n, n ≠ i → n ≠ j → n ≠ k → n ≠ l → f n (v n) = u n)
    {A : H i ⊗[ℂ] H j} {B : H k ⊗[ℂ] H l} {A' : H' i ⊗[ℂ] H' j} {B' : H' k ⊗[ℂ] H' l}
    (hA : TensorProduct.map (f i) (f j) A = A') (hB : TensorProduct.map (f k) (f l) B = B') :
    PiTensorProduct.map f (insertTwoPairs hij hkl hd v A B) =
      insertTwoPairs hkl hij hd' u B' A' := by
  rw [insertTwoPairs_map, hA, hB, insertTwoPairs_congr hij hkl hd hv,
    ← insertTwoPairs_comm hkl hij hd' hd, LinearMap.flip_apply]

end Insert

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The inverse of a cast is the cast back. -/
theorem moduleCast_symm_eq {w w' : Weight N K} (h : w = w') :
    (moduleCast hN h).symm = moduleCast hN h.symm := by
  subst h
  rfl

variable {m : ℕ}

/-- The tensor `u` of the surface which is glued agrees with `u'` off the pair. -/
def IsUnder {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
    (u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S' l)) i))
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G.label l μ))) i)) : Prop :=
  (∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
    moduleCast hN
      (w' := pointWeight (m := m) hN (labelWeight (Labeled.mk S' l)) (Sum.inl y))
      (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u (Sum.inl x)) =
        u' (Sum.inl y)) ∧
  ∀ k, u (Sum.inr k) = u' (Sum.inr k)

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- The points under two different points of the glued surface are different. -/
theorem inl_ne_inl_of_collapse (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) :
    (Sum.inl a : PointIndex S m) ≠ Sum.inl b := fun e =>
  G₁₂.isGlueingMap.1 <| Subtype.ext <| G₁.bijOn_collapse.injOn ((G₁.mem_points_iff _).1 a₁.2).1
    ((G₁.mem_points_iff _).1 b₁.2).1
    (ha.trans ((congrArg Subtype.val (Sum.inl_injective e)).trans hb.symm))

attribute [local instance 2000] Classical.decEq

/-- The tensor of degrees `i.1` of the node of `G₁₂` and `i.2` of that of `G₁`, put into `u`. -/
def doubleTensor (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (γ : SewingFamily hN K)
    (l : S₁₂.points → LevelLabel hN K) (ν μ : LevelLabel hN K) (i : ℤ × ℤ)
    (u : ∀ n, slModule hN (pointWeight (m := m) hN
      (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) n)) :
    StateSpace hN (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) m :=
  insertTwoPairs (inl_ne_inl_of_collapse G₁ G₁₂ ha hb)
    (fun e => G₁.isGlueingMap.1 (Sum.inl_injective e)) (pairsDisjoint_of_collapse G₁ ha hb) u
    (underPair G₁ (G₁₂.label l ν) μ ha hb (sewingElementAt G₁₂ γ l ν i.1))
    (sewingElementAt G₁ γ (G₁₂.label l ν) μ i.2)

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {l : S₁₂.points → LevelLabel hN K} {γ : SewingFamily hN K}

/-- Tensors under one tensor in the two orders agree off the two pairs. -/
theorem moduleCast_eq_of_isUnder (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    {ν μ : LevelLabel hN K}
    (hlab : ∀ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    {u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S₁₂ l)) i)}
    {u₁ : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S₁ (G₁₂.label l ν))) i)}
    {u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) i)}
    {u₂ : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S₂ (G₂₁.label l μ))) i)}
    {v : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G₂.label (G₂₁.label l μ) ν))) i)}
    (h₁₂ : IsUnder G₁₂ l ν u' u₁) (h₁ : IsUnder G₁ (G₁₂.label l ν) μ u₁ u)
    (h₂₁ : IsUnder G₂₁ l μ u' u₂) (h₂ : IsUnder G₂ (G₂₁.label l μ) ν u₂ v) (n : PointIndex S m)
    (hna : n ≠ Sum.inl a) (hnb : n ≠ Sum.inl b) (hnp : n ≠ Sum.inl p) (hnq : n ≠ Sum.inl q) :
    moduleCast hN (pointWeight_relabel hlab n) (v n) = u n := by
  rcases n with x | k
  · obtain ⟨z, hz, hzx⟩ := G₁.bijOn_collapse.surjOn
      (show (x : S.surface.carrier) ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _)
        from by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun e => hnp (congrArg Sum.inl (Subtype.ext e)),
            fun e => hnq (congrArg Sum.inl (Subtype.ext e))⟩)
    let z₁ : S₁.points := ⟨z, (G₁.mem_points_iff z).2 ⟨hz, hzx ▸ x.2⟩⟩
    obtain ⟨y, hy, hyz⟩ := G₁₂.bijOn_collapse.surjOn
      (show z ∈ ({(a₁ : S₁.surface.carrier), (b₁ : S₁.surface.carrier)}ᶜ : Set _) from by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor <;> rintro rfl
        · exact hna (congrArg Sum.inl (Subtype.ext (hzx.symm.trans ha)))
        · exact hnb (congrArg Sum.inl (Subtype.ext (hzx.symm.trans hb))))
    let y' : S₁₂.points := ⟨y, (G₁₂.mem_points_iff y).2 ⟨hy, hyz ▸ z₁.2⟩⟩
    let w : S₂.points :=
      ⟨G₂₁.collapse y, ((G₂₁.mem_points_iff _).1 y'.2).2⟩
    have hw : G₂.collapse w = x := by
      rw [← hzx, ← hyz]
      exact (hG y hy (hyz ▸ hz)).symm
    have e₁ := h₁₂.1 y' z₁ hyz
    have e₂ := h₁.1 z₁ x hzx
    have e₃ := h₂₁.1 y' w rfl
    have e₄ := h₂.1 w x hw
    rw [← e₂] at e₁
    rw [← e₄, ← e₁] at e₃
    erw [moduleCast_trans, moduleCast_trans] at e₃
    apply (moduleCast hN ((congrArg LevelLabel.weight
      (G₁.label_collapse (G₁₂.label l ν) μ z₁ x hzx)).trans (congrArg LevelLabel.weight
        (G₁₂.label_collapse l ν y' z₁ hyz)))).injective
    erw [moduleCast_trans]
    exact e₃
  · erw [h₂.2 k, h₂₁.2 k, h₁.2 k, h₁₂.2 k]
    rfl

/-- **The double tensors do not depend on the order.** -/
theorem relabelTensor_doubleTensor (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hp : G₂.collapse p₂ = p) (hq : G₂.collapse q₂ = q)
    {ν μ : LevelLabel hN K}
    (hlab : ∀ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    {u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) i)}
    {v : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G₂.label (G₂₁.label l μ) ν))) i)}
    (hv : ∀ n, n ≠ Sum.inl a → n ≠ Sum.inl b → n ≠ Sum.inl p → n ≠ Sum.inl q →
      moduleCast hN (pointWeight_relabel hlab n) (v n) = u n) (i j : ℤ) :
    relabelTensor hlab (doubleTensor G₂ G₂₁ hp hq γ l μ ν (i, j) v) =
      doubleTensor G₁ G₁₂ ha hb γ l ν μ (j, i) u := by
  have hd' := pairsDisjoint_of_collapse (m := m) G₁ ha hb
  have hd : PairsDisjoint (Sum.inl p : PointIndex S m) (Sum.inl q) (Sum.inl a) (Sum.inl b) :=
    pairsDisjoint_of_collapse (m := m) G₂ hp hq
  refine map_insertTwoPairs_eq (fun n => (moduleCast hN (pointWeight_relabel hlab n)).toLinearMap)
    _ _ hd hd' (fun n h1 h2 h3 h4 => hv n h3 h4 h1 h2) ?_ ?_
  · simp only [underPair, sewingElementAt, moduleCast_symm_eq]
    erw [map_moduleCast_trans, map_moduleCast_trans]
    rfl
  · simp only [underPair, sewingElementAt, moduleCast_symm_eq]
    erw [map_moduleCast_trans, map_moduleCast_trans]
    rfl

end FarTopology.ConformalBlocks

end
