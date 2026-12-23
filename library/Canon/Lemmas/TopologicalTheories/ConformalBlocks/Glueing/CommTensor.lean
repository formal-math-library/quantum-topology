/-
Tensors put at two pairs of points, and forms sewn from them.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing

/-!
# Tensors at two pairs of points

Two tensors of pairs of factors are put at two disjoint pairs of points into a pure tensor, in
either order.  A form which is sewn at a parameter from forms of the surface which is glued takes
on a tensor put at one pair the sum of the values of those forms on the tensors put at two.

## Main definitions

* `FarTopology.ConformalBlocks.insertTwoPairs`: the tensor put at two pairs.

## Main results

* `FarTopology.ConformalBlocks.insertTwoPairs_comm`: the order does not matter.
* `FarTopology.ConformalBlocks.insertTwoPairs_map`: a map of the factors acts factor by factor.
* `FarTopology.ConformalBlocks.IsSewnAt.hasSum_insertPair`: the sum.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Insert

variable {ι : Type*} [DecidableEq ι] {H H' : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] [∀ i, AddCommGroup (H' i)] [∀ i, Module ℂ (H' i)] {i j k l : ι}

/-- A pure tensor put at two indices. -/
theorem insertPair_tmul (hij : i ≠ j) (u : ∀ n, H n) (a : H i) (b : H j) :
    insertPair hij u (a ⊗ₜ b) =
      PiTensorProduct.tprod ℂ (Function.update (Function.update u i a) j b) :=
  rfl

/-- The tensor put at a pair is additive in the other factors. -/
theorem insertPair_update_add (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : ∀ n, H n)
    (x y : H k) :
    insertPair hij (Function.update u k (x + y)) =
      insertPair hij (Function.update u k x) + insertPair hij (Function.update u k y) := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.add_apply, insertPair_tmul, Function.update_comm hki,
    Function.update_comm hkj, MultilinearMap.map_update_add]

/-- The tensor put at a pair is homogeneous in the other factors. -/
theorem insertPair_update_smul (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : ∀ n, H n) (r : ℂ)
    (x : H k) :
    insertPair hij (Function.update u k (r • x)) =
      r • insertPair hij (Function.update u k x) := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.smul_apply, insertPair_tmul, Function.update_comm hki,
    Function.update_comm hkj, MultilinearMap.map_update_smul]

/-- The conditions on two pairs of indices: all four are different. -/
abbrev PairsDisjoint (i j k l : ι) : Prop :=
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

/-- Two tensors of pairs of factors, put at two disjoint pairs of indices into a pure tensor: the
first at `(i, j)` and the second at `(k, l)`. -/
def insertTwoPairs (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l) (u : ∀ n, H n) :
    H i ⊗[ℂ] H j →ₗ[ℂ] H k ⊗[ℂ] H l →ₗ[ℂ] ⨂[ℂ] n, H n :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b => insertPair hkl (Function.update (Function.update u i a) j b))
    (fun a a' b => by
      simp only [Function.update_comm hij, insertPair_update_add hkl hd.1 hd.2.1])
    (fun r a b => by
      simp only [Function.update_comm hij, insertPair_update_smul hkl hd.1 hd.2.1])
    (fun a b b' => insertPair_update_add hkl hd.2.2.1 hd.2.2.2 _ _ _)
    (fun r a b => insertPair_update_smul hkl hd.2.2.1 hd.2.2.2 _ _ _)

/-- Pure tensors put at two pairs. -/
theorem insertTwoPairs_tmul (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l)
    (u : ∀ n, H n) (a : H i) (b : H j) (x : H k) (y : H l) :
    insertTwoPairs hij hkl hd u (a ⊗ₜ b) (x ⊗ₜ y) =
      PiTensorProduct.tprod ℂ (Function.update (Function.update
        (Function.update (Function.update u i a) j b) k x) l y) :=
  rfl

/-- **The order of the pairs does not matter.** -/
theorem insertTwoPairs_comm (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l)
    (hd' : PairsDisjoint k l i j) (u : ∀ n, H n) :
    (insertTwoPairs hij hkl hd u).flip = insertTwoPairs hkl hij hd' u := by
  refine TensorProduct.ext' fun x y => TensorProduct.ext' fun a b => ?_
  rw [LinearMap.flip_apply, insertTwoPairs_tmul, insertTwoPairs_tmul]
  simp only [Function.update_comm hd.1, Function.update_comm hd.2.1, Function.update_comm hd.2.2.1,
    Function.update_comm hd.2.2.2]

/-- **A map of each factor acts on tensors put at two pairs factor by factor.** -/
theorem insertTwoPairs_map (hij : i ≠ j) (hkl : k ≠ l) (hd : PairsDisjoint i j k l)
    (f : ∀ n, H n →ₗ[ℂ] H' n) (u : ∀ n, H n) (A : H i ⊗[ℂ] H j) (B : H k ⊗[ℂ] H l) :
    PiTensorProduct.map f (insertTwoPairs hij hkl hd u A B) =
      insertTwoPairs hij hkl hd (fun n => f n (u n)) (TensorProduct.map (f i) (f j) A)
        (TensorProduct.map (f k) (f l) B) := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A A' hA hA' => simp [map_add, hA, hA']
  | tmul a b =>
    induction B using TensorProduct.induction_on with
    | zero => simp
    | add B B' hB hB' => simp [map_add, hB, hB']
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, insertTwoPairs_tmul, insertTwoPairs_tmul,
        PiTensorProduct.map_tprod]
      congr 1
      funext n
      simp only [Function.apply_update (fun n => f n)]

end Insert

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The sewing tensor is the sewing element, read at `p` and `q`, put there. -/
def sewingElementAt (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ) :
    slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) (Sum.inl p)) ⊗[ℂ]
      slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) (Sum.inl q)) :=
  TensorProduct.map (moduleCast hN (congrArg LevelLabel.weight (G.label_left l μ).symm)).toLinearMap
    (moduleCast hN (congrArg LevelLabel.weight (G.label_right l μ).symm)).toLinearMap (γ μ d)

/-- The sewing tensor in these terms. -/
theorem sewingTensor_eq (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    haveI : DecidableEq (PointIndex S m) := Classical.decEq _
    sewingTensor G γ l μ d u =
      insertPair (fun h => G.isGlueingMap.1 (Sum.inl_injective h)) u
        (sewingElementAt G γ l μ d) :=
  rfl

variable {a b : S.points} {a' b' : S'.points}

/-- The tensor of two points of the glued surface, read at the points under them. -/
def underPair (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
    (ha : G.collapse a' = a) (hb : G.collapse b' = b) :
    slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl a')) ⊗[ℂ]
      slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl b')) →ₗ[ℂ]
    slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) (Sum.inl a)) ⊗[ℂ]
      slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) (Sum.inl b)) :=
  TensorProduct.map
    (moduleCast hN (congrArg LevelLabel.weight (G.label_collapse l μ a' a ha))).symm.toLinearMap
    (moduleCast hN (congrArg LevelLabel.weight (G.label_collapse l μ b' b hb))).symm.toLinearMap

/-- Two points of the glued surface over points `a ≠ b` make with the glued pair two disjoint
pairs. -/
theorem pairsDisjoint_of_collapse (G : S.Glueing p q g S') (ha : G.collapse a' = a)
    (hb : G.collapse b' = b) :
    PairsDisjoint (Sum.inl a : PointIndex S m) (Sum.inl b) (Sum.inl p) (Sum.inl q) := by
  have key : ∀ (y : S'.points) (x : S.points), G.collapse y = x → x ≠ p ∧ x ≠ q := fun y x h =>
    ⟨fun hx => ((G.mem_points_iff y).1 y.2).1 <| by
      by_contra hy
      exact G.bijOn_collapse.mapsTo hy (by rw [h, hx]; exact Set.mem_insert _ _),
    fun hx => G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1
      (by rw [h, hx]; exact Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.intro (key a' a ha) (key b' b hb)
  exact ⟨fun h => h1 (Sum.inl_injective h), fun h => h2 (Sum.inl_injective h),
    fun h => h3 (Sum.inl_injective h), fun h => h4 (Sum.inl_injective h)⟩

variable {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h : ℂ → ℂ} {t : ℝ}
  {l : S'.points → LevelLabel hN K} {c : PointedCurve S m}
  {Φ : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l))}
  {Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))}

attribute [local instance 2000] Classical.decEq in
/-- **A sewn form on a tensor put at a pair** is the sum of the values of the forms it is sewn
from on the tensors put at the two pairs. -/
theorem IsSewnAt.hasSum_insertPair (H : IsSewnAt G γ h t l c Φ Ψ) {c' : PointedCurve S' m}
    (hpl : PointedCurve.IsPlumbed G c t c') (ha : G.collapse a' = a) (hb : G.collapse b' = b)
    (hab : (Sum.inl a' : PointIndex S' m) ≠ Sum.inl b')
    (hab' : (Sum.inl a : PointIndex S m) ≠ Sum.inl b)
    {u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)}
    {u : ∀ μ i, slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    (hu : ∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
          u' (Sum.inl y))
    (hk : ∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k))
    (T : slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl a')) ⊗[ℂ]
      slModule hN (pointWeight (m := m) hN
        (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl b'))) :
    HasSum (fun i : LevelLabel hN K × ℕ => sewingCoefficient h i.1.weight t i.2 * Ψ i.1 m c
        (insertTwoPairs hab' (fun e => G.isGlueingMap.1 (Sum.inl_injective e))
          (pairsDisjoint_of_collapse G ha hb) (u i.1) (underPair G l i.1 ha hb T)
          (sewingElementAt G γ l i.1 i.2)))
      (Φ m c' (insertPair hab u' T)) := by
  induction T using TensorProduct.induction_on with
  | zero =>
    erw [map_zero]
    refine hasSum_zero.congr_fun fun i => ?_
    erw [map_zero]
    exact mul_zero _
  | add T T' hT hT' =>
    erw [map_add, map_add]
    refine (hT.add hT').congr_fun fun i => ?_
    erw [map_add, map_add, LinearMap.add_apply, map_add, mul_add]
  | tmul x y =>
    erw [insertPair_tmul]
    have hinj : ∀ (z z' : S'.points) (w : S.points), G.collapse z = w → G.collapse z' = w →
        z = z' := fun z z' w h1 h2 => Subtype.ext (G.bijOn_collapse.injOn
      ((G.mem_points_iff _).1 z.2).1 ((G.mem_points_iff _).1 z'.2).1 (h1.trans h2.symm))
    refine (H c' hpl _ (fun μ => Function.update (Function.update (u μ) (Sum.inl a)
      ((moduleCast hN (congrArg LevelLabel.weight (G.label_collapse l μ a' a ha))).symm x))
      (Sum.inl b) ((moduleCast hN
        (congrArg LevelLabel.weight (G.label_collapse l μ b' b hb))).symm y))
      (fun μ z w hw => ?_) fun μ k => ?_).congr_fun fun i => ?_
    · by_cases hzb : z = b'
      · subst hzb
        obtain rfl : w = b := Subtype.ext (hw.symm.trans hb)
        erw [Function.update_self, Function.update_self]
        exact LinearEquiv.apply_symm_apply _ _
      have hwb : w ≠ b := fun e => hzb (hinj _ _ _ (e ▸ hw) hb)
      erw [Function.update_of_ne (fun e => hwb (Sum.inl_injective e)),
        Function.update_of_ne (fun e => hzb (Sum.inl_injective e))]
      by_cases hza : z = a'
      · subst hza
        obtain rfl : w = a := Subtype.ext (hw.symm.trans ha)
        erw [Function.update_self, Function.update_self]
        exact LinearEquiv.apply_symm_apply _ _
      have hwa : w ≠ a := fun e => hza (hinj _ _ _ (e ▸ hw) ha)
      erw [Function.update_of_ne (fun e => hwa (Sum.inl_injective e)),
        Function.update_of_ne (fun e => hza (Sum.inl_injective e))]
      exact hu μ z w hw
    · erw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl,
        Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hk μ k
    · simp only [sewnTerm, sewingTensor_eq, underPair]
      rfl

end FarTopology.ConformalBlocks

end
