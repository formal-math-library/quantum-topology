/-
Naturality of the Stiefel–Whitney classes for the pull-back of a vector bundle.
-/
import Canon.Lemmas.RelativeCohomology.TotalStiefelWhitney
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The Stiefel–Whitney classes of a pull-back

Let `E` be a real vector bundle over `B` and `g : B' → B` a continuous map.  The pull-back
bundle `g^* E` over `B'` has the fibre `E (g b')` over `b'`, and its total space maps to that of
`E` by the identity on every fibre.  This map pulls a fundamental cohomology class of `E` back
to one of `g^* E`, and the cup products and the Steenrod squares are natural, so the classes
`w_i` of `g^* E` are the pull-backs of the classes `w_i` of `E`, when both bundles have them.

## Main results

* `AlgebraicTopology.relativeCohomology.forget_map`: the forgetful homomorphism is natural.
* `Bundle.map_modTwoCupMap_of_cover`: the pull-back of `π^* x ∪ u` along a map of total spaces
  over a map `g` of the bases is `π^* (g^* x) ∪ f^* u`.
* `Bundle.pullbackLiftMap`: the map from the total space of `g^* E` to that of `E`.
* `Bundle.isModTwoFundamentalClass_map_pullbackLiftMap`: the pull-back of a fundamental
  cohomology class.
* `Bundle.IsStiefelWhitneyClass.eq_map_of_pullback`: naturality of the classes `w_i`.
-/

universe u v v₁ v₂ w

namespace AlgebraicTopology

/-- The forgetful homomorphism `H^n(X, S) → H^n(X)` commutes with the maps induced by a map of
pairs. -/
theorem relativeCohomology.forget_map (R : Type w) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (c : relativeCohomology R Y A T n) :
    relativeCohomology.forget R X A S n (relativeCohomology.map R A n f hf c) =
      singularCohomologyB.map R A n f (relativeCohomology.forget R Y A T n c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ φ => rfl

end AlgebraicTopology

open AlgebraicTopology AlgebraicTopology.relativeCohomology

namespace Bundle

section Cover

variable {B₁ B₂ : Type u} [TopologicalSpace B₁] [TopologicalSpace B₂] {F₁ : Type v₁}
  {F₂ : Type v₂} {E₁ : B₁ → Type u} {E₂ : B₂ → Type u}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

/-- **Naturality of the cup product with a class of the pair, over a map of the bases.**  For a
continuous map `f` of total spaces that covers a map `g` of the bases and maps nonzero vectors to
nonzero vectors, the pull-back of `π^* x ∪ u` along `f` is `π^* (g^* x) ∪ f^* u`. -/
theorem map_modTwoCupMap_of_cover {n : ℕ} (g : C(B₁, B₂))
    (f : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂)) (hproj : ∀ x, (f x).proj = g x.proj)
    (hf : Set.MapsTo f (deletedSpace F₁ E₁) (deletedSpace F₂ E₂))
    (u : relativeCohomology (ZMod 2) (TotalSpace F₂ E₂) (ZMod 2) (deletedSpace F₂ E₂) n) (k : ℕ)
    (x : relativeCohomology (ZMod 2) B₂ (ZMod 2) ∅ k) :
    map (ZMod 2) (ZMod 2) (k + n) f hf (modTwoCupMap F₂ E₂ u k x) =
      modTwoCupMap F₁ E₁ (map (ZMod 2) (ZMod 2) n f hf u) k
        (map (ZMod 2) (ZMod 2) k g (Set.mapsTo_empty _ _) x) := by
  change map (ZMod 2) (ZMod 2) (k + n) f hf
    (map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
      (mapsTo_id_union_right ∅ (deletedSpace F₂ E₂))
      (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
        (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
        (map (ZMod 2) (ZMod 2) k (projection F₂ E₂) (Set.mapsTo_empty _ _) x) u)) =
    map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
      (mapsTo_id_union_right ∅ (deletedSpace F₁ E₁))
      (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
        (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
        (map (ZMod 2) (ZMod 2) k (projection F₁ E₁) (Set.mapsTo_empty _ _)
          (map (ZMod 2) (ZMod 2) k g (Set.mapsTo_empty _ _) x))
        (map (ZMod 2) (ZMod 2) n f hf u))
  have h1 := map_map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id (TotalSpace F₂ E₂)) f
    (mapsTo_id_union_right ∅ (deletedSpace F₂ E₂)) hf
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) k (projection F₂ E₂) (Set.mapsTo_empty _ _) x) u)
    (fun _ hx => Or.inr (hf hx))
  have h2 := map_map (ZMod 2) (ZMod 2) (k + n) f (ContinuousMap.id (TotalSpace F₁ E₁))
    ((Set.mapsTo_empty _ _ : Set.MapsTo f ∅ ∅).union_union hf)
    (mapsTo_id_union_right ∅ (deletedSpace F₁ E₁))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) k (projection F₂ E₂) (Set.mapsTo_empty _ _) x) u)
    (fun _ hx => Or.inr (hf hx))
  rw [h1]
  refine h2.symm.trans ?_
  have hπ : (projection F₂ E₂).comp f = g.comp (projection F₁ E₁) := ContinuousMap.ext hproj
  rw [map_triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    f (Set.mapsTo_empty _ _) hf,
    map_map (ZMod 2) (ZMod 2) k (projection F₂ E₂) f (Set.mapsTo_empty _ _)
      (Set.mapsTo_empty _ _) _ (Set.mapsTo_empty _ _),
    LinearMap.congr_fun (relativeCohomology.map_congr (ZMod 2) (ZMod 2) k
      (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) hπ) x,
    ← map_map (ZMod 2) (ZMod 2) k g (projection F₁ E₁) (Set.mapsTo_empty _ _)
      (Set.mapsTo_empty _ _) x (Set.mapsTo_empty _ _)]

end Cover

section Lift

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] (F : Type v)
  (E : B → Type u) [TopologicalSpace (TotalSpace F E)] (g : C(B', B))

/-- The map from the total space of the pull-back `g^* E` of a bundle to the total space of `E`,
as a continuous map: the identity on every fibre. -/
def pullbackLiftMap : C(TotalSpace F ((g : B' → B) *ᵖ E), TotalSpace F E) :=
  ⟨Pullback.lift g, Pullback.continuous_lift F E g⟩

/-- The map from the pull-back of a bundle to the bundle maps nonzero vectors to nonzero
vectors. -/
theorem mapsTo_pullbackLiftMap [∀ b, AddCommMonoid (E b)] :
    Set.MapsTo (pullbackLiftMap F E g) (deletedSpace F ((g : B' → B) *ᵖ E))
      (deletedSpace F E) :=
  fun _ hx => hx

end Lift

section Pullback

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {n : ℕ} {F : Type v}
  {E : B → Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] (g : C(B', B))

/-- The pull-back of a fundamental cohomology class of a bundle `E` to the pull-back bundle
`g^* E` is a fundamental cohomology class: the fibre pairs of `g^* E` are fibre pairs of `E`. -/
theorem isModTwoFundamentalClass_map_pullbackLiftMap
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u) :
    IsModTwoFundamentalClass n F ((g : B' → B) *ᵖ E)
      (map (ZMod 2) (ZMod 2) n (pullbackLiftMap F E g) (mapsTo_pullbackLiftMap F E g) u) := by
  intro b h0
  exact hu (g b) ((map_map (ZMod 2) (ZMod 2) n (pullbackLiftMap F E g)
    (fiberInclusion F ((g : B' → B) *ᵖ E) b) (mapsTo_pullbackLiftMap F E g)
    (mapsTo_fiberInclusion F ((g : B' → B) *ᵖ E) b) u
    (mapsTo_fiberInclusion F E (g b))).symm.trans h0)

/-- **Naturality of the Stiefel–Whitney classes.**  If `x` is the class `w_i` of a bundle `E`
over `B` and `x'` the class `w_i` of its pull-back `g^* E` along a map `g : B' → B`, then
`x' = g^* x`. -/
theorem IsStiefelWhitneyClass.eq_map_of_pullback {i : ℕ}
    {x : singularCohomologyB (ZMod 2) B (ZMod 2) i}
    {x' : singularCohomologyB (ZMod 2) B' (ZMod 2) i} (h : IsStiefelWhitneyClass n F E i x)
    (h' : IsStiefelWhitneyClass n F ((g : B' → B) *ᵖ E) i x') :
    x' = singularCohomologyB.map (ZMod 2) (ZMod 2) i g x := by
  obtain ⟨u, y, hu, -, hy, -, rfl⟩ := h
  obtain ⟨u', y', -, huniq', -, hyuniq', rfl⟩ := h'
  have hu' := huniq' _ (isModTwoFundamentalClass_map_pullbackLiftMap g hu)
  have key : modTwoCupMap F ((g : B' → B) *ᵖ E) u' i
      (map (ZMod 2) (ZMod 2) i g (Set.mapsTo_empty _ _) y) =
      steenrodSq i (deletedSpace F ((g : B' → B) *ᵖ E)) (Nat.add_comm n i) u' := by
    rw [← hu', ← map_modTwoCupMap_of_cover g (pullbackLiftMap F E g) (fun _ => rfl)
      (mapsTo_pullbackLiftMap F E g) u i y, hy,
      map_steenrodSq i (Nat.add_comm n i) (pullbackLiftMap F E g) (mapsTo_pullbackLiftMap F E g)]
  rw [← hyuniq' _ key, forget_map]

end Pullback

end Bundle
