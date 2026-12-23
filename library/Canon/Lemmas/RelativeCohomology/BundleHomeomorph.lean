/-
The Stiefel–Whitney classes of two vector bundles with homeomorphic pairs of total space and
deleted space over the base are the same.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.TotalStiefelWhitney

/-!
# Invariance of the Stiefel–Whitney classes under homeomorphisms of the total spaces

Let `E₁` and `E₂` be two real vector bundles over the same base `B`, with any model fibres, and
let `Φ` be a homeomorphism of their total spaces that commutes with the projections and sends
the zero vectors, and only them, to zero vectors.  Then `Φ` is a homeomorphism of the pairs
`(E₁, E₁ ∖ 0) → (E₂, E₂ ∖ 0)` over `B`; the pull-back along `Φ` matches the fundamental
cohomology classes modulo 2, the maps `x ↦ π^* x ∪ u` and the Steenrod squares, and the two
bundles have the same Stiefel–Whitney classes.  In particular isomorphic vector bundles have the
same total Stiefel–Whitney class.

## Main results

* `Bundle.map_modTwoCupMap`: the pull-back of `π^* x ∪ u` along a map of total spaces over the
  base is `π^* x ∪ f^* u`.
* `Bundle.isModTwoFundamentalClass_map_iff`: the pull-back of a class is a fundamental
  cohomology class of the first bundle exactly when the class is one of the second bundle.
* `Bundle.isStiefelWhitneyClass_iff_of_homeomorph`,
  `Bundle.isTotalStiefelWhitneyClass_iff_of_homeomorph`: the two bundles have the same
  Stiefel–Whitney classes and, when their model fibres have the same finite dimension, the
  same total Stiefel–Whitney class.
-/

universe u v w v₁ v₂

namespace AlgebraicTopology

/-- The pull-backs of relative classes along two maps of pairs whose composite is the identity
compose to the identity. -/
theorem relativeCohomology.map_map_of_comp_eq_id (R : Type w) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (g : C(Y, X)) (hf : Set.MapsTo f S T)
    (hg : Set.MapsTo g T S) (h : f.comp g = ContinuousMap.id Y)
    (c : relativeCohomology R Y A T n) :
    relativeCohomology.map R A n g hg (relativeCohomology.map R A n f hf c) = c := by
  have h1 : Set.MapsTo (f.comp g) T T := fun _ hx => hf (hg hx)
  have h2 : Set.MapsTo (ContinuousMap.id Y) T T := fun _ hx => hx
  rw [relativeCohomology.map_map R A n f g hf hg c h1]
  exact (LinearMap.congr_fun (relativeCohomology.map_congr R A n h1 h2 h) c).trans
    (LinearMap.congr_fun (relativeCohomology.map_id R A T n h2) c)

end AlgebraicTopology

open AlgebraicTopology AlgebraicTopology.relativeCohomology

namespace Bundle

variable {B : Type u} [TopologicalSpace B] {F₁ : Type v₁} {F₂ : Type v₂} {E₁ E₂ : B → Type u}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

omit [NormedSpace ℝ F₁] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [VectorBundle ℝ F₁ E₁] [NormedSpace ℝ F₂] [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [VectorBundle ℝ F₂ E₂] in
/-- A continuous map of total spaces that commutes with the projections restricts, over every
point of the base, to a continuous map of the fibres. -/
theorem exists_fiberMap (f : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂))
    (hproj : ∀ x, (f x).proj = x.proj) (b : B) :
    ∃ ψ : C(E₁ b, E₂ b), ∀ v, f ⟨b, v⟩ = ⟨b, ψ v⟩ := by
  have h : ∀ v : E₁ b, ∃ w : E₂ b, f ⟨b, v⟩ = ⟨b, w⟩ := by
    intro v
    have hv := hproj ⟨b, v⟩
    generalize f ⟨b, v⟩ = y at hv
    obtain ⟨b', w⟩ := y
    obtain rfl : b' = b := hv
    exact ⟨w, rfl⟩
  choose ψ hψ using h
  refine ⟨⟨ψ, (FiberBundle.totalSpaceMk_isInducing F₂ E₂ b).continuous_iff.2 ?_⟩, hψ⟩
  have hcomp : (TotalSpace.mk b : E₂ b → TotalSpace F₂ E₂) ∘ ψ = fun v => f ⟨b, v⟩ :=
    funext fun v => (hψ v).symm
  rw [hcomp]
  exact f.continuous.comp (FiberBundle.continuous_totalSpaceMk F₁ E₁ b)

/-- Let `f` be a continuous map of total spaces that commutes with the projections and maps
nonzero vectors to nonzero vectors.  A class whose pull-back along `f` is a fundamental
cohomology class of the first bundle is a fundamental cohomology class of the second bundle. -/
theorem isModTwoFundamentalClass_of_map (n : ℕ) (f : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂))
    (hproj : ∀ x, (f x).proj = x.proj)
    (hf : Set.MapsTo f (deletedSpace F₁ E₁) (deletedSpace F₂ E₂))
    {u : relativeCohomology (ZMod 2) (TotalSpace F₂ E₂) (ZMod 2) (deletedSpace F₂ E₂) n}
    (h : IsModTwoFundamentalClass n F₁ E₁ (map (ZMod 2) (ZMod 2) n f hf u)) :
    IsModTwoFundamentalClass n F₂ E₂ u := by
  intro b hb
  obtain ⟨ψ, hψ⟩ := exists_fiberMap f hproj b
  have hψ0 : Set.MapsTo ψ ({0}ᶜ : Set (E₁ b)) ({0}ᶜ : Set (E₂ b)) := fun v hv => by
    have h1 : f ⟨b, v⟩ ∈ deletedSpace F₂ E₂ := hf (mapsTo_fiberInclusion F₁ E₁ b hv)
    rw [hψ v] at h1
    exact h1
  have hcomp : f.comp (fiberInclusion F₁ E₁ b) = (fiberInclusion F₂ E₂ b).comp ψ :=
    ContinuousMap.ext hψ
  have hm₁ : Set.MapsTo (f.comp (fiberInclusion F₁ E₁ b)) ({0}ᶜ : Set (E₁ b))
      (deletedSpace F₂ E₂) := fun _ hx => hf (mapsTo_fiberInclusion F₁ E₁ b hx)
  have hm₂ : Set.MapsTo ((fiberInclusion F₂ E₂ b).comp ψ) ({0}ᶜ : Set (E₁ b))
      (deletedSpace F₂ E₂) := fun _ hx => mapsTo_fiberInclusion F₂ E₂ b (hψ0 hx)
  refine h b ?_
  have e1 := map_map (ZMod 2) (ZMod 2) n f (fiberInclusion F₁ E₁ b) hf
    (mapsTo_fiberInclusion F₁ E₁ b) u hm₁
  have e2 := LinearMap.congr_fun
    (relativeCohomology.map_congr (ZMod 2) (ZMod 2) n hm₁ hm₂ hcomp) u
  have e3 := map_map (ZMod 2) (ZMod 2) n (fiberInclusion F₂ E₂ b) ψ
    (mapsTo_fiberInclusion F₂ E₂ b) hψ0 u hm₂
  rw [e1, e2, ← e3, hb, map_zero]

/-- **Naturality of the cup product with a class of the pair.**  For a continuous map `f` of
total spaces that commutes with the projections and maps nonzero vectors to nonzero vectors, the
pull-back of `π^* x ∪ u` along `f` is `π^* x ∪ f^* u`. -/
theorem map_modTwoCupMap {n : ℕ} (f : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂))
    (hproj : ∀ x, (f x).proj = x.proj)
    (hf : Set.MapsTo f (deletedSpace F₁ E₁) (deletedSpace F₂ E₂))
    (u : relativeCohomology (ZMod 2) (TotalSpace F₂ E₂) (ZMod 2) (deletedSpace F₂ E₂) n) (k : ℕ)
    (x : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k) :
    map (ZMod 2) (ZMod 2) (k + n) f hf (modTwoCupMap F₂ E₂ u k x) =
      modTwoCupMap F₁ E₁ (map (ZMod 2) (ZMod 2) n f hf u) k x := by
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
        (map (ZMod 2) (ZMod 2) k (projection F₁ E₁) (Set.mapsTo_empty _ _) x)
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
  have hπ : (projection F₂ E₂).comp f = projection F₁ E₁ := ContinuousMap.ext hproj
  rw [map_triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    f (Set.mapsTo_empty _ _) hf,
    map_map (ZMod 2) (ZMod 2) k (projection F₂ E₂) f (Set.mapsTo_empty _ _)
      (Set.mapsTo_empty _ _) _ (Set.mapsTo_empty _ _),
    LinearMap.congr_fun (relativeCohomology.map_congr (ZMod 2) (ZMod 2) k
      (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) hπ) x]

section Pair

variable (n : ℕ) (f : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂))
  (g : C(TotalSpace F₂ E₂, TotalSpace F₁ E₁))
  (hfg : f.comp g = ContinuousMap.id (TotalSpace F₂ E₂))
  (hgf : g.comp f = ContinuousMap.id (TotalSpace F₁ E₁))
  (hfproj : ∀ x, (f x).proj = x.proj) (hgproj : ∀ y, (g y).proj = y.proj)
  (hf : Set.MapsTo f (deletedSpace F₁ E₁) (deletedSpace F₂ E₂))
  (hg : Set.MapsTo g (deletedSpace F₂ E₂) (deletedSpace F₁ E₁))

include hfg hfproj hgproj hg in
/-- For two mutually inverse continuous maps of total spaces that commute with the projections
and map nonzero vectors to nonzero vectors, the pull-back of a class is a fundamental cohomology
class of the first bundle exactly when the class is one of the second bundle. -/
theorem isModTwoFundamentalClass_map_iff
    {u : relativeCohomology (ZMod 2) (TotalSpace F₂ E₂) (ZMod 2) (deletedSpace F₂ E₂) n} :
    IsModTwoFundamentalClass n F₁ E₁ (map (ZMod 2) (ZMod 2) n f hf u) ↔
      IsModTwoFundamentalClass n F₂ E₂ u := by
  refine ⟨isModTwoFundamentalClass_of_map n f hfproj hf, fun hu => ?_⟩
  refine isModTwoFundamentalClass_of_map n g hgproj hg ?_
  rw [map_map_of_comp_eq_id (ZMod 2) (ZMod 2) n f g hf hg hfg u]
  exact hu

include hfg hgf hfproj hgproj hf hg in
/-- For two mutually inverse continuous maps of total spaces that commute with the projections
and map nonzero vectors to nonzero vectors, a Stiefel–Whitney class of the second bundle is one
of the first bundle. -/
theorem IsStiefelWhitneyClass.of_maps {i : ℕ} {x : singularCohomologyB (ZMod 2) B (ZMod 2) i}
    (h : IsStiefelWhitneyClass n F₂ E₂ i x) : IsStiefelWhitneyClass n F₁ E₁ i x := by
  obtain ⟨u, y, hu, huniq, hy, hyuniq, hx⟩ := h
  refine ⟨map (ZMod 2) (ZMod 2) n f hf u, y,
    (isModTwoFundamentalClass_map_iff n f g hfg hfproj hgproj hf hg).2 hu, fun v hv => ?_, ?_,
    fun z hz => hyuniq z ?_, hx⟩
  · have hv' : map (ZMod 2) (ZMod 2) n f hf (map (ZMod 2) (ZMod 2) n g hg v) = v :=
      map_map_of_comp_eq_id (ZMod 2) (ZMod 2) n g f hg hf hgf v
    have h2 : IsModTwoFundamentalClass n F₂ E₂ (map (ZMod 2) (ZMod 2) n g hg v) :=
      (isModTwoFundamentalClass_map_iff n f g hfg hfproj hgproj hf hg).1 (by rw [hv']; exact hv)
    rw [← hv', huniq _ h2]
  · rw [← map_modTwoCupMap f hfproj hf u i y, hy, map_steenrodSq i (Nat.add_comm n i) f hf]
  · rw [← map_modTwoCupMap f hfproj hf u i z, ← map_steenrodSq i (Nat.add_comm n i) f hf] at hz
    have h' := congrArg (map (ZMod 2) (ZMod 2) (i + n) g hg) hz
    rwa [map_map_of_comp_eq_id (ZMod 2) (ZMod 2) (i + n) f g hf hg hfg,
      map_map_of_comp_eq_id (ZMod 2) (ZMod 2) (i + n) f g hf hg hfg] at h'

end Pair

/-- **The Stiefel–Whitney classes depend on the pair of the total space and the deleted space
over the base only.**  For two real vector bundles over `B`, with any model fibres, whose total
spaces are related by a homeomorphism that commutes with the projections and sends the zero
vectors, and only them, to zero vectors, the same classes are the Stiefel–Whitney class `w_i`. -/
theorem isStiefelWhitneyClass_iff_of_homeomorph (n : ℕ)
    (Φ : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂) (hproj : ∀ x, (Φ x).proj = x.proj)
    (hzero : ∀ x, (Φ x).2 = 0 ↔ x.2 = 0) {i : ℕ}
    (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    IsStiefelWhitneyClass n F₁ E₁ i x ↔ IsStiefelWhitneyClass n F₂ E₂ i x := by
  have hf : Set.MapsTo (⟨Φ, Φ.continuous⟩ : C(TotalSpace F₁ E₁, TotalSpace F₂ E₂))
      (deletedSpace F₁ E₁) (deletedSpace F₂ E₂) := fun x hx h0 => hx ((hzero x).1 h0)
  have hg : Set.MapsTo (⟨Φ.symm, Φ.symm.continuous⟩ : C(TotalSpace F₂ E₂, TotalSpace F₁ E₁))
      (deletedSpace F₂ E₂) (deletedSpace F₁ E₁) := by
    intro y hy
    obtain ⟨x, rfl⟩ := Φ.surjective y
    change Φ.symm (Φ x) ∈ deletedSpace F₁ E₁
    rw [Φ.symm_apply_apply]
    exact fun h0 => hy ((hzero x).2 h0)
  have hgproj : ∀ y, (Φ.symm y).proj = y.proj := by
    intro y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [Φ.symm_apply_apply, hproj]
  exact ⟨IsStiefelWhitneyClass.of_maps n ⟨Φ.symm, Φ.symm.continuous⟩ ⟨Φ, Φ.continuous⟩
      (ContinuousMap.ext Φ.symm_apply_apply) (ContinuousMap.ext Φ.apply_symm_apply) hgproj hproj
      hg hf,
    IsStiefelWhitneyClass.of_maps n ⟨Φ, Φ.continuous⟩ ⟨Φ.symm, Φ.symm.continuous⟩
      (ContinuousMap.ext Φ.apply_symm_apply) (ContinuousMap.ext Φ.symm_apply_apply) hproj hgproj
      hf hg⟩

/-- **The total Stiefel–Whitney class depends on the pair of the total space and the deleted
space over the base only.**  Two real vector bundles over `B`, with model fibres of the same
finite dimension, whose total spaces are related by a homeomorphism that commutes with the
projections and sends the zero vectors, and only them, to zero vectors, have the same total
Stiefel–Whitney class.  This is the case for isomorphic vector bundles. -/
theorem isTotalStiefelWhitneyClass_iff_of_homeomorph (n : ℕ) [FiniteDimensional ℝ F₁]
    [FiniteDimensional ℝ F₂] (hF : Module.finrank ℝ F₁ = Module.finrank ℝ F₂)
    (Φ : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂) (hproj : ∀ x, (Φ x).proj = x.proj)
    (hzero : ∀ x, (Φ x).2 = 0 ↔ x.2 = 0) (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass n F₁ E₁ w ↔ IsTotalStiefelWhitneyClass n F₂ E₂ w := by
  rw [isTotalStiefelWhitneyClass_iff_apply, isTotalStiefelWhitneyClass_iff_apply, hF]
  exact and_congr (iff_of_true inferInstance inferInstance) (and_congr_right fun _ =>
    forall_congr' fun i => isStiefelWhitneyClass_iff_of_homeomorph n Φ hproj hzero (w i))

end Bundle
