/-
The map `x ↦ π^* x ∪ u` of the trivial line bundle is injective in every degree.
-/
import Canon.Lemmas.RelativeCohomology.SectionWithoutZeros
import Canon.Lemmas.RelativeCohomology.ThomMap

/-!
# The trivial line bundle: `x ↦ π^* x ∪ u` is injective

For the trivial line bundle `E = B × ℝ^1` and the step class `u` of the fibre coordinate, a class
`x` of `H^k(B)` with `π^* x ∪ u = 0` is zero, in every degree `k` and over every base.  The proof
is by cochains.  Let `ξ` be a cocycle of `x` and `χ` the step cochain of the fibre coordinate, so
that `u` is the class of `δ χ`.  If `π^* ξ ⌣ δ χ = δ η` with `η` vanishing on the deleted space,
then `ζ = π^* ξ ⌣ χ - (-1)^k η` is a cocycle of `E`, by the Leibniz rule.  Its pull-back along
the section of coordinate `1` is `ξ` and its pull-back along the section of coordinate `-1` is
zero; the two sections induce the same homomorphism in cohomology, so the class of `ξ` is zero.

* `AlgebraicTopology.singularCoboundary_cochainCup_zero_sub`: the cochain `ζ` is a cocycle.
* `AlgebraicTopology.singularCochainMap_eq_zero_of_mem_relativeCochains`: a relative cochain
  pulls back to zero along a map into the subspace.
* `Bundle.trivialLineSection`: the section of the trivial line bundle with a constant coordinate.
* `Bundle.injective_modTwoCupMap_trivialLineClass`: the injectivity, modulo 2.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- **A cocycle from a cup product that bounds.**  For a cocycle `φ` of degree `k`, a cochain `χ`
of degree `0` and a cochain `η` with `δ η = φ ⌣ δ χ`, the cochain `φ ⌣ χ - (-1)^k η` is a
cocycle: by the Leibniz rule `δ (φ ⌣ χ) = (-1)^k φ ⌣ δ χ`. -/
theorem singularCoboundary_cochainCup_zero_sub (m : A →ₗ[R] B →ₗ[R] C) (k : ℕ)
    {φ : singularCochain X A k} (hφ : singularCoboundary R X A k φ = 0)
    (χ : singularCochain X B 0) {η : singularCochain X C k}
    (hη : singularCoboundary R X C k η = cochainCup m k 1 φ (singularCoboundary R X B 0 χ)) :
    singularCoboundary R X C k
      ((cochainCup m k 0 φ χ : singularCochain X C k) - (-1 : ℤ) ^ k • η) = 0 := by
  have h := singularCoboundary_cochainCupAux m k 0 φ χ
  rw [hφ, map_zero, LinearMap.zero_apply, zero_add] at h
  rw [map_sub, map_zsmul, hη]
  exact sub_eq_zero.2 h

/-- A relative cochain of `(Y, T)` pulls back to zero along a map with values in `T`. -/
theorem singularCochainMap_eq_zero_of_mem_relativeCochains {T : Set Y} {n : ℕ} (f : C(X, Y))
    (hf : ∀ x, f x ∈ T) {η : singularCochain Y A n} (hη : η ∈ relativeCochains R Y A T n) :
    singularCochainMap R A n f η = 0 := by
  funext σ
  rw [singularCochainMap_apply]
  exact mem_relativeCochains_iff_forall.1 hη _ fun s => hf _

end AlgebraicTopology

namespace Bundle

open AlgebraicTopology AlgebraicTopology.relativeCohomology

variable (B : Type) [TopologicalSpace B]

/-- The section of the trivial line bundle with the constant fibre coordinate `t`. -/
def trivialLineSection (t : ℝ) : C(B, TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :=
  (trivialLineChartSymm B).comp ⟨fun b => (b, t), continuous_id.prodMk continuous_const⟩

/-- The section of coordinate `t` is a section: its value over `b` lies over `b`. -/
theorem proj_trivialLineSection (t : ℝ) (b : B) : (trivialLineSection B t b).proj = b :=
  rfl

/-- The projection after the section of coordinate `t` is the identity of the base. -/
theorem projection_comp_trivialLineSection (t : ℝ) :
    (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))).comp (trivialLineSection B t) =
      ContinuousMap.id B :=
  ContinuousMap.ext fun _ => rfl

/-- The section of a coordinate `t ≠ 0` has its values in the deleted space. -/
theorem trivialLineSection_mem_deletedSpace {t : ℝ} (ht : t ≠ 0) (b : B) :
    trivialLineSection B t b ∈ deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) :=
  mapsTo_trivialLineChartSymm B (show (b, t) ∈ (Prod.snd : B × ℝ → ℝ) ⁻¹' ({0}ᶜ : Set ℝ) from ht)

/-- The sections of constant coordinate induce the same homomorphism in cohomology: each is
homotopic to the zero section. -/
theorem map_trivialLineSection_eq (R : Type w) [CommRing R] (n : ℕ) (s t : ℝ) :
    map R R n (trivialLineSection B s) (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set B) ∅) =
      map R R n (trivialLineSection B t) (Set.mapsTo_empty _ _) :=
  (map_zeroSectionMap_eq_map_section _ _ R n _ (proj_trivialLineSection B s)).symm.trans
    (map_zeroSectionMap_eq_map_section _ _ R n _ (proj_trivialLineSection B t))

/-- The step cochain of the fibre coordinate pulls back, along the section of coordinate `t`, to
the constant cochain `1` if `t` is positive and `0` otherwise. -/
theorem singularCochainMap_trivialLineSection_stepCochain (R : Type w) [CommRing R] (t : ℝ) :
    singularCochainMap R R 0 (trivialLineSection B t)
        (stepCochain R fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0) =
      fun _ => if 0 < t then 1 else 0 := by
  rw [singularCochainMap_stepCochain]
  rfl

/-- **The map `x ↦ π^* x ∪ u` of the trivial line bundle is injective**, modulo 2, in every
degree and over every base, for the step class `u` of the fibre coordinate. -/
theorem injective_modTwoCupMap_trivialLineClass (k : ℕ) :
    Function.Injective (modTwoCupMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
      (trivialLineClass B (ZMod 2)) k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hstep := singularCoboundary_stepCochain_mem (ZMod 2) (continuous_trivialLineCoordinate B)
    (trivialLineCoordinate_ne_zero B)
  have hmem : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) k 1
      (relativeCocycleMap (ZMod 2) (ZMod 2) k (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
        (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set _) ∅) ξ).1
      (singularCoboundary (ZMod 2) _ (ZMod 2) 0
        (stepCochain (ZMod 2)
          fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0)) ∈
      relativeCochains (ZMod 2) _ (ZMod 2)
        (∅ ∪ deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (k + 1) := by
    rw [Set.empty_union]
    exact cochainCup_mem_relativeCochains_right _ k _ hstep.1
  change map (ZMod 2) (ZMod 2) (k + 1) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) k (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
        (Set.mapsTo_empty _ _) (Submodule.Quotient.mk ξ))
      (Submodule.Quotient.mk ⟨_, hstep⟩)) = 0 at hx
  rw [relativeCohomology.map_mk, triadCupProduct_mk_of_mem _ _ _ _ _ hmem,
    relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hx
  change singularCochainMap (ZMod 2) (ZMod 2) (k + 1) (ContinuousMap.id _) _ ∈ _ at hx
  rw [singularCochainMap_id, LinearMap.id_apply] at hx
  obtain ⟨η, hη, hδ⟩ := mem_relativeCoboundaries_succ_iff.1 hx
  have hπξ : singularCoboundary (ZMod 2) _ (ZMod 2) k
      (singularCochainMap (ZMod 2) (ZMod 2) k
        (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ξ.1) = 0 := by
    rw [← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 ξ.2).2, map_zero]
  have hζ := singularCoboundary_cochainCup_zero_sub (LinearMap.mul (ZMod 2) (ZMod 2)) k hπξ
    (stepCochain (ZMod 2) fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0) hδ
  have key : ∀ t : ℝ, t ≠ 0 →
      map (ZMod 2) (ZMod 2) k (trivialLineSection B t)
          (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set B) ∅)
          (Submodule.Quotient.mk ⟨_, LinearMap.mem_ker.2
            (singularCochainMap_restrict_empty (ZMod 2) k _), hζ⟩) =
        (if 0 < t then (1 : ZMod 2) else 0) • Submodule.Quotient.mk ξ := by
    intro t ht
    rw [relativeCohomology.map_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change singularCochainMap (ZMod 2) (ZMod 2) k (trivialLineSection B t) (_ - _) = _
    rw [map_sub, map_zsmul, singularCochainMap_eq_zero_of_mem_relativeCochains _
      (trivialLineSection_mem_deletedSpace B ht) hη, smul_zero, sub_zero]
    refine (singularCochainMap_cochainCup (trivialLineSection B t)
      (LinearMap.mul (ZMod 2) (ZMod 2)) k 0 _ _).trans ?_
    have hcomp : singularCochainMap (ZMod 2) (ZMod 2) k (trivialLineSection B t)
        (singularCochainMap (ZMod 2) (ZMod 2) k
          (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ξ.1) = ξ.1 := by
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
        projection_comp_trivialLineSection, singularCochainMap_id, LinearMap.id_apply]
    rw [singularCochainMap_trivialLineSection_stepCochain, hcomp]
    funext s
    exact (cochainCup_const_right (LinearMap.mul (ZMod 2) (ZMod 2)) k _ _ s).trans
      (mul_comm _ _)
  have h1 := key 1 one_ne_zero
  have h2 := key (-1) (neg_ne_zero.2 one_ne_zero)
  rw [map_trivialLineSection_eq B (ZMod 2) k 1 (-1), h2, if_pos one_pos] at h1
  rw [if_neg (by norm_num), zero_smul] at h1
  rw [← one_smul (ZMod 2) (Submodule.Quotient.mk ξ)]
  exact h1.symm

end Bundle
