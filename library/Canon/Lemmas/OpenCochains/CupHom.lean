/-
The cup product with a relative cocycle as a map of cochain systems.
-/
import Canon.Lemmas.OpenCochains.Criterion
import Canon.Lemmas.OpenCochains.Pair
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Cup products with a relative cocycle

For a map `f : W → B` and a relative cocycle `η` of `(W, D)`, the map `φ ↦ f^* φ ⌣ η` from the
cochains of `B` to the cochains of `W` vanishing on `D`, as a map of cochain systems over `B`:
for `η` of degree `1` on the cochains of `B` (`OpenCochains.cupHom`), and for `η` of degree `2`
on the shifted cochains (`OpenCochains.thomHom`).  Restriction to the part over a subset `U`
commutes with both, so their cones are exact over `U` when the cones of the restricted maps are.

## Main definitions

* `OpenCochains.base R B`: the system of the cochains of `B`.
* `OpenCochains.cupHom`, `OpenCochains.thomHom`: the two maps.
* `OpenCochains.overMap f U`: the map `f⁻¹(U) → U`.

## Main results

* `OpenCochains.isExactAt_cupHom_of_restrict`, `OpenCochains.isExactAt_thomHom_of_restrict`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]

/-- The cochains of a space, as a system over itself. -/
noncomputable abbrev base (B : Type) [TopologicalSpace B] : CochainSystem.{0, 0} R B :=
  pair R (ContinuousMap.id B) ∅

variable {R}

/-- Every cochain is a relative cochain of a pair with empty subspace. -/
theorem mem_relativeCochains_empty {n : ℕ} (φ : singularCochain B R n) :
    φ ∈ relativeCochains R B R (∅ : Set B) n :=
  mem_relativeCochains_iff_forall.2 fun _ h => (h (stdSimplex.vertex 0)).elim

/-- The coboundary of a product with a cocycle. -/
theorem singularCoboundary_cochainCupAux_of_cocycle {p q : ℕ} (φ : singularCochain W R p)
    {η : singularCochain W R q} (hη : singularCoboundary R W R q η = 0) :
    singularCoboundary R W R (p + q) (cochainCupAux (LinearMap.mul R R) p q (p + q) φ η) =
      cochainCupAux (LinearMap.mul R R) (p + 1) q (p + q + 1) (singularCoboundary R W R p φ) η := by
  rw [singularCoboundary_cochainCupAux, hη, map_zero, smul_zero, add_zero]

variable (f : C(W, B)) {D : Set W}

/-- The map `φ ↦ f^* φ ⌣ η` on cochains. -/
noncomputable def cupApp {q : ℕ} (η : relativeCocycles R W R D q) (p N : ℕ) :
    relativeCochains R B R (∅ : Set B) p →ₗ[R] relativeCochains R W R D N :=
  (((cochainCupAux (LinearMap.mul R R) p q N).flip (η : singularCochain W R q)).comp
    ((singularCochainMap R R p f).comp (relativeCochains R B R (∅ : Set B) p).subtype)).codRestrict
    _ fun x => by
      refine mem_relativeCochains_iff_isVanishingOn.2 ?_
      exact (mem_relativeCochains_iff_isVanishingOn.1 η.2.1).cochainCupAux_right
        (LinearMap.mul R R) p N (singularCochainMap R R p f x.1)

/-- A cochain vanishing over `U` has a product vanishing over `U`. -/
theorem cupApp_mem {q : ℕ} (η : relativeCocycles R W R D q) (p N : ℕ) (U : Set B)
    (x : relativeCochains R B R (∅ : Set B) p)
    (hx : x ∈ pairVanish R (ContinuousMap.id B) ∅ U p) :
    cupApp f η p N x ∈ pairVanish R f D U N :=
  mem_pairVanish_iff.2 <| by
    exact ((mem_pairVanish_iff.1 hx).singularCochainMap R f).cochainCupAux_left
      (LinearMap.mul R R) q N (η : singularCochain W R q)

/-- The map `φ ↦ f^* φ ⌣ η` for a relative cocycle `η` of degree `1`. -/
noncomputable def cupHom (η : relativeCocycles R W R D 1) :
    CochainSystem.Hom (base R B) (pair R f D) where
  app n := cupApp f η n (n + 1)
  d_app n x := Subtype.ext <| by
    change singularCoboundary R W R (n + 1)
        (cochainCupAux (LinearMap.mul R R) n 1 (n + 1) (singularCochainMap R R n f x.1) η.1) =
      cochainCupAux (LinearMap.mul R R) (n + 1) 1 (n + 1 + 1)
        (singularCochainMap R R (n + 1) f (singularCoboundary R B R n x.1)) η.1
    rw [singularCochainMap_singularCoboundary]
    exact singularCoboundary_cochainCupAux_of_cocycle _ η.2.2
  app_mem U n x hx := cupApp_mem f η n (n + 1) U x hx

/-- The map `φ ↦ f^* φ ⌣ η` for a relative cocycle `η` of degree `2`, on the shifted cochains. -/
noncomputable def thomHom (η : relativeCocycles R W R D 2) :
    CochainSystem.Hom (base R B).shift (pair R f D) where
  app n := match n with
    | 0 => 0
    | m + 1 => cupApp f η m (m + 2)
  d_app n x := by
    cases n with
    | zero =>
      change _ = cupApp f η 0 2 (0 : relativeCochains R B R (∅ : Set B) 0)
      rw [map_zero]
      exact map_zero _
    | succ m =>
      refine Subtype.ext ?_
      change singularCoboundary R W R (m + 2)
          (cochainCupAux (LinearMap.mul R R) m 2 (m + 2) (singularCochainMap R R m f x.1) η.1) =
        cochainCupAux (LinearMap.mul R R) (m + 1) 2 (m + 2 + 1)
          (singularCochainMap R R (m + 1) f (singularCoboundary R B R m x.1)) η.1
      rw [singularCochainMap_singularCoboundary]
      exact singularCoboundary_cochainCupAux_of_cocycle _ η.2.2
  app_mem U n x hx := by
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ m => exact cupApp_mem f η m (m + 2) U x hx

section Restrict

variable (U : Set B)

/-- The map of the part of `W` over `U` to `U`. -/
def overMap : C(↥(f ⁻¹' U), ↥U) :=
  f.restrictPreimage U

variable (D) in
/-- The pull-back of cochains to the part over `U`. -/
noncomputable def restrictOver (n : ℕ) :
    relativeCochains R W R D n →ₗ[R]
      relativeCochains R ↥(f ⁻¹' U) R (Subtype.val ⁻¹' D) n :=
  ((singularCochainMap R R n (subsetInclusion (f ⁻¹' U))).comp
    (relativeCochains R W R D n).subtype).codRestrict _ fun x => by
      have h : MapsTo (subsetInclusion (f ⁻¹' U)) (Subtype.val ⁻¹' D) D := fun _ hy => hy
      exact singularCochainMap_mem_relativeCochains_of_mapsTo R R n _ h x.2

variable (D) in
/-- Restriction to the part over `U` is onto: extend by zero. -/
theorem surjective_restrictOver (n : ℕ) :
    Function.Surjective (restrictOver (R := R) f D U n) := fun χ => by
  have h : extendByZero (f ⁻¹' U) (χ : singularCochain ↥(f ⁻¹' U) R n) ∈
      relativeCochains R W R D n := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    unfold extendByZero
    split_ifs with h
    · refine mem_relativeCochains_iff_forall.1 χ.2 _ fun t => ?_
      change (SingularSimplex.toMap (restrictSimplex σ h) t : W) ∈ D
      rw [toMap_restrictSimplex]
      exact hσ t
    · rfl
  exact ⟨⟨_, h⟩, Subtype.ext (funext fun τ => extendByZero_singularSimplexMap _ τ)⟩

variable (D) in
/-- The pull-back to the part over `U`, as a restriction of systems. -/
noncomputable def pairRestriction :
    CochainSystem.Restriction (pair R f D) (pair R (overMap f U) (Subtype.val ⁻¹' D)) U where
  res := restrictOver f D U
  res_d n x := Subtype.ext (singularCochainMap_singularCoboundary R R n _ _)
  surjective := surjective_restrictOver f D U
  mem_iff n x := by
    refine mem_pairVanish_iff.trans (Iff.trans ?_ mem_pairVanish_iff.symm)
    change IsVanishingOn (singularCochainMap R R n (subsetInclusion (f ⁻¹' U)) x.1) univ ↔
      IsVanishingOn x.1 (f ⁻¹' U)
    rw [isVanishingOn_univ_iff, isVanishingOn_iff_comp_singularSimplexMap]
    exact funext_iff

/-- The restriction of the cochains of `B` to those of the subspace `U`. -/
noncomputable def baseRestriction : CochainSystem.Restriction (base R B) (base R ↥U) U where
  res n := ((singularCochainMap R R n (subsetInclusion U)).comp
    (relativeCochains R B R (∅ : Set B) n).subtype).codRestrict _
      fun _ => mem_relativeCochains_empty _
  res_d n x := Subtype.ext (singularCochainMap_singularCoboundary R R n _ _)
  surjective n χ := ⟨⟨extendByZero U χ.1, mem_relativeCochains_empty _⟩,
    Subtype.ext (funext fun τ => extendByZero_singularSimplexMap _ τ)⟩
  mem_iff n x := by
    refine mem_pairVanish_iff.trans (Iff.trans ?_ mem_pairVanish_iff.symm)
    change IsVanishingOn (singularCochainMap R R n (subsetInclusion U) x.1) univ ↔
      IsVanishingOn x.1 U
    rw [isVanishingOn_univ_iff, isVanishingOn_iff_comp_singularSimplexMap]
    exact funext_iff

/-- The shifted restriction of the cochains of `B`. -/
noncomputable def baseShiftRestriction :
    CochainSystem.Restriction (base R B).shift (base R ↥U).shift U where
  res n := (baseRestriction U).res (n - 1)
  res_d n x := by
    cases n with
    | zero => exact map_zero _
    | succ m => exact (baseRestriction U).res_d m x
  surjective n := (baseRestriction U).surjective (n - 1)
  mem_iff n x := by
    cases n with
    | zero => exact iff_of_true trivial trivial
    | succ m => exact (baseRestriction U).mem_iff m x

/-- The restriction of a relative cocycle to the part over `U`. -/
noncomputable def restrictCocycle {q : ℕ} (η : relativeCocycles R W R D q) :
    relativeCocycles R ↥(f ⁻¹' U) R (Subtype.val ⁻¹' D) q :=
  relativeCocycleMap R R q (subsetInclusion (f ⁻¹' U)) (fun _ hx => hx) η

/-- Restriction commutes with the products. -/
theorem restrictOver_cupApp {q : ℕ} (η : relativeCocycles R W R D q) (p N : ℕ)
    (x : relativeCochains R B R (∅ : Set B) p) :
    restrictOver f D U N (cupApp f η p N x) =
      cupApp (overMap f U) (restrictCocycle f U η) p N ((baseRestriction U).res p x) := by
  refine Subtype.ext (funext fun σ => ?_)
  change cochainCupAux (LinearMap.mul R R) p q N (singularCochainMap R R p f x.1) η.1
      (singularSimplexMap N (subsetInclusion (f ⁻¹' U)) σ) =
    cochainCupAux (LinearMap.mul R R) p q N
      (singularCochainMap R R p (overMap f U) (singularCochainMap R R p (subsetInclusion U) x.1))
      (singularCochainMap R R q (subsetInclusion (f ⁻¹' U)) η.1) σ
  rw [← LinearMap.comp_apply (singularCochainMap R R p (overMap f U)), ← singularCochainMap_comp]
  simp only [cochainCupAux_apply, singularSimplexMap, singularCochainMap_apply]
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  rfl

variable {U}

/-- The cone of `φ ↦ f^* φ ⌣ η` is exact over `U` when that of the restricted map is exact. -/
theorem isExactAt_cupHom_of_restrict {η : relativeCocycles R W R D 1} {n : ℕ}
    (h : (CochainSystem.cone (cupHom (overMap f U) (restrictCocycle f U η))).IsExactAt univ n) :
    (CochainSystem.cone (cupHom f η)).IsExactAt U n :=
  h.of_restriction ((baseRestriction U).cone (f := cupHom f η)
    (f' := cupHom (overMap f U) (restrictCocycle f U η)) (pairRestriction f D U)
    fun m a => restrictOver_cupApp f U η m (m + 1) a)

/-- The cone of the shifted product is exact over `U` when that of the restricted map is
exact. -/
theorem isExactAt_thomHom_of_restrict {η : relativeCocycles R W R D 2} {n : ℕ}
    (h : (CochainSystem.cone (thomHom (overMap f U) (restrictCocycle f U η))).IsExactAt univ n) :
    (CochainSystem.cone (thomHom f η)).IsExactAt U n :=
  h.of_restriction ((baseShiftRestriction U).cone (f := thomHom f η)
    (f' := thomHom (overMap f U) (restrictCocycle f U η)) (pairRestriction f D U)
    fun m a => by
    cases m with
    | zero => exact map_zero _
    | succ k => exact restrictOver_cupApp f U η k (k + 2) a)

end Restrict

end OpenCochains
