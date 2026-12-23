/-
The complex of sheaves of singular cochains and the cohomology of its sections.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Sections
import Canon.Lemmas.MicrolocalSheaf.Sections

/-!
# The complex of sheaves of singular cochains

The coboundary makes the sheaves of singular cochains a complex of sheaves.  Over a paracompact
Hausdorff open set the cohomology of its sections is the singular cohomology of the open set:
every cocycle of sections comes from a singular cocycle, and this is a coboundary exactly when its
section is one (theorem on small simplices).

## Main results

* `FarTopology.CochainSheaf.exists_cocycle_of_diff_eq_zero`.
* `FarTopology.CochainSheaf.exists_diff_eq_toSection_iff`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Set
open scoped ZeroObject

noncomputable section

namespace FarTopology.CochainSheaf

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The coboundary of the presheaves of singular cochains. -/
def cochainPresheafD (n : ℕ) : cochainPresheaf k X n ⟶ cochainPresheaf k X (n + 1) where
  app U := ModuleCat.ofHom (singularCoboundary k U.unop k n)
  naturality _ _ i := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    (singularCochainMap_singularCoboundary k k n (incl i.unop.le) φ).symm)

/-- The coboundary of the sheaves of singular cochains. -/
def cochainSheafD (n : ℕ) : cochainSheaf k X n ⟶ cochainSheaf k X (n + 1) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map (cochainPresheafD k X n)

/-- The composite of two coboundaries vanishes. -/
theorem cochainSheafD_comp (n : ℕ) : cochainSheafD k X n ≫ cochainSheafD k X (n + 1) = 0 := by
  have h : cochainPresheafD k X n ≫ cochainPresheafD k X (n + 1) = 0 :=
    NatTrans.ext (funext fun U => ModuleCat.hom_ext
      (singularCoboundary_comp_singularCoboundary k U.unop k n))
  exact ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_comp
    (cochainPresheafD k X n) (cochainPresheafD k X (n + 1))).symm.trans
      ((congrArg _ h).trans (Functor.map_zero _ _ _))

/-- The terms of the complex, zero in negative degrees. -/
def cochainTerm (i : ℤ) : TopCat.Sheaf (ModuleCat.{u} k) X :=
  match i with
  | Int.ofNat n => cochainSheaf k X n
  | Int.negSucc _ => 0

/-- The differential of the complex. -/
def cochainTermD (i : ℤ) : cochainTerm k X i ⟶ cochainTerm k X (i + 1) :=
  match i with
  | Int.ofNat n => cochainSheafD k X n
  | Int.negSucc _ => 0

/-- The complex of sheaves of singular cochains. -/
def cochainComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ :=
  CochainComplex.of (cochainTerm k X) (cochainTermD k X) fun i => by
    match i with
    | Int.ofNat n => exact cochainSheafD_comp k X n
    | Int.negSucc n => exact zero_comp

/-- The complex vanishes in negative degrees. -/
theorem isZero_cochainComplex_X {i : ℤ} (hi : i < 0) : IsZero ((cochainComplex k X).X i) := by
  match i with
  | Int.ofNat n => exact absurd hi (by simp)
  | Int.negSucc n => exact isZero_zero _

/-- The differential in a natural degree. -/
theorem cochainComplex_d (n : ℕ) :
    (cochainComplex k X).d (n : ℤ) ((n + 1 : ℕ) : ℤ) = cochainSheafD k X n :=
  CochainComplex.of_d _ _ _

/-- The differential on sections given by cochains is the coboundary. -/
theorem diff_toSection {n : ℕ} {U : Opens X} (φ : singularCochain U k n) :
    TopCat.SheafComplex.diff (cochainComplex k X) (n : ℤ) ((n + 1 : ℕ) : ℤ) U
        (toSection k U φ) = toSection k U (singularCoboundary k U k n φ) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun a => a.app (op U))
    (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X)
      (cochainPresheafD k X n))) φ
  rw [TopCat.SheafComplex.diff, cochainComplex_d]
  exact h.symm

variable {k X} {n : ℕ} {U : Opens X} [ParacompactSpace U] [T2Space U]

omit [ParacompactSpace U] [T2Space U] in
/-- A cocycle vanishing on small simplices is a coboundary. -/
theorem mem_singularCoboundaries_of_isVanishingOnSmall {φ : singularCochain U k n}
    (hφ : singularCoboundary k U k n φ = 0) (h : toSection k U φ = 0) :
    φ ∈ singularCoboundariesB k U k n := by
  obtain ⟨𝒰, ho, hc, hv⟩ := (toSection_eq_zero_iff φ).1 h
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    rw [← hc, sUnion_eq_biUnion]
    exact iUnion₂_congr fun V hV => (ho V hV).interior_eq
  obtain ⟨-, h0, hm⟩ := exists_small_cochain_operators (R := k) (A := k) h𝒰
  cases n with
  | zero => exact mem_singularCoboundaries_zero_iff.2 (h0 φ hv hφ)
  | succ m =>
    obtain ⟨ζ, -, hζ⟩ := hm m φ hv hφ
    exact mem_singularCoboundaries_succ_iff.2 ⟨ζ, hζ⟩

/-- Every cocycle of sections comes from a singular cocycle. -/
theorem exists_cocycle_of_diff_eq_zero (s : Section k n U)
    (hs : TopCat.SheafComplex.diff (cochainComplex k X) (n : ℤ) ((n + 1 : ℕ) : ℤ) U s = 0) :
    ∃ φ : singularCocyclesB k U k n, toSection k U φ.1 = s := by
  obtain ⟨ψ, rfl⟩ := toSection_surjective s
  rw [diff_toSection] at hs
  obtain ⟨𝒰, ho, hc, hv⟩ := (toSection_eq_zero_iff _).1 hs
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    rw [← hc, sUnion_eq_biUnion]
    exact iUnion₂_congr fun V hV => (ho V hV).interior_eq
  obtain ⟨φ, hφ, he, -⟩ := exists_cocycle_eq_on_small (R := k) h𝒰 hv
  refine ⟨⟨φ, mem_singularCocycles_iff.2 hφ⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  refine (toSection_eq_zero_iff _).2 ⟨𝒰, ho, hc, fun σ ⟨V, hV, hσ⟩ => ?_⟩
  show φ σ - ψ σ = 0
  rw [he σ ⟨V, hV, fun t => hσ ⟨t, rfl⟩⟩, sub_self]

/-- The section of a singular cocycle is a coboundary of sections exactly when the cocycle is a
coboundary. -/
theorem exists_diff_eq_toSection_iff (φ : singularCocyclesB k U k n) :
    (∃ b, TopCat.SheafComplex.diff (cochainComplex k X) ((n : ℤ) - 1) (n : ℤ) U b =
        toSection k U φ.1) ↔ φ.1 ∈ singularCoboundariesB k U k n := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨b, hb⟩
      rw [TopCat.SheafComplex.eq_zero_of_isZero
        (isZero_cochainComplex_X k X (by simp)) b, map_zero] at hb
      exact mem_singularCoboundaries_of_isVanishingOnSmall (mem_singularCocycles_iff.1 φ.2) hb.symm
    · intro h
      refine ⟨0, ?_⟩
      rw [mem_singularCoboundaries_zero_iff.1 h, map_zero, map_zero]
      rfl
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨ψ, rfl⟩ := toSection_surjective (n := m) b
      rw [diff_toSection] at hb
      have hz : φ.1 - singularCoboundary k U k m ψ ∈ singularCoboundariesB k U k (m + 1) :=
        mem_singularCoboundaries_of_isVanishingOnSmall
          (by rw [map_sub, mem_singularCocycles_iff.1 φ.2, singularCoboundary_sq_apply, sub_zero])
          (by rw [map_sub, hb, sub_self])
      simpa using Submodule.add_mem _ hz
        (mem_singularCoboundaries_succ_iff.2 ⟨ψ, rfl⟩ :
          singularCoboundary k U k m ψ ∈ singularCoboundariesB k U k (m + 1))
    · intro h
      obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 h
      exact ⟨toSection k U ψ, by rw [diff_toSection, hψ]⟩

end FarTopology.CochainSheaf
