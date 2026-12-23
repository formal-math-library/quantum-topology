/-
The cup product of relative singular cohomology classes `H^p(X, Y) × H^q(X, Z) ⟶ H^(p+q)(X, Y ∪ Z)`.
-/
import Canon.Models.SingularCupSmall
import Canon.Models.SingularCupCommFamily
import Canon.Models.SingularCupConnecting
import Canon.AlgebraicTopology.GeneralizedCohomology.Multiplicative

/-!
# The cup product of relative classes

For subsets `Y` and `Z` of a space `X`, the cup product of a singular cochain vanishing on the
simplices in `Y` and one vanishing on the simplices in `Z` vanishes on the simplices that lie
in `Y` or in `Z`, not on all simplices in `Y ∪ Z`.  If `Y` and `Z` are open, or one of them is
empty, the cochains vanishing on the simplices in `Y` or in `Z` have the cohomology of the
cochains vanishing on `Y ∪ Z`, by the theorem of small simplices
(`Canon.Models.SingularCupSmall`).  This gives the product
`H^p(X, Y) × H^q(X, Z) ⟶ H^(p+q)(X, Y ∪ Z)`.

## Main definitions and statements

* `SingularCup.cupFam`: the cup product of classes relative to families of subsets.
* `SingularCup.IsGood`: a family of subsets whose cochains have the cohomology of the cochains
  vanishing on its union; `SingularCup.isGood_pair` and `SingularCup.isGood_triple` are the
  families that occur.
* `SingularCup.triadCup`: the product `H^p(X, Y) × H^q(X, Z) ⟶ H^(p+q)(X, Y ∪ Z)`, determined by
  `SingularCup.triadCup_mk`.
* `SingularCup.triadCup_natural`, `SingularCup.triadCup_assoc`, `SingularCup.triadCup_one_left`,
  `SingularCup.triadCup_one_right`, `SingularCup.triadCup_comm`: the product is natural,
  associative, unital and graded commutative.
* `SingularCup.triadCup_eq_cupRel`: for `Y ⊆ Z` it is the product `SingularCup.cupRel` of
  cochains.
-/

universe u

noncomputable section

open CategoryTheory Opposite AlgebraicTopology Simplicial SingularExcision

namespace SingularCup

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-! ### Finer families -/

variable {R X} in
/-- The cochains relative to a family are relative to every finer family. -/
theorem cochains_mono {𝒜 ℬ : Set (Set X)} (h : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B) (n : ℕ) :
    relativeSingularCochains R R X ℬ n ≤ relativeSingularCochains R R X 𝒜 n := fun c hc =>
  (mem_familyCochains_iff R X 𝒜 n c).2 fun σ ⟨A, hA, hσ⟩ =>
    let ⟨B, hB, hAB⟩ := h A hA
    (mem_familyCochains_iff R X ℬ n c).1 hc σ ⟨B, hB, hσ.trans hAB⟩

variable {R X} in
/-- The cocycles relative to a family are relative to every finer family. -/
theorem cocycles_mono {𝒜 ℬ : Set (Set X)} (h : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B) (n : ℕ) :
    relativeSingularCocycles R R X ℬ n ≤ relativeSingularCocycles R R X 𝒜 n := fun _ hc =>
  ⟨cochains_mono h n hc.1, hc.2⟩

variable {R X} in
/-- The coboundaries relative to a family are relative to every finer family. -/
theorem coboundaries_mono {𝒜 ℬ : Set (Set X)} (h : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B) (n : ℕ) :
    relativeSingularCoboundaries R R X ℬ n ≤ relativeSingularCoboundaries R R X 𝒜 n := by
  cases n with
  | zero => exact le_refl _
  | succ m => exact Submodule.map_mono (cochains_mono h m)

/-- The cup product of a cocycle relative to `𝒜` and a cocycle relative to `ℬ` is a cocycle
relative to `𝒜 ∪ ℬ`. -/
theorem cup_mem_cocycles_family (𝒜 ℬ : Set (Set X)) {p q : ℕ}
    {a : (TopCat.toSSet.obj X) _⦋p⦌ → R} {b : (TopCat.toSSet.obj X) _⦋q⦌ → R}
    (ha : a ∈ relativeSingularCocycles R R X 𝒜 p) (hb : b ∈ relativeSingularCocycles R R X ℬ q) :
    singularCupProduct X a b ∈ relativeSingularCocycles R R X (𝒜 ∪ ℬ) (p + q) := by
  refine ⟨cupAt_mem_familyCochains R X 𝒜 ℬ (p + q) rfl a ha.1 b hb.1, ?_⟩
  show singularCochainCoboundary R R X (p + q) (singularCupProduct X a b) = 0
  have ha' : singularCochainCoboundary R R X p a = 0 := ha.2
  have hb' : singularCochainCoboundary R R X q b = 0 := hb.2
  funext σ
  rw [coboundary_cup R X p q a b σ, ha', hb']
  simp only [singularCupProduct, Pi.zero_apply, zero_mul, mul_zero, add_zero]

/-! ### The cup product of classes relative to families -/

/-- The cup product with a cocycle relative to `𝒜`, on the cohomology of the cochains relative to
`ℬ`. -/
def cupFamRight (𝒜 ℬ : Set (Set X)) (p q : ℕ) (z : relativeSingularCocycles R R X 𝒜 p) :
    relativeSingularCohomology R R X ℬ q →ₗ[R]
      relativeSingularCohomology R R X (𝒜 ∪ ℬ) (p + q) :=
  Submodule.mapQ _ _
    ((cupCochain R X p q z.1).restrict (p := relativeSingularCocycles R R X ℬ q)
      (q := relativeSingularCocycles R R X (𝒜 ∪ ℬ) (p + q))
      fun _ hw => cup_mem_cocycles_family R X 𝒜 ℬ z.2 hw)
    fun w hw => by
      simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw ⊢
      exact cupAt_mem_coboundaries_of_right R X 𝒜 ℬ (p + q) rfl z.1 z.2 w.1 hw

/-- The cup product of classes relative to families, as a linear map in the cocycle on the
left. -/
def cupFamLeft (𝒜 ℬ : Set (Set X)) (p q : ℕ) :
    relativeSingularCocycles R R X 𝒜 p →ₗ[R]
      relativeSingularCohomology R R X ℬ q →ₗ[R]
        relativeSingularCohomology R R X (𝒜 ∪ ℬ) (p + q) where
  toFun z := cupFamRight R X 𝒜 ℬ p q z
  map_add' z z' := Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
    simp only [cupFamRight, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.add_apply, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (LinearMap.map_add₂ (cupCochain R X p q) z.1 z'.1 w.1)
  map_smul' c z := Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
    simp only [cupFamRight, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.smul_apply, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (LinearMap.map_smul₂ (cupCochain R X p q) c z.1 w.1)

/-- The cup product `H^p(X; 𝒜) × H^q(X; ℬ) ⟶ H^(p+q)(X; 𝒜 ∪ ℬ)` of the cohomology of the cochains
relative to families of subsets. -/
def cupFam (𝒜 ℬ : Set (Set X)) (p q : ℕ) :
    relativeSingularCohomology R R X 𝒜 p →ₗ[R]
      relativeSingularCohomology R R X ℬ q →ₗ[R]
        relativeSingularCohomology R R X (𝒜 ∪ ℬ) (p + q) :=
  Submodule.liftQ _ (cupFamLeft R X 𝒜 ℬ p q) fun z hz => LinearMap.mem_ker.2 <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun w => by
      simp only [cupFamLeft, LinearMap.coe_mk, AddHom.coe_mk, cupFamRight, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_comp,
        LinearMap.zero_apply]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      simp only [Submodule.mem_comap, Submodule.subtype_apply]
      exact cupAt_mem_coboundaries_of_left R X 𝒜 ℬ (p + q) rfl z.1 hz w.1 w.2

/-- The cup product of the classes of two cocycles is the class of their cup product. -/
theorem cupFam_mk (𝒜 ℬ : Set (Set X)) (p q : ℕ) (z : relativeSingularCocycles R R X 𝒜 p)
    (w : relativeSingularCocycles R R X ℬ q) :
    cupFam R X 𝒜 ℬ p q (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨singularCupProduct X z.1 w.1, cup_mem_cocycles_family R X 𝒜 ℬ z.2 w.2⟩ :=
  rfl

/-! ### Coarser families -/

/-- The map in cohomology induced by the inclusion of the cochains of a coarser family. -/
def famRestrict {𝒜 ℬ : Set (Set X)} (h : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B) (n : ℕ) :
    relativeSingularCohomology R R X ℬ n →ₗ[R] relativeSingularCohomology R R X 𝒜 n :=
  Submodule.mapQ _ _ (Submodule.inclusion (cocycles_mono h n)) fun z hz => by
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hz ⊢
    exact coboundaries_mono h n hz

/-- The map of a finer family sends the class of a cocycle to the class of the same cocycle. -/
theorem famRestrict_mk {𝒜 ℬ : Set (Set X)} (h : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B) (n : ℕ)
    (z : relativeSingularCocycles R R X ℬ n) :
    famRestrict R X h n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, cocycles_mono h n z.2⟩ :=
  rfl

variable {R X} in
/-- Two cocycles relative to a family have the same class exactly when their difference is a
coboundary relative to the family. -/
theorem mk_eq_mk_iff {𝒜 : Set (Set X)} {n : ℕ} (z z' : relativeSingularCocycles R R X 𝒜 n) :
    (Submodule.Quotient.mk z : relativeSingularCohomology R R X 𝒜 n) = Submodule.Quotient.mk z' ↔
      (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) - z' ∈ relativeSingularCoboundaries R R X 𝒜 n := by
  rw [Submodule.Quotient.eq]
  simp [Submodule.mem_comap]

/-! ### Families with the cohomology of their union -/

variable {X} in
/-- A family of subsets with union `W` whose cochains have the cohomology of the cochains
vanishing on `W`: all members are open, or all members are empty or `W`. -/
def IsGood (𝒜 : Set (Set X)) (W : Set X) : Prop :=
  ⋃₀ 𝒜 = W ∧ ((∀ A ∈ 𝒜, IsOpen A) ∨ ∀ A ∈ 𝒜, A = ∅ ∨ A = W)

variable {R X} in
/-- Every member of a good family lies in its union. -/
theorem IsGood.subset {𝒜 : Set (Set X)} {W : Set X} (h : IsGood 𝒜 W) :
    ∀ A ∈ 𝒜, ∃ B ∈ ({W} : Set (Set X)), A ⊆ B := fun _ hA =>
  ⟨W, Set.mem_singleton W, h.1 ▸ Set.subset_sUnion_of_mem hA⟩

variable {R X} in
/-- If every member of a family with union `W` is empty or `W`, the cochains relative to the
family are the cochains vanishing on the simplices in `W`. -/
theorem cochains_eq_of_forall_eq {𝒜 : Set (Set X)} {W : Set X} (hW : ⋃₀ 𝒜 = W)
    (h : ∀ A ∈ 𝒜, A = ∅ ∨ A = W) (n : ℕ) :
    relativeSingularCochains R R X 𝒜 n = relativeSingularCochains R R X {W} n := by
  refine le_antisymm (fun c hc => (mem_familyCochains_iff R X _ _ _).2 ?_)
    (cochains_mono (ℬ := {W})
      (fun A hA => ⟨W, Set.mem_singleton W, hW ▸ Set.subset_sUnion_of_mem hA⟩) n)
  rintro σ ⟨B, rfl, hσ⟩
  obtain ⟨x, hx⟩ : (Set.range (X.toSSetObjEquiv _ σ)).Nonempty := Set.range_nonempty _
  have hxW : x ∈ ⋃₀ 𝒜 := hW ▸ hσ hx
  obtain ⟨A, hA, hxA⟩ := hxW
  rcases h A hA with rfl | rfl
  · exact absurd hxA (Set.notMem_empty x)
  · exact (mem_familyCochains_iff R X _ _ _).1 hc σ ⟨_, hA, hσ⟩

variable {R X} in
/-- Small simplices, surjectivity, for a good family. -/
theorem IsGood.exists_sub_mem {𝒜 : Set (Set X)} {W : Set X} (h : IsGood 𝒜 W) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) (hc : c ∈ relativeSingularCocycles R R X 𝒜 n) :
    ∃ d ∈ relativeSingularCocycles R R X {W} n,
      d - c ∈ relativeSingularCoboundaries R R X 𝒜 n := by
  obtain ⟨hW, h | h⟩ := h
  · subst hW
    exact exists_sub_mem_coboundaries_of_isOpen R X 𝒜 h n c hc
  · refine ⟨c, ⟨(cochains_eq_of_forall_eq (R := R) hW h n) ▸ hc.1, hc.2⟩, ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _

variable {R X} in
/-- Small simplices, injectivity, for a good family. -/
theorem IsGood.mem_coboundaries {𝒜 : Set (Set X)} {W : Set X} (h : IsGood 𝒜 W) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) (hc : c ∈ relativeSingularCochains R R X {W} n)
    (hc' : c ∈ relativeSingularCoboundaries R R X 𝒜 n) :
    c ∈ relativeSingularCoboundaries R R X {W} n := by
  obtain ⟨hW, h | h⟩ := h
  · subst hW
    exact mem_coboundaries_sUnion_of_isOpen R X 𝒜 h n c hc hc'
  · cases n with
    | zero => exact hc'
    | succ m =>
      obtain ⟨e, he, rfl⟩ := hc'
      exact ⟨e, (cochains_eq_of_forall_eq (R := R) hW h m) ▸ he, rfl⟩

variable {R X} in
/-- For a good family with union `W`, the cochains vanishing on the simplices in `W` and the
cochains relative to the family have the same cohomology. -/
theorem IsGood.bijective_famRestrict {𝒜 : Set (Set X)} {W : Set X} (h : IsGood 𝒜 W) (n : ℕ) :
    Function.Bijective (famRestrict R X h.subset n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ z => ?_
    rw [famRestrict_mk, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact h.mem_coboundaries n z.1 z.2.1 hx
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ c => ?_
    obtain ⟨d, hd, hdc⟩ := h.exists_sub_mem n c.1 c.2
    exact ⟨Submodule.Quotient.mk ⟨d, hd⟩, (famRestrict_mk R X h.subset n ⟨d, hd⟩).trans
      ((mk_eq_mk_iff _ _).2 hdc)⟩


/-! ### The product of relative classes -/

variable {R X} in
/-- Two subsets that have a product form a good family. -/
theorem isGood_pair {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z) (hW : Y ∪ Z = W) :
    IsGood ({Y} ∪ {Z} : Set (Set X)) W := by
  refine ⟨by rw [Set.sUnion_union, Set.sUnion_singleton, Set.sUnion_singleton, hW], ?_⟩
  rcases h with ⟨hY, hZ⟩ | rfl | rfl
  · left
    rintro A (rfl | rfl) <;> assumption
  · right
    rintro A (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by rw [← hW, Set.empty_union])
  · right
    rintro A (rfl | rfl)
    · exact Or.inr (by rw [← hW, Set.union_empty])
    · exact Or.inl rfl

/-- For subsets `Y` and `Z` that have a product, the cohomology of the cochains vanishing on
`Y ∪ Z` is that of the cochains vanishing on `Y` and on `Z`. -/
def triadEquiv {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z) (hW : Y ∪ Z = W) (n : ℕ) :
    relativeSingularCohomology R R X {W} n ≃ₗ[R]
      relativeSingularCohomology R R X ({Y} ∪ {Z}) n :=
  LinearEquiv.ofBijective (famRestrict R X (isGood_pair h hW).subset n)
    ((isGood_pair h hW).bijective_famRestrict n)

/-- The cup product `H^p(X, Y) × H^q(X, Z) ⟶ H^(p+q)(X, Y ∪ Z)` of relative classes. -/
def triadCup {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z) (hW : Y ∪ Z = W) (p q : ℕ) :
    relativeSingularCohomology R R X {Y} p →ₗ[R] relativeSingularCohomology R R X {Z} q →ₗ[R]
      relativeSingularCohomology R R X {W} (p + q) :=
  (cupFam R X {Y} {Z} p q).compr₂ (triadEquiv R X h hW (p + q)).symm.toLinearMap

/-- The product of the classes of cocycles `z` and `w` is the class of any cocycle `d` vanishing on
`Y ∪ Z` that differs from `z ⌣ w` by a coboundary relative to `Y` and `Z`. -/
theorem triadCup_mk {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z) (hW : Y ∪ Z = W) (p q : ℕ)
    (z : relativeSingularCocycles R R X {Y} p) (w : relativeSingularCocycles R R X {Z} q)
    (d : relativeSingularCocycles R R X {W} (p + q))
    (hd : (d : (TopCat.toSSet.obj X) _⦋p + q⦌ → R) - singularCupProduct X z.1 w.1 ∈
      relativeSingularCoboundaries R R X ({Y} ∪ {Z}) (p + q)) :
    triadCup R X h hW p q (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk d := by
  change (triadEquiv R X h hW (p + q)).symm
    (cupFam R X {Y} {Z} p q (Submodule.Quotient.mk z) (Submodule.Quotient.mk w)) = _
  rw [LinearEquiv.symm_apply_eq, cupFam_mk]
  exact ((mk_eq_mk_iff _ _).2 hd).symm

/-- The cup product of two cocycles is cohomologous, relative to `Y` and `Z`, to a cocycle
vanishing on `Y ∪ Z`. -/
theorem exists_triadCup_rep {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (p q : ℕ) (z : relativeSingularCocycles R R X {Y} p)
    (w : relativeSingularCocycles R R X {Z} q) :
    ∃ d : relativeSingularCocycles R R X {W} (p + q),
      (d : (TopCat.toSSet.obj X) _⦋p + q⦌ → R) - singularCupProduct X z.1 w.1 ∈
        relativeSingularCoboundaries R R X ({Y} ∪ {Z}) (p + q) := by
  obtain ⟨d, hd, hdc⟩ := (isGood_pair h hW).exists_sub_mem (p + q) _
    (cup_mem_cocycles_family R X {Y} {Z} z.2 w.2)
  exact ⟨⟨d, hd⟩, hdc⟩

/-! ### Naturality -/

variable {R} in
/-- The pullback of a cochain relative to a family `𝒜` along a map that sends every member of
`𝒜'` into a member of `𝒜` is relative to `𝒜'`. -/
theorem funLeft_mem_cochains {X' X : TopCat.{u}} (f : X' ⟶ X) {𝒜' : Set (Set X')}
    {𝒜 : Set (Set X)} (h : ∀ A' ∈ 𝒜', ∃ A ∈ 𝒜, Set.MapsTo f A' A) (n : ℕ)
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCochains R R X 𝒜 n) :
    LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n⦌)) c ∈
      relativeSingularCochains R R X' 𝒜' n := by
  rw [mem_familyCochains_iff] at hc ⊢
  rintro σ ⟨A', hA', hσ⟩
  obtain ⟨A, hA, hf⟩ := h A' hA'
  exact hc _ ⟨A, hA, by rintro _ ⟨z, rfl⟩; exact hf (hσ ⟨z, rfl⟩)⟩

variable {R} in
/-- The pullback of a coboundary relative to a family `𝒜` along a map that sends every member of
`𝒜'` into a member of `𝒜` is a coboundary relative to `𝒜'`. -/
theorem funLeft_mem_coboundaries {X' X : TopCat.{u}} (f : X' ⟶ X) {𝒜' : Set (Set X')}
    {𝒜 : Set (Set X)} (h : ∀ A' ∈ 𝒜', ∃ A ∈ 𝒜, Set.MapsTo f A' A) (n : ℕ)
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCoboundaries R R X 𝒜 n) :
    LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n⦌)) c ∈
      relativeSingularCoboundaries R R X' 𝒜' n := by
  cases n with
  | zero =>
    have hc0 : c = 0 := (Submodule.mem_bot R).1 hc
    rw [hc0, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨e, he, rfl⟩ := hc
    exact ⟨_, funLeft_mem_cochains f h m he, Connecting.coboundary_funLeft R f m e⟩

/-- The map induced on relative cohomology sends the class of a cocycle to the class of its
pullback. -/
theorem relativeSingularCohomologyMap_mk {X' X : TopCat.{u}} (f : X' ⟶ X) {A : Set X'}
    {B : Set X} (hf : Set.MapsTo f A B) (n : ℕ) (z : relativeSingularCocycles R R X {B} n)
    (z' : relativeSingularCocycles R R X' {A} n)
    (hz : (z' : (TopCat.toSSet.obj X') _⦋n⦌ → R) =
      LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n⦌)) z.1) :
    relativeSingularCohomologyMap R R f hf n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk z' :=
  congrArg Submodule.Quotient.mk (Subtype.ext hz.symm)

/-- The product of relative classes is natural: `f*(xy) = f*(x) f*(y)`. -/
theorem triadCup_natural {X' X : TopCat.{u}} (f : X' ⟶ X) {Y' Z' W' : Set X'} {Y Z W : Set X}
    (h' : TopPair.AdmitsProduct Y' Z') (h : TopPair.AdmitsProduct Y Z) (hW' : Y' ∪ Z' = W')
    (hW : Y ∪ Z = W) (hY : Set.MapsTo f Y' Y) (hZ : Set.MapsTo f Z' Z)
    (hfW : Set.MapsTo f W' W) (p q : ℕ) (x : relativeSingularCohomology R R X {Y} p)
    (y : relativeSingularCohomology R R X {Z} q) :
    relativeSingularCohomologyMap R R f hfW (p + q) (triadCup R X h hW p q x y) =
      triadCup R X' h' hW' p q (relativeSingularCohomologyMap R R f hY p x)
        (relativeSingularCohomologyMap R R f hZ q y) := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  obtain ⟨d, hd⟩ := exists_triadCup_rep R X h hW p q z w
  have hmem : ∀ {𝒜 : Set (Set X)} {A' : Set X'} {n : ℕ} {c : (TopCat.toSSet.obj X) _⦋n⦌ → R}
      (hA : ∃ A ∈ 𝒜, Set.MapsTo f A' A), c ∈ relativeSingularCocycles R R X 𝒜 n →
      LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n⦌)) c ∈
        relativeSingularCocycles R R X' {A'} n := fun {𝒜 A' n c} hA hc =>
    ⟨funLeft_mem_cochains f (fun _ hB => hB ▸ hA) n hc.1, LinearMap.mem_ker.2 (by
      rw [Connecting.coboundary_funLeft, LinearMap.mem_ker.1 hc.2, map_zero])⟩
  let z' : relativeSingularCocycles R R X' {Y'} p :=
    ⟨_, hmem (𝒜 := {Y}) ⟨Y, Set.mem_singleton Y, hY⟩ z.2⟩
  let w' : relativeSingularCocycles R R X' {Z'} q :=
    ⟨_, hmem (𝒜 := {Z}) ⟨Z, Set.mem_singleton Z, hZ⟩ w.2⟩
  let d' : relativeSingularCocycles R R X' {W'} (p + q) :=
    ⟨_, hmem (𝒜 := {W}) ⟨W, Set.mem_singleton W, hfW⟩ d.2⟩
  rw [triadCup_mk R X h hW p q z w d hd,
    relativeSingularCohomologyMap_mk R f hfW (p + q) d d' rfl,
    relativeSingularCohomologyMap_mk R f hY p z z' rfl,
    relativeSingularCohomologyMap_mk R f hZ q w w' rfl]
  refine (triadCup_mk R X' h' hW' p q z' w' d' ?_).symm
  have e : (d' : (TopCat.toSSet.obj X') _⦋p + q⦌ → R) - singularCupProduct X' z'.1 w'.1 =
      LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋p + q⦌))
        ((d : (TopCat.toSSet.obj X) _⦋p + q⦌ → R) - singularCupProduct X z.1 w.1) := by
    rw [map_sub, funLeft_cup]
  rw [e]
  refine funLeft_mem_coboundaries f ?_ (p + q) hd
  rintro A' (rfl | rfl)
  · exact ⟨Y, Or.inl rfl, hY⟩
  · exact ⟨Z, Or.inr rfl, hZ⟩

/-! ### Change of degree -/

/-- Transport of cochains along an equality of degrees. -/
def degCast {n n' : ℕ} (e : n = n') :
    ((TopCat.toSSet.obj X) _⦋n⦌ → R) →ₗ[R] ((TopCat.toSSet.obj X) _⦋n'⦌ → R) :=
  LinearMap.funLeft R R ((TopCat.toSSet.obj X).map (eqToHom (congrArg (fun k => ⦋k⦌) e)).op)

/-- Transport along the equality of a degree with itself is the identity. -/
theorem degCast_rfl {n : ℕ} (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    degCast R X (rfl : n = n) c = c := by
  funext σ
  simp [degCast]

/-- Transport along an equality of degrees preserves the cochains relative to a family. -/
theorem degCast_mem_cochains {𝒜 : Set (Set X)} {n n' : ℕ} (e : n = n')
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCochains R R X 𝒜 n) :
    degCast R X e c ∈ relativeSingularCochains R R X 𝒜 n' := by
  subst e
  rwa [degCast_rfl]

/-- Transport along an equality of degrees preserves the cocycles relative to a family. -/
theorem degCast_mem_cocycles {𝒜 : Set (Set X)} {n n' : ℕ} (e : n = n')
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCocycles R R X 𝒜 n) :
    degCast R X e c ∈ relativeSingularCocycles R R X 𝒜 n' := by
  subst e
  rwa [degCast_rfl]

/-- Transport along an equality of degrees preserves the coboundaries relative to a family. -/
theorem degCast_mem_coboundaries {𝒜 : Set (Set X)} {n n' : ℕ} (e : n = n')
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCoboundaries R R X 𝒜 n) :
    degCast R X e c ∈ relativeSingularCoboundaries R R X 𝒜 n' := by
  subst e
  rwa [degCast_rfl]

/-- Transport of a cup product along an equality of degrees is the cup product in the other
degree. -/
theorem degCast_cupAt {p q n n' : ℕ} (h : p + q = n) (e : n = n')
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → R) (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) :
    degCast R X e (cupAt X n h a b) = cupAt X n' (h.trans e) a b := by
  subst e
  exact degCast_rfl R X _

/-- The cup product of cochains is associative, up to the transport of the degree. -/
theorem degCast_cup_assoc (p q r : ℕ) (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) (c : (TopCat.toSSet.obj X) _⦋r⦌ → R) :
    degCast R X (Nat.add_assoc p q r).symm
        (singularCupProduct X a (singularCupProduct X b c)) =
      singularCupProduct X (singularCupProduct X a b) c :=
  funext fun σ => cup_assoc_apply R X p q r a b c (Nat.add_assoc p q r).symm σ

/-- Two cocycles of equal degrees whose difference, after transport of the degree, is a
coboundary have the same class. -/
theorem heq_mk_of_sub_mem {A : Set X} {n n' : ℕ} (e : n = n')
    (z : relativeSingularCocycles R R X {A} n) (z' : relativeSingularCocycles R R X {A} n')
    (h : degCast R X e z.1 - z'.1 ∈ relativeSingularCoboundaries R R X {A} n') :
    HEq (Submodule.Quotient.mk z : relativeSingularCohomology R R X {A} n)
      (Submodule.Quotient.mk z' : relativeSingularCohomology R R X {A} n') := by
  subst e
  rw [degCast_rfl] at h
  exact heq_of_eq ((mk_eq_mk_iff _ _).2 h)

variable {R} in
/-- The cup product is additive in the first cochain. -/
theorem cup_sub_left {p q : ℕ} (a a' : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → R) :
    singularCupProduct X (a - a') b = singularCupProduct X a b - singularCupProduct X a' b := by
  funext σ
  simp only [singularCupProduct, Pi.sub_apply, sub_mul]

variable {R} in
/-- The cup product is additive in the second cochain. -/
theorem cup_sub_right {p q : ℕ} (a : (TopCat.toSSet.obj X) _⦋p⦌ → R)
    (b b' : (TopCat.toSSet.obj X) _⦋q⦌ → R) :
    singularCupProduct X a (b - b') = singularCupProduct X a b - singularCupProduct X a b' := by
  funext σ
  simp only [singularCupProduct, Pi.sub_apply, mul_sub]

/-! ### Associativity -/

variable {X} in
/-- Three subsets `Y`, `Z`, `V`, such that `Y` and `Z`, `Y ∪ Z` and `V`, and `Z` and `V` have
products, form a good family: they are all open, or at most one of them is not empty. -/
theorem isGood_triple {Y Z V YZ W : Set X} (h₁ : TopPair.AdmitsProduct Y Z)
    (h₂ : TopPair.AdmitsProduct YZ V) (h₃ : TopPair.AdmitsProduct Z V) (hYZ : Y ∪ Z = YZ)
    (hW : YZ ∪ V = W) : IsGood ({Y} ∪ {Z} ∪ {V} : Set (Set X)) W := by
  subst hYZ hW
  refine ⟨by simp only [Set.sUnion_union, Set.sUnion_singleton], ?_⟩
  rcases h₁ with ⟨hY, hZ⟩ | rfl | rfl
  · rcases h₂ with ⟨-, hV⟩ | h | rfl
    · left
      rintro A ((rfl | rfl) | rfl) <;> assumption
    · obtain ⟨rfl, rfl⟩ := Set.union_empty_iff.1 h
      right
      rintro A ((rfl | rfl) | rfl) <;> simp
    · left
      rintro A ((rfl | rfl) | rfl)
      exacts [hY, hZ, isOpen_empty]
  · rcases h₃ with ⟨hZ, hV⟩ | rfl | rfl
    · left
      rintro A ((rfl | rfl) | rfl)
      exacts [isOpen_empty, hZ, hV]
    · right
      rintro A ((rfl | rfl) | rfl) <;> simp
    · right
      rintro A ((rfl | rfl) | rfl) <;> simp
  · rcases h₂ with ⟨hY, hV⟩ | h | rfl
    · left
      rintro A ((rfl | rfl) | rfl)
      exacts [by simpa using hY, isOpen_empty, hV]
    · obtain ⟨rfl, -⟩ := Set.union_empty_iff.1 h
      right
      rintro A ((rfl | rfl) | rfl) <;> simp
    · right
      rintro A ((rfl | rfl) | rfl) <;> simp

/-- The product of relative classes is associative: `x(yz) = (xy)z`, up to the equality of the
degrees. -/
theorem triadCup_assoc {Y Z V YZ ZV W : Set X} (h₁ : TopPair.AdmitsProduct Y Z)
    (h₂ : TopPair.AdmitsProduct YZ V) (h₃ : TopPair.AdmitsProduct Z V)
    (h₄ : TopPair.AdmitsProduct Y ZV) (hYZ : Y ∪ Z = YZ) (hW : YZ ∪ V = W) (hZV : Z ∪ V = ZV)
    (hW' : Y ∪ ZV = W) (p q r : ℕ) (u : relativeSingularCohomology R R X {Y} p)
    (v : relativeSingularCohomology R R X {Z} q) (w : relativeSingularCohomology R R X {V} r) :
    HEq (triadCup R X h₄ hW' p (q + r) u (triadCup R X h₃ hZV q r v w))
      (triadCup R X h₂ hW (p + q) r (triadCup R X h₁ hYZ p q u v) w) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  induction w using Submodule.Quotient.induction_on with | _ w => ?_
  obtain ⟨d₁, hd₁⟩ := exists_triadCup_rep R X h₁ hYZ p q u v
  obtain ⟨d₃, hd₃⟩ := exists_triadCup_rep R X h₃ hZV q r v w
  obtain ⟨e₂, he₂⟩ := exists_triadCup_rep R X h₂ hW (p + q) r d₁ w
  obtain ⟨e₄, he₄⟩ := exists_triadCup_rep R X h₄ hW' p (q + r) u d₃
  rw [triadCup_mk R X h₁ hYZ p q u v d₁ hd₁, triadCup_mk R X h₃ hZV q r v w d₃ hd₃,
    triadCup_mk R X h₂ hW (p + q) r d₁ w e₂ he₂, triadCup_mk R X h₄ hW' p (q + r) u d₃ e₄ he₄]
  refine heq_mk_of_sub_mem R X (Nat.add_assoc p q r).symm e₄ e₂ ?_
  have hg := isGood_triple h₁ h₂ h₃ hYZ hW
  refine hg.mem_coboundaries (p + q + r) _
    (sub_mem (degCast_mem_cochains R X _ e₄.2.1) e₂.2.1) ?_
  have hYZ' : Y ⊆ YZ := hYZ ▸ Set.subset_union_left
  have hZYZ : Z ⊆ YZ := hYZ ▸ Set.subset_union_right
  have hZZV : Z ⊆ ZV := hZV ▸ Set.subset_union_left
  have hVZV : V ⊆ ZV := hZV ▸ Set.subset_union_right
  have m₁ : ∀ A ∈ ({Y} ∪ {Z} ∪ {V} : Set (Set X)), ∃ B ∈ ({YZ} ∪ {V} : Set (Set X)), A ⊆ B := by
    rintro A ((rfl | rfl) | rfl)
    · exact ⟨YZ, Or.inl rfl, hYZ'⟩
    · exact ⟨YZ, Or.inl rfl, hZYZ⟩
    · exact ⟨A, Or.inr rfl, subset_rfl⟩
  have m₂ : ∀ A ∈ ({Y} ∪ {Z} ∪ {V} : Set (Set X)), ∃ B ∈ ({Y} ∪ {ZV} : Set (Set X)), A ⊆ B := by
    rintro A ((rfl | rfl) | rfl)
    · exact ⟨A, Or.inl rfl, subset_rfl⟩
    · exact ⟨ZV, Or.inr rfl, hZZV⟩
    · exact ⟨ZV, Or.inr rfl, hVZV⟩
  have t₁ := coboundaries_mono (R := R) m₂ (p + q + r)
    (degCast_mem_coboundaries R X (Nat.add_assoc p q r).symm he₄)
  have t₂ : degCast R X (Nat.add_assoc p q r).symm
      (singularCupProduct X u.1 (d₃.1 - singularCupProduct X v.1 w.1)) ∈
      relativeSingularCoboundaries R R X ({Y} ∪ {Z} ∪ {V}) (p + q + r) := by
    have h := cupAt_mem_coboundaries_of_right R X {Y} ({Z} ∪ {V}) (p + (q + r)) rfl u.1 u.2
      (d₃.1 - singularCupProduct X v.1 w.1) hd₃
    rw [← Set.union_assoc] at h
    exact degCast_mem_coboundaries R X _ h
  have t₃ := coboundaries_mono (R := R) m₁ (p + q + r) he₂
  have t₄ := cupAt_mem_coboundaries_of_left R X ({Y} ∪ {Z}) {V} (p + q + r) rfl
    (d₁.1 - singularCupProduct X u.1 v.1) hd₁ w.1 w.2
  have key : degCast R X (Nat.add_assoc p q r).symm e₄.1 - e₂.1 =
      degCast R X (Nat.add_assoc p q r).symm (e₄.1 - singularCupProduct X u.1 d₃.1) +
        degCast R X (Nat.add_assoc p q r).symm
          (singularCupProduct X u.1 (d₃.1 - singularCupProduct X v.1 w.1)) -
        (e₂.1 - singularCupProduct X d₁.1 w.1) -
        singularCupProduct X (d₁.1 - singularCupProduct X u.1 v.1) w.1 := by
    rw [map_sub, cup_sub_right, map_sub, cup_sub_left, degCast_cup_assoc]
    abel
  rw [key]
  exact sub_mem (sub_mem (add_mem t₁ t₂) t₃) t₄

/-! ### The case of an empty first subset, and the unit -/

/-- For a first subset contained in the second, the product of relative classes is the product
`cupRel` of cochains. -/
theorem triadCup_eq_cupRel {E A : Set X} (h : TopPair.AdmitsProduct E A) (hW : E ∪ A = A)
    (p q : ℕ) (x : relativeSingularCohomology R R X {E} p)
    (y : relativeSingularCohomology R R X {A} q) :
    triadCup R X h hW p q x y = cupRel R X E A p q x y := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  rw [cupRel_mk]
  refine triadCup_mk R X h hW p q z w _ ?_
  rw [sub_self]
  exact Submodule.zero_mem _

/-- The class of the cochain with the value `1` on every point is a right unit. -/
theorem triadCup_one_right {A E : Set X} (h : TopPair.AdmitsProduct A E) (hW : A ∪ E = A)
    (p : ℕ) (x : relativeSingularCohomology R R X {A} p)
    (one : relativeSingularCocycles R R X {E} 0) (hone : one.1 = fun _ => 1) :
    triadCup R X h hW p 0 x (Submodule.Quotient.mk one) = x := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  refine triadCup_mk R X h hW p 0 z one z ?_
  rw [hone, cup_one, sub_self]
  exact Submodule.zero_mem _

/-- The class of the cochain with the value `1` on every point is a left unit, up to the equality
of the degrees. -/
theorem triadCup_one_left {E A : Set X} (h : TopPair.AdmitsProduct E A) (hW : E ∪ A = A)
    (q : ℕ) (one : relativeSingularCocycles R R X {E} 0) (hone : one.1 = fun _ => 1)
    (y : relativeSingularCohomology R R X {A} q) :
    HEq (triadCup R X h hW 0 q (Submodule.Quotient.mk one) y) y := by
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  rw [triadCup_eq_cupRel, cupRel_mk]
  refine heq_mk R (Nat.zero_add q) _ w fun σ => ?_
  simp only [singularCupProduct, hone, one_mul]
  refine congrArg w.1 ((Reversal.map_eqToHom X (Nat.zero_add q)
    (SimplexCategory.subinterval 0 q le_rfl) (𝟙 _) (fun i => ?_) σ).trans ?_)
  · simp [SimplexCategory.subinterval]
  · simp

/-! ### Graded commutativity -/

/-- The product of relative classes is graded commutative: `xy = (-1)^(pq) yx`. -/
theorem triadCup_comm {Y Z W : Set X} (h : TopPair.AdmitsProduct Y Z)
    (h' : TopPair.AdmitsProduct Z Y) (hW : Y ∪ Z = W) (hW' : Z ∪ Y = W) (p q : ℕ)
    (x : relativeSingularCohomology R R X {Y} p) (y : relativeSingularCohomology R R X {Z} q) :
    triadCup R X h hW p q x y =
      (-1 : R) ^ (p * q) •
        Reversal.relCast R X W (Nat.add_comm q p) (triadCup R X h' hW' q p y x) := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  obtain ⟨d, hd⟩ := exists_triadCup_rep R X h hW p q z w
  obtain ⟨d', hd'⟩ := exists_triadCup_rep R X h' hW' q p w z
  rw [triadCup_mk R X h hW p q z w d hd, triadCup_mk R X h' hW' q p w z d' hd']
  let d'' : relativeSingularCocycles R R X {W} (p + q) :=
    ⟨degCast R X (Nat.add_comm q p) d'.1, degCast_mem_cocycles R X _ d'.2⟩
  rw [Reversal.relCast_mk R X W (Nat.add_comm q p) d' d'' (fun σ => rfl),
    ← Submodule.Quotient.mk_smul, mk_eq_mk_iff]
  refine (isGood_pair h hW).mem_coboundaries (p + q) _
    (sub_mem d.2.1 (Submodule.smul_mem _ _ d''.2.1)) ?_
  have t₂ := cupAt_sub_swap_mem R X {Y} {Z} (p + q) rfl (Nat.add_comm q p) z.1 z.2 w.1 w.2
  have t₃ : degCast R X (Nat.add_comm q p) (d'.1 - singularCupProduct X w.1 z.1) ∈
      relativeSingularCoboundaries R R X ({Y} ∪ {Z}) (p + q) := by
    have h := degCast_mem_coboundaries R X (Nat.add_comm q p) hd'
    rwa [Set.union_comm] at h
  have e : degCast R X (Nat.add_comm q p) (singularCupProduct X w.1 z.1) =
      cupAt X (p + q) (Nat.add_comm q p) w.1 z.1 :=
    degCast_cupAt R X rfl (Nat.add_comm q p) w.1 z.1
  have key : (d : (TopCat.toSSet.obj X) _⦋p + q⦌ → R) - (-1 : R) ^ (p * q) • d''.1 =
      (d.1 - singularCupProduct X z.1 w.1) +
        (cupAt X (p + q) rfl z.1 w.1 -
          (-1 : R) ^ (p * q) • cupAt X (p + q) (Nat.add_comm q p) w.1 z.1) -
        (-1 : R) ^ (p * q) •
          degCast R X (Nat.add_comm q p) (d'.1 - singularCupProduct X w.1 z.1) := by
    rw [map_sub, e, smul_sub]
    change _ = d.1 - cupAt X (p + q) rfl z.1 w.1 + _ - _
    abel
  rw [Submodule.coe_smul, key]
  exact sub_mem (add_mem hd t₂) (Submodule.smul_mem _ _ t₃)

end SingularCup
