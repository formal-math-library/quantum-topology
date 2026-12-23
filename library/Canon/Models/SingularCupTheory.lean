/-
The cup product on singular cohomology as a functor on pairs of spaces.
-/
import Canon.Models.SingularCupTriad

/-!
# The products of singular cohomology

For a commutative ring `R` the singular cohomology groups `Hⁿ(X, Y; R)` of the pairs of a space
`X` and a subset `Y`, as the functors `SingularCohomology.cohomology R R n` on pairs, carry the
products `Hⁿ(X, Y) × Hᵐ(X, Z) ⟶ Hᵏ(X, W)` for `W = Y ∪ Z` and `k = n + m`, when `Y` and `Z` are
open or one of them is empty.  They are the cup products `SingularCup.triadCup` of relative
cochains, for integer degrees.

## Main definitions and statements

* `SingularCup.subEquiv`: the group `Hᵏ(X, Y)` is the cohomology of the cochains of `X` that
  vanish on the simplices in `Y`.
* `SingularCup.triadMul`: the products.
* `SingularCup.triadOne`: the unit of `H⁰(X)`.
* `SingularCup.map_triadMul`, `SingularCup.triadMul_assoc`, `SingularCup.one_triadMul`,
  `SingularCup.triadMul_one`, `SingularCup.map_triadOne`, `SingularCup.triadMul_comm`: the
  products are natural, associative, unital and graded commutative.
* `SingularCup.δ_triadMul`: they are compatible with the connecting homomorphisms.
* `SingularCup.natCast_eq_zero_of_nsmul_triadOne`: the multiples of the unit of a non-empty
  space.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularExcision
  SingularCohomology

namespace SingularCup

variable (R : Type u) [CommRing R]

/-! ### Change of the subset -/

/-- The identification of the cohomology groups relative to equal subsets. -/
def relSetCongr {X : TopCat.{u}} {A B : Set X} (h : A = B) (k : ℕ) :
    relativeSingularCohomology R R X {A} k ≃+ relativeSingularCohomology R R X {B} k :=
  h ▸ AddEquiv.refl _

/-- The identification for a subset and itself is the identity. -/
theorem relSetCongr_rfl {X : TopCat.{u}} {A : Set X} (k : ℕ)
    (c : relativeSingularCohomology R R X {A} k) : relSetCongr R (rfl : A = A) k c = c :=
  rfl

/-- The inverse of the identification for a subset and itself is the identity. -/
theorem relSetCongr_symm_rfl {X : TopCat.{u}} {A : Set X} (k : ℕ)
    (c : relativeSingularCohomology R R X {A} k) :
    (relSetCongr R (rfl : A = A) k).symm c = c :=
  rfl

/-- The identifications for equal subsets commute with the maps induced by a map of spaces. -/
theorem relSetCongr_map {X' X : TopCat.{u}} (f : X' ⟶ X) {A A' : Set X'} {B B' : Set X}
    (hA : A = A') (hB : B = B') (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f A' B') (k : ℕ)
    (c : relativeSingularCohomology R R X {B} k) :
    relSetCongr R hA k (relativeSingularCohomologyMap R R f hf k c) =
      relativeSingularCohomologyMap R R f hf' k (relSetCongr R hB k c) := by
  subst hA hB
  rfl

/-- The image of the subspace of the pair of a subset `Y` is `Y`. -/
theorem range_ofSubset_map {X : TopCat.{u}} (Y : Set X) :
    (Set.range (ofSubset Y).map : Set X) = Y := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The singular cohomology group of the pair of a subset `Y` of `X`, as the cohomology of the
cochains of `X` that vanish on the simplices in `Y`. -/
def subEquiv {X : TopCat.{u}} (Y : Set X) (k : ℕ) :
    (cohomology R (ModuleCat.of R R) (Int.ofNat k)).obj (op (ofSubset Y)) ≃+
      relativeSingularCohomology R R X {Y} k :=
  (pairEquiv R (ofSubset Y) k).trans (relSetCongr R (range_ofSubset_map Y) k)

/-- The identification `subEquiv` is `pairEquiv` followed by the identification for the image of
the subspace. -/
theorem subEquiv_apply {X : TopCat.{u}} (Y : Set X) (k : ℕ)
    (x : (cohomology R (ModuleCat.of R R) (Int.ofNat k)).obj (op (ofSubset Y))) :
    subEquiv R Y k x = relSetCongr R (range_ofSubset_map Y) k (pairEquiv R (ofSubset Y) k x) :=
  rfl

/-- The identification `subEquiv` is natural in the pair of a space and a subset. -/
theorem subEquiv_natural {X' X : TopCat.{u}} (f : X' ⟶ X) {Y' : Set X'} {Y : Set X}
    (hf : Set.MapsTo f Y' Y) (k : ℕ)
    (x : (cohomology R (ModuleCat.of R R) (Int.ofNat k)).obj (op (ofSubset Y))) :
    subEquiv R Y' k
        (((cohomology R (ModuleCat.of R R) (Int.ofNat k)).map (subsetMap f hf).op).hom x) =
      relativeSingularCohomologyMap R R f hf k (subEquiv R Y k x) := by
  rw [subEquiv_apply, subEquiv_apply, pairEquiv_natural]
  exact relSetCongr_map R f (range_ofSubset_map Y') (range_ofSubset_map Y)
    (mapsTo_range (subsetMap f hf)) hf k _

/-! ### The product -/

/-- The product of classes of natural degrees. -/
def triadMulNat {X : TopCat.{u}} {Y Z W : Set X} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (a b : ℕ) :
    (cohomology R (ModuleCat.of R R) (Int.ofNat a)).obj (op (ofSubset Y)) →+
      (cohomology R (ModuleCat.of R R) (Int.ofNat b)).obj (op (ofSubset Z)) →+
        (cohomology R (ModuleCat.of R R) (Int.ofNat (a + b))).obj (op (ofSubset W)) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (subEquiv R W (a + b)).symm
      (triadCup R X h hW a b (subEquiv R Y a x) (subEquiv R Z b y)))
      fun y y' => by simp only [map_add])
    fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]

/-- The product `Hⁿ(X, Y) × Hᵐ(X, Z) ⟶ Hᵏ(X, W)` of singular cohomology classes, for
`W = Y ∪ Z` and `k = n + m`. -/
def triadMul {X : TopCat.{u}} {Y Z W : Set X} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    {n m k : ℤ} (hk : n + m = k) :
    (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y)) →+
      (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset Z)) →+
        (cohomology R (ModuleCat.of R R) k).obj (op (ofSubset W)) :=
  match n, m, hk with
  | Int.ofNat a, Int.ofNat b, hk =>
      (triadMulNat R h hW a b).compr₂ (castDeg R (ofSubset W) (hk : Int.ofNat (a + b) = k))
  | Int.ofNat _, Int.negSucc _, _ => 0
  | Int.negSucc _, _, _ => 0

/-- The product of classes of natural degrees `a` and `b`, in terms of cochains. -/
theorem triadMul_ofNat {X : TopCat.{u}} {Y Z W : Set X} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (a b : ℕ) {k : ℤ} (hk : Int.ofNat a + Int.ofNat b = k)
    (x : (cohomology R (ModuleCat.of R R) (Int.ofNat a)).obj (op (ofSubset Y)))
    (y : (cohomology R (ModuleCat.of R R) (Int.ofNat b)).obj (op (ofSubset Z))) :
    triadMul R h hW hk x y = castDeg R (ofSubset W) (hk : Int.ofNat (a + b) = k)
      ((subEquiv R W (a + b)).symm
        (triadCup R X h hW a b (subEquiv R Y a x) (subEquiv R Z b y))) :=
  rfl

/-- The product is natural: `f*(uv) = f*(u) f*(v)`. -/
theorem map_triadMul {X' X : TopCat.{u}} (f : X' ⟶ X) {Y' Z' W' : Set X'} {Y Z W : Set X}
    {n m k : ℤ} (h' : AdmitsProduct Y' Z') (h : AdmitsProduct Y Z) (hW' : Y' ∪ Z' = W')
    (hW : Y ∪ Z = W) (hk : n + m = k) (hY : Set.MapsTo f Y' Y) (hZ : Set.MapsTo f Z' Z)
    (hfW : Set.MapsTo f W' W) (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y)))
    (v : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset Z))) :
    ((cohomology R (ModuleCat.of R R) k).map (subsetMap f hfW).op).hom (triadMul R h hW hk u v) =
      triadMul R h' hW' hk (((cohomology R (ModuleCat.of R R) n).map (subsetMap f hY).op).hom u)
        (((cohomology R (ModuleCat.of R R) m).map (subsetMap f hZ).op).hom v) := by
  rcases n with a | a <;> rcases m with b | b
  · subst hk
    apply (subEquiv R W' (a + b)).injective
    rw [triadMul_ofNat, triadMul_ofNat]
    simp only [castDeg, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
    refine (subEquiv_natural R f hfW (a + b) _).trans ?_
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      triadCup_natural R f h' h hW' hW hY hZ hfW, subEquiv_natural, subEquiv_natural]
  all_goals
    simp only [triadMul, AddMonoidHom.zero_apply, map_zero]

/-- Classes of equal natural degrees that are equal up to the equality of the degrees correspond
to classes equal up to the change of degree. -/
theorem castDeg_subEquiv_symm {X : TopCat.{u}} (Y : Set X) {n n' : ℕ} (e : n = n')
    (t : relativeSingularCohomology R R X {Y} n) (t' : relativeSingularCohomology R R X {Y} n')
    (h : HEq t t') (h' : Int.ofNat n = Int.ofNat n') :
    castDeg R (ofSubset Y) h' ((subEquiv R Y n).symm t) = (subEquiv R Y n').symm t' := by
  subst e
  cases h
  simp only [castDeg, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]

/-- The change of degree of a class, in terms of the transport of the degree of cochains. -/
theorem castDeg_subEquiv_relCast {X : TopCat.{u}} (W : Set X) {N N' : ℕ} (e : N = N') {k : ℤ}
    (h₁ : Int.ofNat N = k) (h₂ : Int.ofNat N' = k)
    (c : relativeSingularCohomology R R X {W} N) :
    castDeg R (ofSubset W) h₁ ((subEquiv R W N).symm c) =
      castDeg R (ofSubset W) h₂ ((subEquiv R W N').symm (Reversal.relCast R X W e c)) := by
  subst e
  rfl

/-- The product is associative: `(uv)w = u(vw)`. -/
theorem triadMul_assoc {X : TopCat.{u}} {Y Z V YZ ZV W : Set X} {n m l nm ml k : ℤ}
    (h₁ : AdmitsProduct Y Z) (h₂ : AdmitsProduct YZ V) (h₃ : AdmitsProduct Z V)
    (h₄ : AdmitsProduct Y ZV) (hYZ : Y ∪ Z = YZ) (hW : YZ ∪ V = W) (hZV : Z ∪ V = ZV)
    (hW' : Y ∪ ZV = W) (e₁ : n + m = nm) (e₂ : nm + l = k) (e₃ : m + l = ml) (e₄ : n + ml = k)
    (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y)))
    (v : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset Z)))
    (w : (cohomology R (ModuleCat.of R R) l).obj (op (ofSubset V))) :
    triadMul R h₂ hW e₂ (triadMul R h₁ hYZ e₁ u v) w =
      triadMul R h₄ hW' e₄ u (triadMul R h₃ hZV e₃ v w) := by
  cases n with
  | negSucc a =>
    have := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero a)
      (op (ofSubset Y))
    rw [Subsingleton.elim u 0]
    simp only [map_zero, AddMonoidHom.zero_apply]
  | ofNat a =>
  cases m with
  | negSucc b =>
    have := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero b)
      (op (ofSubset Z))
    rw [Subsingleton.elim v 0]
    simp only [map_zero, AddMonoidHom.zero_apply]
  | ofNat b =>
  cases l with
  | negSucc c =>
    have := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero c)
      (op (ofSubset V))
    rw [Subsingleton.elim w 0]
    simp only [map_zero]
  | ofNat c =>
  obtain rfl : nm = Int.ofNat (a + b) := e₁.symm
  obtain rfl : ml = Int.ofNat (b + c) := e₃.symm
  obtain rfl : k = Int.ofNat (a + b + c) := e₂.symm
  rw [triadMul_ofNat, triadMul_ofNat, triadMul_ofNat, triadMul_ofNat]
  rw [castDeg_self, castDeg_self, castDeg_self, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  symm
  apply castDeg_subEquiv_symm R W (Nat.add_assoc a b c).symm
  exact triadCup_assoc R X h₁ h₂ h₃ h₄ hYZ hW hZV hW' a b c _ _ _

/-! ### The unit -/

/-- The cochain with the value `1` on every point is a cocycle. -/
theorem one_mem_cocycles_empty (X : TopCat.{u}) :
    (fun _ => (1 : R)) ∈ relativeSingularCocycles R R X {(∅ : Set X)} 0 := by
  refine Submodule.mem_inf.2 ⟨(mem_familyCochains_iff R X _ _ _).2 ?_, ?_⟩
  · rintro σ ⟨A, rfl, hσ⟩
    rw [Set.subset_empty_iff] at hσ
    exact absurd hσ (Set.range_nonempty _).ne_empty
  · simp only [singularCocycles, LinearMap.mem_ker]
    funext σ
    simp [singularCochainCoboundary, Fin.sum_univ_two]

/-- The unit of `H⁰(X)`: the class of the cochain with the value `1` on every point. -/
def triadOne (X : TopCat.{u}) :
    (cohomology R (ModuleCat.of R R) 0).obj (op (ofSubset (∅ : Set X))) :=
  (subEquiv R (∅ : Set X) 0).symm
    (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_cocycles_empty R X⟩)

/-- The unit is the class of the cochain with the value `1` on every point. -/
theorem subEquiv_triadOne (X : TopCat.{u}) :
    subEquiv R (∅ : Set X) 0 (triadOne R X) =
      Submodule.Quotient.mk ⟨fun _ => 1, one_mem_cocycles_empty R X⟩ :=
  (subEquiv R (∅ : Set X) 0).apply_symm_apply _

/-- If a multiple `k • 1` of the unit of a non-empty space vanishes, then `k = 0` in `R`. -/
theorem natCast_eq_zero_of_nsmul_triadOne {X : TopCat.{u}} [Nonempty X] (k : ℕ)
    (h : k • triadOne R X = 0) : (k : R) = 0 := by
  have h₁ := congrArg (subEquiv R (∅ : Set X) 0) h
  rw [map_nsmul, subEquiv_triadOne, map_zero] at h₁
  have h₃ : (Submodule.Quotient.mk (k • (⟨fun _ => 1, one_mem_cocycles_empty R X⟩ :
      relativeSingularCocycles R R X {(∅ : Set X)} 0)) :
      relativeSingularCohomology R R X {(∅ : Set X)} 0) = 0 :=
    (map_nsmul (Submodule.mkQ _) k _).trans h₁
  have h₄ : ((k • (⟨fun _ => 1, one_mem_cocycles_empty R X⟩ :
      relativeSingularCocycles R R X {(∅ : Set X)} 0) :
      relativeSingularCocycles R R X {(∅ : Set X)} 0) : (TopCat.toSSet.obj X) _⦋0⦌ → R) = 0 :=
    (Submodule.mem_bot R).1 (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h₃))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h₅ := congrFun h₄ ((X.toSSetObjEquiv _).symm (ContinuousMap.const _ x₀))
  simpa using h₅

/-- The unit is a left unit: `1u = u`. -/
theorem one_triadMul {X : TopCat.{u}} {Y : Set X} {n : ℤ} (h : AdmitsProduct ∅ Y)
    (hW : ∅ ∪ Y = Y) (hk : 0 + n = n)
    (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y))) :
    triadMul R h hW hk (triadOne R X) u = u := by
  rcases n with b | b
  · change castDeg R (ofSubset Y) hk ((subEquiv R Y (0 + b)).symm
      (triadCup R X h hW 0 b (subEquiv R ∅ 0 (triadOne R X)) (subEquiv R Y b u))) = u
    rw [subEquiv_triadOne]
    exact (castDeg_subEquiv_symm R Y (Nat.zero_add b) _ _
      (triadCup_one_left R X h hW b _ rfl _) _).trans ((subEquiv R Y b).symm_apply_apply u)
  · exact (subsingleton_cohomology_of_neg R _ (Int.negSucc_lt_zero b) _).elim _ _

/-- The unit is a right unit: `u1 = u`. -/
theorem triadMul_one {X : TopCat.{u}} {Y : Set X} {n : ℤ} (h : AdmitsProduct Y ∅)
    (hW : Y ∪ ∅ = Y) (hk : n + 0 = n)
    (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y))) :
    triadMul R h hW hk u (triadOne R X) = u := by
  rcases n with a | a
  · change castDeg R (ofSubset Y) hk ((subEquiv R Y (a + 0)).symm
      (triadCup R X h hW a 0 (subEquiv R Y a u) (subEquiv R ∅ 0 (triadOne R X)))) = u
    rw [subEquiv_triadOne, triadCup_one_right R X h hW a _ _ rfl, castDeg_self]
    exact (subEquiv R Y a).symm_apply_apply u
  · exact (subsingleton_cohomology_of_neg R _ (Int.negSucc_lt_zero a) _).elim _ _

/-- The unit is natural: `f*(1) = 1`. -/
theorem map_triadOne {X' X : TopCat.{u}} (f : X' ⟶ X)
    (h : Set.MapsTo f (∅ : Set X') (∅ : Set X)) :
    ((cohomology R (ModuleCat.of R R) 0).map (subsetMap f h).op).hom (triadOne R X) =
      triadOne R X' := by
  apply (subEquiv R (∅ : Set X') 0).injective
  refine (subEquiv_natural R f h 0 _).trans ?_
  rw [subEquiv_triadOne, subEquiv_triadOne]
  exact relativeSingularCohomologyMap_mk R f h 0 _ _ rfl

/-! ### Graded commutativity -/

/-- The product is graded commutative: `uv = (-1)^(nm) vu`. -/
theorem triadMul_comm {X : TopCat.{u}} {Y Z W : Set X} {n m k : ℤ} (h : AdmitsProduct Y Z)
    (h' : AdmitsProduct Z Y) (hW : Y ∪ Z = W) (hW' : Z ∪ Y = W) (hk : n + m = k)
    (hk' : m + n = k) (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset Y)))
    (v : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset Z))) :
    triadMul R h hW hk u v = ((n * m).negOnePow : ℤ) • triadMul R h' hW' hk' v u := by
  rcases n with a | a <;> rcases m with b | b
  · rw [triadMul_ofNat, triadMul_ofNat,
      castDeg_subEquiv_relCast R W (Nat.add_comm b a) hk' hk, triadCup_comm R X h h' hW hW',
      ← map_zsmul, ← map_zsmul, Reversal.negOnePow_smul R a b]
  all_goals exact (smul_zero _).symm

/-! ### Compatibility with the connecting homomorphisms -/

/-- The product of a class on `X` and a class relative to a subset, in terms of the product
`cupRel` of cochains, for subsets given up to equality. -/
theorem triadCup_eq_cupRel_aux {X : TopCat.{u}} {E₀ E E' A A' : Set X} (hE : E₀ = E)
    (hA : A' = A) (g : X ⟶ X) (hg : g = 𝟙 X) (hg' : Set.MapsTo g E' E₀)
    (h : AdmitsProduct E A) (hW : E ∪ A = A) (p q : ℕ)
    (c₀ : relativeSingularCohomology R R X {E₀} p)
    (y' : relativeSingularCohomology R R X {A'} q) :
    (relSetCongr R hA (p + q)).symm
        (triadCup R X h hW p q (relSetCongr R hE p c₀) (relSetCongr R hA q y')) =
      cupRel R X E' A' p q (relativeSingularCohomologyMap R R g hg' p c₀) y' := by
  subst hE hA hg
  induction c₀ using Submodule.Quotient.induction_on with | _ z => ?_
  induction y' using Submodule.Quotient.induction_on with | _ w => ?_
  rw [relSetCongr_symm_rfl, relSetCongr_rfl, relSetCongr_rfl, triadCup_eq_cupRel, cupRel_mk]
  have e : LinearMap.funLeft R R ((TopCat.toSSet.map (𝟙 X)).app (op ⦋p⦌)) z.1 = z.1 := by
    funext σ
    simp
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (fun c => singularCupProduct X c w.1) e.symm))

/-- For an empty first subset the product is the product of an absolute and a relative
class. -/
theorem triadMul_eq_relCupZ {X : TopCat.{u}} {Y : Set X} {n m k : ℤ} (h : AdmitsProduct ∅ Y)
    (hW : ∅ ∪ Y = Y) (hk : n + m = k)
    (x : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset (∅ : Set X))))
    (y : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset Y))) :
    triadMul R h hW hk x y =
      relCupZ R (ofSubset Y) hk
        (((cohomology R (ModuleCat.of R R) n).map (j (ofSubset (∅ : Set X))).op).hom x) y := by
  rcases n with a | a <;> rcases m with b | b
  · rw [triadMul_ofNat]
    change castDeg R (ofSubset Y) hk ((pairEquiv R (ofSubset Y) (a + b)).symm
        ((relSetCongr R (range_ofSubset_map Y) (a + b)).symm _)) =
      castDeg R (ofSubset Y) hk ((pairEquiv R (ofSubset Y) (a + b)).symm
        (cupRel R X (absSet X) (Set.range (ofSubset Y).map) a b
          (pairEquiv R (incl.obj X) a
            (((cohomology R (ModuleCat.of R R) _).map (j (ofSubset (∅ : Set X))).op).hom x))
          (pairEquiv R (ofSubset Y) b y)))
    refine congrArg
      (fun c => castDeg R (ofSubset Y) hk ((pairEquiv R (ofSubset Y) (a + b)).symm c)) ?_
    refine (triadCup_eq_cupRel_aux R (range_ofSubset_map (∅ : Set X)) (range_ofSubset_map Y)
      (Hom.fst (j (ofSubset (∅ : Set X)))) rfl (mapsTo_range (j (ofSubset (∅ : Set X)))) h hW
      a b (pairEquiv R (ofSubset (∅ : Set X)) a x) (pairEquiv R (ofSubset Y) b y)).trans ?_
    exact congrArg (fun c => cupRel R X (absSet X) (Set.range (ofSubset Y).map) a b c
        (pairEquiv R (ofSubset Y) b y))
      (pairEquiv_natural R (incl.obj X) (ofSubset (∅ : Set X)) (j (ofSubset (∅ : Set X))) a
        x).symm
  all_goals rfl

/-- Restricting from `X` to the subspace `Y` commutes with forgetting the empty subspace. -/
theorem j_comp_subsetMap {X : TopCat.{u}} (Y : Set X)
    (hi : Set.MapsTo (ofSubset Y).map (∅ : Set (TopCat.of ↥Y)) (∅ : Set X)) :
    j (ofSubset (∅ : Set (TopCat.of ↥Y))) ≫ subsetMap (ofSubset Y).map hi =
      incl.map (ofSubset Y).map ≫ j (ofSubset (∅ : Set X)) := by
  ext x <;> first | rfl | cases x

/-- The signs of two applications of graded commutativity and of the connecting homomorphism
cancel. -/
theorem negOnePow_smul_aux (n m : ℤ) {M : Type*} [AddCommGroup M] (x : M) :
    ((n * m).negOnePow : ℤ) • ((m.negOnePow : ℤ) • (((m * (n + 1)).negOnePow : ℤ) • x)) = x := by
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, Int.negOnePow_even _ ⟨n * m + m, by ring⟩, Units.val_one, one_smul]

/-- The product is compatible with the connecting homomorphism `d : Hⁿ(Y) ⟶ Hⁿ⁺¹(X, Y)` of a
subset `Y` of `X` with inclusion `i`: `d(u · i*(v)) = d(u) · v`. -/
theorem δ_triadMul {X : TopCat.{u}} (Y : Set X) {n m k : ℤ} (hk : n + m = k)
    (hk' : n + 1 + m = k + 1) (h : AdmitsProduct (∅ : Set (TopCat.of ↥Y)) ∅)
    (h' : AdmitsProduct Y ∅) (hW : (∅ : Set (TopCat.of ↥Y)) ∪ ∅ = ∅) (hW' : Y ∪ ∅ = Y)
    (hi : Set.MapsTo (ofSubset Y).map (∅ : Set (TopCat.of ↥Y)) (∅ : Set X))
    (u : (cohomology R (ModuleCat.of R R) n).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y)))))
    (v : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset (∅ : Set X)))) :
    ((SingularCohomology.δ R (ModuleCat.of R R) k).app (op (ofSubset Y))).hom
        (((cohomology R (ModuleCat.of R R) k).map (j (ofSubset (∅ : Set (TopCat.of ↥Y)))).op).hom
          (triadMul R h hW hk u
            (((cohomology R (ModuleCat.of R R) m).map (subsetMap (ofSubset Y).map hi).op).hom
              v))) =
      triadMul R h' hW' hk'
        (((SingularCohomology.δ R (ModuleCat.of R R) n).app (op (ofSubset Y))).hom
          (((cohomology R (ModuleCat.of R R) n).map
            (j (ofSubset (∅ : Set (TopCat.of ↥Y)))).op).hom u)) v := by
  have hmn : m + n = k := (add_comm m n).trans hk
  have hmn' : m + (n + 1) = k + 1 := by omega
  have h'' : AdmitsProduct (∅ : Set X) Y := Or.inr (Or.inl rfl)
  have hW'' : (∅ : Set X) ∪ Y = Y := Set.empty_union Y
  -- the restrictions to the subspace, the classes on the subspace and on the space
  let r (l : ℤ) := ((cohomology R (ModuleCat.of R R) l).map
    (j (ofSubset (∅ : Set (TopCat.of ↥Y)))).op).hom
  let a : (incl.op ⋙ cohomology R (ModuleCat.of R R) n).obj (op (TopCat.of ↥Y)) := r n u
  let b : (incl.op ⋙ cohomology R (ModuleCat.of R R) m).obj (op X) :=
    ((cohomology R (ModuleCat.of R R) m).map (j (ofSubset (∅ : Set X))).op).hom v
  let ib : (incl.op ⋙ cohomology R (ModuleCat.of R R) m).obj (op (TopCat.of ↥Y)) :=
    ((incl.op ⋙ cohomology R (ModuleCat.of R R) m).map (ofSubset Y).map.op).hom b
  let t : (cohomology R (ModuleCat.of R R) m).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y)))) :=
    ((cohomology R (ModuleCat.of R R) m).map (subsetMap (ofSubset Y).map hi).op).hom v
  let d (l : ℤ) := ((SingularCohomology.δ R (ModuleCat.of R R) l).app (op (ofSubset Y))).hom
  have s₃ : r m t = ib :=
    (ConcreteCategory.congr_hom ((cohomology R (ModuleCat.of R R) m).map_comp
      (subsetMap (ofSubset Y).map hi).op (j (ofSubset (∅ : Set (TopCat.of ↥Y)))).op) v).symm.trans
      ((congrArg (fun q => ((cohomology R (ModuleCat.of R R) m).map q.op).hom v)
        (j_comp_subsetMap Y hi)).trans
        (ConcreteCategory.congr_hom ((cohomology R (ModuleCat.of R R) m).map_comp
          (j (ofSubset (∅ : Set X))).op (incl.map (ofSubset Y).map).op) v))
  have e₁ : r k (triadMul R h hW hk u t) = mulZ R (TopCat.of ↥Y) hk a ib :=
    (congrArg (r k) (triadMul_eq_relCupZ R h hW hk u t)).trans
      ((relCupZ_restrict R (ofSubset (∅ : Set (TopCat.of ↥Y))) hk a t).trans
        (congrArg (mulZ R (TopCat.of ↥Y) hk a) s₃))
  have e₂ : d k (mulZ R (TopCat.of ↥Y) hmn ib a) =
      (m.negOnePow : ℤ) • relCupZ R (ofSubset Y) hmn' b (d n a) :=
    δ_mulZ R (ofSubset Y) hmn hmn' b a
  have e₃ : relCupZ R (ofSubset Y) hmn' b (d n a) =
      (((m * (n + 1)).negOnePow : ℤ)) • triadMul R h' hW' hk' (d n a) v :=
    (triadMul_eq_relCupZ R h'' hW'' hmn' v (d n a)).symm.trans
      (triadMul_comm R h'' h' hW'' hW' hmn' hk' v (d n a))
  calc d k (r k (triadMul R h hW hk u t))
      = d k (mulZ R (TopCat.of ↥Y) hk a ib) := congrArg (d k) e₁
    _ = d k (((n * m).negOnePow : ℤ) • mulZ R (TopCat.of ↥Y) hmn ib a) :=
        congrArg (d k) (mulZ_comm R (TopCat.of ↥Y) hk hmn a _)
    _ = ((n * m).negOnePow : ℤ) • d k (mulZ R (TopCat.of ↥Y) hmn ib a) := map_zsmul _ _ _
    _ = ((n * m).negOnePow : ℤ) • ((m.negOnePow : ℤ) •
          ((((m * (n + 1)).negOnePow : ℤ)) • triadMul R h' hW' hk' (d n a) v)) := by
        rw [e₂, e₃]
    _ = triadMul R h' hW' hk' (d n a) v := negOnePow_smul_aux n m _

end SingularCup
