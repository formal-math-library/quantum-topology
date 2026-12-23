import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Degrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ZeroClasses
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The Thom isomorphism

The classes of a sheaf on a quotient stack are the classes of its inverse image on a sum of line
bundles, restricted to the zeros of some coordinates. The isomorphism raises the degree by twice the
number of the coordinates. Its composite with the restriction is the product with the Chern classes.

If the Chern classes act injectively, then this determines the isomorphism. On the trivial gerbe,
the characters have twists with this property, and the quotient stack is a line bundle on the gerbe
without its zero section.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.thom`: the isomorphism.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.bijective_thom`
* `WebsterWilliamson.QuotientStack.lineSum.raises_thom`: the degree.
* `WebsterWilliamson.QuotientStack.lineSum.comap_thom`: the restriction to the sum of line bundles.
* `WebsterWilliamson.QuotientStack.lineSum.comap_zerosMap_thom`: the restriction to the zeros of
  fewer coordinates.
* `WebsterWilliamson.QuotientStack.lineSum.thom_mul`: products with Chern classes.
* `WebsterWilliamson.QuotientStack.lineSum.pullZeros_thom_naturality`: smooth maps.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k}

theorem ChernClasses.commute_mul_eval {ι : Type} (θ : Character S) (χ : ι → Character S)
    {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (p : MvPolynomial ι ℤ_[ℓ]) :
    Commute (c.mul θ (P := P)) (c.eval χ p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right _ _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | mul_X p i hp =>
    rw [map_mul, c.eval_X]
    exact hp.mul_right (c.commute_mul θ (χ i))

omit [Fintype k] in
theorem gerbe.pullback_projection_comp_splitting (χ : Character S) :
    χ.pullback ((projection S).comp (splitting (1 : Character S))) = χ :=
  rfl

/-- The Chern class of the twist of a character of the base acts injectively on the classes of an
inverse image. -/
theorem gerbe.injective_mul_twist (χ : Character S) (hρ : (projection S).IsSmooth)
    (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Injective (c.mul (twist χ) (P := (inverseImage hρ ℤ_[ℓ]).obj P)) :=
  c.injective_mul _ fun {_ _} hb {_} ↦ eq_zero_of_comp_chern c χ⁻¹ (.refl _) hb rfl

theorem gerbe.injective_mul_character (hρ : (projection S).IsSmooth)
    (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Injective (c.mul (character S) (P := (inverseImage hρ ℤ_[ℓ]).obj P)) :=
  c.injective_mul _ fun {_ _} hb {_} ↦ eq_zero_of_comp_character c (.refl _) hb rfl

namespace lineSum

variable {ι : Type} [Finite ι] {χ : ι → Character S} (hπ : (projection χ).IsSmooth) {I : Finset ι}
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  (hχ : ∀ i ∈ I, Function.Injective (c.mul (χ i) (P := P)))

/-- The class on the zeros of some coordinates whose restriction is the product with the Chern
classes, if these act injectively. -/
def thomOfInjective : Classes P →ₗ[ℤ_[ℓ]] Classes (zeros @hπ P I) :=
  LinearMap.codRestrictOfInjective (Classes.pull @hπ P ∘ₗ c.eval χ (∏ i ∈ I, X i))
    (Classes.comap (toZeros @hπ P I))
    (comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).1 fun x ↦
      ((comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).2 _).2 ⟨x, rfl⟩

theorem comap_thomOfInjective (x : Classes P) :
    Classes.comap (toZeros @hπ P I) (thomOfInjective c @hπ hχ x) =
      Classes.pull @hπ P (c.eval χ (∏ i ∈ I, X i) x) :=
  LinearMap.codRestrictOfInjective_comp_apply ..

theorem eq_thomOfInjective {x : Classes P} {z : Classes (zeros @hπ P I)}
    (h : Classes.comap (toZeros @hπ P I) z = Classes.pull @hπ P (c.eval χ (∏ i ∈ I, X i) x)) :
    z = thomOfInjective c @hπ hχ x :=
  (comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).1
    (h.trans (comap_thomOfInjective c @hπ hχ x).symm)

omit [Finite ι] in
include hχ in
theorem injective_eval_prod : Function.Injective (c.eval χ (P := P) (∏ i ∈ I, X i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    exact Function.injective_id
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, map_mul, c.eval_X]
    exact (hχ i (Finset.mem_insert_self i I)).comp
      (ih fun j hj ↦ hχ j (Finset.mem_insert_of_mem hj))

include hπ in
theorem bijective_pull : Function.Bijective (Classes.pull @hπ P) :=
  Classes.bijective_pull (isAffineBundle_projection χ) P

theorem bijective_thomOfInjective : Function.Bijective (thomOfInjective c @hπ hχ) := by
  have h := bijective_pull @hπ (P := P)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ injective_eval_prod c hχ (h.1 ?_)
    rw [map_zero, map_zero]
    exact (comap_thomOfInjective c @hπ hχ x).symm.trans (hx ▸ map_zero _)
  · intro z
    obtain ⟨x, hx⟩ := h.2 (Classes.comap (toZeros @hπ P I) z)
    obtain ⟨y, rfl⟩ := ((comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).2 x).1
      ⟨z, hx.symm⟩
    exact ⟨y, (eq_thomOfInjective c @hπ hχ hx.symm).symm⟩

theorem thomOfInjective_mul (θ : Character S) (x : Classes P) :
    thomOfInjective c @hπ hχ (c.mul θ x) =
      c.mul (θ.pullback (projection χ)) (thomOfInjective c @hπ hχ x) := by
  refine (eq_thomOfInjective c @hπ hχ ?_).symm
  rw [c.comap_mul, comap_thomOfInjective, ← c.pull_mul @hπ fun _ _ _ _ ↦ rfl]
  exact congrArg (Classes.pull @hπ P) congr($((c.commute_mul_eval θ χ _).eq) x)

theorem comap_zerosMap_thomOfInjective [DecidableEq ι] {I' : Finset ι} (u : I ⟶ I')
    (hχ' : ∀ i ∈ I', Function.Injective (c.mul (χ i) (P := P))) (x : Classes P) :
    Classes.comap (zerosMap @hπ P u) (thomOfInjective c @hπ hχ' x) =
      thomOfInjective c @hπ hχ (c.eval χ (∏ i ∈ I' \ I, X i) x) := by
  refine eq_thomOfInjective c @hπ hχ ?_
  rw [Classes.comap_comap, toZeros_zerosMap, comap_thomOfInjective, ← Module.End.mul_apply,
    ← map_mul, mul_comm, Finset.prod_sdiff (leOfHom u)]

section Gerbe

open gerbe

omit [Fintype k] [Finite ι] in
variable (χ) in
/-- The maps between a quotient stack, its trivial gerbe and sums of line bundles on them are
smooth. -/
structure SmoothGerbe : Prop where
  proj : (gerbe.projection S).IsSmooth
  split : (splitting (1 : Character S)).IsSmooth
  self : ((gerbe.projection S).comp (splitting (1 : Character S))).IsSmooth
  proj' : (projection fun i ↦ twist (χ i)).IsSmooth
  split' : (map (splitting (1 : Character S)) fun i ↦ twist_pullback_splitting (χ i)).IsSmooth
  self' : (map ((gerbe.projection S).comp (splitting (1 : Character S))) fun i ↦
    pullback_projection_comp_splitting (χ i)).IsSmooth

omit [Fintype k] [Finite ι] in
variable (χ) in
theorem smoothGerbe : SmoothGerbe χ where
  proj := gerbe.isSmooth_projection S
  split := (isPuncture_splitting_one S).isSmooth
  self := Map.IsSmooth.comp (gerbe.isSmooth_projection S) (isPuncture_splitting_one S).isSmooth
  proj' := (isAffineBundle_projection _).isSmooth
  split' := isSmooth_map _ _ (isPuncture_splitting_one S).isSmooth
  self' := isSmooth_map _ _
    (Map.IsSmooth.comp (gerbe.isSmooth_projection S) (isPuncture_splitting_one S).isSmooth)

variable (d : SmoothGerbe χ)

variable (P I) in
/-- The restriction of classes from the trivial gerbe. -/
def gerbeRestriction : Classes (zeros @d.proj' ((inverseImage d.proj ℤ_[ℓ]).obj P) I) →ₗ[ℤ_[ℓ]]
    Classes (zeros @hπ ((inverseImage d.self ℤ_[ℓ]).obj P) I) :=
  pullZeros @hπ @d.proj' @d.split @d.split'
    ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P) I

omit [Finite ι] in
theorem gerbeRestriction_eq_zero_iff
    (w : Classes (zeros @d.proj' ((inverseImage d.proj ℤ_[ℓ]).obj P) I)) :
    gerbeRestriction @hπ I P d w = 0 ↔
      ∃ v, c.mul ((character S).pullback (projection fun i ↦ twist (χ i))) v = w := by
  have := isIso_zerosHom @hπ @d.proj' @d.split @d.split'
    ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P) I
  refine (map_eq_zero_iff _ (Classes.bijective_comap _).injective).trans ?_
  exact (isPuncture_map_splitting χ).pull_eq_zero_iff c w

variable (I P) in
/-- The class on the zeros of some coordinates on the trivial gerbe. -/
def gerbeThom : Classes ((inverseImage d.proj ℤ_[ℓ]).obj P) →ₗ[ℤ_[ℓ]]
    Classes (zeros @d.proj' ((inverseImage d.proj ℤ_[ℓ]).obj P) I) :=
  thomOfInjective c @d.proj' fun i _ ↦ injective_mul_twist c (χ i) @d.proj P

theorem bijective_gerbeThom : Function.Bijective (gerbeThom c I P d) :=
  bijective_thomOfInjective c @d.proj' _

theorem gerbeThom_mul (θ : Character S.gerbe)
    (x : Classes ((inverseImage d.proj ℤ_[ℓ]).obj P)) :
    gerbeThom c I P d (c.mul θ x) = c.mul (θ.pullback (projection fun i ↦ twist (χ i)))
      (gerbeThom c I P d x) :=
  thomOfInjective_mul c @d.proj' _ θ x

theorem injective_mul_zeros : Function.Injective (c.mul
    ((character S).pullback (projection fun i ↦ twist (χ i)))
      (P := zeros @d.proj' ((inverseImage d.proj ℤ_[ℓ]).obj P) I)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨y, rfl⟩ := (bijective_gerbeThom c d).2 w
  rw [← gerbeThom_mul, map_eq_zero_iff _ (bijective_gerbeThom c d).1] at hw
  rw [injective_mul_character c @d.proj P (hw.trans (map_zero _).symm), map_zero]

include c in
theorem surjective_gerbeRestriction :
    Function.Surjective (gerbeRestriction @hπ I P d) := by
  have := isIso_zerosHom @hπ @d.proj' @d.split @d.split'
    ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P) I
  exact (Classes.bijective_comap _).surjective.comp
    ((isPuncture_map_splitting χ).surjective_pull c (injective_mul_zeros c d))

theorem gerbeRestriction_gerbeThom_eq_zero_iff (y : Classes ((inverseImage d.proj ℤ_[ℓ]).obj P)) :
    gerbeRestriction @hπ I P d (gerbeThom c I P d y) = 0 ↔
      Classes.pull @d.split _ y = 0 := by
  refine (gerbeRestriction_eq_zero_iff c @hπ d _).trans
    (Iff.trans ?_ ((isPuncture_splitting_one S).pull_eq_zero_iff c y).symm)
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := (bijective_gerbeThom c d).2 v
    exact ⟨v, (bijective_gerbeThom c d).1 ((gerbeThom_mul c d _ v).trans hv)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, (gerbeThom_mul c d _ v).symm⟩

theorem gerbeRestriction_gerbeThom_inj {y y' : Classes ((inverseImage d.proj ℤ_[ℓ]).obj P)} :
    gerbeRestriction @hπ I P d (gerbeThom c I P d y) =
      gerbeRestriction @hπ I P d (gerbeThom c I P d y') ↔
        Classes.pull @d.split _ y = Classes.pull @d.split _ y' := by
  have := gerbeRestriction_gerbeThom_eq_zero_iff c (I := I) @hπ d (y - y')
  rwa [map_sub, map_sub, sub_eq_zero, map_sub, sub_eq_zero] at this

omit [Finite ι] in
theorem bijective_pull_comp_splitting : Function.Bijective (Classes.pull @d.self P) :=
  Classes.bijective_pull (isAffineBundle_projection_comp_splitting (1 : Character S)) P

theorem bijective_gerbeRestriction_comp : Function.Bijective
    (gerbeRestriction @hπ I P d ∘ₗ gerbeThom c I P d ∘ₗ
      Classes.pull @d.proj P) := by
  have h₁ := bijective_pull_comp_splitting d (P := P)
  have h₂ := Classes.bijective_comap ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).hom.app P)
  have h₃ := Classes.pull_pull @d.split @d.proj @d.self rfl P
  refine ⟨fun x x' h ↦ (h₂.comp h₁).1 ?_, fun z ↦ ?_⟩
  · exact ((h₃ x).symm.trans ((gerbeRestriction_gerbeThom_inj c @hπ d).1 h)).trans (h₃ x')
  · obtain ⟨w, rfl⟩ := surjective_gerbeRestriction c @hπ d z
    obtain ⟨y, rfl⟩ := (bijective_gerbeThom c d).2 w
    obtain ⟨x, hx⟩ := (h₂.comp h₁).2 (Classes.pull @d.split _ y)
    exact ⟨x, (gerbeRestriction_gerbeThom_inj c @hπ d).2 ((h₃ x).trans hx)⟩

omit [Finite ι] in
theorem bijective_pull_map_comp_splitting
    (Z : Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective (Classes.pull @d.self' Z) :=
  Classes.bijective_pull (ι := Empty)
    (Map.isAffineBundle_of_bijective (fun _ ↦ Function.bijective_id) fun _ ↦ Function.bijective_id)
    Z

omit [Finite ι] in
theorem bijective_pullZeros_comp_splitting : Function.Bijective
    (pullZeros @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) I) := by
  have := isIso_zerosHom @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) I
  rw [pullZeros, LinearMap.coe_comp]
  exact (Classes.bijective_comap (zerosHom @hπ @hπ @d.self @d.self' (𝟙 _) I)).comp
    (bijective_pull_map_comp_splitting d (zeros @hπ P I))

variable (P I) in
/-- The Thom isomorphism. -/
def thom : Classes P →ₗ[ℤ_[ℓ]] Classes (zeros @hπ P I) :=
  LinearMap.codRestrictOfInjective
    (gerbeRestriction @hπ I P d ∘ₗ gerbeThom c I P d ∘ₗ Classes.pull @d.proj P)
    (pullZeros @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) I)
    (bijective_pullZeros_comp_splitting @hπ d).1
    fun _ ↦ (bijective_pullZeros_comp_splitting @hπ d).2 _

theorem pullZeros_thom (x : Classes P) :
    pullZeros @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) I
        (thom c @hπ I P d x) =
      gerbeRestriction @hπ I P d (gerbeThom c I P d (Classes.pull @d.proj P x)) :=
  LinearMap.codRestrictOfInjective_comp_apply ..

theorem bijective_thom : Function.Bijective (thom c @hπ I P d) := by
  refine ((bijective_pullZeros_comp_splitting @hπ d).of_comp_iff' _).1 ?_
  have h := bijective_gerbeRestriction_comp c @hπ d (P := P) (I := I)
  exact (funext (pullZeros_thom c @hπ d) : _ ∘ thom c @hπ I P d = _) ▸ h

theorem comap_gerbeRestriction_gerbeThom (y : Classes ((inverseImage d.proj ℤ_[ℓ]).obj P)) :
    Classes.comap (toZeros @hπ ((inverseImage d.self ℤ_[ℓ]).obj P) I)
        (gerbeRestriction @hπ I P d (gerbeThom c I P d y)) =
      Classes.pull @hπ _ (c.eval χ (∏ i ∈ I, X i) (Classes.comap
        ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P)
          (Classes.pull @d.split _ y))) := by
  refine (comap_pullZeros @hπ @d.proj' @d.split @d.split' _
    (comap_thomOfInjective c @d.proj' _ y)).trans ?_
  rw [c.pull_eval @d.split (value_onGroup _ fun i ↦ twist_pullback_splitting (χ i)), c.comap_eval]

theorem comap_thom (x : Classes P) : Classes.comap (toZeros @hπ P I) (thom c @hπ I P d x) =
    Classes.pull @hπ P (c.eval χ (∏ i ∈ I, X i) x) := by
  have h₁ := congrArg (Classes.comap (toZeros @hπ _ I)) (pullZeros_thom c @hπ d x)
  rw [comap_toZeros_pullZeros, comap_gerbeRestriction_gerbeThom,
    Classes.pull_pull @d.split @d.proj @d.self rfl, Classes.comap_comap, Iso.inv_hom_id_app,
    Classes.comap_id] at h₁
  have h₂ := comap_squareMap @hπ @d.self @d.self' @hπ projection_comp_map
    (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) (c.eval χ (∏ i ∈ I, X i) x)
  rw [c.pull_eval @d.self fun _ _ _ _ _ ↦ rfl, Classes.comap_id] at h₂
  exact (bijective_pull_map_comp_splitting d _).1
    ((Classes.bijective_comap _).1 (h₁.trans h₂.symm))

theorem thom_mul (θ : Character S) (x : Classes P) : thom c @hπ I P d (c.mul θ x) =
    c.mul (θ.pullback (projection χ)) (thom c @hπ I P d x) := by
  refine (bijective_pullZeros_comp_splitting @hπ d).1 ((pullZeros_thom c @hπ d _).trans ?_)
  let ξ := θ.pullback (projection χ)
  rw [c.pull_mul @d.proj (χ := θ.pullback (gerbe.projection S)) fun _ _ _ _ ↦ rfl, gerbeThom_mul,
    gerbeRestriction, pullZeros_mul (ξ := ξ) _ _ _ _ _ _ c fun _ _ _ _ ↦ rfl,
    pullZeros_mul (ξ := ξ) _ _ _ _ _ _ c fun _ _ _ _ ↦ rfl]
  exact congrArg (c.mul _) (pullZeros_thom c @hπ d x).symm

theorem comap_zerosMap_thom [DecidableEq ι] {I' : Finset ι} (u : I ⟶ I') (x : Classes P) :
    Classes.comap (zerosMap @hπ P u) (thom c @hπ I' P d x) =
      thom c @hπ I P d (c.eval χ (∏ i ∈ I' \ I, X i) x) := by
  refine (bijective_pullZeros_comp_splitting @hπ d).1 (.trans ?_ (pullZeros_thom c @hπ d _).symm)
  rw [← comap_zerosMap_pullZeros, pullZeros_thom, gerbeRestriction, comap_zerosMap_pullZeros,
    gerbeThom, comap_zerosMap_thomOfInjective c _ fun i _ ↦ injective_mul_twist c (χ i) @d.proj P]
  refine (gerbeRestriction_gerbeThom_inj c @hπ d).2 ?_
  rw [c.pull_eval @d.split (value_onGroup _ fun i ↦ twist_pullback_splitting (χ i)),
    Classes.pull_pull @d.split @d.proj @d.self rfl, Classes.pull_pull @d.split @d.proj @d.self rfl,
    c.pull_eval @d.self fun _ _ _ _ _ ↦ rfl, c.comap_eval]

omit [IsAlgClosed F] [Finite ι] in
theorem raises_pullZeros {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T}
    (hφ : φ.IsSmooth) {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
    {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q) :
    Classes.Raises (pullZeros @hπ @hπ' @hφ @hΦ f I) 0 0 :=
  (Classes.raises_comap _).comp (Classes.raises_pull @hΦ _)

theorem raises_thomOfInjective :
    Classes.Raises (thomOfInjective c @hπ hχ) I.card (2 * I.card) := by
  refine (Classes.raises_comap (toZeros @hπ P I)).of_comp
    (comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).1 ?_
  have h := (Classes.raises_pull @hπ P).comp (c.raises_eval (P := P) χ I)
  rw [add_zero] at h
  exact fun x b n hx ↦ (congrFun (congrFun (comap_thomOfInjective c @hπ hχ x) b) n).trans
    (h x b n hx)

omit [IsAlgClosed F] [Finite ι] in
theorem raises_gerbeRestriction : Classes.Raises (gerbeRestriction @hπ I P d) 0 0 :=
  raises_pullZeros @hπ @d.proj' @d.split @d.split' _

theorem raises_gerbeThom : Classes.Raises (gerbeThom c I P d) I.card (2 * I.card) :=
  raises_thomOfInjective c @d.proj' _

theorem raises_thom : Classes.Raises (thom c @hπ I P d) I.card (2 * I.card) := by
  refine (raises_pullZeros @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P))).of_comp
    (bijective_pullZeros_comp_splitting @hπ d).1 ?_
  have h := (raises_gerbeRestriction @hπ (I := I) (P := P) d).comp
    ((raises_gerbeThom c d).comp (Classes.raises_pull @d.proj P))
  rw [add_zero, zero_add, zero_add] at h
  intro x b n hx
  rw [LinearMap.comp_apply, pullZeros_thom]
  exact h x b n hx

section Map

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)
  (d' : SmoothGerbe χ')

omit [Fintype k] in
variable (φ) in
theorem projection_comp_gerbeMap :
    (gerbe.projection T).comp (gerbe.map φ) = φ.comp (gerbe.projection S) :=
  rfl

omit [Fintype k] in
variable (φ) in
theorem gerbeMap_comp_splitting :
    (gerbe.map φ).comp (splitting (1 : Character S)) = (splitting (1 : Character T)).comp φ :=
  rfl

omit [Fintype k] in
variable (φ) in
theorem self_comp : ((gerbe.projection T).comp (splitting (1 : Character T))).comp φ =
    φ.comp ((gerbe.projection S).comp (splitting (1 : Character S))) :=
  rfl

omit [Finite ι] [Fintype k] in
include h in
theorem twist_pullback_gerbeMap (i : ι) : (twist (χ' i)).pullback (gerbe.map φ) = twist (χ i) := by
  rw [twist_pullback_map, h]

omit [Finite ι] [Fintype k] in
include h in
theorem twist_pullback_splitting_comp (i : ι) :
    (twist (χ' i)).pullback ((splitting (1 : Character T)).comp φ) = χ i :=
  (congrArg (Character.pullback · φ) (twist_pullback_splitting (χ' i))).trans (h i)

/-- The Thom isomorphism on a trivial gerbe is natural. -/
theorem pullZeros_gerbeThom (hγ : (gerbe.map φ).IsSmooth)
    (hΓ : (map (gerbe.map φ) (twist_pullback_gerbeMap (h := h))).IsSmooth)
    (y : Classes ((inverseImage d'.proj ℤ_[ℓ]).obj Q)) :
    pullZeros @d.proj' @d'.proj' @hγ @hΓ
        (squareMap @d.proj @hφ @hγ @d'.proj (projection_comp_gerbeMap φ) f) I
          (gerbeThom c I Q d' y) =
      gerbeThom c I P d (Classes.comap
        (squareMap @d.proj @hφ @hγ @d'.proj (projection_comp_gerbeMap φ) f)
          (Classes.pull @hγ _ y)) := by
  refine eq_thomOfInjective c @d.proj' _ ?_
  refine (comap_pullZeros @d.proj' @d'.proj' @hγ @hΓ _
    (comap_thomOfInjective c @d'.proj' _ y)).trans ?_
  rw [c.pull_eval @hγ (value_onGroup _ (twist_pullback_gerbeMap (h := h))), c.comap_eval]

/-- The Thom isomorphism is natural. -/
theorem pullZeros_thom_naturality (y : Classes Q) :
    pullZeros @hπ @hπ' @hφ @hΦ f I (thom c @hπ' I Q d' y) =
      thom c @hπ I P d (Classes.comap f (Classes.pull @hφ Q y)) := by
  have hγ : (gerbe.map φ).IsSmooth := fun hx ↦
    (isPuncture_splitting_one T).isSmooth (hφ (isSmooth_projection S hx))
  have hΓ : (map (gerbe.map φ) (twist_pullback_gerbeMap (h := h))).IsSmooth := isSmooth_map _ _ hγ
  have hη : (φ.comp ((gerbe.projection S).comp (splitting (1 : Character S)))).IsSmooth :=
    Map.IsSmooth.comp hφ d.self
  have hH : (map (φ.comp ((gerbe.projection S).comp (splitting (1 : Character S)))) h).IsSmooth :=
    isSmooth_map _ _ hη
  refine (bijective_pullZeros_comp_splitting @hπ d).1 (.trans ?_ (pullZeros_thom c @hπ d _).symm)
  have hκ : ((splitting (1 : Character T)).comp φ).IsSmooth := Map.IsSmooth.comp d'.split hφ
  have hK : (map ((splitting (1 : Character T)).comp φ)
    (twist_pullback_splitting_comp (h := h))).IsSmooth := isSmooth_map _ _ hκ
  let f₁ := squareMap @d.self @hφ @hφ @d'.self (self_comp φ) f
  let f₂ := squareMap @d.proj @hφ @hγ @d'.proj (projection_comp_gerbeMap φ) f
  let w := gerbeThom c I Q d' (Classes.pull @d'.proj Q y)
  have h₀ := pullZeros_pullZeros @hπ @hπ @d.self @d.self' (𝟙 ((inverseImage d.self ℤ_[ℓ]).obj P)) I
    @hφ @hπ' @hΦ f @hη rfl @hH (thom c @hπ' I Q d' y)
  have h₁ := pullZeros_pullZeros @hπ @hπ' @hφ @hΦ f₁ I @d'.self @hπ' @d'.self'
    (𝟙 ((inverseImage d'.self ℤ_[ℓ]).obj Q)) @hη (self_comp φ) @hH (thom c @hπ' I Q d' y)
  have h₂ := pullZeros_pullZeros @hπ @hπ' @hφ @hΦ f₁ I @d'.split @d'.proj' @d'.split'
    ((Classes.compIso F ℓ @d'.split @d'.proj @d'.self rfl).inv.app Q) @hκ rfl @hK w
  have h₃ := pullZeros_pullZeros @hπ @d.proj' @d.split @d.split'
    ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P) I @hγ @d'.proj' @hΓ f₂ @hκ
      (gerbeMap_comp_splitting φ) @hK w
  have h₄ := pullZeros_gerbeThom c d @hφ (h := h) f d' @hγ @hΓ (I := I) (Classes.pull @d'.proj Q y)
  rw [comap_squareMap] at h₄
  rw [pullZeros_thom] at h₁
  rw [← h₄]
  refine h₀.trans (Eq.trans ?_ (h₁.symm.trans (h₂.trans (Eq.trans ?_ h₃.symm))))
  · refine congrArg (fun g ↦ pullZeros @hπ @hπ' @hη @hH g I (thom c @hπ' I Q d' y)) ?_
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
    rfl
  · refine congrArg (fun g ↦ pullZeros @hπ @d'.proj' @hκ @hK g I w) ?_
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
    rfl

end Map

end Gerbe

end lineSum

end WebsterWilliamson.QuotientStack
