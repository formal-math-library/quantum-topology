import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.CocycleClasses
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# Classes of torsion cocycles

Let the maps from an object `P` to the objects of a resolution have values: the torsion elements of
a flasque complex at an algebra. Then each torsion cocycle has a class, which is an extension by
`P`, and the class is zero only for the coboundaries of torsion elements.

## Main definitions

* `EtaleCohomology.RightResolution.TorsionValues`: the values of the maps from an object to a
  resolution.
* `EtaleCohomology.RightResolution.TorsionValues.IsClass`: the class of a torsion cocycle.

## Main results

* `EtaleCohomology.RightResolution.TorsionValues.isClass_zero_iff`
-/

universe w w' u v

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology.RightResolution

variable {A : Type*} [Category* A] [Abelian A] {L L' : A} (K : RightResolution L)
  {K' : RightResolution L'} {P P' : A} {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k}
  {N N' : ℕ} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

variable (P J N R) in
/-- Values of the maps from `P` to the objects of a resolution: the elements of a flasque complex at
the algebra `R` that `N` kills. -/
structure TorsionValues where
  /-- The value of a map. -/
  value (n : ℕ) : (P ⟶ K.X n) →+ J.obj n R
  injective_value (n : ℕ) : Function.Injective (value n)
  exists_value_eq_iff {n : ℕ} {c : J.obj n R} : (∃ z, value n z = c) ↔ N • c = 0
  value_comp_d {n : ℕ} (z : P ⟶ K.X n) : value (n + 1) (z ≫ K.d n) = J.d n R (value n z)

namespace TorsionValues

variable [HasExt.{w} A] {K} (h : K.TorsionValues P J N R) {n : ℕ} {c c' : J.obj n R}
  {x x' : Ext P L n}

/-- The extension `x` belongs to the torsion cocycle `c`. -/
def IsClass (c : J.obj n R) (x : Ext P L n) : Prop :=
  ∃ z hz, h.value n z = c ∧ cocycleClass n K z hz = x

variable {h}

theorem IsClass.smul_eq_zero (hx : h.IsClass c x) : N • c = 0 := by
  obtain ⟨z, -, rfl, -⟩ := hx
  exact h.exists_value_eq_iff.1 ⟨z, rfl⟩

theorem IsClass.d_eq_zero (hx : h.IsClass c x) : J.d n R c = 0 := by
  obtain ⟨z, hz, rfl, -⟩ := hx
  rw [← h.value_comp_d, hz, map_zero]

theorem IsClass.add (hx : h.IsClass c x) (hx' : h.IsClass c' x') :
    h.IsClass (c + c') (x + x') := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  obtain ⟨z', hz', rfl, rfl⟩ := hx'
  exact ⟨_, _, map_add _ _ _, cocycleClass_add hz hz'⟩

theorem IsClass.zsmul (hx : h.IsClass c x) (m : ℤ) : h.IsClass (m • c) (m • x) := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  exact ⟨_, _, map_zsmul _ _ _, cocycleClass_zsmul hz m⟩

/-- A torsion cocycle has only one class. -/
theorem IsClass.unique (hx : h.IsClass c x) (hx' : h.IsClass c x') : x = x' := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  obtain ⟨z', hz', h', rfl⟩ := hx'
  obtain rfl := h.injective_value n h'
  rfl

/-- Every torsion cocycle has a class. -/
theorem exists_isClass_of_smul_eq_zero (hc : N • c = 0) (hc' : J.d n R c = 0) :
    ∃ x, h.IsClass c x := by
  obtain ⟨z, rfl⟩ := h.exists_value_eq_iff.2 hc
  exact ⟨_, z, h.injective_value _ ((h.value_comp_d z).trans (hc'.trans (map_zero _).symm)), rfl,
    rfl⟩

section Acyclic

variable (hP : ∀ (m n : ℕ) (x : Ext P (K.X m) (n + 1)), x = 0)

include hP

theorem exists_isClass (x : Ext P L n) : ∃ c, h.IsClass c x := by
  obtain ⟨z, hz, hx⟩ := exists_cocycleClass_eq hP x
  exact ⟨_, z, hz, rfl, hx⟩

/-- The class of a torsion cocycle is zero only for the coboundaries of torsion elements. -/
theorem isClass_zero_iff : h.IsClass c 0 ↔ J.IsTorsionBoundary N n c := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨z, hz, rfl, h₀⟩
      rw [← (cocycleClass_zero_eq_iff K hz 0).1 (h₀.trans (Ext.mk₀_zero ..).symm), zero_comp,
        map_zero]
      exact .zero
    · rintro rfl
      exact ⟨0, zero_comp, map_zero _,
        ((cocycleClass_zero_eq_iff K _ 0).2 zero_comp).trans (Ext.mk₀_zero ..)⟩
  | succ n =>
    constructor
    · rintro ⟨z, hz, rfl, h₀⟩
      obtain ⟨y, rfl⟩ := exists_comp_d_eq hP h₀
      exact ⟨_, h.exists_value_eq_iff.1 ⟨y, rfl⟩, (h.value_comp_d y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := h.exists_value_eq_iff.2 hy
      exact ⟨z ≫ K.d n, _, h.value_comp_d z, cocycleClass_comp_d z⟩

end Acyclic

/-- Restriction along a map of objects. -/
theorem IsClass.precomp (hx : h.IsClass c x) {h' : K.TorsionValues P' J N' R'} {f : P' ⟶ P}
    {g : J.obj n R → J.obj n R'} (hg : ∀ z, h'.value n (f ≫ z) = g (h.value n z)) :
    h'.IsClass (g c) ((Ext.mk₀ f).comp x (zero_add n)) := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  exact ⟨_, _, hg z, (K.mk₀_comp_cocycleClass f hz).symm⟩

/-- Maps of resolutions. -/
theorem IsClass.postcomp (hx : h.IsClass c x) {h' : K'.TorsionValues P J N' R'} {f : L ⟶ L'}
    {φ : ∀ n, K.X n ⟶ K'.X n} (hφ : ∀ n, φ n ≫ K'.d n = K.d n ≫ φ (n + 1))
    (hι : K.ι ≫ φ 0 = f ≫ K'.ι) {g : J.obj n R → J.obj n R'}
    (hg : ∀ z, h'.value n (z ≫ φ n) = g (h.value n z)) :
    h'.IsClass (g c) (x.comp (Ext.mk₀ f) (add_zero n)) := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  exact ⟨_, _, hg z, (cocycleClass_comp φ hφ hι hz).symm⟩

/-- Exact functors, followed by maps of resolutions. -/
theorem IsClass.mapExactFunctor {B : Type*} [Category* B] [Abelian B] [HasExt.{w'} B] {U : A ⥤ B}
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (hx : h.IsClass c x)
    {M Q : B} {K' : RightResolution M} {h' : K'.TorsionValues Q J N' R'} {f : U.obj L ⟶ M}
    {φ : ∀ n, U.obj (K.X n) ⟶ K'.X n} (hφ : ∀ n, φ n ≫ K'.d n = U.map (K.d n) ≫ φ (n + 1))
    (hι : U.map K.ι ≫ φ 0 = f ≫ K'.ι) {i : Q ⟶ U.obj P} {g : J.obj n R → J.obj n R'}
    (hg : ∀ z, h'.value n (i ≫ U.map z ≫ φ n) = g (h.value n z)) :
    h'.IsClass (g c) ((Ext.mk₀ i).comp
      ((x.mapExactFunctor U).comp (Ext.mk₀ f) (add_zero n)) (zero_add n)) := by
  obtain ⟨z, hz, rfl, rfl⟩ := hx
  have hz' : U.map z ≫ U.map (K.d n) = 0 := by rw [← U.map_comp, hz, U.map_zero]
  exact ⟨_, _, hg z, (K'.mk₀_comp_cocycleClass i _).symm.trans
    (congrArg (Ext.comp _ · _) ((cocycleClass_comp (K := K.map U) φ hφ hι hz').symm.trans
      (congrArg (Ext.comp · _ _) (mapExactFunctor_cocycleClass U hz).symm)))⟩

end TorsionValues

end StatementNotions.EtaleCohomology.RightResolution
