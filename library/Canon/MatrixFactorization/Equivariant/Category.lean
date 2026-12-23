import Canon.MatrixFactorization.Equivariant.Torus
import Mathlib.CategoryTheory.Quotient

/-!
# Weakly `B^ℓ`-equivariant matrix factorizations

An equivariant matrix factorization of a potential `F` on a space with an action of
`G × B^ℓ × T_sc` is a parity-graded rational representation `W`, the free module of regular maps
to `W`, an odd operator `D` on it, and correction operators with values in forms of positive
degree in the odd generators of the `ℓ` unipotent radicals.  The total operator, the sum of the
Chevalley–Eilenberg differential, `D` and the corrections, has square `F`.

There are two kinds.  A plain factorization is one for the action of `B^ℓ` alone: the operator and
its corrections are equivariant for `T^ℓ`.  A graded one is equivariant for `G × T^ℓ × T_sc`, and
its differentials have degree `t`.  Factorizations are graded unless they are said to be plain, by
`graded := false`.

An equivariant factorization has one correction for each copy of the unipotent radical.  Convolution
needs mixed factorizations too, whose corrections may involve several copies at once: its unit is
one of them.  The representations may have any dimension, since that of a push-forward is
infinite-dimensional.  The factorizations with a finite-dimensional one form a category of their
own, `MatrixFactorization.EquivariantHomotopyCategory`.

## Main definitions

* `MatrixFactorization.EquivariantFactorization`: the objects.
* `MatrixFactorization.MixedFactorization`: the objects with corrections for several copies at once.
* `MatrixFactorization.EquivariantFactorization.Hom`: the maps that commute with the totals.
* `MatrixFactorization.LargeHomotopyCategory`: the maps modulo homotopy.
* `MatrixFactorization.EquivariantHomotopyCategory`: its full subcategory of the factorizations with
  a finite-dimensional representation.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- The product of a function and a form with values in a vector space. -/
def potentialMul (F : S.Point → ℂ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W :=
  fun T z => F z • m T z

/-- The total operator: the Chevalley–Eilenberg differential plus the action of a field. -/
def totalOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W) (d : S.Field W W)
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W :=
  S.ce ρ m + S.act σ σ d m

end BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (F : S.Point → ℂ)

/-- An equivariant matrix factorization `(M, D, ∂_l, ∂_r)` of `F`.  The free module `M` consists of
the regular maps to a representation `W` with a parity, and `D` is an odd operator on it.  There is
one correction for each copy of `𝔫`, a form of positive degree in the odd generators dual to the
roots of that copy.  The corrections raise a strict finite filtration of `W`.  The total
differential, the sum of `D`, the corrections and the Chevalley–Eilenberg differential, has square
`F`.  It is written on the cochains of `𝔫^ℓ` with values in `M`, the `U(𝔫^ℓ)`-linear maps from `CE`
to `M`; a form with values in `End W`, a `U(𝔫^ℓ)`-linear map from `CE ⊗ M` to `M`, acts on them.
Total differentials of `CE ⊗ M` correspond to these one by one, if mixed corrections are included,
by `FurtherTheory.EquivariantResolution.bijective_ofFactorization`.

A graded factorization is strongly equivariant for `G × T^ℓ × T_sc`, with differentials of degree
`t`.  A plain one is strongly equivariant for `T^ℓ`, without any action of `G × T_sc`.

See more: oblomkov-rozansky-knot-homology-sheaves p.45
See more: oblomkov-rozansky-knot-homology-sheaves p.46; the grading and the strong `G`-equivariance
See more: oblomkov-rozansky-knot-homology-sheaves p.39; corrections for several copies
Convention: ∂ is a form in End W on Hom_U(CE⊗M,M): on CE⊗M D_tot²=F allows no other (proved). `graded`: strong for G×T_sc too, t=μ; p.45's are not, G=1. dim W may be ∞ (p.47's ⋆). `split := false`: ∂ may mix copies (p.39; K(I₋₋) must if n=3), equivalent for all W (proved). F any function; a filtration exists. -/
structure EquivariantFactorization (graded : Bool := true) (split : Bool := true) where
  /-- The underlying vector space of the representation. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  /-- The action of `G × B^ℓ × T_sc`. -/
  rep : Representation ℂ (EquivGroup G n ℓ) carrier
  rational : IsRationalRep R₀ rep
  /-- The sign of the parity grading. -/
  sign : carrier →ₗ[ℂ] carrier
  sign_sign : ∀ w, sign (sign w) = w
  sign_rep : ∀ h w, sign (rep h w) = rep h (sign w)
  /-- The differential at the empty set of generators, the corrections at the others. -/
  diff : S.Field carrier carrier
  homogeneous : match graded with
    | true => S.IsHomogeneous rep sign rep sign 1 diff
    | false => S.IsTorusHomogeneous rep sign rep sign 1 diff ∧ ∀ g s, rep (g, 1, s) = 1
  /-- A strict finite filtration by subrepresentations, raised by the corrections. -/
  filtered : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ carrier), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
    (∀ k h, ∀ w ∈ Φ k, rep h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, sign w ∈ Φ k) ∧
      ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, diff T z w ∈ Φ (k + 1)
  total_total : ∀ m ∈ S.cochains carrier,
    S.totalOp rep sign diff (S.totalOp rep sign diff m) = S.potentialMul F m
  /-- A correction involves the roots of one copy only, unless the factorization is mixed. -/
  diff_of_copy_ne : split = true → ∀ T : Finset (Root n ℓ), (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) →
    diff T = 0 := by nofun

/-- A factorization whose corrections may involve the roots of several copies of `𝔫`, as those for
the Lie algebra `𝔫^ℓ` may.  On three strands the Koszul factorization `K(I₋₋)` of the unit of
convolution always has such a correction, by `FurtherNotions.MixedCorrections.exists_mixed_correction`.
If the representations may have any dimension, the factorizations without them form an equivalent
homotopy category, by `FurtherNotions.EquivariantSplit.isEquivalence_split`. -/
abbrev MixedFactorization (graded : Bool := true) : Type _ :=
  EquivariantFactorization S F graded false

variable {S F} {graded split : Bool}

instance EquivariantFactorization.instAddCommGroup (X : EquivariantFactorization S F graded split) :
    AddCommGroup X.carrier :=
  X.addCommGroup

instance EquivariantFactorization.instModule (X : EquivariantFactorization S F graded split) :
    Module ℂ X.carrier :=
  X.module

namespace EquivariantFactorization

/-- The total operator of an equivariant factorization, on forms. -/
abbrev total (X : EquivariantFactorization S F graded split) :
    (Finset (Root n ℓ) → S.Point → X.carrier) → Finset (Root n ℓ) → S.Point → X.carrier :=
  S.totalOp X.rep X.sign X.diff

variable (X : EquivariantFactorization S F graded split)

theorem isTorusHomogeneous : S.IsTorusHomogeneous X.rep X.sign X.rep X.sign 1 X.diff :=
  match graded, X with
  | true, X => BorelSpace.IsHomogeneous.isTorusHomogeneous X.homogeneous
  | false, X => X.homogeneous.1

theorem total_mem_cochains {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) : X.total m ∈ S.cochains X.carrier :=
  add_mem (BorelSpace.ceOn_mem_cochains X.rational hm)
    (BorelSpace.act_mem_cochains X.isTorusHomogeneous.1 hm)

theorem total_add {m m' : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) (hm' : m' ∈ S.cochains X.carrier) :
    X.total (m + m') = X.total m + X.total m' := by
  simp only [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_add X.rational hm hm',
    BorelSpace.act_add]
  abel

theorem total_sub {m m' : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) (hm' : m' ∈ S.cochains X.carrier) :
    X.total (m - m') = X.total m - X.total m' := by
  simp only [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_sub X.rational hm hm',
    BorelSpace.act_sub]
  abel

@[simp] theorem total_zero : X.total 0 = 0 := by
  simp [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero X.rational]

variable {X} {Y Z : EquivariantFactorization S F graded split}

/-- The maps whose classes up to homotopy are the morphisms of equivariant factorizations: fields of
degree zero that commute with the totals.  A field is a form on `𝔫^ℓ` with values in linear maps,
that is, a `U(𝔫^ℓ)`-linear map from the free resolution of the first module to the second module.
The homotopy category is equivalent to that of all maps from the first resolution to the second that
commute with `U(𝔫^ℓ)` and with the total differentials, by
`FurtherTheory.EquivariantResolution.isEquivalence_toResolvedHomotopy`.

So a map `Ψ : CE ⊗ M → CE ⊗ M̃` is given by its composite `CE ⊗ M → M̃`, a cochain of `𝔫^ℓ` with
values in `Hom(W, W̃)`.  This gives all `Ψ` that are given on `Λ𝔫 ⊗ M`, as the corrections are.

See more: oblomkov-rozansky-knot-homology-sheaves p.45
See more: oblomkov-rozansky-knot-homology-sheaves p.40; oblomkov-rozansky-knot-homology-sheaves p.46
Convention: the maps Ψ before `LargeHomotopyCategory` takes classes, as p.40's Ψ, Ψ' ∈ Hom(F, F̃). A U(𝔫^ℓ)-linear Ψ is given by its composite CE ⊗ M → M̃, a form with values in Hom(W, W̃): up to homotopy these are all Ψ (proved), as CE ⊗ M is free (p.39). Graded ones are strong for G×T_sc too. In full: these are the maps Ψ, before LargeHomotopyCategory takes classes, as p.40's Ψ, Ψ' ∈ Hom(F, F̃). Standard form Hom_U(CE ⊗ M, M̃), U = U(𝔫^ℓ): cochains of 𝔫^ℓ in Hom(W, W̃), with the homotopy category of all Ψ (proved). Graded ones are strong for G×T_sc too. Ψ : CE ⊗ M → CE ⊗ M̃ is given by its composite CE ⊗ M → M̃, a form with values in Hom(W, W̃): all Ψ given on Λ𝔫 ⊗ M, as ∂ is, and up to homotopy all Ψ, as CE ⊗ M is free (p.39). -/
@[ext]
structure Hom (X Y : EquivariantFactorization S F graded split) where
  /-- The field of the map. -/
  field : S.Field X.carrier Y.carrier
  homogeneous : S.IsHomogeneousIf graded X.rep X.sign Y.rep Y.sign 0 field
  comm : ∀ m ∈ S.cochains X.carrier,
    S.act X.sign Y.sign field (X.total m) = Y.total (S.act X.sign Y.sign field m)

instance : Category (EquivariantFactorization S F graded split) where
  Hom := Hom
  id X :=
    { field := S.idField X.carrier
      homogeneous := BorelSpace.IsHomogeneousIf.id
      comm := fun m _ => by
        rw [BorelSpace.act_idField X.sign_sign, BorelSpace.act_idField X.sign_sign] }
  comp {X Y Z} f g :=
    { field := S.compField Y.sign Z.sign g.field f.field
      homogeneous := BorelSpace.IsHomogeneousIf.comp g.homogeneous f.homogeneous Y.sign_sign
      comm := fun m hm => by
        rw [BorelSpace.act_compField Y.sign_sign, BorelSpace.act_compField Y.sign_sign,
          f.comm m hm, g.comm _ (BorelSpace.act_mem_cochains
            (BorelSpace.IsHomogeneousIf.isTorusHomogeneous f.homogeneous).1 hm)] }
  id_comp {X Y} f := Hom.ext (BorelSpace.compField_id f.field)
  comp_id {X Y} f := Hom.ext (BorelSpace.id_compField Y.sign_sign f.field)
  assoc {X Y Z W} f g h :=
    Hom.ext (BorelSpace.compField_assoc Z.sign_sign h.field g.field f.field).symm

theorem comp_field (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).field = S.compField Y.sign Z.sign g.field f.field :=
  rfl

theorem id_field (X : EquivariantFactorization S F graded split) :
    Hom.field (𝟙 X) = S.idField X.carrier :=
  rfl

/-- Two maps are homotopic when their difference is the commutator of the totals with a field of
degree `-1`.

See more: oblomkov-rozansky-knot-homology-sheaves p.40
See more: oblomkov-rozansky-knot-homology-sheaves p.46; invariance of homotopies under `T_sc`
Convention: a U(𝔫^ℓ)-linear h : CE ⊗ M → M̃ is a form with values in Hom(W, W̃), as for maps: commuting with U(𝔫^ℓ) is built in. h is equivariant as maps are, for T^ℓ and, if graded, for G×T_sc, with weight t^-1, since D has degree t; p.40 is silent on this, p.46 asks it of T_sc. -/
def homotopicOf (graded : Bool) {split : Bool} :
    HomRel (EquivariantFactorization S F graded split) := fun X Y f g =>
  ∃ h : S.Field X.carrier Y.carrier,
    S.IsHomogeneousIf graded X.rep X.sign Y.rep Y.sign (-1) h ∧
      ∀ m ∈ S.cochains X.carrier, S.act X.sign Y.sign (f.field - g.field) m =
        Y.total (S.act X.sign Y.sign h m) + S.act X.sign Y.sign h (X.total m)

/-- Two maps of graded factorizations are homotopic when their difference is `D ∘ h + h ∘ D` for the
totals `D` and a field `h` of degree `-1`.

See more: oblomkov-rozansky-knot-homology-sheaves p.40
See more: oblomkov-rozansky-knot-homology-sheaves p.46; invariance of homotopies under `T_sc`
Convention: as for `homotopicOf`: h : CE ⊗ M → M̃ is a form with values in Hom(W, W̃), equivariant for G×T^ℓ×T_sc with weight t^-1, since D has degree t: then D∘h + h∘D has degree 0, as maps have. All U(𝔫^ℓ)-linear h : CE ⊗ M → CE ⊗ M̃ give the same relation (proved). -/
abbrev homotopic {split : Bool} : HomRel (EquivariantFactorization S F true split) :=
  homotopicOf true

theorem homotopic_refl (f : X ⟶ Y) : homotopicOf graded f f :=
  ⟨0, BorelSpace.IsHomogeneousIf.zero _, fun m _ => by simp⟩

theorem homotopic_symm {f g : X ⟶ Y} : homotopicOf graded f g → homotopicOf graded g f := by
  rintro ⟨h, hh, e⟩
  refine ⟨-h, hh.neg, fun m hm => ?_⟩
  have hm' := BorelSpace.act_mem_cochains (σ := X.sign) (σ' := Y.sign)
    (BorelSpace.IsHomogeneousIf.isTorusHomogeneous hh).1 hm
  rw [← neg_sub f.field g.field, BorelSpace.neg_act, e m hm, BorelSpace.neg_act,
    BorelSpace.neg_act, ← zero_sub (S.act X.sign Y.sign h m),
    Y.total_sub (Submodule.zero_mem _) hm', total_zero, zero_sub, neg_add]

theorem homotopic_trans {f g k : X ⟶ Y} :
    homotopicOf graded f g → homotopicOf graded g k → homotopicOf graded f k := by
  rintro ⟨h, hh, e⟩ ⟨h', hh', e'⟩
  refine ⟨h + h', hh.add hh', fun m hm => ?_⟩
  rw [← sub_add_sub_cancel f.field g.field k.field, BorelSpace.add_act, e m hm, e' m hm,
    BorelSpace.add_act, BorelSpace.add_act,
    Y.total_add
      (BorelSpace.act_mem_cochains (BorelSpace.IsHomogeneousIf.isTorusHomogeneous hh).1 hm)
      (BorelSpace.act_mem_cochains (BorelSpace.IsHomogeneousIf.isTorusHomogeneous hh').1 hm)]
  abel

theorem homotopic_comp_left (f : X ⟶ Y) {g g' : Y ⟶ Z} :
    homotopicOf graded g g' → homotopicOf graded (f ≫ g) (f ≫ g') := by
  rintro ⟨h, hh, e⟩
  refine ⟨S.compField Y.sign Z.sign h f.field,
    BorelSpace.IsHomogeneousIf.comp hh f.homogeneous Y.sign_sign, fun m hm => ?_⟩
  simp only [BorelSpace.sub_act, comp_field, BorelSpace.act_compField Y.sign_sign]
  rw [← BorelSpace.sub_act, e _ (BorelSpace.act_mem_cochains
    (BorelSpace.IsHomogeneousIf.isTorusHomogeneous f.homogeneous).1 hm), f.comm m hm]

theorem homotopic_comp_right {f f' : X ⟶ Y} (g : Y ⟶ Z) :
    homotopicOf graded f f' → homotopicOf graded (f ≫ g) (f' ≫ g) := by
  rintro ⟨h, hh, e⟩
  refine ⟨S.compField Y.sign Z.sign g.field h,
    BorelSpace.IsHomogeneousIf.comp g.homogeneous hh Y.sign_sign, fun m hm => ?_⟩
  simp only [BorelSpace.sub_act, comp_field, BorelSpace.act_compField Y.sign_sign]
  rw [← BorelSpace.act_sub, ← BorelSpace.sub_act, e m hm, BorelSpace.act_add,
    g.comm _ (BorelSpace.act_mem_cochains
      (BorelSpace.IsHomogeneousIf.isTorusHomogeneous hh).1 hm)]

instance : Congruence (homotopicOf (S := S) (F := F) (split := split) graded) where
  equivalence := ⟨homotopic_refl, homotopic_symm, homotopic_trans⟩
  comp_left f _ _ h := homotopic_comp_left f h
  comp_right g h := homotopic_comp_right g h

end EquivariantFactorization

variable (S F)

/-- The category of all `B^ℓ`-equivariant matrix factorizations, with maps up to homotopy.  The
representations may have infinite dimension, as those of push-forwards and of convolutions have.

The graded version is the default: it is strongly equivariant for `G`, which may be trivial, and for
`T_sc`, its differentials have degree `t`, and maps and homotopies are invariant.  Corrections that
mix the copies of `𝔫` may be allowed, which gives an equivalent category, by
`FurtherNotions.EquivariantSplit.isEquivalence_split`.

See more: oblomkov-rozansky-knot-homology-sheaves p.45
See more: oblomkov-rozansky-knot-homology-sheaves p.40; homotopy classes of maps
See more: oblomkov-rozansky-knot-homology-sheaves p.46; strong `G`-equivariance and `T_sc`-invariance
Convention: W may have any dimension, as p.47's ⋆ needs; p.39's finite-dimensional ones form `EquivariantHomotopyCategory`. `graded := false` is p.45's category, the default p.46's: strong also for G and T_sc, differentials of degree t. `split := false`: corrections may mix copies. Objects, maps: see there. In full: `graded := false` is p.45's category, the default p.46's: strong also for G (may be 1) and T_sc, differentials of degree t, maps and homotopies invariant. W is any representation, as p.47's ⋆ needs; p.39's, of finite dimension, form the full subcategory `EquivariantHomotopyCategory`. With `split := false` corrections may mix the copies: equivalent category. Objects and maps follow the conventions of their notions. -/
abbrev LargeHomotopyCategory (graded : Bool := true) (split : Bool := true) : Type _ :=
  CategoryTheory.Quotient
    (EquivariantFactorization.homotopicOf (S := S) (F := F) (split := split) graded)

/-- The category of `B^ℓ`-equivariant matrix factorizations with finite-dimensional representations,
with maps up to homotopy.

See more: oblomkov-rozansky-knot-homology-sheaves p.45
See more: oblomkov-rozansky-knot-homology-sheaves p.39; oblomkov-rozansky-knot-homology-sheaves p.40
See more: oblomkov-rozansky-knot-homology-sheaves p.46; strong `G`-equivariance and `T_sc`-invariance
Convention: `graded := false` is p.45's category, the default p.46's: strong also for G (may be 1) and T_sc, differentials of degree t, maps and homotopies invariant. With `split := false` corrections may mix the copies, as on p.39. Objects and maps follow the conventions of their notions. -/
def EquivariantHomotopyCategory (graded : Bool := true) (split : Bool := true) : Type _ :=
  ObjectProperty.FullSubcategory fun X : LargeHomotopyCategory S F graded split =>
    Module.Finite ℂ X.as.carrier

instance : Category (EquivariantHomotopyCategory S F graded split) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

variable {S F}

/-- A factorization is contractible when its class has only one endomorphism in the homotopy
category. -/
def EquivariantFactorization.IsContractible (X : EquivariantFactorization S F true split) : Prop :=
  Subsingleton (((CategoryTheory.Quotient.functor _).obj X :
    LargeHomotopyCategory S F true split) ⟶ (CategoryTheory.Quotient.functor _).obj X)

end MatrixFactorization
