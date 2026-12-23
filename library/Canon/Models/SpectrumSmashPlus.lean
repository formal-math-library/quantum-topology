import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

noncomputable section

open CategoryTheory OnePoint Topology MatrixGroupSpectrum

universe u

namespace SpectrumSmashPlus

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- Morphisms of `D`-spectra are determined by their levelwise maps. -/
theorem hom_ext {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  cases h
  rfl

/-- `f ∧ g : X ∧ Y → X' ∧ Y'`, `x ∧ y ↦ f x ∧ g y`, for based `f`, `g`. Copy of
`SmashProduct.map` (this file does not import its module); the `rfl` fields of
`orthogonalSpaceTensor` hold only while the two agree. -/
def smashMap {P P' Q Q' : Type*} {p₀ : P} {q₀ : Q} {p₀' : P'} {q₀' : Q'} (f : P → P')
    (g : Q → Q') (hf : f p₀ = p₀') (hg : g q₀ = q₀') :
    SmashProduct p₀ q₀ → SmashProduct p₀' q₀' :=
  Quot.map (Prod.map f g) fun _ _ h =>
    ⟨h.1.imp (fun e => (congrArg f e).trans hf) fun e => (congrArg g e).trans hg,
      h.2.imp (fun e => (congrArg f e).trans hf) fun e => (congrArg g e).trans hg⟩

/-- `A₊ = A ⊕ ∗`, based at the added point. -/
abbrev plusBase (A : Type u) : A ⊕ PUnit.{u + 1} := Sum.inr PUnit.unit

/-- The level `m` of `X ∧ A₊`: the smash product `Xₘ ∧ A₊`. -/
abbrev Level (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (m : ℕ) : Type u :=
  SmashProduct (X.base m) (plusBase A)

/-- Two pairs in the wedge have the same class in the smash product. -/
theorem smash_sound {P Q : Type*} {p₀ : P} {q₀ : Q} {p p' : P} {q q' : Q}
    (h : p = p₀ ∨ q = q₀) (h' : p' = p₀ ∨ q' = q₀) :
    SmashProduct.mk p₀ q₀ p q = SmashProduct.mk p₀ q₀ p' q' :=
  Quot.sound ⟨h, h'⟩

/-- `f ∧ g` of continuous maps is continuous. -/
theorem continuous_smashMap {P P' Q Q' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace Q] [TopologicalSpace Q'] {p₀ : P} {q₀ : Q} {p₀' : P'} {q₀' : Q'}
    {f : P → P'} {g : Q → Q'} (hf : Continuous f) (hg : Continuous g) (hf₀ : f p₀ = p₀')
    (hg₀ : g q₀ = q₀') : Continuous (smashMap f g hf₀ hg₀) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hf.prodMap hg))

/-- For `x ≠ x₀` and `a ≠ b`, the classes `x ∧ a` and `x ∧ b` in `X ∧ A₊` differ. -/
theorem smash_mk_inl_ne {P : Type*} {A : Type u} {p₀ x : P} (hx : x ≠ p₀) {a b : A}
    (hab : a ≠ b) :
    SmashProduct.mk p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) x (Sum.inl a) ≠
      SmashProduct.mk p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) x (Sum.inl b) := fun h => by
  let φ : SmashProduct p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) → Prop :=
    Quot.lift (fun q => q.1 ≠ p₀ ∧ q.2 = Sum.inl a) fun q q' ⟨h₁, h₂⟩ => by
      have e (r : P × (A ⊕ PUnit.{u + 1})) (hr : r.1 = p₀ ∨ r.2 = Sum.inr PUnit.unit) :
          (r.1 ≠ p₀ ∧ r.2 = Sum.inl a) = False :=
        propext ⟨fun ⟨h₃, h₄⟩ => hr.elim h₃ fun h₅ => Sum.inl_ne_inr (h₄.symm.trans h₅),
          False.elim⟩
      rw [e q h₁, e q' h₂]
  have h' : φ (SmashProduct.mk _ _ x (Sum.inl a)) = φ (SmashProduct.mk _ _ x (Sum.inl b)) :=
    congrArg φ h
  exact hab (Sum.inl_injective ((cast h' ⟨hx, rfl⟩).2.symm))

/-- For `x ≠ x₀` and `x ≠ y`, the classes `x ∧ a` and `y ∧ b` in `X ∧ A₊` differ. -/
theorem smash_mk_inl_ne_of_left {P : Type*} {A : Type u} {p₀ x y : P} (hx : x ≠ p₀)
    (hxy : x ≠ y) (a b : A) :
    SmashProduct.mk p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) x (Sum.inl a) ≠
      SmashProduct.mk p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) y (Sum.inl b) := fun h => by
  let φ : SmashProduct p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) → Prop :=
    Quot.lift (fun q => q.1 = x ∧ q.2 ≠ Sum.inr PUnit.unit) fun q q' ⟨h₁, h₂⟩ => by
      have e (r : P × (A ⊕ PUnit.{u + 1})) (hr : r.1 = p₀ ∨ r.2 = Sum.inr PUnit.unit) :
          (r.1 = x ∧ r.2 ≠ Sum.inr PUnit.unit) = False :=
        propext ⟨fun ⟨h₃, h₄⟩ => hr.elim (fun h₅ => hx (h₃.symm.trans h₅)) h₄, False.elim⟩
      rw [e q h₁, e q' h₂]
  have h' : φ (SmashProduct.mk _ _ x (Sum.inl a)) = φ (SmashProduct.mk _ _ y (Sum.inl b)) :=
    congrArg φ h
  exact hxy (cast h' ⟨rfl, Sum.inl_ne_inr⟩).1.symm

/-- `x ∧ ∗ ↦ x`, `x ∧ + ↦ ∗`: the inverse of `X → X ∧ ∗₊`, levelwise. -/
def unitInvFun (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) :
    Level X (TopCat.of PUnit.{u + 1}) m → X.X m :=
  Quot.lift (fun q => Sum.elim (fun _ => q.1) (fun _ => X.base m) q.2) fun
    | (x, a), (y, b), ⟨h, h'⟩ => by
      rcases a with a | a <;> rcases b with b | b <;>
        simp_all [Sum.elim_inl, Sum.elim_inr]

/-- The inverse of `X → X ∧ ∗₊` is continuous levelwise. -/
theorem continuous_unitInvFun (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) :
    Continuous (unitInvFun X m) := by
  refine continuous_quot_lift _ ?_
  have : Continuous fun q : X.X m × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) =>
      Sum.elim (fun p : X.X m × PUnit.{u + 1} => p.1) (fun _ => X.base m)
        (Homeomorph.prodSumDistrib q) :=
    (continuous_fst.sumElim continuous_const).comp (Homeomorph.continuous _)
  convert this using 2 with q
  obtain ⟨x, a | a⟩ := q <;> rfl

variable [hG : ∀ n, LocallyCompactSpace (G n)]

/-- The `D`-spectrum `X ∧ A₊`: levels `Xₘ ∧ A₊`, `σ(x ∧ a, v) = σ(x, v) ∧ a`, `B(x ∧ a) = Bx ∧ a`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, before (1.2)
(printed p. 7). -/
def smashPlus (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) :
    MatrixGroupSpectrum.{u} ℝ G where
  X m := Level X A m
  base _ := SmashProduct.base _ _
  act n B := smashMap (X.act n B) id (X.act_base n B) rfl
  σ n p k h w v := smashMap (X.σ n p k h · v) id (X.σ_base n p k h v) rfl w
  act_one n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_one n q.1) rfl)
  act_mul n B C := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_mul n B C q.1) rfl)
  act_base n B := congrArg (Quot.mk _) (Prod.ext (X.act_base n B) rfl)
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp (((X.continuous_act n).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))
  continuous_σ n p k h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (((X.continuous_σ n p k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)))
  σ_base n p k h v := congrArg (Quot.mk _) (Prod.ext (X.σ_base n p k h v) rfl)
  σ_infty n p k h := Quot.ind fun q => smash_sound (Or.inl (X.σ_infty n p k h q.1)) (Or.inl rfl)
  σ_zero n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.σ_zero n q.1) rfl)
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun q a b =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_assoc n m p k l h₁ h₂ q.1 a b) rfl)
  σ_equivariant n m k h B B' C hC := Quot.ind fun q v =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_equivariant n m k h B B' C hC q.1 v) rfl)

/-- `f ∧ A₊ : X ∧ A₊ → Y ∧ A₊`. -/
def smashPlusMapLeft {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (A : TopCat.{u}) :
    smashPlus X A ⟶ smashPlus Y A :=
  ⟨fun m => smashMap (f.f m) id (f.f_base m) rfl,
    fun m => continuous_smashMap (f.continuous_f m) continuous_id _ _,
    fun m => congrArg (Quot.mk _) (Prod.ext (f.f_base m) rfl),
    fun n B => Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (f.f_act n B q.1) rfl),
    fun n p k h => Quot.ind fun q v => congrArg (Quot.mk _) (Prod.ext (f.f_σ n p k h q.1 v) rfl)⟩

/-- `X ∧ g₊ : X ∧ A₊ → X ∧ B₊`. -/
def smashPlusMapRight (X : MatrixGroupSpectrum.{u} ℝ G) {A B : TopCat.{u}} (g : A ⟶ B) :
    smashPlus X A ⟶ smashPlus X B :=
  ⟨fun _ => smashMap id (Sum.map g.hom id) rfl rfl,
    fun _ => continuous_smashMap continuous_id (g.hom.continuous.sumMap continuous_id) _ _,
    fun _ => rfl, fun _ _ => Quot.ind fun _ => rfl, fun _ _ _ _ => Quot.ind fun _ _ => rfl⟩

/-- `A ↦ X ∧ A₊`. -/
def smashPlusFunctor (X : MatrixGroupSpectrum.{u} ℝ G) :
    TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G where
  obj A := smashPlus X A
  map g := smashPlusMapRight X g
  map_id A := hom_ext (funext fun _ => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q <;> rfl))
  map_comp g g' := hom_ext (funext fun _ => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q <;> rfl))

/-- The bifunctor `(X, A) ↦ X ∧ A₊`. -/
def smashPlusBifunctor :
    MatrixGroupSpectrum.{u} ℝ G ⥤ TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G where
  obj X := smashPlusFunctor X
  map f := { app A := smashPlusMapLeft f A, naturality _ _ _ := hom_ext (funext fun _ =>
    funext (Quot.ind fun _ => rfl)) }
  map_id _ := by
    ext A
    exact hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))
  map_comp _ _ := by
    ext A
    exact hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))

/-- The isomorphism `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
def unitIso (X : MatrixGroupSpectrum.{u} ℝ G) : X ≅ smashPlus X (TopCat.of PUnit.{u + 1}) where
  hom := ⟨fun _ x => SmashProduct.mk _ _ x (Sum.inl PUnit.unit),
    fun _ => continuous_quot_mk.comp (continuous_id.prodMk continuous_const),
    fun _ => smash_sound (Or.inl rfl) (Or.inl rfl), fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  inv := ⟨unitInvFun X, continuous_unitInvFun X, fun _ => rfl,
    fun n B => Quot.ind fun q => by
      obtain ⟨x, a | a⟩ := q
      · rfl
      · exact (X.act_base n B).symm,
    fun n p k h => Quot.ind fun q v => by
      obtain ⟨x, a | a⟩ := q
      · rfl
      · exact (X.σ_base n p k h v).symm⟩
  hom_inv_id := hom_ext rfl
  inv_hom_id := hom_ext (funext fun m => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q
    · rfl
    · exact smash_sound (Or.inl rfl) (Or.inr rfl)))

/-- The natural isomorphism `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
def unitNatIso :
    𝟭 (MatrixGroupSpectrum.{u} ℝ G) ≅ smashPlusBifunctor.flip.obj (TopCat.of PUnit.{u + 1}) :=
  NatIso.ofComponents unitIso fun _ => hom_ext rfl

/-- `x ↦ x ∧ a : X → X ∧ A₊` for a point `a ∈ A`. -/
def pointInclusion (X : MatrixGroupSpectrum.{u} ℝ G) {A : TopCat.{u}} (a : A) :
    X ⟶ smashPlus X A :=
  ⟨fun _ x => SmashProduct.mk _ _ x (Sum.inl a),
    fun _ => continuous_quot_mk.comp (continuous_id.prodMk continuous_const),
    fun _ => smash_sound (Or.inl rfl) (Or.inl rfl), fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

omit hG in
/-- On the wedge `Xₘ ∨ A₊`, the rule `(x, a) ↦ φ_a(x)`, `(x, +) ↦ ∗` takes the value `∗`. -/
theorem liftAux_eq_base {X Y : MatrixGroupSpectrum.{u} ℝ G} {A : TopCat.{u}} (φ : A → (X ⟶ Y))
    (m : ℕ) (q : X.X m × (A ⊕ PUnit.{u + 1}))
    (hq : q.1 = X.base m ∨ q.2 = Sum.inr PUnit.unit) :
    Sum.elim (fun a => (φ a).f m q.1) (fun _ => Y.base m) q.2 = Y.base m := by
  obtain ⟨x, a | a⟩ := q
  · rcases hq with hq | hq
    · exact (congrArg ((φ a).f m) hq).trans ((φ a).f_base m)
    · exact (Sum.inl_ne_inr hq).elim
  · rfl

omit hG in
/-- The levelwise map `x ∧ a ↦ φ_a(x)`, `x ∧ + ↦ ∗`, of a family `φ : A → (X ⟶ Y)`. -/
def liftFun {X Y : MatrixGroupSpectrum.{u} ℝ G} {A : TopCat.{u}} (φ : A → (X ⟶ Y)) (m : ℕ) :
    Level X A m → Y.X m :=
  Quot.lift (fun q => Sum.elim (fun a => (φ a).f m q.1) (fun _ => Y.base m) q.2)
    fun q q' h => (liftAux_eq_base φ m q h.1).trans (liftAux_eq_base φ m q' h.2).symm

omit hG in
/-- `x ∧ a ↦ φ_a(x)` is continuous when `(a, x) ↦ φ_a(x)` is continuous on `A × Xₘ`. -/
theorem continuous_liftFun {X Y : MatrixGroupSpectrum.{u} ℝ G} {A : TopCat.{u}}
    (φ : A → (X ⟶ Y)) (m : ℕ) (hφ : Continuous fun p : A × X.X m => (φ p.1).f m p.2) :
    Continuous (liftFun φ m) := by
  refine continuous_quot_lift _ ?_
  have : Continuous fun q : X.X m × (A ⊕ PUnit.{u + 1}) =>
      Sum.elim (fun p : X.X m × A => (φ p.2).f m p.1) (fun _ => Y.base m)
        (Homeomorph.prodSumDistrib q) :=
    ((hφ.comp continuous_swap).sumElim continuous_const).comp (Homeomorph.continuous _)
  convert this using 2 with q
  obtain ⟨x, a | a⟩ := q <;> rfl

/-- The map `X ∧ A₊ → Y`, `x ∧ a ↦ φ_a(x)`, of a family `φ : A → (X ⟶ Y)` jointly continuous in
`(a, x)` at each level. -/
def lift {X Y : MatrixGroupSpectrum.{u} ℝ G} {A : TopCat.{u}} (φ : A → (X ⟶ Y))
    (hφ : ∀ m, Continuous fun p : A × X.X m => (φ p.1).f m p.2) : smashPlus X A ⟶ Y :=
  ⟨liftFun φ, fun m => continuous_liftFun φ m (hφ m), fun _ => rfl,
    fun n B => Quot.ind fun q => by
      obtain ⟨x, a | a⟩ := q
      · exact (φ a).f_act n B x
      · exact (Y.act_base n B).symm,
    fun n p k h => Quot.ind fun q v => by
      obtain ⟨x, a | a⟩ := q
      · exact (φ a).f_σ n p k h x v
      · exact (Y.σ_base n p k h v).symm⟩

/-- `MMSS (1.2)` (stated there for D-spaces) uncurried, as sets: maps `X ∧ A₊ → Y` correspond,
by restriction along `x ↦ x ∧ a`, to families `φ : A → (X ⟶ Y)` with `(a, x) ↦ φ_a(x)`
continuous on each `A × Xₘ`. -/
def homEquiv (X Y : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) :
    (smashPlus X A ⟶ Y) ≃
      {φ : A → (X ⟶ Y) // ∀ m, Continuous fun p : A × X.X m => (φ p.1).f m p.2} where
  toFun Φ := ⟨fun a => pointInclusion X a ≫ Φ, fun m => (Φ.continuous_f m).comp
    (continuous_quot_mk.comp (continuous_snd.prodMk (continuous_inl.comp continuous_fst)))⟩
  invFun φ := lift φ.1 φ.2
  left_inv Φ := hom_ext (funext fun m => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q
    · rfl
    · exact (Φ.f_base m).symm.trans (congrArg (Φ.f m) (smash_sound (Or.inl rfl) (Or.inr rfl)))))
  right_inv φ := Subtype.ext (funext fun _ => hom_ext rfl)

omit hG

/-- `O(n)` is compact: it is closed and its entries lie in `[-1, 1]`. -/
theorem compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_unitary fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary hA i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

/-- `O(n)` is locally compact. -/
theorem locallyCompactSpace_orthogonalGroup (n : ℕ) :
    LocallyCompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  haveI := compactSpace_orthogonalGroup n
  inferInstance

/-- The bifunctor `(X, A) ↦ X ∧ A₊` on orthogonal spectra. -/
def orthogonalBifunctor : OrthogonalSpectrum.{u} ⥤ TopCat.{u} ⥤ OrthogonalSpectrum.{u} :=
  smashPlusBifunctor (hG := locallyCompactSpace_orthogonalGroup)

/-- The natural isomorphism `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`, on orthogonal spectra. -/
def orthogonalUnit : 𝟭 OrthogonalSpectrum.{u} ≅ orthogonalBifunctor.flip.obj (TopCat.of PUnit) :=
  unitNatIso (hG := locallyCompactSpace_orthogonalGroup)

/-- `x ↦ x ∧ a : X → X ∧ A₊` for a point `a ∈ A`, through `X ≅ X ∧ ∗₊`. -/
def orthogonalPointInclusion (X : OrthogonalSpectrum.{u}) {A : TopCat.{u}} (a : A) :
    X ⟶ (orthogonalBifunctor.obj X).obj A :=
  orthogonalUnit.hom.app X ≫
    (orthogonalBifunctor.obj X).map (TopCat.ofHom (ContinuousMap.const _ a))

/-- A map out of `X ∧ A₊` is determined by its restrictions along `x ↦ x ∧ a`, `a ∈ A` (the
injective half of `Hom(X ∧ A₊, Y) ≅ Map(A, Hom(X, Y))`). -/
theorem orthogonal_hom_ext {X Y : OrthogonalSpectrum.{u}} {A : TopCat.{u}}
    (φ ψ : (orthogonalBifunctor.obj X).obj A ⟶ Y)
    (h : ∀ a : A, orthogonalPointInclusion X a ≫ φ = orthogonalPointInclusion X a ≫ ψ) :
    φ = ψ := by
  refine hom_ext (funext fun m => funext (Quot.ind fun q => ?_))
  obtain ⟨x, a | a⟩ := q
  · exact congrArg (fun χ : X ⟶ Y => χ.f m x) (h a)
  · have e : (Quot.mk _ (x, Sum.inr a) : Level X A m) = SmashProduct.base _ _ :=
      smash_sound (Or.inr rfl) (Or.inl rfl)
    change φ.f m (Quot.mk _ (x, Sum.inr a)) = ψ.f m (Quot.mk _ (x, Sum.inr a))
    rw [e]
    exact (φ.f_base m).trans (ψ.f_base m).symm

end SpectrumSmashPlus
