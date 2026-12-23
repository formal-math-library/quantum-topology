import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.Thom.Units
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.MvPolynomial.Rename

noncomputable section

universe u v

namespace ComplementaryLemmas

/-- The indexing set `{0}` in the zero universe. A spectrum over it is a based space, and its
homotopy groups are those of the space, in the same degrees. -/
def zeroIndexing : CoordinateFree.IndexingSet (EuclideanSpace ℝ (Fin 0)) where
  carrier := {⊥}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊥, rfl, fun x _ => (Submodule.mem_bot ℝ).2 (Subsingleton.elim x 0)⟩

/-- `{0}` has one member. -/
instance : Subsingleton zeroIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `0` of `{0}`. -/
def zeroLevel : zeroIndexing := ⟨⊥, rfl⟩

end ComplementaryLemmas

namespace ThomUnitsShadow

open ComplementaryLemmas CategoryTheory Limits HomotopicalAlgebra MorphismProperty CoordinateFree OnePoint

section OneMember

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Over a one-member indexing set, `W - V = V ∩ Vᗮ = 0`. -/
scoped instance subsingleton_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  obtain rfl := Subsingleton.elim V W
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ x : ↥(V.1 ⊓ V.1ᗮ), (x : U) = 0 := fun x =>
    (Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V.1) ▸ x.2)
  rw [key a, key b]

/-- Over a one-member indexing set, `S^{W-V} = S⁰` is discrete. -/
scoped instance discrete_sphere_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over a one-member indexing set every prespectrum is a spectrum: `S^{V-V} = S⁰`, and
`î_{V,V}` is inverted by evaluation at `0 ∈ S⁰`. -/
theorem isSpectrum_of_subsingleton {A : IndexingSet U} [Subsingleton A] (X : Prespectrum A) :
    Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

variable {A : IndexingSet U} [Subsingleton A]

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum A where
  space _ := Z
  base _ := z₀
  structureMap V W _ := ⟨fun p => p.2.elim z₀ fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum with every level the based space `(Z, z₀)`. -/
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

/-- The map of prespectra with every level a based map `f : (Z, z₀) → (Z', z₀')`. -/
def pointedHom (A : IndexingSet U) [Subsingleton A] {Z Z' : Type v} [TopologicalSpace Z]
    [TopologicalSpace Z'] {z₀ : Z} {z₀' : Z'} (f : C(Z, Z')) (hf : f z₀ = z₀') :
    Prespectrum.Hom (pointedPre A z₀) (pointedPre A z₀') where
  map _ := f
  map_base _ := hf
  map_structureMap V W h p := by
    obtain ⟨z, a⟩ := p
    induction a using OnePoint.rec with
    | infty => exact hf
    | coe _ => rfl

section Smash

variable {Z : Type*} [TopologicalSpace Z] (z₀ : Z) {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- A point of `Z × X` on the wedge `Z × {x₀} ∪ {z₀} × X`. -/
def IsWedge (p : Z × X) : Prop := p.1 = z₀ ∨ p.2 = x₀

/-- The relation collapsing the wedge to a point. -/
def smashSetoid : Setoid (Z × X) where
  r p q := p = q ∨ (IsWedge z₀ x₀ p ∧ IsWedge z₀ x₀ q)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The smash product `Z ∧ X = Z × X / (Z ∨ X)`, with the quotient topology. -/
abbrev SmashSpace : Type _ := Quotient (smashSetoid z₀ x₀)

/-- The class of `(z, x)` in `Z ∧ X`. -/
def smashMk (p : Z × X) : SmashSpace z₀ x₀ := Quotient.mk _ p

omit [TopologicalSpace Z] [TopologicalSpace X] in
/-- Two points of the wedge have the same class in `Z ∧ X`. -/
theorem smashMk_wedge {p q : Z × X} (hp : IsWedge z₀ x₀ p) (hq : IsWedge z₀ x₀ q) :
    smashMk z₀ x₀ p = smashMk z₀ x₀ q :=
  Quotient.sound (.inr ⟨hp, hq⟩)

/-- `E ∧ X` for the spectrum `E` with level `(Z, z₀)`: the spectrum with level `Z ∧ X`, the
unit `η` being the quotient map `Z × X → Z ∧ X`. -/
def smashOfPointed (A : IndexingSet U) [Subsingleton A] :
    SmashWithSpace (pointedSpectrum A z₀) x₀ where
  spectrum := pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))
  unit :=
    { map := fun _ => ⟨smashMk z₀ x₀, continuous_quotient_mk'⟩
      map_base_left := fun _ _ => smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
      map_base_right := fun _ _ => smashMk_wedge z₀ x₀ (.inr rfl) (.inl rfl)
      map_structureMap := fun V W h p x => by
        obtain ⟨z, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
        | coe _ => rfl }
  universal Y g := by
    have resp : ∀ V (p q : Z × X), smashSetoid z₀ x₀ p q → g.map V p = g.map V q := by
      have hw : ∀ V (p : Z × X), IsWedge z₀ x₀ p → g.map V p = Y.obj.base V := by
        rintro V ⟨z, x⟩ (h | h)
        · exact (congrArg (fun z => g.map V (z, x)) h).trans (g.map_base_left V x)
        · exact (congrArg (fun x => g.map V (z, x)) h).trans (g.map_base_right V z)
      rintro V p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hw V p hp).trans (hw V q hq).symm
    let F : Prespectrum.Hom (pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))).obj Y.obj :=
      { map := fun V => ⟨Quotient.lift (g.map V) (resp V),
          (g.map V).continuous.quotient_lift (resp V)⟩
        map_base := fun V => g.map_base_left V x₀
        map_structureMap := fun V W h p => by
          obtain ⟨q, a⟩ := p
          induction q using Quotient.ind with
          | _ p =>
          obtain ⟨z, x⟩ := p
          induction a using OnePoint.rec with
          | infty =>
            exact (g.map_base_left W x₀).trans (Y.obj.structureMap_infty V W h _).symm
          | coe a => exact g.map_structureMap V W h (z, OnePoint.some a) x }
    refine ⟨ObjectProperty.homMk F, fun V => rfl, fun f hf => ?_⟩
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun q => ?_))
    induction q using Quotient.ind with
    | _ p => exact DFunLike.congr_fun (hf V) p

end Smash

end OneMember

section TrivialModel

/-- Weak equivalences of commutative rings: the isomorphisms. -/
scoped instance : CategoryWithWeakEquivalences CommRingCat.{0} := ⟨isomorphisms _⟩
/-- Every map of commutative rings is a cofibration. -/
scoped instance : CategoryWithCofibrations CommRingCat.{0} := ⟨⊤⟩
/-- Every map of commutative rings is a fibration. -/
scoped instance : CategoryWithFibrations CommRingCat.{0} := ⟨⊤⟩

/-- `f = 𝟙 ≫ f`, a trivial cofibration followed by a fibration. -/
def factTrivCof {X Y : CommRingCat.{0}} (f : X ⟶ Y) :
    (trivialCofibrations CommRingCat.{0}).MapFactorizationData (fibrations _) f where
  Z := X
  i := 𝟙 X
  p := f
  hi := ⟨trivial, (isomorphisms _).id_mem X⟩
  hp := trivial

/-- `f = f ≫ 𝟙`, a cofibration followed by a trivial fibration. -/
def factCof {X Y : CommRingCat.{0}} (f : X ⟶ Y) :
    (cofibrations CommRingCat.{0}).MapFactorizationData (trivialFibrations _) f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := trivial
  hp := ⟨trivial, (isomorphisms _).id_mem Y⟩

/-- The trivial model structure on commutative rings: weak equivalences the isomorphisms, every
map a cofibration and a fibration. -/
scoped instance trivialModelCategory : ModelCategory CommRingCat.{0} where
  cm2 := by change (isomorphisms _).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (isomorphisms _).IsStableUnderRetracts; infer_instance
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.1
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.1
    infer_instance
  cm5a := ⟨fun f ↦ ⟨factTrivCof f⟩⟩
  cm5b := ⟨fun f ↦ ⟨factCof f⟩⟩

/-- A weak equivalence of the trivial model structure is an isomorphism. -/
theorem isIso_of_weakEquivalence {X Y : CommRingCat.{0}} {f : X ⟶ Y}
    (hf : weakEquivalences CommRingCat.{0} f) : IsIso f := hf

/-- An isomorphism is a weak equivalence of the trivial model structure. -/
theorem weakEquivalence_of_isIso {X Y : CommRingCat.{0}} (f : X ⟶ Y) [IsIso f] :
    weakEquivalences CommRingCat.{0} f := (inferInstance : IsIso f)

end TrivialModel

/-- The units `Rˣ` of a commutative ring, as a discrete space. -/
def UnitsSpace (R : Type) [CommRing R] : Type := Rˣ

/-- The discrete topology on `Rˣ`. -/
scoped instance (R : Type) [CommRing R] : TopologicalSpace (UnitsSpace R) := ⊥

/-- The topology on `Rˣ` is discrete. -/
scoped instance (R : Type) [CommRing R] : DiscreteTopology (UnitsSpace R) := ⟨rfl⟩

/-- The unit `1 ∈ Rˣ`, the basepoint of `GL₁R`. -/
def UnitsSpace.one (R : Type) [CommRing R] : UnitsSpace R := (1 : Rˣ)

/-- The map of units `Rˣ → Sˣ` of a ring map `f : R → S`. -/
def UnitsSpace.map {R S : CommRingCat.{0}} (f : R ⟶ S) : C(UnitsSpace R, UnitsSpace S) :=
  ⟨fun u => Units.map f.hom.toMonoidHom (u : Rˣ), continuous_of_discreteTopology⟩

/-- `gl₁R` for a commutative ring `R`, over the indexing set `{0}`: the space of units `Rˣ`, discrete
and based at `1`. -/
def gl1 : CommRingCat.{0} ⥤ Spectrum.{0, 0} zeroIndexing where
  obj R := pointedSpectrum zeroIndexing (UnitsSpace.one R)
  map f := ObjectProperty.homMk (pointedHom zeroIndexing (UnitsSpace.map f)
    (map_one (Units.map f.hom.toMonoidHom)))
  map_id _ := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun _ => Units.ext rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun _ => Units.ext rfl))

/-- Stand-in for `R ∧ Σ^∞_+Ω^∞ : PA → 𝒜`: the free commutative ring `ℤ[P_0]` on the points of
the level of `P`. -/
def sigmaInfty : Prespectrum.{0, 0} zeroIndexing ⥤ CommRingCat.{0} where
  obj P := CommRingCat.of (MvPolynomial (P.space zeroLevel) ℤ)
  map f := CommRingCat.ofHom (MvPolynomial.rename (f.map zeroLevel)).toRingHom
  map_id _ := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intros <;>
      (simp only [AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, eq_intCast, map_intCast,
        CommRingCat.hom_id, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.id_apply,
        MvPolynomial.X_inj]; try rfl)
  map_comp _ _ := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intros <;>
      (simp only [AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, eq_intCast, map_intCast,
        CommRingCat.hom_comp, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.coe_comp,
        Function.comp_apply, MvPolynomial.X_inj]; try rfl)

/-- The map `ℤ[Rˣ] → R` standing for the counit at `R`: the generator of a unit `u` goes to
`u`. -/
def evalUnits (R : CommRingCat.{0}) : sigmaInfty.obj (gl1.obj R).obj ⟶ R :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun u : UnitsSpace R => Units.val (α := R) u))

/-- The map standing for the counit of the setting, at `R = ⊥_ 𝒜`. -/
def counit : sigmaInfty.obj (gl1.obj (⊥_ CommRingCat.{0})).obj ⟶ ⊥_ CommRingCat.{0} :=
  evalUnits _

/-- The homotopy group of `gl₁R` in degree `0` is the set of units of `R`; over `{0}` no negative
degree has a homotopy group. -/
theorem nonempty_homotopyGroup_gl1_equiv (R : CommRingCat.{0})
    (h : 0 ≤ (0 : ℤ) + Module.finrank ℝ zeroLevel.1) :
    Nonempty ((gl1.obj R).homotopyGroup 0 zeroLevel h ≃ (R : Type)ˣ) := by
  have h0 : Module.finrank ℝ zeroLevel.1 = 0 := finrank_bot ℝ _
  have : IsEmpty (Fin ((0 : ℤ) + Module.finrank ℝ zeroLevel.1).toNat) := by
    rw [h0]
    exact Fin.isEmpty'
  refine ⟨(homotopyGroupEquivZerothHomotopyOfIsEmpty _ _).trans
    (Equiv.ofBijective (ZerothHomotopy.mk (X := UnitsSpace R))
      ⟨fun u v huv => ?_, Quotient.mk_surjective⟩).symm⟩
  obtain ⟨γ⟩ := Quotient.exact huv
  have h01 := isPreconnected_univ.image γ γ.continuous.continuousOn |>.subsingleton
    (Set.mem_image_of_mem γ (Set.mem_univ 0)) (Set.mem_image_of_mem γ (Set.mem_univ 1))
  rwa [γ.source, γ.target] at h01

/-- The initial commutative ring is `ℤ`. -/
def initialIsoInt : ⊥_ CommRingCat.{0} ≅ CommRingCat.of ℤ :=
  initialIsoIsInitial CommRingCat.zIsInitial

/-- `2 ≠ 0` in the initial commutative ring. -/
theorem two_ne_zero_initial : (2 : ⊥_ CommRingCat.{0}) ≠ 0 := by
  intro h
  have h2 := congrArg initialIsoInt.hom.hom h
  simp only [map_ofNat, map_zero] at h2
  exact (by norm_num : (2 : ℤ) ≠ 0) h2

/-- `-1 ≠ 1` in the units of the initial commutative ring: the level of `gl₁R` has two distinct
points. -/
theorem neg_one_ne_one_initial : (-1 : (⊥_ CommRingCat.{0})ˣ) ≠ 1 := by
  intro h
  apply two_ne_zero_initial
  have h' := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at h'
  calc (2 : ⊥_ CommRingCat.{0}) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := congrArg (· + 1) h'.symm
    _ = 0 := neg_add_cancel 1

/-- The one-point prespectrum `∗`. -/
def pointPre : Prespectrum.{0, 0} zeroIndexing := pointedPre zeroIndexing ()

/-- The collapse `gl₁R → ∗`. -/
def collapse : (gl1.obj (⊥_ CommRingCat.{0})).obj ⟶ pointPre :=
  Prespectrum.constHom _ _

/-- The vertex `M` of the Thom spectrum of the collapse: the chosen pushout of
`ℤ[∗] ← ℤ[Rˣ] → R`, `ℤ[−]` the polynomial ring on a set. -/
abbrev thomObj : CommRingCat.{0} := pushout (sigmaInfty.map collapse) counit

/-- The map `ℤ[∗] → M`. -/
def thomFromSigma : sigmaInfty.obj pointPre ⟶ thomObj := pushout.inl _ _

/-- The unit `R → M` is the right leg of the pushout. -/
theorem initial_to_thomObj : initial.to thomObj = pushout.inr _ _ := initial.hom_ext _ _

/-- The square of the Thom spectrum of the collapse commutes. -/
theorem thom_comm : sigmaInfty.map collapse ≫ thomFromSigma = counit ≫ initial.to thomObj := by
  rw [initial_to_thomObj]
  exact pushout.condition

/-- The square of the Thom spectrum of the collapse is a homotopy pushout: every object is
cofibrant, every map a cofibration, and the vertex is the pushout. -/
theorem thom_isHomotopyPushout : IsHomotopyPushout thom_comm := by
  refine ⟨_, _, _, sigmaInfty.map collapse, counit, 𝟙 _, 𝟙 _, 𝟙 _,
    by simp only [Category.comp_id, Category.id_comp],
    by simp only [Category.comp_id, Category.id_comp],
    trivial, trivial, trivial, weakEquivalence_of_isIso _, weakEquivalence_of_isIso _,
    weakEquivalence_of_isIso _, ?_⟩
  have h : pushout.desc (𝟙 _ ≫ thomFromSigma) (𝟙 _ ≫ initial.to thomObj)
      (by simp only [Category.id_comp]; exact thom_comm)
      = 𝟙 thomObj := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc, Category.id_comp, Category.comp_id]
      rfl
    · rw [pushout.inr_desc, Category.id_comp, Category.comp_id]
      exact initial.hom_ext _ _
  rw [h]
  exact weakEquivalence_of_isIso (𝟙 _)

/-- `R ∧ Σ^∞_+Ω^∞f` sends the generator of a point `x` to the generator of `f x`. -/
theorem sigmaInfty_map_X {P Q : Prespectrum.{0, 0} zeroIndexing} (f : P ⟶ Q)
    (x : P.space zeroLevel) :
    (sigmaInfty.map f).hom (MvPolynomial.X x) = MvPolynomial.X (f.map zeroLevel x) :=
  MvPolynomial.rename_X _ _

/-- The counit sends the generator of a unit `u` to `u`. -/
theorem counit_X (u : (gl1.obj (⊥_ CommRingCat.{0})).obj.space zeroLevel) :
    counit.hom (MvPolynomial.X u) = Units.val (α := ⊥_ CommRingCat.{0}) u :=
  MvPolynomial.eval₂_X _ _ _

/-- The point `1` of the level of `gl₁R`. -/
def oneU : (gl1.obj (⊥_ CommRingCat.{0})).obj.space zeroLevel := UnitsSpace.one _

/-- The point `-1` of the level of `gl₁R`. -/
def negOneU : (gl1.obj (⊥_ CommRingCat.{0})).obj.space zeroLevel :=
  show (⊥_ CommRingCat.{0})ˣ from -1

/-- The points `1` and `-1` of the level of `gl₁R` are distinct. -/
theorem oneU_ne_negOneU : oneU ≠ negOneU := fun h => neg_one_ne_one_initial h.symm

/-- The square of the Thom spectrum of the collapse, at a generator. -/
theorem thom_comm_apply (x : (sigmaInfty.obj (gl1.obj (⊥_ CommRingCat.{0})).obj)) :
    thomFromSigma.hom ((sigmaInfty.map collapse).hom x) =
      (initial.to thomObj).hom (counit.hom x) :=
  congrArg (fun φ => CommRingCat.Hom.hom φ x) thom_comm

/-- In the vertex `M` of the Thom spectrum of the collapse, `1 = -1`. -/
theorem one_eq_neg_one_thomObj : (1 : thomObj) = -1 := by
  have e : (sigmaInfty.map collapse).hom (MvPolynomial.X oneU) =
      (sigmaInfty.map collapse).hom (MvPolynomial.X negOneU) := by
    rw [sigmaInfty_map_X, sigmaInfty_map_X]
    rfl
  calc (1 : thomObj) = (initial.to thomObj).hom (counit.hom (MvPolynomial.X oneU)) := by
        rw [counit_X]
        exact (map_one _).symm
    _ = (initial.to thomObj).hom (counit.hom (MvPolynomial.X negOneU)) := by
        exact (thom_comm_apply (MvPolynomial.X oneU)).symm.trans
          ((congrArg thomFromSigma.hom e).trans (thom_comm_apply (MvPolynomial.X negOneU)))
    _ = -1 := by
        rw [counit_X]
        exact (map_neg _ _).trans (congrArg Neg.neg (map_one _))

/-- In the vertex `M` of the Thom spectrum of the collapse, `2 = 0`. -/
theorem two_eq_zero_thomObj : (2 : thomObj) = 0 := by
  calc (2 : thomObj) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := congrArg (· + 1) one_eq_neg_one_thomObj
    _ = 0 := neg_add_cancel 1

/-- The unit `R → M` of the Thom spectrum of the collapse is not an isomorphism: `M ≄ R`. -/
theorem not_isIso_initial_to_thomObj : ¬ IsIso (initial.to thomObj) := by
  intro h
  apply two_ne_zero_initial
  have h2 := congrArg (inv (initial.to thomObj)).hom two_eq_zero_thomObj
  rw [map_ofNat, map_zero] at h2
  exact h2

/-- The unit `R → M` of the Thom spectrum of the collapse is not a weak equivalence. -/
theorem not_weakEquivalence_initial_to_thomObj :
    ¬ weakEquivalences CommRingCat.{0} (initial.to thomObj) :=
  fun h => not_isIso_initial_to_thomObj (isIso_of_weakEquivalence h)

/-- The square of the Thom spectrum of the collapse is a pushout of commutative rings (the
construction restated). -/
theorem thom_isPushout :
    IsPushout (sigmaInfty.map collapse) counit thomFromSigma (initial.to thomObj) := by
  rw [initial_to_thomObj]
  exact IsPushout.of_hasPushout _ _

/-- The map `ℤ[∗] → ℤ/2` sending the generator to `1`. -/
def toZModTwoLeft : sigmaInfty.obj pointPre ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => 1))

/-- Every unit of `ℤ/2` is `1`. -/
theorem units_zmod_two (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 := by
  revert u
  decide

/-- `ℤ[∗] → ℤ/2` and `R → ℤ/2` agree on `ℤ[Rˣ]`. -/
theorem toZModTwo_comm : sigmaInfty.map collapse ≫ toZModTwoLeft =
    counit ≫ initial.to (CommRingCat.of (ZMod 2)) := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [sigmaInfty, AlgHom.toRingHom_eq_coe, toZModTwoLeft, CommRingCat.hom_comp,
      ConcreteCategory.hom_ofHom, eq_intCast, map_intCast, counit, evalUnits]
  · intro u
    change toZModTwoLeft.hom ((sigmaInfty.map collapse).hom (MvPolynomial.X u)) =
      (initial.to (CommRingCat.of (ZMod 2))).hom (counit.hom (MvPolynomial.X u))
    rw [sigmaInfty_map_X, counit_X]
    exact (MvPolynomial.eval₂_X _ _ _).trans (units_zmod_two
      (Units.map (initial.to (CommRingCat.of (ZMod 2))).hom.toMonoidHom u)).symm

/-- The vertex `M` of the Thom spectrum of the collapse is not the zero ring: it maps to `ℤ/2`. -/
theorem one_ne_zero_thomObj : (1 : thomObj) ≠ 0 := by
  intro h
  have h2 := congrArg (pushout.desc toZModTwoLeft (initial.to _) toZModTwo_comm).hom h
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The counit tells `1` from `-1`: it sends their generators to distinct elements of `R`. -/
theorem counit_X_oneU_ne_negOneU :
    counit.hom (MvPolynomial.X oneU) ≠ counit.hom (MvPolynomial.X negOneU) := fun h =>
  oneU_ne_negOneU (Units.ext ((counit_X oneU).symm.trans (h.trans (counit_X negOneU))))

/-- In the vertex of any commuting square on the span `ℤ[∗] ← ℤ[Rˣ] → R`, `1 = -1`. -/
theorem one_eq_neg_one_of_comm {N : CommRingCat.{0}} {g : sigmaInfty.obj pointPre ⟶ N}
    (h : sigmaInfty.map collapse ≫ g = counit ≫ initial.to N) : (1 : N) = -1 := by
  have ha : ∀ x, g.hom ((sigmaInfty.map collapse).hom x) = (initial.to N).hom (counit.hom x) :=
    fun x => congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  have e : (sigmaInfty.map collapse).hom (MvPolynomial.X oneU) =
      (sigmaInfty.map collapse).hom (MvPolynomial.X negOneU) := by
    rw [sigmaInfty_map_X, sigmaInfty_map_X]
    rfl
  calc (1 : N) = (initial.to N).hom (counit.hom (MvPolynomial.X oneU)) := by
        rw [counit_X]
        exact (map_one _).symm
    _ = (initial.to N).hom (counit.hom (MvPolynomial.X negOneU)) :=
        (ha (MvPolynomial.X oneU)).symm.trans ((congrArg g.hom e).trans
          (ha (MvPolynomial.X negOneU)))
    _ = -1 := by
        rw [counit_X]
        exact (map_neg _ _).trans (congrArg Neg.neg (map_one _))

/-- In the vertex of any commuting square on the span `ℤ[∗] ← ℤ[Rˣ] → R`, `2 = 0`. -/
theorem two_eq_zero_of_comm {N : CommRingCat.{0}} {g : sigmaInfty.obj pointPre ⟶ N}
    (h : sigmaInfty.map collapse ≫ g = counit ≫ initial.to N) : (2 : N) = 0 := by
  calc (2 : N) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := congrArg (· + 1) (one_eq_neg_one_of_comm h)
    _ = 0 := neg_add_cancel 1

/-- The vertex of a homotopy pushout on the span `ℤ[∗] ← ℤ[Rˣ] → R` maps to `ℤ/2`. -/
theorem nonempty_hom_zmodTwo_of_isHomotopyPushout {N : CommRingCat.{0}}
    {g : sigmaInfty.obj pointPre ⟶ N} {h : sigmaInfty.map collapse ≫ g = counit ≫ initial.to N}
    (H : IsHomotopyPushout h) : Nonempty (N ⟶ CommRingCat.of (ZMod 2)) := by
  obtain ⟨X', Y', Z', f', g', x, y, z, hf, hg, -, -, -, -, -, -, hw⟩ := H
  have := isIso_of_weakEquivalence hw
  exact ⟨inv (pushout.desc (y ≫ g) (z ≫ initial.to N)
      (by rw [reassoc_of% hf, h, ← reassoc_of% hg])) ≫
    pushout.desc (y ≫ toZModTwoLeft) (z ≫ initial.to _)
      (by rw [reassoc_of% hf, toZModTwo_comm, ← reassoc_of% hg])⟩

/-- The vertex of a homotopy pushout on the span `ℤ[∗] ← ℤ[Rˣ] → R` is not the zero ring. -/
theorem one_ne_zero_of_isHomotopyPushout {N : CommRingCat.{0}}
    {g : sigmaInfty.obj pointPre ⟶ N} {h : sigmaInfty.map collapse ≫ g = counit ≫ initial.to N}
    (H : IsHomotopyPushout h) : (1 : N) ≠ 0 := by
  obtain ⟨φ⟩ := nonempty_hom_zmodTwo_of_isHomotopyPushout H
  intro h1
  have h2 := congrArg φ.hom h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The zero ring. -/
abbrev zeroRing : CommRingCat.{0} := CommRingCat.of PUnit

/-- The map `ℤ[∗] → 0`. -/
def toZeroRing : sigmaInfty.obj pointPre ⟶ zeroRing :=
  CommRingCat.ofHom
    { toFun := fun _ => PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The square with vertex the zero ring commutes. -/
theorem toZeroRing_comm :
    sigmaInfty.map collapse ≫ toZeroRing = counit ≫ initial.to zeroRing :=
  CommRingCat.hom_ext (RingHom.ext fun _ => Subsingleton.elim _ _)

/-- The commuting square with vertex the zero ring is not a homotopy pushout. -/
theorem not_isHomotopyPushout_toZeroRing : ¬ IsHomotopyPushout toZeroRing_comm :=
  fun H => one_ne_zero_of_isHomotopyPushout H rfl

/-- `ℤ[∗] → M` sends the generator of the point to `1`. -/
theorem thomFromSigma_X (p : pointPre.space zeroLevel) :
    thomFromSigma.hom (MvPolynomial.X p) = 1 := by
  have e : MvPolynomial.X p = (sigmaInfty.map collapse).hom (MvPolynomial.X oneU) := by
    rw [sigmaInfty_map_X]
    rfl
  rw [e]
  refine (thom_comm_apply (MvPolynomial.X oneU)).trans ?_
  rw [counit_X]
  exact map_one _

/-- The map `ℤ/2 → M`, defined since `M` has characteristic `2`. -/
def zmodTwoToThomObj : CommRingCat.of (ZMod 2) ⟶ thomObj :=
  haveI := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero_thomObj two_eq_zero_thomObj
  CommRingCat.ofHom (ZMod.castHom (dvd_refl 2) thomObj)

/-- The vertex of the Thom spectrum of the collapse is `ℤ/2`. -/
def thomObjIsoZModTwo : thomObj ≅ CommRingCat.of (ZMod 2) :=
  { hom := pushout.desc toZModTwoLeft (initial.to _) toZModTwo_comm
    inv := zmodTwoToThomObj
    hom_inv_id := by
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc, Category.comp_id]
        apply CommRingCat.hom_ext
        apply MvPolynomial.ringHom_ext
        · intro r
          exact RingHom.congr_fun (Subsingleton.elim
            ((toZModTwoLeft ≫ zmodTwoToThomObj).hom.comp MvPolynomial.C)
            ((pushout.inl _ _ : sigmaInfty.obj pointPre ⟶ thomObj).hom.comp MvPolynomial.C)) r
        · intro p
          change zmodTwoToThomObj.hom (toZModTwoLeft.hom (MvPolynomial.X p)) =
            thomFromSigma.hom (MvPolynomial.X p)
          rw [thomFromSigma_X,
            show toZModTwoLeft.hom (MvPolynomial.X p) = 1 from MvPolynomial.eval₂_X _ _ _]
          exact map_one _
      · exact initial.hom_ext _ _
    inv_hom_id := CommRingCat.hom_ext (Subsingleton.elim _ _) }

end ThomUnitsShadow
