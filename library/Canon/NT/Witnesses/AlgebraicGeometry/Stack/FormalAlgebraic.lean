import Canon.AlgebraicGeometry.Stack.FormalAlgebraic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.RingTheory.Nilpotent.Lemmas

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry Pseudofunctor.CoGrothendieck

namespace NT.Witnesses.AlgebraicGeometry.Stack.FormalAlgebraic

noncomputable section

variable (p : ℕ)

/-- The base scheme `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (.of ℤ)

/-- `p` is nowhere a unit on `T`: `T` maps set-theoretically into `V(p)`. -/
def PNil (T : Scheme.{0}) : Prop :=
  ∀ x : T, ¬ IsUnit ((p : ℕ) : T.presheaf.stalk x)

variable {p} in
/-- If `p` is not a unit at `x`, it is not a unit at `f x` (stalk maps are local). -/
theorem not_isUnit_of_stalkMap {T' T : Scheme.{0}} (f : T' ⟶ T) (x : T')
    (h : ¬ IsUnit ((p : ℕ) : T'.presheaf.stalk x)) : ¬ IsUnit ((p : ℕ) : T.presheaf.stalk (f x)) :=
  fun hx => h (by simpa using (isUnit_map_iff (f.stalkMap x).hom _).mpr hx)

variable {p} in
/-- `PNil` pulls back along any morphism of schemes. -/
theorem PNil.of_hom {T' T : Scheme.{0}} (f : T' ⟶ T) (h : PNil p T) : PNil p T' := by
  intro x hx
  refine h (f x) ((isUnit_map_iff (f.stalkMap x).hom _).mp ?_)
  rwa [map_natCast]

/-- `p` is nowhere a unit on `Spec R` when `p` is nilpotent in `R`. -/
theorem PNil.spec (R : CommRingCat.{0}) (k : ℕ) (hk : ((p : R)) ^ k = 0) : PNil p (Spec R) := by
  intro x hx
  let φ : R →+* (Spec R).presheaf.stalk x :=
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial).hom
  have h0 : ((p : (Spec R).presheaf.stalk x)) ^ k = 0 := by
    rw [← map_natCast φ, ← map_pow, hk, map_zero]
  exact not_isUnit_zero (h0 ▸ hx.pow k)

variable {p} in
/-- On an affine scheme `Spec R` on which `p` is nowhere a unit, `p` is nilpotent in `R`. -/
theorem PNil.isNilpotent {R : CommRingCat.{0}} (h : PNil p (Spec R)) : IsNilpotent (p : R) := by
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  by_contra hp
  let x : Spec R := (⟨J, hJ⟩ : PrimeSpectrum R)
  have hx : x ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv.hom (p : R)) := by
    rw [basicOpen_eq_of_affine]; exact hp
  rw [Scheme.mem_basicOpen_top] at hx
  refine h x ?_
  have e : ((Spec R).presheaf.germ ⊤ x trivial).hom ((Scheme.ΓSpecIso R).inv.hom (p : R)) =
      ((p : ℕ) : (Spec R).presheaf.stalk x) := by
    rw [map_natCast, map_natCast]
  exact e ▸ hx

/-- The functor of points of `Spf ℤ_p` over `Spec ℤ`, valued in discrete categories. -/
def spfFunctor : (Over specZ)ᵒᵖ ⥤ Cat.{0, 0} where
  obj T := Cat.of (Discrete (PLift (PNil p T.unop.left)))
  map f := (Discrete.functor fun h : PLift (PNil p _) =>
    (Discrete.mk (PLift.up (h.down.of_hom f.unop.left)) :
      Discrete (PLift (PNil p _)))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The stack `Spf ℤ_p` over `Spec ℤ`. -/
abbrev spf : LocallyDiscrete (Over specZ)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  (spfFunctor p).toPseudofunctor'

variable {p}

/-- The unique object of a non-empty fibre of `Spf ℤ_p`. -/
def spfPt {T : Over specZ} (h : PNil p T.left) : (spf p).obj (.mk (op T)) :=
  Discrete.mk (PLift.up h)

/-- An object of the fibre of `Spf ℤ_p` over `T` is the condition that `p` is nowhere a unit. -/
theorem spfProof {T : Over specZ} (a : (spf p).obj (.mk (op T))) : PNil p T.left :=
  a.as.down

/-- Objects of a fibre of `Spf ℤ_p` are equal. -/
theorem spfObj_eq {T : Over specZ} (a b : (spf p).obj (.mk (op T))) : a = b :=
  Discrete.ext (Subsingleton.elim _ _)

/-- The unique morphism between two objects of a fibre of `Spf ℤ_p`. -/
def spfHom {T : Over specZ} (a b : (spf p).obj (.mk (op T))) : a ⟶ b :=
  eqToHom (spfObj_eq a b)

/-- Morphisms in a fibre of `Spf ℤ_p` are unique. -/
theorem spfHom_ext {T : Over specZ} {a b : (spf p).obj (.mk (op T))} (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The condition `PNil` descends along fppf covering sieves (they are jointly surjective). -/
theorem pnil_of_mem_fppf {S : Over specZ} (R : Sieve S)
    (hR : R ∈ (Scheme.fppfTopology.over specZ) S)
    (hobj : ∀ ⦃Z : Over specZ⦄ (f : Z ⟶ S), R f → PNil p Z.left) : PNil p S.left := by
  intro x
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ => by
    rw [Scheme.fppfPrecoverage, Scheme.singleton_mem_precoverage_iff]
    exact ⟨f.surjective, inferInstanceAs (Flat f), inferInstanceAs (LocallyOfFinitePresentation f)⟩⟩
  rw [GrothendieckTopology.mem_over_iff,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨R', hR', hle⟩ := hR
  obtain ⟨Z, f, hf, ⟨z, rfl⟩⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).1 hR'.1 x
  have hZ := hobj _ ((Sieve.overEquiv_iff R f).1 ((show R' f → _ from hle Z f) hf))
  exact not_isUnit_of_stalkMap f z (hZ z)

/-- `Spf ℤ_p` is a stack for the fppf topology. -/
theorem spf_isStack : (spf p).IsStack (Scheme.fppfTopology.over specZ) where
  isSheaf M N := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R _ x _
    refine ⟨spfHom _ _, ?_, ?_⟩
    · intro _ _ _
      exact spfHom_ext _ _
    · intro _ _
      exact spfHom_ext _ _
  essSurj_of_sieve R hR := ⟨fun D => ⟨spfPt (pnil_of_mem_fppf R hR fun _ f hf =>
      spfProof (D.obj (Presieve.categoryMk R.arrows f hf))), ⟨Pseudofunctor.DescentData.isoMk
    (fun _ => ⟨spfHom _ _, spfHom _ _, spfHom_ext _ _, spfHom_ext _ _⟩)
    (by intros; exact spfHom_ext _ _)⟩⟩⟩

/-- A morphism of `∫ᶜ Spf ℤ_p` is a morphism over `Spec ℤ` (the fibres are subsingletons). -/
def spfMk {a b : ∫ᶜ spf p} (g : a.base ⟶ b.base) : a ⟶ b :=
  ⟨g, spfHom _ _⟩

/-- Morphisms of `∫ᶜ Spf ℤ_p` are determined by their underlying morphism of schemes. -/
theorem spfHom_ext' {a b : ∫ᶜ spf p} (f g : a ⟶ b) (h : f.base.left = g.base.left) : f = g :=
  Hom.ext _ _ (Over.OverMorphism.ext h) (spfHom_ext _ _)

variable (p)

/-- The ideal `(p^(n+1)) ⊆ ℤ`. -/
abbrev lvlIdeal (n : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ) ^ (n + 1)}

/-- The ring `ℤ/p^(n+1)`. -/
abbrev lvlRing (n : ℕ) : CommRingCat.{0} := .of (ℤ ⧸ lvlIdeal p n)

theorem lvlIdeal_le {n m : ℕ} (h : n ≤ m) : lvlIdeal p m ≤ lvlIdeal p n :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega))

/-- The transition map `ℤ/p^(m+1) → ℤ/p^(n+1)` for `n ≤ m`. -/
def lvlMap {n m : ℕ} (h : n ≤ m) : lvlRing p m ⟶ lvlRing p n :=
  CommRingCat.ofHom (Ideal.Quotient.factor (lvlIdeal_le p h))

/-- Ring maps out of `ℤ/p^(n+1)` are unique. -/
theorem lvlRing_hom_ext {n : ℕ} {A : CommRingCat.{0}} (f g : lvlRing p n ⟶ A) : f = g :=
  CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _))

/-- `p^(n+1) = 0` in `ℤ/p^(n+1)`. -/
theorem lvlRing_pow_eq_zero (n : ℕ) : ((p : lvlRing p n)) ^ (n + 1) = 0 := by
  rw [show ((p : lvlRing p n)) = Ideal.Quotient.mk _ (p : ℤ) from (map_natCast _ p).symm,
    ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- The structure map `Spec ℤ/p^(n+1) → Spec ℤ`. -/
def lvlStr (n : ℕ) : Spec (lvlRing p n) ⟶ specZ :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

instance (n : ℕ) : IsClosedImmersion (lvlStr p n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance (n : ℕ) : Mono (lvlStr p n) :=
  inferInstance

/-- `p` is nowhere a unit on `Spec ℤ/p^(n+1)`. -/
theorem pnil_lvl (n : ℕ) : PNil p (Over.mk (lvlStr p n)).left :=
  PNil.spec p _ (n + 1) (lvlRing_pow_eq_zero p n)

/-- The transitions `Spec ℤ/p^(n+1) → Spec ℤ/p^(m+1)` are surjective. -/
theorem spec_lvlMap_surjective {n m : ℕ} (h : n ≤ m) : Surjective (Spec.map (lvlMap p h)) := by
  have hQ : ∀ Q : PrimeSpectrum (lvlRing p m),
      Q ∈ Set.range (PrimeSpectrum.comap (lvlMap p h).hom) := by
    intro Q
    rw [range_comap_of_surjective _ (lvlMap p h).hom
        (Ideal.Quotient.factor_surjective (lvlIdeal_le p h)),
      PrimeSpectrum.mem_zeroLocus]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    change Ideal.Quotient.factor (lvlIdeal_le p h) (Ideal.Quotient.mk _ a) = 0 at hx
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have hp : Ideal.Quotient.mk (lvlIdeal p m) (p : ℤ) ∈ Q.asIdeal := by
      refine Q.isPrime.mem_of_pow_mem (m + 1) ?_
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact Q.asIdeal.zero_mem
    rw [SetLike.mem_coe, map_mul, map_pow]
    exact Q.asIdeal.mul_mem_right _ (Q.asIdeal.pow_mem_of_mem hp _ (Nat.succ_pos _))
  refine ⟨fun Q => ?_⟩
  obtain ⟨P, hP⟩ := hQ Q
  exact ⟨P, hP⟩

/-- The embedding of the schemes over `Spec ℤ` on which `p` is nowhere a unit into `∫ᶜ Spf ℤ_p`. -/
def toSpf : ObjectProperty.FullSubcategory (fun T : Over specZ => PNil p T.left) ⥤ ∫ᶜ spf p where
  obj T := ⟨T.obj, spfPt T.property⟩
  map f := spfMk f.hom
  map_id _ := spfHom_ext' _ _ rfl
  map_comp _ _ := spfHom_ext' _ _ rfl

/-- The levels `Spec ℤ/p^(n+1)` over `Spec ℤ` and the transitions between them. -/
def lvlOver : ℕ ⥤ Over specZ where
  obj n := Over.mk (lvlStr p n)
  map h := Over.homMk (Spec.map (lvlMap p (leOfHom h))) (specZIsTerminal.hom_ext _ _)
  map_id n := Over.OverMorphism.ext (by
    change Spec.map (lvlMap p _) = 𝟙 _
    rw [lvlRing_hom_ext p (lvlMap p _) (𝟙 _), Spec.map_id])
  map_comp _ _ := Over.OverMorphism.ext (by
    change Spec.map (lvlMap p _) = Spec.map (lvlMap p _) ≫ Spec.map (lvlMap p _)
    rw [← Spec.map_comp]
    exact congrArg Spec.map (lvlRing_hom_ext p _ _))

/-- The levels `Spec ℤ/p^(n+1) → Spf ℤ_p` and the transitions over `Spf ℤ_p`. -/
def lvlDiagram : ℕ ⥤ ∫ᶜ spf p :=
  ObjectProperty.lift _ (lvlOver p) (pnil_lvl p) ⋙ toSpf p

/-- The level `Spec ℤ/p^(n+1) → Spf ℤ_p`. -/
abbrev lvlObj (n : ℕ) : ∫ᶜ spf p :=
  (lvlDiagram p).obj n

theorem lvlDiagram_map_base_left {n m : ℕ} (h : n ⟶ m) :
    ((lvlDiagram p).map h).base.left = Spec.map (lvlMap p (leOfHom h)) :=
  rfl

/-- The affine formal algebraic space `colim_n Spec ℤ/p^(n+1) → Spf ℤ_p`. -/
abbrev spfChart : (spf p).IndAffineChart where
  J := ℕ
  diagram := lvlDiagram p
  isAffine _ := show IsAffine (Spec _) from inferInstance
  isClosedImmersion h := by
    rw [lvlDiagram_map_base_left]
    exact IsClosedImmersion.spec_of_surjective (lvlMap p (leOfHom h))
      (Ideal.Quotient.factor_surjective (lvlIdeal_le p (leOfHom h)))
  surjective h := by
    rw [lvlDiagram_map_base_left]
    exact spec_lvlMap_surjective p (leOfHom h)

variable {p}

/-- The ring map `ℤ/p^(k+1) → R` when `p^k = 0` in `R`. -/
def lvlLift (R : CommRingCat.{0}) (k : ℕ) (hk : ((p : R)) ^ k = 0) : lvlRing p k ⟶ R :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (Int.castRingHom R) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [pow_succ, hk]))

section FibreProduct

variable (U : (spf p).IndAffineChart) (τ : ∫ᶜ spf p)

/-- The base scheme `U_j` of a level of the chart. -/
abbrev lvlBase (j : U.J) : Scheme.{0} :=
  (U.diagram.obj j).base.left

/-- The structure morphism `U_j → Spec ℤ` of a level of the chart. -/
abbrev lvlHom (j : U.J) : lvlBase U j ⟶ specZ :=
  (U.diagram.obj j).base.hom

/-- The level `U_j ×_{Spf ℤ_p} T = U_j ×_{Spec ℤ} T → Spf ℤ_p`. -/
def fpLevel (j : U.J) : ∫ᶜ spf p :=
  ⟨Over.mk (pullback.snd (lvlHom U j) τ.base.hom ≫ τ.base.hom),
    spfPt ((spfProof τ.fiber).of_hom (pullback.snd (lvlHom U j) τ.base.hom))⟩

/-- The projection `U_j ×_{Spf ℤ_p} T → U_j`. -/
def fpFst (j : U.J) : fpLevel U τ j ⟶ U.diagram.obj j :=
  spfMk (Over.homMk (pullback.fst (lvlHom U j) τ.base.hom) (specZIsTerminal.hom_ext _ _))

/-- The projection `U_j ×_{Spf ℤ_p} T → T`. -/
def fpSnd (j : U.J) : fpLevel U τ j ⟶ τ :=
  spfMk (Over.homMk (pullback.snd (lvlHom U j) τ.base.hom) rfl)

/-- `U_j ×_{Spf ℤ_p} T` is the 2-fibre product: spans lift uniquely. -/
theorem fp_existsUnique_lift (j : U.J) {σ : ∫ᶜ spf p} (a : σ ⟶ U.diagram.obj j)
    (b : σ ⟶ τ) : ∃! k : σ ⟶ fpLevel U τ j, k ≫ fpFst U τ j = a ∧ k ≫ fpSnd U τ j = b := by
  refine ⟨spfMk (Over.homMk (pullback.lift a.base.left b.base.left
    (specZIsTerminal.hom_ext _ _)) (specZIsTerminal.hom_ext _ _)), ⟨?_, ?_⟩, ?_⟩
  · exact spfHom_ext' _ _ (pullback.lift_fst _ _ _)
  · exact spfHom_ext' _ _ (pullback.lift_snd _ _ _)
  · rintro k ⟨ha, hb⟩
    refine spfHom_ext' _ _
      (pullback.hom_ext (f := lvlHom U j) (g := τ.base.hom) ?_ ?_)
    · exact (congrArg (fun f => f.base.left) ha).trans
        (pullback.lift_fst (f := lvlHom U j) (g := τ.base.hom) _ _ _).symm
    · exact (congrArg (fun f => f.base.left) hb).trans
        (pullback.lift_snd (f := lvlHom U j) (g := τ.base.hom) _ _ _).symm

theorem fp_mono_incl [∀ j, Mono (lvlHom U j)] (j : U.J) :
    Mono (pullback.snd (lvlHom U j) τ.base.hom) :=
  inferInstance

theorem fp_incl_toBase (j : U.J) :
    pullback.snd (lvlHom U j) τ.base.hom ≫ 𝟙 τ.base.left = (fpSnd U τ j).base.left :=
  Category.comp_id _

theorem fp_incl_comp {i j : U.J} (k : fpLevel U τ i ⟶ fpLevel U τ j)
    (hsnd : k ≫ fpSnd U τ j = fpSnd U τ i) :
    k.base.left ≫ pullback.snd (lvlHom U j) τ.base.hom = pullback.snd (lvlHom U i) τ.base.hom :=
  congrArg (fun f => f.base.left) hsnd

/-- Every `Spec R → T` factors through some level `U_j ×_{Spec ℤ} T` (`p` is nilpotent on
`Spec R`, so `Spec R → Spec ℤ` factors through some `Spec ℤ/p^(k+1)`, hence through `U_j`). -/
theorem fp_exists_factor (hcof : ∀ k : ℕ, ∃ j : U.J, Nonempty (Spec (lvlRing p k) ⟶ lvlBase U j))
    (R : CommRingCat.{0}) (g : Spec R ⟶ τ.base.left) :
    ∃ (j : U.J) (g' : Spec R ⟶ (fpLevel U τ j).base.left),
      g' ≫ pullback.snd (lvlHom U j) τ.base.hom = g := by
  obtain ⟨k, hk⟩ := ((spfProof τ.fiber).of_hom g).isNilpotent
  obtain ⟨j, ⟨e⟩⟩ := hcof k
  exact ⟨j, pullback.lift (Spec.map (lvlLift R k hk) ≫ e) g (specZIsTerminal.hom_ext _ _),
    pullback.lift_snd _ _ _⟩

/-- The fibre product `U ×_{Spf ℤ_p} T` of a chart of `Spf ℤ_p` whose levels are subschemes of
`Spec ℤ`, cofinal with the `Spec ℤ/p^(k+1)`: the levels are the closed subschemes `U_j ×_ℤ T` of
`T`, and their colimit is `T` itself. -/
def fpFibreProduct [∀ j, Mono (lvlHom U j)]
    (hcof : ∀ k : ℕ, ∃ j : U.J, Nonempty (Spec (lvlRing p k) ⟶ lvlBase U j)) :
    U.FibreProduct τ where
  level j := fpLevel U τ j
  fst j := fpFst U τ j
  snd j := fpSnd U τ j
  existsUnique_lift j _ a b := fp_existsUnique_lift U τ j a b
  W := τ.base.left
  toBase := 𝟙 _
  incl j := pullback.snd (lvlHom U j) τ.base.hom
  mono_incl j := fp_mono_incl U τ j
  incl_toBase j := fp_incl_toBase U τ j
  incl_comp _ k _ hsnd := fp_incl_comp U τ k hsnd
  exists_factor R g := fp_exists_factor U τ hcof R g

end FibreProduct

theorem spfChart_lvlHom (n : (spfChart p).J) : lvlHom (spfChart p) n = lvlStr p n :=
  rfl

instance (n : (spfChart p).J) : Mono (lvlHom (spfChart p) n) := by
  rw [spfChart_lvlHom]
  exact (inferInstance : ∀ m : ℕ, Mono (lvlStr p m)) n

/-- The standard chart is cofinal with itself. -/
theorem spfChart_cofinal (k : ℕ) :
    ∃ j : (spfChart p).J, Nonempty (Spec (lvlRing p k) ⟶ lvlBase (spfChart p) j) :=
  ⟨k, ⟨𝟙 _⟩⟩

/-- The fibre product `(colim_n Spec ℤ/p^(n+1)) ×_{Spf ℤ_p} T`: the levels are the closed
subschemes `V(p^(n+1)) ⊆ T`, and their colimit is `T` itself. -/
def spfFibreProduct (τ : ∫ᶜ spf p) : (spfChart p).FibreProduct τ :=
  fpFibreProduct (spfChart p) τ spfChart_cofinal

/-- The formal atlas of `Spf ℤ_p` given by the chart `colim_n Spec ℤ/p^(n+1)`. -/
def spfAtlas : (spf p).FormalAtlas where
  I := PUnit
  chart _ := spfChart p
  fibreProduct _ τ := spfFibreProduct τ
  smooth _ _ := show Smooth (𝟙 _) from inferInstance
  exists_mem_range _ x := ⟨PUnit.unit, x, rfl⟩

/-- `Spf ℤ_p` is a formal algebraic stack over `Spec ℤ`. -/
theorem spf_isFormalAlgebraicStack : (spf p).IsFormalAlgebraicStack where
  toIsStack := spf_isStack
  isGroupoid _ := ⟨fun _ => ⟨⟨spfHom _ _, spfHom_ext _ _, spfHom_ext _ _⟩⟩⟩
  nonempty_formalAtlas := ⟨spfAtlas⟩

variable (p)

/-- The affine formal algebraic space `Spf ℤ₂ = colim_n Spec ℤ/2^(n+1)`, mapping to the stack
`Spf ℤ₂` over `Spec ℤ` (Emerton–Gee, Appendix A, p. 217; Stacks Tag 0AIH). -/
def spfTwoChart : (spf 2).IndAffineChart :=
  spfChart 2

/-- The fibre product `Spf ℤ₂ ×_{Spf ℤ₂} Spec ℤ/4 = colim_n Spec ℤ/(2^(n+1), 4) = Spec ℤ/4` of the
chart `colim_n Spec ℤ/2^(n+1)` with the level `Spec ℤ/4 → Spf ℤ₂` (Emerton–Gee, Appendix A,
Definition A.6; Stacks Tag 0AIH). Catalogue: nt-def-formal-algebraic-stack. -/
def spfTwoFibreProduct : spfTwoChart.FibreProduct (lvlObj 2 1) :=
  spfFibreProduct (lvlObj 2 1)

/-- The formal atlas `colim_n Spec ℤ/2^(n+1) → Spf ℤ₂` of the stack `Spf ℤ₂` over `Spec ℤ`
(Emerton–Gee, Appendix A, Definition A.6 and p. 217; Stacks Tag 0AIH). Catalogue:
nt-def-formal-algebraic-stack. -/
def spfTwoAtlas : (spf 2).FormalAtlas :=
  spfAtlas

/-- `Spf ℤ₂` is a formal algebraic stack over `Spec ℤ` (Emerton–Gee, Appendix A, Definition A.6,
with the formal algebraic space `Spf ℤ₂ = colim_n Spec ℤ/2^(n+1)` of p. 217). Catalogue:
nt-def-formal-algebraic-stack. -/
theorem spfTwo_isFormalAlgebraicStack : (spf 2).IsFormalAlgebraicStack :=
  spf_isFormalAlgebraicStack

end

end NT.Witnesses.AlgebraicGeometry.Stack.FormalAlgebraic
