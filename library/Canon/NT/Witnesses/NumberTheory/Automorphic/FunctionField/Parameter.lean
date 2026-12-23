import Canon.NumberTheory.Automorphic.FunctionField.Parameter
import Canon.NumberTheory.Automorphic.FunctionField.Parameter.Sanity
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace NT.Witnesses.NumberTheory.Automorphic.FunctionField.Parameter

section StrictLocalization

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)

/-- The presheaf `V ↦ Γ(V, O_V)` on the small étale site of `Y`. -/
abbrev gammaEt (Y : Scheme.{u}) : Y.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ

/-- The map `Y_(y) → U` to an affine `y`-pointed étale neighbourhood `(U, u)`: `Spec` of the
germ map `Γ(U) → O^{sh}_{Y,y}`, followed by `Spec Γ(U) ≅ U`. -/
def toNbhd (U : Y.Etale) [IsAffine U.left] (u : (Scheme.pointSmallEtale y).fiber.obj U) :
    Y.strictLocalization y ⟶ U.left :=
  Spec.map ((Scheme.pointSmallEtale y).toPresheafFiber U u (gammaEt Y)) ≫ U.left.isoSpec.inv

theorem toNbhd_naturality {U V : Y.Etale} [IsAffine U.left] [IsAffine V.left] (f : U ⟶ V)
    (u : (Scheme.pointSmallEtale y).fiber.obj U) :
    toNbhd y U u ≫ f.left = toNbhd y V ((Scheme.pointSmallEtale y).fiber.map f u) := by
  have key : U.left.isoSpec.inv ≫ f.left = Spec.map ((gammaEt Y).map f.op) ≫ V.left.isoSpec.inv :=
    (Scheme.isoSpec_inv_naturality f.left).symm
  calc _ = Spec.map ((Scheme.pointSmallEtale y).toPresheafFiber U u (gammaEt Y)) ≫
        (U.left.isoSpec.inv ≫ f.left) := Category.assoc _ _ _
    _ = Spec.map ((Scheme.pointSmallEtale y).toPresheafFiber U u (gammaEt Y)) ≫
        (Spec.map ((gammaEt Y).map f.op) ≫ V.left.isoSpec.inv) := congrArg (_ ≫ ·) key
    _ = Spec.map ((gammaEt Y).map f.op ≫
          (Scheme.pointSmallEtale y).toPresheafFiber U u (gammaEt Y)) ≫ V.left.isoSpec.inv :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.left.isoSpec.inv) (Spec.map_comp _ _).symm)
    _ = _ := congrArg (fun g => Spec.map g ≫ V.left.isoSpec.inv)
      (GrothendieckTopology.Point.toPresheafFiber_w _ f u (gammaEt Y))

/-- Every `y`-pointed étale neighbourhood is refined by an affine one. -/
theorem exists_affine_to (V : Y.Etale) (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    ∃ (U : Y.Etale) (_ : IsAffine U.left) (u : (Scheme.pointSmallEtale y).fiber.obj U)
      (c : U ⟶ V), (Scheme.pointSmallEtale y).fiber.map c u = v := by
  let vl : Spec (.of Ω) ⟶ V.left := v.left
  obtain ⟨i, hi⟩ : ∃ i, i = V.left.affineCover.idx (vl (default : Spec (.of Ω))) := ⟨_, rfl⟩
  have : IsOpenImmersion (V.left.affineCover.f i) := V.left.affineCover.map_prop i
  have hr : Set.range vl ⊆ Set.range (V.left.affineCover.f i) := by
    rintro _ ⟨a, rfl⟩
    obtain rfl : a = default := Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _
    exact hi ▸ V.left.affineCover.covers _
  have hv : vl ≫ V.hom = y := Over.w v
  refine ⟨Scheme.Etale.mk (V.left.affineCover.f i ≫ V.hom),
    inferInstanceAs (IsAffine (V.left.affineCover.X i)),
    Over.homMk (IsOpenImmersion.lift (H := this) (V.left.affineCover.f i) vl hr) ?_,
    MorphismProperty.Over.homMk (V.left.affineCover.f i) rfl trivial, ?_⟩
  · change _ ≫ V.left.affineCover.f i ≫ V.hom = y
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.hom)
      (IsOpenImmersion.lift_fac (H := this) _ vl hr))).trans hv
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac (H := this) _ vl hr)

/-- Two affine pointed neighbourhoods mapping to the same pointed neighbourhood `(W, w)` give
the same map `Y_(y) → W` (cofilteredness of the pointed neighbourhoods). -/
theorem toNbhd_comp_eq {W U₁ U₂ : Y.Etale} [IsAffine U₁.left] [IsAffine U₂.left]
    (u₁ : (Scheme.pointSmallEtale y).fiber.obj U₁) (u₂ : (Scheme.pointSmallEtale y).fiber.obj U₂)
    (φ₁ : U₁ ⟶ W) (φ₂ : U₂ ⟶ W)
    (h : (Scheme.pointSmallEtale y).fiber.map φ₁ u₁ = (Scheme.pointSmallEtale y).fiber.map φ₂ u₂) :
    toNbhd y U₁ u₁ ≫ φ₁.left = toNbhd y U₂ u₂ ≫ φ₂.left := by
  obtain ⟨⟨U₃, u₃⟩, g₁, g₂, hg⟩ := IsCofiltered.cospan
    (CategoryOfElements.homMk ⟨U₁, u₁⟩ ⟨W, (Scheme.pointSmallEtale y).fiber.map φ₁ u₁⟩ φ₁ rfl)
    (CategoryOfElements.homMk ⟨U₂, u₂⟩ ⟨W, (Scheme.pointSmallEtale y).fiber.map φ₁ u₁⟩ φ₂ h.symm)
  obtain ⟨U₄, _, u₄, c, hc⟩ := exists_affine_to y U₃ u₃
  have e₁ : toNbhd y U₁ u₁ = toNbhd y U₄ u₄ ≫ (c ≫ g₁.1).left := by
    rw [toNbhd_naturality, Functor.map_comp_apply, hc, g₁.2]
  have e₂ : toNbhd y U₂ u₂ = toNbhd y U₄ u₄ ≫ (c ≫ g₂.1).left := by
    rw [toNbhd_naturality, Functor.map_comp_apply, hc, g₂.2]
  have hg' : c ≫ g₁.1 ≫ φ₁ = c ≫ g₂.1 ≫ φ₂ := congrArg (c ≫ ·) (congrArg Subtype.val hg)
  rw [e₁, e₂]
  calc _ = toNbhd y U₄ u₄ ≫ (c ≫ g₁.1 ≫ φ₁).left := Category.assoc _ _ _
    _ = toNbhd y U₄ u₄ ≫ (c ≫ g₂.1 ≫ φ₂).left := by rw [hg']
    _ = _ := (Category.assoc _ _ _).symm

/-- The map `Y_(y) → V` to any `y`-pointed étale neighbourhood `(V, v)`, through an affine
pointed neighbourhood refining it (independent of the choice, `toEtale_eq`). -/
def toEtale (V : Y.Etale) (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    Y.strictLocalization y ⟶ V.left :=
  have := (exists_affine_to y V v).choose_spec.choose
  toNbhd y _ (exists_affine_to y V v).choose_spec.choose_spec.choose ≫
    (exists_affine_to y V v).choose_spec.choose_spec.choose_spec.choose.left

theorem toEtale_eq {V U : Y.Etale} [IsAffine U.left] (v : (Scheme.pointSmallEtale y).fiber.obj V)
    (u : (Scheme.pointSmallEtale y).fiber.obj U) (c : U ⟶ V)
    (hc : (Scheme.pointSmallEtale y).fiber.map c u = v) :
    toEtale y V v = toNbhd y U u ≫ c.left := by
  have := (exists_affine_to y V v).choose_spec.choose
  exact toNbhd_comp_eq y _ u _ c
    ((exists_affine_to y V v).choose_spec.choose_spec.choose_spec.choose_spec.trans hc.symm)

theorem toEtale_naturality {V W : Y.Etale} (f : V ⟶ W)
    (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    toEtale y V v ≫ f.left = toEtale y W ((Scheme.pointSmallEtale y).fiber.map f v) := by
  obtain ⟨U, _, u, c, hc⟩ := exists_affine_to y V v
  rw [toEtale_eq y v u c hc, toEtale_eq y _ u (c ≫ f) (by rw [Functor.map_comp_apply, hc])]
  exact Category.assoc _ _ _

/-- `Y` itself, as a `y`-pointed étale neighbourhood. -/
abbrev topEt : Y.Etale := Scheme.Etale.mk (𝟙 Y)

/-- The point `y` of `topEt`. -/
def topPt : (Scheme.pointSmallEtale y).fiber.obj topEt := Over.homMk y (Category.comp_id y)

/-- The structure morphism of an étale `Y`-scheme, as a morphism of the small étale site. -/
def toTop (V : Y.Etale) : V ⟶ topEt :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial

theorem fiber_map_toTop (V : Y.Etale) (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    (Scheme.pointSmallEtale y).fiber.map (toTop V) v = topPt y :=
  Over.OverMorphism.ext (Over.w v)

/-- The structure map `Y_(y) → Y` is `Y_(y) → U → Y` for every affine pointed neighbourhood. -/
theorem toBase_eq (U : Y.Etale) [IsAffine U.left] (u : (Scheme.pointSmallEtale y).fiber.obj U) :
    Scheme.strictLocalization.toBase y = toNbhd y U u ≫ U.hom := by
  have : IsOpenImmersion (Y.affineCover.f (Y.affineCover.idx (y default))) :=
    Y.affineCover.map_prop _
  have : IsAffine (Scheme.Etale.mk (Y.affineCover.f (Y.affineCover.idx (y default)))).left :=
    inferInstanceAs (IsAffine (Y.affineCover.X _))
  exact (Category.assoc _ _ _).symm.trans (toNbhd_comp_eq y _ u (toTop _) (toTop U)
    ((fiber_map_toTop y _ _).trans (fiber_map_toTop y U u).symm))

theorem toEtale_hom (V : Y.Etale) (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    toEtale y V v ≫ V.hom = Scheme.strictLocalization.toBase y := by
  obtain ⟨U, _, u, c, hc⟩ := exists_affine_to y V v
  rw [toEtale_eq y v u c hc, toBase_eq y U u]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (MorphismProperty.Over.w c))

/-- The specialization arrow `ℓ ≫ toBase → y` of points of the small étale site of `Y` given by
a geometric point `ℓ` of the strict localization `Y_(y)`: the `y`-pointed neighbourhood `(V, v)`
goes to the lift `ℓ ≫ (Y_(y) → V)` of `ℓ ≫ toBase`. -/
def spOf {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (ℓ : Spec (.of Ω') ⟶ Y.strictLocalization y) :
    Scheme.pointSmallEtale (ℓ ≫ Scheme.strictLocalization.toBase y) ⟶
      Scheme.pointSmallEtale y where
  hom :=
    { app := fun V => TypeCat.ofHom fun v => Over.homMk (ℓ ≫ toEtale y V v)
        ((Category.assoc _ _ _).trans (congrArg (ℓ ≫ ·) (toEtale_hom y V v)))
      naturality := fun V W f => by
        ext v
        refine Over.OverMorphism.ext ?_
        exact (congrArg (ℓ ≫ ·) (toEtale_naturality y f v).symm).trans
          (Category.assoc _ _ _).symm }

end StrictLocalization

/-- A point specializing to the generic point of an irreducible scheme is generic. -/
theorem isGenericPoint_of_specializes {X : Scheme.{u}} [IrreducibleSpace X] {z : X}
    (h : z ⤳ genericPoint X) : IsGenericPoint z Set.univ :=
  isGenericPoint_iff_specializes.mpr fun t =>
    ⟨fun _ => Set.mem_univ t, fun _ => h.trans ((genericPoint_spec X).specializes (Set.mem_univ t))⟩

/-- `Spec` of a ring map `g : R → K` to a field sends the point of `Spec K` to a prime
specializing to `p` as soon as `g` kills nothing outside `p`. -/
theorem specMap_default_specializes {R : CommRingCat.{u}} {K : Type u} [Field K]
    (g : R ⟶ CommRingCat.of K) (p : PrimeSpectrum R) (h : ∀ s ∉ p.asIdeal, g s ≠ 0) :
    Spec.map g (default : Spec (.of K)) ⤳ p := by
  have key : (Spec.map g (default : Spec (.of K)) : PrimeSpectrum R).asIdeal ≤ p.asIdeal := by
    intro x hx
    by_contra hxp
    apply h x hxp
    have hbot : ((default : Spec (.of K)) : PrimeSpectrum K).asIdeal = ⊥ :=
      @Ideal.eq_bot_of_prime K _ _ ((default : Spec (.of K)) : PrimeSpectrum K).isPrime
    have hx' : g x ∈ ((default : Spec (.of K)) : PrimeSpectrum K).asIdeal := hx
    rw [hbot] at hx'
    exact hx'
  exact (PrimeSpectrum.le_iff_specializes _ _).mp key

section GenericPoint

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)

/-- A chosen affine `y`-pointed étale neighbourhood `U → Y`. -/
def chartU : Y.Etale := (exists_affine_to y topEt (topPt y)).choose

instance : IsAffine (chartU y).left := (exists_affine_to y topEt (topPt y)).choose_spec.choose

/-- The lift of `y` to the chart `U`. -/
def chartPt : (Scheme.pointSmallEtale y).fiber.obj (chartU y) :=
  (exists_affine_to y topEt (topPt y)).choose_spec.choose_spec.choose

/-- The germ map `Γ(U) → O^{sh}_{Y,y}` of the chart. -/
abbrev chartGerm : (gammaEt Y).obj (Opposite.op (chartU y)) ⟶ Y.strictHenselization y :=
  (Scheme.pointSmallEtale y).toPresheafFiber (chartU y) (chartPt y) (gammaEt Y)

variable [IrreducibleSpace Y]

/-- The chart has a point over the generic point of `Y` generalizing the lift of `y`. -/
theorem exists_chart_generic : ∃ ζ : (chartU y).left,
    ζ ⤳ (chartPt y).left (default : Spec (.of Ω)) ∧ (chartU y).hom ζ = genericPoint Y :=
  Flat.generalizingMap (chartU y).hom
    ((genericPoint_spec Y).specializes (Set.mem_univ _))

/-- A point `ζ` of the chart over the generic point of `Y`. -/
def chartGeneric : (chartU y).left := (exists_chart_generic y).choose

/-- The prime of `Γ(U)` at `ζ`. -/
def chartPrime : Ideal Γ((chartU y).left, ⊤) :=
  ((chartU y).left.isoSpec.hom (chartGeneric y)).asIdeal

instance : (chartPrime y).IsPrime := ((chartU y).left.isoSpec.hom (chartGeneric y)).isPrime

theorem mem_basicOpen_of_notMem {X : Scheme.{u}} [IsAffine X] (x : X) (s : Γ(X, ⊤))
    (hs : s ∉ (X.isoSpec.hom x).asIdeal) : x ∈ X.basicOpen s := by
  have e : X.isoSpec.inv (X.isoSpec.hom x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have h := congrArg (fun t => X.isoSpec.hom x ∈ t) (X.isoSpec_inv_preimage_zeroLocus {s})
  simp only [Set.mem_preimage, e, eq_iff_iff] at h
  have h' : x ∉ X.zeroLocus {s} := fun hx =>
    hs ((PrimeSpectrum.mem_zeroLocus _ _).mp (h.mp hx) (Set.mem_singleton s))
  rw [Scheme.zeroLocus_singleton] at h'
  simpa using h'

/-- A flat `g : W → X` with a point `w` such that `ζ ⤳ g w` cannot kill a function `s` with
`ζ ∈ D(s)`. -/
theorem appTop_ne_zero_of_flat {X W : Scheme.{u}} (g : W ⟶ X) [Flat g] (w : W) (ζ : X)
    (hζ : ζ ⤳ g w) (s : Γ(X, ⊤)) (hs : ζ ∈ X.basicOpen s) : g.appTop s ≠ 0 := by
  intro h0
  obtain ⟨w₁, -, hw₁⟩ := Flat.generalizingMap g hζ
  have hmem : g w₁ ∈ X.basicOpen s := hw₁ ▸ hs
  have hmem' : w₁ ∈ g ⁻¹ᵁ X.basicOpen s := hmem
  have hpre : g ⁻¹ᵁ X.basicOpen s = ⊥ := by
    refine (Scheme.preimage_basicOpen g s).trans ?_
    have h0' : (g.app ⊤) s = 0 := h0
    convert Scheme.basicOpen_zero (X := W) (g ⁻¹ᵁ ⊤) using 2
  rw [hpre] at hmem'
  exact hmem'

/-- No germ of a function not vanishing at `ζ` is zero in `O^{sh}_{Y,y}`: a pointed neighbourhood
on which it vanishes is flat over `U`, so it meets the fibre over `ζ`. -/
theorem chartGerm_ne_zero (s : Γ((chartU y).left, ⊤)) (hs : s ∉ chartPrime y) :
    chartGerm y s ≠ 0 := by
  intro h
  rw [← map_zero (ConcreteCategory.hom (chartGerm y))] at h
  obtain ⟨W, f, w, hw, h2⟩ :=
    ((Scheme.pointSmallEtale y).toPresheafFiber_eq_iff' _ _ _ _).mp h
  simp only [map_zero] at h2
  let wl : Spec (.of Ω) ⟶ W.left := w.left
  have hpt : f.left (wl default) = (chartPt y).left (default : Spec (.of Ω)) := by
    rw [← hw]
    rfl
  have hζ : chartGeneric y ⤳ f.left (wl default) :=
    hpt ▸ (exists_chart_generic y).choose_spec.1
  exact appTop_ne_zero_of_flat f.left (wl default) (chartGeneric y) hζ s
    (mem_basicOpen_of_notMem _ s hs) h2

/-- The germs of the functions not vanishing at `ζ`. -/
def genericSubmonoid : Submonoid (Y.strictHenselization y) :=
  (chartPrime y).primeCompl.map (chartGerm y).hom

theorem zero_notMem_genericSubmonoid : (0 : Y.strictHenselization y) ∉ genericSubmonoid y := by
  rintro ⟨s, hs, h0⟩
  exact chartGerm_ne_zero y s hs h0

/-- `O^{sh}_{Y,y}` localized at the germs of the functions not vanishing at `ζ`. -/
abbrev genericLoc := Localization (genericSubmonoid y)

instance : Nontrivial (genericLoc y) :=
  not_subsingleton_iff_nontrivial.mp fun h =>
    zero_notMem_genericSubmonoid y ((IsLocalization.subsingleton_iff (S := genericLoc y)).mp h)

/-- A maximal ideal of the localization. -/
def genericMax : Ideal (genericLoc y) := (Ideal.exists_maximal (genericLoc y)).choose

instance : (genericMax y).IsMaximal := (Ideal.exists_maximal (genericLoc y)).choose_spec

/-- Its residue field. -/
abbrev genericResidue := genericLoc y ⧸ genericMax y

instance : Field (genericResidue y) := Ideal.Quotient.field _

/-- The separably closed field `Ω'` of the geometric point of `Y_(y)` over the generic point. -/
abbrev genericField := AlgebraicClosure (genericResidue y)

/-- The ring map `O^{sh}_{Y,y} → Ω'`. -/
def genericRingHom : Y.strictHenselization y →+* genericField y :=
  (algebraMap (genericResidue y) (genericField y)).comp
    ((Ideal.Quotient.mk (genericMax y)).comp (algebraMap _ (genericLoc y)))

theorem genericRingHom_ne_zero (s : Γ((chartU y).left, ⊤)) (hs : s ∉ chartPrime y) :
    genericRingHom y (chartGerm y s) ≠ 0 := by
  have hu : IsUnit (algebraMap _ (genericLoc y) (chartGerm y s)) :=
    IsLocalization.map_units (genericLoc y) (⟨chartGerm y s, s, hs, rfl⟩ : genericSubmonoid y)
  exact ((hu.map (Ideal.Quotient.mk (genericMax y))).map
    (algebraMap (genericResidue y) (genericField y))).ne_zero

/-- The geometric point of the strict localization of `Y` at `y` lying over the generic point
of `Y`. -/
def genericLift : Spec (.of (genericField y)) ⟶ Y.strictLocalization y :=
  Spec.map (CommRingCat.ofHom (genericRingHom y))

theorem isGenericPoint_genericLift :
    IsGenericPoint ((genericLift y ≫ Scheme.strictLocalization.toBase y) default) Set.univ := by
  have hq := specMap_default_specializes (chartGerm y ≫ CommRingCat.ofHom (genericRingHom y))
    ((chartU y).left.isoSpec.hom (chartGeneric y)) (fun s hs => genericRingHom_ne_zero y s hs)
  have e1 : genericLift y ≫ Scheme.strictLocalization.toBase y =
      Spec.map (chartGerm y ≫ CommRingCat.ofHom (genericRingHom y)) ≫
        (chartU y).left.isoSpec.inv ≫ (chartU y).hom :=
    (congrArg (genericLift y ≫ ·) (toBase_eq y (chartU y) (chartPt y))).trans
      ((congrArg (genericLift y ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Spec.map_comp _ _).symm)))
  have e2 : (chartU y).left.isoSpec.inv ((chartU y).left.isoSpec.hom (chartGeneric y)) =
      chartGeneric y := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have e3 : ((chartU y).left.isoSpec.inv ≫ (chartU y).hom)
      ((chartU y).left.isoSpec.hom (chartGeneric y)) = genericPoint Y := by
    show (chartU y).hom ((chartU y).left.isoSpec.inv
      ((chartU y).left.isoSpec.hom (chartGeneric y))) = _
    rw [e2]
    exact (exists_chart_generic y).choose_spec.2
  have e4 : (genericLift y ≫ Scheme.strictLocalization.toBase y) default =
      ((chartU y).left.isoSpec.inv ≫ (chartU y).hom)
        ((Spec.map (chartGerm y ≫ CommRingCat.ofHom (genericRingHom y))) default) := by
    rw [e1]
    rfl
  have hz : (genericLift y ≫ Scheme.strictLocalization.toBase y) default ⤳ genericPoint Y := by
    rw [e4, ← e3]
    exact hq.map (Scheme.Hom.continuous _)
  exact isGenericPoint_of_specializes hz

end GenericPoint

section Datum

variable {S : Scheme.{u}} (X : Over S) (I : Type*) [Finite I]

/-- The geometric point `Δ(η̄) : Spec F̄ → X^I`, `F̄` the algebraic closure of `κ(η)`. -/
abbrev diagGeneric [IrreducibleSpace X.left] :
    Spec (.of (AlgebraicClosure (X.left.residueField (genericPoint X.left)))) ⟶
      (∏ᶜ fun _ : I => X).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField (genericPoint X.left))
    (AlgebraicClosure (X.left.residueField (genericPoint X.left))))) ≫
    X.left.fromSpecResidueField (genericPoint X.left) ≫ (Pi.lift fun _ : I => 𝟙 X).left

/-- The datum of §0.4 for irreducible `X` and `X^I`: `η` the generic point of `X`, `F̄` an
algebraic closure of `κ(η)`, `η^I` the geometric point `genericLift` of the strict localization
of `X^I` at `Δ(η̄)` (over the generic point of `X^I`) followed by `Y_(Δ(η̄)) → X^I`, and `sp` the
specialization arrow `spOf` it carries. -/
def datumOfIrreducible [IrreducibleSpace X.left] [IrreducibleSpace (∏ᶜ fun _ : I => X).left] :
    GenericSpecializationDatum X I where
  generic := genericPoint X.left
  isGenericPoint_generic := genericPoint_spec _
  closure := AlgebraicClosure (X.left.residueField (genericPoint X.left))
  fieldI := genericField (diagGeneric X I)
  pointI := genericLift (diagGeneric X I) ≫ Scheme.strictLocalization.toBase (diagGeneric X I)
  isGenericPoint_pointI := isGenericPoint_genericLift _
  sp := spOf _ _

end Datum

section AffineLine

/-- The base `S = Spec F₂`. -/
abbrev baseF2 : Scheme.{0} := Spec (.of (ZMod 2))

/-- The affine line `𝔸¹ = 𝔸(Unit; Spec F₂)` over `Spec F₂`. -/
abbrev affineLine : Over baseF2 := Over.mk (𝔸(Unit; baseF2) ↘ baseF2)

instance : IrreducibleSpace affineLine.left :=
  inferInstanceAs (IrreducibleSpace 𝔸(Unit; baseF2))

instance : IrreducibleSpace ↥(pullback affineLine.hom affineLine.hom) :=
  inferInstanceAs
    (IrreducibleSpace ↥(pullback (𝔸(Unit; baseF2) ↘ baseF2) (𝔸(Unit; baseF2) ↘ baseF2)))

/-- The two projections `𝔸¹ ×_S 𝔸¹ → 𝔸¹`, as a cone over `affineLine` in `Over S`. -/
def pullbackToPi : pullback affineLine.hom affineLine.hom ⟶ (∏ᶜ fun _ : Fin 2 => affineLine).left :=
  (Pi.lift (f := fun _ : Fin 2 => affineLine)
    (P := Over.mk (pullback.fst affineLine.hom affineLine.hom ≫ affineLine.hom))
    ![Over.homMk (pullback.fst _ _) rfl,
      Over.homMk (pullback.snd _ _) pullback.condition.symm]).left

/-- `X^{Fin 2} → X ×_S X`. -/
def piToPullback : (∏ᶜ fun _ : Fin 2 => affineLine).left ⟶ pullback affineLine.hom affineLine.hom :=
  pullback.lift (Pi.π (fun _ : Fin 2 => affineLine) 0).left
    (Pi.π (fun _ : Fin 2 => affineLine) 1).left (by rw [Over.w, Over.w])

theorem piToPullback_pullbackToPi : piToPullback ≫ pullbackToPi = 𝟙 _ := by
  have h : (Over.homMk piToPullback ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w _)) :
      (∏ᶜ fun _ : Fin 2 => affineLine) ⟶
        Over.mk (pullback.fst affineLine.hom affineLine.hom ≫ affineLine.hom)) ≫
      Pi.lift ![Over.homMk (pullback.fst _ _) rfl,
        Over.homMk (pullback.snd _ _) pullback.condition.symm] = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i
    · simp only [Category.assoc, Pi.lift_π, Category.id_comp]
      ext : 1
      exact pullback.lift_fst (f := affineLine.hom) (g := affineLine.hom) _ _ _
    · simp only [Category.assoc, Pi.lift_π, Category.id_comp]
      ext : 1
      exact pullback.lift_snd (f := affineLine.hom) (g := affineLine.hom) _ _ _
  exact congrArg CommaMorphism.left h

instance : IrreducibleSpace (∏ᶜ fun _ : Fin 2 => affineLine).left := by
  have hs : Function.Surjective pullbackToPi := fun t =>
    ⟨piToPullback t, by rw [← Scheme.Hom.comp_apply, piToPullback_pullbackToPi]; rfl⟩
  rw [irreducibleSpace_def]
  have := ((irreducibleSpace_def _).mp
    (inferInstance : IrreducibleSpace ↥(pullback affineLine.hom affineLine.hom))).image _
      (Scheme.Hom.continuous pullbackToPi).continuousOn
  rwa [Set.top_eq_univ, Set.image_univ_of_surjective hs] at this

/-- The datum of Lafforgue §0.4 for `X = 𝔸¹` over `F₂` and two legs: `η` the generic point of
`𝔸¹`, `F̄ = F₂(t)^alg`, `η^I` a geometric point over the generic point of `𝔸¹ × 𝔸¹` lying in the
strict localization at the diagonal point `Δ(η̄)`, and `sp : η^I → Δ(η̄)` the specialization arrow
it carries (a genuine specialization: `Δ(η̄)` lies over the generic point of the diagonal, not of
`𝔸¹ × 𝔸¹`). See more: lafforgue-v-chtoucas, §0.4, p. 20 (the source's curve over `F_q`, here
`𝔸¹` over `F₂`). -/
def affineLineDatum : GenericSpecializationDatum affineLine (Fin 2) :=
  datumOfIrreducible affineLine (Fin 2)

end AffineLine

end NT.Witnesses.NumberTheory.Automorphic.FunctionField.Parameter
