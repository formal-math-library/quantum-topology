import Canon.Lemmas.LanglandsSatake.Semisimple.SupportPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.LevelWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# The Gysin map and restriction to closed subsets

Let `g : X ⟶ Y` be a closed immersion of smooth proper schemes, `γ` a fundamental class and `Z'`,
`Z` closed with `g Z' ⊆ Z`. If the Gysin image of a class restricts to zero on `Z` then the class
restricts to zero on `Z'`: the restriction `g_* M ⟶ g_* (M_Z')` factors through `(g_* M)_Z`, and
a top class on `X` vanishes if its image pairs to zero with `g_* O_n`, by Poincaré duality on `Y`.
So the Gysin maps of the inclusions of the lattice ambients reflect the subspaces of weight `l`.

## Main results

* `LanglandsSatake.exists_restrictToClosed_pushforward`: the factorisation.
* `LanglandsSatake.deRhamRestriction_eq_zero_of_gysinMap`: the compatibility.
* `LanglandsSatake.mem_closureWeights_of_gysinMap`: for the weights.
* `LanglandsSatake.map_closureWeightsTotal_totalGysinMap`: so they carry weights onto weights.
* `LanglandsSatake.map_closureWeightsTotal_levelTransition`: the same for the transitions.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement TopologicalSpace Opposite
  SheafOfModules DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

/-- Independent submodules above a spanning family are that family. -/
theorem eq_of_le_of_iSupIndep {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : ι → Submodule R M} (hle : ∀ i, A i ≤ B i) (hA : ⨆ i, A i = ⊤) (hB : iSupIndep B) :
    A = B := funext fun i => le_antisymm (hle i) <| by
  have hsup : ⊤ ≤ A i ⊔ ⨆ (j) (_ : j ≠ i), B j := hA ▸ iSup_le fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j hj (hle j))
  refine Eq.le ?_
  calc B i = (A i ⊔ ⨆ (j) (_ : j ≠ i), B j) ⊓ B i := by rw [top_le_iff.1 hsup, top_inf_eq]
    _ = A i ⊔ (⨆ (j) (_ : j ≠ i), B j) ⊓ B i := sup_inf_assoc_of_le _ (hle i)
    _ = A i := by rw [inf_comm, (hB i).eq_bot, sup_bot_eq]

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

omit [CharZero k] [Smooth X.hom] in
/-- The sections supported in an open map only to zero into a module vanishing there. -/
theorem hom_sectionsSupportedIn_eq_zero (A : SheafOfModules.{u} (differentialOperatorSheaf X))
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}
    (hB : IsZeroOn B U) (f : sectionsSupportedIn A U ⟶ B) : f = 0 :=
  hom_ext_stalkAb fun x => by
    by_cases hx : x ∈ U
    · exact (Semipurity.isZero_stalkAb_of_isZeroOn hB hx).eq_of_tgt _ _
    · exact (isZero_stalkAb_sectionsSupportedIn A hx).eq_of_src _ _

omit [CharZero k] [Smooth X.hom] in
/-- An extension by zero from a closed subset vanishes off it. -/
theorem isZeroOn_extendByZero_of_disjoint (A : SheafOfModules.{u} (differentialOperatorSheaf X))
    {Z : Set X.left} (hZ : IsLocallyClosed Z) {W : X.left.Opens}
    (hW : Disjoint (W : Set X.left) Z) : IsZeroOn ((extendByZero hZ).obj A) W := fun V hV => by
  refine subsingleton_of_forall_eq 0 fun s => ?_
  refine TopCat.Presheaf.section_ext ⟨_, ((extendByZero hZ).obj A).isSheaf⟩ V s 0 fun x hx => ?_
  have := AddCommGrpCat.subsingleton_of_isZero
    (isZero_stalkAb_extendByZero hZ A (hW.notMem_of_mem_left (hV hx)))
  exact this.elim _ _

/-- **Restriction to closed subsets along a closed immersion**: if `g Z' ⊆ Z` the image of
`M ⟶ M_Z'` factors through `g_* M ⟶ (g_* M)_Z`. -/
theorem exists_restrictToClosed_pushforward
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {Z' : Set X.left} {Z : Set Y.left}
    (hZ' : IsClosed Z') (hZ : IsClosed Z) (hmaps : Set.MapsTo g.left Z' Z) :
    ∃ θ : (extendByZero hZ.isLocallyClosed).obj ((pushforwardDModule g).obj M) ⟶
        (pushforwardDModule g).obj ((extendByZero hZ'.isLocallyClosed).obj M),
      restrictToClosed ((pushforwardDModule g).obj M) hZ ≫ θ =
        (pushforwardDModule g).map (restrictToClosed M hZ') := zeta% clean% by
  have hzero : IsZeroOn ((pushforwardDModule g).obj ((extendByZero hZ'.isLocallyClosed).obj M))
      (exteriorOpens Z) :=
    (isZeroOn_pushforwardDModule_iff g _).2 <| isZeroOn_extendByZero_of_disjoint M _ <|
      Set.disjoint_left.2 fun x hx hx' => hx (subset_closure (hmaps hx'))
  let A := (pushforwardDModule g).obj M
  let ι := sectionsSupportedInι A (coborderOpens hZ.isLocallyClosed)
  have hw : sectionsSupportedInOfLE A (exteriorOpens_le hZ.isLocallyClosed) ≫ ι ≫
      (pushforwardDModule g).map (restrictToClosed M hZ') = 0 :=
    hom_sectionsSupportedIn_eq_zero A hzero _
  refine ⟨cokernel.desc _ _ hw, ?_⟩
  refine (Category.assoc _ _ _).trans
    ((congrArg (toSectionsSupportedIn A _ ≫ ·) (cokernel.π_desc _ _ hw)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (rfl : toSectionsSupportedIn A _ ≫ ι = 𝟙 A)).trans (Category.id_comp _)

/-- Associativity behind the pairing of a Gysin image. -/
theorem gysin_pairing_assoc {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasExt C] [HasExt D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {O M MZ : C} {O' NZ Q : D} {c c' l i m q r₀ r₁ r : ℕ}
    (γ : Ext O' (F.obj O) c) (a : Ext O M l) (f : M ⟶ MZ) (ψ : Ext MZ O i)
    (τ : Ext (F.obj O) Q c') (f' : F.obj M ⟶ NZ) (θ : NZ ⟶ F.obj MZ) (hθ : f' ≫ θ = F.map f)
    (hm : c + l = m) (hq : i + c' = q) (hr₀ : l + i = r₀) (hr₁ : c + r₀ = r₁)
    (hr : r₁ + c' = r) (hmq : m + q = r) :
    (γ.comp (a.mapExactFunctor F) hm).comp ((Ext.mk₀ f').comp ((Ext.mk₀ θ).comp
        ((ψ.mapExactFunctor F).comp τ hq) (zero_add q)) (zero_add q)) hmq =
      (γ.comp ((a.comp ((Ext.mk₀ f).comp ψ (zero_add i)) hr₀).mapExactFunctor F) hr₁).comp
        τ hr := by
  subst hm hq hr₀ hr₁ hr
  rw [Ext.mk₀_comp_mk₀_assoc, hθ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc (Ext.mk₀ (F.map f)) (ψ.mapExactFunctor F) τ (zero_add i) rfl (by omega)]
  rw [Ext.comp_assoc γ (a.mapExactFunctor F) _ rfl rfl (by omega),
    Ext.comp_assoc γ _ τ rfl (Nat.add_assoc l i c') (by omega),
    Ext.comp_assoc (a.mapExactFunctor F) _ τ rfl rfl (by omega)]

section Duality

variable [IsAlgClosed k] [IsProper Y.hom]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

omit [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- On a smooth proper `Y` a class of `Ext^i(O_p, g_* O_n)` killed by all of
`Ext^j(g_* O_n, O_p)`, `i + j = 2p`, is zero. -/
theorem eq_zero_of_forall_comp_eq_zero [QuasiCompact X.hom] [QuasiSeparated X.hom] {n p i j : ℕ}
    (h : i + j = 2 * p)
    (z : Ext (structureModuleOfDim Y p)
      ((pushforwardDModule g).obj (structureModuleOfDim X n)) i)
    (hz : ∀ τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
      (structureModuleOfDim Y p) j, z.comp τ h = 0) : z = 0 := by
  let _ := fun Z : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  obtain ⟨Φ, hbij, hnat⟩ := hasNatDuality_structureModuleOfDim Y p
  obtain ⟨t, ht⟩ := bijective_ext_comp_of_natBijective (structureModuleOfDim Y p) (2 * p)
    ((holonomicComplexes Y).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
      (holonomicComplexes_shift_structureModuleOfDim Y p 0)) Φ hbij hnat
  have hhol : ∀ a : ℤ, holonomicComplexes Y (((singleFunctor _ 0).obj
      ((pushforwardDModule g).obj (structureModuleOfDim X n)))⟦a⟧) := fun a => by
    obtain ⟨e⟩ := nonempty_directImage_single_iso g
    have : Y.left.IsSeparated := ⟨by rw [← terminal.comp_from Y.hom]; infer_instance⟩
    exact (holonomicComplexes Y).le_shift a _ <| (holonomicComplexes Y).prop_of_iso
      (e.app (structureModuleOfDim X n)) (holonomicComplexes_directImage g _
        (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) n)))
  refine (ht _ hhol i j h).1 (LinearMap.ext fun τ => ?_)
  simp [LinearMap.comp_apply, yonedaMap_apply, hz τ]

variable {c : ℕ} {γ : Ext (structureModule Y)
  ((pushforwardDModule g).obj (structureModule X)) c} (hγ : IsFundamentalClass γ)

include hγ in
omit [IsAlgClosed k] [IsProper Y.hom] [IsClosedImmersion g.left] in
/-- The component of a fundamental class composes injectively on top classes of its part. -/
theorem eq_zero_of_gysinClassPart_comp_eq_zero {n : ℕ}
    (w : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n))
    (hw : (gysinClassPart γ (n + c) n).comp (w.mapExactFunctor (pushforwardDModule g)) rfl = 0) :
    w = 0 := zeta% clean% by
  let O := structureModuleOfDim X n
  let x₀ : (pointPushforward X (n : ℤ)).obj O := fun n' m =>
    if h : n' = n then
      ((Ext.mk₀ (sectionsSupportedInOfLE (structureModule X)
        (by subst h; exact le_rfl))).comp w (zero_add _)).comp
          (Ext.mk₀ (𝟙 O)) (show 2 * n + 0 = m.1 by have := m.2; omega)
    else 0
  have hx₀ : ∀ l : { l : ℕ // (l : ℤ) = (n : ℤ) + n }, ∀ h : l.1 = 2 * n, x₀ n l = h ▸ w := by
    rintro ⟨l, hl⟩ h
    dsimp only at h
    subst h
    have hid : sectionsSupportedInOfLE (structureModule X) (le_refl (dimensionLocus X n)) =
      𝟙 O := rfl
    simp [x₀, hid, O]
  suffices hx : x₀ = 0 by
    have := hx₀ ⟨2 * n, by push_cast; omega⟩ rfl
    rw [hx] at this
    exact this.symm
  refine (hγ (n : ℤ) O).1 (Eq.trans ?_ (map_zero _).symm)
  refine funext fun p => funext fun m => ?_
  by_cases hp : c ≤ p
  · obtain ⟨n', rfl⟩ : ∃ n', p = n' + c := ⟨p - c, by omega⟩
    obtain ⟨m, hm⟩ := m
    obtain ⟨l, rfl⟩ : ∃ l, m = c + l := ⟨m - c, by push_cast at hm; omega⟩
    refine (gysinMap_apply_part g γ x₀ n' ⟨c + l, hm⟩ ⟨l, by push_cast at hm; omega⟩ rfl).trans ?_
    by_cases hn : n' = n
    · subst hn
      obtain rfl : l = 2 * n' := by push_cast at hm; omega
      rw [hx₀ ⟨2 * n', _⟩ rfl]
      exact hw
    · have h0 : x₀ n' ⟨l, by push_cast at hm; omega⟩ = 0 := dif_neg hn
      simp only [h0, Ext.mapExactFunctor_zero, Ext.comp_zero]
      rfl
  · change gysinPart γ (n : ℤ) p O x₀ m = 0
    simp only [gysinPart, dif_neg hp]
    rfl

end Duality

variable [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

/-- **The Gysin map of a fundamental class and restriction to closed subsets**: a class whose
image restricts to zero on `Z` restricts to zero on every `Z'` with `g Z' ⊆ Z`. -/
theorem deRhamRestriction_eq_zero_of_gysinMap {c : ℕ}
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {Z' : Set X.left} {Z : Set Y.left} (hZ' : IsClosed Z') (hZ : IsClosed Z)
    (hmaps : Set.MapsTo g.left Z' Z) {e : ℤ} (x : (pointPushforward X e).obj M)
    (hx : ((deRhamRestriction Y hZ e).app ((pushforwardDModule g).obj M)).hom
      (((gysinMap γ e).app M).hom x) = 0) :
    ((deRhamRestriction X hZ' e).app M).hom x = 0 := zeta% clean% by
  obtain ⟨θ, hθ⟩ := exists_restrictToClosed_pushforward g M hZ' hZ hmaps
  refine funext fun n => Subtype.ext (ofExt_eq_zero_of_forall hZ' (x n) fun l i hli ψ => ?_)
  refine eq_zero_of_gysinClassPart_comp_eq_zero g hγ _ ?_
  refine eq_zero_of_forall_comp_eq_zero g (j := c) (by omega) _ fun τ => ?_
  have hl := l.2
  have h := comp_eq_zero_of_ofExt_eq_zero (k := k) hZ
    (((gysinMap γ e).app M).hom x (n + c)) (congrArg Subtype.val (congrFun hx (n + c)))
    ⟨c + l.1, by push_cast; omega⟩ (i + c) (by dsimp only; omega)
    ((Ext.mk₀ θ).comp ((ψ.mapExactFunctor (pushforwardDModule g)).comp τ rfl) (zero_add _))
  rw [gysinMap_apply_part g γ x n _ l rfl] at h
  exact (gysin_pairing_assoc (pushforwardDModule g) (gysinClassPart γ (n + c) n) (x n l)
    (restrictToClosed M hZ') ψ τ (restrictToClosed _ hZ) θ hθ rfl rfl _ _ _ _).symm.trans h

section Weights

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

omit [CharZero k] in
/-- The part of level `n` of the closure of `S_l` lies in that of level `n + 1`. -/
theorem mapsTo_semiInfiniteClosure_ambientInclusion (n : ℕ) (l : X →+ ℤ) :
    Set.MapsTo (ρ.ambientInclusion n k).left (ρ.semiInfiniteClosure P n l)
      (ρ.semiInfiniteClosure P (n + 1) l) := by
  refine Set.MapsTo.closure ?_ (ρ.ambientInclusion n k).left.continuous
  rintro _ ⟨y, ⟨hy, hs⟩, rfl⟩
  exact ⟨y, ⟨MatrixRealisation.IsBounded.mono hy (by omega), hs⟩,
    (ρ.ambientInclusion_loopClosedPoint n hy).symm⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

/-- **The Gysin maps of fundamental classes reflect the subspaces of weight `l`** where `F_l` maps
onto the cohomology of the closure of its orbit. -/
theorem mem_closureWeights_of_gysinMap {n c : ℕ}
    {γ : Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) c}
    (hγ : IsFundamentalClass γ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (hs : Function.Surjective ((ρ.weightFunctorToClosure P n l).app M).hom)
    {x : (pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj M}
    (hx : ((gysinMap γ (l P.twoRho)).app M).hom x ∈ ρ.closureWeights P (n + 1) l
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj M)) :
    x ∈ ρ.closureWeights P n l M := by
  rw [ρ.closureWeights_eq_of_surjective P n l M hs]
  replace hx := hx.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  have := ρ.isClosedImmersion_ambientInclusion n k
  exact fun m hne he => deRhamRestriction_eq_zero_of_gysinMap (ρ.ambientInclusion n k) hγ M
    (ρ.isClosed_semiInfiniteClosure P n m) (ρ.isClosed_semiInfiniteClosure P (n + 1) m)
    (mapsTo_semiInfiniteClosure_ambientInclusion ρ P n m) x (hx m hne he)

omit [CharZero k] [IsAlgClosed k] in
/-- The second of three clauses on the weights, the third being a splitting. -/
private theorem surjective_of_clauses {C : Type*} [Category C] {W : Type*} [AddCommGroup W] (x : W)
    {F : ℤ → C ⥤ ModuleCat.{u} k} {G : (W →+ ℤ) → C ⥤ ModuleCat.{u} k} {A : C} {T : Type*}
    [TopologicalSpace T] {D : ∀ {Z : Set T}, IsLocallyClosed Z → ℤ → C ⥤ ModuleCat.{u} k}
    (res : ∀ {Z : Set T} (hZ : IsClosed Z) (e : ℤ), F e ⟶ D hZ.isLocallyClosed e)
    {Z : (W →+ ℤ) → Set T} (hZ : ∀ l, IsClosed (Z l))
    (c : ∀ l, G l ⟶ D (hZ l).isLocallyClosed (l x))
    {Q : Prop} (h : Q ∧ (∀ l : W →+ ℤ, Function.Bijective ((c l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, (F e).obj A ≃ₗ[k] ⨁ l : {l : W →+ ℤ // l x = e}, (G l.1).obj A,
        ∀ (l : W →+ ℤ) (a : (F (l x)).obj A),
          ((c l).app A).hom (f (l x) a ⟨l, rfl⟩) = ((res (hZ l) (l x)).app A).hom a)
    (l : W →+ ℤ) : Function.Surjective ((c l).app A).hom :=
  (h.2.1 l).2

/-- **The Gysin maps of fundamental classes carry the weight `l` onto the weight `l`.** -/
theorem map_closureWeightsTotal_totalGysinMap [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {n c : ℕ}
    {γ : Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) c}
    (hγ : IsFundamentalClass γ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsSatakeModule P n M)
    (hFM : ρ.IsSatakeModule P (n + 1) ((pushforwardDModule (ρ.ambientInclusion n k)).obj M))
    (l : X →+ ℤ) :
    (ρ.closureWeightsTotal P n l M).map ((totalGysinMap γ).app M).hom =
      ρ.closureWeightsTotal P (n + 1) l ((pushforwardDModule (ρ.ambientInclusion n k)).obj M) := by
  let G := ((totalGysinMap γ).app M).hom
  have hG' : Function.Bijective G := by
    exact (DFinsupp.mapRange.linearEquiv fun i =>
      LinearEquiv.ofBijective ((gysinMap γ i).app M).hom (hγ i M)).bijective
  have hle : ∀ l, (ρ.closureWeightsTotal P (n + 1) l
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj M)).comap G ≤
        ρ.closureWeightsTotal P n l M := by
    intro l x hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨x', rfl⟩ := (hγ (l P.twoRho) M).2 y
    exact ⟨x', mem_closureWeights_of_gysinMap ρ P hγ l M
      (surjective_of_clauses P.twoRho (deRhamRestriction (ρ.latticeAmbient n k))
        (ρ.isClosed_semiInfiniteClosure P n) (ρ.weightFunctorToClosure P n)
        (weightClauses hG ρ P n hM) l) hy,
      hG'.1 ((DirectSum.lmap_lof (fun e => ((gysinMap γ e).app M).hom) _ x').trans hxy)⟩
  have hsurj := hG'.2
  have htop : ⨆ l, (ρ.closureWeightsTotal P (n + 1) l
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj M)).comap G = ⊤ := by
    refine Submodule.map_injective_of_injective hG'.1 ?_
    rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
    simp only [Submodule.map_comap_eq_of_surjective hsurj]
    classical
    exact (isInternal_closureWeightsTotal ρ P hG hFM).submodule_iSup_eq_top
  classical
  refine (congrArg (Submodule.map G) (congrFun (eq_of_le_of_iSupIndep hle htop
    (isInternal_closureWeightsTotal ρ P hG hM).submodule_iSupIndep) l)).symm.trans ?_
  exact Submodule.map_comap_eq_of_surjective hsurj _

/-- For fundamental classes the transitions of cohomology carry weights onto weights. -/
theorem map_closureWeightsTotal_levelTransition [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {d : ℕ → ℕ}
    {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) (d n)}
    {n : ℕ} (hγ : IsFundamentalClass (γ n))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsSatakeModule P n M)
    (hFM : ρ.IsSatakeModule P (n + 1) ((pushforwardDModule (ρ.ambientInclusion n k)).obj M))
    (l : X →+ ℤ) :
    (ρ.closureWeightsTotal P n l M).map ((ρ.levelTransition γ n).app M).hom =
      ρ.closureWeightsTotal P (n + 1) l ((pushforwardDModule (ρ.ambientInclusion n k)).obj M) := by
  rw [ρ.levelTransition_eq γ hγ]
  exact map_closureWeightsTotal_totalGysinMap ρ P hG hγ hM hFM l

end Weights

end SatakePackage.LanglandsSatake

end
