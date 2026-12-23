import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.ImageInjective

/-!
# The trace of a closed immersion on all modules

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with a fundamental class `γ` of
degree `d`. There is a class of `O_(n+d)` over the image of `O_n` through which the extensions by
`O_(n+d)` of the image of every module, quasi-coherent or not, come from exactly one extension of
the module by `O_n`; the functionals of Poincaré duality on `X` and `Y` correspond under it.

## Main results

* `SatakeTheory.LevelTransfer.exists_levelTrace`
-/

noncomputable section

universe t w w' w₀ u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory Pretriangulated

namespace SatakeTheory.LevelTransfer

section Shift

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]

/-- If composition with a map is bijective on the maps out of a shift, so is composition with its
shifts. -/
theorem bijective_comp_shift {A N P : D} (e : A ⟶ N) (m : ℤ)
    (h : Function.Bijective fun f : P⟦-m⟧ ⟶ A => f ≫ e) :
    Function.Bijective fun f : P ⟶ A⟦m⟧ => f ≫ e⟦m⟧' := by
  let adj := (shiftEquiv' D (-m) m (by omega)).toAdjunction
  refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_))
    (((adj.homEquiv P N).bijective.comp h).comp (adj.homEquiv P A).symm.bijective)
  refine Eq.symm ((adj.homEquiv_naturality_right _ _).trans ?_)
  exact congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)

/-- Let `τ : G O ⟶ N` be bijective on the maps out of the images of the objects in `P`, to which
`O` belongs, and let `κ : G D₀ ⟶ N` with `D₀` in `P` be so on the maps out of all images. Then `τ`
is so too, also after shifts. -/
theorem bijective_map_comp_shift (G : C ⥤ D) [G.CommShift ℤ] (P : ObjectProperty C)
    {O D₀ : C} {N : D} (τ : G.obj O ⟶ N) (κ : G.obj D₀ ⟶ N) (hO : P O) (hD₀ : P D₀)
    (hτ : ∀ K, P K → Function.Bijective fun v : K ⟶ O => G.map v ≫ τ)
    (hG : ∀ K, Function.Bijective (G.map : (K ⟶ D₀) → _))
    (hG' : ∀ (K : C) (m : ℤ), Function.Bijective (G.map : (K ⟶ D₀⟦m⟧) → _))
    (hκ : ∀ (K : C) (m : ℤ), Function.Bijective fun w : (G.obj K)⟦m⟧ ⟶ G.obj D₀ => w ≫ κ)
    (hκ₀ : ∀ K, Function.Bijective fun w : G.obj K ⟶ G.obj D₀ => w ≫ κ) (K : C) (m : ℤ) :
    Function.Bijective fun z : ShiftedHom K O m => z.map G ≫ τ⟦m⟧' := by
  have hκ' : ∀ K, Function.Bijective fun v : K ⟶ D₀ => G.map v ≫ κ :=
    fun K => (hκ₀ K).comp (hG K)
  obtain ⟨u, rfl⟩ := (hκ' O).2 τ
  have hu : ∀ K, P K → Function.Bijective fun v : K ⟶ O => v ≫ u := fun K hK => by
    refine ((hκ' K).of_comp_iff' _).1 ?_
    convert hτ K hK using 2 with v
    simp
  obtain ⟨v, hv⟩ := (hu D₀ hD₀).2 (𝟙 _)
  have : IsIso u := ⟨v, (hu O hO).1 (by simp [show v ≫ u = 𝟙 _ from hv]), hv⟩
  have h := (((bijective_comp_shift κ m (hκ K (-m))).comp
    ((G.commShiftIso m).app D₀).homToEquiv.bijective).comp (hG' K m)).comp
      (((shiftFunctor C m).mapIso (asIso u)).homToEquiv (Z := K)).bijective
  refine Eq.mpr (congrArg Function.Bijective (funext fun z => ?_)) h
  simp [ShiftedHom.map]

end Shift

section Pairing

variable {k : Type t} [Field k]

/-- A map corresponding under two perfect pairings to a bijective one is bijective. -/
theorem bijective_of_pairings {A A' B B' : Type*} [AddCommGroup B] [Module k B]
    [AddCommGroup B'] [Module k B'] {P : A → Module.Dual k B} {P' : A' → Module.Dual k B'}
    {s : A → A'} {ψ : B →ₗ[k] B'} (hP : Function.Bijective P) (hP' : Function.Bijective P')
    (hs : Function.Bijective s) (h : ∀ a b, P' (s a) (ψ b) = P a b) : Function.Bijective ψ := by
  refine LinearMap.dualMap_bijective_iff.1 ((Function.Bijective.of_comp_iff _ (hP'.comp hs)).1 ?_)
  convert hP using 1
  exact funext fun a => LinearMap.ext (h a)

variable {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{w} C]
  [HasDerivedCategory.{w'} C] {O : C} {N : ℕ}

/-- The value of a functional on the top extensions of `O` on composites through a complex. -/
def pairing (t : Module.Dual k (Ext O O N)) (K : DerivedCategory C) {i j : ℤ} (h : j + i = N)
    (y : ShiftedHom ((singleFunctor C 0).obj O) K i) :
    Module.Dual k (ShiftedHom K ((singleFunctor C 0).obj O) j) :=
  t ∘ₗ (Ext.homLinearEquiv (R := k)).symm.toLinearMap ∘ₗ
    { toFun := fun z => y.comp z h
      map_add' := fun _ _ => ShiftedHom.comp_add _ _ _ _
      map_smul' := fun _ _ => ShiftedHom.comp_smul _ _ _ _ }

/-- A functional perfect on the maps through the shifts of a complex pairs perfectly the shifted
maps through it. -/
theorem bijective_pairing {t : Module.Dual k (ShiftedHom ((singleFunctor C 0).obj O)
      ((singleFunctor C 0).obj O) (N : ℤ))} {K : DerivedCategory C} {i j : ℤ} (h : j + i = N)
    (ht : Function.Bijective fun x : (singleFunctor C 0).obj O ⟶ K⟦i⟧ =>
      t.comp (Linear.leftComp k (((singleFunctor C 0).obj O)⟦(N : ℤ)⟧) x)) :
    Function.Bijective
      (pairing (t ∘ₗ (Ext.homLinearEquiv (R := k) (X := O) (Y := O)).toLinearMap) K h) := by
  let S := (singleFunctor C 0).obj O
  let ε := (shiftFunctorAdd' (DerivedCategory C) j i N h).app S
  let E : ShiftedHom K S j ≃ₗ[k] (K⟦i⟧ ⟶ S⟦(N : ℤ)⟧) := LinearEquiv.ofBijective
    { toFun := fun z => z⟦i⟧' ≫ ε.inv
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
    (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C) i)).homEquiv).trans
      ε.symm.homToEquiv).bijective
  convert (LinearEquiv.dualMap E).bijective.comp ht using 1
  refine funext fun y => LinearMap.ext fun z => ?_
  exact congrArg t (LinearEquiv.apply_symm_apply (Ext.homLinearEquiv (R := k) (X := O) (Y := O)) _)

/-- A functional pairing perfectly the maps through a module pairs perfectly its extensions. -/
theorem bijective_yonedaMap {t : Module.Dual k (Ext O O N)} {M : C} {p q : ℕ} (h : p + q = N)
    (ht : Function.Bijective (pairing t ((singleFunctor C 0).obj M)
      (show (q : ℤ) + p = N by omega))) :
    Function.Bijective ((yonedaMap k O N M p q h).compr₂ t) := by
  convert ((Ext.homLinearEquiv (R := k) (X := M) (Y := O) (n := q)).dualMap.bijective.comp
    ht).comp (Ext.homLinearEquiv (R := k) (X := O) (Y := M) (n := p)).bijective using 1
  refine funext fun x => LinearMap.ext fun y => congrArg t ?_
  exact (Ext.homLinearEquiv (R := k)).injective ((Ext.comp_hom x y h).trans
    (LinearEquiv.apply_symm_apply (Ext.homLinearEquiv (R := k) (X := O) (Y := O)) _).symm)

/-- Functionals corresponding under a class into the image of `O` and one out of it give the same
values on composites through a complex and through its image. -/
theorem pairing_map {D : Type*} [Category D] [Abelian D] [Linear k D] [HasExt.{w} D]
    [HasDerivedCategory.{w₀} D] (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {O' : D} {N' d : ℕ} {g : Ext O' (F.obj O) d}
    {τ : Ext (F.obj O) O' d} (hN : d + N + d = N') {t : Module.Dual k (Ext O O N)}
    {t' : Module.Dual k (Ext O' O' N')}
    (hτ : ∀ c, t' (CupTransfer.pushTop (k := k) F g τ hN c) = t c) {K : DerivedCategory C}
    {i j i' r : ℤ} (h : j + i = N) (hi : i + d = i') (hj : (d : ℤ) + j = r) (h' : r + i' = N')
    (y : ShiftedHom ((singleFunctor C 0).obj O) K i)
    (z : ShiftedHom K ((singleFunctor C 0).obj O) j) :
    pairing t' (F.mapDerivedCategory.obj K) h'
        ((CupTransfer.overImage F g).comp (y.map F.mapDerivedCategory) hi)
        ((z.map F.mapDerivedCategory).comp (CupTransfer.fromImage F τ) hj) =
      pairing t K h y z := by
  obtain ⟨c, hc⟩ := (Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := N)).surjective
    (y.comp z h)
  have hc' : c.hom.map F.mapDerivedCategory =
      (y.map F.mapDerivedCategory).comp (z.map F.mapDerivedCategory) h := by
    rw [← ShiftedHom.map_comp]
    exact congrArg (fun y => ShiftedHom.map y F.mapDerivedCategory) hc
  refine Eq.trans (congrArg t' ((LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_
    (CupTransfer.hom_comp_mapExactFunctor_comp F rfl hN g c τ).symm)))
    ((hτ c).trans (congrArg t ((LinearEquiv.symm_apply_eq _).2 hc.symm)).symm)
  rw [hc', ShiftedHom.comp_assoc _ _ _ _ hj (by omega), ← ShiftedHom.comp_assoc _ _ _ hi _
    (by omega)]
  rfl

/-- The image of an extension followed by a class out of an image, as a shifted map. -/
theorem hom_mapExactFunctor_comp {D : Type*} [Category D] [Abelian D] [HasExt.{w} D]
    [HasDerivedCategory.{w₀} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {O' : D} {d i r : ℕ} (h : i + d = r) {M : C} (y : Ext M O i)
    (τ : Ext (F.obj O) O' d) :
    ((y.mapExactFunctor F).comp τ h).hom = (F.mapDerivedCategorySingleFunctor 0).inv.app M ≫
      (y.hom.map F.mapDerivedCategory).comp (CupTransfer.fromImage F τ)
        (show (d : ℤ) + i = r by omega) := by
  rw [Ext.comp_hom, Ext.mapExactFunctor_hom]
  simp [ShiftedHom.comp, CupTransfer.fromImage]

end Pairing

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- Poincaré duality on the part of dimension `n`, for holonomic complexes. -/
theorem exists_perfect (V : Over (Spec (CommRingCat.of k))) [Smooth V.hom] [IsProper V.hom]
    (n : ℕ) :
    ∃ t : Module.Dual k (Ext (structureModuleOfDim V n) (structureModuleOfDim V n) (2 * n)),
      ∀ K, holonomicComplexes V K → ∀ i j (h : j + i = ((2 * n : ℕ) : ℤ)),
        Function.Bijective (pairing t K h) := by
  obtain ⟨Φ, hΦ, hnat⟩ := LanglandsSatake.hasNatDuality_structureModuleOfDim V n
  obtain ⟨t, ht⟩ := exists_trace_of_natBijective
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)) Φ hΦ hnat
  exact ⟨_, fun K hK i j h => bijective_pairing h (ht _ ((holonomicComplexes V).le_shift i _ hK))⟩

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom]
  [IsProper Y.hom] {g : X ⟶ Y} [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {d : ℕ} {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
  (hγ : IsFundamentalClass γ) {n : ℕ}
  {t : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n))}
  {t' : Module.Dual k
    (Ext (structureModuleOfDim Y (n + d)) (structureModuleOfDim Y (n + d)) (2 * (n + d)))}
  {τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n)) (structureModuleOfDim Y (n + d))
    d}

include hγ in
/-- The class under which the functionals correspond gives a bijection on holonomic complexes. -/
theorem bijective_map_comp_of_holonomic
    (ht : ∀ K, holonomicComplexes X K → ∀ i j (h : j + i = ((2 * n : ℕ) : ℤ)),
      Function.Bijective (pairing t K h))
    (ht' : ∀ K, holonomicComplexes Y K → ∀ i j (h : j + i = ((2 * (n + d) : ℕ) : ℤ)),
      Function.Bijective (pairing t' K h))
    (hτ : ∀ c, t' (CupTransfer.pushTop (k := k) (pushforwardDModule g)
      (gysinClassPart γ (n + d) n) τ (show d + 2 * n + d = 2 * (n + d) by omega) c) = t c)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) {j r : ℤ} (h : (d : ℤ) + j = r) :
    Function.Bijective fun z : ShiftedHom K
        ((singleFunctor _ 0).obj (structureModuleOfDim X n)) j =>
      (z.map (pushforwardDModule g).mapDerivedCategory).comp
        (CupTransfer.fromImage (pushforwardDModule g) τ) h := by
  let G := (pushforwardDModule g).mapDerivedCategory
  let ψ : ShiftedHom K ((singleFunctor _ 0).obj (structureModuleOfDim X n)) j →ₗ[k]
      ShiftedHom (G.obj K) ((singleFunctor _ 0).obj (structureModuleOfDim Y (n + d))) r :=
    { toFun := fun z => (z.map G).comp (CupTransfer.fromImage (pushforwardDModule g) τ) h
      map_add' := fun z z' => by simp [G]
      map_smul' := fun c z => by simp [G] }
  have hGK : holonomicComplexes Y (G.obj K) := boundedHomologyIn_mapDerivedCategory
    (pushforwardDModule g) (fun M hM => CupTransfer.isHolonomic_image g hM) hK
  have h₁ : j + (((2 * n : ℕ) : ℤ) - j) = ((2 * n : ℕ) : ℤ) := by omega
  have h₂ : r + (((2 * n : ℕ) : ℤ) - j + d) = ((2 * (n + d) : ℕ) : ℤ) := by omega
  refine bijective_of_pairings (ψ := ψ) (ht K hK _ _ h₁) (ht' _ hGK _ _ h₂)
    (CupTransfer.bijective_gysinShifted hγ n hK rfl) fun y z => ?_
  exact pairing_map (pushforwardDModule g) _ hτ h₁ rfl h h₂ y z

include hγ in
/-- **The class gives a bijection on all complexes.** -/
theorem bijective_map_comp
    (ht : ∀ K, holonomicComplexes X K → ∀ i j (h : j + i = ((2 * n : ℕ) : ℤ)),
      Function.Bijective (pairing t K h))
    (ht' : ∀ K, holonomicComplexes Y K → ∀ i j (h : j + i = ((2 * (n + d) : ℕ) : ℤ)),
      Function.Bijective (pairing t' K h))
    (hτ : ∀ c, t' (CupTransfer.pushTop (k := k) (pushforwardDModule g)
      (gysinClassPart γ (n + d) n) τ (show d + 2 * n + d = 2 * (n + d) by omega) c) = t c)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) {j r : ℤ}
    (h : (d : ℤ) + j = r) :
    Function.Bijective fun z : ShiftedHom K
        ((singleFunctor _ 0).obj (structureModuleOfDim X n)) j =>
      (z.map (pushforwardDModule g).mapDerivedCategory).comp
        (CupTransfer.fromImage (pushforwardDModule g) τ) h := by
  let G := (pushforwardDModule g).mapDerivedCategory
  let S' := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0).obj
    (structureModuleOfDim Y (n + d))
  have hrange : IsClosed (Set.range g.left) := g.left.isClosedEmbedding.isClosed_range
  have hG : ∀ K, CupTransfer.supportedOn (Set.range g.left) (G.obj K) := fun K =>
    (CupTransfer.supportedOn_image_iff hrange K).2 fun i x hx => absurd ⟨x, rfl⟩ hx
  obtain ⟨C, c, hC, hCs, hc, -⟩ := CupTransfer.exists_supportedPart hrange
    ((holonomicComplexes Y).le_shift (d : ℤ) _
      (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := Y) (n + d))))
  obtain ⟨D, hD, ⟨φ⟩⟩ := CupTransfer.exists_iso_image (g := g) hC hCs
  have hκ : ∀ P, CupTransfer.supportedOn (Set.range g.left) P →
      Function.Bijective fun w : P ⟶ G.obj D => w ≫ φ.hom ≫ c := fun P hP => by
    refine Eq.mpr (congrArg Function.Bijective (funext fun w => ?_))
      ((hc P hP).comp (φ.homToEquiv (Z := P)).bijective)
    simp
  have key := bijective_map_comp_shift G (holonomicComplexes X)
    (CupTransfer.fromImage (pushforwardDModule g) τ) (φ.hom ≫ c)
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)) hD (fun K hK => ?_)
    (fun K => CupTransfer.bijective_mapDerivedCategory_pushforward K D hD.1)
    (fun K m => CupTransfer.bijective_mapDerivedCategory_pushforward K _
      ((holonomicComplexes X).le_shift m _ hD).1)
    (fun K m => hκ _ (CupTransfer.supportedOn_shift hrange (hG K) m)) (fun K => hκ _ (hG K)) K j
  · refine Eq.mpr (congrArg Function.Bijective (funext fun z => Category.assoc _ _ _ |>.symm))
      ((((shiftFunctorAdd' _ (d : ℤ) j r h).app S').symm.homToEquiv (Z := G.obj K)).bijective.comp
        key)
  · refine Eq.mpr (congrArg Function.Bijective (funext fun v => ?_))
      ((bijective_map_comp_of_holonomic hγ ht ht' hτ hK (add_zero (d : ℤ))).comp
        (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective)
    simp only [Function.comp_apply, ShiftedHom.homEquiv_apply, ShiftedHom.map_mk₀,
      ShiftedHom.mk₀_comp]
    rfl

omit [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
include hγ in
variable (n) in
set_option maxHeartbeats 1000000 in
/-- **The trace.** A class of `O_(n+d)` over the image of `O_n` through which the extensions of the
image of every module by `O_(n+d)` come from exactly one extension by `O_n`, and functionals
making the endomorphisms of `O_n` and of `O_(n+d)` dual to the top extensions that correspond
under it. -/
theorem exists_levelTrace :
    ∃ (t : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n)))
      (t' : Module.Dual k (Ext (structureModuleOfDim Y (n + d)) (structureModuleOfDim Y (n + d))
        (2 * (n + d))))
      (τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
        (structureModuleOfDim Y (n + d)) d),
      Function.Bijective ((yonedaMap k (structureModuleOfDim X n) (2 * n)
        (structureModuleOfDim X n) (2 * n) 0 (add_zero _)).compr₂ t) ∧
      Function.Bijective ((yonedaMap k (structureModuleOfDim Y (n + d)) (2 * (n + d))
        (structureModuleOfDim Y (n + d)) (2 * (n + d)) 0 (add_zero _)).compr₂ t') ∧
      (∀ c, t' (CupTransfer.pushTop (k := k) (pushforwardDModule g)
        (gysinClassPart γ (n + d) n) τ (show d + 2 * n + d = 2 * (n + d) by omega) c) = t c) ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
        (∀ i, Function.Bijective fun y : Ext M (structureModuleOfDim X n) i =>
          (y.mapExactFunctor (pushforwardDModule g)).comp τ (rfl : i + d = i + d)) ∧
        ∀ q < d, Subsingleton
          (Ext ((pushforwardDModule g).obj M) (structureModuleOfDim Y (n + d)) q) := by
  let _ := fun Z : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  obtain ⟨t, ht⟩ := exists_perfect X n
  obtain ⟨t', ht'⟩ := exists_perfect Y (n + d)
  have hO := isHolonomicDModule_structureModuleOfDim (X := X) n
  have := (CupTransfer.exists_isPerfect X n).choose_spec.finite
  obtain ⟨τ, hτ⟩ := CupTransfer.exists_trace (pushforwardDModule g) (gysinClassPart γ (n + d) n) t
    t' (show d + 2 * n + d = 2 * (n + d) by omega)
    (LanglandsSatake.bijective_parts_of_isFundamentalClass g hγ n _ rfl)
    (bijective_yonedaMap _ (ht' _ (holonomicComplexes_single (CupTransfer.isHolonomic_image g hO))
      _ _ _))
  have key := fun (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {j r : ℤ}
    (h : (d : ℤ) + j = r) => bijective_map_comp hγ ht ht' hτ ((singleFunctor _ 0).obj M) h
  refine ⟨t, t', τ, bijective_yonedaMap _ (ht _ (holonomicComplexes_single hO) _ _ _),
    bijective_yonedaMap _ (ht' _ (holonomicComplexes_single
      (isHolonomicDModule_structureModuleOfDim (n + d))) _ _ _), hτ, fun M => ⟨fun i => ?_,
        fun q hq => ?_⟩⟩
  · have h := (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M).homFromEquiv
      (Z := ((singleFunctor _ 0).obj (structureModuleOfDim Y (n + d)))⟦((i + d : ℕ) : ℤ)⟧)
        |>.bijective.comp ((key M (show (d : ℤ) + i = (i + d : ℕ) by omega)).comp
          (Ext.homEquiv (X := M) (Y := structureModuleOfDim X n) (n := i)).bijective)
    refine (Ext.homEquiv.bijective.of_comp_iff' _).1
      (Eq.mpr (congrArg Function.Bijective (funext fun y => ?_)) h)
    exact hom_mapExactFunctor_comp (pushforwardDModule g) rfl y τ
  · have := LanglandsStatement.subsingleton_hom_shift_of_neg M (structureModuleOfDim X n)
      (show (q : ℤ) - d < 0 by omega)
    exact @Equiv.subsingleton _ _ (Ext.homEquiv.trans
      (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M).symm.homFromEquiv)
      (key M (show (d : ℤ) + (q - d) = q by omega)).2.subsingleton

end SatakeTheory.LevelTransfer

end
