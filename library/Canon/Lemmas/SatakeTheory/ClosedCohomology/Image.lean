import Canon.Lemmas.SatakeTheory.ClosedCohomology.Restriction
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.ImageInjective

/-!
# The cohomology of a closed subset does not depend on the ambient variety

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties of one codimension and `Z` a closed
subset of `X`. Restriction identifies the cohomology ring of `g(Z)` with that of `Z`.

## Main results

* `SatakeTheory.exists_iso_constantComplex_image`: the constant sheaves.
* `SatakeTheory.exists_equiv_image`: the cohomology rings.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

variable {C D : Type*} [Category C] [HasShift C ℤ] [Category D] [HasShift D ℤ] (F : C ⥤ D)
  [F.CommShift ℤ] {K' : D} {K : C} {d : ℤ} {r : ShiftedHom K' (F.obj K) d}

/-- Maps that a functor exchanges have products that it exchanges. -/
theorem comp_comp_eq_of_exchange {p q c : ℤ} {x : ShiftedHom K' K' p} {x' : ShiftedHom K' K' q}
    {y : ShiftedHom K K p} {y' : ShiftedHom K K q} (h : x.comp r rfl = r.comp (y.map F) (add_comm _ _))
    (h' : x'.comp r rfl = r.comp (y'.map F) (add_comm _ _)) (hc : q + p = c) :
    (x.comp x' hc).comp r rfl = r.comp ((y.comp y' hc).map F) (add_comm _ _) := by
  rw [ShiftedHom.map_comp, ShiftedHom.comp_assoc x x' r hc rfl (by omega), h',
    ← ShiftedHom.comp_assoc x r (y'.map F) rfl (add_comm _ _) (by omega), h,
    ShiftedHom.comp_assoc r (y.map F) (y'.map F) (add_comm _ _) hc (by omega)]

/-- Maps to an image factor through the image of a shift when composition with a map to a shifted
image is bijective. -/
theorem existsUnique_toImageShift_comp {S : D} {c : ShiftedHom S (F.obj K) d} {M : C} {N : D}
    (hK : Function.Bijective (F.map : (K⟦d⟧ ⟶ M⟦(0 : ℤ)⟧) → _))
    (h : Function.Bijective fun y : ShiftedHom K M (-d) => c.comp (y.map F) (neg_add_cancel d))
    (φ : F.obj M ≅ N) (f : S ⟶ N) :
    ∃! w : F.obj (K⟦d⟧) ⟶ N, CupTransfer.toImageShift F c ≫ w = f := by
  rw [CupTransfer.bijective_comp_map_iff F c _ hK] at h
  let ψ := F.mapIso ((shiftFunctorZero _ ℤ).app M) ≪≫ φ
  obtain ⟨w, hw, hu⟩ := h.existsUnique (f ≫ ψ.inv)
  refine ⟨w ≫ ψ.hom, ?_, fun w' hw' => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.hom) hw).trans (by simp))
  · rw [← hu (w' ≫ ψ.inv) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.inv) hw')),
      Category.assoc, ψ.inv_hom_id, Category.comp_id]

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
  [F.Additive] [F.Linear k]

variable (r) in
/-- An isomorphism with an image under a fully faithful functor identifies the endomorphisms of all
degrees. -/
theorem exists_exchangeEquiv [IsIso r]
    (hF : ∀ a : ℤ, Function.Bijective (F.map : (K ⟶ K⟦a⟧) → _)) (a : ℤ) :
    ∃ e : ShiftedHom K' K' a ≃ₗ[k] ShiftedHom K K a, ∀ x y,
      x.comp r rfl = r.comp (y.map F) (add_comm a d) ↔ e x = y := by
  let A : ShiftedHom K' K' a →ₗ[k] ShiftedHom K' (F.obj K) (d + a) :=
    { toFun := fun x => x.comp r rfl
      map_add' := fun x x' => ShiftedHom.add_comp _ _ _ _
      map_smul' := fun c x => ShiftedHom.smul_comp _ _ _ _ }
  let B : ShiftedHom K K a →ₗ[k] ShiftedHom K' (F.obj K) (d + a) :=
    { toFun := fun y => r.comp (y.map F) (add_comm a d)
      map_add' := fun y y' => by rw [ShiftedHom.map_add, ShiftedHom.comp_add]
      map_smul' := fun c y => by
        rw [ShiftedHom.map_smul, ShiftedHom.comp_smul]
        rfl }
  have hA : Function.Bijective A := by
    let i := asIso (r⟦a⟧' ≫ (shiftFunctorAdd' D d a _ rfl).inv.app (F.obj K))
    exact (Iso.homToEquiv i (Z := K')).bijective
  have hB : Function.Bijective B := by
    let i := (shiftFunctorAdd' D a d _ (add_comm a d)).symm.app (F.obj K)
    have h₁ : Function.Bijective fun y : ShiftedHom K K a => y.map F :=
      (Iso.homToEquiv ((F.commShiftIso a).app K) (Z := F.obj K)).bijective.comp (hF a)
    have h₂ : Function.Bijective fun z : ShiftedHom (F.obj K) (F.obj K) a => r ≫ z⟦d⟧' ≫ i.hom :=
      (Iso.homFromEquiv (asIso r).symm).bijective.comp ((Iso.homToEquiv i).bijective.comp
        (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D d)).homEquiv.bijective)
    exact h₂.comp h₁
  refine ⟨(LinearEquiv.ofBijective A hA).trans (LinearEquiv.ofBijective B hB).symm, fun x y => ?_⟩
  exact (LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective B hB)
    (y := y) (x := LinearEquiv.ofBijective A hA x)).symm

variable (r) in
/-- These identifications respect products. -/
theorem exists_exchangeEquiv_comp [IsIso r]
    (hF : ∀ a : ℤ, Function.Bijective (F.map : (K ⟶ K⟦a⟧) → _)) :
    ∃ e : ∀ a : ℕ, ShiftedHom K' K' (a : ℤ) ≃ₗ[k] ShiftedHom K K (a : ℤ),
      ∀ (a b c : ℕ) (h : a + b = c) (x : ShiftedHom K' K' (a : ℤ)) (y : ShiftedHom K' K' (b : ℤ)),
        e c (x.comp y (by omega)) = (e a x).comp (e b y) (by omega) := by
  choose e he using fun a : ℕ => exists_exchangeEquiv F r k hF (a : ℤ)
  exact ⟨e, fun a b c h x y => (he c _ _).1 (comp_comp_eq_of_exchange F ((he a _ _).2 rfl)
    ((he b _ _).2 rfl) (by omega))⟩

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} (hZ : IsClosed Z) {Z' : Set Y.left}
  (hZ' : IsClosed Z') (himage : Z' = g.left '' Z) {d : ℕ}
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))

include himage in
omit [IsProper X.hom] [IsAlgClosed k] [IsProper Y.hom] in
/-- A holonomic complex on the image of a closed subset is the image of one on the subset. -/
theorem exists_iso_image_on {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicOn Y ⟨Z', hZ'⟩ N) :
    ∃ M, holonomicOn X ⟨Z, hZ⟩ M ∧
      Nonempty ((pushforwardDModule g).mapDerivedCategory.obj M ≅ N) := by
  have hsub : Z' ⊆ Set.range g.left := himage ▸ Set.image_subset_range _ _
  have hs : CupTransfer.supportedOn (X := Y) (Set.range g.left) N := fun i y hy =>
    isZero_stalkAb_homology_of_mem hN.2 i (show y ∉ Z' from fun h => hy (hsub h))
  obtain ⟨M, hM, ⟨φ⟩⟩ := CupTransfer.exists_iso_image (g := g) hN.1 hs
  have hM' : supportOutside (Closeds.compl ⟨Z', hZ'⟩) (differentialOperatorSheaf Y)
      ((pushforwardDModule g).mapDerivedCategory.obj M) := ObjectProperty.prop_of_iso _ φ.symm hN.2
  have h := (CupTransfer.supportedOn_image_iff hZ' M).1 fun i y hy =>
    isZero_stalkAb_homology_of_mem hM' i hy
  refine ⟨M, ⟨hM, supportOutside_of_isZero_stalkAb_homology (R := differentialOperatorSheaf X)
    (U := Closeds.compl ⟨Z, hZ⟩) fun i x hx => h i x ?_⟩, ⟨φ⟩⟩
  intro hx'
  obtain ⟨x', hx', h⟩ := himage ▸ (show g.left x ∈ Z' from hx')
  exact hx (g.left.isClosedEmbedding.injective h ▸ hx')

include himage hc in
/-- **The constant sheaf on the image of a closed subset** is the direct image of that on the
subset, shifted by the codimension. -/
theorem exists_iso_constantComplex_image :
    ∃ r : ShiftedHom (constantComplex Y hZ')
      ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ), IsIso r := by
  let F := (pushforwardDModule g).mapDerivedCategory
  have hsub : ∀ x ∈ Z, g.left x ∈ Z' := fun x hx => himage ▸ ⟨x, hx, rfl⟩
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  obtain ⟨γ, hγ⟩ := exists_isFundamentalClass g hc
  obtain ⟨r, hr, -⟩ := existsUnique_restriction hZ hZ' hsub γ
  let c : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) (F.obj (constantComplex X hZ))
    (d : ℤ) := toConstantComplex Y hZ' ≫ r
  have hK := image_constantComplex (g := g) hZ hZ' hsub (d : ℤ)
  have ht : IsConstantComplex ⟨Z', hZ'⟩ (CupTransfer.toImageShift F c) := by
    refine ⟨⟨(holonomicComplexes Y).prop_of_iso ((F.commShiftIso (d : ℤ)).symm.app _) hK.1,
      (supportOutside (Closeds.compl ⟨Z', hZ'⟩) (differentialOperatorSheaf Y)).prop_of_iso
        ((F.commShiftIso (d : ℤ)).symm.app _) hK.2⟩, fun N hN f => ?_⟩
    obtain ⟨M, hM, ⟨φ⟩⟩ := exists_iso_image_on hZ hZ' himage hN
    have hM₀ := (holonomicComplexes X).le_shift (0 : ℤ) _ hM.1
    have hF := CupTransfer.bijective_mapDerivedCategory_pushforward (g := g)
      ((constantComplex X hZ)⟦(d : ℤ)⟧) (M⟦(0 : ℤ)⟧) hM₀.1
    refine existsUnique_toImageShift_comp F hF ?_ φ f
    have hM₁ := (holonomicComplexes X).le_shift (-(d : ℤ)) _ hM.1
    have hM₂ := (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift
      (-(d : ℤ)) _ hM.2
    have h := (bijective_shiftedClass_comp hc hγ hM.1 (neg_add_cancel (d : ℤ))).comp
      (bijective_toConstantComplex_comp hM₁ hM₂)
    convert h using 1
    funext y
    exact (Category.assoc _ _ _).trans (toConstantComplex_comp_map hZ hZ' hr y _)
  obtain ⟨e, -⟩ := (isConstantComplex_toConstantComplex Y hZ').existsUnique_iso ht
  exact ⟨(e ≪≫ (F.commShiftIso (d : ℤ)).app _).hom, inferInstance⟩

include himage hc in
/-- **The cohomology ring of a closed subset does not depend on the ambient variety.** -/
theorem exists_equiv_image :
    ∃ e : ∀ a : ℕ, closedCohomology Y hZ' a ≃ₗ[k] closedCohomology X hZ a,
      ∀ (a b c : ℕ) (h : a + b = c) (x : closedCohomology Y hZ' a) (y : closedCohomology Y hZ' b),
        e c (closedCup x y c (by omega)) = closedCup (e a x) (e b y) c (by omega) := by
  obtain ⟨r, hr⟩ := exists_iso_constantComplex_image hZ hZ' himage hc
  have hF := fun a : ℤ => CupTransfer.bijective_mapDerivedCategory_pushforward (g := g)
    (constantComplex X hZ) ((constantComplex X hZ)⟦a⟧)
      ((holonomicComplexes X).le_shift a _ (holonomicComplexes_constantComplex X hZ)).1
  exact exists_exchangeEquiv_comp (pushforwardDModule g).mapDerivedCategory r k hF

end SatakeTheory

end
