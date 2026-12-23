import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LivingValues
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ProductCentre
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ProductPoints
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.SectionProducts
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.VacuumPartMaps
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductData

/-!
# The characters of the centre that live at a pair of local systems

Two local systems, for two groups, are the components of one for the product.  If characters of the
centres live at both, then their product lives at the pair.  This is shown if the left adjoints of
the Langlands functors are fully faithful, or if the second character is faithful and occurs in the
value of a section.

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction_prod`: a faithful character of a section.
* `SatakeTheory.MainEquivalence.exists_reduction_prod_of_isIso`: fully faithful left adjoints.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral MonoidalCategory HopfAlgebra TensorProduct
  DerivedGeometry.Prestack SatakeTheory.CoarseFunctor CategoryTheory.Triangulated.CompactThick
open InfinityCat (IsStronglyInitial)
open _root_.MainEquivalence (isReductive_tensorProduct exists_exteriorFunctor_iso)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Centre

variable {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}

/-- Central points that go to a point of the centre act as this point. -/
theorem LanglandsDatum.pointAction_eq_centreAction (D : LanglandsDatum X P Pd)
    {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]
    (hj : SchemeTorsor.IsCentralPoint j) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
    {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {w : CentrePoints P}
    (h : z ≫ j = w ≫ centreMap P) : D.pointAction hj z = D.centreAction hZ w :=
  congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_of_comp_eq hj hZ h))

/-- The coefficient in the first factor respects the centre of the second factor. -/
theorem LanglandsDatum.FactorFunctors.IsEquivariant.map_centreAction
    {E : LanglandsDatum.FactorFunctors π₁ π₂ D D₁ D₂} {p₁ : H₁ →ₐc[k] H} {p₂ : H₂ →ₐc[k] H}
    (hE : E.IsEquivariant p₁ p₂) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
    (hZ₂ : SchemeTorsor.IsCentralPoint (centreMap P₂))
    (hp : SchemeTorsor.IsCentralPoint (centreMap P ≫ isogenyHom p₂)) {z : CentrePoints P}
    {w : CentrePoints P₂} (h₁ : z ≫ centreMap P ≫ isogenyHom p₁ = 1)
    (h₂ : z ≫ centreMap P ≫ isogenyHom p₂ = w ≫ centreMap P₂) (M : D.Crystals) :
    E.κ₂.map ((D.centreAction hZ z).app M) = (D₂.centreAction hZ₂ w).app (E.κ₂.obj M) :=
  (hE.map_pointAction hZ hp z M h₁).trans
    (congrArg (fun t : CatCenter D₂.Crystals => t.app _)
      (D₂.pointAction_eq_centreAction hp hZ₂ h₂))

end Centre

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))} [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)]
  (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁) (hdual₁ : P₁.IsDual Pd₁)
  (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
  (hQ : _root_.MainEquivalence.IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (hθ : D₁.θ = D₂.θ)
  {f₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₁.LS.obj} (hf₁ : IsLocalSystemDictionary D₁.η f₁)
  {f₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₂.LS.obj} (hf₂ : IsLocalSystemDictionary D₂.η f₂)
  (hZ₁ : SchemeTorsor.IsCentralPoint (centreMap P₁))
  (hZ₂ : SchemeTorsor.IsCentralPoint (centreMap P₂))
  (hZ : SchemeTorsor.IsCentralPoint (centreMap Q))
  [Finite (CentrePoints P₁)] [Finite (CentrePoints P₂)] [Finite (CentrePoints Q)]

include hG₁ hGd₁ hdual₁ hG₂ hGd₂ hdual₂ hQ hQd hθ hf₁ hf₂

/-- **Characters that live at two local systems** live at their product, if the left adjoints are
fully faithful. -/
theorem exists_reduction_prod_of_isIso [IsIso D₁.adj.unit] [IsIso D₂.adj.unit]
    {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {B : LocalSystemPoint X ((Spec (.of Hd₂)).asOver (Spec (.of k)))} (hB : IsClosedPoint B)
    {x : Λ₁ × Λ₂} (hx : ¬ D₁.IsKilledAt f₁ (D₁.projector hZ₁ (centreCharacter P₁ x.1)) A)
    (hy : ¬ D₂.IsKilledAt f₂ (D₂.projector hZ₂ (centreCharacter P₂ x.2)) B) :
    ∃ (D : LanglandsDatum X Q Qd)
      (f : Over.mk (nerveMap (localSystemAlgebras X (Hd₁ ⊗[k] Hd₂)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj)
      (a : Reduction (FDComod.includeLeftBialgHom k Hd₁ Hd₂) X)
      (b : Reduction (FDComod.includeRightBialgHom k Hd₁ Hd₂) X), IsLocalSystemDictionary D.η f ∧
        IsClosedPoint a.small ∧ Nonempty (A ⟶ a.bundle) ∧ Nonempty (B ⟶ b.bundle) ∧
          a.small = b.small ∧ ¬ D.IsKilledAt f (D.projector hZ (centreCharacter Q x)) a.small := by
  obtain ⟨hG, _⟩ := isReductive_tensorProduct hG₁ hG₂
  obtain ⟨hGd, _⟩ := isReductive_tensorProduct hGd₁ hGd₂
  obtain ⟨D, E, E', e₁, e₂, -, -, hE, hE'⟩ :=
    exists_productDatum hG₁ hGd₁ hdual₁ hG₂ hGd₂ hdual₂ hQ hQd D₁ D₂ hθ
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary (X := X) hGd D.isClassifyingStack
  obtain ⟨a, b, ha, hA', hB', hab, hy', s₁, s₂⟩ :=
    exists_reduction_pointSheaves hGd₁ hGd₂ E.isInduced₁ E.isInduced₂ hf₁ hf₂ hf hA hB
  refine ⟨D, f, a, b, hf, ha, hA', hB', hab, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_isPointSheaf hGd₁ D₁ (f := f₁) A
  obtain ⟨N₂, hN₂⟩ := exists_isPointSheaf hGd₂ D₂ (f := f₂) B
  obtain ⟨N, hN⟩ := exists_isPointSheaf hGd D (f := f) a.small
  obtain ⟨t⟩ := D.nonempty_comp_functor_iso hG hGd
  have := E.isIso_unit hGd₁ hGd₂ (bijective_pointsPair_tensor Hd₂) t
  obtain ⟨v, hv, -⟩ := exists_ofSection_ne_zero hG hGd D hy' hN
  refine D.not_isKilledAt_of_value hZ hN hv fun z => ?_
  obtain ⟨z₁, z₂, h₁, h₂, h⟩ := exists_centrePoints_product hQ z
  have hj₁ := isCentralPoint_comp_includeLeft hZ
  have hj₂ := isCentralPoint_comp_includeRight hZ
  rw [h]
  refine LanglandsDatum.pointAction_comp_eq_mul_smul hE hE' e₂ e₁ hG hGd hG₁ hGd₁ hG₂ hGd₂
    (bijective_pointsPair_tensor Hd₂) hy' hN (s₁ N₁ hN₁) (s₂ N₂ hN₂) hZ hj₁ hj₂ (fun i c => ?_)
    (fun i c => ?_) _
  · rw [D₁.pointAction_eq_centreAction hj₁ hZ₁ h₁.symm]
    exact D₁.centreAction_comp_of_isIso hZ₁ hN₁ hG₁ hGd₁ hA hx c z₁
  · rw [D₂.pointAction_eq_centreAction hj₂ hZ₂ h₂.symm]
    exact D₂.centreAction_comp_of_isIso hZ₂ hN₂ hG₂ hGd₂ hB hy c z₂

/-- **Characters that live at two local systems** live at their product, if the second is faithful
and occurs in the value of a section. -/
theorem exists_reduction_prod {n : ℕ} {ν : Fin n → Λ₂} (hν : _root_.MainEquivalence.IsTypeA P₂ ν)
    (hP₂ : AddSubgroup.closure P₂.toBorelTorus.positiveCoroots = ⊤) (hX : 1 ≤ curveGenus X)
    {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {B : LocalSystemPoint X ((Spec (.of Hd₂)).asOver (Spec (.of k)))} (hB : IsClosedPoint B)
    {x : Λ₁ × Λ₂} (hx : ¬ D₁.IsKilledAt f₁ (D₁.projector hZ₁ (centreCharacter P₁ x.1)) A)
    (hi : Function.Injective (centreCharacter P₂ x.2)) {N : D₂.Sheaves}
    (hN : IsPointSheaf D₂.LS (localSystemPoint f₂ B).pt N) {v : D₂.unit ⟶ N}
    (hv : D₂.projector hZ₂ (centreCharacter P₂ x.2) ≫ LanglandsDatum.ofSection v ≠ 0) :
    ∃ (D : LanglandsDatum X Q Qd)
      (f : Over.mk (nerveMap (localSystemAlgebras X (Hd₁ ⊗[k] Hd₂)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj)
      (a : Reduction (FDComod.includeLeftBialgHom k Hd₁ Hd₂) X)
      (b : Reduction (FDComod.includeRightBialgHom k Hd₁ Hd₂) X), IsLocalSystemDictionary D.η f ∧
        IsClosedPoint a.small ∧ Nonempty (A ⟶ a.bundle) ∧ Nonempty (B ⟶ b.bundle) ∧
          a.small = b.small ∧ ¬ D.IsKilledAt f (D.projector hZ (centreCharacter Q x)) a.small := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hG, _⟩ := isReductive_tensorProduct hG₁ hG₂
  obtain ⟨hGd, _⟩ := isReductive_tensorProduct hGd₁ hGd₂
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  obtain ⟨D, E, E', e₁, e₂, e₃, e₄, hE, hE'⟩ :=
    exists_productDatum hG₁ hGd₁ hdual₁ hG₂ hGd₂ hdual₂ hQ hQd D₁ D₂ hθ
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary (X := X) hGd D.isClassifyingStack
  obtain ⟨a, b, ha, hA', hB', hab, hy', s₁, s₂⟩ :=
    exists_reduction_pointSheaves hGd₁ hGd₂ E.isInduced₁ E.isInduced₂ hf₁ hf₂ hf hA hB
  refine ⟨D, f, a, b, hf, ha, hA', hB', hab, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_isPointSheaf hGd₁ D₁ (f := f₁) A
  obtain ⟨N', hN'⟩ := exists_isPointSheaf hGd D (f := f) a.small
  obtain ⟨m, x₀, hx₀⟩ := D₁.exists_comp_ne_zero hGd₁ (D₁.projector_comp_self hZ₁ _) hx hN₁
  obtain ⟨u, -⟩ := exists_exteriorFunctor_iso hm
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack)
    (isEquivalence_underlyingPullback_lift_localSystemsMap X D.isClassifyingStack
      D₂.isClassifyingStack D₁.isClassifyingStack
      (fun R => Prod.swap_bijective.comp (bijective_pointsPair_tensor Hd₂ R))
      E.isInduced₂ E.isInduced₁) hy' hN' (s₂ N hN) (s₁ N₁ hN₁)
  let χ := centreCharacter P₂ x.2
  let r : D₂.vacuumPart hZ₂ χ ⟶ D₂.vacuum :=
    (fixedPartι k (twistAction (D₂.centreAction hZ₂) χ)).app D₂.vacuum
  let q : D₂.vacuum ⟶ D₂.vacuumPart hZ₂ χ :=
    (fixedPartπ k (twistAction (D₂.centreAction hZ₂) χ)).app D₂.vacuum
  have hr : r ≫ q = 𝟙 _ := fixedPartι_π_app k (twistAction (D₂.centreAction hZ₂) χ) D₂.vacuum
  have hq : q ≫ r = D₂.projector hZ₂ χ := congrArg (fun β : CatCenter _ => β.app D₂.vacuum)
    (fixedPartπ_ι k (twistAction (D₂.centreAction hZ₂) χ))
  obtain ⟨C₂, ⟨e⟩⟩ := D₂.exists_compactFunctor hG₂ hGd₂
    ((factorsFiniteSums.{u} _).prop_of_retract ⟨r, q, hr⟩ (D₂.factorsFiniteSums_vacuum hGd₂))
  obtain ⟨C, ⟨i⟩⟩ := hE.exists_compactFunctor C₂
  obtain ⟨V⟩ := E.nonempty_valueProducts hG hGd hG₁ hGd₁ hG₂ hGd₂ i hm
  obtain ⟨o⟩ := LanglandsDatum.CompactFunctor.nonempty_object_iso E.adj₂ i (e₃ ▸ E'.adj)
  obtain ⟨c₁, c₂, h₁, h₁', h₂', h₂, hc, hcx⟩ := exists_centrePoints_hom hQ
  have hj₁ := isCentralPoint_comp_includeLeft hZ
  have hj₂ := isCentralPoint_comp_includeRight hZ
  have : E.κ₁.Linear k := e₄ ▸ hE'.linear
  have := hE.linear
  have := hE.isRightAdjoint
  have : E.κ₂.Additive := Functor.additive_of_preserves_binary_products E.κ₂
  obtain ⟨g₀, g⟩ := hom_vacuumPart_vacuum hG₂ hGd₂ D₂ hZ₂ hν hP₂ hX hi
  have hv' : (e.hom ≫ r) ≫ D₂.e.map v ≠ 0 := fun h => hv (by
    have h' : r ≫ D₂.e.map v = 0 := by
      rw [← cancel_epi e.hom, ← Category.assoc, h, Limits.comp_zero]
    rw [← hq, Category.assoc, reassoc_of% h', Limits.zero_comp, Limits.comp_zero])
  obtain ⟨z, hz, hz', hz''⟩ := E.exists_value_of_section E' e₃ hGd₁ hGd₂ V o (j := e.hom ≫ r)
    (p := q ≫ e.inv) (by simp [reassoc_of% hr])
    (τ := centreAverage k (twistAction ((D.centreAction hZ).comp c₂) χ))
    (τ₂ := centreAverage k (twistAction (D₂.centreAction hZ₂) χ))
    (map_centreAverage_app (fun w M => hE.map_centreAction hZ hZ₂ hj₂ (h₂' w) (h₂ w) M) χ)
    (by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact hq)
    (fun a => (g₀ (e.inv ≫ a)).imp fun c hc => by
      rw [← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc])
    (fun i hi a => (cancel_epi e.inv).1 ((g i hi _).trans Limits.comp_zero.symm)) hv' hx₀ u
  refine D.not_isKilledAt_of_value hZ hN' hz fun w => ?_
  obtain ⟨w₁, w₂, rfl⟩ := hc w
  rw [hcx, Units.val_mul]
  refine app_mul_comp_eq_smul (hz'' _ (D₁.centreAction hZ₁ w₁) (fun M => ?_) _
    (D₁.centreAction_comp_projector hZ₁ x₀ w₁)) (app_comp_eq_smul_of_centreAverage hz' w₂)
  exact e₄ ▸ hE'.map_centreAction hZ hZ₁ hj₁ (h₁' w₁) (h₁ w₁) M

end SatakeTheory.MainEquivalence

end
