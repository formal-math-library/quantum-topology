import Canon.Lemmas.MainEquivalence.AffineQuotient.MultiplicativeForms
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitFunctions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitForms
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages

/-!
# Multiplicative forms on the orbit of a highest weight vector

The functions of the Levi subgroup `M` of a parabolic subgroup, pushed forward to the cone of a
highest weight vector, are the telescope of the representations of the multiples of the highest
weight.  So each of these representations has an `M`-invariant form.  These forms are not zero, and
they are multiplicative.

## Main results

* `MainEquivalence.exists_functions_orbit_mul`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Triangulated.CompactThick Opposite
  Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations Functor.LaxMonoidal Functor.OplaxMonoidal HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours hasCoproductsColours

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {BM : Prestack k} {B Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
  [CommRing B] [HopfAlgebra k B] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
  {ρ : B →ₐc[k] ParabolicFunctions T.torus l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Functions on the cone** are, for `M`, a telescope of representations, and the forms `e n` on
its terms are multiplicative. -/
theorem exists_functions_orbit_mul (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k _ ηL) (hηM : IsClassifyingStack k B ηM) (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    (hd : IsCellFunction T.torus l d g) {j : D.stack ⟶ prod BG BL}
    (hj : IsInducedClassifyingMap (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g) D.toStack (productClassifyingMap η ηL) j)
    {f : Z ⟶ prod BG BL} {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n}
    (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {O : ℕ → ColoursQCoh hm (prod BG BL)} (hO : ∀ n, IsRepresentationClass
      (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor (V n)
        (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton (O n)))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O 1)} {p : ∀ n, O 1 ⊗ O n ⟶ O (n + 1)}
    (hp : ∀ n, p n ≠ 0)
    -- the part where `κ` splits
    {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hSκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {t : D.stack ⟶ subprestack Z hS} (ht : InfinityCat.IsEquivalence (Hom.points t))
    (htj : t ≫ subprestackMap Z hS ≫ f = j) {E : ColoursQCoh hm Z} {a : _ ⟶ E} {b : E ⟶ _}
    (hE : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (O n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) _ _ ≫ (pullbackColourMap hm f).map (p n))
        a b ∈ distTriang (ColoursQCoh hm Z)) :
    let F := pullbackColourMap hm (D.ofLevi ≫ t ≫ subprestackMap Z hS)
    ∃ α : F.obj E ⟶ 𝟙_ _, (∀ N, Function.Bijective fun φ : N ⟶ E => F.map φ ≫ α) ∧
      let e (n : ℕ) : F.obj ((pullbackColourMap hm f).obj (O n)) ⟶ 𝟙_ _ :=
        F.map (Sigma.ι (fun n : ULift.{u} ℕ => (pullbackColourMap hm f).obj (O n.down)) ⟨n⟩ ≫ a) ≫ α
      (∀ n, e n ≠ 0) ∧ ∀ n, F.map (μ (pullbackColourMap hm f) _ _ ≫
        (pullbackColourMap hm f).map (p n)) ≫ e (n + 1) = δ F _ _ ≫ (e 1 ⊗ₘ e n) ≫ (λ_ _).hom := by
  intro F
  obtain ⟨α, hα⟩ := exists_functions_orbit hH hη hηL hηM hl hD D hd hj hv hvg hO hp hS hSκ ht htj hE
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have hηΓ := isClassifyingStack_productClassifyingMap hη hηL
  have hg' : (D.ofLevi ≫ t ≫ subprestackMap Z hS) ≫ f = D.ofLevi ≫ j := by
    rw [Category.assoc, Category.assoc, htj]
  have hj' := Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi hj
  let G := pullbackColourMap hm f
  let c (A : ColoursQCoh hm (prod BG BL)) : F.obj (G.obj A) ≅
      (pullbackColourMap hm (D.ofLevi ≫ j)).obj A :=
    (pullbackColourMapComp hm _ f).app A ≪≫
      (eqToIso (congrArg (pullbackColourMap hm) hg')).app A
  let X (n : ℕ) := F.obj (G.obj (O n))
  let κ' : 𝟙_ _ ⟶ X 1 := ε F ≫ F.map κ
  let m (n : ℕ) : X 1 ⊗ X n ⟶ X (n + 1) := μ F _ _ ≫ F.map (μ G _ _ ≫ G.map (p n))
  let e (n : ℕ) : X n ⟶ 𝟙_ _ :=
    F.map (Sigma.ι (fun n : ULift.{u} ℕ => G.obj (O n.down)) ⟨n⟩ ≫ a) ≫ α
  have h₁ : IsSplitMono κ' := by
    obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k B (isEquivalence_toAnimated k) ηM
    refine isSplitMono_section hB hηM hj' (hO 1) (c (O 1)) fun h => ?_
    refine map_ne_zero_of_isSplitMono s (D.ofLevi ≫ t ≫ subprestackMap Z hS)
      ((hSκ _).1 ((vertex_mem_fullSubcomplex_iff _).1
        ((Hom.points (s ≫ D.ofLevi ≫ t)).app _ (groundPoint k).1.1).2)) ?_
    rwa [← cancel_epi (ε F), comp_zero]
  have h₂ (n : ℕ) : (λ_ _).inv ≫ κ' ▷ X n ≫ m n ≫ e (n + 1) = e n := by
    have h := step_comp_telescope (E := fun n => G.obj (O n)) (a := a)
      (Pretriangulated.comp_distTriang_mor_zero₁₂ _ hE) n
    refine Eq.trans ?_ (congrArg (fun x => F.map x ≫ α) h)
    refine Eq.trans ?_ (congrArg (· ≫ α) ((congrArg (· ≫ F.map _)
      (map_comp_whiskerRight_section F κ (μ G _ _ ≫ G.map (p n))).symm).trans
        (F.map_comp _ _).symm))
    simp only [Category.assoc, m, e, κ', X]
    rfl
  have h₃ (n : ℕ) (w : 𝟙_ _ ⟶ X 1 ⊗ X n) (h : X 1 ⊗ X n ⟶ 𝟙_ _) (hw : w ≠ 0) (hh : h ≠ 0) :
      w ≫ h ≠ 0 := by
    let τ := Functor.Monoidal.μIso F (G.obj (O 1)) (G.obj (O n)) ≪≫
      F.mapIso (Functor.Monoidal.μIso G _ _) ≪≫ c (O 1 ⊗ O n)
    have h₄ := comp_ne_zero_of_semiInvariant hH hη hηL hηM hl hD D hj (hv 1) (hvg 1) (hv n) (hvg n)
      (hO 1) (hO n) (κ := w ≫ τ.hom) (fun h₀ => hw ?_) (h := τ.inv ≫ h) fun h₀ => hh ?_
    · simpa using h₄
    · rwa [← cancel_mono τ.hom, zero_comp]
    · rwa [← cancel_epi τ.inv, comp_zero]
  have h₄ (n : ℕ) : Epi (m n) := by
    obtain ⟨hΓ, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
    have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
    have := simple_characterComodule (k := k)
      (g := AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _)
    have := FDComod.simple_externalTensor (V (n + 1)) (characterComodule
      (AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))
    have := isSplitEpi_of_simple hΓ hηΓ (isRepresentationClass_tensor hηΓ (hO 1) (hO n))
      (hO (n + 1)) (hp n)
    change Epi (μ F _ _ ≫ F.map (μ G _ _ ≫ G.map (p n)))
    rw [F.map_comp]
    infer_instance
  have h₅ (n : ℕ) : ∃ w : 𝟙_ _ ⟶ X n, w ≠ 0 :=
    exists_section_of_graph hηM hj' (hv n) (hvg n) (hO n) (c (O n))
  have h₆ : ∃ n, e n ≠ 0 := by
    obtain ⟨u, hu⟩ := (hα (𝟙_ _)).2 (Functor.Monoidal.εIso F).inv
    obtain ⟨w, hw⟩ := h₅ 0
    refine exists_map_comp_ne_zero_of_telescope hηM _ hE (u := u) fun h => hw ?_
    have h₆ : 𝟙 (𝟙_ (ColoursQCoh hm BM)) = 0 := (Functor.Monoidal.εIso F).hom_inv_id.symm.trans
      ((congrArg (ε F ≫ ·) (hu.symm.trans h)).trans comp_zero)
    rw [← Category.id_comp w, h₆, zero_comp]
  have h₇ (c : 𝟙_ (ColoursQCoh hm BM) ⟶ 𝟙_ _) (hc : c ≠ 0) : IsIso c := by
    have := isSplitMono_of_simple hB hηM (isRepresentationClass_unit hηM)
      (isRepresentationClass_unit hηM) hc
    exact ⟨retraction c, IsSplitMono.id c,
      (commute_end_unit c (retraction c)).eq.trans (IsSplitMono.id c)⟩
  obtain ⟨c, hc, hc'⟩ := exists_multiplicative_forms h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨α ≫ c.hom, fun N => ?_, fun n => ?_, fun n => ?_⟩
  · exact Eq.mp (congrArg Function.Bijective (funext fun φ => Category.assoc _ _ _))
      (c.homToEquiv.bijective.comp (hα N))
  · exact fun h => hc n ((Category.assoc _ _ _).trans h)
  · have h := congrArg (δ F _ _ ≫ ·) (hc' n)
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [m, e, X, Category.assoc, Functor.Monoidal.δ_μ_assoc]
      rfl
    · simp only [e, Category.assoc]
      rfl

end MainEquivalence

end
