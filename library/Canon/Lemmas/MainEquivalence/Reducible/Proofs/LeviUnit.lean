import Canon.Lemmas.MainEquivalence.AffineQuotient.Couniversal
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationUnion
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RetractionQuotient
import Canon.Lemmas.MainEquivalence.LeviDatum.CentralWeights
import Canon.Lemmas.MainEquivalence.LeviDatum.FunctionWeights
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Induction
import Canon.Lemmas.MainEquivalence.ParabolicComodules.KernelClass
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange

/-!
# The unit of the map of the classifying stacks of a Levi and a parabolic subgroup

Let `P` be the attractor of a one-parameter group `l` of a torus and `M` the subgroup of its fixed
points.  The map `BM → BP` is affine with the functions on `P / M`.  Their weights under `l` are
negative, except on the constants, so the cone of the unit at the structure sheaf is built from
irreducible representations of `M` of negative weight.

## Main results

* `SatakeTheory.MainEquivalence.exists_trW_unit_ofLevi`: the cone of the unit.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Simplicial Opposite SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.Tori SatakeTheory.DerivedFoundations _root_.MainEquivalence
  InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.MainEquivalence

/-- **The unit of an adjunction** `F ⊣ G` at an object `X` is a non-zero map of a full subcategory,
if `X` and a couniversal object `E` over `F X` lie in it. -/
theorem exists_arrow_unit_iso {B C D : Type*} [Category* B] [HasZeroMorphisms B] [Category* C]
    [HasZeroMorphisms C] [Category* D] [HasZeroMorphisms D] {F : C ⥤ D} [F.PreservesZeroMorphisms]
    {G : D ⥤ C} (adj : F ⊣ G) (Ψ : B ⥤ C) [Ψ.Full] [Ψ.Faithful] [Ψ.PreservesZeroMorphisms]
    {X E : C} {Y : D} {α : F.obj E ⟶ Y}
    (hα : ∀ M, Function.Bijective fun φ : M ⟶ E => F.map φ ≫ α) (e₀ : F.obj X ≅ Y) {K N : B}
    (e₁ : Ψ.obj K ≅ X) (e₂ : Ψ.obj N ≅ E) (hN : ¬ IsZero N) :
    ∃ g : K ⟶ N, g ≠ 0 ∧ Nonempty (Arrow.mk (Ψ.map g) ≅ Arrow.mk (adj.unit.app X)) := by
  let θ : E ⟶ G.obj Y := adj.homEquiv E Y α
  have hθ {M : C} (ψ : M ⟶ E) : ψ ≫ θ = adj.homEquiv M Y (F.map ψ ≫ α) :=
    (adj.homEquiv_naturality_left ψ α).symm
  have : IsIso θ := (isIso_iff_yoneda_map_bijective θ).2 fun M =>
    (congrArg Function.Bijective (funext hθ)).mpr ((adj.homEquiv M Y).bijective.comp (hα M))
  obtain ⟨φ, hφ : F.map φ ≫ α = e₀.hom⟩ := (hα X).2 e₀.hom
  obtain ⟨g, hg⟩ := Ψ.map_surjective (e₁.hom ≫ φ ≫ e₂.inv)
  refine ⟨g, fun h => hN ?_, ⟨Arrow.isoMk e₁ (e₂ ≪≫ asIso θ ≪≫ G.mapIso e₀.symm) ?_⟩⟩
  · have hφ₀ : φ = 0 := by
      rw [← cancel_epi e₁.hom, ← cancel_mono e₂.inv, Category.assoc, ← hg, h, Ψ.map_zero]
      simp
    have hY : IsZero Y := (IsZero.iff_id_eq_zero Y).2 (by
      rw [← e₀.inv_hom_id, ← hφ, hφ₀, F.map_zero, zero_comp, comp_zero])
    exact .of_full_of_faithful_of_isZero Ψ _
      (((IsZero.iff_id_eq_zero E).2 ((hα E).1 (hY.eq_of_tgt _ _))).of_iso e₂)
  · change e₁.hom ≫ adj.unit.app X = Ψ.map g ≫ e₂.hom ≫ θ ≫ G.map e₀.inv
    rw [hg, Category.assoc, Category.assoc, e₂.inv_hom_id_assoc, reassoc_of% hθ, hφ,
      adj.homEquiv_unit, Category.assoc, ← G.map_comp, e₀.hom_inv_id, G.map_id]
    exact congrArg (e₁.hom ≫ ·) (Category.comp_id _).symm

variable {k : Type u} [Field k] [CharZero k]

variable {H Λ A B : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}

/-- The structure sheaf is the sheaf of the trivial representation. -/
theorem isRepresentationClass_structureSheaf {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) : IsRepresentationClass η
      (degreeZero (𝟙_ (FDComod.{u, u} k H))) (sheafClass (structureSheaf Z)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (c (degreeZero (𝟙_ (FDComod.{u, u} k H))))
  rw [sheafClass_structureSheaf, ← sheafClass_unit_eq_one hη (hx ▸ hc _), hx]
  exact hc _

/-- The sheaf of a representation of the Levi subgroup on the classifying stack of the parabolic
subgroup. -/
theorem nonempty_productWith_iso (D : ParabolicStack π ι ρ η ηM) {V : FDComod.{u, u} k B}
    {c : SheafClasses BM} (hc : IsRepresentationClass ηM (degreeZero V) c)
    {T : StableHomotopy (isStableCategory_qcoh D.stack)}
    (hT : ∀ x : (QCoh D.stack : SSet.{u + 1}) _⦋0⦌, IsRepresentationClass D.toStack
      (inDegreeZero (restrictRep ρ V).toComod) (sheafClass x) → Nonempty (T ≅ hoObj x)) :
    Nonempty
      ((productWith (pullbackClass D.toLevi c)).obj (hoObj (structureSheaf D.stack)) ≅ T) := by
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass D.toLevi c)
  have h := isRepresentationClass_restrictRep D.isInduced_toLevi hc
  rw [← hx] at h
  obtain ⟨i₁⟩ := hT x h
  obtain ⟨i₂⟩ := nonempty_tensorClass_obj_iso (c := pullbackClass D.toLevi c)
    (a := structureSheaf D.stack) (x := x) (by rw [hx, sheafClass_structureSheaf, one_mul])
  exact ⟨i₂ ≪≫ i₁.symm⟩

/-- **The cone of the unit** at the structure sheaf lies in each localizing subcategory with the
irreducible representations of negative weight, if the functions on `P / M` are the direct image of
the structure sheaf. -/
theorem trW_unit_of_functions [Algebra.FiniteType k A] (hD : IsLeviDatum φ l π ι ρ ζ)
    (hηM : IsClassifyingStack k B ηM) (D : ParabolicStack π ι ρ η ηM)
    {E : (QCoh D.stack : SSet.{u + 1}) _⦋0⦌} (hE : IsRepresentationClass D.toStack
      (inDegreeZero (functionComodule (invariantCoaction ι))) (sheafClass E))
    {α : (inverseImage D.ofLevi).obj (hoObj E) ⟶ hoObj (structureSheaf BM)}
    (hα : ∀ M, Function.Bijective fun φ : M ⟶ hoObj E => (inverseImage D.ofLevi).map φ ≫ α) {R}
    (a : inverseImage D.ofLevi ⊣ R)
    (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh D.stack))) [P.IsLocalizing.{u}]
    (hP : ∀ (U : FDComod.{u, u} k B) (d : ℤ) (c : SheafClasses BM), Simple U →
      _root_.MainEquivalence.HasWeight ζ d U → d < 0 → IsRepresentationClass ηM (degreeZero U) c →
        P ((productWith (pullbackClass D.toLevi c)).obj (hoObj (structureSheaf D.stack)))) :
    P.trW (a.unit.app (hoObj (structureSheaf D.stack))) := by
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hηM
  obtain ⟨Ψ, _, _, hexact, _, hΨ⟩ := exists_representationSheaves D.isClassifyingStack
  let N := functionComodule (invariantCoaction ι)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh D.stack) (isCocomplete_qcoh _)
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  have hZ := isKernelClass_inverseImage Ψ hexact P
  have : (P.inverseImage Ψ).IsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ => by
    obtain ⟨δ, hδ⟩ := hexact S hS
    exact P.ext_of_isTriangulatedClosed₂ _ hδ h₁ h₃⟩
  have hQ (Q : Comod.{u, u, u} k A) (hQ₀ : Module.rank k Q ≤ Cardinal.aleph0)
      (hQ : HasWeightsLE (ζ.comp ι) (-1) Q) : P (Ψ.obj Q) :=
    hZ.prop_of_countable Q hQ₀ fun F f hf => ⟨F.toComod, 𝟙 _, f, F.isFinite,
      hD.prop_of_hasWeightsLE _ (fun U d hU hd hd₀ => by
        obtain ⟨i⟩ := nonempty_productWith_iso D (hc (degreeZero U)) (hΨ (restrictRep ρ U).toComod)
        exact P.prop_of_iso i (hP U d _ hU hd (by omega) (hc _))) (hQ.of_injective hf),
      Category.id_comp _⟩
  -- the unit is a map of representations
  obtain ⟨e₁⟩ := hΨ (𝟙_ (FDComod.{u, u} k A)).toComod (structureSheaf D.stack)
    (isRepresentationClass_structureSheaf D.isClassifyingStack)
  obtain ⟨e₂⟩ := hΨ N E hE
  let e₀ : (inverseImage D.ofLevi).obj (hoObj (structureSheaf D.stack)) ≅
    hoObj (structureSheaf BM) := eqToIso (sheafPullback_unitSheaf D.ofLevi)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh D.stack)
    (hD := isStableCategory_qcoh BM) (preservesSmallColimits_underlyingPullback_field D.ofLevi)
  obtain ⟨g, hg₀, ⟨i⟩⟩ := exists_arrow_unit_iso a Ψ hα e₀ e₁ e₂ fun h =>
    one_ne_zero (α := rightInvariants ι) (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
      (h.eq_of_src (𝟙 N) 0)) (1 : rightInvariants ι))
  refine (P.trW.arrow_mk_iso_iff i).1 ?_
  obtain ⟨_, hw⟩ := hD.hasWeightsLE_cokernel hg₀
  obtain ⟨δ, hδ⟩ := hexact (.mk g (cokernel.π g) (cokernel.condition g))
    { exact := ShortComplex.exact_cokernel g }
  exact ⟨_, _, δ, hδ, hQ _ ((LinearMap.rank_le_of_surjective (Comod.Hom.toLinearMap (cokernel.π g))
    ((ModuleCat.epi_iff_surjective ((Comod.forget k _).map (cokernel.π g))).1 inferInstance)).trans
      ((Submodule.rank_le (Subalgebra.toSubmodule (rightInvariants ι))).trans (rank_le_aleph0 A)))
        hw⟩

/-- The cone of the unit is built from irreducible representations of negative weight, if the
functions on `P / M` are the direct image of the structure sheaf. -/
theorem exists_trW_unit_of_functions [Algebra.FiniteType k A] (hD : IsLeviDatum φ l π ι ρ ζ)
    (hηM : IsClassifyingStack k B ηM) (D : ParabolicStack π ι ρ η ηM)
    {E : (QCoh D.stack : SSet.{u + 1}) _⦋0⦌} (hE : IsRepresentationClass D.toStack
      (inDegreeZero (functionComodule (invariantCoaction ι))) (sheafClass E))
    {α : (inverseImage D.ofLevi).obj (hoObj E) ⟶ hoObj (structureSheaf BM)}
    (hα : ∀ M, Function.Bijective fun φ : M ⟶ hoObj E => (inverseImage D.ofLevi).map φ ≫ α) {R}
    (a : inverseImage D.ofLevi ⊣ R) : ∃ (J : Type u) (V : J → FDComod.{u, u} k B) (w : J → ℤ)
      (v : J → SheafClasses BM), (∀ j, w j < 0 ∧ Simple (V j) ∧
        _root_.MainEquivalence.HasWeight ζ (w j) (V j) ∧
          IsRepresentationClass ηM (degreeZero (V j)) (v j)) ∧
      (localizing fun j => (productWith (pullbackClass D.toLevi (v j))).obj
        (hoObj (structureSheaf D.stack))).trW (a.unit.app (hoObj (structureSheaf D.stack))) := by
  obtain ⟨L, V, hV, -, hall⟩ := exists_simpleComodules k B
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hηM
  let J := {p : L × ℤ // p.2 < 0 ∧ _root_.MainEquivalence.HasWeight ζ p.2 (V p.1)}
  let G (j : J) : StableHomotopy (isStableCategory_qcoh D.stack) :=
    (productWith (pullbackClass D.toLevi (c (degreeZero (V j.1.1))))).obj
      (hoObj (structureSheaf D.stack))
  have : (localizing G).IsLocalizing.{u} := { isClosedUnderCoproducts := inferInstance }
  refine ⟨J, fun j => V j.1.1, fun j => j.1.2, fun j => c (degreeZero (V j.1.1)),
    fun j => ⟨j.2.1, hV _, j.2.2, hc _⟩, trW_unit_of_functions hD hηM D hE hα a (localizing G)
      fun U d v hU hd hd₀ hv => ?_⟩
  obtain ⟨j, ⟨f⟩⟩ := hall U hU
  have hf : v = c (degreeZero (V j)) := by
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq v
    obtain ⟨y, hy⟩ := exists_sheafClass_eq (c (degreeZero (V j)))
    have hy' : IsRepresentationClass ηM (degreeZero (V j)) (sheafClass y) := hy ▸ hc _
    exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      (nonempty_iso_of_isRepresentationClass hηM f hv hy')).trans hy
  have h : _root_.MainEquivalence.HasWeight ζ d (V j) := fun w => by
    obtain ⟨u, rfl⟩ : ∃ u, FDComod.Hom.toLinearMap f.hom u = w :=
      ⟨FDComod.Hom.toLinearMap f.inv w,
        LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap f.inv_hom_id) w⟩
    rw [FDComod.Hom.comm_apply, ← ComoduleComplex.lTensor_rTensor, hd u, LinearMap.rTensor_tmul]
  rw [hf]
  exact localizing_mem G ⟨(j, d), hd₀, h⟩

/-- **The unit of `BM → BP`**: its cone at the structure sheaf is built from irreducible
representations of negative weight. -/
theorem exists_trW_unit_ofLevi [Algebra.FiniteType k A] (hD : IsLeviDatum φ l π ι ρ ζ)
    (hηM : IsClassifyingStack k B ηM) (D : ParabolicStack π ι ρ η ηM) :
    ∃ (J : Type u) (V : J → FDComod.{u, u} k B) (w : J → ℤ) (v : J → SheafClasses BM),
      (∀ j, w j < 0 ∧ Simple (V j) ∧ _root_.MainEquivalence.HasWeight ζ (w j) (V j) ∧
        IsRepresentationClass ηM (degreeZero (V j)) (v j)) ∧
      ∃ (R : _) (a : inverseImage D.ofLevi ⊣ R), (localizing fun j =>
        (productWith (pullbackClass D.toLevi (v j))).obj (hoObj (structureSheaf D.stack))).trW
          (a.unit.app (hoObj (structureSheaf D.stack))) := by
  obtain ⟨Z, ζ', i, e, hi, he, hei⟩ :=
    exists_isAffineQuotient_of_retraction D.isClassifyingStack hηM hD.comp_eq D.isInduced_ofLevi
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass D.isClassifyingStack
  obtain ⟨E, hE⟩ := exists_sheafClass_eq
    (c (inDegreeZero (functionComodule (invariantCoaction ι))))
  obtain ⟨α, hα⟩ := hi.exists_functions D.isClassifyingStack (hE ▸ hc _)
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := (isStableCategory_qcoh BM).quasicategory
  have := (isStableCategory_qcoh Z).quasicategory
  have : (inverseImage e).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_of_isEquivalence e he)
  have h : inverseImage i ⋙ inverseImage e = inverseImage D.ofLevi := by
    rw [← hei]
    exact ((congrArg _ (underlyingPullback_comp e i)).trans (StableHomotopy.map_comp _ _)).symm
  obtain ⟨β, hβ⟩ := exists_couniversal_of_comp_equivalence (F := inverseImage i)
    (G := inverseImage e) (eqToIso h) (eqToIso (sheafPullback_unitSheaf e)) hα
  obtain ⟨R, a, -⟩ :=
    exists_adjunction_of_isAffineMorphism (hi.isAffineMorphism D.isClassifyingStack)
  let a' := (a.comp (inverseImage e).asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso h)
  obtain ⟨J, V, w, v, hv, h'⟩ :=
    exists_trW_unit_of_functions hD hηM D (hE ▸ hc _) hβ a'
  exact ⟨J, V, w, v, hv, _, a', h'⟩

end SatakeTheory.MainEquivalence
