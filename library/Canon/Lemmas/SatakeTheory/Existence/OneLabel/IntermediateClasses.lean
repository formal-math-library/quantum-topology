import Canon.Lemmas.Algebra.Homology.DerivedCategory.TwoDegrees
import Canon.Lemmas.LanglandsSatake.CriticalDegree
import Canon.Lemmas.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.LanglandsSatake.Pinning.ChartExtension
import Canon.Lemmas.LanglandsSatake.Pinning.ChartLine
import Canon.Lemmas.LanglandsSatake.Pinning.DeltaSocle
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaCount
import Canon.Lemmas.SatakeTheory.Existence.Values.LowestCohomology
import Canon.Lemmas.SatakeTheory.ExtensionByZero.InverseImage
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.SupportedPart
import Canon.Lemmas.SatakeTheory.PinningPart2.SupportedInjective
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness

/-!
# De Rham classes of intermediate extensions

Let `M` be the intermediate extension of the structure sheaf of an irreducible subvariety of
codimension `q` of a smooth variety. On a chart where `M` is a delta module the generator of its
socle is a class of degree `q` of the functions with values in `M`. It extends to the whole variety:
the rest `D` of the closure has codimension greater than `q` and `M` has no submodule there, so the
part of `M` supported on `D` begins in degree one and receives nothing in degree `q + 1`.

## Main results

* `SatakeTheory.exists_ext_supported_ne_zero_of_delta`: the class of a delta module.
* `SatakeTheory.subsingleton_ext_extendByZero_of_supported`: the vanishing on a small closed subset.
* `SatakeTheory.exists_ext_ne_zero_codimension`: the class, in the degree of the codimension.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry LanglandsStatement LanglandsSatake ClassicalLanglands.ProperComparison Opposite

open ClassicalLanglands hiding sectionsAt
open Semipurity

open scoped ModuleCat

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra operatorsRing sectionOperatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Delta

variable [CharZero k] {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- A module with a coordinate socle of codimension `q` has a non-zero class of degree `q`, that of
the generator of the socle. -/
theorem exists_ext_sections_ne_zero_of_socle
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
    {q : ℕ} (e : Fin q ↪ Fin n)
    {L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (hnil : ∀ j (ℓ : L), ∃ a : ℕ, functionOperators X U (c.coord (e j)) ^ a • ℓ = 0)
    {ε : L} (hε : ε ≠ 0) (hann : ∀ a, functionOperators X U a • ε = 0 ↔
      a ∈ Ideal.span (Set.range fun j => c.coord (e j)))
    (hker : ∀ ℓ : L, (∀ j, functionOperators X U (c.coord (e j)) • ℓ = 0) →
      ∃ a, ℓ = functionOperators X U a • ε)
    (hop : ∀ i, i ∉ Set.range e → (chartDifferentialFrame hU c).op i • ε = 0) :
    ∃ z : Ext.{u} ((sectionsAt U).obj (structureModule X)) L q, z ≠ 0 := by
  obtain ⟨hq, σ, hσ, hσ'⟩ := exists_perm_castLE e
  let Φ : DifferentialFrame Γ(X.left, U)
    ((differentialOperatorSheaf X).obj.obj (op U)) n := chartDifferentialFrame hU c
  obtain ⟨hgen, hone⟩ := structureModule_trivialConnection hU c
  obtain ⟨K, b, d, hd, ⟨hsurj, hbker, hbreg⟩, -, hbψ, -⟩ :=
    exists_socleProjection hU c e hnil hann hker hq σ hσ
  let d' : Fin n → Module.End k L := fun i => operatorEnd L (Φ.op i)
  have hdd : ∀ j, d' (σ (Fin.castLE hq j)) = d j := fun j =>
    LinearMap.ext fun ℓ => (hd j ℓ).symm
  obtain ⟨-, τ, -, hτr⟩ := ext_trivialConnection (k := k) Φ hgen hone σ hq L b d'
    (fun _ _ => rfl) hsurj (by simpa only [hdd] using hbker)
    (fun j ℓ h => by simp only [hdd] at h ⊢; exact hbreg j ℓ h)
  obtain ⟨z, hz⟩ := (hτr (b ε)).2 ⟨ε, rfl, fun l hl => by rw [hop _ (hσ' l hl), map_zero]⟩
  refine ⟨z, fun h => hε ?_⟩
  have h0 : (b ε : L) = ε := by simpa using hbψ 1
  rw [← h0, ← hz, h, map_zero, Submodule.coe_zero]

/-- **The class of a delta module**, in the degree of its codimension. -/
theorem exists_ext_supported_ne_zero_of_delta [Smooth X.hom] (S : Set (Fin n))
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
    (E : IsDeltaOn A hU c S) (hS : Ideal.span (c.coord '' S) ≠ ⊤) :
    ∃ z : Ext.{u} (sectionsSupportedIn (structureModule X) U) A S.ncard, z ≠ 0 := by
  classical
  obtain ⟨E⟩ := E
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  let e : Fin S.ncard ↪ Fin n := (Fintype.equivFinOfCardEq
    (Set.fintypeCard_eq_ncard S)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heS : Set.range e = S := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Subtype.coe_prop _,
      fun hi => ⟨Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S) ⟨i, hi⟩, by simp [e]⟩⟩
  obtain ⟨ε, -, -, hnil, hann, hker, hop⟩ := exists_deltaSocle hU c E
  have hε : ε ≠ 0 := fun h => hS ((Ideal.eq_top_iff_one _).2 ((hann 1).1 (by rw [h, smul_zero])))
  obtain ⟨F⟩ := nonempty_linearEquiv_ext_supported hU hA
    (isChartModule_structureModule hU) S.ncard
  obtain ⟨z, hz⟩ := exists_ext_sections_ne_zero_of_socle hU c e (L := (sectionsAt U).obj A)
    (fun j ℓ => hnil _ (heS.subset ⟨j, rfl⟩) ℓ) hε
    (by rw [Set.range_comp', heS]; exact hann)
    (fun ℓ h => hker ℓ fun i hi => by obtain ⟨j, rfl⟩ := heS.symm ▸ hi; exact h j)
    fun i hi => by
      have h : (differentialFrameOn X hU c).op i • ε = 0 := by simpa using hop i (heS ▸ hi) 1
      exact h
  exact ⟨F.symm z, fun h => hz (by simpa using h)⟩

end Delta

section Supports

/-- A non-zero map from a quasi-coherent module to a simple one is an epimorphism. -/
theorem epi_of_isSimpleDModule {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsSimpleDModule M) (hN : isQuasicoherentDModule X N) {f : N ⟶ M} (hf : f ≠ 0) :
    Epi f := by
  obtain ⟨hMq, hS⟩ := hM
  let f' : (⟨N, hN⟩ : DModule X) ⟶ ⟨M, hMq⟩ := ObjectProperty.homMk f
  have : Epi f' := epi_of_nonzero_to_simple fun h0 => hf congr(($h0).hom)
  exact inferInstanceAs (Epi ((isQuasicoherentDModule X).ι.map f'))

/-- Classes with values in a module living on a closed subset extend along the maps that are
isomorphisms at its points. -/
theorem exists_mk₀_comp_eq_of_stalks {K : Set X.left} (hK : IsClosed K)
    {M F G : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ x, x ∉ K → IsZero ((SheafOfModules.stalkAb _ x).obj M)) (f : F ⟶ G)
    (hf : ∀ x ∈ K, IsIso ((SheafOfModules.stalkAb _ x).map f)) {q : ℕ} (z : Ext.{u} F M q) :
    ∃ z' : Ext.{u} G M q, (Ext.mk₀ f).comp z' (zero_add q) = z := by
  have := isIso_restrictToClosed hK hM
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hK.isLocallyClosed
  let E := extendByZero (R := differentialOperatorSheaf X) hK.isLocallyClosed
  have : IsIso (E.map f) := SheafOfModules.isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ K
    · have := hf x hx
      exact IsIso.of_isIso_fac_right (stalkExtendByZeroIso_naturality hK.isLocallyClosed f hx)
    · exact isIso_of_source_target_iso_zero _
        (isZero_stalkAb_extendByZero hK.isLocallyClosed _ hx).isoZero
        (isZero_stalkAb_extendByZero hK.isLocallyClosed _ hx).isoZero
  have h : f ≫ restrictToClosed G hK ≫ inv (E.map f) = restrictToClosed F hK := by
    rw [← Category.assoc, restrictToClosed_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨(Ext.mk₀ (restrictToClosed G hK ≫ inv (E.map f))).comp
    ((z.mapExactFunctor E).comp (Ext.mk₀ (inv (restrictToClosed M hK))) (add_zero q))
      (zero_add q), ?_⟩
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.comp_assoc_of_third_deg_zero,
    ← CupTransfer.comp_mk₀_restrictToClosed]
  simp

/-- The part of a module supported on a closed subset begins in degree one if the module has no
submodule there. -/
theorem isGE_of_supportedOn
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] {D : Set X.left}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {T : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (e : T ⟶ (singleFunctor _ 0).obj M) (hT : CupTransfer.supportedOn D T)
    (he : ∀ P, CupTransfer.supportedOn D P → Function.Injective fun f : P ⟶ T => f ≫ e)
    (hM : ∀ H, Nonempty (H ≅ (homologyFunctor _ 0).obj T) → ∀ f : H ⟶ M, f = 0) : T.IsGE 1 := by
  let t : Triangulated.TStructure
    (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) := TStructure.t
  have h₀ : T.IsGE 0 := by
    refine (t.isGE_iff_isZero_truncLT_obj 0 T).2 ((IsZero.iff_id_eq_zero _).2 ?_)
    refine t.to_truncLT_obj_ext (n := 0) ?_
    refine ((Category.id_comp _).trans (he _ (fun i x hx => ?_) ?_)).trans zero_comp.symm
    · have h₁ : ((t.truncLT 0).obj T).IsLE (-1) := t.isLE_truncLT_obj T 0 (-1)
      have h₃ : ((t.truncGE 0).obj T).IsGE 0 := t.isGE_truncGE_obj T 0 0
      rcases lt_or_ge i 0 with hi | hi
      · obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero (t.triangleLTGE_distinguished 0 T) (n := i)
          (isZero_of_isGE _ 0 i hi (hX := h₃)) (isZero_of_isGE _ 0 (i - 1) (by omega) (hX := h₃))
        exact (hT i x hx).of_iso ((SheafOfModules.stalkAb _ x).mapIso u)
      · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isLE _ (-1) i (by omega))
    · exact (t.zero_of_isLE_of_isGE _ (-1) 0 (by omega) (t.isLE_truncLT_obj T 0 (-1))
        (inferInstanceAs (((singleFunctor _ 0).obj M).IsGE 0))).trans zero_comp.symm
  obtain ⟨H, τ, ⟨eH⟩, hτ⟩ := exists_lowestCohomology T 0
  obtain ⟨f, hf⟩ := (singleFunctor _ 0).map_surjective (τ ≫ e)
  have hτ0 : τ = 0 := he _ (fun i x hx => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isGE _ 0 i hi)
    · exact (hT 0 x hx).of_iso ((SheafOfModules.stalkAb _ x).mapIso
        ((singleFunctorCompHomologyFunctorIso _ 0).app H ≪≫ eH))
    · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isLE _ 0 i hi))
    (hf.symm.trans ((congrArg _ (hM H ⟨eH⟩ f)).trans
      ((Functor.map_zero _ _ _).trans zero_comp.symm)))
  have hz : IsZero ((singleFunctor _ 0).obj H) :=
    (IsZero.iff_id_eq_zero _).2 (hτ (𝟙 _) (by rw [hτ0, comp_zero]))
  refine (isGE_iff _ _).2 fun i hi => ?_
  obtain rfl | hi : i = 0 ∨ i < 0 := by omega
  · exact ((homologyFunctor _ 0).map_isZero hz).of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app H ≪≫ eH).symm
  · exact isZero_of_isGE _ 0 i hi

variable [CharZero k] [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

/-- **The supported part.** Maps from complexes living on a closed subset to a holonomic complex
factor uniquely through a holonomic complex living there. -/
theorem exists_supportedPart_of_isSeparated
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {D : Set X.left} (hD : IsClosed D)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) :
    ∃ (T : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (ε : T ⟶ N),
      holonomicComplexes X T ∧ CupTransfer.supportedOn D T ∧
      ∀ P, CupTransfer.supportedOn D P → Function.Bijective fun f : P ⟶ T => f ≫ ε := by
  obtain ⟨Z, rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  let E : Closeds Z.obj.left := ⟨D, hD⟩
  let h : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing ⟨Dᶜ, hD.isOpen_compl⟩ (differentialOperatorSheaf Z.obj))) := h
  exact ⟨_, (derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N,
    holonomicComplexes_derivedSupportedSections E hN,
    (CupTransfer.supportOutside_iff_supportedOn hD _).1
      (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) N),
    fun P hP => bijective_comp_derivedSupportedSectionsι
      ((CupTransfer.supportOutside_iff_supportedOn hD P).2 hP) N⟩

variable [IsAlgClosed k]

/-- **No classes on a small closed subset.** Up to the codimension of a closed subset its functions
have no classes with values in a module without submodules there. -/
theorem subsingleton_ext_extendByZero_of_supported {D : Set X.left} (hD : IsClosed D) {n e : ℕ}
    (hDn : D ⊆ dimensionLocus X n) (hdim : topologicalKrullDim D ≤ (e : ℕ))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hMD : ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule N →
      (∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb _ x).obj N)) → ∀ f : N ⟶ M, f = 0) {q : ℕ}
    (hq : q + e ≤ n) : Subsingleton
      (Ext.{u} ((extendByZero hD.isLocallyClosed).obj (structureModuleOfDim X n)) M q) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨T, ε, ⟨hTb, hhom⟩, hTD, hbij⟩ := exists_supportedPart_of_isSeparated hD
    (holonomicComplexes_of_module hM)
  have hge : T.IsGE 1 := isGE_of_supportedOn ε hTD (fun P hP => (hbij P hP).1) fun H ⟨i⟩ f =>
    hMD H (ObjectProperty.prop_of_iso _ i.symm (hhom 0)) (fun x hx =>
      (hTD 0 x hx).of_iso ((SheafOfModules.stalkAb _ x).mapIso i)) f
  obtain ⟨-, b, hb⟩ := id hTb
  have hA := CupTransfer.supportedOn_single_extendByZero hD (structureModuleOfDim X n)
  let adj := (shiftEquiv' (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (-(q : ℤ)) q (neg_add_cancel _)).toAdjunction
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨g, hg⟩ := (hbij _ (CupTransfer.supportedOn_shift hD hA (-(q : ℤ)))).2
    ((adj.homEquiv _ _).symm y.hom)
  have hy : adj.homEquiv _ T g ≫ ε⟦(q : ℤ)⟧' = y.hom :=
    (adj.homEquiv_naturality_right g ε).symm.trans
      ((congrArg _ hg).trans ((adj.homEquiv _ _).apply_symm_apply _))
  have h0 : adj.homEquiv _ T g = 0 := by
    refine CupTransfer.eq_zero_of_restrictToClosed_comp hD
      (TStructure.t.bounded.le_shift (q : ℤ) _ hTb) (CupTransfer.supportedOn_shift hD hTD _) _ ?_
    refine (subsingleton_hom_shift_of_forall_homology _ hge hb fun i hi => ?_).elim _ _
    rcases lt_or_ge ((q : ℤ) - i) 0 with h | h
    · exact subsingleton_hom_shift_of_neg (structureModuleOfDim X n) _ h
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h
      have := subsingleton_ext_structureModuleOfDim_of_supported hD hDn hdim (hhom i) (hTD i)
        (q := r) (by omega)
      rw [hr]
      exact (Ext.homEquiv (X := structureModuleOfDim X n) (n := r)
        (Y := (homologyFunctor _ i).obj T)).symm.subsingleton
  exact Ext.ext ((hy.symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)).trans
    (Ext.zero_hom _ _ _).symm)

/-- **The intermediate extension of an irreducible subvariety has a non-zero class** in the degree
of its codimension. -/
theorem exists_ext_ne_zero_codimension
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}
    (hY : IsLocallyClosed Y) (hYi : IsIrreducible Y)
    (hM : IsIntermediateExtensionOfStructure X Y M) :
    ∃ (n d q : ℕ) (z : Ext.{u} (structureModule X) M q), z ≠ 0 ∧ closure Y ⊆ dimensionLocus X n ∧
      topologicalKrullDim (closure Y) ≤ d ∧ q + d ≤ n := by
  -- a chart at the generic point
  let η := hYi.closure.genericPoint
  have hη : closure {η} = closure Y :=
    (hYi.closure.isGenericPoint_genericPoint isClosed_closure).def
  have hηY : η ∈ Y := coborder_inter_closure.subset ⟨by
    obtain ⟨y, hy⟩ := hYi.nonempty
    exact (specializes_iff_mem_closure.2 (hη.ge (subset_closure hy))).mem_open
      hY.isOpen_coborder (subset_coborder hy), hη ▸ subset_closure rfl⟩
  obtain ⟨V, hV, n, c, S, hηV, hiff, E⟩ :=
    (isIntermediateExtensionOfStructure_iff.1 hM).2.2.2 η hηY
  have hηS := (hiff η hηV).1 hηY
  have : Algebra.Smooth k Γ(X.left, V) := smooth_sections (k := k) hV
  have hVn : V ≤ dimensionLocus X n := le_dimensionLocus_of_coordinateSystem hV c
  have hKn : closure Y ⊆ dimensionLocus X n := hη ▸ closure_minimal
    (Set.singleton_subset_iff.2 (hVn hηV)) (isClosed_dimensionLocus n)
  have hM₀ (x) (hx : x ∉ closure Y) : IsZero ((SheafOfModules.stalkAb _ x).obj M) :=
    isZero_stalkAb_of_isZeroOn (isZeroOn_of_isIntermediateExtension hM) hx
  have hMh := isHolonomic_of_isIntermediateExtension hM
  obtain ⟨z, hz⟩ := exists_ext_supported_ne_zero_of_delta hV c S
    (isQuasicoherent_of_isHolonomic hMh) E fun htop =>
    (hV.primeIdealOf ⟨η, hηV⟩).2.ne_top (eq_top_iff.2 (htop.symm.trans_le (Ideal.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact not_not.1 fun h =>
        hηS i hi ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hV ⟨η, hηV⟩ _).2 h)))))
  -- the dimension of the closure
  obtain ⟨g, hηg, c', m, e, -, hSe, heq, hI, -⟩ := exists_adapted_piece hV c hηV
    (Z := closure Y) (by rw [hη]) S hηS
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hSm : S.ncard ≤ m := (Set.ncard_le_ncard hSe).trans
    (by rw [Set.ncard_range_of_injective e.injective, Nat.card_fin])
  have hdimY : topologicalKrullDim (closure Y) ≤ ((n - m : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_inter_of_isOpen X.hom isClosed_closure hYi.closure
      (X.left.basicOpen g).isOpen ⟨η, hη.subset (subset_closure rfl), hηg⟩).trans (by
        rw [Set.inter_comm, heq]
        exact topologicalKrullDim_coordinateSubspace_le (hV.basicOpen g) c' e hI)
  -- the rest of the closure is small
  let D : Set X.left := closure Y \ V
  have hD : IsClosed D := isClosed_closure.sdiff V.isOpen
  have hsub : Subsingleton (Ext.{u} ((extendByZero hD.isLocallyClosed).obj
      (structureModuleOfDim X n)) M (S.ncard + 1)) := by
    rcases D.eq_empty_or_nonempty with h0 | hne
    · exact subsingleton_of_forall_eq 0 fun v => by
        rw [← Ext.mk₀_id_comp v, (isZero_extendByZero_of_empty hD.isLocallyClosed h0 _).eq_of_src
          (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
    obtain ⟨e', he', hdim⟩ := exists_topologicalKrullDim_lt (d := n - m) (R := D)
      (hη.subset (subset_closure rfl)) hη.ge hdimY V.isOpen hηV Set.sdiff_subset
      Set.disjoint_sdiff_left hne
    refine subsingleton_ext_extendByZero_of_supported hD (Set.sdiff_subset.trans hKn) hdim hMh
      (fun N hN hN₀ f => by_contra fun hf => ?_) (by omega)
    have := epi_of_isSimpleDModule (hM.isSimpleDModule hY hYi)
      (isQuasicoherent_of_isHolonomic hN) hf
    exact (hM.subset_of_isZeroOn hY hYi hD (isZeroOn_of_isZero_stalkAb fun x hx =>
      (hN₀ x hx).of_epi ((SheafOfModules.stalkAb _ x).map f)) hηY).2 hηV
  -- the class extends
  let O := structureModule X
  let g : sectionsSupportedIn O V ⟶ structureModuleOfDim X n := sectionsSupportedInOfLE O hVn
  have hS := shortExact_restrictToClosed hD (structureModuleOfDim X n)
  have := hS.mono_f
  let f := hS.exact.lift g (SheafOfModules.hom_ext_stalkAb fun x => by
    by_cases hx : x ∈ V
    · exact (isZero_stalkAb_extendByZero hD.isLocallyClosed _ fun h => h.2 hx).eq_of_tgt _ _
    · exact (isZero_stalkAb_sectionsSupportedIn O hx).eq_of_src _ _)
  have hfg : f ≫ sectionsSupportedInι _ (exteriorOpens D) = g := hS.exact.lift_f _ _
  obtain ⟨z₁, rfl⟩ := exists_mk₀_comp_eq_of_stalks isClosed_closure hM₀ f (fun x hx => by
    by_cases hxV : x ∈ V
    · have h₁ := isIso_stalkAb_sectionsSupportedInι (structureModuleOfDim X n)
        (U := exteriorOpens D) (x := x) fun h => (hD.closure_eq.subset h).2 hxV
      have h₂ := isIso_stalkAb_sectionsSupportedInι O (hVn hxV)
      have h₃ := isIso_stalkAb_sectionsSupportedInι O hxV
      have h : IsIso ((SheafOfModules.stalkAb _ x).map (sectionsSupportedInι _ (exteriorOpens D) ≫
          sectionsSupportedInι O (dimensionLocus X n))) := by
        rw [Functor.map_comp]
        infer_instance
      exact IsIso.of_isIso_fac_right (((SheafOfModules.stalkAb _ x).map_comp _ _).symm.trans
        (congrArg _ (by rw [← Category.assoc, hfg, sectionsSupportedInOfLE_ι])))
    · exact isIso_of_source_target_iso_zero _ (isZero_stalkAb_sectionsSupportedIn O hxV).isoZero
        (isZero_stalkAb_sectionsSupportedIn _ (U := exteriorOpens D)
          fun h => h (subset_closure ⟨hx, hxV⟩)).isoZero) z
  obtain ⟨z₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS M z₁ (add_comm 1 _) (hsub.elim _ _)
  obtain ⟨z₃, rfl⟩ := exists_mk₀_comp_eq_of_stalks isClosed_closure hM₀
    (sectionsSupportedInι O (dimensionLocus X n))
    (fun x hx => isIso_stalkAb_sectionsSupportedInι O (hKn hx)) z₂
  exact ⟨n, n - m, _, z₃, fun h => hz (by rw [h, Ext.comp_zero, Ext.comp_zero, Ext.comp_zero]),
    hKn, hdimY, by omega⟩

/-- **The intermediate extension of an irreducible subvariety has a non-zero class.** -/
theorem exists_ext_ne_zero_of_isIntermediateExtension
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}
    (hY : IsLocallyClosed Y) (hYi : IsIrreducible Y)
    (hM : IsIntermediateExtensionOfStructure X Y M) :
    ∃ (q : ℕ) (z : Ext.{u} (structureModule X) M q), z ≠ 0 := by
  obtain ⟨-, -, q, z, hz, -⟩ := exists_ext_ne_zero_codimension hY hYi hM
  exact ⟨q, z, hz⟩

end Supports

end SatakeTheory

end
