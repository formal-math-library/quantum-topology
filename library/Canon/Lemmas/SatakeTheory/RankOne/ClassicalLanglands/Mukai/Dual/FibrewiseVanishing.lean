import Canon.Lemmas.ClassicalLanglands.Mukai.PointSupportLocal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincareModel
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Vanishing of cohomology on the fibres of a product

Let `M` be an invertible module on `A × Y`, for `A` and `Y` proper over an algebraically closed
field `k`. Over an affine open `U` of one factor the cohomology of `M` vanishes if and only if
it vanishes on every fibre over a rational point of `U`: the Čech complex is then exact modulo
each maximal ideal, and conversely exactness of a bounded complex of flat modules survives
extension of scalars. If all fibres `A × y` are acyclic, and all fibres `a × Y` with `a` outside
a finite set contained in an affine open, then the Mayer–Vietoris sequence makes all fibres
`a × Y` acyclic. This is how the vanishing of the cohomology of the Poincaré bundle on one factor
passes to the other (Mumford, Abelian varieties, §13).

## Main results

* `AlgebraicGeometry.forall_openCohomology_snd_preimage_eq_zero_iff`
* `AlgebraicGeometry.forall_openCohomology_fibre_eq_zero`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite Limits
  ModuleCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Restriction along an open immersion preserves finite limits. -/
lemma preservesFiniteLimits_restrictFunctor (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (Modules.restrictFunctor j) := by
  have : PreservesFiniteLimits (toPresheaf Y) := inferInstance
  have : PreservesFiniteLimits ((Functor.whiskeringLeft X.Opensᵒᵖ Y.Opensᵒᵖ Ab.{u}).obj
      j.opensFunctor.op) := inferInstance
  have : PreservesFiniteLimits (toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ Ab.{u}).obj
      j.opensFunctor.op) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits (Modules.restrictFunctor j ⋙ toPresheaf X) :=
    preservesFiniteLimits_of_natIso (Iso.refl (toPresheaf Y ⋙
      (Functor.whiskeringLeft _ _ Ab.{u}).obj j.opensFunctor.op) :
        toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ Ab.{u}).obj j.opensFunctor.op ≅
          Modules.restrictFunctor j ⋙ toPresheaf X)
  have : ReflectsFiniteLimits (toPresheaf X) :=
    ⟨fun _ _ _ ↦ reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  exact preservesFiniteLimits_of_reflects_of_preserves _ (toPresheaf X)

/-- The cohomology in degree zero over an open vanishes exactly when the sections do. -/
lemma forall_openCohomology_zero_eq_zero_iff {U : X.Opens} {M : X.Modules} :
    (∀ α : openCohomology U M 0, α = 0) ↔ ∀ s : Γ(M, U), s = 0 := by
  refine ⟨fun h s ↦ (freeOpenEquiv U M).symm.injective ((Abelian.Ext.mk₀_bijective _ _).1 ?_),
    fun h α ↦ ?_⟩
  · exact (h _).trans (by rw [map_zero, Abelian.Ext.mk₀_zero])
  · obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ α
    rw [openCohomologyMk₀, h s, map_zero, Abelian.Ext.mk₀_zero]

/-- Vanishing of cohomology depends on the module up to isomorphism only. -/
lemma forall_openCohomology_eq_zero_of_iso {U : X.Opens} {M N : X.Modules} (e : M ≅ N) {n : ℕ}
    (h : ∀ α : openCohomology U M n, α = 0) (α : openCohomology U N n) : α = 0 := by
  rw [← Abelian.Ext.comp_mk₀_id α, ← e.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero, h (α.comp _ _), Abelian.Ext.zero_comp]

/-- The cohomology over an open in the image of an open immersion can be computed on its
source. -/
theorem forall_openCohomology_image_eq_zero_iff (j : X ⟶ Y) [IsOpenImmersion j] (V : X.Opens)
    (n : ℕ) (M : Y.Modules) :
    (∀ α : openCohomology (j ''ᵁ V) M n, α = 0) ↔
      ∀ α : openCohomology V (M.restrict j) n, α = 0 := by
  have := preservesFiniteLimits_restrictFunctor j
  have : (Modules.restrictFunctor j).Additive := Functor.additive_of_preserves_binary_products _
  have hflasque {N : Y.Modules} (hN : N.IsFlasque) : (N.restrict j).IsFlasque :=
    fun _ _ h ↦ hN (j.image_mono h)
  have hS (N : Y.Modules) : ((injectiveEmbedding N).map (Modules.restrictFunctor j)).ShortExact :=
    (injectiveEmbedding_shortExact N).map_of_exact (Modules.restrictFunctor j)
  have hI (N : Y.Modules) : ((injectiveEmbedding N).map (Modules.restrictFunctor j)).X₂.IsAcyclicOn
    V :=
    (hflasque (isFlasque_of_injective (Injective.under N))).isAcyclicOn V
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    match n with
    | 0 =>
      rw [forall_openCohomology_zero_eq_zero_iff, forall_openCohomology_zero_eq_zero_iff]
      rfl
    | 1 =>
      exact (forall_openCohomology_one_eq_zero_iff (injectiveEmbedding_shortExact M)
        (isAcyclicOn_of_injective _ _)).trans
          (forall_openCohomology_one_eq_zero_iff (hS M) (hI M)).symm
    | m + 2 =>
      exact ((forall_openCohomology_succ_eq_zero_iff (injectiveEmbedding_shortExact M)
        (isAcyclicOn_of_injective _ _) m).trans (ih (m + 1) (by omega) _)).trans
          (forall_openCohomology_succ_eq_zero_iff (hS M) (hI M) m).symm

/-- Cohomology on the image of an open immersion vanishes exactly when that of the pullback to
its source does. -/
theorem forall_openCohomology_opensRange_eq_zero_iff (j : X ⟶ Y) [IsOpenImmersion j] (n : ℕ)
    (M : Y.Modules) :
    (∀ α : openCohomology j.opensRange M n, α = 0) ↔
      ∀ α : openCohomology (⊤ : X.Opens) ((Modules.pullback j).obj M) n, α = 0 := by
  rw [← Scheme.Hom.image_top_eq_opensRange, forall_openCohomology_image_eq_zero_iff]
  exact ⟨forall_openCohomology_eq_zero_of_iso ((restrictFunctorIsoPullback j).app M),
    forall_openCohomology_eq_zero_of_iso ((restrictFunctorIsoPullback j).app M).symm⟩

/-- If the cohomology vanishes on the union and on the intersection of two opens, it vanishes on
each of them. -/
lemma openCohomology_eq_zero_of_sup_of_inf {V W : X.Opens} {M : X.Modules} {n : ℕ}
    (hVW : ∀ α : openCohomology (V ⊔ W) M n, α = 0)
    (hinf : ∀ α : openCohomology (V ⊓ W) M n, α = 0) (α : openCohomology V M n) : α = 0 := by
  obtain ⟨γ, hγ⟩ := Abelian.Ext.contravariant_sequence_exact₂ (mayerVietoris_shortExact V W) M
    ((Abelian.Ext.mk₀ (biprod.fst : freeOpen V ⊞ freeOpen W ⟶ _)).comp α (zero_add n)) (hinf _)
  have h := congrArg
    (fun β ↦ (Abelian.Ext.mk₀ (biprod.inl : freeOpen V ⟶ freeOpen V ⊞ freeOpen W)).comp β
      (zero_add n)) hγ
  simpa [hVW γ] using h.symm

/-- The cohomology over the preimage of a quasi-compact open of a separated scheme vanishes if it
vanishes over the preimages of the affine opens in it. -/
lemma forall_openCohomology_preimage_eq_zero_of_affine [Y.IsSeparated] (f : X ⟶ Y) {M : X.Modules}
    {O : Y.Opens} (hO : IsCompact (O : Set Y))
    (h : ∀ U : Y.Opens, IsAffineOpen U → U ≤ O →
      ∀ (n : ℕ) (α : openCohomology (f ⁻¹ᵁ U) M n), α = 0)
    (n : ℕ) (α : openCohomology (f ⁻¹ᵁ O) M n) : α = 0 := by
  obtain ⟨s, hs, hsO⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.1 hO
  let S := hs.toFinset
  have hle (U : Y.affineOpens) (hU : U ∈ S) : (U : Y.Opens) ≤ O :=
    hsO ▸ le_iSup₂ (f := fun (V : Y.affineOpens) (_ : V ∈ s) ↦ (V : Y.Opens)) U
      (hs.mem_toFinset.1 hU)
  have hcov : f ⁻¹ᵁ O = S.attach.sup fun U ↦ f ⁻¹ᵁ (U.1 : Y.Opens) := by
    refine le_antisymm (fun x hx ↦ ?_) (Finset.sup_le fun U _ ↦ f.preimage_mono (hle _ U.2))
    have hx' : f x ∈ O := hx
    rw [hsO] at hx'
    simp only [Opens.mem_iSup] at hx'
    obtain ⟨U, hU, hxU⟩ := hx'
    exact Finset.le_sup (f := fun U : S ↦ f ⁻¹ᵁ (U.1 : Y.Opens))
      (Finset.mem_attach S ⟨U, hs.mem_toFinset.2 hU⟩) hxU
  revert α
  rw [hcov]
  intro α
  exact eq_zero_of_forall_res_finset_sup_eq_zero
    (P := fun D ↦ ∃ U : Y.Opens, IsAffineOpen U ∧ U ≤ O ∧ D = f ⁻¹ᵁ U)
    (fun D D' ⟨U, hU, hUO, hD⟩ ⟨U', hU', _, hD'⟩ ↦
      ⟨U ⊓ U', hU.inf hU', inf_le_left.trans hUO, by
        rw [hD, hD', Scheme.Hom.preimage_inf]⟩)
    (N := n) (fun D ⟨U, hU, hUO, hD⟩ q _ ↦ hD ▸ h U hU hUO q) _
    (fun U ↦ ⟨_, U.1.2, hle _ U.2, rfl⟩) S.attach le_rfl α
    fun U _ ↦ h _ U.1.2 (hle _ U.2) n _

section Affine

variable {R : CommRingCat.{u}} (f : X ⟶ Spec R) {ι : Type} [LinearOrder ι] [Fintype ι]
  {U : ι → X.Opens} (M : X.Modules)

/-- A quasi-coherent module with exact Čech complex has no cohomology. -/
theorem openCohomology_top_eq_zero_of_exactAt_cechModuleComplex [X.IsSeparated]
    [M.IsQuasicoherent] (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (h : ∀ i : ℤ, (cechModuleComplex f U M).ExactAt i) (n : ℕ)
    (α : openCohomology (⊤ : X.Opens) M n) : α = 0 := by
  revert α
  cases n with
  | zero =>
    refine forall_openCohomology_zero_eq_zero_iff.2 fun s ↦ ?_
    obtain ⟨e, -, -⟩ := exists_equiv_cechModuleComplex_cocycles f U M hU
    have h0 := h 0
    rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h0
    have := ModuleCat.subsingleton_of_isZero
      ((cechModuleComplex f U M).isZero_of_isStrictlyGE 0 (-1) (by norm_num))
    obtain ⟨x, hx⟩ := e.surjective s
    obtain ⟨w, hw⟩ := h0 x.1 (LinearMap.mem_ker.1 x.2)
    rw [← hx, show x = 0 from Subtype.ext (hw.symm.trans
      ((congrArg _ (Subsingleton.elim (α := (cechModuleComplex f U M).X (-1)) w 0)).trans
        (map_zero _))), map_zero]
  | succ n =>
    have hterm (k : ℕ) : ((cechComplex U M).X k).IsAcyclicOn ⊤ :=
      isAcyclicOn_pi fun s : FinsetComplex.Simplex ι k ↦ by
        have hs := isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega : 0 < s.1.card))
        exact isAcyclicOn_extendOpen hs M (by simpa using hs)
    have := (exact_cechAugmentation M hU).2
    refine (forall_openCohomology_eq_zero_iff (cechAugmentation U M)
      (cechAugmentation_comp_d U M) (exact_cechAugmentation M hU).1 (exact_cechComplex M hU)
      hterm n).2 ?_
    have hS := (HomologicalComplex.extend_exactAt_iff
      (((sectionsFunctor f).mapHomologicalComplex _).obj (cechComplex U M))
      ComplexShape.embeddingUpNat rfl).1
        ((h ((n + 1 : ℕ) : ℤ)).of_iso
          ((HomologicalComplex.mapExtendIso (sectionsFunctor f) (cechComplex U M)
            ComplexShape.embeddingUpNat).symm ≪≫ sectionsCechIso f U M).symm)
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hS
    exact fun x hx ↦ hS x hx

variable {M} [IsProper f] [Flat f] [IsNoetherianRing R] (hM : M.IsInvertible)

include hM in
/-- An invertible module on a flat proper family over an affine Noetherian base has no cohomology
if it has none on the closed fibres. -/
theorem openCohomology_top_eq_zero_of_forall_fibre
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ (X' : Scheme.{u}) (g : X' ⟶ X)
      (f' : X' ⟶ Spec (CommRingCat.of (R ⧸ m))),
      IsPullback g f' f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))) ∧
        ∀ (i : ℕ) (α : openCohomology (⊤ : X'.Opens) ((Modules.pullback g).obj M) i), α = 0)
    (n : ℕ) (α : openCohomology (⊤ : X.Opens) M n) : α = 0 := by
  have : X.IsSeparated := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := hM.isQuasicoherent
  obtain ⟨c, U, haff, hU⟩ := X.exists_finite_affine_cover
  have hflat := flat_cechModuleComplex f (hM.isFlatOverSpec f) haff
  obtain ⟨K, q, _, _, hK, _⟩ := CochainComplex.exists_finite_projective_quasiIso
    (Fintype.card (Fin c)) (cechModuleComplex f U M) hflat
    (finite_homology_cechModuleComplex f hM.coherent hU haff)
  have hKflat (i : ℤ) : Module.Flat R (K.X i) := by have := (hK i).2; infer_instance
  have := fun i ↦ (hK i).1
  have := fun i ↦ (hK i).2
  refine openCohomology_top_eq_zero_of_exactAt_cechModuleComplex f M hU haff (fun i ↦ ?_) n α
  rw [← exactAt_iff_of_quasiIsoAt q i,
    K.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro z hz
  refine CochainFamily.exact_of_exact_mod (fun i j ↦ (K.d i j).hom)
    (fun i j l _ _ x ↦ ConcreteCategory.congr_hom (K.d_comp_d i j l) x)
    (g := Fintype.card (Fin c))
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero
      (K.isZero_of_isStrictlyLE (Fintype.card (Fin c) : ℤ) i hi))
    (fun m hm a b d hab hbd z hz ↦
      CochainComplex.mem_range_sup_smul_of_exactAt_extendScalars hab hbd ?_ hz)
    (sub_add_cancel i 1) rfl hz
  obtain ⟨X', g, f', hsq, hfib⟩ := h m hm
  have := CochainComplex.quasiIso_map_extendScalars (Ideal.Quotient.mk m) q
    (Fintype.card (Fin c)) hKflat hflat
  refine (exactAt_iff_of_quasiIsoAt (((extendScalars.{u, u, u}
    (Ideal.Quotient.mk m)).mapHomologicalComplex _).map q) b).2 ?_
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine _)
  have : IsSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  have := isSeparated_of_spec f'
  have := (hM.pullback g).isQuasicoherent
  refine HomologicalComplex.ExactAt.of_iso ?_ (extendScalarsCechIso f hsq M haff).symm
  rcases lt_or_ge b 0 with hb | hb
  · exact exactAt_cechModuleComplex_of_neg f' _ hb
  obtain ⟨b, rfl⟩ : ∃ n : ℕ, (n : ℤ) = b := ⟨b.toNat, by omega⟩
  exact exactAt_cechModuleComplex_of_forall_openCohomology_eq_zero f' _
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top])
    (fun i ↦ (haff i).preimage g) (hfib b)

include hM in
omit [IsNoetherianRing R] in
/-- An invertible module on a flat proper family over an affine base without cohomology has none
after a change of base. -/
theorem openCohomology_top_pullback_eq_zero_of_forall_openCohomology_eq_zero
    (h : ∀ (i : ℕ) (α : openCohomology (⊤ : X.Opens) M i), α = 0) {R' : CommRingCat.{u}}
    {φ : R ⟶ R'} {X' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ Spec R'}
    (hsq : IsPullback g f' f (Spec.map φ)) (n : ℕ)
    (α : openCohomology (⊤ : X'.Opens) ((Modules.pullback g).obj M) n) : α = 0 := by
  have : X.IsSeparated := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := hM.isQuasicoherent
  obtain ⟨c, U, haff, hU⟩ := X.exists_finite_affine_cover
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine _)
  have : IsSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  have := isSeparated_of_spec f'
  have := (hM.pullback g).isQuasicoherent
  let C := cechModuleComplex f U M
  have hC (i : ℤ) : C.ExactAt i := by
    rcases lt_or_ge i 0 with hi | hi
    · exact exactAt_cechModuleComplex_of_neg f M hi
    obtain ⟨i, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, by omega⟩
    exact exactAt_cechModuleComplex_of_forall_openCohomology_eq_zero f M hU haff (h i)
  open scoped ZeroObject in
  let Z : CochainComplex (ModuleCat.{u} R) ℤ := 0
  have hZ (i : ℤ) : Z.ExactAt i :=
    .of_isZero (Functor.map_isZero (HomologicalComplex.eval _ _ i) (isZero_zero _))
  have : QuasiIso (0 : Z ⟶ C) := ⟨fun i ↦ (quasiIsoAt_iff_exactAt _ i (hZ i)).2 (hC i)⟩
  have hZX (i : ℤ) : IsZero (Z.X i) :=
    Functor.map_isZero (HomologicalComplex.eval _ _ i) (isZero_zero _)
  have : Z.IsStrictlyLE (Fintype.card (Fin c) : ℤ) :=
    (Z.isStrictlyLE_iff _).2 fun i _ ↦ hZX i
  have := CochainComplex.quasiIso_map_extendScalars φ.hom (0 : Z ⟶ C) (Fintype.card (Fin c))
    (fun i ↦ have := ModuleCat.subsingleton_of_isZero (hZX i); inferInstance)
    (flat_cechModuleComplex f (hM.isFlatOverSpec f) haff)
  refine openCohomology_top_eq_zero_of_exactAt_cechModuleComplex f' _
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top])
    (fun i ↦ (haff i).preimage g) (fun i ↦ ?_) n α
  exact ((exactAt_iff_of_quasiIsoAt (((extendScalars.{u, u, u}
    φ.hom).mapHomologicalComplex _).map (0 : Z ⟶ C)) i).1
      (.of_isZero (Functor.map_isZero (extendScalars.{u, u, u} φ.hom) (hZX i)))).of_iso
        (extendScalarsCechIso f hsq M haff)

end Affine

end Scheme.Modules

open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an affine open of the base, a family on a product has no cohomology exactly when its
fibres at the rational points of the open have none. -/
theorem forall_openCohomology_snd_preimage_eq_zero_iff
    (Y X : Over (Spec (CommRingCat.of k))) [IsProper Y.hom] [LocallyOfFiniteType X.hom]
    {M : (Y ⊗ X).left.Modules} (hM : M.IsInvertible) {U : X.left.Opens} (hU : IsAffineOpen U) :
    (∀ (i : ℕ) (α : openCohomology ((snd Y X).left ⁻¹ᵁ U) M i), α = 0) ↔
      ∀ x : 𝟙_ _ ⟶ X, x.left ⁻¹ᵁ U = ⊤ → ∀ (i : ℕ) (α : openCohomology (⊤ : Y.left.Opens)
        ((Scheme.Modules.pullback ((ρ_ Y).inv ≫ Y ◁ x).left).obj M) i), α = 0 := by
  let φ : CommRingCat.of k ⟶ Γ(X.left, U) := Spec.preimage (hU.fromSpec ≫ X.hom)
  have hφ : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  let : Algebra k Γ(X.left, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X.left, U) := hφ
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k Γ(X.left, U)
  let T := Over.mk (Spec.map φ)
  let t : T ⟶ X := Over.homMk hU.fromSpec (Spec.map_preimage _).symm
  let j : (Y ⊗ T).left ⟶ (Y ⊗ X).left := (Y ◁ t).left
  have hj : IsPullback j (snd Y T).left (snd Y X).left t.left :=
    ((FourierMukai.isPullback_snd_whiskerLeft Y t).flip).map (Over.forget _)
  have : IsOpenImmersion t.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have hrange : j.opensRange = (snd Y X).left ⁻¹ᵁ U := by
    refine Opens.ext ?_
    have h := Scheme.image_preimage_eq_of_isPullback hj.flip Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at h
    rw [Scheme.Hom.coe_opensRange, h]
    exact congrArg _ hU.range_fromSpec
  let f : (Y ⊗ T).left ⟶ Spec Γ(X.left, U) := (snd Y T).left
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd Y.hom (Spec.map φ)))
  have : Flat f := inferInstanceAs (Flat (pullback.snd Y.hom (Spec.map φ)))
  -- the fibres at rational points of the base
  have hfib (ψ : Γ(X.left, U) ⟶ CommRingCat.of k) (hψ : φ ≫ ψ = 𝟙 _) :
      Nonempty ((Scheme.Modules.pullback ((ρ_ Y).inv ≫ Y ◁ retractionPoint ψ hψ).left).obj
          ((Scheme.Modules.pullback j).obj M) ≅
        (Scheme.Modules.pullback ((ρ_ Y).inv ≫ Y ◁ (retractionPoint ψ hψ ≫ t)).left).obj M) :=
    ⟨(pullbackComp _ _).app _ ≪≫ (pullbackCongr (by
      simp only [j, ← Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc])).app _⟩
  rw [← hrange]
  refine (forall_congr' fun i ↦ forall_openCohomology_opensRange_eq_zero_iff j i M).trans ?_
  constructor
  · intro h x hx
    have hxU : Set.range x.left ⊆ Set.range hU.fromSpec := by
      rintro _ ⟨p, rfl⟩
      rw [hU.range_fromSpec]
      exact hx.ge (trivial : p ∈ (⊤ : (𝟙_ (Over (Spec (CommRingCat.of k)))).left.Opens))
    let ψ : Γ(X.left, U) ⟶ CommRingCat.of k :=
      Spec.preimage (IsOpenImmersion.lift hU.fromSpec x.left hxU)
    have hψ : φ ≫ ψ = 𝟙 _ := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_id,
        IsOpenImmersion.lift_fac_assoc]
      exact Over.w x)
    have hxt : retractionPoint ψ hψ ≫ t = x := Over.OverMorphism.ext (by
      simp [retractionPoint, t, ψ])
    obtain ⟨e, hsq⟩ := exists_isPullback_retractionPoint (A := Y) (φ := φ) ψ hψ
    obtain ⟨θ⟩ := hfib ψ hψ
    intro i
    rw [← hxt]
    exact forall_openCohomology_eq_zero_of_iso θ
      (openCohomology_top_pullback_eq_zero_of_forall_openCohomology_eq_zero f
        (hM.pullback j) h hsq i)
  · intro h
    refine openCohomology_top_eq_zero_of_forall_fibre f (hM.pullback j) fun m hm ↦ ?_
    obtain ⟨ψ, hψ, rfl⟩ := exists_retraction_of_isMaximal hφ m
    obtain ⟨e, hsq⟩ := exists_isPullback_retractionPoint (A := Y) (φ := φ) ψ hψ
    obtain ⟨θ⟩ := hfib ψ hψ
    refine ⟨_, _, _, hsq, fun i ↦ forall_openCohomology_eq_zero_of_iso θ.symm (h _ ?_ i)⟩
    refine top_le_iff.1 fun p _ ↦ ?_
    exact hU.range_fromSpec.le ⟨_, rfl⟩

/-- If a module on `A × Y` has no cohomology on the fibres `A × y`, and none on the fibres
`a × Y` with `a` outside a finite set of rational points contained in an affine open, then it has
none on any fibre `a × Y`. -/
theorem forall_openCohomology_fibre_eq_zero {A Y : Over (Spec (CommRingCat.of k))}
    [IsProper A.hom] [IsProper Y.hom] {M : (A ⊗ Y).left.Modules} (hM : M.IsInvertible)
    {F : Set (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A)} (hF : F.Finite) {E : A.left.Opens}
    (hE : IsAffineOpen E) (hFE : ∀ a ∈ F, a.left ⁻¹ᵁ E = ⊤)
    (hY : ∀ (y : 𝟙_ _ ⟶ Y) (i : ℕ) (α : openCohomology (⊤ : A.left.Opens)
      ((Scheme.Modules.pullback ((ρ_ A).inv ≫ A ◁ y).left).obj M) i), α = 0)
    (hA : ∀ a : 𝟙_ _ ⟶ A, a ∉ F → ∀ (i : ℕ) (α : openCohomology (⊤ : Y.left.Opens)
      ((Scheme.Modules.pullback ((λ_ Y).inv ≫ a ▷ Y).left).obj M) i), α = 0)
    (a : 𝟙_ _ ⟶ A) (i : ℕ) (α : openCohomology (⊤ : Y.left.Opens)
      ((Scheme.Modules.pullback ((λ_ Y).inv ≫ a ▷ Y).left).obj M) i) : α = 0 := by
  by_cases ha : a ∈ F
  swap
  · exact hA a ha i α
  let β : Y ⊗ A ≅ A ⊗ Y := β_ Y A
  let b : (Y ⊗ A).left ⟶ (A ⊗ Y).left := β.hom.left
  have : IsIso b := inferInstanceAs (IsIso ((Over.forget _).mapIso β).hom)
  let N := (Scheme.Modules.pullback b).obj M
  have hθ (a : 𝟙_ _ ⟶ A) :
      Nonempty ((Scheme.Modules.pullback ((ρ_ Y).inv ≫ Y ◁ a).left).obj N ≅
        (Scheme.Modules.pullback ((λ_ Y).inv ≫ a ▷ Y).left).obj M) :=
    ⟨(pullbackComp _ _).app _ ≪≫ (pullbackCongr (by
      simp only [b, β, ← Over.comp_left, Category.assoc, BraidedCategory.braiding_naturality_right,
        braiding_tensorUnit_right, Iso.inv_hom_id_assoc])).app _⟩
  have hswap (U : A.left.Opens) (n : ℕ) :
      (∀ α : openCohomology ((fst A Y).left ⁻¹ᵁ U) M n, α = 0) ↔
        ∀ α : openCohomology ((snd Y A).left ⁻¹ᵁ U) N n, α = 0 := by
    have hb : b ≫ (fst A Y).left = (snd Y A).left := by simp [b, β]
    rw [show (fst A Y).left ⁻¹ᵁ U = b ''ᵁ ((snd Y A).left ⁻¹ᵁ U) by
      rw [← hb, Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Hom.opensRange_of_isIso, top_inf_eq],
      forall_openCohomology_image_eq_zero_iff]
    exact ⟨forall_openCohomology_eq_zero_of_iso ((restrictFunctorIsoPullback b).app M),
      forall_openCohomology_eq_zero_of_iso ((restrictFunctorIsoPullback b).app M).symm⟩
  have : A.left.IsSeparated := isSeparated_of_spec A.hom
  have : Y.left.IsSeparated := isSeparated_of_spec Y.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : AlgebraicGeometry.IsNoetherian A.left := {}
  -- the complement of `F`
  let O : A.left.Opens := ⟨(⋃ a ∈ F, Set.range a.left)ᶜ,
    (hF.isClosed_biUnion fun a _ ↦ by
      have := isClosedImmersion_of_comp_eq_id A.hom a.left (Over.w a)
      exact a.left.isClosedEmbedding.isClosed_range).isOpen_compl⟩
  have hout (U : A.left.Opens) (hU : U ≤ O) (x : 𝟙_ _ ⟶ A) (hx : x.left ⁻¹ᵁ U = ⊤) : x ∉ F := by
    intro hxF
    let p : (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      (default : PrimeSpectrum k)
    exact hU (hx.ge (trivial : p ∈ (⊤ : Scheme.Opens _))) (Set.mem_biUnion hxF ⟨p, rfl⟩)
  have hO (O' : A.left.Opens) (hO' : O' ≤ O) (n : ℕ)
      (α : openCohomology ((fst A Y).left ⁻¹ᵁ O') M n) : α = 0 :=
    forall_openCohomology_preimage_eq_zero_of_affine _ (NoetherianSpace.isCompact _)
      (fun U hU hUO n ↦ (hswap U n).2 ((forall_openCohomology_snd_preimage_eq_zero_iff Y A
        (hM.pullback b) hU).2 (fun x hx j ↦
          forall_openCohomology_eq_zero_of_iso (hθ x).some.symm
            (hA x (hout U (hUO.trans hO') x hx) j)) n)) n α
  have htop (n : ℕ) (α : openCohomology (⊤ : (A ⊗ Y).left.Opens) M n) : α = 0 :=
    forall_openCohomology_preimage_eq_zero_of_affine (snd A Y).left (O := ⊤) isCompact_univ
      (fun U hU _ ↦ (forall_openCohomology_snd_preimage_eq_zero_iff A Y hM hU).2
        fun y _ ↦ hY y) n α
  have hcov : E ⊔ O = ⊤ := top_le_iff.1 fun x _ ↦ by
    by_cases hx : x ∈ E
    · exact Or.inl hx
    refine Or.inr fun hxF ↦ hx ?_
    obtain ⟨c, hc, p, rfl⟩ := Set.mem_iUnion₂.1 hxF
    exact (hFE c hc).ge (trivial : p ∈ (⊤ : Scheme.Opens _))
  have hEY (n : ℕ) (α : openCohomology ((fst A Y).left ⁻¹ᵁ E) M n) : α = 0 := by
    refine openCohomology_eq_zero_of_sup_of_inf (W := (fst A Y).left ⁻¹ᵁ O) ?_ ?_ α
    · rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
      exact htop n
    · rw [← Scheme.Hom.preimage_inf]
      exact hO _ inf_le_right n
  exact forall_openCohomology_eq_zero_of_iso (hθ a).some
    ((forall_openCohomology_snd_preimage_eq_zero_iff Y A (hM.pullback b) hE).1
      (fun n ↦ (hswap E n).1 (hEY n)) a (hFE a ha) i) α

end SatakeTheory.RankOne.AlgebraicGeometry
