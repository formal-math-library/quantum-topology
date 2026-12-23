import Canon.Lemmas.Algebra.Homology.ExactModuloIdeal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.DivisorVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeDegrees
import Canon.Lemmas.SatakeTheory.HeckeSlices.DominantLifts

/-!
# Degrees of crystals, seen on strata

A smooth scheme with a closed subscheme is cut into finitely many smooth strata, each in the closed
subscheme or outside of it.  The degrees of a crystal are bounded by those of its restrictions to
the strata, up to a constant.  The constant serves for all smooth schemes over the given one.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_forall_isLE`: complexes of modules over the differential
  operators.
* `SatakeTheory.Transforms.Crystals.exists_forall_isLE_of_isClosedImmersion`: crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedCategory Opposite TensorProduct SmoothCrystals
open SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec Scheme algSpec IsOpenImmersion IsSeparated QuasiCompact
  IsClosedImmersion)
open scoped AlgebraicGeometry

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k B : Type u} [Field k] [CommRing B] [IsNoetherianRing B]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

open PointModels CochainComplex in
/-- **Complexes with bounded inverse images on strata** are bounded. -/
theorem exists_forall_isLE {f : Ideal B → B} (hf : ∀ p : Ideal B, p.IsPrime → f p ∉ p) : ∃ c : ℕ,
    ∀ {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [Algebra B R] [Module.Flat B R]
      (L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (a : ℤ),
      (∀ p : Ideal B, p.IsPrime → ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (φ : R →ₐ[k] S),
        RingHom.ker φ = p.map (algebraMap B R) ∧
        (∀ s, ∃ (n : ℕ) (r : R), φ (algebraMap B R (f p)) ^ n * s = φ r) ∧
        ((derivedPullback φ).obj L).IsLE a) → L.IsLE (a + c) := by
  obtain ⟨c, hc⟩ := CochainComplex.exists_forall_isExactModulo hf ⊥
  refine ⟨c, fun {R} _ _ _ _ _ L a h => ?_⟩
  let K := Q.objPreimage L
  let P := (SemifreeResolution.functor (differentialOperators k R)).obj K
  have hP (j : ℤ) : Module.Flat R (P.X j) :=
    SatakeTheory.Transforms.flat_finsupp _ (have := projective_free k R; inferInstance) _
  let G := ModuleCat.restrictScalars.{u} (R := B) (S := differentialOperators k R)
    ((functionsHom k R).comp (algebraMap B R))
  let P' : CochainComplex (ModuleCat.{u} B) ℤ :=
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let _ (j : ℤ) : Module R (P'.X j) := functionsModule (P.X j)
  have hT (j : ℤ) : IsScalarTower B R (P'.X j) := .of_algebraMap_smul fun b x => rfl
  have hP' (j : ℤ) : Module.Flat B (P'.X j) :=
    have : Module.Flat R (P'.X j) := hP j
    Module.Flat.trans B R (P'.X j)
  have hmem {j : ℤ} {p : Ideal B} {x : P.X j} : x ∈ p • (⊤ : Submodule B (P'.X j)) ↔
      x ∈ p.map (algebraMap B R) • (⊤ : Submodule R (P.X j)) :=
    (SetLike.ext_iff.1 (Ideal.smul_restrictScalars p (⊤ : Submodule R (P'.X j))) x).symm
  have key : ∀ j, a + c < j → P'.IsExactModulo ⊥ j := hc P' a hP' fun p hp j l m hj hl hm x hx => by
    obtain ⟨S, _, _, φ, hφ, hφ', hL⟩ := h p hp
    let := φ.toRingHom.toAlgebra
    have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
    obtain ⟨e⟩ := isInverseImageAlong_derivedPullback φ
    let Ψ := inverseImageComplexes k R S
    have h0 : (Q.obj (Ψ.obj P)).IsLE a := TStructure.t.isLE_of_iso
      ((e.app K).symm ≪≫ (derivedPullback φ).mapIso (Q.objObjPreimageIso L)).symm a
    rw [isLE_Q_obj_iff] at h0
    have h1 : (Ψ.obj P).ExactAt j := (Ψ.obj P).exactAt_of_isLE a j hj
    have hker {i : ℤ} {x : P.X i} :
        (1 : S) ⊗ₜ[R] x = 0 ↔ x ∈ p • (⊤ : Submodule B (P'.X i)) :=
      Module.Flat.one_tmul_eq_zero_iff_mem_smul_top.trans (hφ ▸ hmem.symm)
    obtain ⟨z, hz⟩ := (exactAt_iff_forall hl hm).1 h1 (inverseImageUnit S (P.X j) x) (hker.2 hx)
    obtain ⟨n, y, hy⟩ := Module.exists_pow_smul_eq_one_tmul hφ' (toTensor (P.X l) z)
    refine ⟨n, y, hker.1 ?_⟩
    have h2 : (1 : S) ⊗ₜ[R] (P.d l j y) = 1 ⊗ₜ[R] (algebraMap B R (f p) ^ n • x) := by
      refine (LinearMap.lTensor_tmul S (functionsMap (P.d l j)) 1 y).symm.trans ?_
      rw [← hy, map_smul, TensorProduct.tmul_smul]
      exact congrArg (algebraMap B R (f p) ^ n • toTensor (P.X j) ·) hz
    have h3 : f p ^ n • (show P'.X j from x) = algebraMap B R (f p) ^ n • (show P.X j from x) := by
      rw [← map_pow]
      rfl
    rw [h3]
    exact (TensorProduct.tmul_sub _ _ _).trans (sub_eq_zero.2 h2.symm)
  have : P.IsLE (a + c) := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    (exactAt_iff_forall (sub_add_cancel i 1) rfl).2 fun x hx => by
      obtain ⟨y, hy⟩ := key i hi (i - 1) (i + 1) (sub_add_cancel i 1) rfl x
        ((congrArg (· ∈ (⊥ : Ideal B) • (⊤ : Submodule B (P'.X (i + 1)))) hx).mpr (zero_mem _))
      rw [Submodule.bot_smul] at hy
      exact ⟨y, (sub_eq_zero.1 ((Submodule.mem_bot B).1 hy)).symm⟩
  have h4 := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k R) K
  exact TStructure.t.isLE_of_iso (asIso (Q.map ((SemifreeResolution.augmentation _).app K)) ≪≫
    Q.objObjPreimageIso L) _

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

section Strata

variable {B : Type u} [CommRing B] [Algebra k B] (I p : Ideal B) [p.IsPrime]

variable (k) in
/-- **Smooth strata** inside or outside a closed set. -/
theorem exists_smooth_stratum [CharZero k] [Algebra.FiniteType k B] : ∃ f ∉ p,
    Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk p f)) ∧ (I ≤ p ∨ f ∈ I) := by
  obtain ⟨b, hb, hs⟩ := HeckeSlices.exists_smooth_away (A := k) (B := B ⧸ p)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hg : g ∉ p := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  by_cases hI : I ≤ p
  · exact ⟨g, hg, hs, .inl hI⟩
  · obtain ⟨h, hh, hp⟩ := SetLike.not_le_iff_exists.1 hI
    refine ⟨g * h, (Ideal.IsPrime.mul_notMem ‹_› hg hp), ?_, .inr (I.mul_mem_left g hh)⟩
    have : Algebra.FinitePresentation k (B ⧸ p) := .of_finiteType.1 inferInstance
    rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth] at hs ⊢
    refine (SetLike.coe_subset_coe.2 ?_).trans hs
    rw [map_mul]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _

variable {I p}

/-- **Base change of strata** to a smooth algebra. -/
theorem exists_baseChange_stratum {R : Type u} [CommRing R] [Algebra k R] [Algebra B R]
    [IsScalarTower k B R] [Algebra.Smooth B R] {f : B} (hf : f ∉ p)
    (hs : Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk p f))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (φ : R →ₐ[k] S)
      (ψ : Localization.Away (Ideal.Quotient.mk p f) →ₐ[k] S), Algebra.Smooth k S ∧
      RingHom.ker φ = p.map (algebraMap B R) ∧
      (∀ s, ∃ (n : ℕ) (r : R), φ (algebraMap B R f) ^ n * s = φ r) ∧
      ∀ b, φ (algebraMap B R b) = ψ (algebraMap (B ⧸ p) _ (Ideal.Quotient.mk p b)) := by
  let L := Localization.Away (Ideal.Quotient.mk p f)
  have hf' : Ideal.Quotient.mk p f ≠ 0 := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hL : RingHom.ker (algebraMap B L) = p := by
    ext b
    have h : algebraMap B L b = algebraMap (B ⧸ p) L (Ideal.Quotient.mk p b) := rfl
    rw [RingHom.mem_ker, h, ← map_zero (algebraMap (B ⧸ p) L),
      (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hf')).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : Algebra.Smooth k (L ⊗[B] R) := .comp k L _
  refine ⟨L ⊗[B] R, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeRight : R →ₐ[B] L ⊗[B] R).restrictScalars k,
    (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[B] R), this, ?_, fun s => ?_, fun b => ?_⟩
  · ext r
    refine (Module.Flat.one_tmul_eq_zero_iff_mem_smul_top (B := B) (S := L)).trans ?_
    rw [hL, Ideal.smul_top_eq_map]
    rfl
  · obtain ⟨n, y, h⟩ := Module.exists_pow_smul_eq_one_tmul (b := f) (S := L) (fun s => by
      obtain ⟨⟨b, _, n, rfl⟩, h⟩ := IsLocalization.surj (.powers (Ideal.Quotient.mk p f)) s
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨n, b, (mul_comm _ _).trans (.trans (congrArg (s * ·)
        (map_pow (algebraMap (B ⧸ p) L) _ n).symm) h)⟩) s
    refine ⟨n, y, Eq.trans ?_ h⟩
    rw [Algebra.smul_def, map_pow]
    congr 2
    exact ((Algebra.TensorProduct.includeRight : R →ₐ[B] L ⊗[B] R).commutes f)
  · exact ((Algebra.TensorProduct.includeRight : R →ₐ[B] L ⊗[B] R).commutes b)

end Strata

section Closed

variable {Γ D : Over (Spec (.of k))} {i : Γ ⟶ D} {B S : CommAlgCat.{u} k} {I : Ideal B}
  {r : (algSpec (.of k)).obj (op B) ⟶ D} {r' : (algSpec (.of k)).obj (op (.of k (B ⧸ I))) ⟶ Γ}
  (h : IsPullback r' ((algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op) i r)
  (θ : B ⟶ S)

include h

/-- Points of a closed subscheme. -/
theorem exists_comp_eq_of_le (hθ : I ≤ RingHom.ker θ.hom) :
    ∃ v, v ≫ i = (algSpec (.of k)).map θ.op ≫ r := by
  let t : CommAlgCat.of k (B ⧸ I) ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.liftₐ I θ.hom hθ)
  have ht : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) ≫ t = θ := rfl
  refine ⟨(algSpec (.of k)).map t.op ≫ r', ?_⟩
  rw [Category.assoc, h.w, ← Category.assoc, ← Functor.map_comp, ← op_comp, ht]

/-- Points outside of a closed subscheme. -/
theorem disjoint_range_of_isUnit {f : B} (hf : f ∈ I) (hθ : IsUnit (θ.hom f)) :
    Disjoint (Set.range ((algSpec (.of k)).map θ.op ≫ r).left) (Set.range i.left) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (h.map (Over.forget _)) y
    (((algSpec (.of k)).map θ.op).left x) hy
  change PrimeSpectrum (B ⧸ I) at z
  change PrimeSpectrum S at x
  have h1 : PrimeSpectrum.comap (Ideal.Quotient.mk I) z =
      PrimeSpectrum.comap θ.hom.toRingHom x := hz
  refine x.2.ne_top (x.asIdeal.eq_top_of_isUnit_mem ?_ hθ)
  change f ∈ (PrimeSpectrum.comap θ.hom.toRingHom x).asIdeal
  rw [← h1]
  change Ideal.Quotient.mk I f ∈ z.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hf]
  exact zero_mem _

end Closed

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace Crystals

/-- **Crystals with bounded restrictions to the strata of a closed subscheme** and its complement
are bounded. -/
theorem exists_forall_isLE_of_isClosedImmersion {Γ D : Over (Spec (.of k))} (i : Γ ⟶ D)
    [IsClosedImmersion i.left] [AlgebraicGeometry.Smooth D.hom] [QuasiCompact D.hom] :
    ∃ c : ℕ, ∀ {Y : Over (Spec (.of k))} (q : Y ⟶ D) [AlgebraicGeometry.Smooth q.left]
      {M : Crystals (schemePoints Y)} {a : ℤ},
      (∀ (S : CommAlgCat.{u} k) (w : (algSpec (.of k)).obj (op S) ⟶ Y) [Algebra.Smooth k S],
        (∃ v, v ≫ i = w ≫ q) ∨ Disjoint (Set.range (w ≫ q).left) (Set.range i.left) →
          ((Crystals.pull (schemeMap w)).obj M : Crystals (affinePoints S)).IsLE a) →
      M.IsLE (a + c) := by
  have : CompactSpace D.left := QuasiCompact.compactSpace_of_compactSpace D.hom
  choose B r I r' hB hr hd h₁ h₂ using fun d : D.left =>
    exists_affine_neighbourhood i ⊤ d fun _ _ => trivial
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun d : D.left => Set.range (r d).left)
    (fun d => (r d).left.isOpenEmbedding.isOpen_range) fun d _ => Set.mem_iUnion.2 ⟨d, hd d⟩
  have hf' (d : D.left) (p : Ideal (B d)) : ∃ f, p.IsPrime → f ∉ p ∧
      Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk p f)) ∧ (I d ≤ p ∨ f ∈ I d) := by
    by_cases hp : p.IsPrime
    · obtain ⟨f, hf⟩ := exists_smooth_stratum k (I d) p
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose f hf using hf'
  have (d : D.left) : IsNoetherianRing (B d) := Algebra.FiniteType.isNoetherianRing k _
  choose c hc using fun d => exists_forall_isLE (k := k) (f := f d) fun p hp => (hf d p hp).1
  obtain ⟨C, hC⟩ := (s.image c).exists_le
  refine ⟨C, fun {Y} q _ {M a} h => ?_⟩
  have hY : AlgebraicGeometry.Smooth Y.hom := by
    rw [← Over.w q]
    infer_instance
  have key (y : Y.left) : ∃ (R : CommAlgCat.{u} k) (ι : (algSpec (.of k)).obj (op R) ⟶ Y)
      (_ : Algebra.Smooth k ((schemePoints Y).p.obj (schemePoint ι))), IsOpenImmersion ι.left ∧
      y ∈ Set.range ι.left ∧ ((pointComplex (schemePoint ι)).obj M).IsLE (a + C) := by
    obtain ⟨d, hds, hd'⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (q.left y)))
    obtain ⟨R, ι, hR, hι, hy, hW⟩ := exists_affine_chart (q.left ⁻¹ᵁ (r d).left.opensRange) hd'
    obtain ⟨g, hg⟩ := exists_hom_of_range_subset (r d) (ι ≫ q) (by
      rintro _ ⟨x, rfl⟩
      exact hW ⟨x, rfl⟩)
    have hg' : AlgebraicGeometry.Smooth ((algSpec (.of k)).map g.op).left := by
      have h1 : AlgebraicGeometry.Smooth (((algSpec (.of k)).map g.op).left ≫ (r d).left) := by
        rw [← Over.comp_left, hg, Over.comp_left]
        infer_instance
      exact (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
        (P := @AlgebraicGeometry.Smooth)).of_postcomp _ (r d).left (inferInstanceAs (Mono _)) h1
    have : Algebra.Smooth k ((schemePoints Y).p.obj (schemePoint ι)) := hR
    refine ⟨R, ι, this, hι, hy, ?_⟩
    let := g.hom.toRingHom.toAlgebra
    have : IsScalarTower k (B d) R := .of_algebraMap_eq fun c => (g.hom.commutes c).symm
    have : Algebra.Smooth (B d) R := (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).1 hg'
    have key : ((pointComplex (schemePoint ι)).obj M).IsLE (a + c d) :=
        hc d (R := R) _ a fun p hp => by
      obtain ⟨hf₁, hf₂, hf₃⟩ := hf d p hp
      obtain ⟨S, _, _, φ, ψ, hS, hφ, hφ', hψ⟩ := exists_baseChange_stratum (R := R) hf₁ hf₂
      let φ' : R ⟶ .of k S := CommAlgCat.ofHom φ
      let w : (algSpec (.of k)).obj (op (.of k S)) ⟶ Y := (algSpec (.of k)).map φ'.op ≫ ι
      let m : schemePoint ι ⟶ schemePoint w := ⟨φ', rfl⟩
      have : Algebra.Smooth k ((schemePoints Y).p.obj (schemePoint w)) := hS
      obtain ⟨e⟩ := nonempty_chartComplex_iso m
      refine ⟨S, _, _, φ, hφ, hφ', DerivedCategory.IsLE.of_iso
        ((isLE_pointComplex_schemePoint_iff w).2 (h (.of k S) w ?_)) (e.symm.app _)⟩
      have hw : w ≫ q = (algSpec (.of k)).map (g ≫ φ').op ≫ r d := by
        rw [op_comp, Functor.map_comp, Category.assoc, Category.assoc, hg]
      rw [hw]
      refine hf₃.imp (fun hI => exists_comp_eq_of_le (h₂ d) _ fun b hb => ?_) fun hI =>
        disjoint_range_of_isUnit (h₂ d) _ hI ?_
      · exact (hψ b).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI hb), map_zero, map_zero])
      · exact (congrArg IsUnit (hψ _)).mpr ((IsLocalization.Away.algebraMap_isUnit _).map ψ)
    exact DerivedCategory.TStructure.t.isLE_of_le _ _ _ (add_le_add_right
      (Int.ofNat_le.2 (hC _ (Finset.mem_image_of_mem c hds))) a)
  choose R ι hR hι hy hM using key
  exact .of_isLocallyReached (a := fun y => schemePoint (ι y))
    (fun w _ => isLocallyReached_schemePoint ι (fun y => ⟨y, hy y⟩) w) hM

end Crystals

end SatakeTheory.Transforms

end
