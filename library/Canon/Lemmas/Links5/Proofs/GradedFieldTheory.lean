/-
Monoidal functors from the decorated cobordisms: the two versions compared.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Decorations
import Canon.Bridge.Proofs.CGP.State.GradedRelabel
import Canon.Bridge.Proofs.CGP.State.GradedTensor
import Canon.Bridge.Proofs.CGP.State.MultidegreeTransfer
import Canon.Bridge.Proofs.CGP.State.RelabelProduct
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Lemmas.CGP.SumCylinder
import Canon.Published5.GradedFieldTheory

/-!
# Graded field theories: the two versions compared

The proofs on the non-semisimple quantum invariants use the monoidal functors
`Canon.IsMonoidalFunctor`.  The notion of the source is `Published5.IsGradedFieldTheory`.  The first
gives a decorated surface one vector space, the sum of its parts of all multidegrees, and the second
gives it a graded vector space.  Both speak of decorated cobordisms, in two presentations.

The notion of the source asks for one condition more: the exchange of two surfaces exchanges the
factors of a product, with the sign of the level.  So a monoidal functor of the proofs, read on the
decorated surfaces of the source, is a graded field theory if and only if it has this property
(`exists_isGradedFieldTheory_iff`).  Here the parts of the multidegrees must not depend on the
numbering of the marked points of a disjoint union, and for the state spaces of the proofs they do
not (`map_gradedMultidegreePart`).

## Main definitions

* `Links5.GradedFieldTheory.degreePart`: the part of a degree of a space with parts of multidegrees.
* `Links5.GradedFieldTheory.gradedMap`: the map of a decorated cobordism on these parts.

## Main results

* `Links5.GradedFieldTheory.isMonoidalCobordismFunctor`: these maps form a monoidal functor.
* `Links5.GradedFieldTheory.exists_isGradedFieldTheory_iff`: they form a graded field theory if and
  only if the exchange of two surfaces acts with the sign of the level.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct DirectSum
open CategoryTheory MonoidalCategory GradedObject.Monoidal CGP CGP.RelabelProduct

namespace Links5.GradedFieldTheory

/-- A coarser family of sums of the members of an internal direct sum is one too. -/
theorem isInternal_iSup {ι κ R M : Type*} [DecidableEq ι] [DecidableEq κ] [Ring R]
    [AddCommGroup M] [Module R M] {p : ι → Submodule R M} (hp : DirectSum.IsInternal p)
    (f : ι → κ) : DirectSum.IsInternal fun m => ⨆ (i) (_ : f i = m), p i := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun m => ?_)
    (eq_top_iff.2 ?_)
  · refine (hp.submodule_iSupIndep.disjoint_biSup_biSup (s := {i | f i = m}) (t := {i | f i ≠ m})
      ?_).mono_right (iSup₂_le fun n hn => iSup₂_le fun i hi => ?_)
    · exact Set.disjoint_left.2 fun i hi hi' => hi' hi
    · exact le_iSup₂_of_le i (by subst hi; exact hn) le_rfl
  · rw [← hp.submodule_iSup_eq_top]
    exact iSup_le fun i => le_iSup_of_le (f i) (le_iSup₂_of_le i rfl le_rfl)

section Graded

variable {n : ℕ} {W : Type 1} [AddCommGroup W] [Module ℂ W] (p : (Fin n → ℤ) → Submodule ℂ W)

/-- The part of degree `m`: the sum of the parts of the multidegrees with the sum `m`. -/
def degreePart (m : ℤ) : Submodule ℂ W :=
  ⨆ (k : Fin n → ℤ) (_ : ∑ i, k i = m), p k

/-- The graded vector space of the parts of the degrees. -/
abbrev degrees : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) :=
  GradedTransfer.gr fun m => degreePart p m

/-- The part of the multidegree `k` in the part of its degree. -/
def partInDegree (k : Fin n → ℤ) (m : ℤ) (_ : ∑ i, k i = m) :
    Submodule (ULift.{1} ℂ) (degrees p m) where
  carrier := {x : degreePart p m | (x : W) ∈ p k}
  zero_mem' := (p k).zero_mem
  add_mem' := (p k).add_mem
  smul_mem' a _ := (p k).smul_mem a.down

variable {p}

theorem mem_partInDegree {k : Fin n → ℤ} {m : ℤ} {h : ∑ i, k i = m} {x : degreePart p m} :
    x ∈ partInDegree p k m h ↔ (x : W) ∈ p k :=
  Iff.rfl

theorem le_degreePart {k : Fin n → ℤ} {m : ℤ} (h : ∑ i, k i = m) : p k ≤ degreePart p m :=
  le_iSup₂_of_le k h le_rfl

/-- The degrees form a direct sum when the multidegrees do. -/
theorem isInternal_degreePart (hp : DirectSum.IsInternal p) :
    DirectSum.IsInternal (degreePart p) :=
  isInternal_iSup hp fun k => ∑ i, k i

/-- A degree is the direct sum of the parts of its multidegrees. -/
theorem isInternal_partInDegree (hp : DirectSum.IsInternal p) (m : ℤ) :
    DirectSum.IsInternal fun k : {k : Fin n → ℤ // ∑ i, k i = m} =>
      partInDegree p k.1 m k.2 := by
  have h : DirectSum.IsInternal fun k : {k : Fin n → ℤ // ∑ i, k i = m} =>
      (p k.1).comap (degreePart p m).subtype := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · have h₁ : iSupIndep fun k : {k : Fin n → ℤ // ∑ i, k i = m} =>
          (⟨p k.1, le_degreePart k.2⟩ : Set.Iic (degreePart p m)) :=
        iSupIndep.of_coe_Iic_comp (hp.submodule_iSupIndep.comp Subtype.val_injective)
      exact h₁.map_orderIso (Submodule.mapIic (degreePart p m)).symm
    · refine Submodule.map_injective_of_injective (degreePart p m).injective_subtype ?_
      rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype, degreePart, iSup_subtype]
      refine iSup_congr fun k => iSup_congr fun hk => ?_
      exact Submodule.map_comap_eq_of_le (by
        rw [Submodule.range_subtype]; exact le_degreePart hk)
  exact h

/-- The total space of the degrees is the whole space. -/
def totalEquiv (hp : DirectSum.IsInternal p) : (⨁ m, degreePart p m) ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (degreePart p)) (isInternal_degreePart hp)

theorem totalEquiv_lof (hp : DirectSum.IsInternal p) (m : ℤ) (x : degreePart p m) :
    totalEquiv hp (DirectSum.lof ℂ ℤ (fun m => degreePart p m) m x) = x :=
  DirectSum.coeLinearMap_lof _ m x

end Graded

section Functor

variable {r : ℕ} [r.AtLeastTwo] {V : Canon.DecoratedSurface r → Type 1}
  [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)] [∀ S, Module.Finite ℂ (V S)]
  {part : ∀ S : Canon.DecoratedSurface r, (Fin S.numComponents → ℤ) → Submodule ℂ (V S)}
  {IsMap : ∀ S T, Canon.DecoratedCobordism S T → (V S →ₗ[ℂ] V T) → Prop}
  {μ : ∀ S T, V S ⊗[ℂ] V T →ₗ[ℂ] V (S.disjointUnion T)}
  {ε : ℂ →ₗ[ℂ] V (Canon.DecoratedSurface.empty r)}
  (hF : Canon.IsMonoidalFunctor part IsMap μ ε)

include hF

/-- The maps of cobordisms keep the degree. -/
theorem map_mem_degreePart {S T : Canon.DecoratedSurface r} {M : Canon.DecoratedCobordism S T}
    {F : V S →ₗ[ℂ] V T} (hM : IsMap S T M F) {m : ℤ} {x : V S} (hx : x ∈ degreePart (part S) m) :
    F x ∈ degreePart (part T) m := by
  suffices h : degreePart (part S) m ≤ (degreePart (part T) m).comap F from h hx
  refine iSup₂_le fun k hk => ?_
  subst hk
  exact Submodule.map_le_iff_le_comap.1 (hF.map_degree S T M F k hM)

/-- The product of vectors of two multidegrees has the concatenated multidegree. -/
theorem product_mem_part {S T : Canon.DecoratedSurface r} {k : Fin S.numComponents → ℤ}
    {l : Fin T.numComponents → ℤ} {x : V S} {y : V T} (hx : x ∈ part S k) (hy : y ∈ part T l) :
    μ S T (x ⊗ₜ y) ∈ part (S.disjointUnion T) (Fin.append k l) := by
  rw [← hF.map_product_part]
  exact Submodule.mem_map_of_mem ⟨⟨x, by simpa using hx⟩ ⊗ₜ ⟨y, by simpa using hy⟩, rfl⟩

/-- The products add degrees. -/
theorem product_mem_degreePart {S T : Canon.DecoratedSurface r} {m n : ℤ} {x : V S} {y : V T}
    (hx : x ∈ degreePart (part S) m) (hy : y ∈ degreePart (part T) n) :
    μ S T (x ⊗ₜ y) ∈ degreePart (part (S.disjointUnion T)) (m + n) := by
  suffices h : degreePart (part S) m ≤ (degreePart (part (S.disjointUnion T)) (m + n)).comap
      (μ S T ∘ₗ (TensorProduct.mk ℂ _ _).flip y) from h hx
  refine iSup₂_le fun k hk x hx => ?_
  suffices h : degreePart (part T) n ≤ (degreePart (part (S.disjointUnion T)) (m + n)).comap
      (μ S T ∘ₗ TensorProduct.mk ℂ _ _ x) from h hy
  refine iSup₂_le fun l hl y hy => le_degreePart (p := part (S.disjointUnion T)) ?_
    (product_mem_part hF hx hy)
  exact (Fin.sum_univ_add _).trans (by simp [hk, hl])

/-- The map of a decorated cobordism on the parts of the degrees. -/
def gradedMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    degrees (part S.toOther) ⟶ degrees (part T.toOther) := fun m =>
  ModuleCat.ofHom
    { toFun := fun x : degreePart (part S.toOther) m =>
        (⟨(hF.exists_map _ _ M.toOther).choose x, map_mem_degreePart hF
          (hF.exists_map _ _ M.toOther).choose_spec x.2⟩ : degreePart (part T.toOther) m)
      map_add' := fun x y => Subtype.ext (map_add _ (x : V S.toOther) y)
      map_smul' := fun a x => Subtype.ext (map_smul _ a.down (x : V S.toOther)) }

/-- It is the map of the cobordism read in the other presentation. -/
theorem gradedMap_apply {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {F : V S.toOther →ₗ[ℂ] V T.toOther} (hM : IsMap _ _ M.toOther F) (m : ℤ)
    (x : degreePart (part S.toOther) m) :
    Subtype.val (p := (· ∈ degreePart (part T.toOther) m)) ((gradedMap hF M m).hom x) = F x := by
  rw [hF.map_unique _ _ M.toOther M.toOther _ _ (Canon.DecoratedCobordism.isDiffeomorphic_refl _) hM
    (hF.exists_map _ _ M.toOther).choose_spec]
  rfl

/-- The map on the total spaces. -/
theorem isTotal_gradedMap {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {F : V S.toOther →ₗ[ℂ] V T.toOther} (hM : IsMap _ _ M.toOther F) :
    GradedTransfer.IsTotal ((totalEquiv (hF.isInternal T.toOther)).symm.toLinearMap ∘ₗ F ∘ₗ
      (totalEquiv (hF.isInternal S.toOther)).toLinearMap) (gradedMap hF M) := fun m x => by
  refine (totalEquiv (hF.isInternal T.toOther)).injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, totalEquiv_lof, totalEquiv_lof]
  exact gradedMap_apply hF hM m x

/-- The maps of decorated cobordisms on the parts of the degrees form a functor. -/
theorem isCobordismFunctor_gradedMap :
    IsCobordismFunctor (fun S : DecoratedSurface r => degrees (part S.toOther))
      (gradedMap hF) where
  map_congr M M' h := by
    obtain ⟨F, hM⟩ := hF.exists_map _ _ M.toOther
    obtain ⟨F', hM'⟩ := hF.exists_map _ _ M'.toOther
    have e := hF.map_unique _ _ _ _ _ _ h.toOther hM hM'
    exact (isTotal_gradedMap hF hM).unique (e ▸ isTotal_gradedMap hF hM')
  map_id S I h := by
    obtain ⟨F, hI⟩ := hF.exists_map _ _ I.toOther
    obtain ⟨F', hI'⟩ := hF.exists_map _ _ S.toOther.identityCylinder
    have e := (hF.map_unique _ _ _ _ _ _ (DecoratedCobordism.IsPlainReading.isIdentity
      (DecoratedCobordism.isPlainReading_toOther _) h) hI hI').trans
        (hF.map_id _ _ F' (Canon.DecoratedSurface.isIdentity_identityCylinder _) hI')
    refine (isTotal_gradedMap hF hI).unique fun m x => ?_
    rw [e]
    exact ((totalEquiv (hF.isInternal S.toOther)).symm_apply_apply _).symm
  map_comp M N X h := by
    obtain ⟨F, hM⟩ := hF.exists_map _ _ M.toOther
    obtain ⟨G, hN⟩ := hF.exists_map _ _ N.toOther
    obtain ⟨H, hX⟩ := hF.exists_map _ _ X.toOther
    have e := hF.map_comp _ _ _ _ _ _ _ _ _ h.isComposite_toOther hM hN hX
    refine funext fun m => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    refine (gradedMap_apply hF hX m x).trans ?_
    rw [e]
    exact ((gradedMap_apply hF hN m _).trans (congrArg G (gradedMap_apply hF hM m x))).symm

/-- The product on the total spaces. -/
def totalProduct (S T : DecoratedSurface r) :
    (⨁ m, degreePart (part S.toOther) m) →ₗ[ℂ] (⨁ n, degreePart (part T.toOther) n) →ₗ[ℂ]
      ⨁ j, degreePart (part (S.sum T).toOther) j :=
  ((product hF (S.toOtherSum T).symm).compl₁₂ (totalEquiv (hF.isInternal S.toOther)).toLinearMap
    (totalEquiv (hF.isInternal T.toOther)).toLinearMap).compr₂
      (totalEquiv (hF.isInternal (S.sum T).toOther)).symm.toLinearMap

theorem totalEquiv_totalProduct (S T : DecoratedSurface r) (x y) :
    totalEquiv (hF.isInternal (S.sum T).toOther) (totalProduct hF S T x y) =
      product hF (S.toOtherSum T).symm (totalEquiv (hF.isInternal S.toOther) x)
        (totalEquiv (hF.isInternal T.toOther) y) :=
  (totalEquiv (hF.isInternal (S.sum T).toOther)).apply_symm_apply _

/-- The products of the parts of the degrees. -/
theorem exists_productIso (S T : DecoratedSurface r) :
    ∃ f : degrees (part S.toOther) ⊗ degrees (part T.toOther) ≅ degrees (part (S.sum T).toOther),
      GradedTransfer.IsProduct (fun _ _ => 1) (totalProduct hF S T) f.hom := by
  refine GradedTransfer.exists_productIso (fun _ _ => one_ne_zero) _ (fun m n x y => ?_) ?_
  · refine ⟨⟨product hF (S.toOtherSum T).symm x y, ?_⟩, ?_⟩
    · exact map_mem_degreePart hF (isMap_relabelMap hF _) (product_mem_degreePart hF x.2 y.2)
    · refine (totalEquiv (hF.isInternal (S.sum T).toOther)).injective ?_
      rw [totalEquiv_totalProduct, totalEquiv_lof, totalEquiv_lof, totalEquiv_lof]
  · have h : TensorProduct.lift (totalProduct hF S T) =
        (totalEquiv (hF.isInternal (S.sum T).toOther)).symm.toLinearMap ∘ₗ
          TensorProduct.lift (product hF (S.toOtherSum T).symm) ∘ₗ
            (TensorProduct.congr (totalEquiv (hF.isInternal S.toOther))
              (totalEquiv (hF.isInternal T.toOther))).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    rw [h]
    exact ((totalEquiv (hF.isInternal (S.sum T).toOther)).symm.bijective.comp
      (bijective_lift_product hF _)).comp (TensorProduct.congr _ _).bijective

/-- Everything over the empty surface has degree zero. -/
theorem mem_degreePart_empty (x : V (Canon.DecoratedSurface.empty r)) :
    x ∈ degreePart (part (Canon.DecoratedSurface.empty r)) 0 := by
  have h : x ∈ ⨆ k, part (Canon.DecoratedSurface.empty r) k :=
    (hF.isInternal _).submodule_iSup_eq_top.ge trivial
  refine (iSup_le fun k => le_degreePart ?_ : _ ≤ degreePart _ 0) h
  have : IsEmpty (Fin (Canon.DecoratedSurface.empty r).numComponents) :=
    inferInstanceAs (IsEmpty (Fin 0))
  exact Finset.sum_eq_zero fun i => isEmptyElim i

/-- The unit. -/
theorem exists_unitIso :
    ∃ f : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        degrees (part (DecoratedSurface.empty r).toOther),
      ∀ x : degreePart (part (DecoratedSurface.empty r).toOther) 0,
        x = (tensorUnit₀.inv ≫ f.hom 0).hom (1 : ULift.{1} ℂ) ↔
          (x : V (DecoratedSurface.empty r).toOther) =
            relabelMap hF (DecoratedSurface.empty r).toOtherEmpty.symm (ε 1) := by
  let Z := (DecoratedSurface.empty r).toOtherEmpty.symm
  let u : degreePart (part (DecoratedSurface.empty r).toOther) 0 := ⟨relabelMap hF Z (ε 1),
    map_mem_degreePart hF (isMap_relabelMap hF _) (mem_degreePart_empty hF _)⟩
  obtain ⟨f, hf⟩ := GradedTransfer.exists_unitIso
    (C := fun m => degreePart (part (DecoratedSurface.empty r).toOther) m) u (by
      have h : (fun t : ℂ => t • DirectSum.lof ℂ ℤ (fun m => degreePart
          (part (DecoratedSurface.empty r).toOther) m) 0 u) =
          (totalEquiv (hF.isInternal (DecoratedSurface.empty r).toOther)).symm ∘
            relabelMap hF Z ∘ ε := funext fun t => by
        rw [Function.comp_apply, Function.comp_apply, LinearEquiv.eq_symm_apply, map_smul,
          totalEquiv_lof]
        show t • relabelMap hF Z (ε 1) = _
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
      rw [h]
      exact (LinearEquiv.bijective _).comp ((bijective_relabelMap hF Z).comp hF.bijective_unit))
  refine ⟨f, fun x => ?_⟩
  rw [hf]
  exact Subtype.ext_iff

/-- The maps, products and unit form a monoidal functor. -/
theorem isMonoidalCobordismFunctor
    {f : ∀ S T : DecoratedSurface r, degrees (part S.toOther) ⊗ degrees (part T.toOther) ≅
      degrees (part (S.sum T).toOther)}
    (hf : ∀ S T, GradedTransfer.IsProduct (fun _ _ => 1) (totalProduct hF S T) (f S T).hom)
    {u : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
      degrees (part (DecoratedSurface.empty r).toOther)}
    (hu : ∀ x : degreePart (part (DecoratedSurface.empty r).toOther) 0,
      x = (tensorUnit₀.inv ≫ u.hom 0).hom (1 : ULift.{1} ℂ) ↔
        (x : V (DecoratedSurface.empty r).toOther) =
          relabelMap hF (DecoratedSurface.empty r).toOtherEmpty.symm (ε 1)) :
    IsMonoidalCobordismFunctor (fun S : DecoratedSurface r => degrees (part S.toOther))
      (gradedMap hF) f u := by
  have hG := totalEquiv_totalProduct hF
  have hcyl : ∀ {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
      {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}, M.IsMappingCylinder φ →
      ∀ L : Canon.DecoratedSurface.Relabelling S.toOther T.toOther, L.toDiffeomorph = φ →
        IsMap _ _ M.toOther (relabelMap hF L) := fun {S T M φ} hM L hL => by
    obtain ⟨F, hF'⟩ := hF.exists_map _ _ M.toOther
    rwa [relabelMap_eq hF (isDiffeomorphic_toOther_relabel M φ hM L hL) hF']
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : degreePart (part (DecoratedSurface.empty r).toOther) 0,
      (tensorUnit₀.inv ≫ u.hom 0).hom (1 : ULift.{1} ℂ) = u₀ := ⟨_, rfl⟩
  have hu₁ := (hu u₀).1 hu₀.symm
  refine { toIsCobordismFunctor := isCobordismFunctor_gradedMap hF
           μ_natural := fun {S T S' T'} M M' X hX => ?_
           associativity := fun S T U A hA => ?_
           left_unitality := fun S L hL => ?_
           right_unitality := fun S R hR => ?_ }
  · obtain ⟨F, hM⟩ := hF.exists_map _ _ M.toOther
    obtain ⟨F', hM'⟩ := hF.exists_map _ _ M'.toOther
    obtain ⟨H, hX'⟩ := hF.exists_map _ _ X.toOther
    refine GradedTransfer.natural (hf S S') (hf T T') (isTotal_gradedMap hF hM)
      (isTotal_gradedMap hF hM') (isTotal_gradedMap hF hX') fun x y =>
        (totalEquiv (hF.isInternal (T.sum T').toOther)).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply]
    exact RelabelProduct.natural hF (DecoratedCobordism.IsReading.isDiffeomorphic_union
        M.isReading_toOther M'.isReading_toOther X.isReading_toOther hX)
      (fun p => (S.toOtherSum S').toDiffeomorph.apply_symm_apply p)
      (fun p => (T.toOtherSum T').toDiffeomorph.symm_apply_apply p) hM hM' hX' _ _
  · refine GradedTransfer.associativity (fun _ _ _ => rfl) (hf S T) (hf (S.sum T) U) (hf T U)
      (hf S (T.sum U)) (isTotal_gradedMap hF (hcyl hA _ (S.toOtherAssoc_toDiffeomorph T U)))
      fun x y z => (totalEquiv (hF.isInternal (S.sum (T.sum U)).toOther)).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply]
    exact RelabelProduct.associativity hF (by rintro ((p | p) | p) <;> rfl) _ _ _
  · refine GradedTransfer.left_unitality (γ := 1) (fun _ => rfl) (hf _ S) hu₀
      (isTotal_gradedMap hF (hcyl hL _ S.toOtherEmptySurfaceSum_toDiffeomorph)) fun y =>
        (totalEquiv (hF.isInternal S.toOther)).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply,
      one_smul, totalEquiv_lof, hu₁]
    exact RelabelProduct.left_unitality hF _ (fun x => rfl) _
  · refine GradedTransfer.right_unitality (γ := 1) (fun _ => rfl) (hf S _) hu₀
      (isTotal_gradedMap hF (hcyl hR _ S.toOtherSumEmptySurface_toDiffeomorph)) fun y =>
        (totalEquiv (hF.isInternal S.toOther)).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply,
      one_smul, totalEquiv_lof, hu₁]
    exact RelabelProduct.right_unitality hF _ (fun x => rfl) _

/-- **The two versions compared.**  Let the parts of the multidegrees of a monoidal functor of the
proofs not depend on the numbering of the marked points of a disjoint union.  With its products and
its unit, the parts of the degrees form a graded field theory in the sense of the source if and only
if the exchange of two surfaces takes the product of vectors of the degrees `m` and `n` to the
product in the other order, with the sign `(-1) ^ ((r - 1) * m * n)`. -/
theorem exists_isGradedFieldTheory_iff
    (hpart : ∀ (S T : DecoratedSurface r) (k : Fin (S.sum T).toOther.numComponents → ℤ),
      (part (S.sum T).toOther k).map (relabelMap hF (S.toOtherSum T)) =
        part (S.toOther.disjointUnion T.toOther) k) :
    ∃ (f : ∀ S T : DecoratedSurface r, degrees (part S.toOther) ⊗ degrees (part T.toOther) ≅
        degrees (part (S.sum T).toOther))
      (u : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        degrees (part (DecoratedSurface.empty r).toOther)),
      (∀ (S T : DecoratedSurface r) (m n j : ℤ) (h : m + n = j) (x : degreePart (part S.toOther) m)
        (y : degreePart (part T.toOther) n) (z : degreePart (part (S.sum T).toOther) j),
          z = ((f S T).hom j).hom (GradedTransfer.ι m n j h x y) ↔
            relabelMap hF (S.toOtherSum T) z = μ _ _ ((x : V S.toOther) ⊗ₜ (y : V T.toOther))) ∧
      (∀ x : degreePart (part (DecoratedSurface.empty r).toOther) 0,
        x = (tensorUnit₀.inv ≫ u.hom 0).hom (1 : ULift.{1} ℂ) ↔
          (x : V (DecoratedSurface.empty r).toOther) =
            relabelMap hF (DecoratedSurface.empty r).toOtherEmpty.symm (ε 1)) ∧
      (Published5.IsGradedFieldTheory (fun S : DecoratedSurface r => degrees (part S.toOther))
          (fun S => partInDegree (part S.toOther)) (gradedMap hF) f u ↔
        ∀ (S T : DecoratedSurface r) (m n : ℤ), ∀ x ∈ degreePart (part S.toOther) m,
          ∀ y ∈ degreePart (part T.toOther) n,
            relabelMap hF (Canon.DecoratedSurface.Relabelling.sumComm S.toOther T.toOther)
                (μ _ _ (x ⊗ₜ y)) = ((r - 1 : ℤ) * m * n).negOnePow • μ _ _ (y ⊗ₜ x)) := by
  choose f hf using exists_productIso hF
  obtain ⟨u, hu⟩ := exists_unitIso hF
  have hrel : ∀ {A B : Canon.DecoratedSurface r} (L : Canon.DecoratedSurface.Relabelling A B) x,
      relabelMap hF L (relabelMap hF L.symm x) = x := fun L x =>
    LinearMap.congr_fun ((relabelMap_trans hF L.symm L).symm.trans
      (relabelMap_self hF fun y => L.toDiffeomorph.apply_symm_apply y)) x
  have hval : ∀ (S T : DecoratedSurface r) (m n j : ℤ) (h : m + n = j)
      (x : degreePart (part S.toOther) m) (y : degreePart (part T.toOther) n)
      (z : degreePart (part (S.sum T).toOther) j),
      z = ((f S T).hom j).hom (GradedTransfer.ι m n j h x y) ↔
        relabelMap hF (S.toOtherSum T) z = μ _ _ ((x : V S.toOther) ⊗ₜ (y : V T.toOther)) := by
    intro S T m n j h x y z
    have h₁ := congrArg (totalEquiv (hF.isInternal (S.sum T).toOther)) (hf S T m n j h x y)
    rw [totalEquiv_lof, one_smul, totalEquiv_totalProduct, totalEquiv_lof, totalEquiv_lof] at h₁
    refine Subtype.ext_iff.trans ((Iff.of_eq (congrArg (z.1 = ·) h₁)).trans ?_)
    refine ⟨fun hz => ?_, fun hz => (bijective_relabelMap hF (S.toOtherSum T)).injective ?_⟩
    · rw [hz]; exact hrel _ _
    · rw [hz]; exact (hrel _ _).symm
  have key : ∀ (S T : DecoratedSurface r) (B : DecoratedCobordism (S.sum T) (T.sum S)),
      B.IsMappingCylinder (BordismB.ClosedOrientedManifold.sumComm S.surface T.surface) →
        ∀ (m n j : ℤ) (h : m + n = j) (x : degreePart (part S.toOther) m)
          (y : degreePart (part T.toOther) n),
          (((f S T).hom ≫ gradedMap hF B) j).hom (GradedTransfer.ι m n j h x y) =
            ((Published5.signedBraiding r (degrees (part S.toOther)) (degrees (part T.toOther)) ≫
              (f T S).hom) j).hom (GradedTransfer.ι m n j h x y) ↔
            relabelMap hF (Canon.DecoratedSurface.Relabelling.sumComm S.toOther T.toOther)
                (μ _ _ ((x : V S.toOther) ⊗ₜ (y : V T.toOther))) =
              ((r - 1 : ℤ) * m * n).negOnePow • μ _ _ ((y : V T.toOther) ⊗ₜ (x : V S.toOther)) := by
    intro S T B hB m n j h x y
    let L := (S.toOtherSum T).trans ((Canon.DecoratedSurface.Relabelling.sumComm S.toOther
      T.toOther).trans (T.toOtherSum S).symm)
    have hL : IsMap _ _ B.toOther (relabelMap hF L) := by
      obtain ⟨F, hB'⟩ := hF.exists_map _ _ B.toOther
      rwa [relabelMap_eq hF (isDiffeomorphic_toOther_relabel B _ hB L (Diffeomorph.ext fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl)) hB']
    obtain ⟨z, hz⟩ : ∃ z : degreePart (part (S.sum T).toOther) j,
      z = ((f S T).hom j).hom (GradedTransfer.ι m n j h x y) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : degreePart (part (T.sum S).toOther) j,
      w = ((f T S).hom j).hom (GradedTransfer.ι n m j (by rw [add_comm, h]) y x) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : degreePart (part (T.sum S).toOther) j,
      v = (gradedMap hF B j).hom z := ⟨_, rfl⟩
    have hz' := (hval S T m n j h x y z).1 hz
    have hw' := (hval T S n m j (by rw [add_comm, h]) y x w).1 hw
    have hv' : relabelMap hF (T.toOtherSum S) v =
        relabelMap hF (Canon.DecoratedSurface.Relabelling.sumComm S.toOther T.toOther)
          (μ _ _ ((x : V S.toOther) ⊗ₜ (y : V T.toOther))) := by
      have e : (v : V (T.sum S).toOther) = relabelMap hF L z :=
        (congrArg Subtype.val hv).trans (gradedMap_apply hF hL j z)
      rw [e, ← hz', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relabelMap_trans,
        ← relabelMap_trans]
      exact LinearMap.congr_fun (relabelMap_congr hF fun p =>
        (T.toOtherSum S).toDiffeomorph.apply_symm_apply _) _
    have hs : ((Published5.signedBraiding r (degrees (part S.toOther)) (degrees (part T.toOther)) ≫
        (f T S).hom) j).hom (GradedTransfer.ι m n j h x y) =
          ((r - 1 : ℤ) * m * n).negOnePow • w := by
      have e := congrArg (fun φ => φ.hom ((x : degrees (part S.toOther) m) ⊗ₜ[ULift.{1} ℂ]
        (y : degrees (part T.toOther) n)))
          (ι_tensorObjDesc (X₁ := degrees (part S.toOther)) (X₂ := degrees (part T.toOther))
            (fun k l h => ((r - 1 : ℤ) * k * l).negOnePow • ((β_ (degrees (part S.toOther) k)
              (degrees (part T.toOther) l)).hom ≫ ιTensorObj (degrees (part T.toOther))
                (degrees (part S.toOther)) l k j (by rw [add_comm, h]))) m n h)
      refine (congrArg ((f T S).hom j).hom e).trans ?_
      rw [hw]
      obtain hs | hs := Int.units_eq_one_or ((r - 1 : ℤ) * m * n).negOnePow
      · rw [hs, one_smul, one_smul]
        rfl
      · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
        exact map_neg ((f T S).hom j).hom _
    refine (Iff.of_eq (congrArg₂ (· = ·) ((congrArg (gradedMap hF B j).hom hz.symm).trans hv.symm)
      hs)).trans (Subtype.ext_iff.trans ((bijective_relabelMap hF
        (T.toOtherSum S)).injective.eq_iff.symm.trans (Iff.of_eq (congrArg₂ (· = ·) hv' ?_))))
    rw [← hw']
    obtain hs | hs := Int.units_eq_one_or ((r - 1 : ℤ) * m * n).negOnePow
    · rw [hs, one_smul, one_smul]
    · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
      exact map_neg _ _
  refine ⟨f, u, hval, hu, fun h S T m n x hx y hy => ?_, fun h => ?_⟩
  · obtain ⟨B, hB⟩ := DecoratedCobordism.exists_isMappingCylinder_sumComm S T
    exact (key S T B hB m n _ rfl ⟨x, hx⟩ ⟨y, hy⟩).1 (congrArg
      (fun φ : degrees (part S.toOther) ⊗ degrees (part T.toOther) ⟶
        degrees (part (T.sum S).toOther) =>
          (φ (m + n)).hom (GradedTransfer.ι m n (m + n) rfl ⟨x, hx⟩ ⟨y, hy⟩))
        (h.μ_comp_map_exchange S T B hB))
  · refine { toIsMonoidalCobordismFunctor := isMonoidalCobordismFunctor hF hf hu
             isInternal := fun S => isInternal_partInDegree (hF.isInternal S.toOther)
             μ_mem_part := ?_
             μ_comp_map_exchange := ?_
             isFiniteDimensional := fun S => GradedTransfer.isFiniteDimensional_gr
              (Module.Finite.equiv (totalEquiv (hF.isInternal S.toOther)).symm) }
    · intro S T k l m n j hk hl hmn hj x hx y hy
      refine mem_partInDegree.2 ?_
      obtain ⟨z, hz⟩ : ∃ z : degreePart (part (S.sum T).toOther) j,
        z = ((f S T).hom j).hom (GradedTransfer.ι m n j hmn x y) := ⟨_, rfl⟩
      rw [← hz]
      have h₁ := product_mem_part hF (mem_partInDegree.1 hx) (mem_partInDegree.1 hy)
      rw [← (hval S T m n j hmn x y z).1 hz] at h₁
      obtain ⟨z', hz', e⟩ := (hpart S T (Fin.append k l)).ge h₁
      rwa [← (bijective_relabelMap hF (S.toOtherSum T)).injective e]
    · exact fun S T B hB => funext fun j => GradedTransfer.hom_ext_ι fun m n hmn x y =>
        (key S T B hB m n j hmn x y).2 (h S T m n x x.2 y y.2)

end Functor

/-- The parts of the multidegrees of the graded state spaces do not depend on the numbering of the
marked points of a disjoint union. -/
theorem map_gradedMultidegreePart {r : ℕ} [r.AtLeastTwo] (hr : ¬ 4 ∣ r) {P : Canon.StatePairing r}
    (hP : Canon.IsStatePairing P) [∀ S, Module.Finite ℂ (Canon.gradedStateSpace P S)]
    {μ : ∀ S T : Canon.DecoratedSurface r,
      Canon.gradedStateSpace P S ⊗[ℂ] Canon.gradedStateSpace P T →ₗ[ℂ]
        Canon.gradedStateSpace P (S.disjointUnion T)}
    {ε : ℂ →ₗ[ℂ] Canon.gradedStateSpace P (Canon.DecoratedSurface.empty r)}
    (hF : Canon.IsMonoidalFunctor (V := Canon.gradedStateSpace P) (Canon.gradedMultidegreePart P)
      (fun _ _ M F => Canon.IsGradedStateSpaceMap P M F) μ ε) (S T : DecoratedSurface r)
    (k : Fin (S.sum T).toOther.numComponents → ℤ) :
    (Canon.gradedMultidegreePart P (S.sum T).toOther k).map (relabelMap hF (S.toOtherSum T)) =
      Canon.gradedMultidegreePart P (S.toOther.disjointUnion T.toOther) k := by
  let L := S.toOtherSum T
  refine hP.map_gradedMultidegreePart_relabel hr L (Equiv.refl _) (fun i => ?_)
    (isMap_relabelMap hF L) (isMap_relabelMap hF L.symm) (fun y => ?_) k
  · exact DecoratedSurface.toOtherSum_basePoint S T i
  · exact LinearMap.congr_fun ((relabelMap_trans hF L.symm L).symm.trans
      (relabelMap_self hF fun x => L.toDiffeomorph.apply_symm_apply x)) y

end Links5.GradedFieldTheory

end
