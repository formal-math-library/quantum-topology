/-
Maps of families of schemes that are isomorphisms on the fibres.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.FibrewiseInjective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Nakayama

/-!
# Maps of families that are isomorphisms on the fibres

Let `C` be a proper flat family over an affine scheme of finite type over an algebraically closed
field. A map to another family that is an isomorphism on the fibres over all closed points of the
base is an isomorphism.

## Main definitions

* `StatementNotions.HasIsoFibres`: a map that is an isomorphism on the fibres.

## Main results

* `StatementNotions.bijective_algebraMap_of_forall`: finite algebras.
* `StatementNotions.HasIsoFibres.isIso`: proper families of schemes.
-/

open TensorProduct

namespace StatementNotions

section Ring

variable {R : Type*} [CommRing R]

/-- A finitely generated module is zero if it is its own multiple by every maximal ideal. -/
theorem eq_bot_of_forall_le_smul {M : Type*} [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : N.FG) (h : ∀ n : Ideal R, n.IsMaximal → N ≤ n • N) : N = ⊥ := by
  rw [← Submodule.annihilator_eq_top_iff]
  by_contra hne
  obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨r, hr, hr'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul n N hN (h n hn)
  refine hn.ne_top ((Ideal.eq_top_iff_one n).2 ?_)
  have := n.sub_mem (hle (Submodule.mem_annihilator.2 hr')) hr
  rwa [sub_sub_cancel] at this

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A R] [Algebra A B] [Algebra R B]
  [IsScalarTower A R B]

/-- If the target of a surjection of algebras is flat, an element of the kernel that lies in a
multiple of the source lies in this multiple of the kernel. -/
theorem mem_smul_ker_of_flat [Module.Flat A B] (hs : Function.Surjective (algebraMap R B))
    {m : Ideal A} {x : R} (hx : algebraMap R B x = 0) (hm : x ∈ m • (⊤ : Submodule A R)) :
    x ∈ m.map (algebraMap A R) • RingHom.ker (algebraMap R B) := by
  rw [← Submodule.span_univ, ← Set.range_id, Submodule.mem_ideal_smul_span_iff_exists_sum] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  have h0 : ∑ i : a.support, a i • algebraMap R B i = 0 := by
    rw [← hx, Finsupp.sum, map_sum, Finset.sum_coe_sort a.support fun r => a r • algebraMap R B r]
    exact Finset.sum_congr rfl fun i _ => (map_smul (IsScalarTower.toAlgHom A R B) _ _).symm
  obtain ⟨k, b, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h0
  choose s hs using fun j => hs (y j)
  have h3 : (a.sum fun i c => c • id i) = ∑ i : a.support, a i • ((i : R) - ∑ j, b i j • s j) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, id_eq]
    rw [Finset.sum_comm, eq_comm, sub_eq_self]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_smul, h2, zero_smul]
  rw [h3]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← algebraMap_smul R (a i)]
  refine Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (ha i)) ?_
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_sum]
  exact (h1 i).trans (Finset.sum_congr rfl fun j _ => by
    rw [← hs]
    exact (map_smul (IsScalarTower.toAlgHom A R B) _ _).symm)

/-- **A finite algebra `B` over a Noetherian ring `R` that is flat over `A` is `R`**, if this is so
modulo an ideal of `A` below every maximal ideal of `R`. -/
theorem bijective_algebraMap_of_forall [IsNoetherianRing R] [Module.Finite R B] [Module.Flat A B]
    (h : ∀ n : Ideal R, n.IsMaximal → ∃ m : Ideal A, m.map (algebraMap A R) ≤ n ∧
      Function.Bijective (algebraMap (R ⧸ m.map (algebraMap A R))
        ((R ⧸ m.map (algebraMap A R)) ⊗[R] B))) :
    Function.Bijective (algebraMap R B) := by
  have ht (I : Ideal R) (r : R) : algebraMap (R ⧸ I) ((R ⧸ I) ⊗[R] B) (Ideal.Quotient.mk I r) =
      1 ⊗ₜ algebraMap R B r := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have hs : Function.Surjective (algebraMap R B) := by
    have hQ : (⊤ : Submodule R (B ⧸ LinearMap.range (Algebra.linearMap R B))) = ⊥ := by
      refine eq_bot_of_forall_le_smul Module.Finite.fg_top fun n hn q _ => ?_
      obtain ⟨m, hmn, hm⟩ := h n hn
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨t, ht'⟩ := hm.2 (1 ⊗ₜ b)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [ht, eq_comm, ← sub_eq_zero, ← TensorProduct.tmul_sub,
        one_tmul_eq_zero_iff_mem_smul_top] at ht'
      have h1 := Submodule.mem_map_of_mem (f := (LinearMap.range (Algebra.linearMap R B)).mkQ) ht'
      rw [Submodule.map_smul'', map_sub] at h1
      have h2 : (LinearMap.range (Algebra.linearMap R B)).mkQ (algebraMap R B r) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨r, rfl⟩
      rw [h2, sub_zero] at h1
      exact Submodule.smul_mono hmn le_top h1
    intro b
    have := hQ.le (Submodule.mem_top (x := Submodule.Quotient.mk b))
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, hs⟩
  have : RingHom.ker (algebraMap R B) = ⊥ := by
    refine eq_bot_of_forall_le_smul (IsNoetherian.noetherian _) fun n hn x hx => ?_
    obtain ⟨m, hmn, hm⟩ := h n hn
    refine Submodule.smul_mono_left hmn (mem_smul_ker_of_flat hs hx ?_)
    rw [Ideal.smul_top_eq_map]
    refine Ideal.Quotient.eq_zero_iff_mem.1 (hm.1 ?_)
    rw [ht, hx, TensorProduct.tmul_zero, map_zero]
  exact (this.le hx : x ∈ (⊥ : Ideal R))

end Ring

open CategoryTheory AlgebraicGeometry Limits

universe u

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {C P : Scheme.{u}}
  {h : C ⟶ P} {q : P ⟶ Spec (.of A)}

variable (k h q) in
/-- The map `h` of schemes over `Spec A` is an isomorphism on the fibres over the points of `Spec A`
with values in the field `k`, and so over every scheme `T` over such a point. -/
def HasIsoFibres : Prop :=
  ∀ (p : A →ₐ[k] k) ⦃T Z : Scheme.{u}⦄ (a : Z ⟶ C) (b : Z ⟶ T) (j : T ⟶ P)
    (t : T ⟶ Spec (.of k)), IsPullback a b h j →
      j ≫ q = t ≫ Spec.map (CommRingCat.ofHom (p : A →+* k)) → IsIso b

namespace HasIsoFibres

/-- It is enough to look at the fibres themselves. -/
theorem of_fibre (H : ∀ p : A →ₐ[k] k, ∃ (C₀ P₀ : Scheme.{u}) (c : C₀ ⟶ C) (h₀ : C₀ ⟶ P₀)
    (i : P₀ ⟶ P) (t : P₀ ⟶ Spec (.of k)), IsPullback c h₀ h i ∧
      IsPullback i t q (Spec.map (CommRingCat.ofHom (p : A →+* k))) ∧ IsIso h₀) :
    HasIsoFibres k h q := fun p T Z a b j t hs hj => by
  obtain ⟨C₀, P₀, c, h₀, i, t₀, h1, h2, h3⟩ := H p
  let j' : T ⟶ P₀ := h2.lift j t hj
  have hj' : j' ≫ i = j := h2.lift_fst _ _ _
  let a' : Z ⟶ C₀ := h1.lift a (b ≫ j') (by rw [Category.assoc, hj', hs.w])
  have ha' : a' ≫ c = a := h1.lift_fst _ _ _
  have sq : IsPullback a' b h₀ j' := by
    refine IsPullback.of_right (h₁₂ := c) (h₂₂ := i) (v₁₃ := h) ?_ (h1.lift_snd _ _ _) h1
    rwa [ha', hj']
  exact (MorphismProperty.isomorphisms Scheme).of_isPullback sq h3

/-- Inverse images of maps with isomorphic fibres. -/
theorem baseChange (H : HasIsoFibres k h q) {C' P' : Scheme.{u}} {c : C' ⟶ C} {h' : C' ⟶ P'}
    {i : P' ⟶ P} (sq : IsPullback c h' h i) : HasIsoFibres k h' (i ≫ q) :=
  fun p _ _ a b j t hs hj =>
    H p (a ≫ c) b (j ≫ i) t (hs.paste_horiz sq) (by rw [Category.assoc, hj])

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- A finite map of affine schemes that is an isomorphism on the fibres. -/
theorem isIso_SpecMap {R B : CommRingCat.{u}} {φ : R ⟶ B} {χ : CommRingCat.of A ⟶ R}
    (H : HasIsoFibres k (Spec.map φ) (Spec.map χ)) (hφ : φ.hom.Finite) (hχ : χ.hom.FiniteType)
    (hflat : (χ ≫ φ).hom.Flat) : IsIso (Spec.map φ) := by
  let _ : Algebra R B := φ.hom.toAlgebra
  let _ : Algebra A R := χ.hom.toAlgebra
  let _ : Algebra A B := (χ ≫ φ).hom.toAlgebra
  let _ : Algebra k R := (χ.hom.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower A R B := .of_algebraMap_eq' rfl
  have : IsScalarTower k A R := .of_algebraMap_eq' rfl
  have : Module.Finite R B := hφ
  have : Module.Flat A B := hflat
  have : Algebra.FiniteType A R := hχ
  have : Algebra.FiniteType k R := .trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine isIso_SpecMap_iff.2 (bijective_algebraMap_of_forall (A := A) fun n hn => ?_)
  let _ := Ideal.Quotient.field n
  have : Algebra.FiniteType k (R ⧸ n) := .trans (S := R) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ n)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ n))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let p : A →ₐ[k] k := (e.symm : (R ⧸ n) →ₐ[k] k).comp
    ((Ideal.Quotient.mkₐ k n).comp (IsScalarTower.toAlgHom k A R))
  let I := (RingHom.ker p).map (algebraMap A R)
  refine ⟨RingHom.ker p, Ideal.map_le_iff_le_comap.2 fun a ha => ?_, ?_⟩
  · exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 (e.symm.map_eq_zero_iff.1 ha))
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R (R ⧸ I) B)
  refine isIso_SpecMap_iff.1
    (H p _ _ _ (Spec.map (CommRingCat.ofHom (algebraMap k (R ⧸ I)))) sq.flip ?_)
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  have ha : a - algebraMap k A (p a) ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
    rfl
  have := Ideal.mem_map_of_mem (algebraMap A R) ha
  rw [map_sub] at this
  exact Ideal.Quotient.eq.2 this

/-- A finite map to an affine scheme that is an isomorphism on the fibres. -/
theorem isIso_of_isAffine {R : CommRingCat.{u}} {h : C ⟶ Spec R} {q : Spec R ⟶ Spec (.of A)}
    (H : HasIsoFibres k h q) [IsFinite h] [LocallyOfFiniteType q] [Flat (h ≫ q)] : IsIso h := by
  have : IsAffine C := isAffine_of_isAffineHom h
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (C.isoSpec.inv ≫ h)
  obtain ⟨χ, rfl⟩ := Spec.map_surjective q
  have H' := H.baseChange (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩ :
    IsPullback C.isoSpec.inv (C.isoSpec.inv ≫ h) h (𝟙 _))
  rw [Category.id_comp, ← hφ] at H'
  have h1 : IsFinite (Spec.map φ) := hφ ▸ inferInstance
  have h2 : Flat (Spec.map (χ ≫ φ)) := by
    rw [Spec.map_comp, hφ, Category.assoc]
    infer_instance
  have := H'.isIso_SpecMap ((IsFinite.SpecMap_iff _).1 h1)
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 inferInstance)
    (Flat.SpecMap_iff.1 h2)
  rw [hφ] at this
  exact IsIso.of_isIso_comp_left C.isoSpec.inv h

/-- **A finite map from a flat family is an isomorphism**, if it is one on the fibres. -/
theorem isIso_of_isFinite (H : HasIsoFibres k h q) [IsFinite h] [LocallyOfFiniteType q]
    [Flat (h ≫ q)] : IsIso h := by
  have key (R : CommRingCat.{u}) (i : Spec R ⟶ P) (_ : IsOpenImmersion i) :
      IsIso (pullback.snd h i) := by
    have : Flat (pullback.snd h i ≫ i ≫ q) := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
      infer_instance
    exact (H.baseChange (IsPullback.of_hasPullback h i)).isIso_of_isAffine
  exact IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    P.affineCover fun i => key _ _ (P.affineCover.map_prop i)

/-- **A map from a proper flat family is an isomorphism**, if it is one on the fibres over the
closed points of the base. -/
theorem isIso (H : HasIsoFibres k h q) [IsProper (h ≫ q)] [Flat (h ≫ q)] [IsSeparated q]
    [LocallyOfFiniteType q] : IsIso h := by
  have : IsProper h := .of_comp h q
  let s : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)
  have hqf : h.quasiFiniteLocus = ⊤ := by
    by_contra hne
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (h ≫ q)
    obtain ⟨x, hx, hxc⟩ := h.quasiFiniteLocus.isOpen.isClosed_compl.exists_closed_singleton
      (Set.nonempty_compl.2 fun h' => hne (TopologicalSpace.Opens.ext h'))
    refine hx ?_
    let σ := pointOfClosedPoint ((h ≫ q) ≫ s) x hxc
    have hσ : σ ≫ (h ≫ q) ≫ s = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    obtain ⟨p, hp⟩ := Spec.map_surjective (σ ≫ h ≫ q)
    have hp' : CommRingCat.ofHom (algebraMap k A) ≫ p = 𝟙 _ := Spec.map_injective (by
      rw [Spec.map_comp, hp, Spec.map_id, ← hσ, Category.assoc])
    have := H { p.hom with commutes' := fun c => congr($hp' c) } _ _ (σ ≫ h) (𝟙 _)
      (IsPullback.of_hasPullback h (σ ≫ h)) (by
        rw [Category.id_comp, Category.assoc]
        exact hp.symm)
    let pt : Spec (.of k) := IsLocalRing.closedPoint k
    have hpt : (σ ≫ h) pt = h x := congrArg h (pointOfClosedPoint_apply _ x hxc pt)
    have hz (y : C) (hy : h y = h x) :
        ∃ z : (pullback h (σ ≫ h) : Scheme.{u}), pullback.fst h (σ ≫ h) z = y :=
      let ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback y pt (hy.trans hpt.symm)
      ⟨z, hz⟩
    have hfin : Finite (h ⁻¹' {h x}) := by
      refine (Set.subsingleton_of_forall_eq x fun y hy => ?_).finite.to_subtype
      obtain ⟨z, rfl⟩ := hz y hy
      obtain ⟨z', hz'⟩ := hz x rfl
      rw [← hz']
      exact congrArg _ ((pullback.snd h (σ ≫ h)).homeomorph.injective (Subsingleton.elim _ _))
    have : Finite (h.fiber (h x)) := (h.fiberHomeo (h x)).finite_iff.mpr hfin
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  have := h.quasiFiniteLocus_eq_top_iff.1 hqf
  have := IsFinite.of_isProper_of_locallyQuasiFinite h
  exact H.isIso_of_isFinite

end HasIsoFibres

end StatementNotions
