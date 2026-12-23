import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.StatementNotions.WebsterWilliamson.GeometricPoint
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.FinallySmall
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The étale neighbourhoods of a geometric point

## Main results

* The category of the étale neighbourhoods of a geometric point is cofiltered.
* `WebsterWilliamson.QuotientStack.GeometricPoint.exists_lift`: a geometric point lifts to a
  morphism of every covering sieve, after a change of the étale neighbourhood.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

namespace LisseEtale

variable {p q r : LisseEtale S F}

/-- Morphisms to a scheme that become equal after a further morphism are equal if the maps of the
functions are. -/
theorem hom_ext_of_comp {f g : p ⟶ q} (h : q ⟶ r) (h₁ : f.algHom = g.algHom) (h₂ : f ≫ h = g ≫ h) :
    f = g := by
  refine Hom.ext h₁ ?_
  have h₃ := congrArg Hom.translation h₂
  rw [translation_comp, translation_comp, h₁] at h₃
  exact mul_left_cancel h₃

theorem IsEtale.of_comp {f : p ⟶ q} {g : q ⟶ r} (hg : IsEtale g) (hfg : IsEtale (f ≫ g)) :
    IsEtale f := by
  let : Algebra r.ring q.ring := g.algHom.toRingHom.toAlgebra
  let : Algebra q.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring p.ring := (f ≫ g).algHom.toRingHom.toAlgebra
  have : IsScalarTower r.ring q.ring p.ring := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale r.ring q.ring := hg
  have : Algebra.Etale r.ring p.ring := hfg
  exact Algebra.Etale.of_restrictScalars r.ring _ _

end LisseEtale

/-- Over an algebraically closed field, every prime ideal of a scheme is contained in the kernel of
the values at a point. -/
theorem LisseEtale.exists_value [IsAlgClosed F] (s : LisseEtale S F) (T : PrimeSpectrum s.ring) :
    ∃ z : s.ring →ₐ[k] F, z.comp s.structureMap = AlgHom.id k F ∧ ∀ a ∈ T.asIdeal, z a = 0 := by
  obtain ⟨m, hm, hT⟩ := T.asIdeal.exists_le_maximal T.isPrime.ne_top
  let : Algebra F s.ring := s.structureMap.toRingHom.toAlgebra
  let : Field (s.ring ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType F s.ring := s.finiteType
  have : Module.Finite F (s.ring ⧸ m) := finite_of_finite_type_of_isJacobsonRing F _
  let e : F ≃ₐ[F] s.ring ⧸ m := .ofBijective (Algebra.ofId _ _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F))
  have h (c : F) : e.symm (Ideal.Quotient.mk m (s.structureMap c)) = c := e.symm_apply_apply c
  refine ⟨⟨e.symm.toRingHom.comp (Ideal.Quotient.mk m), fun c ↦ ?_⟩, AlgHom.ext h, fun a ha ↦ ?_⟩
  · exact (congrArg (fun a ↦ e.symm (Ideal.Quotient.mk m a)) (s.structureMap.commutes c).symm).trans
      (h _)
  · exact (congrArg e.symm (Ideal.Quotient.eq_zero_iff_mem.2 (hT ha))).trans (map_zero e.symm)

namespace GeometricPoint

/-- The prime ideal of a geometric point. -/
def prime (P : GeometricPoint S F) : PrimeSpectrum P.scheme.ring :=
  (⊥ : PrimeSpectrum F).comap P.value.toRingHom

theorem comap_prime {P Q : GeometricPoint S F} (f : P ⟶ Q) :
    P.prime.comap f.1.algHom.toRingHom = Q.prime :=
  congrArg (fun g : Q.scheme.ring →ₐ[k] F ↦ (⊥ : PrimeSpectrum F).comap g.toRingHom) f.2.2

theorem eq_value (P : GeometricPoint S F) {z : P.scheme.ring →ₐ[k] F}
    (hz : z.comp P.scheme.structureMap = AlgHom.id k F) (h : ∀ a ∈ P.prime.asIdeal, z a = 0) :
    z = P.value := by
  refine AlgHom.ext fun a ↦ ?_
  let b := P.scheme.structureMap (P.value a)
  have h₁ : P.value b = P.value a := DFunLike.congr_fun P.value_comp_structureMap (P.value a)
  have h₂ : z b = P.value a := DFunLike.congr_fun hz (P.value a)
  have h₃ : z (a - b) = 0 := h _ (by
    change P.value (a - b) = 0
    rw [map_sub, h₁, sub_self])
  rw [map_sub, h₂] at h₃
  exact sub_eq_zero.1 h₃

/-- A geometric point lifts to every étale morphism `g` with its image in the range, after a change
of the étale neighbourhood. -/
theorem exists_lift [IsAlgClosed F] (P : GeometricPoint S F) {q r : LisseEtale S F}
    (f : P.scheme ⟶ r) {g : q ⟶ r} (hg : LisseEtale.IsEtale g) (T : PrimeSpectrum q.ring)
    (hT : P.prime.comap f.algHom.toRingHom = T.comap g.algHom.toRingHom) :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P) (b : Q.scheme ⟶ q), a.1 ≫ f = b ≫ g ∧
      ∀ x ∈ T.asIdeal, Q.value (b.algHom x) = 0 := by
  obtain ⟨s, a, b, U, ha, h, h₁, rfl⟩ := hg.exists_pullback P.prime T hT
  obtain ⟨z, hz, hU⟩ := s.exists_value U
  have hz' : (z.comp a.algHom).comp P.scheme.structureMap = AlgHom.id k F := by
    rw [AlgHom.comp_assoc, a.comp_structureMap, hz]
  refine ⟨⟨s, z, hz⟩, ⟨a, ha, P.eq_value hz' fun x hx ↦ hU _ ?_⟩, b, h, fun x hx ↦ hU _ hx⟩
  rw [← h₁] at hx
  exact hx

/-- An étale neighbourhood where a function is invertible. -/
theorem exists_isUnit (P : GeometricPoint S F) {d : P.scheme.ring} (hd : P.value d ≠ 0) :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P), IsUnit (a.1.algHom d) := by
  let A := Localization.Away d
  have : Algebra.Etale P.scheme.ring A := .of_isLocalizationAway d
  have hu : IsUnit (P.value.toRingHom d) := isUnit_iff_ne_zero.2 hd
  let z : A →ₐ[k] F := ⟨IsLocalization.Away.lift d hu, fun c ↦
    (congrArg _ (IsScalarTower.algebraMap_apply k P.scheme.ring A c)).trans
      ((IsLocalization.Away.lift_eq d hu _).trans (P.value.commutes c))⟩
  have hz : z.comp (P.scheme.ofEtaleMap A).algHom = P.value :=
    AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq d hu a
  have hd' : IsUnit (algebraMap P.scheme.ring A d) := IsLocalization.Away.algebraMap_isUnit d
  refine ⟨⟨P.scheme.ofEtale A, z, ?_⟩, ⟨P.scheme.ofEtaleMap A, P.scheme.isEtale_ofEtaleMap A, hz⟩,
    hd'⟩
  exact (congrArg (fun y : P.scheme.ring →ₐ[k] F ↦ y.comp P.scheme.structureMap) hz).trans
    P.value_comp_structureMap

/-- Two maps to a scheme that agree at a point agree on an étale neighbourhood, if they are equal
after an étale map. -/
theorem exists_comp_eq (P : GeometricPoint S F) {q r : LisseEtale S F} {f g : P.scheme ⟶ q}
    {h : q ⟶ r} (hh : LisseEtale.IsEtale h) (w : f ≫ h = g ≫ h)
    (hfg : P.value.comp f.algHom = P.value.comp g.algHom) :
    ∃ (P' : GeometricPoint S F) (a : P' ⟶ P), a.1 ≫ f = a.1 ≫ g := by
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  let : Algebra r.ring P.scheme.ring := (f ≫ h).algHom.toRingHom.toAlgebra
  have : Algebra.Etale r.ring q.ring := hh
  let t := Algebra.FormallyUnramified.elem r.ring q.ring
  let f' : q.ring →ₐ[r.ring] P.scheme.ring := ⟨f.algHom.toRingHom, fun _ ↦ rfl⟩
  let g' : q.ring →ₐ[r.ring] P.scheme.ring :=
    ⟨g.algHom.toRingHom, fun c ↦ congr(($w).algHom c).symm⟩
  let μ := Algebra.TensorProduct.productMap f' g'
  have hd (x : q.ring ⊗[r.ring] q.ring) :
      P.value (μ x) = P.value (f.algHom (Algebra.TensorProduct.lmul' r.ring x)) := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    | tmul x y =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, map_mul, map_mul]
      exact congrArg (_ * ·) congr($hfg y).symm
  obtain ⟨P', a, ha⟩ := P.exists_isUnit (d := μ t) (by
    rw [hd, Algebra.FormallyUnramified.lmul_elem, map_one, map_one]
    exact one_ne_zero)
  refine ⟨P', a, LisseEtale.hom_ext_of_comp h (AlgHom.ext fun x ↦ ?_) ?_⟩
  · have hx := congrArg μ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := r.ring) x)
    rw [map_mul, map_mul, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at hx
    refine (ha.mul_right_cancel ?_).symm
    exact (map_mul a.1.algHom ..).symm.trans
      ((congrArg a.1.algHom hx).trans (map_mul a.1.algHom ..))
  · rw [Category.assoc, w, Category.assoc]

instance [IsAlgClosed F] (P : GeometricPoint S F) : IsCofiltered (Over P) where
  nonempty := ⟨Over.mk (𝟙 P)⟩
  cone_objs W W' := by
    obtain ⟨Q, a, b, h, hb⟩ := W.left.exists_lift W.hom.1 W'.hom.2.1 W'.left.prime
      ((comap_prime W.hom).trans (comap_prime W'.hom).symm)
    have hb' : (Q.value.comp b.algHom).comp W'.left.scheme.structureMap = AlgHom.id k F := by
      rw [AlgHom.comp_assoc, b.comp_structureMap, Q.value_comp_structureMap]
    let b' : Q ⟶ W'.left := ⟨b, .of_comp W'.hom.2.1 (h ▸ a.2.1.comp W.hom.2.1),
      W'.left.eq_value hb' hb⟩
    exact ⟨Over.mk (a ≫ W.hom), Over.homMk a, Over.homMk b' (Subtype.ext h.symm), trivial⟩
  cone_maps W W' f g := by
    obtain ⟨Q, a, ha⟩ := W.left.exists_comp_eq W'.hom.2.1
      (congrArg Subtype.val (f.w.trans g.w.symm)) (f.left.2.2.trans g.left.2.2.symm)
    exact ⟨Over.mk (a ≫ W.hom), Over.homMk a, Over.OverMorphism.ext (Subtype.ext ha)⟩

/-- Every covering sieve contains a morphism from an étale neighbourhood. -/
theorem exists_mem_sieve [IsAlgClosed F] (P : GeometricPoint S F) ⦃X : LisseEtale S F⦄
    (R : Sieve X) (hR : R ∈ lisseEtaleTopology S F X) ⦃W : Over P⦄ (f : W.left.scheme ⟶ X) :
    ∃ (Y : LisseEtale S F) (g : Y ⟶ X) (_ : R g) (V : Over P) (q : V ⟶ W)
      (a : V.left.scheme ⟶ Y), a ≫ g = q.left.1 ≫ f := by
  obtain ⟨Y, g, hg, hg', T, hT⟩ := hR (W.left.prime.comap f.algHom.toRingHom)
  obtain ⟨Q, a, b, h, -⟩ := W.left.exists_lift f hg' T hT.symm
  exact ⟨Y, g, hg, Over.mk (a ≫ W.hom), Over.homMk a, b, h.symm⟩

theorem isEtale_of_isIso {p q : LisseEtale S F} (f : p ⟶ q) [IsIso f] : LisseEtale.IsEtale f := by
  refine .of_bijective
    (Function.bijective_iff_has_inverse.2 ⟨(inv f).algHom, fun a ↦ ?_, fun a ↦ ?_⟩)
  · exact DFunLike.congr_fun (congrArg LisseEtale.Hom.algHom (IsIso.inv_hom_id f)) a
  · exact DFunLike.congr_fun (congrArg LisseEtale.Hom.algHom (IsIso.hom_inv_id f)) a

/-- An isomorphism of schemes that maps one point to the other is an isomorphism of points. -/
def isoMk {P Q : GeometricPoint S F} (e : P.scheme ≅ Q.scheme)
    (he : P.value.comp e.hom.algHom = Q.value) : P ≅ Q where
  hom := ⟨e.hom, isEtale_of_isIso _, he⟩
  inv := ⟨e.inv, isEtale_of_isIso _, by
    rw [← he, AlgHom.comp_assoc, ← LisseEtale.algHom_comp, e.hom_inv_id]
    exact AlgHom.comp_id _⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance : EssentiallySmall.{0} (GeometricPoint S F) := by
  let D := Σ d : Skeleton (LisseEtale S F),
    {y : ((fromSkeleton _).obj d).ring →ₐ[k] F //
      y.comp ((fromSkeleton _).obj d).structureMap = AlgHom.id k F}
  let f (d : D) : Skeleton (GeometricPoint S F) := toSkeleton ⟨(fromSkeleton _).obj d.1, d.2⟩
  have hf : Function.Surjective f := fun X ↦ by
    obtain ⟨P, rfl⟩ := Quotient.exists_rep X
    let e : (fromSkeleton _).obj (toSkeleton P.scheme) ≅ P.scheme := fromSkeletonToSkeletonIso _
    let Q : GeometricPoint S F := ⟨(fromSkeleton _).obj (toSkeleton P.scheme),
      P.value.comp e.inv.algHom, by
        rw [AlgHom.comp_assoc, e.inv.comp_structureMap, P.value_comp_structureMap]⟩
    exact ⟨⟨_, Q.2⟩, congr_toSkeleton_of_iso (isoMk e.symm rfl).symm⟩
  exact (essentiallySmall_iff _).2 ⟨small_of_surjective hf, inferInstance⟩

instance (P : GeometricPoint S F) : InitiallySmall.{0} (Over P) :=
  have : InitiallySmall.{0} (GeometricPoint S F) := initiallySmall_of_essentiallySmall _
  inferInstance

end GeometricPoint

end WebsterWilliamson.QuotientStack
