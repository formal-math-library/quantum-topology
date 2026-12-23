import Canon.Lemmas.MainEquivalence.Zeros.FlatZeros
import Canon.Lemmas.MainEquivalence.Zeros.RegularFamilies
import Canon.Lemmas.MainEquivalence.Zeros.TorsorEquations
import Canon.Lemmas.MainEquivalence.Zeros.ZerosScheme
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Divisible functions on torsors

Let `T` be a torsor on a family of smooth projective curves over an affine base, and `b` a function
on `T` whose zeros come from a locally principal ideal on the family that is not zero on the
fibres. The changes of the base after which `b` divides another function are those that kill
finitely many functions on the base.

The zeros are finite, flat and of finite presentation over the base, and a function is divisible if
it vanishes on the restriction of the torsor to the zeros.

## Main results

* `MainEquivalence.exists_finset_appTop_eq_zero`: functions on torsors over a finite flat scheme.
* `MainEquivalence.exists_finset_exists_mul_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open scoped TensorProduct MonObj

namespace MainEquivalence

/-- Two pushouts of rings with the same first map into the same ring. -/
theorem exists_ringEquiv_of_isPushout {R S A B C N : CommRingCat.{u}} {f : R ⟶ A} {g : R ⟶ B}
    {f' : S ⟶ A} {g' : S ⟶ C} {a : A ⟶ N} {b : B ⟶ N} {c : C ⟶ N} (h : IsPushout f g a b)
    (h' : IsPushout f' g' a c) :
    let _ := f.hom.toAlgebra
    let _ := g.hom.toAlgebra
    let _ := f'.hom.toAlgebra
    let _ := g'.hom.toAlgebra
    ∃ e : A ⊗[R] B ≃+* A ⊗[S] C, ∀ x, e (x ⊗ₜ 1) = x ⊗ₜ 1 := by
  let _ := f.hom.toAlgebra
  let _ := g.hom.toAlgebra
  let _ := f'.hom.toAlgebra
  let _ := g'.hom.toAlgebra
  let i := (CommRingCat.isPushout_tensorProduct R A B).isoIsPushout _ _ h
  let i' := (CommRingCat.isPushout_tensorProduct S A C).isoIsPushout _ _ h'
  have hi := IsPushout.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct R A B) h
  have hi' := IsPushout.inl_isoIsPushout_inv _ _ (CommRingCat.isPushout_tensorProduct S A C) h'
  exact ⟨(i ≪≫ i'.symm).commRingCatIsoToRingEquiv, fun x =>
    (congrArg i'.inv congr($hi x)).trans congr($hi' x)⟩

/-- **Functions on a torsor over a finite flat scheme** vanish after a change of the base exactly if
it kills finitely many functions. -/
theorem exists_finset_appTop_eq_zero {k : Type u} [Field k] {Γ D : Over (Spec (CommRingCat.of k))}
    [GrpObj Γ] [IsAffineHom Γ.hom] (P : SchemeTorsor Γ D) {A : CommRingCat.{u}}
    (p : D.left ⟶ Spec A) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (w : Γ(P.tot.left, ⊤)) : ∃ t : Finset A, ∀ {A' : CommRingCat.{u}} (φ : A ⟶ A') {P' : Scheme.{u}}
      (a : P' ⟶ P.tot.left) (b : P' ⟶ Spec A'), IsPullback a b (P.proj.left ≫ p) (Spec.map φ) →
        (a.appTop w = 0 ↔ ∀ r ∈ t, φ r = 0) := by
  have : IsAffine D.left := isAffine_of_isAffineHom p
  have := P.isAffineHom_proj
  have hP : IsAffine P.tot.left := isAffine_of_isAffineHom P.proj.left
  have hΓ : IsAffine Γ.left := isAffine_of_isAffineHom Γ.hom
  let _ : Algebra Γ(Spec A, ⊤) Γ(D.left, ⊤) := p.appTop.hom.toAlgebra
  let _ : Algebra Γ(D.left, ⊤) Γ(P.tot.left, ⊤) := P.proj.left.appTop.hom.toAlgebra
  let _ : Algebra Γ(Spec A, ⊤) Γ(P.tot.left, ⊤) := (P.proj.left ≫ p).appTop.hom.toAlgebra
  have : IsScalarTower Γ(Spec A, ⊤) Γ(D.left, ⊤) Γ(P.tot.left, ⊤) := .of_algebraMap_eq' rfl
  have : Module.Finite Γ(Spec A, ⊤) Γ(D.left, ⊤) := p.finite_appTop
  have : Module.Flat Γ(Spec A, ⊤) Γ(D.left, ⊤) := p.flat_appTop
  have : Algebra.FinitePresentation Γ(Spec A, ⊤) Γ(D.left, ⊤) := p.finitePresentation_appTop
  have : Module.FinitePresentation Γ(Spec A, ⊤) Γ(D.left, ⊤) :=
    .of_finite_of_finitePresentation _ _
  have : Module.Projective Γ(Spec A, ⊤) Γ(D.left, ⊤) := Module.Flat.projective_of_finitePresentation
  have : Module.FaithfullyFlat Γ(D.left, ⊤) Γ(P.tot.left, ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).1 ⟨P.flat, P.surjective⟩
  let i := Scheme.ΓSpecIso (CommRingCat.of k)
  let _ : Algebra k Γ(Γ.left, ⊤) := (i.inv ≫ Γ.hom.appTop).hom.toAlgebra
  let _ : Algebra k Γ(P.tot.left, ⊤) := (i.inv ≫ P.tot.hom.appTop).hom.toAlgebra
  have h₁ : IsPushout P.proj.left.appTop P.proj.left.appTop (fst P.tot Γ).left.appTop
      P.act.left.appTop := isPushout_appTop_of_isPullback (P.isPullback.map (Over.forget _)).flip
  have h₂ : IsPullback (fst P.tot Γ).left (snd P.tot Γ).left P.tot.hom Γ.hom :=
    IsPullback.of_hasPullback _ _
  have h₃ : IsPushout (i.inv ≫ P.tot.hom.appTop) (i.inv ≫ Γ.hom.appTop) (fst P.tot Γ).left.appTop
      (snd P.tot Γ).left.appTop := (isPushout_appTop_of_isPullback h₂).of_iso i (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨e, he⟩ := exists_ringEquiv_of_isPushout h₁ h₃
  obtain ⟨t, ht⟩ := exists_finset_tmul_eq_zero (A := Γ(Spec A, ⊤)) e he w
  classical
  refine ⟨t.image (Scheme.ΓSpecIso A).hom, fun {A'} φ {P'} a b h => ?_⟩
  let _ : Algebra Γ(Spec A, ⊤) Γ(Spec A', ⊤) := (Spec.map φ).appTop.hom.toAlgebra
  have h₄ := (isPushout_appTop_of_isPullback h).flip
  have h₅ := CommRingCat.isPushout_tensorProduct Γ(Spec A, ⊤) Γ(Spec A', ⊤) Γ(P.tot.left, ⊤)
  let j := (h₅.isoIsPushout _ _ h₄).commRingCatIsoToRingEquiv
  have hj : j (1 ⊗ₜ w) = a.appTop w := congr($(IsPushout.inr_isoIsPushout_hom _ _ h₅ h₄) w)
  rw [← hj, map_eq_zero_iff j j.injective, ht, Finset.forall_mem_image]
  refine forall₂_congr fun r _ => ?_
  rw [show φ ((Scheme.ΓSpecIso A).hom r) = (Scheme.ΓSpecIso A').hom ((Spec.map φ).appTop r) from
    congr($(Scheme.ΓSpecIso_naturality φ) r).symm]
  exact (map_eq_zero_iff _ (Scheme.ΓSpecIso A').commRingCatIsoToRingEquiv.injective).symm

/-- A function lies in the kernel of a map exactly if its inverse image is zero. -/
theorem forall_mem_ker_iff {Z W : Scheme.{u}} (q : W ⟶ Z) [QuasiCompact q] {w : Γ(Z, ⊤)} :
    (∀ U : Z.affineOpens, Z.presheaf.map (homOfLE le_top).op w ∈ q.ker.ideal U) ↔
      q.appTop w = 0 := by
  have h (U : Z.affineOpens) : q.app U.1 (Z.presheaf.map (homOfLE le_top).op w) =
      W.presheaf.map (homOfLE le_top).op (q.appTop w) :=
    congr($(q.naturality (homOfLE le_top).op) w)
  simp only [Scheme.Hom.ker_apply, RingHom.mem_ker]
  refine ⟨fun hw => ?_, fun hw U => (h U).trans (by rw [hw, map_zero])⟩
  refine W.sheaf.eq_of_locally_eq' (fun U : Z.affineOpens => q ⁻¹ᵁ U.1) ⊤
    (fun _ => homOfLE le_top) ?_ _ _ fun U => (h U).symm.trans ((hw U).trans (map_zero _).symm)
  rw [← q.preimage_iSup, iSup_affineOpens_eq_top]
  exact le_rfl

/-- Multiples of a function whose zeros have regular equations. -/
theorem exists_mul_eq_iff {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))}
    {f g : Z ⟶ lineMonoid k} (hg : HasRegularEquations ((lineZero k).comap g.left)) :
    (∃ c, c * g = f) ↔ ∀ U : Z.left.affineOpens,
      Z.left.presheaf.map (homOfLE le_top).op (coordinateOfMap f) ∈
        ((lineZero k).comap g.left).ideal U := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩ U
    rw [ideal_comap_lineZero, coordinateOfMap_mul, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · obtain ⟨c, hc⟩ := hg.exists_mul_eq (ideal_comap_lineZero g) h
    obtain ⟨c, rfl⟩ := exists_coordinateOfMap_eq c
    exact ⟨c, coordinateOfMap_injective ((coordinateOfMap_mul _ _).trans hc)⟩

/-- **Divisibility of functions on a torsor** on a family of curves is given by finitely many
functions on the base. -/
theorem exists_finset_exists_mul_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X Γ : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [GrpObj Γ]
    [IsAffineHom Γ.hom] {A : CommAlgCat.{u} k}
    (T : SchemeTorsor Γ (X ⊗ (algSpec (.of k)).obj (op A)))
    {J : (X ⊗ (algSpec (.of k)).obj (op A)).left.IdealSheafData} (hJ : IsLocallyPrincipal J)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op A)),
        J.comap (X ◁ y).left ≠ ⊥)
    (b w : T.tot ⟶ lineMonoid k) (hb : J.comap T.proj.left = (lineZero k).comap b.left) :
    ∃ t : Finset A, ∀ {A' : CommAlgCat.{u} k} (φ : A ⟶ A'),
      (∃ c, c * (T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op) ≫ b) =
        T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op) ≫ w) ↔ ∀ a ∈ t, φ a = 0 := by
  have hr {A' : CommAlgCat.{u} k} (φ : A ⟶ A') :
      HasRegularEquations (J.comap (X ◁ (algSpec (.of k)).map φ.op).left) := by
    refine hasRegularEquations_of_comap_ne_bot (hJ.comap _) fun K _ _ _ y => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
    exact h K _
  -- the zeros are finite and flat
  let Y := X ⊗ (algSpec (.of k)).obj (op A)
  let i : Over.mk (J.subschemeι ≫ Y.hom) ⟶ Y := Over.homMk J.subschemeι
  let P := T.pullback i
  let f : Y.left ⟶ Spec (.of A) := (snd X ((algSpec (.of k)).obj (op A))).left
  let p : (Over.mk (J.subschemeι ≫ Y.hom)).left ⟶ Spec (.of A) := J.subschemeι ≫ f
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Smooth (snd X ((algSpec (.of k)).obj (op A))).left := by
    rw [Over.snd_left]
    infer_instance
  have : Smooth f := this
  have : Flat p := flat_subschemeι_comp f hJ fun {A'} φ => by
    let _ := (φ.hom.comp (algebraMap k A)).toAlgebra
    let φ' : A ⟶ .of k A' := CommAlgCat.ofHom ⟨φ.hom, fun _ => rfl⟩
    exact ⟨_, _, _, isPullback_whiskerLeft_left X ((algSpec (.of k)).map φ'.op), hr φ'⟩
  have := hJ.locallyOfFinitePresentation
  have : LocallyOfFinitePresentation p := inferInstanceAs (LocallyOfFinitePresentation (_ ≫ _))
  have : IsFinite p := isFinite_subschemeι_snd h
  obtain ⟨t, ht⟩ := exists_finset_appTop_eq_zero P p (coordinateOfMap (T.pullbackFst i ≫ w))
  refine ⟨t, fun {A'} φ => ?_⟩
  -- the inverse image of the zeros after a change of the base
  let g := X ◁ (algSpec (.of k)).map φ.op
  let q := ((T.pullback g).proj ≫ g).left
  have hq : J.comap q = (lineZero k).comap (T.pullbackFst g ≫ b).left := by
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, ← hb, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, T.pullbackFst_proj]
  have hq' : HasRegularEquations (J.comap q) := by
    have := (T.pullback g).flat
    exact (Scheme.IdealSheafData.comap_comp J (T.pullback g).proj.left g.left) ▸ (hr φ).comap _
  have h₁ : IsPullback (T.pullbackFst i).left P.proj.left T.proj.left J.subschemeι :=
    (T.isPullback_pullbackFst i).map (Over.forget _)
  have h₂ : IsPullback (T.pullbackFst g).left (T.pullback g).proj.left T.proj.left g.left :=
    (T.isPullback_pullbackFst g).map (Over.forget _)
  let r := Limits.pullback.fst q J.subschemeι
  let a := h₁.lift (r ≫ (T.pullbackFst g).left) (Limits.pullback.snd q J.subschemeι)
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) h₂.w).trans Limits.pullback.condition))
  have ha : a ≫ (T.pullbackFst i).left = r ≫ (T.pullbackFst g).left := h₁.lift_fst _ _ _
  have h₃ : IsPullback a r (T.pullbackFst i).left (T.pullbackFst g).left := by
    refine IsPullback.of_right ?_ ha h₁.flip
    rw [h₂.w, h₁.lift_snd]
    exact (IsPullback.of_hasPullback q J.subschemeι).flip
  have h₄ := h₃.paste_vert (h₂.paste_vert
    (isPullback_whiskerLeft_left X ((algSpec (.of k)).map φ.op)))
  rw [reassoc_of% h₁.w] at h₄
  rw [exists_mul_eq_iff (hq ▸ hq'), ← hq]
  refine (forall_mem_ker_iff r).trans (Iff.trans ?_
    (ht (CommRingCat.ofHom φ.hom.toRingHom) a _ h₄))
  rw [coordinateOfMap_comp, coordinateOfMap_comp]
  exact Eq.congr (congr(($ha).appTop (coordinateOfMap w))).symm rfl

end MainEquivalence

end
