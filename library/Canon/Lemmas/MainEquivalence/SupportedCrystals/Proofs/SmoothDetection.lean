import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Crystals are zero if they are so at smooth families

A crystal on a prestack in groupoids whose points over reduced algebras come from points over
algebras of finite type is zero over a locally closed part as soon as every smooth connected family
in this part has a dominant extension along which the crystal is zero.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_smoothPoints`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite DerivedGeometry LanglandsSpectral SatakeTheory.OneLabel
open scoped TensorProduct
open LanglandsTheory.Kashiwara (CutOut)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Algebra

variable {k : Type u} [Field k]

/-- A map from an algebra of finite type to a field passes through a smooth subalgebra. -/
theorem exists_smooth_injective_factor [PerfectField k] {A L : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field L] [Algebra k L] (w : A →ₐ[k] L) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra k D) (g : A →ₐ[k] D) (i : D →ₐ[k] L),
      i.comp g = w ∧ Function.Injective i ∧ Algebra.Smooth k D := by
  have : Algebra.FiniteType k w.range := .of_surjective w.rangeRestrict w.rangeRestrict_surjective
  obtain ⟨t, ht, hs⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) w.range
  replace hs := hs 1
  rw [mul_one] at hs
  have hz (s : Submonoid.powers t) : IsUnit (w.range.val s) := by
    obtain ⟨_, j, rfl⟩ := s
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 fun h => ht (Subtype.ext h)).pow j
  refine ⟨Localization.Away t, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k w.range _).comp w.rangeRestrict, IsLocalization.liftAlgHom hz,
    AlgHom.ext fun x => IsLocalization.lift_eq _ _, ?_, hs⟩
  exact (IsLocalization.lift_injective_iff hz).2 fun x y =>
    ⟨fun h => congrArg w.range.val (IsLocalization.injective (Localization.Away t)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht) h), fun h => congrArg _ (Subtype.ext h)⟩

/-- A field and an algebra over a common subalgebra map to a common field. -/
theorem exists_common_field {D L R : Type u} [CommRing D] [Algebra k D] [Field L] [Algebra k L]
    [CommRing R] [Algebra k R] {i : D →ₐ[k] L} (hi : Function.Injective i) {j : D →ₐ[k] R}
    (hj : Function.Injective j) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L') (r : R →ₐ[k] L'),
      g.comp i = r.comp j := by
  have := hi.isDomain i
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_comap_le_prime (f := j) (⊥ : Ideal D) ⊥
    fun x hx => hj ((show j x = 0 from hx).trans (map_zero j).symm)
  let _ := i.toAlgebra
  let _ := ((Ideal.Quotient.mkₐ k Q).comp j).toAlgebra
  have : IsScalarTower k D L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower k D (R ⧸ Q) :=
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ k Q).comp j).commutes x).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain D L (R ⧸ Q) hi
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      hQ (show j x ∈ Q from Ideal.Quotient.eq_zero_iff_mem.1 hx))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[D] (R ⧸ Q))
  refine ⟨_, Ideal.Quotient.field m, inferInstance,
    (Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeLeft,
    ((Ideal.Quotient.mkₐ k m).comp (Algebra.TensorProduct.includeRight.restrictScalars k)).comp
      (Ideal.Quotient.mkₐ k Q), AlgHom.ext fun x => congrArg (Ideal.Quotient.mk m) ?_⟩
  exact (Algebra.TensorProduct.algebraMap_apply x).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' x)

end Algebra

section Points

variable {k : Type u} [Field k] {W : ClassicalPrestack k}

/-- A point with a morphism from `x` is reached from the points of the algebra of `x`. -/
theorem reached_pointsTo {x a : W.obj} (m : x ⟶ a) : Tori.reached (pointsTo x) a := by
  let e : (coyoneda.obj (op (W.p.obj x))).Elements := ⟨W.p.obj a, W.p.map m⟩
  obtain ⟨θ, -, -⟩ := W.exists_factor (pointLiftHom x e) m (eqToHom (obj_pointLift x e)) (by
    rw [map_pointLiftHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact ⟨e, ⟨θ⟩⟩

/-- Every map of algebras comes from one of points. -/
theorem exists_hom_of_map {a : W.obj} {P : ∀ {R : CommAlgCat.{u} k}, (W.p.obj a ⟶ R) → Prop}
    {R : CommAlgCat.{u} k} {g : W.p.obj a ⟶ R} (hg : P g) :
    ∃ (b : W.obj) (m : a ⟶ b), P (W.p.map m) := by
  obtain ⟨b, m, hm⟩ := W.exists_lift a g
  obtain rfl := IsHomLift.codomain_eq W.p g m
  exact ⟨b, m, (by simpa using IsHomLift.fac' W.p g m : W.p.map m = g) ▸ hg⟩

/-- A morphism of points passes through a point over each finitely generated subalgebra that
contains the image. -/
theorem exists_factor_subalgebra {x a : W.obj} (m : x ⟶ a) {B : Subalgebra k (W.p.obj a)}
    (hB : B.FG) (hm : (W.p.map m).hom.range ≤ B) :
    ∃ (y : W.obj) (n : x ⟶ y) (l : y ⟶ a), n ≫ l = m ∧ Algebra.FiniteType k (W.p.obj y) ∧
      Function.Injective (W.p.map l).hom ∧ B ≤ (W.p.map l).hom.range := by
  obtain ⟨y, n, hf, i, hi, hn, hB'⟩ := exists_hom_of_map (a := x)
    (P := fun {R} g => Algebra.FiniteType k R ∧ ∃ i : R ⟶ W.p.obj a, Function.Injective i.hom ∧
      W.p.map m = g ≫ i ∧ B ≤ i.hom.range)
    (g := CommAlgCat.ofHom ((W.p.map m).hom.codRestrict B fun z => hm ⟨z, rfl⟩))
    ⟨Subalgebra.fg_iff_finiteType _ |>.1 hB, CommAlgCat.ofHom B.val, Subtype.val_injective, rfl,
      fun z hz => ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨l, rfl, hl⟩ := W.exists_factor n m i hn
  exact ⟨y, n, l, hl, hf, hi, hB'⟩

/-- **Points of finite type.**  The points over reduced algebras in a locally closed part come from
points of finite type in it when they come from points of finite type. -/
theorem exists_finiteType_point
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    {S O S' O' : Set W.obj} (h : CutOut W S O) (h' : CutOut W S' O') {a : W.obj}
    (hr : IsReduced (W.p.obj a)) (ha : a ∈ S ∩ O') :
    ∃ x ∈ S ∩ O', IsReduced (W.p.obj x) ∧ Algebra.FiniteType k (W.p.obj x) ∧
      Nonempty (x ⟶ a) := by
  obtain ⟨x, _, ⟨m⟩⟩ := hW a hr
  have hm : (W.p.map m).hom.range.FG := (Subalgebra.fg_iff_finiteType _).2
    (.of_surjective _ (W.p.map m).hom.rangeRestrict_surjective)
  obtain ⟨y, -, l, -, hy, hl, -⟩ := exists_factor_subalgebra m hm le_rfl
  obtain ⟨t, ht⟩ := h' y (isReduced_of_injective _ hl)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun _).1
    ((Ideal.eq_top_iff_one _).1 ((ht a l hr).2.1 ha.2))
  obtain ⟨z, n, r, hn, hz, hi, hB⟩ := exists_factor_subalgebra l
    (B := (W.p.map l).hom.range ⊔ Algebra.adjoin k (Set.range c))
    (.sup ((Subalgebra.fg_iff_finiteType _).2
      (.of_surjective _ (W.p.map l).hom.rangeRestrict_surjective))
      (Subalgebra.fg_def.2 ⟨_, Set.finite_range c, rfl⟩)) le_sup_left
  have hz' : IsReduced (W.p.obj z) := isReduced_of_injective _ hi
  choose c' hc' using fun i => hB (le_sup_right (a := (W.p.map l).hom.range)
    (Algebra.subset_adjoin (Set.mem_range_self (f := c) i)))
  refine ⟨z, ⟨?_, ?_⟩, hz', hz, ⟨r⟩⟩
  · obtain ⟨s, hs⟩ := h z hz'
    refine (hs z (𝟙 z) hz').1.2 fun f hf => ?_
    rw [W.p.map_id]
    exact hi (((hs a r hr).1.1 ha.1 f hf).trans (map_zero _).symm)
  · refine (ht z n hz').2.2 ((Ideal.eq_top_iff_one _).2
      ((Submodule.mem_span_image_finset_iff_exists_fun _).2 ⟨c', hi ?_⟩))
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, map_mul, smul_eq_mul, ← hn, W.p.map_comp]
    exact congrArg (· * _) (hc' i)

end Points

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}

/-- **Crystals are zero if they are so at smooth families.**  If the points of a prestack over
reduced algebras come from points of finite type, a crystal is zero over a locally closed part when
every family in it over a smooth domain extends, along an injection, to one where it is zero. -/
theorem zeroOver_of_smoothPoints
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    {S O S' O' : Set W.obj} (h : CutOut W S O) (h' : CutOut W S' O') {M : Crystals W}
    (hM : ∀ a ∈ S ∩ O', Algebra.Smooth k (W.p.obj a) → IsDomain (W.p.obj a) →
      ∃ (b : W.obj) (m : a ⟶ b), Nontrivial (W.p.obj b) ∧ Function.Injective (W.p.map m).hom ∧
        IsZero ((crystalPullback (pointsTo b)).obj M)) :
    ZeroOver (S ∩ O') M := by
  suffices key : ∀ x ∈ S ∩ O', IsReduced (W.p.obj x) → Algebra.FiniteType k (W.p.obj x) →
      IsZero ((crystalPullback (pointsTo x)).obj M) from fun y hy => by
    obtain ⟨x, hx, hr, hf, ⟨m⟩⟩ := exists_finiteType_point hW h h'
      (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y) hy
    exact zeroOver_reached (key x hx hr hf) y (reached_pointsTo m)
  intro x hx hr _
  have hO {a : W.obj} (m : x ⟶ a) (ha : IsReduced (W.p.obj a)) : a ∈ S ∩ O' := by
    obtain ⟨t, ht⟩ := h' x hr
    have hx' := (ht x (𝟙 x) hr).2.1 hx.2
    refine ⟨h.mem_of_hom m hr ha hx.1, (ht a m ha).2.2 ?_⟩
    rw [W.p.map_id] at hx'
    have := congrArg (Ideal.map (W.p.map m).hom) hx'
    rw [Ideal.map_span, Ideal.map_top, Set.image_image] at this
    exact this
  refine isZero_of_zeroOver (G := coyoneda.obj (op (W.p.obj x))) (fun A _ b => ?_)
    (V := {c | ∃ b, IsZero ((crystalPullback (pointsTo b)).obj M) ∧ Nonempty (b ⟶ pointLift x c)})
    (fun b q => ?_) fun y ⟨b, hb, ⟨m⟩⟩ n => ?_
  · exact ⟨⟨b.hom.range, (Subalgebra.fg_iff_finiteType _).2
      (.of_surjective _ b.hom.rangeRestrict_surjective)⟩, CommAlgCat.ofHom b.hom.rangeRestrict, rfl⟩
  · obtain ⟨b, l, -, hl⟩ := Tori.holdsSmoothLocally_true b q
    refine ⟨b, l, ⟨b.2, fun L _ _ w => ?_⟩, hl⟩
    obtain ⟨D, _, _, g, i, hw, hi, hD⟩ := exists_smooth_injective_factor w.hom
    obtain ⟨a, m, hs, hd, i', hi', hm⟩ := exists_hom_of_map (a := x)
      (P := fun {R} g => Algebra.Smooth k R ∧ IsDomain R ∧ ∃ i : R →ₐ[k] L,
        Function.Injective i ∧ i.comp g.hom = w.hom) (g := CommAlgCat.ofHom g)
      ⟨hD, hi.isDomain i, i, hi, hw⟩
    obtain ⟨b₀, n, -, hn, hz⟩ := hM a (hO m inferInstance) hs hd
    obtain ⟨L', _, _, g', r, hr'⟩ := exists_common_field hi' hn
    have e : W.p.map (m ≫ n) ≫ CommAlgCat.ofHom r = w ≫ CommAlgCat.ofHom g' := by
      ext z
      rw [W.p.map_comp]
      exact (AlgHom.congr_fun hr' _).symm.trans (congrArg g' (AlgHom.congr_fun hm z))
    refine ⟨L', inferInstance, inferInstance, g', fun c f ι hc => ⟨b₀, hz, ?_⟩⟩
    have hc' : c.2 = (W.p.map (m ≫ n) ≫ CommAlgCat.ofHom r) ≫ ι :=
      f.2.symm.trans (hc.trans (congrArg (· ≫ ι) e.symm))
    obtain ⟨θ, -, -⟩ := W.exists_factor (m ≫ n) (pointLiftHom x c)
      (CommAlgCat.ofHom r ≫ ι ≫ eqToHom (obj_pointLift x c).symm)
      ((map_pointLiftHom x c).trans (congrArg (· ≫ eqToHom _) hc'))
    exact ⟨θ⟩
  · refine (homologyVanishes_crystalPullback_iff (pointsTo x) M y n).2 (zeroOver_reached hb _ ?_ n)
    rw [LanglandsTheory.classicalPointAt_dgPointsMap]
    exact reached_pointsTo m

end SatakeTheory.MainEquivalence
