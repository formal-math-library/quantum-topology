import Canon.Lemmas.AlgebraicGeometry.SeparatedEqualiserIdeal
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Points near functions

The functions near an element of an algebra are those where it does not vanish.  The points of a
separated scheme near finitely many elements that generate the unit ideal come from one point if
they agree where two of the elements do not vanish, and points agree if they do after a jointly
injective family.

## Main results

* `LanglandsSpectral.eq_of_jointly_injective`: points agreeing after a jointly injective family
  agree;
* `LanglandsSpectral.exists_point_of_near`: the point glued from points near elements.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

open AlgebraicGeometry

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The points of a scheme over an algebra. -/
abbrev AlgPoint (X : Over (Spec (CommRingCat.of k))) (A : CommAlgCat.{u} k) :=
  (algSpec (CommRingCat.of k)).obj (op A) ⟶ X

variable {X : Over (Spec (CommRingCat.of k))}

/-- A point moved along a map of algebras. -/
@[reducible] def AlgPoint.map {A B : CommAlgCat.{u} k} (p : AlgPoint X A) (h : A ⟶ B) : AlgPoint X B :=
  (algSpec (CommRingCat.of k)).map h.op ≫ p

/-- Points map functorially along composites. -/
theorem AlgPoint.map_map {A B C : CommAlgCat.{u} k} (p : AlgPoint X A) (h : A ⟶ B) (h' : B ⟶ C) :
    (p.map h).map h' = p.map (h ≫ h') := by
  rw [AlgPoint.map, AlgPoint.map, AlgPoint.map, op_comp, Functor.map_comp, Category.assoc]

/-- The identity fixes each point. -/
theorem AlgPoint.map_id {A : CommAlgCat.{u} k} (p : AlgPoint X A) : p.map (𝟙 A) = p := by
  rw [AlgPoint.map, op_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **Points of a separated scheme that agree after a jointly injective family agree.** -/
theorem eq_of_jointly_injective [IsSeparated X.hom] {A : CommAlgCat.{u} k} {ι : Type*}
    {B : ι → CommAlgCat.{u} k} (h : ∀ i, A ⟶ B i)
    (hinj : ∀ a : A, (∀ i, (h i).hom a = 0) → a = 0) {p q : AlgPoint X A}
    (he : ∀ i, p.map (h i) = q.map (h i)) : p = q := by
  obtain ⟨K, hK⟩ := exists_ideal_forall_map_comp_eq_iff p q
  have h₀ : p.map (𝟙 A) = q.map (𝟙 A) :=
    (hK A (𝟙 A)).2 fun a ha => hinj a fun i => (hK (B i) (h i)).1 (he i) ha
  rwa [p.map_id, q.map_id] at h₀

/-- Points over the zero algebra agree. -/
theorem eq_of_subsingleton [IsSeparated X.hom] {S : CommAlgCat.{u} k} [Subsingleton S]
    (q q' : AlgPoint X S) : q = q' :=
  eq_of_jointly_injective (B := fun _ : PEmpty.{1} => S) (fun i => i.elim)
    (fun a _ => Subsingleton.elim a 0) fun i => i.elim

variable {A : CommAlgCat.{u} k}

/-- The functions near an element: where it does not vanish. -/
def nearObj (x : A) : CommAlgCat.{u} k :=
  CommAlgCat.of k (Localization.Away x)

/-- The map to the functions near an element. -/
def toNear (x : A) : A ⟶ nearObj x :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away x))

/-- Near an element it is a unit. -/
theorem isUnit_toNear (x : A) : IsUnit ((toNear x).hom x) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x

/-- A map inverting an element extends to the functions near it. -/
theorem exists_toNear_comp {x : A} {S : CommAlgCat.{u} k} (g : A ⟶ S) (hx : IsUnit (g.hom x)) :
    ∃ g' : nearObj x ⟶ S, toNear x ≫ g' = g := by
  let g₀ : Localization.Away x →+* S := IsLocalization.Away.lift x (g := g.hom.toRingHom) hx
  have h₀ : ∀ r : A, g₀ (algebraMap _ (Localization.Away x) r) = g.hom r := fun r =>
    IsLocalization.Away.lift_eq x hx r
  have hc : ∀ c : k, g₀ (algebraMap k (Localization.Away x) c) = algebraMap k S c := fun c =>
    (congrArg g₀ (IsScalarTower.algebraMap_apply k A (Localization.Away x) c)).trans
      ((h₀ _).trans (g.hom.commutes c))
  exact ⟨CommAlgCat.ofHom ⟨g₀, hc⟩, CommAlgCat.hom_ext (AlgHom.ext h₀)⟩

/-- In a reduced algebra what vanishes near an element is killed by it. -/
theorem mul_eq_zero_of_toNear [_root_.IsReduced A] {a b : A} (h : (toNear b).hom a = 0) :
    a * b = 0 := by
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers b) (Localization.Away b) a).1 h
  refine IsReduced.eq_zero _ ⟨m + 1, ?_⟩
  rw [mul_pow, pow_succ' a, pow_succ b]
  linear_combination a ^ m * b * hm

/-- **Where the value of one is invertible, the algebra is received** of an additive map under
which products become products with that value. -/
theorem exists_hom_of_isUnit {V N : CommAlgCat.{u} k} {b : V → A} {t : A ⟶ N}
    (ht : IsUnit (t.hom (b 1))) (hadd : ∀ x y, b (x + y) = b x + b y)
    (hmul : ∀ x y, b x * b y = b (x * y) * b 1)
    (hc : ∀ c : k, b (algebraMap k V c) = algebraMap k A c * b 1) :
    ∃ f : V ⟶ N, ∀ x, f.hom x * t.hom (b 1) = t.hom (b x) := by
  obtain ⟨i, hi⟩ := ht.exists_right_inv
  have h₀ : b 0 = 0 := by simpa using hadd 0 0
  refine ⟨CommAlgCat.ofHom
    { toFun x := t.hom (b x) * i
      map_one' := hi
      map_mul' x y := ?_
      map_zero' := by rw [h₀, map_zero, zero_mul]
      map_add' x y := by rw [hadd, map_add, add_mul]
      commutes' c := ?_ }, fun x => ?_⟩
  · have h : t.hom (b x) * t.hom (b y) = t.hom (b (x * y)) * t.hom (b 1) := by
      rw [← map_mul, ← map_mul, hmul]
    linear_combination (-(i * i)) * h - t.hom (b (x * y)) * i * hi
  · rw [hc, map_mul, mul_assoc, hi, mul_one]
    exact t.hom.commutes c
  · exact (mul_assoc _ _ _).trans ((congrArg _ ((mul_comm _ _).trans hi)).trans (mul_one _))

/-- A map out of there composes with the received algebra as its restriction. -/
theorem comp_eq_of_isUnit {V N S : CommAlgCat.{u} k} {b : V → A} {t : A ⟶ N}
    (ht : IsUnit (t.hom (b 1))) {f : V ⟶ N} (hf : ∀ x, f.hom x * t.hom (b 1) = t.hom (b x))
    (m : N ⟶ S) (j : V ⟶ S)
    (hj : ∀ x, (t ≫ m).hom (b x) = j.hom x * (t ≫ m).hom (b 1)) : f ≫ m = j := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => (ht.map m.hom).mul_right_cancel ?_)
  exact ((map_mul m.hom _ _).symm.trans (congrArg m.hom (hf x))).trans (hj x)

/-- Near an element, a family of maps detects functions if it detects them up to the element. -/
theorem eq_zero_of_near {x : A} {ι : Type*} {S : ι → CommAlgCat.{u} k}
    (m : ∀ i, nearObj x ⟶ S i)
    (h : ∀ r : A, (∀ i, (toNear x ≫ m i).hom r = 0) → r * x = 0) (z : nearObj x)
    (hz : ∀ i, (m i).hom z = 0) : z = 0 := by
  obtain ⟨⟨r, c⟩, hc⟩ := IsLocalization.surj (Submonoid.powers x) (S := Localization.Away x) z
  have hr : r * x = 0 := h r fun i =>
    (congrArg (m i).hom hc.symm).trans ((map_mul (m i).hom z ((toNear x).hom c.1)).trans
      ((congrArg (· * _) (hz i)).trans (zero_mul _)))
  refine (IsLocalization.map_units (Localization.Away x) c).mul_left_eq_zero.1 (hc.trans ?_)
  exact (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ r).2
    ⟨⟨_, 1, pow_one _⟩, (mul_comm _ _).trans hr⟩

/-- **Points near an element agree** if they do near it along jointly injective maps to reduced
algebras. -/
theorem eq_of_near [IsSeparated X.hom] {x : A} {ι : Type*} {E : ι → CommAlgCat.{u} k}
    (hE : ∀ i, _root_.IsReduced (E i)) (e : ∀ i, A ⟶ E i)
    (he : ∀ r : A, (∀ i, (e i).hom r = 0) → r = 0) {p q : AlgPoint X (nearObj x)}
    (h : ∀ i (m : nearObj x ⟶ nearObj ((e i).hom x)), toNear x ≫ m = e i ≫ toNear _ →
      p.map m = q.map m) : p = q := by
  choose m hm using fun i => exists_toNear_comp (x := x) (e i ≫ toNear ((e i).hom x))
    (isUnit_toNear _)
  refine eq_of_jointly_injective m (eq_zero_of_near m fun r hr => he _ fun i => ?_)
    fun i => h i (m i) (hm i)
  have := hE i
  rw [map_mul]
  exact mul_eq_zero_of_toNear ((ConcreteCategory.congr_hom (hm i) r).symm.trans (hr i))

/-- Two maps out of a basic open and out of another agree on their intersection if they agree on
the localisation at the product. -/
theorem pullback_fst_comp_eq_of_away {R S T L : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing L] [Algebra R S] [Algebra R T] [Algebra R L] (s t : R) [IsLocalization.Away s S]
    [IsLocalization.Away t T] [IsLocalization.Away (s * t) L] {Y : Scheme.{u}}
    (a : Spec (CommRingCat.of S) ⟶ Y) (b : Spec (CommRingCat.of T) ⟶ Y) (l : S →+* L)
    (r : T →+* L) (hl : l.comp (algebraMap R S) = algebraMap R L)
    (hr : r.comp (algebraMap R T) = algebraMap R L)
    (h : Spec.map (CommRingCat.ofHom l) ≫ a = Spec.map (CommRingCat.ofHom r) ≫ b) :
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≫ a = pullback.snd _ _ ≫ b := by
  have : IsLocalization.Away (algebraMap R S t) (S ⊗[R] T) := by
    have hT := IsLocalization.tensor (R := R) (S := S) T (Submonoid.powers t)
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hT
  have : IsLocalization.Away (s * t) (S ⊗[R] T) :=
    IsLocalization.Away.mul' S (S ⊗[R] T) s t
  let e : L ≃ₐ[R] S ⊗[R] T := IsLocalization.algEquiv (Submonoid.powers (s * t)) L (S ⊗[R] T)
  have hl' : (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T) =
      (e : L →+* S ⊗[R] T).comp l :=
    IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun x => by
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply l, hl]
      exact ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).commutes x).trans
        (e.commutes x).symm)
  have hr' : ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) : T →+* S ⊗[R] T) =
      (e : L →+* S ⊗[R] T).comp r :=
    IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun x => by
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply r, hr]
      exact ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T).commutes x).trans
        (e.commutes x).symm)
  refine (cancel_epi (pullbackSpecIso R S T).inv).1 ?_
  refine (pullbackSpecIso_inv_fst_assoc R S T _).trans
    (Eq.trans ?_ (pullbackSpecIso_inv_snd_assoc R S T _).symm)
  refine (congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫ a) hl').trans (Eq.trans ?_
    (congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫ b) hr').symm)
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h]

/-- The maps from the functions near either of two elements to those near both. -/
theorem exists_toNear_mul (x y : A) :
    ∃ (f : nearObj x ⟶ nearObj (x * y)) (g : nearObj y ⟶ nearObj (x * y)),
      toNear x ≫ f = toNear (x * y) ∧ toNear y ≫ g = toNear (x * y) := by
  have h : IsUnit ((toNear (x * y)).hom x * (toNear (x * y)).hom y) := by
    rw [← map_mul]
    exact isUnit_toNear (x * y)
  obtain ⟨f, hf⟩ := exists_toNear_comp (toNear (x * y)) (isUnit_of_mul_isUnit_left h)
  obtain ⟨g, hg⟩ := exists_toNear_comp (toNear (x * y)) (isUnit_of_mul_isUnit_right h)
  exact ⟨f, g, hf, hg⟩

/-- **Points near elements that generate the unit ideal glue** if they agree near two of them. -/
theorem exists_point_of_near {ι : Type u} (b : ι → A) (hb : Ideal.span (Set.range b) = ⊤)
    (q : ∀ i, AlgPoint X (nearObj (b i)))
    (hq : ∀ i j (f : nearObj (b i) ⟶ nearObj (b i * b j)) (g : nearObj (b j) ⟶ _),
      toNear (b i) ≫ f = toNear (b i * b j) → toNear (b j) ≫ g = toNear (b i * b j) →
        (q i).map f = (q j).map g) :
    ∃ P : AlgPoint X A, ∀ i, P.map (toNear (b i)) = q i := by
  let 𝒰 : (Spec (CommRingCat.of A)).OpenCover :=
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) b hb).openCover
  have hf : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (q i).left =
      pullback.snd _ _ ≫ (q j).left := fun i j => by
    obtain ⟨f, g, hf, hg⟩ := exists_toNear_mul (b i) (b j)
    exact pullback_fst_comp_eq_of_away (L := Localization.Away (b i * b j))
      (b i) (b j) _ _ f.hom.toRingHom g.hom.toRingHom
      (RingHom.ext fun r => ConcreteCategory.congr_hom hf r)
      (RingHom.ext fun r => ConcreteCategory.congr_hom hg r)
      (congrArg CommaMorphism.left (hq i j f g hf hg))
  refine ⟨Over.homMk (𝒰.glueMorphisms (fun i => (q i).left) hf)
    (Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_), fun i => Over.OverMorphism.ext ?_⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X.hom) (Scheme.Cover.ι_glueMorphisms 𝒰 _ hf i)).trans ?_)
    refine (Over.w (q i)).trans ?_
    exact (Over.w ((algSpec (CommRingCat.of k)).map (toNear (b i)).op)).symm
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 _ hf i

end SatakeTheory.RankOne.LanglandsSpectral

end
