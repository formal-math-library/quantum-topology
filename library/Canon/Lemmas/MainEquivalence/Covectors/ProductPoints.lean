import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Covectors.ProductCoordinates

/-!
# Products of points of two prestacks

A point of one prestack and a point of another one have a product, a point of the product of the
prestacks over the tensor product of the algebras.  If the two points are charts, then it is a chart
of the product, with the coordinates of both.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsProductPoint`: products of points.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isProductPoint`: points have products.
* `DerivedGeometry.ClassicalPrestack.IsProductPoint.existsUnique`: maps out of a product of points.
* `DerivedGeometry.ClassicalPrestack.IsProductPoint.hasInfinitesimalLifting`: products of charts.
* `DerivedGeometry.ClassicalPrestack.IsProductPoint.coordinates`: their coordinates.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W T : ClassicalPrestack k} {w : W.obj} {u : T.obj}
  {P z : (W.prod T).obj}

/-- Both components of a map of points of a product lie over the same map of algebras. -/
theorem map_snd_eqToHom (t : P ⟶ z) :
    T.p.map t.snd ≫ eqToHom z.base_eq = eqToHom P.base_eq ≫ W.p.map t.fst := by
  have := FiberProductPoint.isHomLift_snd t
  rw [IsHomLift.fac' T.p (W.p.map t.fst) t.snd]
  simp

/-- Points of the two prestacks over the same algebra are a point of the product. -/
theorem exists_lift_pair (w : W.obj) (u : T.obj) {S : CommAlgCat.{u} k} (f : W.p.obj w ⟶ S)
    (g : T.p.obj u ⟶ S) : ∃ (P : (W.prod T).obj) (m : w ⟶ P.fst) (n : u ⟶ P.snd)
      (e : S ≅ W.p.obj P.fst), W.p.map m = f ≫ e.hom ∧
        T.p.map n ≫ eqToHom P.base_eq = g ≫ e.hom := by
  obtain ⟨a, m, hm⟩ := W.exists_lift w f
  obtain ⟨b, n, hn⟩ := T.exists_lift u g
  have ha : W.p.obj a = S := IsHomLift.codomain_eq W.p f m
  have hb : T.p.obj b = S := IsHomLift.codomain_eq T.p g n
  refine ⟨⟨a, b, eqToIso (ha.trans hb.symm), IsHomLift.of_fac' (𝟭 _) _ _ rfl (hb.trans ha.symm) (by
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩, m, n, eqToIso ha.symm, ?_, ?_⟩
  · exact (IsHomLift.fac' W.p f m).trans (by simp)
  · rw [IsHomLift.fac' T.p g n]
    simp

/-- Maps out of a point of a product with given maps of the components and of the algebras. -/
theorem exists_factor_pair (m : w ⟶ P.fst) (n : u ⟶ P.snd) (f : w ⟶ z.fst) (g : u ⟶ z.snd)
    (φ : W.p.obj P.fst ⟶ W.p.obj z.fst) (hf : W.p.map f = W.p.map m ≫ φ)
    (hg : T.p.map g ≫ eqToHom z.base_eq = (T.p.map n ≫ eqToHom P.base_eq) ≫ φ) :
    ∃ t : P ⟶ z, W.p.map t.fst = φ ∧ m ≫ t.fst = f ∧ n ≫ t.snd = g := by
  have hi (Q : (W.prod T).obj) : Q.iso.hom = eqToHom Q.base_eq.symm := by
    have := Q.isHomLift
    exact (IsHomLift.fac' (base k).p (𝟙 (W.p.obj Q.fst)) Q.iso.hom).trans (by simp; rfl)
  obtain ⟨a, ha, rfl⟩ := W.exists_factor m f φ hf
  obtain ⟨b, hb, rfl⟩ := T.exists_factor n g (eqToHom P.base_eq ≫ φ ≫ eqToHom z.base_eq.symm) (by
    rw [← cancel_mono (eqToHom z.base_eq), hg]
    simp)
  refine ⟨⟨a, b, ?_⟩, ha, rfl, rfl⟩
  rw [hi, hi]
  change W.p.map a ≫ eqToHom z.base_eq.symm = eqToHom P.base_eq.symm ≫ T.p.map b
  rw [ha, hb]
  simp

/-- Maps out of a point of a product are determined by the maps of the components and of the
algebras. -/
theorem hom_ext_pair (m : w ⟶ P.fst) (n : u ⟶ P.snd) {t t' : P ⟶ z}
    (h : W.p.map t.fst = W.p.map t'.fst) (hm : m ≫ t.fst = m ≫ t'.fst)
    (hn : n ≫ t.snd = n ≫ t'.snd) : t = t' := by
  refine FiberProductPoint.Hom.ext (W.hom_ext_of_factor m h hm) (T.hom_ext_of_factor n ?_ hn)
  rw [← cancel_mono (eqToHom z.base_eq), map_snd_eqToHom, map_snd_eqToHom, h]

/-- The functions of two points on a point of the product. -/
def productFunctions (m : w ⟶ P.fst) (n : u ⟶ P.snd) :
    W.p.obj w ⊗[k] T.p.obj u →ₐ[k] (W.prod T).p.obj P :=
  Algebra.TensorProduct.productMap (W.p.map m).hom (T.p.map n ≫ eqToHom P.base_eq).hom

/-- **Products of points**: the functions are those of the two points. -/
def IsProductPoint (m : w ⟶ P.fst) (n : u ⟶ P.snd) : Prop :=
  Function.Bijective (productFunctions m n)

variable (w u) in
/-- **Points have products.** -/
theorem exists_isProductPoint :
    ∃ (P : (W.prod T).obj) (m : w ⟶ P.fst) (n : u ⟶ P.snd), IsProductPoint m n := by
  obtain ⟨P, m, n, e, hm, hn⟩ := exists_lift_pair w u
    (S := .of k (W.p.obj w ⊗[k] T.p.obj u)) (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
    (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  refine ⟨P, m, n, ?_⟩
  have h : productFunctions m n = e.hom.hom := Algebra.TensorProduct.ext' fun r s => by
    change (W.p.map m).hom r * (T.p.map n ≫ eqToHom P.base_eq).hom s = _
    rw [hm, hn]
    refine (map_mul e.hom.hom _ _).symm.trans (congrArg e.hom.hom ?_)
    exact (Algebra.TensorProduct.tmul_mul_tmul r 1 1 s).trans (by rw [mul_one, one_mul])
  rw [IsProductPoint, h]
  exact (CommAlgCat.algEquivOfIso e).bijective

namespace IsProductPoint

variable {m : w ⟶ P.fst} {n : u ⟶ P.snd} (h : IsProductPoint m n)

include h

/-- **Maps out of a product of points** are pairs of maps. -/
theorem existsUnique (f : w ⟶ z.fst) (g : u ⟶ z.snd) :
    ∃! t : P ⟶ z, m ≫ t.fst = f ∧ n ≫ t.snd = g := by
  have ext {φ ψ : W.p.obj P.fst ⟶ W.p.obj z.fst}
      (h₁ : W.p.map m ≫ φ = W.p.map m ≫ ψ)
      (h₂ : (T.p.map n ≫ eqToHom P.base_eq) ≫ φ = (T.p.map n ≫ eqToHom P.base_eq) ≫ ψ) :
      φ = ψ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    obtain ⟨t, rfl⟩ := h.2 r
    refine AlgHom.congr_fun (φ₁ := φ.hom.comp (productFunctions m n))
      (φ₂ := ψ.hom.comp (productFunctions m n)) (Algebra.TensorProduct.ext' fun a b => ?_) t
    refine (map_mul φ.hom _ _).trans (Eq.trans ?_ (map_mul ψ.hom _ _).symm)
    exact congrArg₂ (· * ·) (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₁) a)
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) b)
  let e := AlgEquiv.ofBijective _ h
  let ψ := Algebra.TensorProduct.productMap (W.p.map f).hom (T.p.map g ≫ eqToHom z.base_eq).hom
  let φ : W.p.obj P.fst ⟶ W.p.obj z.fst := CommAlgCat.ofHom (ψ.comp e.symm.toAlgHom)
  have hφ (r : W.p.obj w ⊗[k] T.p.obj u) : φ.hom (productFunctions m n r) = ψ r :=
    congrArg ψ (e.symm_apply_apply r)
  obtain ⟨t, -, ht, ht'⟩ := exists_factor_pair m n f g φ
    (CommAlgCat.hom_ext (AlgHom.ext fun r => by
      refine Eq.trans ?_ ((hφ (r ⊗ₜ 1)).symm.trans (congrArg φ.hom ?_))
      · rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      · change (W.p.map m).hom r * (T.p.map n ≫ eqToHom P.base_eq).hom 1 = (W.p.map m).hom r
        rw [map_one, mul_one]))
    (CommAlgCat.hom_ext (AlgHom.ext fun r => by
      refine Eq.trans ?_ ((hφ (1 ⊗ₜ r)).symm.trans (congrArg φ.hom ?_))
      · rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      · change (W.p.map m).hom 1 * (T.p.map n ≫ eqToHom P.base_eq).hom r =
          (T.p.map n ≫ eqToHom P.base_eq).hom r
        rw [map_one, one_mul]))
  refine ⟨t, ⟨ht, ht'⟩, fun t' ⟨h₁, h₂⟩ => hom_ext_pair m n (ext ?_ ?_) (h₁.trans ht.symm)
    (h₂.trans ht'.symm)⟩
  · exact (W.p.map_comp _ _).symm.trans ((congrArg W.p.map (h₁.trans ht.symm)).trans
      (W.p.map_comp _ _))
  · have h₃ (t : P ⟶ z) : (T.p.map n ≫ eqToHom P.base_eq) ≫ W.p.map t.fst =
        T.p.map (n ≫ t.snd) ≫ eqToHom z.base_eq := by
      rw [T.p.map_comp, Category.assoc, Category.assoc, map_snd_eqToHom]
    rw [h₃, h₃, h₂, ht']

/-- **Products of points that lift** along square-zero thickenings do. -/
theorem hasInfinitesimalLifting (hw : W.HasInfinitesimalLifting w)
    (hu : T.HasInfinitesimalLifting u) : (W.prod T).HasInfinitesimalLifting P := by
  intro t t₀ p hs hz f
  have hp (r : T.p.obj t.snd) : (eqToHom t₀.base_eq).hom ((T.p.map p.snd).hom r) =
      (W.p.map p.fst).hom ((eqToHom t.base_eq).hom r) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (map_snd_eqToHom p)) r
  have he {A B : CommAlgCat.{u} k} (e : A = B) : Function.Bijective (eqToHom e).hom :=
    (CommAlgCat.algEquivOfIso (eqToIso e)).bijective
  obtain ⟨a, ha⟩ := hw p.fst hs hz (m ≫ f.fst)
  obtain ⟨b, hb⟩ := hu p.snd (fun r => by
      obtain ⟨s, hs'⟩ := hs ((eqToHom t₀.base_eq).hom r)
      obtain ⟨s, rfl⟩ := (he t.base_eq).2 s
      exact ⟨s, (he t₀.base_eq).1 ((hp s).trans hs')⟩) (fun x y hx hy => by
      have h₀ {r : T.p.obj t.snd} (hr : (T.p.map p.snd).hom r = 0) :
          (W.p.map p.fst).hom ((eqToHom t.base_eq).hom r) = 0 := by rw [← hp, hr, map_zero]
      exact (he t.base_eq).1 (((map_mul _ x y).trans (hz _ _ (h₀ hx) (h₀ hy))).trans
        (map_zero _).symm)) (n ≫ f.snd)
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := h.existsUnique a b
  refine ⟨q, (h.existsUnique (m ≫ f.fst) (n ≫ f.snd)).unique ?_ ⟨rfl, rfl⟩⟩
  change m ≫ q.fst ≫ p.fst = _ ∧ n ≫ q.snd ≫ p.snd = _
  rw [reassoc_of% hq, reassoc_of% hq', ha, hb]
  exact ⟨rfl, rfl⟩

/-- The algebra of a product of points with smooth algebras is smooth. -/
theorem smooth [Algebra.Smooth k (W.p.obj w)] [Algebra.Smooth k (T.p.obj u)] :
    Algebra.Smooth k ((W.prod T).p.obj P) :=
  have : Algebra.Smooth k (W.p.obj w ⊗[k] T.p.obj u) := .comp k (W.p.obj w) _
  .of_equiv (AlgEquiv.ofBijective _ h)

omit h in
/-- **Coordinates of a product of points**: those of the first one, then those of the second. -/
def coordinates [Algebra.FormallySmooth k (T.p.obj u)] (h : IsProductPoint m n) {i j : ℕ}
    (c : CoordinateSystem k (W.p.obj w) (Fin i)) (d : CoordinateSystem k (T.p.obj u) (Fin j)) :
    CoordinateSystem k ((W.prod T).p.obj P) (Fin (i + j)) :=
  (CoordinateSystem.prod h c d).reindex finSumFinEquiv

omit h in
theorem coordinates_coord_castAdd [Algebra.FormallySmooth k (T.p.obj u)] (h : IsProductPoint m n)
    {i j : ℕ} (c : CoordinateSystem k (W.p.obj w) (Fin i))
    (d : CoordinateSystem k (T.p.obj u) (Fin j)) (l : Fin i) :
    (h.coordinates c d).coord (Fin.castAdd j l) = (W.p.map m).hom (c.coord l) := by
  rw [coordinates, CoordinateSystem.reindex_coord, finSumFinEquiv_symm_apply_castAdd]
  rfl

end IsProductPoint

end DerivedGeometry.ClassicalPrestack
