import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints
import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings

/-!
# Covectors of a product without a part along one factor

If a covector of a product of two prestacks vanishes on the coordinate fields of the second factor
on a chart that is a product of points, then it vanishes on all tangent vectors that keep the first
component.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_expansionAlong`: expansions along one vector.
* `DerivedGeometry.ClassicalPrestack.Covector.eq_zero_of_isProductPoint`: one chart is enough.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- **The first-order expansion along one tangent vector**: it is constant on the functions that the
vector kills. -/
theorem exists_expansionAlong {X : ClassicalPrestack k} {v z : X.obj} (g : v ⟶ z)
    (D : tangentVectors (X.p.map g).hom) :
    ∃ (t : X.obj) (a : v ⟶ t) (b : t ⟶ z) (i : X.p.obj z →ₐ[k] X.p.obj t)
      (E : tangentVectors (X.p.map b).hom), a ≫ b = g ∧ IsSplitThickening (X.p.map b).hom i ∧
        (∀ r, (E : X.p.obj t →ₗ[k] X.p.obj z) (i r) = 0) ∧
        (∀ r, (E : X.p.obj t →ₗ[k] X.p.obj z) ((X.p.map a).hom r) =
          (D : X.p.obj v →ₗ[k] X.p.obj z) r) ∧
        ∀ r, (D : X.p.obj v →ₗ[k] X.p.obj z) r = 0 →
          (X.p.map a).hom r = i ((X.p.map g).hom r) := by
  obtain ⟨t, a, e, ha⟩ := X.exists_lift_iso v (CommAlgCat.ofHom (expansionAlong _ D))
  let ε : DualNumber (X.p.obj z) →ₐ[k] X.p.obj t := e.hom.hom
  let ε' : X.p.obj t →ₐ[k] DualNumber (X.p.obj z) := e.inv.hom
  have hε (r) : ε' (ε r) = r := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) r
  have hε' (r) : ε (ε' r) = r := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) r
  have ha' (r) : (X.p.map a).hom r = ε (expansionAlong _ D r) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ha) r
  obtain ⟨b, hb, hab⟩ := X.exists_factor a g
    (CommAlgCat.ofHom ((TrivSqZeroExt.fstHom k (X.p.obj z) (X.p.obj z)).comp ε')) (by
      ext r
      change (X.p.map g).hom r = (ε' ((X.p.map a).hom r)).fst
      rw [ha', hε]
      exact (fst_expansionAlong _ D r).symm)
  have hb' (r) : (X.p.map b).hom r = (ε' r).fst :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hb) r
  refine ⟨t, a, b, ε.comp (TrivSqZeroExt.inlAlgHom k _ _),
    ⟨{ toFun := fun r => (ε' r).snd
       map_add' := fun r s => by simp
       map_smul' := fun c r => by simp }, fun r s => by simp [hb', mul_comm]⟩, hab,
    ⟨fun r => ?_, fun r s hr hs => ?_⟩, fun r => ?_, fun r => ?_, fun r hr => ?_⟩
  · rw [hb']
    simp [hε]
  · rw [hb'] at hr hs
    rw [← hε' r, ← hε' s, ← map_mul]
    have h : ε' r * ε' s = 0 := by ext <;> simp [hr, hs]
    rw [h, map_zero]
  · change (ε' (ε (.inl r))).snd = 0
    rw [hε]
    simp
  · change (ε' ((X.p.map a).hom r)).snd = _
    rw [ha', hε]
    exact snd_expansionAlong _ D r
  · rw [ha']
    exact congrArg ε (TrivSqZeroExt.ext (fst_expansionAlong _ D r)
      ((snd_expansionAlong _ D r).trans hr))

variable {W T : ClassicalPrestack k} {w : W.obj} {u : T.obj} {P z : (W.prod T).obj}
  {m : w ⟶ P.fst} {n : u ⟶ P.snd}

/-- A covector of a product that vanishes on the coordinate fields of the second factor vanishes on
the vectors that keep the first point. -/
theorem Covector.eq_zero_of_coordinates (ξ : Covector z) (h : IsProductPoint m n) (g : P ⟶ z)
    [Algebra.FormallySmooth k (T.p.obj u)] {i j : ℕ} (c : CoordinateSystem k (W.p.obj w) (Fin i))
    (d : CoordinateSystem k (T.p.obj u) (Fin j))
    (hξ : ∀ l, ξ.coordinates (h.coordinates c d) g (Fin.natAdd i l) = 0)
    (D : tangentVectors ((W.prod T).p.map g).hom)
    (hD : D.1 ∘ₗ (W.p.map m).hom.toLinearMap = 0) : ξ.toFun g D = 0 := by
  rw [(h.coordinates c d).eq_sum_tangentVector _ D, map_sum]
  refine Finset.sum_eq_zero fun l _ => (map_smul _ _ _).trans ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · have h₁ : D.1 ((h.coordinates c d).coord (Fin.castAdd j l)) = 0 := by
      rw [h.coordinates_coord_castAdd]
      exact LinearMap.congr_fun hD _
    rw [h₁, zero_smul]
  · exact (congrArg _ (hξ l)).trans (smul_zero _)

/-- **Covectors without a part along the second factor**: if a covector of a product vanishes on the
coordinate fields of the second factor on a product of points, then it vanishes on all vectors that
keep the first component. -/
theorem Covector.eq_zero_of_isProductPoint (ξ : Covector z) (h : IsProductPoint m n)
    (hu : T.HasInfinitesimalLifting u) (g : P ⟶ z)
    [Algebra.FormallySmooth k (T.p.obj u)] {i j : ℕ} (c : CoordinateSystem k (W.p.obj w) (Fin i))
    (d : CoordinateSystem k (T.p.obj u) (Fin j))
    (hξ : ∀ l, ξ.coordinates (h.coordinates c d) g (Fin.natAdd i l) = 0)
    {v : (W.prod T).obj} (f : v ⟶ z) (D : tangentVectors ((W.prod T).p.map f).hom) {s : W.obj}
    (l : s ⟶ v.fst) (hD : D.1 ∘ₗ (W.p.map l).hom.toLinearMap = 0) : ξ.toFun f D = 0 := by
  obtain ⟨t, a, b, s₀, E, hab, hs, hEs, hE, ht⟩ := exists_expansionAlong f D
  -- the first component is constant
  obtain ⟨χ, hχ, hlχ⟩ := W.exists_factor (l ≫ f.fst) (l ≫ a.fst) (CommAlgCat.ofHom s₀) (by
    ext r
    rw [Functor.map_comp, Functor.map_comp]
    exact ht _ (LinearMap.congr_fun hD r))
  have hχb : χ ≫ b.fst = 𝟙 z.fst := W.hom_ext_of_factor (l ≫ f.fst) (by
    ext r
    rw [W.p.map_comp, hχ, W.p.map_id]
    exact hs.section_apply r) (by
    rw [← Category.assoc, hlχ, Category.comp_id, ← hab, Category.assoc]
    rfl)
  -- the point of the second prestack lifts to the thickening
  have he {A B : CommAlgCat.{u} k} (e : A = B) : Function.Bijective (eqToHom e).hom :=
    (CommAlgCat.algEquivOfIso (eqToIso e)).bijective
  have hb (r : T.p.obj t.snd) : (eqToHom z.base_eq).hom ((T.p.map b.snd).hom r) =
      (W.p.map b.fst).hom ((eqToHom t.base_eq).hom r) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (map_snd_eqToHom b)) r
  obtain ⟨y, hy⟩ := hu b.snd (fun r => by
      obtain ⟨s, hs'⟩ := (he t.base_eq).2 (s₀ ((eqToHom z.base_eq).hom r))
      refine ⟨s, (he z.base_eq).1 ((hb s).trans ?_)⟩
      rw [hs']
      exact hs.section_apply _) (fun r s hr hs' => by
      have h₀ {r : T.p.obj t.snd} (hr : (T.p.map b.snd).hom r = 0) :
          (W.p.map b.fst).hom ((eqToHom t.base_eq).hom r) = 0 := by rw [← hb, hr, map_zero]
      exact (he t.base_eq).1 (((map_mul _ r s).trans
        (hs.mul_eq_zero _ _ (h₀ hr) (h₀ hs'))).trans (map_zero _).symm)) (n ≫ g.snd)
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := h.existsUnique (m ≫ g.fst ≫ χ) y
  have hqb : q ≫ b = g := (h.existsUnique (m ≫ g.fst) (n ≫ g.snd)).unique (by
    change m ≫ q.fst ≫ b.fst = _ ∧ n ≫ q.snd ≫ b.snd = _
    refine ⟨?_, by rw [← Category.assoc, hq', hy]⟩
    rw [← Category.assoc, hq, Category.assoc, Category.assoc, hχb, Category.comp_id]) ⟨rfl, rfl⟩
  rw [ξ.toFun_eq hab fun r => (hE r).symm]
  let D' : tangentVectors ((W.prod T).p.map g).hom :=
    ⟨E.1 ∘ₗ ((W.prod T).p.map q).hom.toLinearMap,
      DerivedGeometry.comp_mem_tangentVectors _ E.2 fun r => by
        rw [← hqb, (W.prod T).p.map_comp]
        rfl⟩
  refine (ξ.toFun_eq hqb (D := D') fun r => rfl).symm.trans
    (ξ.eq_zero_of_coordinates h g c d hξ D' (LinearMap.ext fun r => ?_))
  change E.1 ((W.p.map q.fst).hom ((W.p.map m).hom r)) = 0
  have h₁ : (W.p.map q.fst).hom ((W.p.map m).hom r) =
      s₀ ((W.p.map (m ≫ g.fst)).hom r) := by
    have h₂ : W.p.map m ≫ W.p.map q.fst = W.p.map (m ≫ g.fst) ≫ W.p.map χ := by
      rw [← W.p.map_comp, hq, ← W.p.map_comp, Category.assoc]
    rw [hχ] at h₂
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) r
  rw [h₁]
  exact hEs _

end DerivedGeometry.ClassicalPrestack
