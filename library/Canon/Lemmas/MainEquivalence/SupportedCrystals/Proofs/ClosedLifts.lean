import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterFields

/-!
# Maps of images that lift on closed loci

Let the slices of a morphism of prestacks in groupoids be classified on reduced algebras by
ind-projective functors.  Then finitely many functions decide whether a map of images comes from a
map of points.  So the points at which a transformation of composites with the morphism lifts are a
cut-out locus.

## Main definitions

* `MainEquivalence.HasClosedLifts U`: finitely many functions decide whether maps of images lift.

## Main results

* `MainEquivalence.hasClosedLifts_of_classified`
* `MainEquivalence.HasClosedLifts.cutOut`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open LanglandsTheory.Hecke (exists_finset_eq_of_isIndProjective)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding_of_isReduced)
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] {C D Q : ClassicalPrestack k}

/-- Finitely many functions decide whether a map of images comes from a map of points. -/
def HasClosedLifts (U : C.toBasedCategory ⥤ᵇ D.toBasedCategory) : Prop :=
  ∀ ⦃x y : C.obj⦄ (m : U.obj x ⟶ U.obj y), IsReduced (C.p.obj x) → IsReduced (C.p.obj y) →
    ∃ t : Finset (C.p.obj y), ∀ (z : C.obj) (g : y ⟶ z), IsReduced (C.p.obj z) →
      ((∃ f : x ⟶ z, U.map f = m ≫ U.map g) ↔ ∀ r ∈ t, (C.p.map g).hom r = 0)

/-- An element goes to zero over equal algebras if it does over the given ones. -/
private theorem hom_eq_zero_iff {A B A' B' : CommAlgCat.{u} k} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : A = A') (e' : B = B') (h : f = eqToHom e ≫ g ≫ eqToHom e'.symm) (r : A) :
    f.hom r = 0 ↔ g.hom ((eqToHom e).hom r) = 0 := by
  subst e e'
  simp [h]

variable {U : C.toBasedCategory ⥤ᵇ D.toBasedCategory}

/-- **The points at which a transformation lifts are cut out.** -/
theorem HasClosedLifts.cutOut (h : HasClosedLifts U) (Y Y' : Q.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (θ : ∀ q, U.obj (Y.obj q) ⟶ U.obj (Y'.obj q))
    (hθ : ∀ {q q' : Q.obj} (m : q ⟶ q'), U.map (Y.map m) ≫ θ q' = θ q ≫ U.map (Y'.map m)) :
    CutOut Q {q | ∃ w : Y.obj q ⟶ Y'.obj q, U.map w = θ q}
      (avoiding Q {q | ∃ w : Y.obj q ⟶ Y'.obj q, U.map w = θ q}) := by
  classical
  have key {q q' : Q.obj} (m : q ⟶ q') : (∃ w : Y.obj q' ⟶ Y'.obj q', U.map w = θ q') ↔
      ∃ f : Y.obj q ⟶ Y'.obj q', U.map f = θ q ≫ U.map (Y'.map m) := by
    refine ⟨fun ⟨w, hw⟩ => ⟨Y.map m ≫ w, ?_⟩, fun ⟨f, hf⟩ => ?_⟩
    · rw [U.map_comp, hw, hθ]
    · obtain ⟨w, hw, -⟩ := exists_map_eq_of_comp (G := U) (Y.map m) f ((hθ m).trans hf.symm)
      exact ⟨w, hw⟩
  refine cutOut_avoiding_of_isReduced (fun {q q'} m ⟨w, hw⟩ => (key m).2 ⟨w ≫ Y'.map m, ?_⟩)
    fun q hq => ?_
  · rw [U.map_comp, hw]
  · obtain ⟨t, ht⟩ := h (θ q) (by rwa [Y.w_obj]) (by rwa [Y'.w_obj])
    refine ⟨t.image (eqToHom (Y'.w_obj q)).hom, fun q' m hq' => (key m).trans
      ((ht _ (Y'.map m) (by rwa [Y'.w_obj])).trans ?_)⟩
    rw [Finset.forall_mem_image]
    exact forall₂_congr fun r _ =>
      hom_eq_zero_iff (Y'.w_obj q) (Y'.w_obj q') (Functor.congr_hom Y'.w m) r

end

section

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k}
  {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}

/-- **Two elements of an ind-projective functor agree on a closed locus** of every reduced
algebra. -/
theorem exists_finset_map_eq_iff (hR : Algebra.FiniteType k R) (hR' : IsReduced R)
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    {A : CommAlgCat.{u} k} (hA : IsReduced A) (a a' : F.obj A) :
    ∃ t : Finset A, ∀ (B : CommAlgCat.{u} k) (g : A ⟶ B),
      F.map g a = F.map g a' ↔ ∀ r ∈ t, g.hom r = 0 := by
  classical
  obtain ⟨-, -, -, -, -, -, hdesc⟩ := exists_points_of_isIndProjectiveOnAlgebras hR hR' p hp
  obtain ⟨S, s, b, hS, -, rfl⟩ := hdesc A hA a
  obtain ⟨S', s', b', hS', -, rfl⟩ := hdesc A hA a'
  let T := CommAlgCat.of k (S ⊗[k] S')
  let i : S ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let i' : S' ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let l : T ⟶ A := CommAlgCat.ofHom (Algebra.TensorProduct.productMap s.hom s'.hom)
  have : Algebra.FiniteType k (S ⊗[k] S') := hS.trans inferInstance
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k (S ⊗[k] S')
  have hi : i ≫ l = s := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  have hi' : i' ≫ l = s' := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  obtain ⟨t, ht⟩ := exists_finset_eq_of_isIndProjective hp T (F.map i b) (F.map i' b')
  refine ⟨t.image l.hom, fun B g => ?_⟩
  rw [Finset.forall_mem_image, ← hi, ← hi', Functor.map_comp_apply, Functor.map_comp_apply,
    ← Functor.map_comp_apply F l g, ← Functor.map_comp_apply F l g]
  exact ht B (l ≫ g)

omit [CharZero k] in
/-- Points classified by a functor on reduced algebras have maps where their invariants agree. -/
private theorem exists_hom_of_invariant_eq {W : ClassicalPrestack k}
    {c : ∀ w : W.obj, F.obj (W.p.obj w)}
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃ φ : w ⟶ w', W.p.map φ = eqToHom e)
    {w w' : W.obj} (hw' : IsReduced (W.p.obj w')) (m : W.p.obj w ⟶ W.p.obj w')
    (h : F.map m (c w) = c w') : ∃ φ : w ⟶ w', W.p.map φ = m := by
  obtain ⟨w₁, l, hl⟩ := W.exists_lift w m
  have e : W.p.obj w₁ = W.p.obj w' := IsHomLift.codomain_eq W.p m l
  have hm : W.p.map l ≫ eqToHom e = m := by
    rw [IsHomLift.fac' W.p m l]
    simp
  obtain ⟨φ, hφ⟩ := hiso e (e ▸ hw') (by rw [← hc l, ← Functor.map_comp_apply, hm, h])
  exact ⟨l ≫ φ, by rw [W.p.map_comp, hφ, hm]⟩

variable {C D : ClassicalPrestack k} {U : C.toBasedCategory ⥤ᵇ D.toBasedCategory}

/-- **Morphisms with slices classified by ind-projective functors** have closed lifts. -/
theorem hasClosedLifts_of_classified
    (hD : ∀ d : D.obj, IsReduced (D.p.obj d) → ∃ v : D.obj, Nonempty (v ⟶ d) ∧
      Algebra.FiniteType k (D.p.obj v) ∧ IsReduced (D.p.obj v))
    (hU : ∀ v : D.obj, Algebra.FiniteType k (D.p.obj v) → IsReduced (D.p.obj v) →
      ∃ (F : CommAlgCat.{u} k ⥤ Type (u + 1))
        (p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
          ((algSpec (CommRingCat.of k)).obj (op (D.p.obj v))) ⋙ uliftFunctor.{u + 1})
        (c : ∀ w : (sliceTotal U v).obj, F.obj ((sliceTotal U v).p.obj w)),
        IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p ∧
          (∀ {w w' : (sliceTotal U v).obj} (φ : w ⟶ w'),
            F.map ((sliceTotal U v).p.map φ) (c w) = c w') ∧
          ∀ {w w' : (sliceTotal U v).obj}
            (e : (sliceTotal U v).p.obj w = (sliceTotal U v).p.obj w'),
            IsReduced ((sliceTotal U v).p.obj w) → F.map (eqToHom e) (c w) = c w' →
              ∃ φ : w ⟶ w', (sliceTotal U v).p.map φ = eqToHom e) : HasClosedLifts U := by
  intro x y m hx hy
  obtain ⟨v, ⟨γ⟩, hv, hv'⟩ := hD (U.obj x) (by rwa [U.w_obj])
  obtain ⟨F, p, c, hp, hc, hiso⟩ := hU v hv hv'
  let pt (z : C.obj) (δ : v ⟶ U.obj z) : (sliceTotal U v).obj := ⟨z, δ⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ∀ z, (v ⟶ U.obj z) → F.obj (C.p.obj z), κ = fun z δ => c (pt z δ) :=
    ⟨_, rfl⟩
  have hκ' {z z' : C.obj} (g : z ⟶ z') {δ : v ⟶ U.obj z} {δ' : v ⟶ U.obj z'}
      (h : δ ≫ U.map g = δ') : F.map (C.p.map g) (κ z δ) = κ z' δ' := by
    subst hκ
    exact hc (w := pt z δ) (w' := pt z' δ') ⟨g, h⟩
  let μ : C.p.obj x ⟶ C.p.obj y := eqToHom (U.w_obj x).symm ≫ D.p.map m ≫ eqToHom (U.w_obj y)
  obtain ⟨t, ht⟩ := exists_finset_map_eq_iff hv hv' hp hy (F.map μ (κ x γ)) (κ y (γ ≫ m))
  refine ⟨t, fun z g hz => Iff.trans ?_ (ht _ (C.p.map g))⟩
  have hp {a b : C.obj} (f : a ⟶ b) : C.p.map f =
      eqToHom (U.w_obj a).symm ≫ D.p.map (U.map f) ≫ eqToHom (U.w_obj b) :=
    Functor.congr_hom U.w.symm f
  have hμ : μ ≫ C.p.map g =
      eqToHom (U.w_obj x).symm ≫ D.p.map (m ≫ U.map g) ≫ eqToHom (U.w_obj z) := by
    rw [hp g, D.p.map_comp]
    simp [μ]
  rw [hκ' g (Category.assoc _ _ _), ← Functor.map_comp_apply]
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · rw [hμ, ← hf, ← hp, hκ' f rfl]
  · subst hκ
    obtain ⟨φ, hφ⟩ := exists_hom_of_invariant_eq hc hiso (w := pt x γ)
      (w' := pt z (γ ≫ m ≫ U.map g)) hz (μ ≫ C.p.map g) h
    refine ⟨φ.1, LanglandsTheory.Hecke.point_ext_of_comp γ ?_ φ.2⟩
    have := (hp φ.1).symm.trans (hφ.trans hμ)
    exact (cancel_mono _).1 ((cancel_epi _).1 this)

end

end MainEquivalence
