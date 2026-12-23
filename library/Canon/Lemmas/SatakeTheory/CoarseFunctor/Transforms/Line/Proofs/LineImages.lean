import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LinePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductBounds

/-!
# Covectors of direct images along the projective line

Let a crystal `G` on a product with the projective line vanish at a rational point of the line.  A
characteristic covector of its direct image is a covector of `G` that is constant along the line.
Conversely, such a covector that comes from finitely many points only is one of the direct image.

## Main results

* `SatakeTheory.Transforms.VanishesAt.exists_isHit`: covectors of direct images are constant.
* `SatakeTheory.Transforms.VanishesAt.isCharacteristic`: the converse.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open AlgebraicGeometry (Spec projectiveLine IsOpenImmersion algSpec)

namespace SatakeTheory.Transforms

open Crystals

section Values

variable {k : Type u} [Field k]

/-- Finitely many points of a scheme miss a rational point of an affine line in it. -/
theorem exists_disjoint_range_lineValue [CharZero k] {Q : Over (Spec (.of k))}
    (j : affineLine k ⟶ Q) [IsOpenImmersion j.left] {S : Set Q.left} (hS : S.Finite) :
    ∃ a : k, ∀ B : CommAlgCat.{u} k,
      Disjoint (Set.range (lineValue (algebraMap k B a) ≫ j).left) S := by
  let z (a : k) : PrimeSpectrum (MvPolynomial (Fin 1) k) :=
    PrimeSpectrum.comap (MvPolynomial.aeval fun _ => a).toRingHom ⊥
  have hz : Function.Injective z := fun a b h => by
    have h1 : MvPolynomial.X 0 - MvPolynomial.C a ∈ (z b).asIdeal := by
      rw [← h]
      simp [z]
    simpa [z, sub_eq_zero, eq_comm] using h1
  obtain ⟨a, ha⟩ := (hS.preimage (f := fun a => j.left (z a))
    (j.left.isOpenEmbedding.injective.comp hz).injOn).exists_notMem
  refine ⟨a, fun B => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨v, rfl⟩ hv
  have h1 : (MvPolynomial.aeval (R := k) fun _ : Fin 1 => algebraMap k B a).toRingHom =
      (algebraMap k B).comp (MvPolynomial.aeval fun _ => a).toRingHom :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  have h2 : (lineValue (algebraMap k B a)).left v = z a :=
    (congrArg (fun f => PrimeSpectrum.comap f v) h1).trans
      ((PrimeSpectrum.comap_comp_apply _ _ _).trans (congrArg _ (Subsingleton.elim _ _)))
  exact ha ((congrArg (fun y => j.left y ∈ S) h2).mp hv)

end Values

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {E X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {V : Crystals X} {β : A →ₐ[k] End V} {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x}

/-- Characteristic covectors on a chart as those on its affine scheme. -/
theorem isChartCharacteristic_iff {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) (η : Fin n → X.p.obj x) :
    CoarseFunctor.Joint.IsChartCharacteristic (mapAction (toStable X) β) χ c g η ↔
      IsAffineCharacteristic c (mapAction (pull (pointPrestack w)) β)
        (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom η := by
  obtain ⟨e⟩ := nonempty_affineComplex_pointPrestack w
  have key (i : ℤ) := c.isCharacteristic_congr
    (α := CoarseFunctor.Joint.chartAction (mapAction (toStable X) β) c i)
    (β := affineAction c (mapAction (pull (pointPrestack w)) β) i)
    ((Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ i)).app V)
    (fun a => (Functor.isoWhiskerRight e _).hom.naturality (β a))
    (q := (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom) (η := η)
  exact ⟨fun ⟨_, i, h⟩ => ⟨i, (key i).1 h⟩, fun ⟨i, h⟩ => ⟨‹_›, i, (key i).2 h⟩⟩

omit [IsNoetherianRing A] in
/-- Actions on inverse images along a composite. -/
theorem isAffineCharacteristic_comp_iff {E' : ClassicalPrestack k} {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
    (F : (affinePoints R).toBasedCategory ⥤ᵇ E'.toBasedCategory)
    (a : E'.toBasedCategory ⥤ᵇ E.toBasedCategory) {G : Crystals E} (α : A →ₐ[k] End G) {K : Type u}
    [Field K] {q : A ⊗[k] R →+* K} {η : Fin n → K} :
    IsAffineCharacteristic c (mapAction (pull (F.comp a)) α) q η ↔
      IsAffineCharacteristic c (mapAction (pull F) (mapAction (pull a) α)) q η := by
  have key {H : Crystals E ⥤ Crystals (affinePoints R)} [H.Additive] [H.Linear k]
      (h : H = pull a ⋙ pull F) : IsAffineCharacteristic c (mapAction H α) q η ↔
        IsAffineCharacteristic c (mapAction (pull F) (mapAction (pull a) α)) q η := by
    subst h
    rfl
  exact key (pull_comp F a)

variable {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}
  {b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k} {G : Crystals E} {α : A →ₐ[k] End G}
  {ξ : Covector x}

/-- **Covectors of direct images** of crystals that vanish at a rational point. -/
theorem VanishesAt.exists_isHit (hG : VanishesAt t b G) (hE : IsProduct s t)
    (hX : X.HasFibreProducts) (hV : IsPushed s α β) (hx : IsField (X.p.obj x))
    (h : IsCharacteristic β χ ξ) : ∃ e, IsHit s α χ ξ e := by
  obtain ⟨w, hw, n, c, g, h⟩ := h
  obtain ⟨_, -⟩ := id h
  have h1 := (isChartCharacteristic_iff c g _).1 h
  obtain ⟨j, j', E', s', t', a, F, F', _, _, -, hE', sq, hF, hF', hG'⟩ :=
    hG.exists_vanishesAtInfinity hE w
  have hV' := hV.baseChange (hE.hasDirectImages hasDirectImages_toFinal) sq
  have hE₀ := hE.hasFibreProducts hX (hasFibreProducts_schemePoints _)
  let _ := hx.toField
  obtain ⟨L, _, τ, q', hq, h2 | h2⟩ := hG'.exists_isAffineCharacteristic hE' hV' h1
  · exact hF.exists_isHit hE hE₀ hX hw hx hq ((isAffineCharacteristic_comp_iff F a α).2 h2)
  · exact hF'.exists_isHit hE hE₀ hX hw hx hq ((isAffineCharacteristic_comp_iff F' a α).2 h2)

/-- **Covectors of direct images** of crystals that vanish at a rational point, from those that come
from finitely many points. -/
theorem VanishesAt.isCharacteristic (hG : VanishesAt t b G) (hE : IsProduct s t)
    (hX : X.HasFibreProducts) (hV : IsPushed s α β) (hx : IsField (X.p.obj x)) (hx' : HasChartAt x)
    {S : Set (projectiveLine k).left} (hS : S.Finite)
    (hfin : ∀ e, IsHit s α χ ξ e → support (t.obj e) ⊆ S) (hit : ∃ e, IsHit s α χ ξ e) :
    IsCharacteristic β χ ξ := by
  obtain ⟨w₀, hw₀, _, ⟨g₀⟩⟩ := hx'
  obtain ⟨w, m, g, n, c, -, hm, hw⟩ := exists_coordinates_near hx g₀
  replace hw := hw hw₀
  have := smooth_of_smooth_map hm
  obtain ⟨j, j', E', s', t', a, F, F', _, _, hj, hE', sq, hF, hF', hG'⟩ :=
    hG.exists_vanishesAtInfinity hE w
  have hV' := hV.baseChange (hE.hasDirectImages hasDirectImages_toFinal) sq
  have hE₀ := hE.hasFibreProducts hX (hasFibreProducts_schemePoints _)
  let _ := hx.toField
  -- a covector at a point of a chart that is not characteristic
  have key {j : affineLine k ⟶ projectiveLine k} [IsOpenImmersion j.left]
      {F : (affinePoints (.of k (Polynomial (X.p.obj w)))).toBasedCategory ⥤ᵇ E'.toBasedCategory}
      (hF : IsLineChart s t w j (F.comp a)) : ∃ (L : Type u) (_ : Field L) (τ : X.p.obj x →+* L)
        (q' : A ⊗[k] Polynomial (X.p.obj w) →+* L),
          q'.comp (CoordinateSystem.lineInclusion k (X.p.obj w) A) =
            τ.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom ∧
          ¬ IsAffineCharacteristic c.line (mapAction (pull F) (mapAction (pull a) α)) q'
            (Fin.snoc (τ ∘ ξ.coordinates c g) 0) := by
    obtain ⟨r, hr⟩ := exists_disjoint_range_lineValue j hS
    obtain ⟨e, m', ν, _, hν⟩ := hE.exists_point x (y := linePoint j)
      (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => algebraMap k (X.p.obj x) r))
    let i := asIso (imageMap s m')
    have he : IsField (E.p.obj e) :=
      (CommAlgCat.algEquivOfIso i).symm.toMulEquiv.isField hx
    have := he.isDomain
    obtain ⟨ξ', hξ⟩ := Covector.exists_isExtension hX hw g hx m' ξ
    obtain ⟨L, _, τ, q', hq, h⟩ :=
      hF.exists_isAffineCharacteristic_iff (α := α) hE hE₀ hw he hξ χ c g ν
    refine ⟨L, _, τ, q', hq, fun h' => ?_⟩
    have h1 := hfin e ⟨m', he, this, ξ', hξ, h.2 ((isAffineCharacteristic_comp_iff F a α).2 h')⟩
    have h2 : ν.1 = CommAlgCat.ofHom (MvPolynomial.aeval fun _ => algebraMap k (t.obj e).1 r) := by
      refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun l => (algebraIso t e).injective ?_)
      refine (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hν) (.X l)).trans ?_
      exact (congrArg i.hom.hom (MvPolynomial.aeval_X _ l)).trans ((i.hom.hom.commutes r).trans
        (((algebraIso t e).commutes r).symm.trans (congrArg (algebraIso t e)
          (MvPolynomial.aeval_X (fun _ => algebraMap k (t.obj e).1 r) l).symm)))
    have h3 : (t.obj e).2 = lineValue (algebraMap k (t.obj e).1 r) ≫ j :=
      ν.2.symm.trans (congrArg (fun f => (algSpec (.of k)).map (Quiver.Hom.op f) ≫ j) h2)
    have h4 := hr (t.obj e).1
    rw [← h3] at h4
    have : Nontrivial (t.obj e).1 := (isField_map t he).nontrivial
    exact h4.le_bot ⟨⟨Classical.arbitrary (PrimeSpectrum (t.obj e).1), rfl⟩, h1 ⟨_, rfl⟩⟩
  refine ⟨w, hw, n, c, g, (isChartCharacteristic_iff c g _).2
    (hG'.isAffineCharacteristic hE' hV' (key hF) (key hF') ?_)⟩
  obtain ⟨e, m', he, _, ξ', hξ, h⟩ := hit
  have h₀ : IsField (t.obj e).1 := isField_map t he
  let := h₀.toField
  let v : PrimeSpectrum (t.obj e).1 := ⊥
  have hν {j : affineLine k ⟶ projectiveLine k} [IsOpenImmersion j.left]
      (hv : (t.obj e).2.left v ∈ Set.range j.left) : Nonempty (linePoint j ⟶ t.obj e) :=
    let ⟨g, hg⟩ := exists_hom_of_range_subset (B := .of k (MvPolynomial (Fin 1) k)) j (t.obj e).2
      (Set.range_subset_iff.2 fun v' =>
        Subsingleton.elim (α := PrimeSpectrum (t.obj e).1) v v' ▸ hv)
    ⟨CategoryOfElements.homMk _ _ g hg⟩
  obtain hv | hv := hj.ge (Set.mem_univ ((t.obj e).2.left v))
  · obtain ⟨ν⟩ := hν hv
    obtain ⟨L, _, τ, q', hq, h'⟩ :=
      hF.exists_isAffineCharacteristic_iff (α := α) hE hE₀ hw he hξ χ c g ν
    exact ⟨L, _, τ, q', hq, .inl ((isAffineCharacteristic_comp_iff F a α).1 (h'.1 h))⟩
  · obtain ⟨ν⟩ := hν hv
    obtain ⟨L, _, τ, q', hq, h'⟩ :=
      hF'.exists_isAffineCharacteristic_iff (α := α) hE hE₀ hw he hξ χ c g ν
    exact ⟨L, _, τ, q', hq, .inr ((isAffineCharacteristic_comp_iff F' a α).1 (h'.1 h))⟩

end SatakeTheory.Transforms

end
