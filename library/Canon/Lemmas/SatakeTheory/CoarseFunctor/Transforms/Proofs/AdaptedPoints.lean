import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointLocalisation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions

/-!
# Smooth charts for crystals given by modifications

Near each point the modifications have a chart that is smooth over products of charts of the two
prestacks with a given affine scheme over the types.

## Main definitions

* `SatakeTheory.Transforms.IsAdapted`: such charts.

## Main results

* `SatakeTheory.Transforms.IsModified.exists_isAdapted`: existence.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {W E B Z Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] {K : Crystals Y} {N : Crystals B} {P : Crystals E}
  {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

variable (s t r q K ν π) in
/-- A point with a modification that is smooth over products of a point of the types with points of
the two prestacks, and where the crystal is a product. -/
structure IsAdapted {z : Z.obj} {y : Y.obj} {b : B.obj} {w : W.obj} (m : z ⟶ s.obj (r.obj w))
    (n : y ⟶ t.obj (r.obj w)) (l : b ⟶ q.obj w) : Prop where
  smooth : (Algebra.TensorProduct.productMap (imageMap (r.comp t) n).hom
    (imageMap (r.comp s) m).hom).toRingHom.Smooth
  smooth_result : (Algebra.TensorProduct.productMap (imageMap (r.comp t) n).hom
    (imageMap q l).hom).toRingHom.Smooth
  exists_iso : ∃ i : (atPoint r w).obj P ≅ (atPoint (r.comp t) w).obj K ⊗ (atPoint q w).obj N,
    ∀ a, mapAction (atPoint r w) π a ≫ i.hom = i.hom ≫ tensorAction _ (mapAction (atPoint q w) ν) a

/-- Formally smooth maps of algebras of finite type are smooth. -/
theorem smooth_of_formallySmooth {k R S : Type*} [Field k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    {f : R →ₐ[k] S} (hf : f.toRingHom.FormallySmooth) : f.toRingHom.Smooth := by
  have := Algebra.FiniteType.isNoetherianRing k R
  exact RingHom.smooth_def.2 ⟨hf, RingHom.FinitePresentation.of_finiteType.1
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R) (by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
      exact (RingHom.finiteType_algebraMap).2 inferInstance))⟩

/-- **Adapted points exist** near each point with values in a field. -/
theorem IsModified.exists_isAdapted (hE : IsProduct s t) (h : IsModified r t q K ν π)
    (hB : B.HasFibreProducts) (hB' : HasCharts B) {z : Z.obj} (hz : Z.HasInfinitesimalLifting z)
    [Algebra.FiniteType k (Z.p.obj z)] {y : Y.obj} [Algebra.FiniteType k (Y.p.obj y)] {e : E.obj}
    (he : IsField (E.p.obj e)) (m : z ⟶ s.obj e) (n : y ⟶ t.obj e) :
    ∃ (w : W.obj) (m' : z ⟶ s.obj (r.obj w)) (n' : y ⟶ t.obj (r.obj w)) (b : B.obj)
      (l : b ⟶ q.obj w), IsAdapted s t r q K ν π m' n' l ∧ B.HasInfinitesimalLifting b ∧
        Algebra.Smooth k (B.p.obj b) ∧
        (∃ d : ℕ, Nonempty (CoordinateSystem k (B.p.obj b) (Fin d))) ∧
        ∃ (v : W.obj) (f : w ⟶ v) (g : e ⟶ r.obj v) (hv : IsField (W.p.obj v)),
          (letI := hv.toField; IsAlgClosed (W.p.obj v)) ∧
            m ≫ s.map g = m' ≫ s.map (r.map f) ∧ n ≫ t.map g = n' ≫ t.map (r.map f) := by
  obtain ⟨e₀, m₀, n₀, h₀⟩ := hE.exists_tensorPoint z y
  obtain ⟨φ, ⟨rfl, rfl⟩, -⟩ := hE.existsUnique_of_tensorPoint h₀ m n
  have hf₀ : Algebra.FiniteType k (E.p.obj e₀) := .equiv
    (.trans (S := Y.p.obj y) inferInstance inferInstance) (AlgEquiv.ofBijective _ h₀)
  have hp : (RingHom.ker (E.p.map φ).hom.toRingHom).IsPrime :=
    let _ := he.toField
    RingHom.ker_isPrime _
  obtain ⟨w₀, f₀, hf, ⟨P₀, hP₀⟩, i, hi⟩ := h.exists_iso e₀ hf₀ ⟨_, hp⟩
  have hlift := ((hE.hasLiftingOver h₀ hz).comp hf.formallySmooth).of_isDetermined
    h.isFormallySmooth h.isDetermined
  obtain ⟨Λ, c, hc, hc'⟩ := hB'
  let ε : B.p.obj (q.obj w₀) ≅ E.p.obj (r.obj w₀) :=
    eqToIso ((q.w_obj w₀).trans (r.w_obj w₀).symm)
  obtain ⟨b, d, u, v, hu, ⟨P₁, hP₁⟩, hb, hbs, hbc⟩ := (hc' (q.obj w₀)).exists_coordinates hc
    (PrimeSpectrum.comap ε.hom.hom.toRingHom P₀)
  obtain ⟨x, a₁, a₂, hx, hxf⟩ := hB b (q.obj w₀)
  obtain ⟨w, ψ, j, hj⟩ := exists_lift_of_hom q w₀ a₂
  let J : B.p.obj x ≅ W.p.obj w := B.p.mapIso j ≪≫ eqToIso (q.w_obj w)
  have hψ : W.p.map ψ = (eqToIso (q.w_obj w₀).symm).hom ≫ B.p.map a₂ ≫ J.hom := by
    have h1 := map_map_eq q ψ
    rw [← hj, Functor.map_comp] at h1
    simp [J, reassoc_of% h1]
  have hW₀ : Algebra.FiniteType k (B.p.obj (q.obj w₀)) := by
    have h1 : Algebra.FiniteType k (E.p.obj (r.obj w₀)) := by
      have h2 := (RingHom.FiniteType.of_finitePresentation hf.finitePresentation).comp
        (RingHom.finiteType_algebraMap.2 hf₀)
      rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h2
      exact RingHom.finiteType_algebraMap.1 h2
    exact h1.equiv (CommAlgCat.algEquivOfIso ε).symm
  have hx' : Algebra.FiniteType k (B.p.obj x) := hxf inferInstance hW₀
  have hψs : (W.p.map ψ).hom.toRingHom.Smooth := by
    rw [hψ]
    exact ((RingHom.Smooth.of_bijective
      (CommAlgCat.algEquivOfIso (eqToIso (q.w_obj w₀).symm)).bijective).comp
        (smooth_of_formallySmooth (formallySmooth_of_coproduct hb a₁ a₂ fun _ => hx))).comp
          (.of_bijective (CommAlgCat.algEquivOfIso J).bijective)
  have hF : imageMap r (f₀ ≫ r.map ψ) = imageMap r f₀ ≫ W.p.map ψ := imageMap_map r f₀ ψ
  have hs : imageMap (r.comp s) (m₀ ≫ s.map (f₀ ≫ r.map ψ) : z ⟶ s.obj (r.obj w)) =
      imageMap s m₀ ≫ imageMap r f₀ ≫ W.p.map ψ := by rw [← hF, imageMap_comp]
  have ht : imageMap (r.comp t) (n₀ ≫ t.map (f₀ ≫ r.map ψ) : y ⟶ t.obj (r.obj w)) =
      imageMap t n₀ ≫ imageMap r f₀ ≫ W.p.map ψ := by rw [← hF, imageMap_comp]
  refine ⟨w, m₀ ≫ s.map (f₀ ≫ r.map ψ), n₀ ≫ t.map (f₀ ≫ r.map ψ), b, a₁ ≫ j.hom,
    ⟨?_, ?_, exists_iso_tensor_of_hom r (r.comp t) q ψ hi⟩, hb, hbs, hbc, ?_⟩
  · have h1 : Algebra.TensorProduct.productMap (imageMap t n₀ ≫ imageMap r f₀ ≫ W.p.map ψ).hom
        (imageMap s m₀ ≫ imageMap r f₀ ≫ W.p.map ψ).hom = ((W.p.map ψ).hom.comp
          ((CommAlgCat.algEquivOfIso (eqToIso (r.w_obj w₀))).toAlgHom.comp (E.p.map f₀).hom)).comp
            (Algebra.TensorProduct.productMap (imageMap t n₀).hom (imageMap s m₀).hom) := by
      refine Algebra.TensorProduct.ext' fun a b => ?_
      simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, map_mul]
      rfl
    rw [hs, ht, h1]
    exact (RingHom.Smooth.of_bijective h₀).comp ((hf.comp (.of_bijective
      (CommAlgCat.algEquivOfIso (eqToIso (r.w_obj w₀))).bijective)).comp hψs)
  · let T : FiberProductPoint B.toFinal Y.toFinal := (prodLift q (r.comp t)).obj w₀
    let m₁ : y ⟶ T.snd := n₀ ≫ t.map f₀
    have h1 : (Algebra.TensorProduct.productMap (B.p.map a₁).hom
        ((B.p.map a₂).hom.comp (sndAlgebra T m₁))).toRingHom.Smooth :=
      have : Algebra.FiniteType k (B.p.obj b ⊗[k] Y.p.obj y) :=
        .trans (S := B.p.obj b) inferInstance inferInstance
      smooth_of_formallySmooth (hlift.formallySmooth a₁ a₂ fun _ => hx)
    have h2 : imageMap t n₀ ≫ imageMap r f₀ ≫ (eqToIso (q.w_obj w₀).symm).hom =
        CommAlgCat.ofHom (sndAlgebra T m₁) := by
      rw [← Category.assoc, ← imageMap_comp]
      exact (Category.assoc _ _ _).trans (congrArg (Y.p.map m₁ ≫ ·) (eqToHom_trans
        ((r.comp t).w_obj w₀) (q.w_obj w₀).symm))
    have h4 : imageMap (r.comp t) (n₀ ≫ t.map (f₀ ≫ r.map ψ) : y ⟶ t.obj (r.obj w)) =
        CommAlgCat.ofHom (sndAlgebra T m₁) ≫ B.p.map a₂ ≫ J.hom := by
      rw [ht, hψ, ← h2]
      exact (congrArg (imageMap t n₀ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm
    have h5 : imageMap q (a₁ ≫ j.hom) = B.p.map a₁ ≫ J.hom :=
      (congrArg (· ≫ eqToHom (q.w_obj w)) (B.p.map_comp a₁ j.hom)).trans (Category.assoc _ _ _)
    have h3 : Algebra.TensorProduct.productMap
        (imageMap (r.comp t) (n₀ ≫ t.map (f₀ ≫ r.map ψ) : y ⟶ t.obj (r.obj w))).hom
          (imageMap q (a₁ ≫ j.hom)).hom = ((CommAlgCat.algEquivOfIso J).toAlgHom.comp
            (Algebra.TensorProduct.productMap (B.p.map a₁).hom
              ((B.p.map a₂).hom.comp (sndAlgebra T m₁)))).comp
                (Algebra.TensorProduct.comm k (Y.p.obj y) (B.p.obj b)).toAlgHom := by
      rw [h4, h5]
      refine Algebra.TensorProduct.ext' fun a b => (mul_comm _ _).trans ?_
      refine Eq.trans ?_ (map_mul (CommAlgCat.algEquivOfIso J) _ _).symm
      rfl
    rw [h3]
    exact (RingHom.Smooth.of_bijective (Algebra.TensorProduct.comm k _ _).bijective).comp
      (h1.comp (.of_bijective (CommAlgCat.algEquivOfIso J).bijective))
  · obtain ⟨g₁, ⟨-, hg₁⟩, -⟩ := hx v u
    have hω : E.p.map (f₀ ≫ r.map ψ) ≫ (eqToIso (r.w_obj w)).hom ≫ J.inv ≫ B.p.map g₁ =
        E.p.map f₀ ≫ ε.inv ≫ B.p.map u := by
      rw [Functor.map_comp, map_map_eq, hψ, ← hg₁, Functor.map_comp]
      simp [ε]
    obtain ⟨v', g, n, hv', hc, hn⟩ := exists_field_extension r he φ (f₀ ≫ r.map ψ)
      (PrimeSpectrum.comap ((eqToIso (r.w_obj w)).hom ≫ J.inv ≫ B.p.map g₁).hom.toRingHom P₁) (by
        have h1 : PrimeSpectrum.comap ε.inv.hom.toRingHom
            (PrimeSpectrum.comap (B.p.map u).hom.toRingHom P₁) = P₀ := by
          rw [hP₁, ← PrimeSpectrum.comap_comp_apply]
          have h2 : ε.hom.hom.toRingHom.comp ε.inv.hom.toRingHom = RingHom.id _ :=
            congrArg (fun f => f.hom.toRingHom) ε.inv_hom_id
          rw [h2]
          rfl
        have h2 := congrArg (fun f => (PrimeSpectrum.comap f.hom.toRingHom P₁).asIdeal) hω
        refine h2.trans (Eq.trans ?_ (congrArg PrimeSpectrum.asIdeal hP₀))
        exact congrArg (fun p => (PrimeSpectrum.comap (E.p.map f₀).hom.toRingHom p).asIdeal) h1)
    refine ⟨v', g, n, hv', hc, ?_, ?_⟩
    · rw [Category.assoc, ← s.map_comp, hn, s.map_comp, Category.assoc]
    · rw [Category.assoc, ← t.map_comp, hn, t.map_comp, Category.assoc]

end SatakeTheory.Transforms

end
