import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AddedAutomorphisms
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularSolutions

/-!
# Pullback of crystals to the solutions of a linear equation

Let a functor on the points of a prestack in groupoids have smooth elements, let each point have an
element smooth locally, and let paths along the affine line join any two elements of a point.  Then
pullback of crystals to the prestack of elements is fully faithful.  For functions `a₁, …, aₙ`
without common zero this applies to the solutions of `∑ aᵢ zᵢ = 1`.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_pullbackCrystals_of_paths`
* `MainEquivalence.full_and_faithful_unimodularSolutions`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isPullback_dgPointsMap_of_points isStableCategory_qcoh sheafPullback)
open LanglandsTheory.Hecke (deRhamMap_comp)
open SatakeTheory.CoarseFunctor.Joint (exists_away)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor that detects isomorphisms is fully faithful if the couniversal arrows to its values
are invertible. -/
theorem full_and_faithful_of_isIso_couniversal {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D}
    [P.ReflectsIsomorphisms] (h : ∀ K, ∃ (M : C) (ε : P.obj M ⟶ P.obj K), IsIso ε ∧
      ∀ N, Function.Bijective fun φ : N ⟶ M => P.map φ ≫ ε) : P.Full ∧ P.Faithful := by
  choose M ε _ hε using h
  choose η hη using fun K => (hε K K).2 (𝟙 (P.obj K))
  have hP (K) : P.map (η K) = inv (ε K) := IsIso.eq_inv_of_inv_hom_id (hη K)
  have hi (K) : IsIso (η K) :=
    have : IsIso (P.map (η K)) := by rw [hP]; infer_instance
    isIso_of_reflects_iso _ P
  refine ⟨⟨fun {N K} g => ?_⟩, ⟨fun {N K} f f' hf => ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := (hε K N).2 g
    exact ⟨φ ≫ inv (η K), by simpa [hP] using hφ⟩
  · exact (cancel_mono (η K)).1 ((hε K N).1 (by simp [hf]))

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **Pullback of crystals to elements that are joined by paths** is fully faithful. -/
theorem full_and_faithful_pullbackCrystals_of_paths {F : X.obj ⥤ Type u} (hF : HasSmoothElements F)
    (hr : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), Nonempty (F.obj b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (h : ∀ y, F.obj y → F.obj y → X.p.obj y → F.obj y)
    (hh : ∀ {y z : X.obj} (m : y ⟶ z) (a b : F.obj y) (t : X.p.obj y),
      F.map m (h y a b t) = h z (F.map m a) (F.map m b) ((X.p.map m).hom t))
    (h₀ : ∀ y a b, h y a b 0 = a) (h₁ : ∀ y a b, h y a b 1 = b) :
    (pullbackCrystals (elementsProj X F)).Full ∧
      (pullbackCrystals (elementsProj X F)).Faithful := by
  let E := elementsPrestack X F
  let π := elementsProj X F
  let A := elementsTransport π (𝟙 (π.toFunctor ⋙ F))
  let P := elementsProj E (π.toFunctor ⋙ F)
  obtain ⟨_, _⟩ : (pullbackCrystals P).Full ∧ (pullbackCrystals P).Faithful :=
    full_and_faithful_pullbackCrystals_of_contraction (fun z => z.2) (fun m => m.2)
      (fun z a t => h z.1 z.2 a t)
      (fun {z z'} m a t => (hh m.1 z.2 a t).trans (congrArg (h z'.1 · _ _) m.2))
        (fun z a => h₀ _ _ _) (fun z a => h₁ _ _ _)
  have w : deRhamMap A ≫ deRhamMap π = deRhamMap P ≫ deRhamMap π :=
    (deRhamMap_comp _ _).symm.trans ((deRhamMap_congr (F := A.comp π) (G := P.comp π) rfl).trans
      (deRhamMap_comp _ _))
  have := quasicategory_dgAlgebra k
  have hsq := isPullback_dgPointsMap_of_points
    (isPullback_points_deRhamMap (t := A) (a := P) (b := π) (s := π)
      (isPullback_nerveMap_elementsMap (Iso.refl (π.toFunctor ⋙ F))) w) w
  have hπ : pullbackCrystals π ⋙ pullbackCrystals A = pullbackCrystals π ⋙ pullbackCrystals P :=
    (pullbackCrystals_comp (K := A.comp π) rfl).trans
      (pullbackCrystals_comp (K := P.comp π) rfl).symm
  have : (pullbackCrystals A).ReflectsIsomorphisms :=
    reflectsIsomorphisms_pullbackCrystals_of_surjective A fun x => ⟨⟨x, x.2⟩, rfl⟩
  have : (pullbackCrystals π).ReflectsIsomorphisms := by
    have := (isStableCategory_qcoh X.deRham).quasicategory
    have := (isStableCategory_qcoh E.deRham).quasicategory
    exact (isConservative_dmodPullback_of_reached π fun x hx p =>
      let ⟨b, m, ⟨z⟩, hm, hp⟩ := hr x hx p
      ⟨⟨b, z⟩, b, m, ⟨𝟙 b⟩, hm, hp⟩).reflectsIsomorphisms_hoFunctor
  refine full_and_faithful_of_isIso_couniversal fun K => ?_
  obtain ⟨M, ε, hε, hε'⟩ : ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham))
      (ε : (pullbackCrystals π).obj M ⟶ (pullbackCrystals π).obj K),
        (∀ N, Function.Bijective fun φ : N ⟶ M => (pullbackCrystals π).map φ ≫ ε) ∧
        ∀ N, Function.Bijective fun φ : N ⟶ (pullbackCrystals π).obj M =>
          (pullbackCrystals P).map φ ≫ eqToHom (Functor.congr_obj hπ.symm M) ≫
            (pullbackCrystals A).map ε :=
    CoarseFunctor.exists_couniversal_of_leftFibration
      (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))
      (hasPointwisePushforward_elementsProj hF) hsq w ((pullbackCrystals π).obj K)
  let e : (pullbackCrystals A).obj ((pullbackCrystals π).obj K) ≅
    (pullbackCrystals P).obj ((pullbackCrystals π).obj K) := eqToIso (Functor.congr_obj hπ K)
  exact ⟨M, ε, isIso_of_couniversal e (eqToIso (Functor.congr_obj hπ.symm M)) hε', hε⟩

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Solutions of a linear equation with sum one lift along square-zero extensions. -/
theorem exists_lift_solution {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (a : Fin n → R) {J : Ideal S} (hJ : J ^ 2 = ⊥) {s : Fin n → S}
    (hs : ∑ i, algebraMap R S (a i) * s i - 1 ∈ J) :
    ∃ s' : Fin n → S, (∀ i, s' i - s i ∈ J) ∧ ∑ i, algebraMap R S (a i) * s' i - 1 = 0 := by
  generalize hj : ∑ i, algebraMap R S (a i) * s i - 1 = j at hs
  refine ⟨fun i => s i - j * s i, fun i => ?_, ?_⟩
  · rw [sub_sub_cancel_left]
    exact J.neg_mem (J.mul_mem_right _ hs)
  · have h : j * j = 0 := by
      have := Ideal.mul_mem_mul hs hs
      rwa [← pow_two J, hJ, Ideal.mem_bot] at this
    have h' : ∑ i, algebraMap R S (a i) * (s i - j * s i) =
        (1 - j) * ∑ i, algebraMap R S (a i) * s i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h']
    linear_combination (1 - j) * hj - h

/-- The solutions of a linear equation with sum one are smooth over the points. -/
theorem hasSmoothElements_unimodularSolutions {A : ClassicalPrestack k} {n : ℕ}
    {a : ∀ y : A.obj, Fin n → A.p.obj y}
    (ha : ∀ {y z : A.obj} (m : y ⟶ z) (i : Fin n), (A.p.map m).hom (a y i) = a z i) :
    HasSmoothElements (unimodularSolutions a ha) :=
  hasSmoothElements_of_zeros fun y => ⟨Fin n, Unit, inferInstance, inferInstance,
    fun _ => ∑ i, MvPolynomial.C (a y i) * MvPolynomial.X i - 1, fun _ z => z.1,
    fun _ _ _ _ => rfl, fun {b} f => ⟨Subtype.val_injective, fun s => by
      have h : (∃ x : (unimodularSolutions a ha).obj b, x.1 = s) ↔ ∑ i, a b i * s i = 1 :=
        ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩
      simpa [MvPolynomial.eval₂_sum, ha f, sub_eq_zero] using h⟩, fun J hJ s hs => by
      obtain ⟨s', h, h'⟩ := exists_lift_solution (a y) hJ (s := s) (by simpa using hs ())
      exact ⟨s', h, fun _ => by simpa using h'⟩⟩

/-- **Pullback of crystals to the solutions of a linear equation** with coefficients without common
zero is fully faithful. -/
theorem full_and_faithful_unimodularSolutions [CharZero k] {A : ClassicalPrestack k} {n : ℕ}
    {a : ∀ y : A.obj, Fin n → A.p.obj y}
    (ha : ∀ {y z : A.obj} (m : y ⟶ z) (i : Fin n), (A.p.map m).hom (a y i) = a z i)
    (h : ∀ y, Ideal.span (Set.range (a y)) = ⊤) :
    (sheafPullback (deRhamMap (elementsProj A (unimodularSolutions a ha)))).Full ∧
      (sheafPullback (deRhamMap (elementsProj A (unimodularSolutions a ha)))).Faithful := by
  have hs (y : A.obj) (z z' : (unimodularSolutions a ha).obj y) (t : A.p.obj y) :
      ∑ i, a y i * ((1 - t) * z.1 i + t * z'.1 i) = 1 := by
    have e : ∑ i, a y i * ((1 - t) * z.1 i + t * z'.1 i) =
        (1 - t) * ∑ i, a y i * z.1 i + t * ∑ i, a y i * z'.1 i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, z.2, z'.2]
    ring
  refine full_and_faithful_pullbackCrystals_of_paths (hasSmoothElements_unimodularSolutions ha)
    (fun x hx p => ?_) (fun y z z' t => ⟨fun i => (1 - t) * z.1 i + t * z'.1 i, hs y z z' t⟩)
    (fun m z z' t => Subtype.ext (funext fun i => ?_))
    (fun y z z' => Subtype.ext (funext fun i => by simp))
    (fun y z z' => Subtype.ext (funext fun i => by simp))
  · obtain ⟨i, hi⟩ : ∃ i, a x i ∉ p.asIdeal := by
      by_contra! hc
      refine p.isPrime.ne_top (top_unique ((h x).ge.trans (Ideal.span_le.2 ?_)))
      rintro _ ⟨i, rfl⟩
      exact hc i
    obtain ⟨b, m, e, hm, hms, hp⟩ := exists_away x hi
    have hu : IsUnit (a b i) := by
      rw [← ha m i, hm]
      exact (IsLocalization.Away.algebraMap_isUnit (a x i)).map e.hom.hom
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    exact ⟨b, m, ⟨⟨Pi.single i u, by simp [Pi.single_apply, hu]⟩⟩, hms, hp⟩
  · change (A.p.map m).hom ((1 - t) * z.1 i + t * z'.1 i) = _
    rw [map_add, map_mul, map_mul, map_sub, map_one]
    rfl

end MainEquivalence

end
