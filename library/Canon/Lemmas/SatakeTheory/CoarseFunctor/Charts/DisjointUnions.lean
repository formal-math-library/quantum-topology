import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ChartMaps
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces

/-!
# Crystals on the chart of a disjoint union

A map of points of a prestack in groupoids factors uniquely through a map that is surjective on
functions if it kills the kernel. If the functions on a point are the families of functions on
finitely many points under it, crystals on its chart are the families of crystals on their charts.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isEquivalence_pi'_chartMap`
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a b c : X.obj} {f : a ⟶ b}
  (hf : Function.Surjective (X.p.map f).hom)

include hf

/-- Maps of points that agree on functions and before a map that is surjective on functions are
equal. -/
theorem eq_of_comp_eq_of_surjective {g h : b ⟶ c} (e : f ≫ g = f ≫ h) : g = h := by
  have h' : X.p.map g = X.p.map h := by
    ext r
    obtain ⟨r, rfl⟩ := hf r
    have := congrArg X.p.map e
    rw [Functor.map_comp, Functor.map_comp] at this
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  exact (X.existsUnique_factor f (f ≫ h) (X.p.map h) (X.p.map_comp f h).symm).unique ⟨h', e⟩
    ⟨rfl, rfl⟩

/-- A map of points factors through a map surjective on functions whose kernel it kills. -/
theorem exists_comp_eq_of_surjective (g : a ⟶ c)
    (h : ∀ r, (X.p.map f).hom r = 0 → (X.p.map g).hom r = 0) : ∃ χ : b ⟶ c, f ≫ χ = g := by
  have h' : RingHom.ker (X.p.map f).hom.toRingHom ≤ RingHom.ker (X.p.map g).hom.toRingHom := h
  obtain ⟨χ, ⟨-, hχ⟩, -⟩ := X.existsUnique_factor f g
    (CommAlgCat.ofHom (AlgHom.liftOfSurjective (X.p.map f).hom hf (X.p.map g).hom h'))
    (CommAlgCat.hom_ext (AlgHom.ext fun r => AlgHom.liftOfSurjective_apply _ hf _ h' r))
  exact ⟨χ, hχ⟩

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {d : X.obj} {ι : Type}
  [Finite ι] {D : ι → X.obj} {p : ∀ i, d ⟶ D i}

/-- **Crystals on a finite disjoint union** are the families of crystals on the parts. -/
theorem isEquivalence_pi'_chartMap
    (hp : Function.Bijective fun (r : X.p.obj d) i => (X.p.map (p i)).hom r) :
    (Functor.pi' fun i => Prestack.sheafPullback (deRhamMap (chartMap (p i)))).IsEquivalence := by
  classical
  have hs (i : ι) : Function.Surjective (X.p.map (p i)).hom := fun y => by
    obtain ⟨r, hr⟩ := hp.2 (Pi.single i y)
    exact ⟨r, by simpa using congrFun hr i⟩
  choose ε hε using fun i => hp.2 (Pi.single i 1)
  have h1 (i : ι) {y : X.obj} (f : D i ⟶ y) : (X.p.map (p i ≫ f)).hom (ε i) = 1 := by
    have := congrFun (hε i) i
    beta_reduce at this
    rw [X.p.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, this, Pi.single_eq_same, map_one]
  have h0 {i j : ι} (h : i ≠ j) {y : X.obj} (f : D j ⟶ y) : (X.p.map (p j ≫ f)).hom (ε i) = 0 := by
    have := congrFun (hε i) j
    beta_reduce at this
    rw [X.p.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, this, Pi.single_eq_of_ne h.symm,
      map_zero]
  have := Fintype.ofFinite ι
  have hε' : CompleteOrthogonalIdempotents ε := by
    let f : X.p.obj d →+* ∀ i, X.p.obj (D i) := RingHom.pi fun i => (X.p.map (p i)).hom.toRingHom
    have h : f ∘ ε = fun i => Pi.single i 1 := funext hε
    exact (CompleteOrthogonalIdempotents.map_injective_iff f hp.1).1
      (h ▸ CompleteOrthogonalIdempotents.single _)
  refine SatakeTheory.Tori.isEquivalence_pi'_sheafPullback _ (fun i z z' _ _ => ⟨fun φ ψ h => ?_,
    fun φ => ?_⟩) (fun i j z z' _ hz h => ?_) fun a _ => ⟨_, _,
      (CompleteOrthogonalIdempotents.equiv (Fintype.equivFin ι).symm).2
        (hε'.map (X.p.map a.2).hom.toRingHom), fun l b φ _ h => ?_⟩
  · exact CategoryOfElements.ext _ _ _ (congrArg (fun s => s.1) h)
  · refine ⟨CategoryOfElements.homMk z z' φ.1 (eq_of_comp_eq_of_surjective (hs i) ?_), rfl⟩
    exact (Category.assoc _ _ _).symm.trans φ.2
  · obtain ⟨φ⟩ := h
    have h : p i ≫ z.2 ≫ φ.1 = p j ≫ z'.2 := (Category.assoc _ _ _).symm.trans φ.2
    by_contra hij
    have : Nontrivial (X.p.obj z'.1) := hz
    exact zero_ne_one (α := X.p.obj z'.1) ((h0 hij z'.2).symm.trans
      ((congrArg (fun f => (X.p.map f).hom (ε i)) h).symm.trans (h1 i (z.2 ≫ φ.1))))
  · let i := (Fintype.equivFin ι).symm l
    have h' : (X.p.map b.2).hom (ε i) = 1 :=
      (congrArg (fun f => (X.p.map f).hom (ε i)) φ.2).symm.trans
        ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (X.p.map_comp a.2 φ.1)) (ε i)).trans h)
    obtain ⟨χ, hχ⟩ := exists_comp_eq_of_surjective (hs i) b.2 fun r hr => by
      have hi : r * ε i = 0 := hp.1 (funext fun j => by
        have := congrFun (hε i) j
        beta_reduce at this ⊢
        rw [map_mul, this, map_zero]
        obtain rfl | hij := eq_or_ne j i
        · rw [hr, zero_mul]
        · rw [Pi.single_eq_of_ne hij, mul_zero])
      have := congrArg (X.p.map b.2).hom hi
      rwa [map_mul, h', mul_one, map_zero] at this
    exact ⟨i, ⟨b.1, χ⟩, ⟨CategoryOfElements.homMk _ _ (𝟙 b.1) ((Category.comp_id _).trans hχ)⟩⟩

end SatakeTheory.CoarseFunctor.Joint

end
