import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.MainEquivalence.StackBundle
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Coordinates of vector bundles on open parts

As many linear forms on a vector bundle as its rank says are coordinates on an open part, where the
vector bundle has the dual frame.

## Main results

* `LanglandsStatement.StackBundle.exists_cutOut_surjective`: the part is open.
* `LanglandsStatement.StackBundle.exists_dualFrame`: the frame.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory.Kashiwara

noncomputable section

namespace LanglandsStatement.StackBundle

section Determinants

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a : ℕ} (ξ : M →ₗ[R] Fin a → R)

/-- The determinants of the values of linear forms on a module, from those on generators. -/
theorem span_det_eq {ι : Type*} [Finite ι] {w : ι → M} (hw : Submodule.span R (Set.range w) = ⊤) :
    Ideal.span (Set.range fun v : Fin a → M => Matrix.det fun i => ξ (v i)) =
      Ideal.span (Set.range fun j : Fin a → ι => Matrix.det fun i => ξ (w (j i))) := by
  have := Fintype.ofFinite ι
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.range_subset_iff.2 fun j =>
    ⟨fun i => w (j i), rfl⟩))
  rintro _ ⟨v, rfl⟩
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun R).1
    (hw.ge (Submodule.mem_top (x := v i)))
  have h : (fun i => ξ (v i)) = fun i => ∑ l, c i l • ξ (w l) := funext fun i => by
    rw [← hc, map_sum]
    simp
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ξ (v i)) ∈ _
  rw [h, MultilinearMap.map_sum]
  refine sum_mem fun j _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Linear forms are onto if their determinants generate the unit ideal. -/
theorem span_det_eq_top_iff :
    Ideal.span (Set.range fun v : Fin a → M => Matrix.det fun i => ξ (v i)) = ⊤ ↔
      Function.Surjective ξ := by
  refine ⟨fun h z => ?_, fun h => ?_⟩
  · suffices Ideal.span (Set.range fun v : Fin a → M => Matrix.det fun i => ξ (v i)) ≤
        (LinearMap.range ξ).comap (LinearMap.toSpanSingleton R _ z) by
      simpa using this (h.ge (Submodule.mem_top (x := 1)))
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    let A : Matrix (Fin a) (Fin a) R := fun i => ξ (v i)
    refine ⟨∑ i, Matrix.vecMul z A.adjugate i • v i, ?_⟩
    have h := Matrix.vecMul_vecMul z A.adjugate A
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.vecMul_eq_sum] at h
    simpa [A] using h
  · choose v hv using fun i => h (Pi.single i 1)
    refine (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨v, ?_⟩)
    refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans (Matrix.det_one (n := Fin a))
    rw [hv, Matrix.one_eq_pi_single]

end Determinants

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a : ℕ} (K : StackBundle X a)
  {ξ : ∀ x : X.obj, K.module x →ₗ[X.p.obj x] Fin a → X.p.obj x}
  (hξ : ∀ {x y : X.obj} (f : x ⟶ y) (v : K.module x), ξ y (K.map f v) = (X.p.map f).hom ∘ ξ x v)

/-- Maps of points keep the standard basis. -/
theorem comp_single {x y : X.obj} (f : x ⟶ y) (i : Fin a) :
    (X.p.map f).hom ∘ Pi.single i 1 = Pi.single i 1 := funext fun j =>
  (Pi.apply_single (fun _ => (X.p.map f).hom) (fun _ => map_zero _) i 1 j).trans
    (by rw [map_one])

include hξ

/-- Linear forms that are onto stay so under maps of points. -/
theorem surjective_of_hom {x y : X.obj} (f : x ⟶ y) (hx : Function.Surjective (ξ x)) :
    Function.Surjective (ξ y) := by
  choose v hv using fun i => hx (Pi.single i 1)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun _ _).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨K.map f (v i), by rw [hξ, hv, comp_single, Pi.basisFun_apply]⟩

/-- **Linear forms are coordinates on an open part.** -/
theorem exists_cutOut_surjective : ∃ S, CutOut X S {x | Function.Surjective (ξ x)} := by
  classical
  refine ⟨{x | Ideal.span (Set.range fun v : Fin a → K.module x => Matrix.det fun i => ξ x (v i)) =
    ⊥}, fun x _ => ?_⟩
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := X.p.obj x) (M := K.module x)
  refine ⟨Finset.univ.image fun j : Fin a → Fin n => Matrix.det fun i => ξ x (w (j i)),
    fun y f _ => ?_⟩
  have h := span_det_eq (ξ y) (K.span_range_map_comp f hw)
  have h' : (fun j : Fin a → Fin n => Matrix.det fun i => ξ y ((K.map f ∘ w) (j i))) =
      (X.p.map f).hom ∘ fun j : Fin a → Fin n => Matrix.det fun i => ξ x (w (j i)) := by
    funext j
    refine (congrArg Matrix.det (funext fun i => hξ f (w (j i)))).trans ?_
    exact ((X.p.map f).hom.map_det _).symm
  rw [h', Set.range_comp] at h
  constructor
  · rw [Set.mem_ofPred_eq, h, Ideal.span_eq_bot]
    simp
  · rw [Set.mem_ofPred_eq, ← span_det_eq_top_iff, h]
    simp

/-- **The dual frame** where the linear forms are coordinates. -/
theorem exists_dualFrame : ∃ v : ∀ x, Function.Surjective (ξ x) → K.frames.obj x,
    (∀ x hx i, ξ x ((v x hx).1 i) = Pi.single i 1) ∧
      ∀ {x y : X.obj} (f : x ⟶ y) hx hy, K.frames.map f (v x hx) = v y hy := by
  have hb (x) (hx : Function.Surjective (ξ x)) : Function.Bijective (ξ x) :=
    Module.bijective_of_surjective_of_rankAtStalk_eq hx fun m hm => by
      have := PrimeSpectrum.nontrivial ⟨m, hm.isPrime⟩
      rw [K.rankAtStalk_eq, Module.rankAtStalk_eq_finrank_of_free]
      simp
  let b (x) (hx : Function.Surjective (ξ x)) :=
    (Pi.basisFun _ _).map (LinearEquiv.ofBijective (ξ x) (hb x hx)).symm
  have hv (x hx i) : ξ x (b x hx i) = Pi.single i 1 := by simp [b]
  exact ⟨fun x hx => ⟨b x hx, (b x hx).span_eq⟩, hv, fun {x y} f hx hy => Subtype.ext (funext
    fun i => (hb y hy).1 ((hξ f _).trans (by rw [hv y hy, ← comp_single f, ← hv x hx])))⟩

end LanglandsStatement.StackBundle

end
