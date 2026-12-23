/-
Standard étale algebras lift along surjections of the base.
-/
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Lifts of standard étale algebras

A standard étale algebra over a quotient of a ring is a quotient of a standard étale algebra over
the ring itself: lift the two polynomials.

## Main results

* `Algebra.IsStandardEtale.exists_lift`: **this lift.**
-/

open Polynomial

/-- A monic polynomial lifts along a surjection to a monic one. -/
theorem Polynomial.Monic.exists_map_eq {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A}
    (hπ : Function.Surjective π) {f : A[X]} (hf : f.Monic) :
    ∃ f' : A'[X], f'.map π = f ∧ f'.Monic := by
  cases subsingleton_or_nontrivial A
  · exact ⟨1, Subsingleton.elim _ _, monic_one⟩
  · obtain ⟨f', h, -, h'⟩ := lifts_and_degree_eq_and_monic
      ((mem_lifts _).2 (map_surjective π hπ f)) hf
    exact ⟨f', h, h'⟩

namespace Algebra.IsStandardEtale

/-- **A standard étale algebra lifts along a surjection of the base.** -/
theorem exists_lift {A' A B : Type*} [CommRing A'] [CommRing A] [CommRing B] [Algebra A B]
    [IsStandardEtale A B] (π : A' →+* A) (hπ : Function.Surjective π) :
    ∃ (Q : StandardEtalePair A') (g : Q.Ring →+* B), Function.Surjective g ∧
      g.comp (algebraMap A' Q.Ring) = (algebraMap A B).comp π ∧
      RingHom.ker g = (RingHom.ker π).map (algebraMap A' Q.Ring) := by
  obtain ⟨P⟩ := nonempty_standardEtalePresentation (R := A) (S := B)
  obtain ⟨p₁, p₂, n, hp⟩ := P.cond
  obtain ⟨f, hf, hfm⟩ := P.monic_f.exists_map_eq hπ
  obtain ⟨q₁, hq₁⟩ := map_surjective π hπ (p₁ * P.g)
  obtain ⟨q₂, hq₂⟩ := map_surjective π hπ (p₂ * P.g)
  let Q : StandardEtalePair A' :=
    { f := f
      monic_f := hfm
      g := derivative f * q₁ + f * q₂
      cond := ⟨q₁, q₂, 1, (pow_one _).symm⟩ }
  have hg : Q.g.map π = P.g ^ (n + 1) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hf, hq₁, hq₂,
      pow_succ, ← hp]
    ring
  let J := (RingHom.ker π).map (algebraMap A' Q.Ring)
  let ι : A →+* Q.Ring ⧸ J := RingHom.liftOfSurjective π hπ
    ⟨(Ideal.Quotient.mk J).comp (algebraMap A' Q.Ring),
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)⟩
  have hι (a : A') : ι (π a) = Ideal.Quotient.mk J (algebraMap A' Q.Ring a) :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  let _ : Algebra A' B := ((algebraMap A B).comp π).toAlgebra
  let _ : Algebra A (Q.Ring ⧸ J) := ι.toAlgebra
  have haev (p : A'[X]) : aeval P.x p = aeval P.x (p.map π) := (eval₂_map _ _ _).symm
  have hx : Q.HasMap P.x :=
    ⟨(haev _).trans ((congrArg _ hf).trans P.hasMap.1),
      ((haev _).trans ((congrArg _ hg).trans (map_pow _ _ _))) ▸ P.hasMap.2.pow _⟩
  have haev' (p : A'[X]) : aeval (Ideal.Quotient.mk J Q.X) (p.map π) =
      Ideal.Quotient.mk J (aeval Q.X p) := by
    rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
    exact congrArg (fun φ => eval₂ φ _ p) (RingHom.ext hι)
  have hX : P.HasMap (Ideal.Quotient.mk J Q.X) := by
    refine ⟨?_, ?_⟩
    · rw [← hf, haev', Q.hasMap_X.1, map_zero]
    · rw [← isUnit_pow_iff n.succ_ne_zero, ← map_pow, ← hg, haev']
      exact Q.hasMap_X.2.map _
  let g := Q.lift P.x hx
  let h : B →ₐ[A] Q.Ring ⧸ J := (P.lift _ hX).comp P.equivRing.toAlgHom
  have hhx : h P.x = Ideal.Quotient.mk J Q.X :=
    (congrArg _ P.equivRing_x).trans (P.lift_X _ hX)
  have hgh (y : Q.Ring) : h (g y) = Ideal.Quotient.mk J y := by
    let u : Q.Ring →ₐ[A'] Q.Ring ⧸ J :=
      { h.toRingHom.comp g.toRingHom with
        commutes' := fun a => (congrArg h (g.commutes a)).trans ((h.commutes _).trans (hι a)) }
    have hu : u = Ideal.Quotient.mkₐ A' J := Q.hom_ext ((congrArg h (Q.lift_X _ hx)).trans hhx)
    exact DFunLike.congr_fun hu y
  have hgJ (y : Q.Ring) (hy : y ∈ J) : g y = 0 :=
    (Ideal.map_le_iff_le_comap (K := RingHom.ker g)).2 (fun a ha => (g.commutes a).trans
      ((congrArg (algebraMap A B) (RingHom.mem_ker.1 ha)).trans (map_zero _))) hy
  let g' : Q.Ring ⧸ J →ₐ[A] B :=
    { Ideal.Quotient.lift J g.toRingHom hgJ with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := hπ a
        exact (congrArg (Ideal.Quotient.lift J g.toRingHom hgJ) (hι a)).trans (g.commutes a) }
  have hg' : g'.comp h = AlgHom.id A B :=
    P.hom_ext ((congrArg g' hhx).trans (Q.lift_X _ hx))
  refine ⟨Q, g, fun b => ?_, RingHom.ext g.commutes, le_antisymm (fun y hy => ?_) hgJ⟩
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (h b)
    exact ⟨y, (congrArg g' hy).trans (DFunLike.congr_fun hg' b)⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.1
      ((hgh y).symm.trans ((congrArg h (RingHom.mem_ker.1 hy)).trans (map_zero h)))

end Algebra.IsStandardEtale
