import Canon.MainEquivalence.GerbePullback
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Lines at the coproduct of a point with itself

Let `c` be the coproduct of a point over a field with itself.  The two maps from the point to `c`
agree on a line if the functions on `c` are families of polynomials and each component of `c`
contains an automorphism of the point that acts trivially on the line.

## Main result

* `MainEquivalence.map_eq_map_of_coproduct`: the two maps agree.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open SatakeTheory.MainEquivalence (lineStabiliser)

namespace MainEquivalence

/-- **The two maps to a self-coproduct agree on a line** if each component of the coproduct contains
an automorphism that acts trivially on the line. -/
theorem map_eq_map_of_coproduct {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}
    {x c : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x))) {m m' : x ⟶ c}
    (hc : ∀ {z : X.obj} (f g : x ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g) {Γ : Type u}
    [DecidableEq Γ] {r : ℕ} (φ : X.p.obj c ≃ₐ[k] (Γ → MvPolynomial (Fin r) k))
    {ρ : Γ → lineStabiliser L} (hρ : ∀ (γ : Γ) (i : c ⟶ x), m ≫ i = 𝟙 x → m' ≫ i = (ρ γ).1.1.app x →
      (X.p.map i).hom (φ.symm (Pi.single γ 1)) = 1) (l : L.module x) :
    L.map m l = L.map m' l := by
  have : IsLocalRing (X.p.obj x) := (RingEquiv.ofBijective _ hx).isLocalRing
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj x) (L.module x))
  let g := e.symm 1
  have hg (y) : y = e y • g := e.injective (by simp [g])
  have hs (n : x ⟶ c) :
      Function.Bijective (LinearMap.toSpanSingleton (X.p.obj c) _ (L.map n g)) := by
    refine Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
      (top_unique ((L.span_range_map n).ge.trans (Submodule.span_le.2 ?_))))
    rintro _ ⟨y, rfl⟩
    exact ⟨(X.p.map n).hom (e y), ((congrArg _ (hg y)).trans (L.map_smul n _ _)).symm⟩
  obtain ⟨u, hu : u • L.map m g = L.map m' g⟩ := (hs m).2 (L.map m' g)
  obtain ⟨v, hv : v • L.map m' g = L.map m g⟩ := (hs m').2 (L.map m g)
  have huv : v * u = 1 := (hs m).1 (by simp [mul_smul, hu, hv])
  have hφ : φ u = 1 := by
    funext γ
    obtain ⟨i, ⟨hi, hi'⟩, -⟩ := hc (𝟙 x) ((ρ γ).1.1.app x)
    have h₁ : (X.p.map i).hom u = 1 := by
      have h := congrArg (L.map i) hu
      rw [L.map_smul, ← L.map_comp, ← L.map_comp, hi, hi', L.map_id, (ρ γ).2] at h
      simpa [g] using congrArg e h
    obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1
      (((IsUnit.of_mul_eq_one_right v huv).map φ).map (Pi.evalMonoidHom _ γ))
    replace ha : φ u γ = MvPolynomial.C a := ha
    have h₂ : u * φ.symm (Pi.single γ 1) = a • φ.symm (Pi.single γ 1) := by
      rw [← map_smul, ← φ.symm_apply_apply u, ← map_mul]
      refine congrArg φ.symm (funext fun δ => ?_)
      obtain rfl | h := eq_or_ne δ γ
      · simp [ha, MvPolynomial.smul_eq_C_mul]
      · simp [h]
    have h₃ := congrArg (X.p.map i).hom h₂
    rw [map_mul, map_smul, hρ γ i hi hi', h₁, one_mul, ← Algebra.algebraMap_eq_smul_one] at h₃
    rw [ha, ← hx.1 ((map_one _).trans h₃), map_one]
    rfl
  rw [hg l, L.map_smul, L.map_smul, ← hu, (map_eq_one_iff φ φ.injective).1 hφ, one_smul]
  obtain ⟨a, ha⟩ := hx.2 (e l)
  rw [← ha, AlgHom.commutes, AlgHom.commutes]

end MainEquivalence
