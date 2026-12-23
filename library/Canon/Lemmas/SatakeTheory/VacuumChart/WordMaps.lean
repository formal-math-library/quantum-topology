import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.SpecializedPolynomials
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedFamily

/-!
# Maps of families twisted by exponentials

Maps of torsors carry exponentials of vertical derivations to exponentials. So a family twisted by a
word of exponentials, with parameters as coefficients, restricts to the family twisted by a shorter
word where the other parameters vanish.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.mapTwist`: maps of twisted families.

## Main results

* `SatakeTheory.CoarseFunctor.map_paramWord_ofFn`
* `SatakeTheory.CoarseFunctor.exists_hom_origin`
* `SatakeTheory.CoarseFunctor.exists_hom_specialize`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {ψ : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- A map of families that commutes with automorphisms is a map of the twisted families. -/
def Hom.mapTwist (q : Hom ψ T T') {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P}
    {θ' : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A)) T'.P T'.P}
    (h : ∀ a, q.map (θ.toAlgHom a) = θ'.toAlgHom (q.map a)) : Hom ψ (T.twist θ) (T'.twist θ') :=
  { q with comm₁ := AlgHom.ext fun a ↦
      (h _).trans (congrArg θ'.toAlgHom (DFunLike.congr_fun q.comm₁ a)) }

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

section Torsor

variable {k H B B' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
  {P' : AffineTorsor k H B'}

/-- Words of exponentials of lists in a row. -/
theorem expWord_append_apply (L M : List (B × nilpotentDerivations P)) (a : P) :
    (expWord (L ++ M)).toAlgHom a = (expWord L).toAlgHom ((expWord M).toAlgHom a) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact congrArg (expHom (scale p.1 p.2)).toAlgHom ih

/-- Maps of torsors carry words of exponentials to words of exponentials. -/
theorem apply_expWord_map {J : Type*} (f : AffineTorsor.Hom ψ P P') {b : J → B} {b' : J → B'}
    {η : J → nilpotentDerivations P} {η' : J → nilpotentDerivations P'} (hb : ∀ i, ψ (b i) = b' i)
    (hη : ∀ i a, f.toAlgHom ((η i).1 a) = (η' i).1 (f.toAlgHom a)) (L : List J) (a : P) :
    f.toAlgHom ((expWord (L.map fun i ↦ (b i, η i))).toAlgHom a) =
      (expWord (L.map fun i ↦ (b' i, η' i))).toAlgHom (f.toAlgHom a) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    refine (apply_expHom f (η' := scale (b' i) (η' i)) (fun a ↦ ?_) _).trans
      (congrArg (expHom (scale (b' i) (η' i))).toAlgHom ih)
    show f.toAlgHom (algebraMap B P (b i) * (η i).1 a) =
      algebraMap B' P' (b' i) * (η' i).1 (f.toAlgHom a)
    rw [map_mul, f.map_algebraMap, hb, hη]

omit [CharZero k] in
/-- Maps of torsors commute with vertical derivations if they do so on the image of a map. -/
theorem apply_verticalDerivation {B₀ : Type u} [CommRing B₀] [Algebra k B₀] {χ : B₀ →ₐ[k] B}
    {P₀ : AffineTorsor k H B₀} (f : AffineTorsor.Hom χ P₀ P) (q : AffineTorsor.Hom ψ P P')
    {η : Module.End k P} (hη : η ∈ verticalDerivations P) {η' : Module.End k P'}
    (hη' : η' ∈ verticalDerivations P')
    (h : ∀ a, q.toAlgHom (η (f.toAlgHom a)) = η' (q.toAlgHom (f.toAlgHom a))) (a : P) :
    q.toAlgHom (η a) = η' (q.toAlgHom a) := by
  have h₁ := IsTorsorDerivation.postcomp (g' := q) (e := q) (fun _ ↦ rfl) hη
  have h₂ := IsTorsorDerivation.precomp (g := q) (e := q) (fun _ ↦ rfl) hη'
  rw [LinearMap.comp_zero] at h₁
  rw [LinearMap.zero_comp] at h₂
  exact LinearMap.congr_fun (h₁.ext_of_apply f h₂ h) a

end Torsor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {ψ : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- **Words along maps of families**: the last parameters vanish, the word of the others is carried
to a word. -/
theorem map_paramWord_ofFn (q : TwoChartTorsor.Hom ψ T T') {r s : ℕ} {x : Fin (r + s) → R}
    {η : Fin (r + s) → nilpotentDerivations T.P} {x' : Fin r → R'}
    {η' : Fin r → nilpotentDerivations T'.P} (hx : ∀ i, ψ (x (Fin.castAdd s i)) = x' i)
    (hx₀ : ∀ i, ψ (x (Fin.natAdd r i)) = 0)
    (hη : ∀ i a, q.map ((η (Fin.castAdd s i)).1 a) = (η' i).1 (q.map a)) (a : T.P) :
    q.map ((paramWord (List.ofFn fun i ↦ (x i, η i))).toAlgHom a) =
      (paramWord (List.ofFn fun i ↦ (x' i, η' i))).toAlgHom (q.map a) := by
  have h₀ := (map_paramWord (q := q) (L := List.ofFn fun i ↦ (x (.natAdd r i), η (.natAdd r i)))
    (fun p hp ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hx₀ i) (.zero T) a).1
  have h₁ (y : T.P) := apply_expWord_map q.homOverlap (b := fun i ↦ x (.castAdd s i) ⊗ₜ 1)
    (b' := fun i ↦ x' i ⊗ₜ 1) (η := fun i ↦ η (.castAdd s i)) (η' := η')
    (fun i ↦ by rw [Algebra.TensorProduct.map_tmul, hx, map_one]) hη (List.finRange r) y
  simp only [paramWord, List.ofFn_eq_map, List.map_map] at h₀ ⊢
  rw [← List.ofFn_eq_map, List.ofFn_add, expWord_append_apply]
  simp only [List.ofFn_eq_map]
  exact (h₁ _).trans (congrArg _ h₀)

/-- **The member at the origin** of a family twisted by a word: there the parameters vanish and the
word is the identity. -/
theorem exists_hom_origin {B : Type u} [CommRing B] [Algebra k B] {z : B →ₐ[k] k}
    {T : TwoChartTorsor H C B} {T₀ : TwoChartTorsor H C k} (p : TwoChartTorsor.Hom z T T₀) {r : ℕ}
    {E : TwoChartTorsor H C (MvPolynomial (Fin r) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin r) B)) T E)
    (η : Fin r → nilpotentDerivations E.P) :
    ∃ q : TwoChartTorsor.Hom (MvPolynomial.aevalTower z 0) E T₀, (∀ a, q.map (j.map a) = p.map a) ∧
      ∀ a, q.map ((paramWord (List.ofFn fun i ↦ (.X i, η i))).toAlgHom a) = q.map a := by
  obtain ⟨q, hq⟩ := j.exists_factor (χ := MvPolynomial.aevalTower z 0) (χ' := z)
    (AlgHom.ext fun b ↦ (MvPolynomial.aevalTower_C _ _ b).symm) p
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hq
  refine ⟨q, DFunLike.congr_fun hq.2.2, fun a ↦ (map_paramWord (fun y hy ↦ ?_) (.zero E) a).1⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact MvPolynomial.aevalTower_X _ _ i

/-- **Families twisted by words** are specialised to the first parameters. -/
theorem exists_hom_specialize {B : Type u} [CommRing B] [Algebra k B] {z : B →ₐ[k] k}
    {T : TwoChartTorsor H C B} {T₀ : TwoChartTorsor H C k} (p : TwoChartTorsor.Hom z T T₀) {r s : ℕ}
    {δ : Fin (r + s) → nilpotentDerivations T.P} {δ₀ : Fin r → nilpotentDerivations T₀.P}
    (hδ : ∀ i a, p.map ((δ (.castAdd s i)).1 a) = (δ₀ i).1 (p.map a))
    {E : TwoChartTorsor H C (MvPolynomial (Fin (r + s)) B)}
    (i : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin (r + s)) B)) T E)
    {ξ : Fin (r + s) → nilpotentDerivations E.P}
    (hξ : ∀ l a, (ξ l).1 (i.map a) = i.map ((δ l).1 a))
    {E₀ : TwoChartTorsor H C (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ E₀)
    {η : Fin r → nilpotentDerivations E₀.P} (hη : ∀ l a, (η l).1 (j.map a) = j.map ((δ₀ l).1 a)) :
    ∃ g : TwoChartTorsor.Hom (MvPolynomial.specialize z r s)
      (E.twist (paramWord (List.ofFn fun i ↦ (.X i, ξ i))))
      (E₀.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))),
        ∀ a, g.map (i.map a) = j.map (p.map a) := by
  obtain ⟨g, hg⟩ := i.exists_factor (χ := MvPolynomial.specialize z r s)
    (AlgHom.ext fun b ↦ (MvPolynomial.specialize_C z r s b).symm) (j.comp p)
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hg
  have hg (a) : g.map (i.map a) = j.map (p.map a) := DFunLike.congr_fun hg.2.2 a
  refine ⟨g.mapTwist (map_paramWord_ofFn g (by simp) (by simp) fun l ↦
    apply_verticalDerivation i.homOverlap g.homOverlap (ξ _).2.1 (η l).2.1 fun a ↦ ?_), hg⟩
  refine (congrArg g.map (hξ _ a)).trans ((hg _).trans ((congrArg j.map (hδ l a)).trans ?_))
  exact (hη l _).symm.trans (congrArg (η l).1 (hg a).symm)

end SatakeTheory.CoarseFunctor
