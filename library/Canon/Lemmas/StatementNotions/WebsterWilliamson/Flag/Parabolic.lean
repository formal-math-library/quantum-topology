import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Lines
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Quotient stacks modulo subgroups that preserve a line and a complement

Let the group of a quotient stack map onto the invertible matrices. The elements that preserve the
line of a basis vector and the span of the others form a subgroup. The space modulo this subgroup
has the same sheaves as the stack of the lines with a complement, since every vector that a linear
form maps to one is locally part of a basis of this kind.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.IsSplitting`: the quotient by the subgroup.
* `WebsterWilliamson.QuotientStack.VectorBundle.IsSplitting.toLines`: the map to the stack of the
  lines with a complement.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.IsSplitting.isLocalEquivalence_toLines`
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LinePair

variable {A : Type*} [CommRing A] (p : ι)

variable (A) in
/-- A basis vector and its coordinate. -/
def basis : LinePair ι A where
  vector := Pi.single p 1
  form := Pi.single p 1
  form_vector := by simp

variable {p}

/-- The matrices that preserve the line of a basis vector and its complement. -/
theorem smul_basis_eq_iff {g : GL ι A} {u : Aˣ} : (g, u) • basis A p = basis A p ↔
    (∀ q ≠ p, g.1 p q = 0 ∧ g.1 q p = 0) ∧ u * g.1 p p = 1 := by
  rw [smul_eq_iff, basis, mulVec_single_one, single_one_vecMul]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun q hq ↦ ⟨?_, ?_⟩, ?_⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨funext fun q ↦ ?_, funext fun q ↦ ?_⟩⟩
  · have : u * g.1 p q = 0 := congr($h₂ q).trans (Pi.single_eq_of_ne hq 1)
    exact u.mul_right_eq_zero.1 this
  · have : u * g.1 q p = 0 := congr($h₁ q).trans (Pi.single_eq_of_ne hq 1)
    exact u.mul_right_eq_zero.1 this
  · exact congr($h₁ p).trans (Pi.single_eq_same p 1)
  · change u * g.1 q p = (Pi.single p 1 : ι → A) q
    obtain rfl | hq := eq_or_ne q p
    · rw [h₂, Pi.single_eq_same]
    · rw [(h₁ q hq).2, mul_zero, Pi.single_eq_of_ne hq]
  · change u * g.1 p q = (Pi.single p 1 : ι → A) q
    obtain rfl | hq := eq_or_ne q p
    · rw [h₂, Pi.single_eq_same]
    · rw [(h₁ q hq).1, mul_zero, Pi.single_eq_of_ne hq]

/-- A pair comes from a basis, if its vector is part of a basis. -/
theorem exists_smul_basis_eq {q : LinePair ι A} {M : Matrix ι ι A} (hM : IsUnit M.det)
    (h : ∀ i, M i p = q.vector i) : ∃ g : GL ι A, (g, (1 : Aˣ)) • basis A p = q := by
  let c (j : ι) : A := if j = p then 0 else (q.form ᵥ* M) j
  let N : Matrix ι ι A := .of fun i j ↦ M i j - c j * M i p
  have hN : N.det = M.det := by
    rw [← det_transpose, ← det_transpose M]
    exact det_eq_of_forall_row_eq_smul_add_const (fun j ↦ - c j) p (by simp [c]) fun i j ↦ by
      simp [N, sub_eq_add_neg]
  refine ⟨GeneralLinearGroup.mk'' N (hN ▸ hM), smul_eq_iff.2 ⟨?_, ?_⟩⟩
  · refine (one_smul _ _).trans ((mulVec_single_one N p).trans (funext fun i ↦ ?_))
    simp [N, c, ← h]
  · refine (one_smul _ _).trans (funext fun j ↦ ?_)
    have hq : (q.form ᵥ* N) j = (q.form ᵥ* M) j - c j := by
      have : (q.form ᵥ* N) j = (q.form ᵥ* M) j - c j * (q.form ⬝ᵥ q.vector) := by
        simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change q.form i * (M i j - c j * M i p) = _
          rw [h]
          ring
      rw [this, q.form_vector, mul_one]
    refine hq.trans (?_ : _ = (Pi.single p 1 : ι → A) j)
    obtain rfl | hj := eq_or_ne j p
    · rw [Pi.single_eq_same, ← q.form_vector, ← funext h]
      exact (congrArg (_ - ·) (if_pos rfl)).trans (sub_zero _)
    · rw [Pi.single_eq_of_ne hj]
      exact (congrArg (_ - ·) (if_neg hj)).trans (sub_self _)

/-- If a pair comes from a basis modulo an ideal with square zero, then it comes from a basis. -/
theorem exists_smul_basis_eq_of_map {I : Ideal A} (hI : I ^ 2 = ⊥) {q : LinePair ι A}
    {g : GL ι (A ⧸ I)} {u : (A ⧸ I)ˣ} (h : (g, u) • basis _ p = q.map (Ideal.Quotient.mk I)) :
    ∃ g : GL ι A, (g, (1 : Aˣ)) • basis A p = q := by
  let π := Ideal.Quotient.mk I
  choose M hM using fun i j ↦ Ideal.Quotient.mk_surjective (g.1 i j)
  refine exists_smul_basis_eq (M := (Matrix.of M).updateCol p q.vector) ?_ fun i ↦ by simp
  rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, RingHom.map_det]
  have h₁ : u.1 • g.1.col p = π ∘ q.vector := by
    rw [← mulVec_single_one]
    exact congr(($h).vector)
  have h₂ : π.mapMatrix ((Matrix.of M).updateCol p q.vector) =
      g.1.updateCol p (u.1 • g.1.col p) := by
    rw [h₁]
    exact (map_updateCol ..).trans (congrArg (updateCol · p _) (Matrix.ext hM))
  rw [h₂, det_updateCol_smul]
  exact u.isUnit.mul ((congrArg (IsUnit ∘ det) (updateCol_eq_self g.1 p)).mpr
    ((isUnit_iff_isUnit_det _).1 g.isUnit))

/-- If a coordinate of the vector is invertible, then a pair comes from a basis. -/
theorem exists_smul_basis_eq_of_isUnit {q : LinePair ι A} {i : ι} (hi : IsUnit (q.vector i)) :
    ∃ g : GL ι A, (g, (1 : Aˣ)) • basis A p = q := by
  let σ := Equiv.swap p i
  refine exists_smul_basis_eq
    (M := ((1 : Matrix ι ι A).updateCol p (q.vector ∘ σ)).submatrix σ id) ?_ fun r ↦ ?_
  · rw [det_permute, ← cramer_apply, cramer_one]
    refine .mul ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom A)) ?_
    simpa [σ] using hi
  · simp [σ]

theorem map_basis {B : Type*} [CommRing B] (f : A →+* B) (p : ι) :
    (basis A p).map f = basis B p := by
  have h : f ∘ Pi.single p 1 = Pi.single p 1 := funext fun q ↦
    (Pi.apply_single (fun _ ↦ f) (fun _ ↦ map_zero f) p 1 q).trans (by rw [map_one])
  exact LinePair.ext h h

omit [DecidableEq ι] in
theorem exists_vector_notMem (q : LinePair ι A) (𝔭 : PrimeSpectrum A) :
    ∃ i, q.vector i ∉ 𝔭.asIdeal := by
  by_contra! h
  exact 𝔭.2.ne_top ((Ideal.eq_top_iff_one _).2 (q.form_vector ▸ Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (h i)))

end LinePair

namespace QuotientStack.VectorBundle

variable {k : Type} [CommRing k] {S S' : QuotientStack k}

/-- The map `φ` does not change the space, and it restricts the group to the elements that preserve
the line of the basis vector `p` and the span of the other basis vectors. The character `χ` gives
their values on the line. -/
structure IsSplitting (V : VectorBundle S ι) (p : ι) (φ : Map S' S) (χ : Character S') : Prop where
  bijective_onPoints {A : Type} [CommRing A] [Algebra k A] :
    Function.Bijective (φ.onPoints (A := A))
  injective_onGroup {A : Type} [CommRing A] [Algebra k A] : Function.Injective (φ.onGroup A)
  mem_range_iff {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) :
    g ∈ Set.range (φ.onGroup A) ↔ ∀ q ≠ p, (V.value A g).1 p q = 0 ∧ (V.value A g).1 q p = 0
  value_eq {A : Type} [CommRing A] [Algebra k A] (g : S'.Group A) :
    (χ.value A g).1 = (V.value A (φ.onGroup A g)).1 p p

namespace IsSplitting

variable {V : VectorBundle S ι} {p : ι} {φ : Map S' S} {χ : Character S'} (h : V.IsSplitting p φ χ)
include h

theorem smul_basis {A : Type} [CommRing A] [Algebra k A] (g : S'.Group A) :
    (V.value A (φ.onGroup A g), (χ.value A g)⁻¹) • LinePair.basis A p = LinePair.basis A p :=
  LinePair.smul_basis_eq_iff.2 ⟨(h.mem_range_iff _).1 ⟨g, rfl⟩, by rw [← h.value_eq, Units.inv_mul]⟩

/-- The line of the basis vector `p`, with the span of the others as its complement. -/
def toLines : Map S' V.lines where
  onGroup A _ _ := ((φ.onGroup A).prod (χ.value A)⁻¹ : S'.Group A →* S.Group A × Aˣ)
  onPoints {A} _ _ x := (φ.onPoints x, LinePair.basis A p)
  onGroup_mapGroup f g := Prod.ext (φ.onGroup_mapGroup f g)
    ((congrArg _ (χ.map_value f g).symm).trans (map_inv _ _).symm)
  onPoints_mapPoint f x :=
    Prod.ext (φ.onPoints_mapPoint f x) (LinePair.map_basis f.toRingHom p).symm
  onPoints_smul g x := Prod.ext (φ.onPoints_smul g x) (h.smul_basis g).symm

/-- Lines with a complement come locally from a basis, if the group maps onto the invertible
matrices. -/
theorem isLocalEquivalence_toLines
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Surjective (V.value A)) :
    h.toLines.IsLocalEquivalence where
  existsUnique {A} _ _ x y g hxy := by
    obtain ⟨g, u⟩ : S.Group A × Aˣ := g
    obtain ⟨hg, hu⟩ := LinePair.smul_basis_eq_iff.1 congr(($hxy).2)
    obtain ⟨g, rfl⟩ := (h.mem_range_iff g).2 hg
    have hu : u * χ.value A g = 1 :=
      Units.ext (by rw [Units.val_mul, h.value_eq, hu, Units.val_one])
    exact ⟨g, ⟨h.bijective_onPoints.1 ((φ.onPoints_smul g x).trans congr(($hxy).1)),
      Prod.ext rfl (eq_inv_of_mul_eq_one_left hu).symm⟩,
        fun g' hg' ↦ h.injective_onGroup (congrArg Prod.fst hg'.2)⟩
  exists_lift {A} _ _ I hI y x g hxy := by
    obtain ⟨y, q⟩ : S.Points A × LinePair ι A := y
    obtain ⟨g, u⟩ : S.Group (A ⧸ I) × (A ⧸ I)ˣ := g
    obtain ⟨M, hM⟩ := LinePair.exists_smul_basis_eq_of_map hI congr(($hxy).2)
    obtain ⟨m, rfl⟩ := hV A M
    obtain ⟨x', hx'⟩ := h.bijective_onPoints.2 (m⁻¹ • y)
    exact ⟨x', (m, 1), Prod.ext ((congrArg (m • ·) hx').trans (smul_inv_smul m y)) hM⟩
  exists_etale {A} _ _ y 𝔭 := by
    obtain ⟨y, q⟩ : S.Points A × LinePair ι A := y
    obtain ⟨i, hi⟩ := q.exists_vector_notMem 𝔭
    let B := Localization.Away (q.vector i)
    let y' : S.Points B := mapPoint (IsScalarTower.toAlgHom k A B) y
    obtain ⟨M, hM⟩ := LinePair.exists_smul_basis_eq_of_isUnit (p := p)
      (q := q.map (algebraMap A B)) (IsLocalization.Away.algebraMap_isUnit (q.vector i))
    obtain ⟨m, rfl⟩ := hV B M
    obtain ⟨x', hx'⟩ := h.bijective_onPoints.2 (m⁻¹ • y')
    refine ⟨B, _, inferInstance, inferInstance, inferInstance, x', (m, 1),
      .of_isLocalizationAway (q.vector i), ?_,
      Prod.ext ((congrArg (m • ·) hx').trans (smul_inv_smul m y')) hM⟩
    rw [PrimeSpectrum.localization_away_comap_range B (q.vector i)]
    exact hi

end IsSplitting

end QuotientStack.VectorBundle

end WebsterWilliamson
