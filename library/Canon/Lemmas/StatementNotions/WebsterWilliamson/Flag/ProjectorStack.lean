import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Lines
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Projectors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Projectors of rank one in vector bundles on quotient stacks

The projectors of rank one of a vector bundle form an affine scheme over every chart. Every
projector of rank one comes locally from a vector and a linear form. So the stack of the lines with
a complement has the same sheaves as the stack of the projectors.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.projectors`: the stack of the projectors.
* `WebsterWilliamson.QuotientStack.VectorBundle.toProjectors`: the projector to a line.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.isLocalEquivalence_toProjectors`
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {ι : Type} [Fintype ι]

namespace LinePair

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The projector to the line of a vector. -/
@[simps]
def projector (p : LinePair ι A) : LineProjector ι A where
  matrix := vecMulVec p.vector p.form
  minor_eq i j l m := by
    simp only [vecMulVec_apply]
    ring
  trace_eq := by rw [trace_vecMulVec, dotProduct_comm, p.form_vector]

theorem projector_map (f : A →+* B) (p : LinePair ι A) : (p.map f).projector = p.projector.map f :=
  LineProjector.ext (Matrix.ext fun _ _ ↦ (map_mul f _ _).symm)

variable [DecidableEq ι]

theorem projector_smul (g : GL ι A × Aˣ) (p : LinePair ι A) :
    (g • p).projector = g.1 • p.projector := by
  refine LineProjector.ext ?_
  rw [projector_matrix, vector_smul, form_smul, LineProjector.matrix_smul, projector_matrix,
    mul_vecMulVec, vecMulVec_mul, smul_vecMulVec, vecMulVec_smul, smul_inv_smul]

/-- Pairs with the same projector differ by a unique scalar. -/
theorem existsUnique_smul_eq {g : GL ι A} {p q : LinePair ι A} (h : g • p.projector = q.projector) :
    ∃! u : Aˣ, (g, u) • p = q := by
  let v := g.1 *ᵥ p.vector
  let f := p.form ᵥ* g⁻¹.1
  have hv : ((g, (1 : Aˣ)) • p).vector = v := one_smul _ _
  have hf : ((g, (1 : Aˣ)) • p).form = f := (congrArg (· • f) inv_one).trans (one_smul _ _)
  have hfv : f ⬝ᵥ v = 1 := by rw [← hv, ← hf, form_vector]
  have hr (i j : ι) : v i * f j = q.vector i * q.form j := by
    rw [← hv, ← hf]
    exact congr(($((projector_smul (g, 1) p).trans h)).matrix i j)
  have h₁ : (f ⬝ᵥ q.vector) • v = q.vector := funext fun i ↦ by
    have : (f ⬝ᵥ q.vector) * v i = q.vector i * (q.form ⬝ᵥ q.vector) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination q.vector j * hr i j
    exact this.trans (by rw [q.form_vector, mul_one])
  have h₂ : (q.form ⬝ᵥ v) • f = q.form := funext fun j ↦ by
    have : (q.form ⬝ᵥ v) * f j = (q.form ⬝ᵥ q.vector) * q.form j := by
      simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination q.form i * hr i j
    exact this.trans (by rw [q.form_vector, one_mul])
  have h₃ : (f ⬝ᵥ q.vector) * (q.form ⬝ᵥ v) = 1 := by
    rw [← smul_eq_mul, ← dotProduct_smul, h₁, q.form_vector]
  refine ⟨⟨f ⬝ᵥ q.vector, q.form ⬝ᵥ v, h₃, (mul_comm _ _).trans h₃⟩, LinePair.ext h₁ h₂, ?_⟩
  rintro u rfl
  refine Units.ext ?_
  change u.1 = f ⬝ᵥ (u • v)
  rw [dotProduct_smul, hfv]
  exact (mul_one _).symm

end LinePair

namespace LineProjector

variable {A : Type*} [CommRing A] (P : LineProjector ι A)

/-- If the value of a linear form at the image of a vector is invertible, then they give a pair for
the projector. -/
theorem exists_projector_eq {v f : ι → A} (h : IsUnit (f ⬝ᵥ P.matrix *ᵥ v)) :
    ∃ p : LinePair ι A, p.projector = P := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨P.matrix *ᵥ v, t⁻¹ • (f ᵥ* P.matrix), ?_⟩, LineProjector.ext (Matrix.ext fun i j ↦ ?_)⟩
  · rw [smul_dotProduct, dotProduct_mulVec, vecMul_vecMul, P.matrix_mul_self, ← dotProduct_mulVec,
      ← ht]
    exact t.inv_mul
  · have h : (P.matrix *ᵥ v) i * (f ᵥ* P.matrix) j = P.matrix i j * t := by
      rw [ht]
      simp only [mulVec, vecMul, dotProduct]
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        linear_combination v c * f a * P.minor_eq i c a j
    change (P.matrix *ᵥ v) i * (t⁻¹.1 * (f ᵥ* P.matrix) j) = _
    rw [mul_left_comm, h, mul_left_comm, t.inv_mul, mul_one]

theorem exists_projector_eq_of_map {I : Ideal A} (hI : I ^ 2 = ⊥) {p : LinePair ι (A ⧸ I)}
    (h : p.projector = P.map (Ideal.Quotient.mk I)) : ∃ q : LinePair ι A, q.projector = P := by
  let π := Ideal.Quotient.mk I
  obtain ⟨v, hv : π ∘ v = p.vector⟩ := Ideal.Quotient.mk_surjective.comp_left p.vector
  obtain ⟨f, hf : π ∘ f = p.form⟩ := Ideal.Quotient.mk_surjective.comp_left p.form
  refine P.exists_projector_eq (v := v) (f := f) ?_
  rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, RingHom.map_dotProduct]
  have hP : P.matrix.map π = vecMulVec p.vector p.form := congr(($h).matrix).symm
  have h₁ : π ∘ (P.matrix *ᵥ v) = p.vector := funext fun i ↦ by
    rw [Function.comp_apply, RingHom.map_mulVec, hP, vecMulVec_mulVec, hv, p.form_vector,
      MulOpposite.op_one, one_smul]
  rw [h₁, hf, p.form_vector]
  exact isUnit_one

theorem exists_diagonal_notMem (𝔭 : PrimeSpectrum A) : ∃ i, P.matrix i i ∉ 𝔭.asIdeal := by
  by_contra! h
  exact 𝔭.2.ne_top ((Ideal.eq_top_iff_one _).2 (P.trace_eq ▸ Ideal.sum_mem _ fun i _ ↦ h i))

end LineProjector

namespace QuotientStack.VectorBundle

variable {k : Type} [CommRing k] {S : QuotientStack k} [DecidableEq ι] (V : VectorBundle S ι)

/-- The stack of the projectors of rank one of a vector bundle. -/
def projectors : QuotientStack k :=
  QuotientStack.mk S.group
    { obj A := S.space.obj A × LineProjector ι A
      map f := ↾Prod.map (S.space.map f) (LineProjector.map f.hom.toRingHom) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul g x := (g • x.1, V.value A g • x.2)
        one_smul x := Prod.ext (one_smul _ _)
          ((congrArg (· • x.2) (map_one (V.value A))).trans (one_smul _ _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _)
          ((congrArg (· • x.2) (map_mul (V.value A) g h)).trans (mul_smul _ _ _)) })
    (fun f g x ↦ Prod.ext (S.space_map_smul f g x.1)
      ((LineProjector.map_smul f.hom.toRingHom _ x.2).trans
        (congrArg (· • _) (V.map_value f.hom g))))

/-- The projector to a line. -/
def toProjectors : Map V.lines V.projectors where
  onGroup A _ _ := MonoidHom.fst (S.Group A) Aˣ
  onPoints x := (x.1, x.2.projector)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := Prod.ext rfl (LinePair.projector_map f.toRingHom x.2)
  onPoints_smul {A} _ _ g x := Prod.ext rfl (LinePair.projector_smul (V.value A g.1, g.2) x.2)

/-- A projector of rank one comes locally from a line with a complement. -/
theorem isLocalEquivalence_toProjectors : V.toProjectors.IsLocalEquivalence where
  existsUnique {A} _ _ x y h hxy := by
    obtain ⟨x, p⟩ : S.Points A × LinePair ι A := x
    obtain ⟨y, q⟩ : S.Points A × LinePair ι A := y
    let h : S.Group A := h
    have h₁ : h • x = y := congr($hxy.1)
    have h₂ : V.value A h • p.projector = q.projector := congr($hxy.2)
    obtain ⟨u, hu, hu'⟩ := LinePair.existsUnique_smul_eq h₂
    refine ⟨(h, u), ⟨Prod.ext h₁ hu, rfl⟩, ?_⟩
    rintro ⟨g, u'⟩ ⟨hg, rfl : g = h⟩
    exact Prod.ext rfl (hu' u' congr($hg.2))
  exists_lift {A} _ _ I hI y x h hxy := by
    obtain ⟨x, p⟩ : S.Points (A ⧸ I) × LinePair ι (A ⧸ I) := x
    obtain ⟨y, P⟩ : S.Points A × LineProjector ι A := y
    let h : S.Group (A ⧸ I) := h
    have h₂ : V.value _ h • p.projector = P.map (Ideal.Quotient.mk I) := congr($hxy.2)
    obtain ⟨q, rfl⟩ := P.exists_projector_eq_of_map hI
      ((LinePair.projector_smul (V.value _ h, 1) p).trans h₂)
    exact ⟨(y, q), 1, one_smul _ _⟩
  exists_etale {A} _ _ y 𝔭 := by
    obtain ⟨y, P⟩ : S.Points A × LineProjector ι A := y
    obtain ⟨i, hi⟩ := P.exists_diagonal_notMem 𝔭
    let B := Localization.Away (P.matrix i i)
    obtain ⟨q, hq⟩ := (P.map (algebraMap A B)).exists_projector_eq (v := Pi.single i 1)
      (f := Pi.single i 1) (by
        rw [mulVec_single_one, single_one_dotProduct]
        exact IsLocalization.Away.algebraMap_isUnit (P.matrix i i))
    refine ⟨B, _, inferInstance, inferInstance, inferInstance,
      (mapPoint (IsScalarTower.toAlgHom k A B) y, q), 1, .of_isLocalizationAway (P.matrix i i), ?_,
      (one_smul _ _).trans (Prod.ext rfl hq)⟩
    rw [PrimeSpectrum.localization_away_comap_range B (P.matrix i i)]
    exact hi

/-- The projection of the stack of the projectors. -/
def ofProjectors : Map V.projectors S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The fibre over a point is the variety of the projectors of rank one. -/
theorem isUniversal_ofProjectors {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) :
    V.ofProjectors.IsUniversal y ((mapPoint (IsScalarTower.toAlgHom k A _) y,
      LineProjector.universal ι A) : S.Points (LineProjector.UniversalRing ι A) × _) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨x', p⟩ : S.Points C × LineProjector ι C := x'
    let h' : S.Group C := h'
    have hx' : h' • x' = mapPoint f y := hx'
    let : Algebra A C := f.toRingHom.toAlgebra
    have : IsScalarTower k A C := .of_algHom f
    let q : LineProjector ι C := V.value C h' • p
    let l : LineProjector.UniversalRing ι A →ₐ[k] C := (q.lift A).restrictScalars k
    have hl : l.comp (IsScalarTower.toAlgHom k A _) = f := AlgHom.ext (q.lift A).commutes
    refine ⟨(l, h'), ⟨hl, Prod.ext ?_ q.map_lift_universal.symm, ?_⟩, ?_⟩
    · exact hx'.trans ((congrArg (mapPoint · y) hl.symm).trans (mapPoint_comp _ _ _))
    · exact (congrArg (· * h') (map_one _)).trans (one_mul _)
    · rintro ⟨σ, g⟩ ⟨h₁, h₂, h₃⟩
      obtain rfl : g = h' := ((congrArg (· * g) (map_one _)).trans (one_mul _)).symm.trans h₃
      let τ : LineProjector.UniversalRing ι A →ₐ[A] C := ⟨σ.toRingHom, fun a ↦ congr($h₁ a)⟩
      have hτ : τ = q.lift A :=
        LineProjector.hom_ext (congr($h₂.2).symm.trans q.map_lift_universal.symm)
      exact Prod.ext (AlgHom.ext fun b ↦ congr($hτ b)) rfl

theorem isSmooth_ofProjectors : V.ofProjectors.IsSmooth :=
  Map.IsSmooth.of_isUniversal fun A _ _ y ↦ ⟨LineProjector.UniversalRing ι A, _, _, _,
    inferInstance, _, _, LineProjector.formallySmooth_universalRing ι A,
      V.isUniversal_ofProjectors y⟩

theorem isSmooth_projection : V.projection.IsSmooth :=
  V.isSmooth_ofProjectors.comp V.isLocalEquivalence_toProjectors.isSmooth

end QuotientStack.VectorBundle

end WebsterWilliamson
