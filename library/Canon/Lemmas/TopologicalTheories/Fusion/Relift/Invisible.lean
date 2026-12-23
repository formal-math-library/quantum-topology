/-
The composite of a relift with its transpose is fixed at invisible points.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreEquivariant
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Weights
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Averaging

/-!
# Relifts at invisible points

A central 1-morphism between images whose cell at an invisible point scales each basis vector by
the ratio of the weights of its two summands has all 2-morphisms to images fixed by conjugation at
that point.  The composite of an equivariant datum with its transpose is one, when the degree does
not move the basis and the scalars times the weights are constant.

## Main results

* `FarTopology.Fusion.Relift.conj_eq_of_cellMat_weight`: the criterion.
* `FarTopology.Fusion.Relift.conj_comp_transpose_eq`: the composite.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Relift

open HigherFusion HigherFusion.GradedTwoVect FarTopology.Fusion.TwistedCentre Detection

section Cells

variable {k : Type z} [Field k] {G : Type} [Group G] {a a' : GradedTwoVect k G} {x : G}
  {l : (tensorAssociator k G).tensorObj a (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a}
  {l' : (tensorAssociator k G).tensorObj a' (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a'}
  (hl : Fixes x l) (hl' : Fixes x l')

/-- A 2-morphism commuting with two diagonal matrices of cells commutes with the cells. -/
theorem legsComm_of_cellMat {f g : a ⟶ a'}
    {γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f}
    {δ : (tensorAssociator k G).tensorHom g (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) g}
    {v : f.basis → k} {w : g.basis → k}
    (hv : ∀ b c, cellMat hl hl' γ b c = if b = c then v b else 0)
    (hw : ∀ b c, cellMat hl hl' δ b c = if b = c then w b else 0)
    {θ : f ⟶ g} (hθ : ∀ b c, θ.mat b c * w c = v b * θ.mat b c) :
    LegsComm γ δ (tensor₂ θ (𝟙 (𝟙 (point x)))) (tensor₂ (𝟙 (𝟙 (point x))) θ) := by
  refine hom₂_ext fun p q => ?_
  obtain ⟨b, rfl⟩ := (srcEquiv hl' f).symm.surjective p
  obtain ⟨c, rfl⟩ := (tgtEquiv hl g).symm.surjective q
  simp only [comp_mat]
  calc _ = ∑ r, θ.mat b r * cellMat hl hl' δ r c := by
        refine (Fintype.sum_equiv (srcEquiv hl' g).symm _ _ fun r => ?_).symm
        rw [mat_srcEquiv]
        rfl
    _ = ∑ r, cellMat hl hl' γ b r * θ.mat r c := by
        simp only [hv, hw, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact hθ b c
    _ = _ := by
        refine (Fintype.sum_equiv (tgtEquiv hl f) _ _ fun r => ?_).symm
        obtain ⟨r', rfl⟩ := (tgtEquiv hl f).symm.surjective r
        rw [Equiv.apply_symm_apply, mat_tgtEquiv]
        rfl

variable {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω}
  {h : TwoHalfBraiding (monoidal ω hω) a} {h' : TwoHalfBraiding (monoidal ω hω) a'}
  (hp : ∀ i, perm h x i = i) (hp' : ∀ i, perm h' x i = i)

/-- The cell of an equivariant datum at a degree that does not move its basis is diagonal. -/
theorem cellMat_toHom {f : a ⟶ a'} (E : Equivariant h h' f) (hact : ∀ b, E.act x b = b)
    (b c : f.basis) :
    cellMat (fixes_appHom hp) (fixes_appHom hp') (E.cell (point x)) b c =
      if b = c then (E.scalar x b : k) else 0 := by
  change ite _ _ _ = _
  refine ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl
  · constructor
    · intro e
      have e' := congrArg (tgtEquiv (fixes_appHom hp) f) e
      rw [Equiv.apply_symm_apply] at e'
      exact ((hact b).symm.trans e' : b = c)
    · rintro rfl
      refine (tgtEquiv (fixes_appHom hp) f).injective ?_
      rw [Equiv.apply_symm_apply]
      exact hact b
  · change (E.cellScalar (point x) b () : k) = _
    rw [E.cellScalar_val]
    simp [summandScalar_point]
    rfl

end Cells

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

include hdom hcov in
/-- **Cells scaling by ratios of weights make all 2-morphisms to images fixed.** -/
theorem conj_eq_of_cellMat_weight {b b' : Z}
    (t : TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b')) {v : t.hom.basis → k}
    (hv : ∀ c d, cellMat (fixes_appHom (hx.perm_eq b)) (fixes_appHom (hx.perm_eq b'))
      (t.cell (point x)) c d = if c = d then v c else 0)
    (hvw : ∀ c, weight hx hdom hcov b (t.hom.src c) * v c =
      weight hx hdom hcov b' (t.hom.tgt c))
    {f : b ⟶ b'} (e : t.hom ⟶ ((K.lift b b').obj f).hom) :
    PointConjugation.conj t ((K.lift b b').obj f) x e = e := by
  refine PointConjugation.unique (PointConjugation.related_conj x e) ?_
  refine legsComm_of_cellMat (fixes_appHom (hx.perm_eq b)) (fixes_appHom (hx.perm_eq b'))
    (w := cellScalar hx f) hv (cellMat_image hx f)
    fun c d => ?_
  by_cases h0 : e.mat c d = 0
  · rw [h0, zero_mul, mul_zero]
  obtain ⟨hs, ht⟩ := e.ends h0
  rw [mul_comm (v c)]
  refine congrArg (e.mat c d * ·) (mul_left_cancel₀ (weight_ne_zero hx hdom hcov b (t.hom.src c))
    ((Eq.trans ?_ (hvw c).symm)))
  rw [hs, ht]
  exact cellScalar_mul_weight hx hdom hcov f d

include hdom hcov in
/-- **The composite of a relift with its transpose is fixed at an invisible point.** -/
theorem conj_comp_transpose_eq {b : Z} {a' : GradedTwoVect k G}
    {h' : TwoHalfBraiding (monoidal ω hω) a'} (hp' : ∀ j, perm h' x j = j)
    {l : K.obj b ⟶ a'} (E : Equivariant (K.halfBraiding b) h' l) (hact : ∀ c, E.act x c = c)
    {κ : k} (hκ : ∀ c, (E.scalar x c : k) * weight hx hdom hcov b (l.src c) = κ) {f : b ⟶ b}
    (e : (HalfBraided.compHom (X := ⟨K.obj b, K.halfBraiding b⟩) (Y := ⟨a', h'⟩)
      (W := ⟨K.obj b, K.halfBraiding b⟩) E.toHom E.transpose.toHom).hom ⟶
        ((K.lift b b).obj f).hom) :
    PointConjugation.conj (HalfBraided.compHom (X := ⟨K.obj b, K.halfBraiding b⟩) (Y := ⟨a', h'⟩)
      (W := ⟨K.obj b, K.halfBraiding b⟩) E.toHom E.transpose.toHom) ((K.lift b b).obj f) x e =
      e := by
  refine conj_eq_of_cellMat_weight hx hdom hcov _
    (v := fun p : (l ≫ GradedTwoVect.transpose l).basis =>
      (E.scalar x p.fst : k) * (E.transpose.scalar x p.snd : k))
    (fun p q => cellMat_compCell (fixes_appHom (hx.perm_eq b)) (fixes_appHom hp')
      (fixes_appHom (hx.perm_eq b)) E.cell E.transpose.cell
      (cellMat_toHom (hx.perm_eq b) hp' E hact)
      (cellMat_toHom hp' (hx.perm_eq b) E.transpose hact) p q)
    (fun p => ?_) e
  suffices key : ∀ c c' : l.basis, weight hx hdom hcov b (l.src c) *
      ((E.scalar x c : k) * (((E.scalar x c')⁻¹ : kˣ) : k)) = weight hx hdom hcov b (l.src c') from
    key p.fst p.snd
  intro c c'
  rw [← mul_assoc, mul_comm (weight hx hdom hcov b _), hκ, ← hκ c', mul_comm,
    Units.inv_mul_cancel_left]

end FarTopology.Fusion.Relift

end
