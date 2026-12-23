/-
The normalised cells of the tensor comparisons at an invisible degree.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.CentreScalars
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Weights
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares

/-!
# The mirror of an invisible degree

At an invisible degree the cell over the comparison of a tensor product, divided by the weights,
depends only on the degrees of the two summands. This function `β` fails to be a 2-cocycle by the
twist at the invisible degree, and the braidings of images make it the antisymmetrisation of
their functions `C`.

## Main definitions

* `FarTopology.Fusion.Detection.mirror`: the function `β`.

## Main results

* `FarTopology.Fusion.Detection.mirror_eq`: it is the normalised scalar at all summands.
* `FarTopology.Fusion.Detection.mirror_cocycle`: the twisted cocycle law.
* `FarTopology.Fusion.Detection.coeff_div_coeff`: the antisymmetrisation.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

section Injective

variable {k : Type z} [Field k] {G : Type} [Group G] {x : G} {a a' : GradedTwoVect k G}
  {l : (tensorAssociator k G).tensorObj a (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a}
  {l' : (tensorAssociator k G).tensorObj a' (point x) ⟶
    (tensorAssociator k G).tensorObj (point x) a'}

/-- A cell over a functor with at most one basis vector from each summand has a diagonal matrix. -/
theorem cellMat_of_injective (hl : Fixes x l) (hl' : Fixes x l') {f : a ⟶ a'}
    (hf : Function.Injective f.src)
    (γ : (tensorAssociator k G).tensorHom f (𝟙 (point x)) ≫ l' ≅
      l ≫ (tensorAssociator k G).tensorHom (𝟙 (point x)) f) (b c : f.basis) :
    cellMat hl hl' γ b c = if b = c then cellMat hl hl' γ b b else 0 := by
  split_ifs with hbc
  · rw [hbc]
  · refine γ.hom.mat_eq_zero _ _ fun e => hbc (hf ?_)
    have h := e.1.trans (hl.src_vector (f.src c))
    exact congrArg Prod.fst h

end Injective

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)

variable (K) in
/-- The comparison of a tensor product, over the associator of `2Vect_G`. -/
abbrev chiHom (d d' : Z) :
    (tensorAssociator k G).tensorObj (K.obj d) (K.obj d') ⟶ K.obj (MZ.tensorObj d d') :=
  K.χ.hom.app (d, d')

variable (K) in
/-- The comparison of a tensor product has one basis vector at each pair of summands. -/
theorem bijective_chiHom (d d' : Z) : Function.Bijective (chiHom K d d').src := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_χ K d d'
  exact (bijective_of_equivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η ε)).1

/-- The composite half-braiding of two images fixes summands at an invisible degree. -/
theorem fixes_pair (hx : IsInvisible K x) (d d' : Z) :
    Fixes x (tensorFamily (TwistedCentre.appHom (K.halfBraiding d))
      (TwistedCentre.appHom (K.halfBraiding d')) (point x)) :=
  fixes_tensorFamily (fixes_image hx d) (fixes_image hx d')

/-- The scalar of the cell over the comparison of a tensor product. -/
def liftScalar (d d' : Z) (v : (chiHom K d d').basis) : k :=
  cellMat (fixes_pair hx d d') (fixes_image hx _) (K.tensorLift d d' (point x)) v v

/-- The cell over the comparison of a tensor product is diagonal. -/
theorem cellMat_tensorLift (d d' : Z) (v v' : (chiHom K d d').basis) :
    cellMat (fixes_pair hx d d') (fixes_image hx _) (K.tensorLift d d' (point x)) v v' =
      if v = v' then liftScalar hx d d' v else 0 :=
  cellMat_of_injective _ _ (bijective_chiHom K d d').1 _ v v'

/-- The scalar over a comparison does not vanish. -/
theorem liftScalar_ne_zero (d d' : Z) (v : (chiHom K d d').basis) :
    liftScalar hx d d' v ≠ 0 := by
  obtain ⟨hs, ht, e⟩ := hom_eq_monoHom (fixes_pair hx d d') (fixes_image hx _)
    (cellMat_tensorLift hx d d')
  exact coeff_ne_zero (K.tensorLift d d' (point x)) e
    ((srcEquiv (fixes_image hx _) (chiHom K d d')).symm v)

variable
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

/-- The scalar over a comparison, divided by the weights. -/
def liftValue (d d' : Z) (v : (chiHom K d d').basis) : k :=
  liftScalar hx d d' v *
    (weight hx hdom hcov d ((chiHom K d d').src v).1 *
        weight hx hdom hcov d' ((chiHom K d d').src v).2 /
      weight hx hdom hcov (MZ.tensorObj d d') ((chiHom K d d').tgt v))

/-- The normalised scalar depends only on the degrees of the summands. -/
theorem liftValue_eq {d d' e e' : Z} (v : (chiHom K d d').basis) (v' : (chiHom K e e').basis)
    (h₁ : (K.obj d).deg ((chiHom K d d').src v).1 = (K.obj e).deg ((chiHom K e e').src v').1)
    (h₂ : (K.obj d').deg ((chiHom K d d').src v).2 = (K.obj e').deg ((chiHom K e e').src v').2) :
    liftValue hx hdom hcov d d' v = liftValue hx hdom hcov e e' v' := by
  obtain ⟨f, b, hb₁, hb₂⟩ := exists_vector hdom
    (⟨(((chiHom K d d').src v).1, ((chiHom K e e').src v').1), h₁.symm⟩ :
      Place (K.obj d) (K.obj e))
  obtain ⟨g, c, hc₁, hc₂⟩ := exists_vector hdom
    (⟨(((chiHom K d d').src v).2, ((chiHom K e e').src v').2), h₂.symm⟩ :
      Place (K.obj d') (K.obj e'))
  let p : ((tensorAssociator k G).tensorHom (K.map f) (K.map g) ≫ chiHom K e e').basis :=
    Meet.mk (b, c) v' (Prod.ext hb₂ hc₂)
  obtain ⟨q, hq, hval⟩ := exists_eq_of_legsComm (fixes_pair hx d d') (fixes_image hx _)
    (cellMat_compCell (fixes_pair hx d d') (fixes_pair hx e e') (fixes_image hx _)
      (tensorCell (K.cell f) (K.cell g)) (K.tensorLift e e')
      (cellMat_tensorCell (fixes_image hx d) (fixes_image hx e) (fixes_image hx d')
        (fixes_image hx e') (K.cell f) (K.cell g) (cellMat_image hx f) (cellMat_image hx g))
      (cellMat_tensorLift hx e e'))
    (cellMat_compCell (fixes_pair hx d d') (fixes_image hx _) (fixes_image hx _)
      (K.tensorLift d d') (K.cell (MZ.tensorHom f g)) (cellMat_tensorLift hx d d')
      (cellMat_image hx (MZ.tensorHom f g)))
    (tensorComparisonNat K.χ.hom f g) (K.tensorLift_square f g (point x)) p
  let u : (K.map (MZ.tensorHom f g)).basis := q.snd
  have hr : q.fst = v := (bijective_chiHom K d d').1 (hq.1.symm.trans (Prod.ext hb₁ hc₁))
  have hs : (K.map (MZ.tensorHom f g)).src u = (chiHom K d d').tgt v :=
    q.meet.symm.trans (congrArg (chiHom K d d').tgt hr)
  have ht : (K.map (MZ.tensorHom f g)).tgt u = (chiHom K e e').tgt v' := hq.2.symm
  have e₁ := cellScalar_mul_weight hx hdom hcov f b
  have e₂ := cellScalar_mul_weight hx hdom hcov g c
  have e₃ := cellScalar_mul_weight hx hdom hcov _ u
  rw [hb₁, hb₂] at e₁
  rw [hc₁, hc₂] at e₂
  rw [hs, ht] at e₃
  change cellScalar hx f b * cellScalar hx g c * liftScalar hx e e' v' =
    liftScalar hx d d' q.fst * cellScalar hx (MZ.tensorHom f g) u at hval
  rw [hr] at hval
  rw [liftValue, liftValue, ← e₁, ← e₂, ← e₃]
  have := weight_ne_zero hx hdom hcov (MZ.tensorObj d d') ((chiHom K d d').tgt v)
  have := cellScalar_ne_zero hx (MZ.tensorHom f g) u
  field_simp
  linear_combination (-(weight hx hdom hcov d ((chiHom K d d').src v).1 *
    weight hx hdom hcov d' ((chiHom K d d').src v).2)) * hval

/-- The chosen basis vector in two degrees. -/
def baseVector (g g' : G) : (chiHom K (hcov g).choose (hcov g').choose).basis :=
  (Equiv.ofBijective _ (bijective_chiHom K (hcov g).choose (hcov g').choose)).symm
    ((hcov g).choose_spec.choose, (hcov g').choose_spec.choose)

/-- **The mirror of an invisible degree.** -/
def mirror (g g' : G) : k :=
  liftValue hx hdom hcov _ _ (baseVector hcov g g')

/-- **The normalised scalar at any summands is the mirror at their degrees.** -/
theorem mirror_eq {d d' : Z} (v : (chiHom K d d').basis) :
    liftValue hx hdom hcov d d' v =
      mirror hx hdom hcov ((K.obj d).deg ((chiHom K d d').src v).1)
        ((K.obj d').deg ((chiHom K d d').src v).2) := by
  refine liftValue_eq hx hdom hcov v _ ?_ ?_
  all_goals
    refine Eq.trans ?_ (congrArg (fun p : (K.obj _).ι × (K.obj _).ι => (K.obj _).deg _)
      (Equiv.ofBijective_apply_symm_apply _ (bijective_chiHom K _ _) _).symm)
  · exact (hcov ((K.obj d).deg ((chiHom K d d').src v).1)).choose_spec.choose_spec.symm
  · exact (hcov ((K.obj d').deg ((chiHom K d d').src v).2)).choose_spec.choose_spec.symm

/-- The scalar over a comparison from the mirror and the weights. -/
theorem liftScalar_eq {d d' : Z} (v : (chiHom K d d').basis) :
    liftScalar hx d d' v = mirror hx hdom hcov ((K.obj d).deg ((chiHom K d d').src v).1)
        ((K.obj d').deg ((chiHom K d d').src v).2) *
      weight hx hdom hcov (MZ.tensorObj d d') ((chiHom K d d').tgt v) /
      (weight hx hdom hcov d ((chiHom K d d').src v).1 *
        weight hx hdom hcov d' ((chiHom K d d').src v).2) := by
  rw [← mirror_eq, liftValue]
  have := weight_ne_zero hx hdom hcov d ((chiHom K d d').src v).1
  have := weight_ne_zero hx hdom hcov d' ((chiHom K d d').src v).2
  have := weight_ne_zero hx hdom hcov (MZ.tensorObj d d') ((chiHom K d d').tgt v)
  field_simp

/-- The mirror does not vanish. -/
theorem mirror_ne_zero (g g' : G) : mirror hx hdom hcov g g' ≠ 0 :=
  mul_ne_zero (liftScalar_ne_zero hx _ _ _) (div_ne_zero (mul_ne_zero (weight_ne_zero hx hdom
    hcov _ _) (weight_ne_zero hx hdom hcov _ _)) (weight_ne_zero hx hdom hcov _ _))

/-- **The twisted cocycle law.** -/
theorem mirror_cocycle (g g' g'' : G) :
    TwistedCentre.twist ω x g g' g'' *
        (mirror hx hdom hcov g g' * mirror hx hdom hcov (g * g') g'') =
      mirror hx hdom hcov g' g'' * mirror hx hdom hcov g (g' * g'') := by
  obtain ⟨a, i, rfl⟩ := hcov g
  obtain ⟨b, j, rfl⟩ := hcov g'
  obtain ⟨d, r, rfl⟩ := hcov g''
  obtain ⟨v₁, hv₁⟩ := (bijective_chiHom K a b).2 (i, j)
  obtain ⟨v₂, hv₂⟩ := (bijective_chiHom K (MZ.tensorObj a b) d).2
    ((chiHom K a b).tgt v₁, r)
  let S := tensorAssociator k G
  have hc := cellMat_compCell
    (fixes_tensorFamily (fixes_pair hx a b) (fixes_image hx d))
    (fixes_pair hx (MZ.tensorObj a b) d) (fixes_image hx _)
    (tensorCell (K.tensorLift a b) (idCell (TwistedCentre.appHom (K.halfBraiding d))))
    (compCell (K.tensorLift (MZ.tensorObj a b) d) (K.cell (MZ.assocApp a b d)))
    (cellMat_tensorCell (fixes_pair hx a b) (fixes_image hx _) (fixes_image hx d)
      (fixes_image hx d) (K.tensorLift a b) (idCell (TwistedCentre.appHom (K.halfBraiding d)))
      (cellMat_tensorLift hx a b)
      (cellMat_of_scalesBy (fixes_image hx d) (fixes_image hx d) Function.injective_id
        (scalesBy_idCell (K.halfBraiding d) (point x))))
    (cellMat_compCell (fixes_pair hx (MZ.tensorObj a b) d) (fixes_image hx _) (fixes_image hx _)
      (K.tensorLift (MZ.tensorObj a b) d) (K.cell (MZ.assocApp a b d))
      (cellMat_tensorLift hx (MZ.tensorObj a b) d) (cellMat_image hx (MZ.assocApp a b d)))
  have hA := cellMat_of_scalesBy (fixes_tensorFamily (fixes_pair hx a b) (fixes_image hx d))
    (fixes_tensorFamily (fixes_image hx a) (fixes_pair hx b d))
    (f := S.assocApp (K.obj a) (K.obj b) (K.obj d)) Function.injective_id
    (scalesBy_associatorCell (K.halfBraiding a) (K.halfBraiding b) (K.halfBraiding d)
      (hx.mem_center hcov) (hx.perm_eq a) (hx.perm_eq b) (hx.perm_eq d))
  have hc' := cellMat_compCell
    (fixes_tensorFamily (fixes_pair hx a b) (fixes_image hx d))
    (fixes_tensorFamily (fixes_image hx a) (fixes_pair hx b d)) (fixes_image hx _)
    (associatorCell (GradedTwoVect.monoidal ω hω).pentagonator
      (TwistedCentre.appHom (K.halfBraiding a)) (TwistedCentre.appHom (K.halfBraiding b))
      (TwistedCentre.appHom (K.halfBraiding d)))
    (compCell (tensorCell (idCell (TwistedCentre.appHom (K.halfBraiding a))) (K.tensorLift b d))
      (K.tensorLift a (MZ.tensorObj b d)))
    hA
    (cellMat_compCell (fixes_tensorFamily (fixes_image hx a) (fixes_pair hx b d))
      (fixes_pair hx a (MZ.tensorObj b d)) (fixes_image hx _)
      (tensorCell (idCell (TwistedCentre.appHom (K.halfBraiding a))) (K.tensorLift b d))
      (K.tensorLift a (MZ.tensorObj b d))
      (cellMat_tensorCell (fixes_image hx a) (fixes_image hx a) (fixes_pair hx b d)
        (fixes_image hx _) (idCell (TwistedCentre.appHom (K.halfBraiding a))) (K.tensorLift b d)
        (cellMat_of_scalesBy (fixes_image hx a) (fixes_image hx a) Function.injective_id
          (scalesBy_idCell (K.halfBraiding a) (point x)))
        (cellMat_tensorLift hx b d))
      (cellMat_tensorLift hx a (MZ.tensorObj b d)))
  obtain ⟨u, hu⟩ : ∃ u, (K.map (MZ.assocApp a b d)).src u =
      (chiHom K (MZ.tensorObj a b) d).tgt v₂ := by
    obtain ⟨g, hg⟩ :
        ∃ g : MZ.tensorObj a (MZ.tensorObj b d) ⟶ MZ.tensorObj (MZ.tensorObj a b) d,
        Nonempty (MZ.assocApp a b d ≫ g ≅ 𝟙 _) := ⟨_, ⟨(MZ.assocUnitIso a b d).symm⟩⟩
    obtain ⟨q, hq, -⟩ := exists_ends ((K.mapId _).symm ≪≫ K.map₂Iso hg.some.symm ≪≫
      K.mapComp _ _) ((chiHom K (MZ.tensorObj a b) d).tgt v₂)
    exact ⟨q.fst, hq⟩
  obtain ⟨q, hq, hval⟩ := exists_eq_of_legsComm
    (fixes_tensorFamily (fixes_pair hx a b) (fixes_image hx d)) (fixes_image hx _) hc hc'
    (K.ω a b d) (K.tensorLift_assoc a b d (point x))
    (Meet.mk (v₁, r) (Meet.mk v₂ u hu.symm) hv₂.symm)
  let v₃ : (chiHom K b d).basis := q.snd.fst.2
  let v₄ : (chiHom K a (MZ.tensorObj b d)).basis := q.snd.snd
  have hp : q.fst = ((i, j), r) := hq.1.symm.trans (Prod.ext hv₁ rfl)
  have hm₁ := q.meet
  rw [hp] at hm₁
  have hi : q.snd.fst.1 = i := (congrArg Prod.fst hm₁).symm
  have hv₃ : (chiHom K b d).src v₃ = (j, r) := (congrArg Prod.snd hm₁).symm
  have hv₄ : (chiHom K a (MZ.tensorObj b d)).src v₄ = (i, (chiHom K b d).tgt v₃) :=
    q.snd.meet.symm.trans (Prod.ext hi rfl)
  have ht : (K.map (MZ.assocApp a b d)).tgt u = (chiHom K a (MZ.tensorObj b d)).tgt v₄ := hq.2
  change liftScalar hx a b v₁ * 1 * (liftScalar hx (MZ.tensorObj a b) d v₂ *
      cellScalar hx (MZ.assocApp a b d) u) =
    (TwistedCentre.twist ω x ((K.obj a).deg q.fst.1.1) ((K.obj b).deg q.fst.1.2)
        ((K.obj d).deg q.fst.2))⁻¹ *
      (1 * liftScalar hx b d v₃ * liftScalar hx a (MZ.tensorObj b d) v₄) at hval
  rw [hp] at hval
  have e := cellScalar_mul_weight hx hdom hcov _ u
  rw [hu, ht] at e
  have d₁ : (K.obj (MZ.tensorObj a b)).deg ((chiHom K a b).tgt v₁) =
      (K.obj a).deg i * (K.obj b).deg j := by
    rw [(chiHom K a b).deg_tgt, hv₁]
    rfl
  have d₃ : (K.obj (MZ.tensorObj b d)).deg ((chiHom K b d).tgt v₃) =
      (K.obj b).deg j * (K.obj d).deg r := by
    rw [(chiHom K b d).deg_tgt, hv₃]
    rfl
  rw [liftScalar_eq hx hdom hcov v₁, liftScalar_eq hx hdom hcov v₂,
    liftScalar_eq hx hdom hcov v₃, liftScalar_eq hx hdom hcov v₄, hv₁, hv₂, hv₃, hv₄]
    at hval
  simp only [d₁, d₃] at hval
  rw [← e] at hval
  have := weight_ne_zero hx hdom hcov a i
  have := weight_ne_zero hx hdom hcov b j
  have := weight_ne_zero hx hdom hcov d r
  have := weight_ne_zero hx hdom hcov (MZ.tensorObj a b) ((chiHom K a b).tgt v₁)
  have := weight_ne_zero hx hdom hcov (MZ.tensorObj b d) ((chiHom K b d).tgt v₃)
  have := weight_ne_zero hx hdom hcov _ ((chiHom K (MZ.tensorObj a b) d).tgt v₂)
  have := cellScalar_ne_zero hx (MZ.assocApp a b d) u
  have : TwistedCentre.twist ω x ((K.obj a).deg i) ((K.obj b).deg j) ((K.obj d).deg r) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  field_simp at hval
  linear_combination hval

/-- **The braidings antisymmetrise the functions `C` of images.** -/
theorem coeff_div_coeff (d : Z) (i : (K.obj d).ι) (g : G) :
    TwistedCentre.coeff (K.halfBraiding d) x g i / TwistedCentre.coeff (K.halfBraiding d) g x i =
      mirror hx hdom hcov ((K.obj d).deg i) g /
          mirror hx hdom hcov g (g⁻¹ * (K.obj d).deg i * g) *
        (weight hx hdom hcov d (TwistedCentre.perm (K.halfBraiding d) g i) /
          weight hx hdom hcov d i) := by
  obtain ⟨d', j, rfl⟩ := hcov g
  have hc := cellMat_compCell (fixes_pair hx d d') (fixes_pair hx d' d) (fixes_image hx _)
    (braidingCell (S := tensorAssociator k G) (h := TwistedCentre.appHom (K.halfBraiding d))
      (fun g => TwistedCentre.appSquare (K.halfBraiding d) g)
      (TwistedCentre.appMon (K.halfBraiding d)) (TwistedCentre.appHom (K.halfBraiding d')))
    (K.tensorLift d' d)
    (cellMat_of_scalesBy (fixes_pair hx d d') (fixes_pair hx d' d)
      (TwistedCentre.bijective_app (K.halfBraiding d) (K.obj d')).1.1
      (scalesBy_braidingCell_fixed (K.halfBraiding d) (K.halfBraiding d') (hx.perm_eq d)
        (hx.perm_eq d')))
    (cellMat_tensorLift hx d' d)
  have hc' := cellMat_compCell (fixes_pair hx d d') (fixes_image hx _) (fixes_image hx _)
    (K.tensorLift d d') (K.cell (Br.braiding.bApp d d')) (cellMat_tensorLift hx d d')
    (cellMat_image hx (Br.braiding.bApp d d'))
  let p := (TwistedCentre.appEquiv (K.halfBraiding d) (K.obj d')).symm (i, j)
  have hp := TwistedCentre.tgt_appEquiv_symm (K.halfBraiding d) (K.obj d') (i, j)
  obtain ⟨v', hv'⟩ := (bijective_chiHom K d' d).2
    ((TwistedCentre.appHom (K.halfBraiding d) (K.obj d')).tgt p)
  obtain ⟨q, hq, hval⟩ := exists_eq_of_legsComm (fixes_pair hx d d') (fixes_image hx _) hc hc'
    (K.u d d') (K.u_comm d d' (point x)) (Meet.mk p v' hv'.symm)
  let v : (chiHom K d d').basis := q.fst
  let u : (K.map (Br.braiding.bApp d d')).basis := q.snd
  have hvu : (chiHom K d d').tgt v = (K.map (Br.braiding.bApp d d')).src u := q.meet
  have hs : (chiHom K d d').src v = (i, j) := hq.1.symm.trans
    (TwistedCentre.src_appEquiv_symm (K.halfBraiding d) (K.obj d') (i, j))
  change TwistedCentre.coeff (K.halfBraiding d) x ((K.obj d').deg _) _ /
      TwistedCentre.coeff (K.halfBraiding d) ((K.obj d').deg _) x _ * liftScalar hx d' d v' =
    liftScalar hx d d' v * cellScalar hx (Br.braiding.bApp d d') u at hval
  rw [show (TwistedCentre.appHom (K.halfBraiding d) (K.obj d')).src p = (i, j) from
    TwistedCentre.src_appEquiv_symm (K.halfBraiding d) (K.obj d') (i, j)] at hval
  rw [liftScalar_eq hx hdom hcov v, liftScalar_eq hx hdom hcov v', hs, hv', hp] at hval
  simp only [TwistedCentre.deg_perm'] at hval
  have hu₁ : (K.map (Br.braiding.bApp d d')).src u = (chiHom K d d').tgt v := hvu.symm
  have hu₂ : (K.map (Br.braiding.bApp d d')).tgt u = (chiHom K d' d).tgt v' := hq.2.symm
  have e := cellScalar_mul_weight hx hdom hcov _ u
  rw [hu₁, hu₂] at e
  rw [← e] at hval
  have := weight_ne_zero hx hdom hcov d i
  have := weight_ne_zero hx hdom hcov d' j
  have := weight_ne_zero hx hdom hcov d
    (TwistedCentre.perm (K.halfBraiding d) ((K.obj d').deg j) i)
  have := weight_ne_zero hx hdom hcov _ ((chiHom K d d').tgt v)
  have := cellScalar_ne_zero hx (Br.braiding.bApp d d') u
  have := mirror_ne_zero hx hdom hcov ((K.obj d').deg j)
    (((K.obj d').deg j)⁻¹ * (K.obj d).deg i * (K.obj d').deg j)
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding d) ((K.obj d').deg j) x i
  field_simp at hval ⊢
  linear_combination hval

end FarTopology.Fusion.Detection

end
