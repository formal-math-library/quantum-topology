/-
1-morphisms of the centre of twisted graded 2-vector spaces from equivariant data.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreNormalForm
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Adjoints

/-!
# Equivariant functors between half-braided objects

A functor between two half-braided objects of `2Vect_G^ω` becomes a 1-morphism of the centre when
`G` acts on its basis over the two actions on summands, with scalars whose coboundary is the ratio
of the two functions `C` of the half-braidings.  Transposing gives such a datum again, whose
1-morphism is a right adjoint in the bicategory of half-braided objects.

## Main definitions

* `TwistedCentre.Equivariant`: the datum.
* `TwistedCentre.Equivariant.toHom`: the 1-morphism of the centre.
* `TwistedCentre.Equivariant.transpose`: the transposed datum.
* `TwistedCentre.Equivariant.adjunction`: the adjunction.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.TwistedCentre

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a a' : GradedTwoVect k G}
  (h : TwoHalfBraiding (monoidal ω hω) a) (h' : TwoHalfBraiding (monoidal ω hω) a')

/-- An action of `G` on the basis of a functor over the two actions on summands, with scalars
twisted by the monoidality scalars of the two half-braidings. -/
structure Equivariant (f : a ⟶ a') where
  /-- The action. -/
  act : G → (f.basis ≃ f.basis)
  /-- The scalars. -/
  scalar : G → f.basis → kˣ
  /-- The action is one. -/
  act_mul : ∀ g g' b, act (g * g') b = act g' (act g b)
  /-- The action lies over that on the summands of the source. -/
  src_act : ∀ g b, f.src (act g b) = perm h g (f.src b)
  /-- The action lies over that on the summands of the target. -/
  tgt_act : ∀ g b, f.tgt (act g b) = perm h' g (f.tgt b)
  /-- The coboundary of the scalars. -/
  scalar_mul : ∀ g g' b, coeff h' g g' (f.tgt b) * ((scalar g b : k) * scalar g' (act g b)) =
    (scalar (g * g') b : k) * coeff h g g' (f.src b)

omit [Group G] in
/-- A square of 2-morphisms with two relabelling sides, entry by entry. -/
theorem comp_monoHom_eq_monoHom_comp {X Y : GradedTwoVect k G} {f g f' g' : X ⟶ Y} (η : f ⟶ g)
    (θ : f' ⟶ g') {e : g.basis ≃ g'.basis} {c : g.basis → k} {e' : f.basis ≃ f'.basis}
    {c' : f.basis → k} (hs ht) (hs' : ∀ b, f'.src (e' b) = f.src b)
    (ht' : ∀ b, f'.tgt (e' b) = f.tgt b)
    (h : ∀ p r, η.mat p r * c r = c' p * θ.mat (e' p) (e r)) :
    η ≫ monoHom e c hs ht = monoHom e' c' hs' ht' ≫ θ :=
  hom₂_ext fun p q => by
    obtain ⟨r, rfl⟩ := e.surjective q
    rw [comp_monoHom_mat, monoHom_comp_mat, Equiv.symm_apply_apply]
    exact h p r

namespace Equivariant

variable {h h'} {f : a ⟶ a'} (E : Equivariant h h' f)

/-- The bases of the two sides of a cell. -/
def cellEquiv (x : GradedTwoVect k G) :
    ((tensorAssociator k G).tensorHom f (𝟙 x) ≫ appHom h' x).basis ≃
      (appHom h x ≫ (tensorAssociator k G).tensorHom (𝟙 x) f).basis where
  toFun p := Meet.mk ((appEquiv h x).symm (f.src p.fst.1, p.fst.2))
    (p.fst.2, E.act (x.deg p.fst.2) p.fst.1)
    (by rw [tgt_appEquiv_symm]; exact Prod.ext rfl (E.src_act _ _).symm)
  invFun q := Meet.mk ((E.act (x.deg q.snd.1)).symm q.snd.2, q.snd.1)
    ((appEquiv h' x).symm (f.tgt ((E.act (x.deg q.snd.1)).symm q.snd.2), q.snd.1))
    (src_appEquiv_symm h' x _).symm
  left_inv p := by
    refine Meet.ext (Prod.ext ((E.act _).symm_apply_apply _) rfl)
      ((appEquiv h' x).symm_apply_eq.2 ?_)
    exact (congrArg (fun b => (f.tgt b, p.fst.2)) ((E.act _).symm_apply_apply _)).trans p.meet
  right_inv q := by
    refine Meet.ext ((appEquiv h x).symm_apply_eq.2 ?_)
      (Prod.ext rfl ((E.act _).apply_symm_apply _))
    have hm := q.meet
    rw [app_tgt h] at hm
    have h₁ : ((appHom h x).src q.fst).2 = q.snd.1 := congrArg Prod.fst hm
    refine Prod.ext ((permEquiv h (x.deg q.snd.1)).injective ?_) h₁.symm
    change perm h (x.deg q.snd.1) (f.src ((E.act (x.deg q.snd.1)).symm q.snd.2)) = _
    rw [← E.src_act, Equiv.apply_symm_apply]
    exact (congrArg Prod.snd hm).symm.trans (by rw [h₁]; rfl)

/-- The bijection of a cell keeps sources. -/
theorem cellEquiv_src (x : GradedTwoVect k G) : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom (𝟙 x) f).src (E.cellEquiv x p) =
      ((tensorAssociator k G).tensorHom f (𝟙 x) ≫ appHom h' x).src p :=
  fun _ => src_appEquiv_symm h x _

/-- The bijection of a cell keeps targets. -/
theorem cellEquiv_tgt (x : GradedTwoVect k G) : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom (𝟙 x) f).tgt (E.cellEquiv x p) =
      ((tensorAssociator k G).tensorHom f (𝟙 x) ≫ appHom h' x).tgt p := fun p => by
  change (p.fst.2, f.tgt (E.act (x.deg p.fst.2) p.fst.1)) = (appHom h' x).tgt p.snd
  rw [app_tgt, ← p.meet, E.tgt_act]
  rfl

/-- The scalar of a cell. -/
def cellScalar (x : GradedTwoVect k G) (b : f.basis) (z : x.ι) : kˣ :=
  E.scalar (x.deg z) b *
    (Units.mk0 _ (summandScalar_ne_zero h' x (f.tgt b) z) /
      Units.mk0 _ (summandScalar_ne_zero h x (f.src b) z))

/-- The value of the scalar of a cell. -/
theorem cellScalar_val (x : GradedTwoVect k G) (b : f.basis) (z : x.ι) :
    (E.cellScalar x b z : k) = E.scalar (x.deg z) b *
      (summandScalar h' x (f.tgt b) z / summandScalar h x (f.src b) z) := by
  simp [cellScalar]

/-- The cells. -/
def cell : CellOver (tensorAssociator k G) (appHom h) (appHom h') f := fun x =>
  monoIso (E.cellEquiv x) (fun p => E.cellScalar x p.fst.1 p.fst.2) (E.cellEquiv_src x)
    (E.cellEquiv_tgt x)

/-- The cells are natural. -/
theorem cellNatural : CellNatural (fun g => appSquare h g) (fun g => appSquare h' g) E.cell := by
  intro x x' g
  simp only [squares_eq, cell, pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorHomIso_inv, tensorator_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  refine monoHom_congr (fun p => ?_) (fun p => ?_)
  · obtain ⟨⟨⟨i, c⟩, ⟨⟨⟨b, z⟩, v⟩, hv⟩⟩, hp⟩ := p
    have hb : i = f.src b := congrArg Prod.fst hp
    have hz : g.tgt c = z := congrArg Prod.snd hp
    subst hb hz
    refine Meet.ext (Meet.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl ?_)
    · exact congrArg (fun d => E.act d b) (g.deg_tgt c)
    · exact (E.tgt_act _ b).trans (congrArg (fun d => perm h' d (f.tgt b)) (g.deg_tgt c))
  · obtain ⟨⟨⟨i, c⟩, ⟨⟨⟨b, z⟩, v⟩, hv⟩⟩, hp⟩ := p
    have hb : i = f.src b := congrArg Prod.fst hp
    have hz : g.tgt c = z := congrArg Prod.snd hp
    subst hb hz
    simp only [inv_one, Units.val_one, one_mul, mul_one, E.cellScalar_val, squareScalar_eq]
    change (E.scalar (x'.deg (g.tgt c)) b : k) * _ *
        (summandScalar h x' (f.src b) (g.tgt c) / summandScalar h x (f.src b) (g.src c)) =
      summandScalar h' x' (f.tgt b) (g.tgt c) / summandScalar h' x (f.tgt b) (g.src c) *
        ((E.scalar (x.deg (g.src c)) b : k) * _)
    change _ * (summandScalar h' x' (f.tgt b) (g.tgt c) / summandScalar h x' (f.src b) (g.tgt c)) *
        _ = _ * (_ *
          (summandScalar h' x (f.tgt b) (g.src c) / summandScalar h x (f.src b) (g.src c)))
    rw [g.deg_tgt c]
    have := summandScalar_ne_zero h x' (f.src b) (g.tgt c)
    have := summandScalar_ne_zero h' x (f.tgt b) (g.src c)
    field_simp

/-- The cells are monoidal. -/
theorem cellMonoidal : CellMonoidal (appMon h) (appMon h') E.cell := by
  intro x y
  simp only [monHom_eq, cell, cellAtTensor, tensorIdIso_eq, pasteNat, TensorAssociator.tensorNat,
    idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    Iso.refl_hom, id_eq_monoHom, tensorator_eq, assocNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr (fun p => ?_) (fun p => ?_)
  · obtain ⟨⟨⟨⟨b, z⟩, w⟩, r⟩, hp⟩ := p
    refine Meet.ext (injective_monTarget h x y ?_) (Prod.ext rfl (Prod.ext rfl ?_))
    · exact rfl
    · exact (E.act_mul (x.deg z) (y.deg w) b).symm
  · obtain ⟨⟨⟨⟨b, z⟩, w⟩, ⟨⟨q, r⟩, hq⟩⟩, hp⟩ := p
    have hb : q = ((f.tgt b, z), w) := hp.symm
    subst hb
    simp only [inv_one, Units.val_one, one_mul, mul_one, E.cellScalar_val]
    change monScalar h' x y ((f.tgt b, z), w) *
        ((E.scalar (x.deg z) b : k) *
            (summandScalar h' x (f.tgt b) z / summandScalar h x (f.src b) z) *
          ((E.scalar (y.deg w) (E.act (x.deg z) b) : k) *
            (summandScalar h' y (f.tgt (E.act (x.deg z) b)) w /
              summandScalar h y (f.src (E.act (x.deg z) b)) w))) =
      (E.scalar (x.deg z * y.deg w) b : k) *
          (summandScalar h' ((tensorAssociator k G).tensorObj x y) (f.tgt b) (z, w) /
            summandScalar h ((tensorAssociator k G).tensorObj x y) (f.src b) (z, w)) *
        monScalar h x y ((f.src b, z), w)
    rw [monScalar_eq, monScalar_eq, E.src_act, E.tgt_act]
    have := E.scalar_mul (x.deg z) (y.deg w) b
    have := summandScalar_ne_zero h x (f.src b) z
    have := summandScalar_ne_zero h' x (f.tgt b) z
    have := summandScalar_ne_zero h y (perm h (x.deg z) (f.src b)) w
    have := summandScalar_ne_zero h' y (perm h' (x.deg z) (f.tgt b)) w
    have := summandScalar_ne_zero h ((tensorAssociator k G).tensorObj x y) (f.src b) (z, w)
    field_simp
    grind

/-- The 1-morphism of the centre. -/
def toHom : TwoHalfBraiding.Hom h h' :=
  ⟨f, E.cell, E.cellNatural, E.cellMonoidal⟩

/-- The transposed datum, with the inverse scalars. -/
def transpose : Equivariant h' h (GradedTwoVect.transpose f) where
  act := E.act
  scalar g b := (E.scalar g b)⁻¹
  act_mul := E.act_mul
  src_act := E.tgt_act
  tgt_act := E.src_act
  scalar_mul g g' b := by
    have := E.scalar_mul g g' b
    change coeff h g g' (f.src b) *
        ((((E.scalar g b)⁻¹ : kˣ) : k) * (((E.scalar g' (E.act g b))⁻¹ : kˣ) : k)) =
      (((E.scalar (g * g') b)⁻¹ : kˣ) : k) * coeff h' g g' (f.tgt b)
    simp only [Units.val_inv_eq_inv_val]
    have := Units.ne_zero (E.scalar g b)
    have := Units.ne_zero (E.scalar g' (E.act g b))
    field_simp
    grind

/-- The unit of the transposition commutes with the cells. -/
theorem legsComm_unit (x : GradedTwoVect k G) :
    rightMap₂ (S := tensorAssociator k G) (transposeUnit f) x ▷ appHom h x ≫
        (compCell E.cell E.transpose.cell x).hom =
      (idCell (appHom h) x).hom ≫
        appHom h x ◁ leftMap₂ (S := tensorAssociator k G) x (transposeUnit f) := by
  simp only [compCell, idCell, cell, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, Iso.refl_hom, Iso.refl_inv,
    id_eq_monoHom, tensorIdIso_eq, tensorator_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine comp_monoHom_eq_monoHom_comp _ _ _ _ _ _ fun p r => ?_
  obtain ⟨⟨⟨i, z⟩, v⟩, hv⟩ := p
  obtain ⟨⟨⟨⟨⟨c, c'⟩, hc⟩, w⟩, v'⟩, hv'⟩ := r
  simp only [inv_one, Units.val_one, one_mul, mul_one]
  rw [whiskerRight_mat, whiskerLeft_mat]
  change (if v = v' then (if c = c' ∧ f.src c = i then (1 : k) else 0) *
        Hom₂.mat (𝟙 (𝟙 x)) z w else 0) *
      ((E.transpose.cellScalar x c' w : k) * E.cellScalar x c w) =
    if v = (appEquiv h x).symm (f.src c, w) then
      Hom₂.mat (𝟙 (𝟙 x)) ((appHom h x).tgt v).1 w *
        (if E.act (x.deg w) c = E.act (x.deg w) c' ∧
          f.src (E.act (x.deg w) c) = ((appHom h x).tgt v).2 then (1 : k) else 0)
    else 0
  have hv₁ : v = (appEquiv h x).symm (i, z) := (appEquiv h x).eq_symm_apply.2 hv.symm
  have hv₂ : v' = (appEquiv h x).symm (f.src c', w) := (appEquiv h x).eq_symm_apply.2 hv'.symm
  subst hv₁ hv₂
  rw [tgt_appEquiv_symm]
  simp only [EmbeddingLike.apply_eq_iff_eq, id_mat]
  by_cases hP : z = w ∧ c = c' ∧ f.src c = i
  · obtain ⟨rfl, rfl, rfl⟩ := hP
    simp only [E.src_act, and_self, if_true, one_mul]
    rw [E.cellScalar_val, cellScalar_val]
    have := Units.ne_zero (E.scalar (x.deg z) c)
    have := summandScalar_ne_zero h' x (f.tgt c) z
    have := summandScalar_ne_zero h x (f.src c) z
    change (((E.scalar (x.deg z) c)⁻¹ : kˣ) : k) * (summandScalar h x (f.src c) z /
        summandScalar h' x (f.tgt c) z) * _ = _
    rw [Units.val_inv_eq_inv_val]
    field_simp
  · split_ifs <;> simp_all

/-- The counit of the transposition commutes with the cells. -/
theorem legsComm_counit (x : GradedTwoVect k G) :
    rightMap₂ (S := tensorAssociator k G) (transposeCounit f) x ▷ appHom h' x ≫
        (idCell (appHom h') x).hom =
      (compCell E.transpose.cell E.cell x).hom ≫
        appHom h' x ◁ leftMap₂ (S := tensorAssociator k G) x (transposeCounit f) := by
  simp only [compCell, idCell, cell, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, Iso.refl_hom, Iso.refl_inv,
    id_eq_monoHom, tensorIdIso_eq, tensorator_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  refine comp_monoHom_eq_monoHom_comp _ _ _ _ _ _ fun p r => ?_
  obtain ⟨⟨⟨⟨⟨c, c'⟩, hc⟩, w⟩, v'⟩, hv'⟩ := p
  obtain ⟨⟨⟨i, z⟩, v⟩, hv⟩ := r
  simp only [inv_one, Units.val_one, one_mul, mul_one]
  rw [whiskerRight_mat, whiskerLeft_mat]
  change (if v' = v then (if c = c' ∧ f.tgt c = i then (1 : k) else 0) *
        Hom₂.mat (𝟙 (𝟙 x)) w z else 0) =
    (E.cellScalar x c' w : k) * E.transpose.cellScalar x c w *
      (if (appEquiv h' x).symm (f.tgt c, w) = v then
        Hom₂.mat (𝟙 (𝟙 x)) w ((appHom h' x).tgt v).1 *
          (if E.act (x.deg w) c = E.act (x.deg w) c' ∧
            f.tgt (E.act (x.deg w) c) = ((appHom h' x).tgt v).2 then (1 : k) else 0)
      else 0)
  have hv₁ : v = (appEquiv h' x).symm (i, z) := (appEquiv h' x).eq_symm_apply.2 hv.symm
  have hv₂ : v' = (appEquiv h' x).symm (f.tgt c', w) :=
    (appEquiv h' x).eq_symm_apply.2 hv'.symm
  subst hv₁ hv₂
  rw [tgt_appEquiv_symm]
  simp only [EmbeddingLike.apply_eq_iff_eq, id_mat]
  by_cases hP : w = z ∧ c = c' ∧ f.tgt c = i
  · obtain ⟨rfl, rfl, rfl⟩ := hP
    simp only [E.tgt_act, and_self, if_true, mul_one]
    rw [E.cellScalar_val, cellScalar_val]
    have := Units.ne_zero (E.scalar (x.deg w) c)
    have := summandScalar_ne_zero h' x (f.tgt c) w
    have := summandScalar_ne_zero h x (f.src c) w
    change _ = _ * ((((E.scalar (x.deg w) c)⁻¹ : kˣ) : k) * (summandScalar h x (f.src c) w /
        summandScalar h' x (f.tgt c) w))
    rw [Units.val_inv_eq_inv_val]
    field_simp
  · split_ifs <;> simp_all

/-- The 1-morphism of half-braided objects. -/
abbrev toHalfBraidedHom : (⟨a, h⟩ : HalfBraided (monoidal ω hω)) ⟶ ⟨a', h'⟩ :=
  E.toHom

/-- The transposed datum gives a right adjoint in the half-braided objects. -/
def adjunction : Bicategory.Adjunction E.toHalfBraidedHom E.transpose.toHalfBraidedHom where
  unit := ⟨transposeUnit f, fun x => E.legsComm_unit x⟩
  counit := ⟨transposeCounit f, fun x => E.legsComm_counit x⟩
  left_triangle := by
    rw [FinSemisimpleLinCat.leftZigzag_eq]
    apply Subtype.ext
    exact (FinSemisimpleLinCat.leftZigzag_eq _ _).symm.trans (transpose_left_triangle f)
  right_triangle := by
    rw [FinSemisimpleLinCat.rightZigzag_eq]
    apply Subtype.ext
    exact (FinSemisimpleLinCat.rightZigzag_eq _ _).symm.trans (transpose_right_triangle f)

end Equivariant

end FarTopology.Fusion.TwistedCentre

end
