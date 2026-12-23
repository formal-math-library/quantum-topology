/-
Half-braidings of points of twisted graded 2-vector spaces.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreNormalForm
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects

/-!
# Half-braidings of points

A point in a central degree `c` of `2Vect_G^ω` has a half-braiding for every function `β` of two
degrees whose coboundary is the twist of `c`: the components exchange the summands, the squares
only relabel and the monoidality cells scale by `β`.

## Main definitions

* `TwistedCentre.pointBraiding`: the half-braiding.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.TwistedCentre

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {c : G} (hc : ∀ g, g * c = c * g)

/-- The exchange of a point in a central degree with an object. -/
def swapApp (x : GradedTwoVect k G) :
    (tensorAssociator k G).tensorObj (point c) x ⟶ (tensorAssociator k G).tensorObj x (point c) :=
  reindex (Equiv.prodComm Unit x.ι) fun p => hc (x.deg p.2)

variable {x x' : GradedTwoVect k G}

/-- The bases of the two sides of a square of the exchange. -/
def swapSquareEquiv (g : x ⟶ x') :
    ((tensorAssociator k G).tensorHom (𝟙 (point c)) g ≫ swapApp hc x').basis ≃
      (swapApp hc x ≫ (tensorAssociator k G).tensorHom g (𝟙 (point c))).basis where
  toFun p := Meet.mk ((), g.src p.fst.2) (p.fst.2, ()) rfl
  invFun q := Meet.mk ((), q.snd.1) ((), g.tgt q.snd.1) rfl
  left_inv p := Meet.ext rfl p.meet
  right_inv q := Meet.ext (Prod.ext rfl (congrArg Prod.fst q.meet).symm) rfl

/-- The bijection of a square keeps sources. -/
theorem swapSquareEquiv_src (g : x ⟶ x') : ∀ p,
    (swapApp hc x ≫ (tensorAssociator k G).tensorHom g (𝟙 (point c))).src
        (swapSquareEquiv hc g p) =
      ((tensorAssociator k G).tensorHom (𝟙 (point c)) g ≫ swapApp hc x').src p :=
  fun _ => rfl

/-- The bijection of a square keeps targets. -/
theorem swapSquareEquiv_tgt (g : x ⟶ x') : ∀ p,
    (swapApp hc x ≫ (tensorAssociator k G).tensorHom g (𝟙 (point c))).tgt
        (swapSquareEquiv hc g p) =
      ((tensorAssociator k G).tensorHom (𝟙 (point c)) g ≫ swapApp hc x').tgt p := fun p =>
  congrArg (Equiv.prodComm Unit x'.ι) p.meet

/-- A square of the exchange. -/
def swapSquare (g : x ⟶ x') :
    (tensorAssociator k G).tensorHom (𝟙 (point c)) g ≫ swapApp hc x' ≅
      swapApp hc x ≫ (tensorAssociator k G).tensorHom g (𝟙 (point c)) :=
  relabel (swapSquareEquiv hc g) (swapSquareEquiv_src hc g) (swapSquareEquiv_tgt hc g)

variable (ω hω) in
/-- The exchange as a strong transformation. -/
def pointTrans : tensorLeftBy (monoidal ω hω).toTensorAssociator (point c) ⟶
    tensorRightBy (monoidal ω hω).toTensorAssociator (point c) where
  app x := swapApp hc x
  naturality g := swapSquare hc g
  naturality_naturality {x y f g} η := by
    change leftMap₂ (S := tensorAssociator k G) (point c) η ▷ swapApp hc y ≫
        (swapSquare hc g).hom =
      (swapSquare hc f).hom ≫
        swapApp hc x ◁ rightMap₂ (S := tensorAssociator k G) η (point c)
    simp only [swapSquare, monoIso_hom]
    refine hom₂_ext fun p q => ?_
    obtain ⟨r, rfl⟩ := (swapSquareEquiv hc g).surjective q
    rw [comp_monoHom_mat, monoHom_comp_mat, Equiv.symm_apply_apply, whiskerRight_mat,
      whiskerLeft_mat]
    obtain ⟨⟨⟨u, b⟩, ⟨v, z⟩⟩, hp⟩ := p
    obtain ⟨⟨⟨u', b'⟩, ⟨v', z'⟩⟩, hr⟩ := r
    simp only [Units.val_one, one_mul, mul_one]
    split_ifs with h₁ h₂ h₂
    · change Hom₂.mat (𝟙 (𝟙 (point c : GradedTwoVect k G))) u u' * η.mat b b' =
        η.mat b b' * Hom₂.mat (𝟙 (𝟙 (point c : GradedTwoVect k G))) () ()
      obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
      simp [id_mat]
    · change Hom₂.mat (𝟙 (𝟙 (point c : GradedTwoVect k G))) u u' * η.mat b b' = 0
      refine mul_eq_zero_of_right _ (η.mat_eq_zero b b' fun e => h₂ ?_)
      exact Prod.ext rfl e.1
    · change 0 = η.mat b b' * Hom₂.mat (𝟙 (𝟙 (point c : GradedTwoVect k G))) () ()
      refine (mul_eq_zero_of_left (η.mat_eq_zero b b' fun e => h₁ ?_) _).symm
      exact Prod.ext rfl ((congrArg Prod.snd hp).symm.trans (e.2.trans (congrArg Prod.snd hr)))
    · rfl
  naturality_id x := by
    change _ ≫ swapApp hc x ◁ (tensor₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 (point c))) ≫
        ((tensorAssociator k G).tensorIdIso x (point c)).hom) =
      (tensor₂ (𝟙 (𝟙 (point c))) (𝟙 (𝟙 x)) ≫
        ((tensorAssociator k G).tensorIdIso (point c) x).hom) ▷ swapApp hc x ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    simp only [swapSquare, id_eq_monoHom, tensorIdIso_eq, monoIso_hom, monoIso_inv, leftUnitor_eq,
      rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr_of_injective
      (injective_src_comp Function.injective_id Function.injective_id) (fun _ => by simp)
  naturality_comp {x y z} f g := by
    change _ ≫ swapApp hc x ◁ (rightComp (S := tensorAssociator k G) f g (point c)).hom =
      (leftComp (S := tensorAssociator k G) (point c) f g).hom ▷ swapApp hc z ≫
      (α_ ((tensorAssociator k G).tensorHom (𝟙 (point c)) f)
          ((tensorAssociator k G).tensorHom (𝟙 (point c)) g) (swapApp hc z)).hom ≫
        (tensorAssociator k G).tensorHom (𝟙 (point c)) f ◁ (swapSquare hc g).hom ≫
          (α_ ((tensorAssociator k G).tensorHom (𝟙 (point c)) f) (swapApp hc y)
              ((tensorAssociator k G).tensorHom g (𝟙 (point c)))).inv ≫
            (swapSquare hc f).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 (point c)) ≫
              (α_ (swapApp hc x) ((tensorAssociator k G).tensorHom f (𝟙 (point c)))
                ((tensorAssociator k G).tensorHom g (𝟙 (point c)))).hom
    simp only [swapSquare, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq, Iso.trans_hom,
      Iso.symm_hom,
      tensorHomIso_hom, Iso.refl_hom, id_eq_monoHom, tensorator_eq, monoIso_hom, monoIso_inv,
      associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight,
      tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-- The bases of the two sides of a monoidality cell of the exchange. -/
def swapMonEquiv (x y : GradedTwoVect k G) :
    ((tensorAssociator k G).assocApp (point c) x y ≫
        swapApp hc ((tensorAssociator k G).tensorObj x y) ≫
        (tensorAssociator k G).assocApp x y (point c)).basis ≃
      ((tensorAssociator k G).tensorHom (swapApp hc x) (𝟙 y) ≫
        (tensorAssociator k G).assocApp x (point c) y ≫
        (tensorAssociator k G).tensorHom (𝟙 x) (swapApp hc y)).basis where
  toFun p := Meet.mk p.fst
    (Meet.mk ((p.fst.1.2, ()), p.fst.2) (p.fst.1.2, ((), p.fst.2)) rfl) rfl
  invFun q := Meet.mk q.fst
    (Meet.mk ((), (q.fst.1.2, q.fst.2)) ((q.fst.1.2, q.fst.2), ()) rfl) rfl
  left_inv _ := injective_src_comp Function.injective_id
    (injective_src_comp Function.injective_id Function.injective_id) rfl
  right_inv _ := injective_src_comp
    (injective_src_tensor Function.injective_id Function.injective_id)
    (injective_src_comp Function.injective_id
      (injective_src_tensor Function.injective_id Function.injective_id)) rfl

/-- The bijection of a monoidality cell keeps sources. -/
theorem swapMonEquiv_src (x y : GradedTwoVect k G) : ∀ p,
    ((tensorAssociator k G).tensorHom (swapApp hc x) (𝟙 y) ≫
        (tensorAssociator k G).assocApp x (point c) y ≫
        (tensorAssociator k G).tensorHom (𝟙 x) (swapApp hc y)).src (swapMonEquiv hc x y p) =
      ((tensorAssociator k G).assocApp (point c) x y ≫
        swapApp hc ((tensorAssociator k G).tensorObj x y) ≫
        (tensorAssociator k G).assocApp x y (point c)).src p :=
  fun _ => rfl

/-- The bijection of a monoidality cell keeps targets. -/
theorem swapMonEquiv_tgt (x y : GradedTwoVect k G) : ∀ p,
    ((tensorAssociator k G).tensorHom (swapApp hc x) (𝟙 y) ≫
        (tensorAssociator k G).assocApp x (point c) y ≫
        (tensorAssociator k G).tensorHom (𝟙 x) (swapApp hc y)).tgt (swapMonEquiv hc x y p) =
      ((tensorAssociator k G).assocApp (point c) x y ≫
        swapApp hc ((tensorAssociator k G).tensorObj x y) ≫
        (tensorAssociator k G).assocApp x y (point c)).tgt p := by
  rintro ⟨⟨⟨⟨u, z⟩, w⟩, ⟨⟨⟨u', zw⟩, r⟩, hr⟩⟩, hp⟩
  obtain rfl : zw = (z, w) := (congrArg Prod.snd hp).symm
  obtain rfl : r = ((z, w), u') := hr.symm
  rfl

variable (β : G → G → kˣ)

/-- A monoidality cell of the exchange. -/
def swapMon (x y : GradedTwoVect k G) :
    MonoidalityCell (tensorAssociator k G) (fun w => swapApp hc w) x y :=
  monoIso (swapMonEquiv hc x y) (fun p => β (x.deg p.fst.1.2) (y.deg p.fst.2))
    (swapMonEquiv_src hc x y) (swapMonEquiv_tgt hc x y)

/-- The monoidality cells scale by `β`. -/
theorem scalesBy_swapMon (x y : GradedTwoVect k G) :
    ScalesBy (swapMon hc β x y).hom fun q => (β (x.deg q.1.2) (y.deg q.2) : k) :=
  ⟨swapMonEquiv hc x y, swapMonEquiv_src hc x y, swapMonEquiv_tgt hc x y, rfl⟩

/-- The monoidality cells are natural in both objects. -/
theorem swapMon_naturality {x y x' y' : GradedTwoVect k G} (g : x ⟶ x') (g' : y ⟶ y') :
    (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom (𝟙 (point c)) g) g' ◁
          (swapMon hc β x' y').hom ≫
        (pasteNat ((tensorAssociator k G).tensorNat (swapSquare hc g) (idNat g'))
          (pasteNat ((tensorAssociator k G).assocNat g (𝟙 (point c)) g')
            ((tensorAssociator k G).tensorNat (idNat g) (swapSquare hc g')))).hom =
      (pasteNat ((tensorAssociator k G).assocNat (𝟙 (point c)) g g')
          (pasteNat (swapSquare hc ((tensorAssociator k G).tensorHom g g'))
            ((tensorAssociator k G).assocNat g g' (𝟙 (point c))))).hom ≫
        (swapMon hc β x y).hom ▷
          (tensorAssociator k G).tensorHom g
            ((tensorAssociator k G).tensorHom g' (𝟙 (point c))) := by
  simp only [swapMon, swapSquare, pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq,
    assocNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr (fun p => ?_) (fun p => ?_)
  · obtain ⟨⟨⟨⟨u, b⟩, b'⟩, ⟨⟨q, r⟩, hq⟩⟩, hp⟩ := p
    exact Meet.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
  · obtain ⟨⟨⟨⟨u, b⟩, b'⟩, ⟨⟨q, r⟩, hq⟩⟩, hp⟩ := p
    obtain rfl : q = ((u, g.tgt b), g'.tgt b') := hp.symm
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    change ((β (x'.deg (g.tgt b)) (y'.deg (g'.tgt b')) : kˣ) : k) =
      ((β (x.deg (g.src b)) (y.deg (g'.src b')) : kˣ) : k)
    rw [g.deg_tgt, g'.deg_tgt]

/-- A component moves the point past the summand. -/
theorem moves_swapApp (x : GradedTwoVect k G) {φ : Unit × x.ι → x.ι × Unit}
    (hφ : φ = fun p => (p.2, p.1)) : Moves (swapApp hc x) φ :=
  fun _ => hφ ▸ rfl

/-- A square only relabels. -/
instance isPlain_swapSquare (g : x ⟶ x') : IsPlain (swapSquare hc g).hom :=
  isPlain_monoIso _ _ _

variable (ω) in
/-- The cocycle law of the exchange. -/
theorem cocycleA_eq_cocycleB
    (hβ : ∀ g g' g'', twist ω c g g' g'' * ((β g (g' * g'') : k) * β g' g'') =
      (β (g * g') g'' : k) * β g g') (x y z : GradedTwoVect k G) :
    cocycleA (pentagonator ω) (fun g => swapSquare hc g) (swapMon hc β) x y z =
      cocycleB (pentagonator ω) (swapMon hc β) x y z := by
  unfold cocycleA cocycleB
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | apply injective_src_tensor
    | apply injective_src_comp
  repeat' with_reducible first
    | exact scalesBy_swapMon hc β _ _
    | exact ScalesBy.inv (scalesBy_pentagonator _ _ _ _)
    | exact scalesBy_pentagonator _ _ _ _
    | exact ScalesBy.symm (scalesBy_swapMon hc β _ _)
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensorRightIso3
    | apply ScalesBy.tensorLeftIso3
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' first
    | exact moves_swapApp hc _ rfl
    | with_reducible apply moves_assocApp
    | with_reducible exact moves_id _
    | with_reducible apply Moves.tensorHom
    | with_reducible apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨⟨u, a⟩, b⟩, d⟩
  simp only [one_mul, mul_one]
  change (ω ![x.deg a, y.deg b, z.deg d, c] : k)⁻¹ * ((ω ![c, x.deg a, y.deg b, z.deg d] : k) *
      ((β (x.deg a) (y.deg b * z.deg d) : k) * (ω ![x.deg a, c, y.deg b, z.deg d] : k)⁻¹)) =
    (β (x.deg a * y.deg b) (z.deg d) : k) * ((ω ![x.deg a, y.deg b, c, z.deg d] : k)⁻¹ *
      ((β (x.deg a) (y.deg b) : k) * (β (y.deg b) (z.deg d) : k)⁻¹))
  have h := hβ (x.deg a) (y.deg b) (z.deg d)
  have e : ∀ g : G, g⁻¹ * c * g = c := fun g => by rw [mul_assoc, ← hc, inv_mul_cancel_left]
  simp only [twist, e] at h
  have := Units.ne_zero (ω ![x.deg a, y.deg b, z.deg d, c])
  have := Units.ne_zero (ω ![x.deg a, y.deg b, c, z.deg d])
  have := Units.ne_zero (ω ![x.deg a, c, y.deg b, z.deg d])
  have := Units.ne_zero (β (y.deg b) (z.deg d))
  field_simp at h ⊢
  linear_combination h

variable (ω hω) in
/-- **The half-braiding of a point in a central degree.** -/
def pointBraiding (hβ : ∀ g g' g'', twist ω c g g' g'' * ((β g (g' * g'') : k) * β g' g'') =
    (β (g * g') g'' : k) * β g g') : TwoHalfBraiding (monoidal ω hω) (point c) where
  braid := pointTrans ω hω hc
  isEquivalence x := by
    obtain ⟨u⟩ := nonempty_comp_transpose_iso (f := swapApp hc x) (Equiv.refl _) (fun _ => rfl)
      (Equiv.prodComm Unit x.ι).injective
    obtain ⟨v⟩ := nonempty_comp_transpose_iso
      (f := GradedTwoVect.transpose (swapApp hc x)) (Equiv.prodComm Unit x.ι) (fun _ => rfl)
      Function.injective_id
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u.symm v, rfl⟩
  monoidality x y := swapMon hc β x y
  monoidality_naturality g g' := swapMon_naturality hc β g g'
  cocycle x y z := cocycleA_eq_cocycleB ω hc β hβ x y z

variable (hβ : ∀ g g' g'', twist ω c g g' g'' * ((β g (g' * g'') : k) * β g' g'') =
    (β (g * g') g'' : k) * β g g')

/-- The scalars at summands of the point's half-braiding are one. -/
theorem summandScalar_pointBraiding (x : GradedTwoVect k G) (z : x.ι) :
    summandScalar (pointBraiding ω hω hc β hβ) x () z = 1 := by
  let h := pointBraiding ω hω hc β hβ
  have hg : Moves (single (pointPlace z (rfl : x.deg z = x.deg z))) fun _ => z := fun _ => rfl
  have h₁ : ScalesBy (appSquare h (single (pointPlace z rfl))).hom fun _ => (1 : k) :=
    ScalesBy.of_isPlain (hη := isPlain_swapSquare hc _) _
  have := ScalesBy.weight_eq (scalesBy_square h hg) h₁
    (Meet.mk ((), ()) ((appEquiv h x).symm ((), z)) (src_appEquiv_symm h x ((), z)).symm)
    (div_ne_zero (summandScalar_ne_zero h x _ _) (summandScalar_ne_zero h _ _ _))
  change summandScalar h x () z / summandScalar h (point (x.deg z)) () () = 1 at this
  rwa [summandScalar_point, div_one] at this

/-- The monoidality scalars of the point's half-braiding are `β`. -/
theorem coeff_pointBraiding (g g' : G) :
    coeff (pointBraiding ω hω hc β hβ) g g' () = β g g' := by
  let h := pointBraiding ω hω hc β hβ
  rw [coeff, summandScalar_pointBraiding hc β hβ ((tensorAssociator k G).tensorObj (point g)
    (point g')) ((), ()), div_one]
  exact ScalesBy.weight_eq (scalesBy_mon h (point g) (point g'))
    (scalesBy_swapMon hc β (point g) (point g'))
    (monPoint h (point g) (point g') (((), ()), ())) (monScalar_ne_zero h _ _ _)

end FarTopology.Fusion.TwistedCentre

end
