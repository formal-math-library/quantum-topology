/-
The normal form of a half-braiding in twisted graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.TopologicalTheories.Fusion.Graded.Monomial
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart

/-!
# Half-braidings of `2Vect_G^ω`, in coordinates

A half-braiding of an object `a` of `2Vect_G^ω` exchanges the summands and permutes those of `a` by
an action `π` of `G`, so that the component at `x` sends `(i, z)` to `(z, π (deg z) i)`.  Its
squares
are ratios of scalars `σ_x (i, z)` and its monoidality cells are a function `C (g, g', i)` of two
degrees, times a ratio of those scalars.  The cocycle law gives the coboundary of `C` in terms of
`ω` and the degree of `i` alone.

## Main definitions and results

* `TwistedCentre.perm`: the action `π`.
* `TwistedCentre.squares_eq`, `monoidality_eq`: the normal forms.
* `TwistedCentre.coeff_cocycle`: the coboundary of `C`.
-/

universe u

open CategoryTheory Bicategory
open FarTopology.Fusion (exists_ends bijective_of_equivalence coeff_ne_zero coeff_eq_of_monoHom_eq)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.TwistedCentre

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a : GradedTwoVect k G} (h : TwoHalfBraiding (monoidal ω hω) a)

/-- A component of the half-braiding, over the associator of `2Vect_G`. -/
def appHom (x : GradedTwoVect k G) :
    (tensorAssociator k G).tensorObj a x ⟶ (tensorAssociator k G).tensorObj x a :=
  h.app x

/-- A square of the half-braiding, over the associator of `2Vect_G`. -/
def appSquare {x x' : GradedTwoVect k G} (g : x ⟶ x') :
    (tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x' ≅
      appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a) :=
  h.squares g

/-- A monoidality cell of the half-braiding, over the associator of `2Vect_G`. -/
def appMon (x y : GradedTwoVect k G) :
    MonoidalityCell (tensorAssociator k G) (appHom h) x y :=
  h.monoidality x y

/-- A component has one basis vector at each summand of either end. -/
theorem bijective_app (x : GradedTwoVect k G) :
    Function.Bijective (appHom h x).src ∧ Function.Bijective (appHom h x).tgt := by
  obtain ⟨e, he⟩ := h.isEquivalence x
  change Function.Bijective (h.braid.app x).src ∧ Function.Bijective (h.braid.app x).tgt
  rw [← he]
  exact bijective_of_equivalence e

/-- The basis of a component, read off the summands it starts at. -/
def appEquiv (x : GradedTwoVect k G) : (appHom h x).basis ≃ a.ι × x.ι :=
  Equiv.ofBijective (appHom h x).src (bijective_app h x).1

/-- The basis vector of a component at a pair of summands starts there. -/
theorem src_appEquiv_symm (x : GradedTwoVect k G) (p : a.ι × x.ι) :
    (appHom h x).src ((appEquiv h x).symm p) = p :=
  (appEquiv h x).apply_symm_apply p

/-! ### The action -/

/-- The summand to which the component at the point `g` sends a summand of `a`. -/
def perm (g : G) (i : a.ι) : a.ι :=
  ((appHom h (point g)).tgt ((appEquiv h (point g : GradedTwoVect k G)).symm (i, ()))).2

/-- A component exchanges the factors and moves that of `a` by the action. -/
theorem app_tgt (x : GradedTwoVect k G) (p : (appHom h x).basis) :
    (appHom h x).tgt p =
      (((appHom h x).src p).2, perm h (x.deg ((appHom h x).src p).2) ((appHom h x).src p).1) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_ends
    (appSquare h (single (pointPlace ((appHom h x).src p).2 rfl)))
    (Meet.mk (((appHom h x).src p).1, ()) p rfl)
  have hc : c.fst = (appEquiv h _).symm (((appHom h x).src p).1, ()) :=
    (appEquiv h _).eq_symm_apply.2 hc₁
  refine hc₂.symm.trans (Prod.ext rfl ?_)
  change c.snd.2 = _
  exact (congrArg Prod.snd c.meet).symm.trans
    (congrArg (fun w => ((appHom h (point (x.deg ((appHom h x).src p).2))).tgt w).2) hc)

/-- Where the basis vector of a component at a pair of summands ends. -/
theorem tgt_appEquiv_symm (x : GradedTwoVect k G) (p : a.ι × x.ι) :
    (appHom h x).tgt ((appEquiv h x).symm p) = (p.2, perm h (x.deg p.2) p.1) :=
  (app_tgt h x _).trans (congrArg (fun q : a.ι × x.ι => (q.2, perm h (x.deg q.2) q.1))
    (src_appEquiv_symm h x p))

/-- The action changes degrees by conjugation. -/
theorem deg_perm (g : G) (i : a.ι) : g * a.deg (perm h g i) = a.deg i * g := by
  have := (appHom h (point g)).deg_tgt ((appEquiv h _).symm (i, ()))
  rw [tgt_appEquiv_symm, src_appEquiv_symm] at this
  exact this

/-- The action is one. -/
theorem perm_mul (g g' : G) (i : a.ι) : perm h (g * g') i = perm h g' (perm h g i) := by
  let X : GradedTwoVect k G := (tensorAssociator k G).tensorObj (point g) (point g')
  obtain ⟨c, hc₁, hc₂⟩ := exists_ends (appMon h (point g) (point g'))
    (Meet.mk ((i, ()), ()) (Meet.mk ((appEquiv h X).symm (i, ((), ())))
      ((appHom h X).tgt ((appEquiv h X).symm (i, ((), ())))) rfl)
      (src_appEquiv_symm h X (i, ((), ()))).symm)
  have hR : ((appHom h X).tgt ((appEquiv h X).symm (i, ((), ())))).2 = perm h (g * g') i := by
    rw [tgt_appEquiv_symm]
    rfl
  have hx : ((appHom h (point g)).src c.fst.1).1 = i := congrArg (fun z => z.1.1) hc₁
  have hy : ((appHom h (point g')).src c.snd.snd.2).1 = perm h g i := by
    have h₁ := congrArg (fun z => z.1.2) c.meet
    have h₂ := congrArg (fun z => z.2.1) c.snd.meet
    refine h₂.symm.trans (h₁.symm.trans ?_)
    change ((appHom h (point g)).tgt c.fst.1).2 = _
    rw [app_tgt h (point g), hx]
    rfl
  refine ((congrArg (fun z => z.2.2) hc₂).trans hR).symm.trans ?_
  change ((appHom h (point g')).tgt c.snd.snd.2).2 = _
  rw [app_tgt h (point g'), hy]
  rfl

/-- The unit acts trivially. -/
theorem perm_one (i : a.ι) : perm h 1 i = i := by
  have h₁ : perm h 1 (perm h 1 i) = perm h 1 i := by rw [← perm_mul, one_mul]
  have h₂ : (appEquiv h (point 1)).symm (perm h 1 i, ()) = (appEquiv h (point 1)).symm (i, ()) :=
    (bijective_app h (point 1)).2.1
      (by rw [tgt_appEquiv_symm, tgt_appEquiv_symm]; exact Prod.ext rfl h₁)
  exact congrArg Prod.fst ((appEquiv h (point 1)).symm.injective h₂)

/-- The action at a degree, as a permutation. -/
def permEquiv (g : G) : a.ι ≃ a.ι where
  toFun := perm h g
  invFun := perm h g⁻¹
  left_inv i := by rw [← perm_mul, mul_inv_cancel, perm_one]
  right_inv i := by rw [← perm_mul, inv_mul_cancel, perm_one]

/-! ### The squares -/

variable {x x' : GradedTwoVect k G}

/-- The bases of the two sides of a square of a half-braiding. -/
def appSquareEquiv (g : x ⟶ x') :
    ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').basis ≃
      (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).basis where
  toFun p := Meet.mk ((appEquiv h x).symm (p.fst.1, g.src p.fst.2))
    (p.fst.2, perm h (x.deg (g.src p.fst.2)) p.fst.1) (by rw [tgt_appEquiv_symm]; rfl)
  invFun q := Meet.mk ((permEquiv h (x.deg (g.src q.snd.1))).symm q.snd.2, q.snd.1)
    ((appEquiv h x').symm ((permEquiv h (x.deg (g.src q.snd.1))).symm q.snd.2, g.tgt q.snd.1))
    (src_appEquiv_symm h x' _).symm
  left_inv p := by
    have h₁ : (permEquiv h (x.deg (g.src p.fst.2))).symm
        (perm h (x.deg (g.src p.fst.2)) p.fst.1) = p.fst.1 :=
      (permEquiv h _).symm_apply_apply _
    refine Meet.ext (Prod.ext h₁ rfl) ((appEquiv h x').symm_apply_eq.2 ?_)
    change ((permEquiv h (x.deg (g.src p.fst.2))).symm (perm h (x.deg (g.src p.fst.2)) p.fst.1),
      g.tgt p.fst.2) = (appHom h x').src p.snd
    rw [h₁]
    exact p.meet
  right_inv q := by
    refine Meet.ext ((appEquiv h x).symm_apply_eq.2 ?_)
      (Prod.ext rfl ((permEquiv h (x.deg (g.src q.snd.1))).apply_symm_apply _))
    have hm := q.meet
    rw [app_tgt h] at hm
    have h₁ : ((appHom h x).src q.fst).2 = g.src q.snd.1 := congrArg Prod.fst hm
    refine Prod.ext ((permEquiv h _).symm_apply_eq.2 ?_) h₁.symm
    exact (congrArg Prod.snd hm).symm.trans (by rw [h₁]; rfl)

/-- The bijection of a square keeps sources. -/
theorem appSquareEquiv_src (g : x ⟶ x') : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).src (appSquareEquiv h g p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').src p :=
  fun _ => src_appEquiv_symm h x _

/-- The bijection of a square keeps targets. -/
theorem appSquareEquiv_tgt (g : x ⟶ x') : ∀ p,
    (appHom h x ≫ (tensorAssociator k G).tensorHom g (𝟙 a)).tgt (appSquareEquiv h g p) =
      ((tensorAssociator k G).tensorHom (𝟙 a) g ≫ appHom h x').tgt p := fun p => by
  change (g.tgt p.fst.2, perm h (x.deg (g.src p.fst.2)) p.fst.1) = (appHom h x').tgt p.snd
  rw [app_tgt, ← p.meet, ← g.deg_tgt p.fst.2]
  rfl

/-- The scalar of the square over a 1-morphism with one basis vector. -/
def squareScalar (i : a.ι) (q : Place x x') : k :=
  (appSquare h (single q)).hom.mat
    (Meet.mk (i, ()) ((appEquiv h x').symm (i, q.1.2)) (src_appEquiv_symm h x' (i, q.1.2)).symm)
    (appSquareEquiv h (single q)
      (Meet.mk (i, ()) ((appEquiv h x').symm (i, q.1.2)) (src_appEquiv_symm h x' (i, q.1.2)).symm))

/-- The squares of a half-braiding are monomial. -/
theorem squares_eq (g : x ⟶ x') :
    (appSquare h g).hom = monoHom (appSquareEquiv h g)
      (fun p => squareScalar h p.fst.1 (place g p.fst.2))
      (appSquareEquiv_src h g) (appSquareEquiv_tgt h g) := by
  ext p q
  let z := g.src p.fst.2
  let w := g.tgt p.fst.2
  let P := place g p.fst.2
  let η : single P ⟶ g := vectorι g p.fst.2
  let p₀ : ((tensorAssociator k G).tensorHom (𝟙 a) (single P) ≫ appHom h x').basis :=
    Meet.mk (p.fst.1, ()) ((appEquiv h x').symm (p.fst.1, w))
      (src_appEquiv_symm h x' (p.fst.1, w)).symm
  have hN : leftMap₂ (S := tensorAssociator k G) a η ▷ appHom h x' ≫ (appSquare h g).hom =
      (appSquare h (single P)).hom ≫ appHom h x ◁ rightMap₂ (S := tensorAssociator k G) η a :=
    h.braid.naturality_naturality η
  have hsnd : p.snd = (appEquiv h x').symm (p.fst.1, w) :=
    (appEquiv h x').eq_symm_apply.2 p.meet.symm
  have h0 := congrArg (fun m => Hom₂.mat m p₀ q) hN
  simp only [comp_mat] at h0
  rw [Finset.sum_eq_single p, Finset.sum_eq_single (appSquareEquiv h (single P) p₀)] at h0
  · rw [whiskerRight_mat, whiskerLeft_mat] at h0
    rw [if_pos (show p₀.snd = p.snd from hsnd.symm)] at h0
    change (Hom₂.mat (𝟙 (𝟙 a)) p.fst.1 p.fst.1 * η.mat () p.fst.2) * _ =
      _ * (if (appEquiv h x).symm (p.fst.1, z) = q.fst then
        η.mat () q.snd.1 * Hom₂.mat (𝟙 (𝟙 a)) (perm h (x.deg z) p.fst.1) q.snd.2 else 0) at h0
    simp only [η, vectorι, Hom₂.mat_mk, if_true, id_mat, one_mul] at h0
    rw [h0]
    change _ = ite (appSquareEquiv h g p = q) _ _
    by_cases he : appSquareEquiv h g p = q
    · subst he
      simp [squareScalar, appSquareEquiv, p₀, z, w, P]
      rfl
    · rw [if_neg he]
      split_ifs with h₁ h₂ h₃
      · exact absurd (Meet.ext h₁ (Prod.ext h₂ h₃)) he
      all_goals simp
  · intro s _ hs
    by_contra hne
    obtain ⟨h₁, -⟩ := (appSquare h (single P)).hom.ends (left_ne_zero_of_mul hne)
    refine hs (Meet.ext ((appEquiv h x).eq_symm_apply.2 h₁.symm) (Prod.ext rfl ?_))
    have hm := congrArg Prod.snd s.meet
    rw [app_tgt h] at hm
    have e₁ : ((appHom h x).src s.fst) = (p.fst.1, z) := h₁.symm
    exact hm.symm.trans (by rw [e₁]; rfl)
  · simp
  · intro r _ hr
    rw [whiskerRight_mat]
    split_ifs with hr'
    · change (Hom₂.mat (𝟙 (𝟙 a)) p.fst.1 r.fst.1 * η.mat () r.fst.2) * _ = 0
      simp only [η, vectorι, Hom₂.mat_mk, id_mat]
      split_ifs with h₁ h₂
      · exact absurd (Meet.ext (Prod.ext h₁.symm h₂.symm) (hr'.symm.trans hsnd.symm)) hr
      all_goals simp
    · simp
  · simp

/-- The scalar of a square does not vanish. -/
theorem squareScalar_ne_zero (i : a.ι) (q : Place x x') : squareScalar h i q ≠ 0 := fun hc =>
  coeff_ne_zero (appSquare h (single q)) (squares_eq h (single q))
    (Meet.mk (i, ()) ((appEquiv h x').symm (i, q.1.2)) (src_appEquiv_symm h x' (i, q.1.2)).symm) hc

/-- The scalar over an identity is one. -/
theorem squareScalar_self (i : a.ι) (z : x.ι) : squareScalar h i ⟨(z, z), rfl⟩ = 1 := by
  have hn : (appSquare h (𝟙 x)).hom ≫ appHom h x ◁
        (tensor₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 a)) ≫ ((tensorAssociator k G).tensorIdIso x a).hom) =
      (tensor₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 x)) ≫ ((tensorAssociator k G).tensorIdIso a x).hom) ▷ appHom h x ≫
        (λ_ (appHom h x)).hom ≫ (ρ_ (appHom h x)).inv :=
    h.braid.naturality_id x
  simp only [squares_eq, id_eq_monoHom, tensorIdIso_eq, monoIso_hom, monoIso_inv, leftUnitor_eq,
    rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk (i, z) ((appEquiv h x).symm (i, z)) (src_appEquiv_symm h x (i, z)).symm)
    (by simp; exact squareScalar_ne_zero h i _)
  simp at this
  exact this

/-- The scalars multiply along composable places. -/
theorem squareScalar_mul {x'' : GradedTwoVect k G} (i : a.ι) (q : Place x x') (r : Place x' x'')
    (hqr : q.1.2 = r.1.1) (s : Place x x'') (hs₁ : s.1.1 = q.1.1) (hs₂ : s.1.2 = r.1.2) :
    squareScalar h i s = squareScalar h i q * squareScalar h i r := by
  have hn : (appSquare h (single q ≫ single r)).hom ≫ appHom h x ◁
        (rightComp (S := tensorAssociator k G) (single q) (single r) a).hom =
      (leftComp (S := tensorAssociator k G) a (single q) (single r)).hom ▷ appHom h x'' ≫
        (α_ _ _ (appHom h x'')).hom ≫
        (tensorAssociator k G).tensorHom (𝟙 a) (single q) ◁ (appSquare h (single r)).hom ≫
        (α_ _ (appHom h x') _).inv ≫
        (appSquare h (single q)).hom ▷ (tensorAssociator k G).tensorHom (single r) (𝟙 a) ≫
        (α_ (appHom h x) _ _).hom :=
    h.braid.naturality_comp (single q) (single r)
  simp only [squares_eq, HigherFusion.rightComp_eq, HigherFusion.leftComp_eq, Iso.trans_hom,
    Iso.symm_hom, tensorHomIso_hom,
    Iso.refl_hom, id_eq_monoHom, tensorator_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk (i, Meet.mk () () hqr) ((appEquiv h x'').symm (i, r.1.2))
      (src_appEquiv_symm h x'' (i, r.1.2)).symm)
    (by simp; exact squareScalar_ne_zero (x := x) (x' := x'') h i _)
  simp at this
  obtain ⟨⟨s₁, s₂⟩, hs⟩ := s
  dsimp only at hs₁ hs₂
  subst hs₁ hs₂
  exact this.trans (mul_comm _ _)

/-! ### The monoidality cells -/

variable (x) (y : GradedTwoVect k G)

/-- The source of a monoidality cell. -/
abbrev monSource :=
  (tensorAssociator k G).assocApp a x y ≫ appHom h ((tensorAssociator k G).tensorObj x y) ≫
    (tensorAssociator k G).assocApp x y a

/-- The target of a monoidality cell. -/
abbrev monTarget :=
  (tensorAssociator k G).tensorHom (appHom h x) (𝟙 y) ≫ (tensorAssociator k G).assocApp x a y ≫
    (tensorAssociator k G).tensorHom (𝟙 x) (appHom h y)

/-- The source of a monoidality cell has one basis vector at each summand. -/
theorem injective_monSource : Function.Injective (monSource h x y).src :=
  injective_src_comp Function.injective_id
    (injective_src_comp (bijective_app h _).1.1 Function.injective_id)

/-- A tensor product of 1-morphisms with one basis vector at each summand has one at each. -/
theorem injective_src_tensor {A A' B B' : GradedTwoVect k G} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : Function.Injective f.src) (hg : Function.Injective g.src) :
    Function.Injective ((tensorAssociator k G).tensorHom f g).src :=
  fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))

/-- The target of a monoidality cell has one basis vector at each summand. -/
theorem injective_monTarget : Function.Injective (monTarget h x y).src :=
  injective_src_comp (injective_src_tensor (bijective_app h x).1.1 Function.injective_id)
    (injective_src_comp Function.injective_id
      (injective_src_tensor Function.injective_id (bijective_app h y).1.1))

/-- The basis vector at a summand of the source of a monoidality cell. -/
def monPoint (q : (a.ι × x.ι) × y.ι) : (monSource h x y).basis :=
  Meet.mk q (Meet.mk ((appEquiv h _).symm (q.1.1, q.1.2, q.2))
    ((q.1.2, q.2), perm h (x.deg q.1.2 * y.deg q.2) q.1.1) (tgt_appEquiv_symm h _ _))
    (src_appEquiv_symm h _ _).symm

/-- The bases of the two sides of a monoidality cell. -/
def monEquiv : (monSource h x y).basis ≃ (monTarget h x y).basis where
  toFun p := Meet.mk ((appEquiv h x).symm p.fst.1, p.fst.2)
    (Meet.mk ((p.fst.1.2, perm h (x.deg p.fst.1.2) p.fst.1.1), p.fst.2)
      (p.fst.1.2, (appEquiv h y).symm (perm h (x.deg p.fst.1.2) p.fst.1.1, p.fst.2))
      (Prod.ext rfl (src_appEquiv_symm h y _).symm))
    (Prod.ext (tgt_appEquiv_symm h x p.fst.1) rfl)
  invFun q := monPoint h x y ((appHom h x).src q.fst.1, q.fst.2)
  left_inv _ := injective_monSource h x y (Prod.ext (src_appEquiv_symm h x _) rfl)
  right_inv q := injective_monTarget h x y
    (Prod.ext (congrArg (appHom h x).src ((appEquiv h x).symm_apply_apply q.fst.1)) rfl)

/-- The bijection of a monoidality cell keeps sources. -/
theorem monEquiv_src : ∀ p,
    (monTarget h x y).src (monEquiv h x y p) = (monSource h x y).src p :=
  fun _ => Prod.ext (src_appEquiv_symm h x _) rfl

/-- The bijection of a monoidality cell keeps targets. -/
theorem monEquiv_tgt : ∀ p,
    (monTarget h x y).tgt (monEquiv h x y p) = (monSource h x y).tgt p := fun p => by
  rw [show p = monPoint h x y p.fst from injective_monSource h x y rfl]
  refine Prod.ext rfl ((tgt_appEquiv_symm h y _).trans ?_)
  change (p.fst.2, perm h (y.deg p.fst.2) (perm h (x.deg p.fst.1.2) p.fst.1.1)) =
    (p.fst.2, perm h (x.deg p.fst.1.2 * y.deg p.fst.2) p.fst.1.1)
  rw [perm_mul]

/-- The scalar of a monoidality cell. -/
def monScalar (q : (a.ι × x.ι) × y.ι) : k :=
  (appMon h x y).hom.mat (monPoint h x y q) (monEquiv h x y (monPoint h x y q))

/-- The monoidality cells are monomial. -/
theorem monHom_eq :
    (appMon h x y).hom = monoHom (f := monSource h x y) (g := monTarget h x y)
      (monEquiv h x y) (fun p => monScalar h x y p.fst) (monEquiv_src h x y)
      (monEquiv_tgt h x y) := by
  refine (eq_monoHom_of_injective (monEquiv h x y) (monEquiv_src h x y) (monEquiv_tgt h x y)
    (injective_monTarget h x y) _).trans (monoHom_congr (fun _ => rfl) fun p => ?_)
  conv_lhs => rw [injective_monSource h x y (a₁ := p) (a₂ := monPoint h x y p.fst) rfl]
  rfl

/-- The scalar of a monoidality cell does not vanish. -/
theorem monScalar_ne_zero (q : (a.ι × x.ι) × y.ι) : monScalar h x y q ≠ 0 :=
  coeff_ne_zero (appMon h x y) (monHom_eq h x y) (monPoint h x y q)

variable {x y}

/-- A pair of places is a place of the tensor product. -/
abbrev pairPlace {y' : GradedTwoVect k G} (q : Place x x') (r : Place y y') :
    Place ((tensorAssociator k G).tensorObj x y) ((tensorAssociator k G).tensorObj x' y') :=
  ⟨((q.1.1, r.1.1), (q.1.2, r.1.2)), congrArg₂ (· * ·) q.2 r.2⟩

/-- The monoidality cells are natural in both objects, in coordinates. -/
theorem monScalar_natural {y' : GradedTwoVect k G} (i : a.ι) (q : Place x x') (r : Place y y') :
    monScalar h x' y' ((i, q.1.2), r.1.2) *
        (squareScalar h i q * squareScalar h (perm h (x.deg q.1.1) i) r) =
      squareScalar h i (pairPlace q r) * monScalar h x y ((i, q.1.1), r.1.1) := by
  have hn : (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom (𝟙 a) (single q))
          (single r) ◁ (appMon h x' y').hom ≫
        (pasteNat ((tensorAssociator k G).tensorNat (appSquare h (single q)) (idNat (single r)))
          (pasteNat ((tensorAssociator k G).assocNat (single q) (𝟙 a) (single r))
            ((tensorAssociator k G).tensorNat (idNat (single q))
              (appSquare h (single r))))).hom =
      (pasteNat ((tensorAssociator k G).assocNat (𝟙 a) (single q) (single r))
          (pasteNat (appSquare h ((tensorAssociator k G).tensorHom (single q) (single r)))
            ((tensorAssociator k G).assocNat (single q) (single r) (𝟙 a)))).hom ≫
        (appMon h x y).hom ▷ (tensorAssociator k G).tensorHom (single q)
          ((tensorAssociator k G).tensorHom (single r) (𝟙 a)) :=
    h.monoidality_naturality (single q) (single r)
  simp only [squares_eq, monHom_eq, pasteNat, TensorAssociator.tensorNat, idNat,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv,
    associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight,
    tensor₂_monoHom, monoHom_comp] at hn
  have := coeff_eq_of_monoHom_eq hn
    (Meet.mk ((i, ()), ()) (monPoint h x' y' ((i, q.1.2), r.1.2)) rfl)
    (by simp; exact ⟨monScalar_ne_zero h x' y' _,
      squareScalar_ne_zero (x := x) (x' := x') h i _,
      squareScalar_ne_zero (x := y) (x' := y') h _ _⟩)
  simp at this
  exact this

/-- The scalar at a summand, from the point in its degree. -/
def summandScalar (x : GradedTwoVect k G) (i : a.ι) (z : x.ι) : k :=
  squareScalar h i (pointPlace z rfl)

/-- The scalar at a summand does not vanish. -/
theorem summandScalar_ne_zero (x : GradedTwoVect k G) (i : a.ι) (z : x.ι) :
    summandScalar h x i z ≠ 0 :=
  squareScalar_ne_zero h i _

/-- The squares are ratios of the scalars at summands. -/
theorem squareScalar_eq (i : a.ι) (q : Place x x') :
    squareScalar h i q = summandScalar h x' i q.1.2 / summandScalar h x i q.1.1 := by
  rw [eq_div_iff (summandScalar_ne_zero h x i q.1.1), mul_comm]
  obtain ⟨⟨z, w⟩, hq⟩ := q
  refine (squareScalar_mul h i (pointPlace z rfl) ⟨(z, w), hq⟩ rfl
    ⟨((), w), hq⟩ rfl rfl).symm.trans ?_
  have key : ∀ (d : G) (hd : x'.deg w = d),
      squareScalar h i (pointPlace w hd) = summandScalar h x' i w := by
    rintro d rfl
    rfl
  exact key _ hq

/-- The scalar of the monoidality cell at two degrees. -/
def coeff (g g' : G) (i : a.ι) : k :=
  monScalar h (point g) (point g') ((i, ()), ()) /
    summandScalar h ((tensorAssociator k G).tensorObj (point g) (point g')) i ((), ())

/-- The scalar at two degrees does not vanish. -/
theorem coeff_ne_zero' (g g' : G) (i : a.ι) : coeff h g g' i ≠ 0 :=
  div_ne_zero (monScalar_ne_zero h _ _ _) (summandScalar_ne_zero h _ _ _)

/-- The scalars of the monoidality cells. -/
theorem monScalar_eq (i : a.ι) (z : x.ι) (w : y.ι) :
    monScalar h x y ((i, z), w) = coeff h (x.deg z) (y.deg w) i *
      summandScalar h ((tensorAssociator k G).tensorObj x y) i (z, w) /
        (summandScalar h x i z * summandScalar h y (perm h (x.deg z) i) w) := by
  have hm := monScalar_natural h i (pointPlace z rfl) (pointPlace w rfl)
  have hs := squareScalar_eq h i (pairPlace (pointPlace z rfl) (pointPlace w rfl))
  rw [eq_div_iff (mul_ne_zero (summandScalar_ne_zero h x i z)
    (summandScalar_ne_zero h y _ w))]
  refine hm.trans ?_
  rw [hs, coeff]
  simp only [pointPlace]
  ring

/-! ### The cocycle law -/

/-- The scalar at the summand of a point is one. -/
theorem summandScalar_point (g : G) (i : a.ι) : summandScalar h (point g) i () = 1 :=
  squareScalar_self h i (x := point g) ()

/-- The square over a 1-morphism with one basis vector at each summand scales by a ratio. -/
theorem scalesBy_square {g : x ⟶ x'} {φ : x.ι → x'.ι} (hg : Moves g φ) :
    ScalesBy (appSquare h g).hom fun p : a.ι × x.ι =>
      summandScalar h x' p.1 (φ p.2) / summandScalar h x p.1 p.2 :=
  ⟨appSquareEquiv h g, appSquareEquiv_src h g, appSquareEquiv_tgt h g,
    (squares_eq h g).trans (monoHom_congr (fun _ => rfl) fun p => by
      rw [squareScalar_eq]
      exact congrArg (fun w => summandScalar h x' p.fst.1 w / _) (hg p.fst.2))⟩

/-- A monoidality cell scales by its scalars. -/
theorem scalesBy_mon (x y : GradedTwoVect k G) :
    ScalesBy (appMon h x y).hom (monScalar h x y) :=
  ⟨monEquiv h x y, monEquiv_src h x y, monEquiv_tgt h x y, monHom_eq h x y⟩

/-- The pentagonator scales by the twist. -/
theorem scalesBy_pentagonator (A B D E : GradedTwoVect k G) :
    ScalesBy ((pentagonator ω).app A B D E).hom fun p => (ω (quadDeg A B D E p) : k) :=
  ⟨pentagonEquiv A B D E, pentagonEquiv_src A B D E, pentagonEquiv_tgt A B D E, rfl⟩

/-- A component moves summands by the action. -/
theorem moves_app (x : GradedTwoVect k G) {φ : a.ι × x.ι → x.ι × a.ι}
    (hφ : φ = fun p => (p.2, perm h (x.deg p.2) p.1)) :
    Moves (appHom h x) φ :=
  fun b => hφ ▸ app_tgt h x b

variable (ω) in
/-- The ratio of twists by which the scalars at two degrees fail to be a cocycle, at a summand of
degree `d`. -/
def twist (d g g' g'' : G) : k :=
  (ω ![d, g, g', g''] : k) * (ω ![g, g', (g * g')⁻¹ * d * (g * g'), g''] : k) /
    ((ω ![g, g', g'', (g * g' * g'')⁻¹ * d * (g * g' * g'')] : k) *
      (ω ![g, g⁻¹ * d * g, g', g''] : k))

/-- The degree of a moved summand. -/
theorem deg_perm' (g : G) (i : a.ι) : a.deg (perm h g i) = g⁻¹ * a.deg i * g := by
  rw [mul_assoc, ← deg_perm, inv_mul_cancel_left]

/-- **The cocycle law in coordinates.**  The coboundary of the scalars at two degrees depends on
the degree of the summand alone. -/
theorem coeff_cocycle (g g' g'' : G) (i : a.ι) :
    twist ω (a.deg i) g g' g'' * (coeff h g (g' * g'') i * coeff h g' g'' (perm h g i)) =
      coeff h (g * g') g'' i * coeff h g g' i := by
  let X : GradedTwoVect k G := point g
  let Y : GradedTwoVect k G := point g'
  let Z : GradedTwoVect k G := point g''
  let S := tensorAssociator k G
  let π := pentagonator (k := k) ω
  have hT : Moves (S.tensorHom (S.assocApp a X Y) (𝟙 Z))
      (fun q : ((a.ι × X.ι) × Y.ι) × Z.ι => ((q.1.1.1, (q.1.1.2, q.1.2)), q.2)) :=
    (moves_assocApp a X Y rfl).tensorHom (moves_id Z) rfl
  have hA₀ : Moves (S.assocApp a (S.tensorObj X Y) Z)
      (fun q : (a.ι × (X.ι × Y.ι)) × Z.ι => (q.1.1, (q.1.2, q.2))) := moves_assocApp _ _ _ rfl
  have hh := moves_app h (S.tensorObj (S.tensorObj X Y) Z) rfl
  have hA₁ : Moves (S.assocApp (S.tensorObj a X) Y Z)
      (fun q : ((a.ι × X.ι) × Y.ι) × Z.ι => (q.1.1, (q.1.2, q.2))) := moves_assocApp _ _ _ rfl
  have hx : Moves (S.tensorHom (S.tensorHom (appHom h X) (𝟙 Y)) (𝟙 Z))
      (fun q : ((a.ι × X.ι) × Y.ι) × Z.ι =>
        (((q.1.1.2, perm h (X.deg q.1.1.2) q.1.1.1), q.1.2), q.2)) :=
    ((moves_app h X rfl).tensorHom (moves_id Y) rfl).tensorHom (moves_id Z) rfl
  have hxy : Moves (S.tensorHom (appHom h (S.tensorObj X Y)) (𝟙 Z))
      (fun q : (a.ι × (X.ι × Y.ι)) × Z.ι =>
        ((q.1.2, perm h ((S.tensorObj X Y).deg q.1.2) q.1.1), q.2)) :=
    (moves_app h (S.tensorObj X Y) rfl).tensorHom (moves_id Z) rfl
  have hA₂ : Moves (S.assocApp (S.tensorObj X Y) a Z)
      (fun q : ((X.ι × Y.ι) × a.ι) × Z.ι => (q.1.1, (q.1.2, q.2))) := moves_assocApp _ _ _ rfl
  have hA₃ : Moves (S.tensorHom (S.assocApp X a Y) (𝟙 Z))
      (fun q : ((X.ι × a.ι) × Y.ι) × Z.ι => ((q.1.1.1, (q.1.1.2, q.1.2)), q.2)) :=
    (moves_assocApp X a Y rfl).tensorHom (moves_id Z) rfl
  have hA₄ : Moves (S.assocApp X (S.tensorObj a Y) Z)
      (fun q : (X.ι × (a.ι × Y.ι)) × Z.ι => (q.1.1, (q.1.2, q.2))) := moves_assocApp _ _ _ rfl
  have hM : Moves (S.assocApp X Y Z)
      (fun q : (X.ι × Y.ι) × Z.ι => (q.1.1, (q.1.2, q.2))) := moves_assocApp _ _ _ rfl
  have hA : ScalesBy (cocycleA π (fun g => appSquare h g) (appMon h) X Y Z) fun q =>
      (1 : k) * ((1 : k) * (((ω ![g, g', g'', a.deg (perm h (g * g' * g'') q.1.1.1)] : k))⁻¹ *
        ((1 : k) * ((summandScalar h (S.tensorObj X (S.tensorObj Y Z)) q.1.1.1 ((), ((), ())) /
          summandScalar h (S.tensorObj (S.tensorObj X Y) Z) q.1.1.1 (((), ()), ()))⁻¹ *
        ((1 : k) * ((ω ![a.deg q.1.1.1, g, g', g''] : k) *
        ((1 : k) * (monScalar h X (S.tensorObj Y Z) ((q.1.1.1, ()), ((), ())) *
        ((1 : k) * ((1 : k) *
        ((1 : k) * (((ω ![g, a.deg (perm h g q.1.1.1), g', g''] : k))⁻¹ *
        ((1 : k) * 1))))))))))))) := by
    apply ScalesBy.congr
    case h =>
      unfold cocycleA
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ScalesBy.of_isPlain _
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((scalesBy_pentagonator X Y Z a).inv.whiskerLeft _
        (hT.comp (hA₀.comp hh)))
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((((scalesBy_square h hM).inv).whiskerLeft _ (hT.comp hA₀)).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((scalesBy_pentagonator a X Y Z).whiskerRight _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((scalesBy_mon h X (S.tensorObj Y Z)).whiskerLeft _ hA₁).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((ScalesBy.of_isPlain (S.assocNat (appHom h X) (𝟙 Y) (𝟙 Z) ≪≫ whiskerLeftIso _
          (S.tensorHomIso (Iso.refl (appHom h X)) (S.tensorIdIso Y Z))).inv).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((scalesBy_pentagonator X a Y Z).inv.whiskerLeft _ hx).whiskerRight
        _)
      exact ScalesBy.of_isPlain (𝟙 _)
    case hw => exact fun q => rfl
  have hB : ScalesBy (cocycleB π (appMon h) X Y Z) fun q =>
      (1 : k) * ((1 : k) * (monScalar h (S.tensorObj X Y) Z ((q.1.1.1, ((), ())), ()) *
        ((1 : k) * ((1 : k) *
        ((1 : k) * ((ω ![g, g', a.deg (perm h (g * g') q.1.1.1), g''] : k)⁻¹ *
        ((1 : k) * (monScalar h X Y ((q.1.1.1, ()), ()) *
        ((1 : k) * ((1 : k) *
        ((1 : k) * ((monScalar h Y Z ((perm h g q.1.1.1, ()), ()))⁻¹ *
        ((1 : k) * 1))))))))))))) := by
    apply ScalesBy.congr
    case h =>
      unfold cocycleB
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ScalesBy.of_isPlain _
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((scalesBy_mon h (S.tensorObj X Y) Z).whiskerLeft _ hT).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((ScalesBy.of_isPlain (whiskerRightIso (S.tensorHomIso (S.tensorIdIso X Y).symm
          (Iso.refl (appHom h Z))) _ ≪≫ S.assocNat (𝟙 X) (𝟙 Y) (appHom h Z)).hom).whiskerLeft _
        (hT.comp (hxy.comp hA₂)))
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((scalesBy_pentagonator X Y a Z).inv.whiskerLeft _ (hT.comp hxy)).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((scalesBy_mon h X Y).tensorRightIso3 Z).whiskerRight
        _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact (((ScalesBy.of_isPlain (S.assocNat (𝟙 X) (appHom h Y) (𝟙 Z)).hom).whiskerLeft _
        (hx.comp hA₃)).whiskerRight _)
      with_reducible apply ScalesBy.bicategoricalComp
      case hc => infer_instance
      · exact ((((scalesBy_mon h Y Z).symm).tensorLeftIso3 X).whiskerLeft _
        (hx.comp (hA₃.comp hA₄)))
      exact ScalesBy.of_isPlain (𝟙 _)
    case hw => exact fun q => rfl
  rw [show cocycleA π (fun g => appSquare h g) (appMon h) X Y Z = cocycleB π (appMon h) X Y Z from
    h.cocycle X Y Z] at hA
  let p : (S.tensorHom (S.assocApp a X Y) (𝟙 Z) ≫ S.assocApp a (S.tensorObj X Y) Z ≫
      appHom h (S.tensorObj (S.tensorObj X Y) Z) ≫ S.assocApp (S.tensorObj X Y) Z a ≫
      S.assocApp X Y (S.tensorObj Z a)).basis :=
    Meet.mk (((i, ()), ()), ()) (Meet.mk ((i, ((), ())), ()) (Meet.mk
      ((appEquiv h _).symm (i, (((), ()), ())))
      (Meet.mk ((((), ()), ()), perm h (g * g' * g'') i)
        (((), ()), ((), perm h (g * g' * g'') i)) rfl)
      (tgt_appEquiv_symm h _ _)) (src_appEquiv_symm h _ _).symm) rfl
  have hm := ScalesBy.weight_eq hA hB p (by
    simp only [one_mul, mul_one]
    exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (mul_ne_zero
      (inv_ne_zero (div_ne_zero (summandScalar_ne_zero h _ _ _) (summandScalar_ne_zero h _ _ _)))
      (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (monScalar_ne_zero h _ _ _)
        (inv_ne_zero (Units.ne_zero _))))))
  simp only [one_mul, mul_one, deg_perm'] at hm
  change (ω ![g, g', g'', (g * g' * g'')⁻¹ * a.deg i * (g * g' * g'')] : k)⁻¹ *
      ((summandScalar h (S.tensorObj X (S.tensorObj Y Z)) i ((), ((), ())) /
        summandScalar h (S.tensorObj (S.tensorObj X Y) Z) i (((), ()), ()))⁻¹ *
      ((ω ![a.deg i, g, g', g''] : k) *
      (monScalar h X (S.tensorObj Y Z) ((i, ()), ((), ())) *
        (ω ![g, g⁻¹ * a.deg i * g, g', g''] : k)⁻¹))) =
    monScalar h (S.tensorObj X Y) Z ((i, ((), ())), ()) *
      ((ω ![g, g', (g * g')⁻¹ * a.deg i * (g * g'), g''] : k)⁻¹ *
      (monScalar h X Y ((i, ()), ()) * (monScalar h Y Z ((perm h g i, ()), ()))⁻¹)) at hm
  rw [monScalar_eq h (x := X) (y := S.tensorObj Y Z) i () ((), ()),
    monScalar_eq h (x := S.tensorObj X Y) (y := Z) i ((), ()) (),
    monScalar_eq h (x := X) (y := Y) i () (),
    monScalar_eq h (x := Y) (y := Z) (perm h g i) () ()] at hm
  have n₁ := summandScalar_ne_zero h (S.tensorObj (S.tensorObj X Y) Z) i (((), ()), ())
  have n₂ := summandScalar_ne_zero h (S.tensorObj X (S.tensorObj Y Z)) i ((), ((), ()))
  have n₃ := summandScalar_ne_zero h (S.tensorObj Y Z) (perm h g i) ((), ())
  have n₄ := summandScalar_ne_zero h (S.tensorObj X Y) i ((), ())
  have c₁ := coeff_ne_zero' h g' g'' (perm h g i)
  have u₁ := Units.ne_zero (ω ![g, g', g'', (g * g' * g'')⁻¹ * a.deg i * (g * g' * g'')])
  have u₂ := Units.ne_zero (ω ![g, g⁻¹ * a.deg i * g, g', g''])
  have u₃ := Units.ne_zero (ω ![g, g', (g * g')⁻¹ * a.deg i * (g * g'), g''])
  change _ * (_ * (_ * ((coeff h g (g' * g'') i *
      summandScalar h (S.tensorObj X (S.tensorObj Y Z)) i ((), ((), ())) /
        (summandScalar h (point g) i () *
          summandScalar h (S.tensorObj Y Z) (perm h g i) ((), ()))) * _))) =
    coeff h (g * g') g'' i * summandScalar h (S.tensorObj (S.tensorObj X Y) Z) i (((), ()), ()) /
        (summandScalar h (S.tensorObj X Y) i ((), ()) *
          summandScalar h (point g'') (perm h (g * g') i) ()) *
      (_ * (coeff h g g' i * summandScalar h (S.tensorObj X Y) i ((), ()) /
          (summandScalar h (point g) i () * summandScalar h (point g') (perm h g i) ()) *
        (coeff h g' g'' (perm h g i) * summandScalar h (S.tensorObj Y Z) (perm h g i) ((), ()) /
          (summandScalar h (point g') (perm h g i) () *
            summandScalar h (point g'') (perm h g' (perm h g i)) ()))⁻¹)) at hm
  simp only [summandScalar_point, one_mul, mul_one] at hm
  rw [twist]
  field_simp at hm ⊢
  linear_combination hm

end FarTopology.Fusion.TwistedCentre

end
