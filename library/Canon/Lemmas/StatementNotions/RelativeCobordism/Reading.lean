/-
The presented ribbon category read in the category of Kirby tangles.
-/
import Canon.Lemmas.Kirby.Handlebody.Twist
import Canon.Lemmas.StatementNotions.RelativeCobordism.SelfDual

/-!
# The presented ribbon category read in the category of Kirby tangles

A strand of a Kirby tangle is its own dual and its curls on the two sides agree, so the ribbon
category presented by crossings, cups and caps has a functor to the category of Kirby tangles,
which forgets the directions of the strands.  Its value on a word is the row of the ends of the
word.  The tensor products, the braidings and the twists of words are read as the juxtapositions,
the crossings and the curls of bundles; these statements are heterogeneous equalities, since the
length of a concatenation is a sum in another form.

## Main definitions

* `StatementNotions.KirbyReading.reading`: the functor.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions.KirbyReading

attribute [local instance] strandPairing

/-! ### Heterogeneous equalities between classes of diagrams -/

/-- The identities of equal rows of ends. -/
theorem id_heq {A A' : KirbyTangleCat} (hA : A = A') : HEq (𝟙 A) (𝟙 A') := by
  subst hA
  rfl

/-- The crossings of equal bundles. -/
theorem braiding_heq {A A' B B' : KirbyTangleCat} (hA : A = A') (hB : B = B') :
    HEq (β_ A B).hom (β_ A' B').hom := by
  subst hA hB
  rfl

/-- Juxtapositions of heterogeneously equal classes. -/
theorem tensorHom_heq {A A' B B' V V' W W' : KirbyTangleCat} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : V ⟶ W} {g' : V' ⟶ W'} (hA : A = A') (hB : B = B') (hV : V = V') (hW : W = W')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst hA hB hV hW hf hg
  rfl

/-- The curls of equal bundles. -/
theorem bundleTwist_heq (b : Bool) {A A' : KirbyTangleCat} (hA : A = A') :
    HEq (bundleTwist b A) (bundleTwist b A') := by
  subst hA
  rfl

/-! ### The functor -/

/-- A tensor product of strands is the row of their ends. -/
theorem listObj_strand (v : List Bool) :
    listObj (fun _ : Bool => strand) v = KirbyTangleCat.mk v.length := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    rw [listObj, ih]
    exact congrArg KirbyTangleCat.mk (Nat.add_comm 1 v.length)

/-- The functor that reads the presented ribbon category in the category of Kirby tangles: a word
is sent to the row of its ends, the crossings, cups and caps to the same ones without directions. -/
def reading : RibbonCat ⥤ KirbyTangleCat :=
  (SelfDual.functor curlRight_eq_curlLeft).copyObj
    (fun v => KirbyTangleCat.mk (List.length v.as.as)) fun v => eqToIso (listObj_strand v.as.as)

/-- The reading of a morphism, up to the names of the rows of ends. -/
theorem reading_map_heq {v w : RibbonCat} (f : v ⟶ w) :
    HEq (reading.map f) ((SelfDual.functor curlRight_eq_curlLeft).map f) :=
  (eqToHom_comp_heq_iff _ _ (listObj_strand v.as.as).symm).2
    ((comp_eqToHom_heq_iff _ _ (listObj_strand w.as.as)).2 HEq.rfl)

/-- The reading of a concatenation of words. -/
theorem reading_obj_tensor (v w : RibbonCat) :
    reading.obj (v ⊗ w) = reading.obj v ⊗ reading.obj w :=
  congrArg KirbyTangleCat.mk List.length_append

/-- The comparison of the strands of a concatenation with those of its two parts is an equality
of rows. -/
theorem appIso_strand (v w : List Bool) :
    ∃ h, appIso (fun _ : Bool => strand) v w = eqToIso h := by
  induction v with
  | nil => exact ⟨(congrArg KirbyTangleCat.mk (Nat.zero_add _)).symm, rfl⟩
  | cons s v ih =>
    obtain ⟨h, e⟩ := ih
    rw [appIso_cons, e]
    refine ⟨?_, ?_⟩
    · exact (congrArg (strand ⊗ ·) h).trans (congrArg KirbyTangleCat.mk (Nat.add_assoc _ _ _)).symm
    · ext
      rw [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, whiskerLeft_eqToHom]
      exact eqToHom_trans _ (congrArg KirbyTangleCat.mk (Nat.add_assoc _ _ _)).symm

/-- A morphism between the values of the functor that is conjugated by the comparisons of strands
is the given one up to the names of the rows. -/
theorem appIso_conj_heq (v w v' w' : List Bool)
    (f : listObj (fun _ : Bool => strand) v ⊗ listObj (fun _ : Bool => strand) w ⟶
      listObj (fun _ : Bool => strand) v' ⊗ listObj (fun _ : Bool => strand) w') :
    HEq ((appIso (fun _ : Bool => strand) v w).hom ≫ f ≫
      (appIso (fun _ : Bool => strand) v' w').inv) f := by
  obtain ⟨h₁, e₁⟩ := appIso_strand v w
  obtain ⟨h₂, e₂⟩ := appIso_strand v' w'
  rw [e₁, e₂, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Strands on the left of a tangle are read as strands. -/
theorem reading_whiskerLeft (u : RibbonCat) {v w : RibbonCat} (f : v ⟶ w) :
    HEq (reading.map (u ◁ f)) (reading.obj u ◁ reading.map f) := by
  refine (reading_map_heq _).trans ?_
  rw [Functor.Monoidal.map_whiskerLeft]
  exact (appIso_conj_heq u.as.as v.as.as u.as.as w.as.as _).trans
    (whiskerLeft_heq (listObj_strand _) (listObj_strand _) (listObj_strand _)
      (reading_map_heq f).symm)

/-- Strands on the right of a tangle are read as strands. -/
theorem reading_whiskerRight {v w : RibbonCat} (f : v ⟶ w) (u : RibbonCat) :
    HEq (reading.map (f ▷ u)) (reading.map f ▷ reading.obj u) := by
  refine (reading_map_heq _).trans ?_
  rw [Functor.Monoidal.map_whiskerRight]
  exact (appIso_conj_heq v.as.as u.as.as w.as.as u.as.as _).trans
    (whiskerRight_heq (listObj_strand _) (listObj_strand _) (listObj_strand _)
      (reading_map_heq f).symm)

/-- Tangles side by side are read side by side. -/
theorem reading_tensorHom {v w v' w' : RibbonCat} (f : v ⟶ w) (g : v' ⟶ w') :
    HEq (reading.map (f ⊗ₘ g)) (reading.map f ⊗ₘ reading.map g) := by
  rw [tensorHom_def, tensorHom_def, Functor.map_comp]
  exact comp_heq_comp (reading_obj_tensor _ _) (reading_obj_tensor _ _) (reading_obj_tensor _ _)
    (reading_whiskerRight f _) (reading_whiskerLeft _ g)

/-- The crossings of words are read as the crossings of bundles. -/
theorem reading_braiding (v w : RibbonCat) :
    HEq (reading.map (β_ v w).hom) (β_ (reading.obj v) (reading.obj w)).hom := by
  refine (reading_map_heq _).trans ?_
  rw [Functor.map_braiding]
  exact (appIso_conj_heq v.as.as w.as.as w.as.as v.as.as _).trans
    (braiding_heq (listObj_strand _) (listObj_strand _))

/-! ### Values on the generators -/

/-- Crossings are read as crossings. -/
theorem reading_X_hom (s t : Bool) :
    reading.map (RibbonCat.X s t).hom = homMk (KirbyDiagram.crossing 1 1) := by
  refine eq_of_heq ((reading_map_heq _).trans
    ((heq_of_eq (SelfDual.map_cross_true strand s t)).trans ?_))
  rw [rightUnitor_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Opposite crossings are read as opposite crossings. -/
theorem reading_X_inv (s t : Bool) :
    reading.map (RibbonCat.X s t).inv = homMk (KirbyDiagram.crossingInv 1 1) := by
  refine eq_of_heq ((reading_map_heq _).trans
    ((heq_of_eq (SelfDual.map_cross_false strand t s)).trans ?_))
  rw [rightUnitor_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Minima are read as minima. -/
theorem reading_cup (s : Bool) : reading.map (RibbonCat.cup s) = cupOne := by
  refine eq_of_heq ((reading_map_heq _).trans
    ((heq_of_eq (SelfDual.map_cup strand s)).trans ?_))
  rw [rightUnitor_eq, eqToIso.inv, whiskerLeft_eqToHom]
  exact (comp_eqToHom_heq_iff _ _ _).2 HEq.rfl

/-- Maxima are read as maxima. -/
theorem reading_cap (s : Bool) : reading.map (RibbonCat.cap s) = capOne := by
  refine eq_of_heq ((reading_map_heq _).trans
    ((heq_of_eq (SelfDual.map_cap strand s)).trans ?_))
  rw [rightUnitor_eq, eqToIso.hom, whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq_iff _ _ _).2 HEq.rfl

/-! ### Twists -/

/-- The twist of a strand is read as the positive curl. -/
theorem reading_twistPt (s : Bool) :
    reading.map (RibbonCat.twistPt s).hom = bundleTwist true strand :=
  eq_of_heq ((reading_map_heq _).trans ((heq_of_eq (SelfDual.map_curlR_true strand s)).trans
    ((whiskerRight_unit_heq _).trans (heq_of_eq (bundleTwist_strand true).symm))))

/-- The positive curl of two bundles side by side: the double crossing, then the two curls. -/
theorem bundleTwist_true_tensor (A B : KirbyTangleCat) :
    bundleTwist true (A ⊗ B) =
      (β_ A B).hom ≫ (β_ B A).hom ≫ (bundleTwist true A ⊗ₘ bundleTwist true B) := by
  have h : @ActionAlgebra.omega _ _ _ (signedBraiding (!true)) A B = (β_ A B).hom ≫ (β_ B A).hom :=
    (signedBraiding_omega true A B).symm
  rw [bundleTwist_tensor, h, BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality]

/-- The twist of a word is read as the positive curl of the bundle. -/
theorem reading_twistApp (w : RibbonCat) :
    reading.map (RibbonCat.twistApp w) = bundleTwist true (reading.obj w) := by
  induction w using RibbonCat.obj_induction with
  | unit =>
    rw [RibbonCat.twistApp_unit]
    exact (reading.map_id _).trans (bundleTwist_unit true).symm
  | tensor s w ih =>
    refine eq_of_heq (HEq.trans ?_ (bundleTwist_heq true (reading_obj_tensor _ _).symm))
    have hs : reading.map (RibbonCat.twistPt s).hom =
      bundleTwist true (reading.obj (RibbonCat.pt s)) := reading_twistPt s
    rw [RibbonCat.twistApp_tensor, bundleTwist_true_tensor, RibbonCat.twistApp_pt,
      Pivotal.monodromy, Category.assoc, Functor.map_comp, Functor.map_comp, ← ih, ← hs]
    exact comp_heq_comp (reading_obj_tensor _ _) (reading_obj_tensor _ _) (reading_obj_tensor _ _)
      (reading_braiding _ _) (comp_heq_comp (reading_obj_tensor _ _) (reading_obj_tensor _ _)
        (reading_obj_tensor _ _) (reading_braiding _ _) (reading_tensorHom _ _))

/-- The inverse of the twist of a word is read as the negative curl of the bundle. -/
theorem reading_twist_inv (w : RibbonCat) :
    reading.map (RibbonCat.twist.app w).inv = bundleTwist false (reading.obj w) := by
  have h₁ : reading.map (RibbonCat.twist.app w).hom = bundleTwist true (reading.obj w) :=
    reading_twistApp w
  have h₂ : reading.map (RibbonCat.twist.app w).inv ≫
      reading.map (RibbonCat.twist.app w).hom = 𝟙 (reading.obj w) := by
    rw [← Functor.map_comp, Iso.inv_hom_id]
    exact reading.map_id _
  rw [h₁] at h₂
  have key : ∀ {A : KirbyTangleCat} {f g h : A ⟶ A}, f ≫ g = 𝟙 A → g ≫ h = 𝟙 A → f = h :=
    fun {A f g h} e₁ e₂ => by rw [← Category.comp_id f, ← e₂, reassoc_of% e₁]
  exact key h₂ (bundleTwist_comp true (reading.obj w))

end StatementNotions.KirbyReading

end
