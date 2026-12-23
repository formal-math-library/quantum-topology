import Canon.Other.Proofs.Category.SemisimpleLinearCategory.Unit
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Labelling
import Canon.Other.Proofs.Lemmas.Category.Splitting.Natural
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Extending functors given on labels

Bilinear bifunctors extend to linear functors out of the tensor product. A family of functors on
labels that is linear in one more variable extends to the tensor product with one more factor;
the line presents finite-dimensional vector spaces.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory Limits

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B E : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- The line, as an object of the category of finite-dimensional vector spaces. -/
def vectLine (k : Type u) [Field k] : (vect k).carrier :=
  FGModuleCat.of k k

/-- A bilinear bifunctor extends to a linear functor out of the tensor product. -/
theorem exists_extension (F : A.carrier ⥤ B.carrier ⥤ E.carrier)
    (hl : ∀ X, (F.obj X).Additive ∧ (F.obj X).Linear k)
    (hr : ∀ Y, (F.flip.obj Y).Additive ∧ (F.flip.obj Y).Linear k) :
    ∃ G : tensor A B ⟶ E,
      Nonempty (boxTimes A B ⋙ (Functor.whiskeringRight _ _ _).obj G.functor ≅ F) := by
  obtain ⟨G, hG, hiso⟩ := (isDeligneProduct_boxTimes A B).exists_iso E.carrier F
    ⟨fun X => by
      have := (hl X).1
      exact ⟨(hl X).1, (hl X).2, preservesFiniteColimits_of_isSemisimpleCategory _⟩,
    fun Y => by
      have := (hr Y).1
      exact ⟨(hr Y).1, (hr Y).2, preservesFiniteColimits_of_isSemisimpleCategory _⟩⟩
  have := hG.additive
  have := hG.linear
  exact ⟨{ functor := G }, hiso⟩

/-- Transport of morphisms along isomorphisms of source and target, as a linear bijection. -/
theorem map_conj_add {C : Type*} [Category* C] [Preadditive C] {X X' Y Y' : C} (a : X ⟶ X')
    (b : Y' ⟶ Y) (f g : X' ⟶ Y') : a ≫ (f + g) ≫ b = a ≫ f ≫ b + a ≫ g ≫ b := by
  simp

/-- A functor of labels and one further variable which, for each value of that variable, is
presented by a linear functor, and which is linear in that variable, is presented by a linear
functor out of the tensor product. -/
theorem exists_slotExtension (P : Presentation A) (Φ : B.carrier ⥤ P.Label ⥤ E.carrier)
    (hΦ : ∀ x, (Φ.flip.obj x).Additive ∧ (Φ.flip.obj x).Linear k)
    (hext : ∀ b, ∃ G : A ⟶ E, Nonempty (P.functor ⋙ G.functor ≅ Φ.obj b)) :
    ∃ G : tensor A B ⟶ E,
      Nonempty ((P.tensor (.self B)).functor ⋙ G.functor ≅ Functor.uncurry.obj Φ.flip) := by
  choose G he using hext
  let e := fun b => (he b).some
  have hm : ∀ {b b' : B.carrier} (g : b ⟶ b'), ∃ η : (G b).functor ⟶ (G b').functor,
      ∀ x, η.app (P.functor.obj x) = (e b).hom.app x ≫ (Φ.map g).app x ≫ (e b').inv.app x :=
    fun g => P.exists_natTrans _ _ ((e _).hom ≫ Φ.map g ≫ (e _).inv)
  choose η hη using @hm
  let H : B.carrier ⥤ A.carrier ⥤ E.carrier :=
    { obj := fun b => (G b).functor
      map := fun g => η g
      map_id := fun b => P.natTrans_ext fun x => by simp [hη]
      map_comp := fun g g' => P.natTrans_ext fun x => by simp [hη] }
  obtain ⟨T, ⟨t⟩⟩ := exists_extension (F := H.flip)
    (fun a => by
      constructor
      · refine ⟨fun {b b' g g'} => ?_⟩
        have : η (g + g') = η g + η g' := P.natTrans_ext fun x => by
          have := (hΦ x).1
          have h := (Φ.flip.obj x).map_add (f := g) (g := g')
          simp only [Functor.flip_obj_map] at h
          rw [NatTrans.app_add, hη, hη, hη, h, ← map_conj_add]
        exact congr_app this a
      · refine ⟨fun {b b'} g r => ?_⟩
        have : η (r • g) = r • η g := P.natTrans_ext fun x => by
          have := (hΦ x).2
          have h := (Φ.flip.obj x).map_smul r g
          simp only [Functor.flip_obj_map] at h
          rw [NatTrans.app_smul, hη, hη, h, Linear.smul_comp, Linear.comp_smul]
        exact congr_app this a)
    fun b => ⟨inferInstanceAs (G b).functor.Additive, inferInstanceAs ((G b).functor.Linear k)⟩
  refine ⟨T, ⟨NatIso.ofComponents
    (fun p => (t.app (P.functor.obj p.1)).app p.2 ≪≫ (e p.2).app p.1) ?_⟩⟩
  rintro ⟨x, b⟩ ⟨x', b'⟩ ⟨f, g⟩
  change x ⟶ x' at f
  change b ⟶ b' at g
  have h1 := congr_app (t.hom.naturality (P.functor.map f)) b
  have h2 := (t.hom.app (P.functor.obj x')).naturality g
  have h3 := (e b).hom.naturality f
  have h4 := hη g x'
  replace h1 : T.functor.map (((boxTimes A B).map (P.functor.map f)).app b) ≫
      (t.hom.app (P.functor.obj x')).app b =
    (t.hom.app (P.functor.obj x)).app b ≫ (G b).functor.map (P.functor.map f) := h1
  replace h2 : T.functor.map (((boxTimes A B).obj (P.functor.obj x')).map g) ≫
      (t.hom.app (P.functor.obj x')).app b' =
    (t.hom.app (P.functor.obj x')).app b ≫ (η g).app (P.functor.obj x') := h2
  replace h3 : (G b).functor.map (P.functor.map f) ≫ (e b).hom.app x' =
    (e b).hom.app x ≫ (Φ.obj b).map f := h3
  change T.functor.map (((boxTimes A B).map (P.functor.map f)).app b ≫
      ((boxTimes A B).obj (P.functor.obj x')).map g) ≫ (t.hom.app _).app b' ≫ (e b').hom.app x' =
    ((t.hom.app _).app b ≫ (e b).hom.app x) ≫ ((Φ.obj b).map f ≫ (Φ.map g).app x')
  rw [Functor.map_comp, Category.assoc, reassoc_of% h2, reassoc_of% h1, Category.assoc]
  rw [h4, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    reassoc_of% h3]

/-- The one label of the line, in the universe of labels. -/
def UnitLabel : Type (u + 1) :=
  PUnit.{u + 2}

/-- The label of the line. -/
def UnitLabel.mk : UnitLabel.{u} :=
  PUnit.unit

instance : Category.{u} UnitLabel.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The line splits the category of finite-dimensional vector spaces. -/
theorem isSplittingFamily_line :
    IsSplittingFamily k fun _ : Unit => vectLine k where
  eq_zero i j h := absurd (Subsingleton.elim i j) h
  exists_smul _ f := by
    have : Simple (vectLine k) := FGModuleCat.simple_self k
    have := HasScalarEnd_o.of_finrank k
      (finrank_endomorphism_simple_eq_one k (vectLine k))
    exact ⟨endScalar k f, (endScalar_smul_id f).symm⟩
  id_ne_zero _ := by
    have : Simple (vectLine k) := FGModuleCat.simple_self k
    exact id_nonzero _
  id_mem_span X := by
    obtain ⟨n, idx, u, v, huv⟩ :=
      (isSplittingFamily_simpleRep k (C := (vect k).carrier)).exists_sum_eq_id X
    rw [← huv]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
    have hs : Simple (C := FGModuleCat.{u} k) (idx a).rep := SimpleClass.simple_rep (idx a)
    obtain ⟨e⟩ := @FGModuleCat.nonempty_iso_self k _ (idx a).rep hs
    let e' : ((idx a).rep : (vect k).carrier) ≅ vectLine k := e
    exact ⟨(), u a ≫ e'.hom, e'.inv ≫ v a, by rw [Category.assoc, Iso.hom_inv_id_assoc]⟩

variable (k) in
/-- The line presents finite-dimensional vector spaces. -/
def Presentation.line : Presentation (vect k) where
  Label := UnitLabel
  functor :=
    { obj := fun _ => vectLine k
      map := fun _ => 𝟙 _
      map_comp := fun _ _ => (Category.id_comp _).symm }
  bijective_whiskerLeft E G G' := by
    refine ⟨fun η η' e => isSplittingFamily_line.natTrans_ext fun _ =>
      congr_app e UnitLabel.mk, fun θ => ?_⟩
    obtain ⟨η, hη⟩ := (isSplittingFamily_line (k := k)).exists_natTrans (F := G.functor)
      (G := G'.functor) fun _ => θ.app UnitLabel.mk
    exact ⟨η, NatTrans.ext (funext fun _ => hη ())⟩

/-- For each object there is a linear functor out of vector spaces with that value at the line. -/
theorem exists_lineExtension (b : E.carrier) :
    ∃ G : vect k ⟶ E, Nonempty (G.functor.obj (vectLine k) ≅ b) := by
  have := Abelian.hasFiniteBiproducts (C := E.carrier)
  obtain ⟨G, _, _, hG⟩ := (isSplittingFamily_line (k := k)).exists_functor fun _ => b
  exact ⟨{ functor := G }, hG ()⟩

end Canon.SemisimpleLinearCategory
