import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleLimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Sections under inert maps

Let a chain of finite pointed sets be followed by a category of inert maps out of its last object
such that, for every point, the maps keeping it form a category with weakly contractible nerve. A
section in a symmetric monoidal quasicategory on the chains missing an object of the given chain
which sends the legs to equivalences extends to all chains, legs going to equivalences: by the
Segal maps the values split over the points, and at each point this is an invertible limit.

## Main definitions

* `Canon.InertLimit.joinFunctor`

## Main results

* `Canon.InertLimit.exists_extension`
-/

open CategoryTheory Limits Opposite Simplicial
open scoped CategoryTheory.Join

universe u

namespace Canon.InertLimit

section SeenProduct

variable {J : Type} [SmallCategory J] {κ : Type} (seen : J → Set κ)
  (hseen : ∀ {a b : J}, (a ⟶ b) → seen b ⊆ seen a) (A : κ → SSet.{u})

/-- The products of the values at the points seen from the objects. -/
noncomputable def seenProduct : J ⥤ SSet.{u} where
  obj a := ∏ᶜ fun t : seen a ↦ A t.1
  map {a b} f := Pi.lift fun t : seen b ↦ Pi.π (fun t : seen a ↦ A t.1) ⟨t.1, hseen f t.2⟩
  map_id a := Pi.hom_ext _ _ fun t ↦ by simp
  map_comp f g := Pi.hom_ext _ _ fun t ↦ by simp

theorem π_seenProduct_map {a b : J} (f : a ⟶ b) (t : seen b) {m : SimplexCategoryᵒᵖ}
    (z : ((seenProduct seen hseen A).obj a).obj m) :
    (Pi.π (fun t : seen b ↦ A t.1) t).app m (((seenProduct seen hseen A).map f).app m z) =
      (Pi.π (fun t : seen a ↦ A t.1) ⟨t.1, hseen f t.2⟩).app m z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_π (fun t : seen b ↦ Pi.π (fun t : seen a ↦ A t.1) ⟨t.1, hseen f t.2⟩) t) m) z

end SeenProduct

variable {k : ℕ} {E : Type} [SmallCategory E]

section Extension

variable {E' : Type} [SmallCategory E'] (ι : E' ⥤ E)

theorem mapPair_obj_eq_left {a : Fin (k + 1) ⋆ E'} {i : Fin (k + 1)}
    (h : (Join.mapPair (𝟭 (Fin (k + 1))) ι).obj a = .left i) : a = .left i := by
  rcases a with j | U
  · exact congrArg Join.left (Join.left.inj h)
  · exact absurd h (by simp)

theorem mapPair_obj_eq_right {a : Fin (k + 1) ⋆ E'} {U : E}
    (h : (Join.mapPair (𝟭 (Fin (k + 1))) ι).obj a = .right U) : ∃ U', a = .right U' := by
  rcases a with j | U'
  · exact absurd h (by simp)
  · exact ⟨U', rfl⟩

theorem mapPair_obj_injective (hι : Function.Injective ι.obj) :
    Function.Injective (Join.mapPair (𝟭 (Fin (k + 1))) ι).obj := fun a b h ↦ by
  rcases a with i | U <;> rcases b with j | V
  · exact congrArg Join.left (Join.left.inj h)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact congrArg Join.right (hι (Join.right.inj h))

theorem faithful_mapPair [ι.Faithful] : (Join.mapPair (𝟭 (Fin (k + 1))) ι).Faithful where
  map_injective {a b} f g h := by
    rcases a with i | U <;> rcases b with j | V
    · exact Subsingleton.elim (α := ULift (i ⟶ j)) f g
    · exact Subsingleton.elim f g
    · exact (Join.false_of_right_to_left f).elim
    · exact ULift.ext _ _ (ι.map_injective (congrArg ULift.down h))

theorem full_mapPair [ι.Full] : (Join.mapPair (𝟭 (Fin (k + 1))) ι).Full where
  map_surjective {a b} f := by
    rcases a with i | U <;> rcases b with j | V
    · exact ⟨f, rfl⟩
    · exact ⟨Join.edge i V, rfl⟩
    · exact (Join.false_of_right_to_left f).elim
    · exact ⟨(Join.inclRight _ _).map (ι.preimage f.down),
        ULift.ext _ _ (ι.map_preimage f.down)⟩

/-- A section in products over points seen, with every point seen from the given chain and the
objects seeing a point of weakly contractible nerve, extends from the chains missing an object. -/
theorem exists_extension_seenProduct {κ : Type} {seen : Fin (k + 1) ⋆ E → Set κ}
    {hseen : ∀ {a b : Fin (k + 1) ⋆ E}, (a ⟶ b) → seen b ⊆ seen a}
    (hleft : ∀ t i, t ∈ seen (.left i)) {A : κ → SSet.{u}} (hA : ∀ t, SSet.Quasicategory (A t))
    (hE : ∀ t, IsWeakEquivalence (terminal.from
      (nerve (ObjectProperty.FullSubcategory fun U : E ↦ t ∈ seen (.right U)))))
    (s : NerveSection ((missingChains k E).ι ≫ 𝟙 _) (seenProduct seen hseen A))
    (hs : ∀ e : (missingChains k E : SSet.{0}) _⦋1⦌, IsLeg e.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e))) :
    ∃ s' : NerveSection (𝟙 (nerve (Fin (k + 1) ⋆ E))) (seenProduct seen hseen A),
      (∀ {m : SimplexCategoryᵒᵖ} (y : (missingChains k E : SSet.{0}).obj m),
        s'.app y.1 = s.app y) ∧
      ∀ e, IsLeg e → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s'.app e)) := by
  have main : ∀ t : κ, ∃ g : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve (Fin (k + 1) ⋆ E)).obj m)
      (_ : t ∈ seen (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).right), (A t).obj m,
      (∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (y : (nerve (Fin (k + 1) ⋆ E)).obj m) (h) (h'),
        g ((nerve (Fin (k + 1) ⋆ E)).map a y) h' = (A t).map a (g y h)) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (y : (missingChains k E : SSet.{0}).obj m) (h), g y.1 h =
        (Pi.π (fun t' : seen _ ↦ A t'.1) ⟨t, h⟩).app m (s.app y)) ∧
      ∀ (e : (nerve (Fin (k + 1) ⋆ E)) _⦋1⦌) (h), IsLeg e →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g e h)) := fun t ↦ by
    have := hA t
    let P : ObjectProperty E := fun U ↦ t ∈ seen (.right U)
    let Φ := Join.mapPair (𝟭 (Fin (k + 1))) P.ι
    have : Φ.Full := full_mapPair P.ι
    have : Φ.Faithful := faithful_mapPair P.ι
    have hmem : ∀ a, t ∈ seen (Φ.obj a) := fun a ↦ by
      rcases a with i | U
      exacts [hleft t i, U.property]
    have himage : ∀ {m : SimplexCategoryᵒᵖ}
        (x : (missingChains k P.FullSubcategory : SSet.{0}).obj m),
        (nerveMap Φ).app m x.1 ∈ (missingChains k E).obj m := fun {m} x ↦ by
      obtain ⟨i, hi⟩ := x.2
      exact ⟨i, fun j h ↦ hi j (mapPair_obj_eq_left P.ι h)⟩
    obtain ⟨g', hg', hgm, hge⟩ := exists_extension_map (hE t) (A := A t)
      (fun {m} x ↦ (Pi.π (fun t' : seen _ ↦ A t'.1)
        ⟨t, hmem (x.1 : ComposableArrows _ m.unop.len).right⟩).app m (s.app ⟨_, himage x⟩))
      (fun {m m'} a x ↦ by
        let y : (missingChains k E : SSet.{0}).obj m := ⟨_, himage x⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply (Pi.π (fun t' : seen _ ↦ A t'.1)
          ⟨t, hmem (x.1 : ComposableArrows _ m.unop.len).right⟩) a (s.app y))
        refine Eq.trans ?_ (congrArg _ (s.compat a y))
        exact Eq.trans (by rfl) (π_seenProduct_map seen hseen A
          (NerveSection.lastHom ((missingChains k E).ι ≫ 𝟙 _) a y)
          ⟨t, hmem (x.1 : ComposableArrows _ m.unop.len).right⟩ _).symm)
      (fun e ⟨U, hU, h₀⟩ ↦ SSet.isEquivalenceEdge_mk'_app (hs ⟨_, himage e⟩
        ⟨_, congrArg Φ.obj hU, h₀.imp (congrArg Φ.obj)
          fun ⟨V, hV⟩ ↦ ⟨_, congrArg Φ.obj hV⟩⟩) _)
    have hlift : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve (Fin (k + 1) ⋆ E)).obj m),
        t ∈ seen (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).right →
          ∃ z : ComposableArrows (Fin (k + 1) ⋆ P.FullSubcategory) m.unop.len, z ⋙ Φ = y :=
      fun {m} y hy ↦ NerveSection.exists_chain_eq Φ (D₀ := Fin (k + 1) ⋆ P.FullSubcategory)
        (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len) fun l ↦ by
        have hl : t ∈ seen ((y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).obj l) :=
          hseen ((y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).map
            (homOfLE (Fin.le_last l))) hy
        rcases h : (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).obj l with i | U
        · exact ⟨.left i, rfl⟩
        · exact ⟨.right ⟨U, show t ∈ seen (.right U) from h ▸ hl⟩, rfl⟩
    choose z hz using @hlift
    have hinj : Function.Injective Φ.obj :=
      mapPair_obj_injective P.ι fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h
    have huniq : ∀ {n : ℕ} (c c' : ComposableArrows (Fin (k + 1) ⋆ P.FullSubcategory) n),
        c ⋙ Φ = c' ⋙ Φ → c = c' := fun c c' h ↦
      CategoryTheory.Functor.ext (fun l ↦ hinj (Functor.congr_obj h l)) fun a b f ↦
        Φ.map_injective (by
          rw [Φ.map_comp, Φ.map_comp, eqToHom_map, eqToHom_map]
          exact Functor.congr_hom h f)
    refine ⟨fun {m} y hy ↦ g' (z y hy), fun {m m'} a y h h' ↦ ?_, fun {m} y h ↦ ?_,
      fun e h hl ↦ ?_⟩
    · refine Eq.trans (congrArg g' ?_) (hg' a (z y h))
      refine huniq _ _ ((hz _ h').trans ?_)
      exact (congrArg (fun c ↦ (nerve (Fin (k + 1) ⋆ E)).map a c) (hz y h)).symm
    · have hzy : (z y.1 h : (nerve (Fin (k + 1) ⋆ P.FullSubcategory)).obj m) ∈
          (missingChains k P.FullSubcategory).obj m := by
        obtain ⟨i, hi⟩ := y.2
        exact ⟨i, fun j e ↦ hi j ((Functor.congr_obj (hz y.1 h) j).symm.trans
          (congrArg Φ.obj e))⟩
      refine (hgm ⟨_, hzy⟩).trans ?_
      have key : ∀ (y' : (missingChains k E : SSet.{0}).obj m) (_ : y' = y) (h'),
          (Pi.π (fun t' : seen _ ↦ A t'.1) ⟨t, h'⟩).app m (s.app y') =
            (Pi.π (fun t' : seen _ ↦ A t'.1) ⟨t, h⟩).app m (s.app y) := by
        rintro _ rfl _
        rfl
      exact key ⟨_, himage ⟨_, hzy⟩⟩ (Subtype.ext (hz y.1 h)) _
    · obtain ⟨U, hU, h₀⟩ := hl
      have e₁ := (Functor.congr_obj (hz e h) 1).trans hU
      obtain ⟨U', hU'⟩ := mapPair_obj_eq_right P.ι e₁
      exact hge _ ⟨U', hU', h₀.imp
        (fun h₀ ↦ mapPair_obj_eq_left P.ι ((Functor.congr_obj (hz e h) 0).trans h₀))
        fun ⟨V, hV⟩ ↦ mapPair_obj_eq_right P.ι ((Functor.congr_obj (hz e h) 0).trans hV)⟩
  choose g hg hgs hge using main
  choose v hv using fun (m : SimplexCategoryᵒᵖ) (y : (nerve (Fin (k + 1) ⋆ E)).obj m) ↦
    SSet.exists_piObj (A := fun t : seen
      (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).right ↦ A t.1) fun t ↦ g t.1 y t.2
  refine ⟨⟨fun {m} y ↦ v m y, fun {m m'} a y ↦ SSet.piObj_ext fun t ↦ ?_⟩,
    fun {m} y ↦ SSet.piObj_ext fun t ↦ (hv m y.1 t).trans (hgs t.1 y t.2),
    fun e he ↦ SSet.isEquivalenceEdge_pi _ fun t ↦ ?_⟩
  · refine (π_seenProduct_map seen hseen A
      (NerveSection.lastHom (𝟙 (nerve (Fin (k + 1) ⋆ E))) a y) t
      (v m' ((nerve (Fin (k + 1) ⋆ E)).map a y))).trans ?_
    refine (hv _ _ _).trans ((hg t.1 a y t.2 _).trans ?_)
    refine (congrArg ((A t.1).map a) (hv _ y t).symm).trans ?_
    exact (NatTrans.naturality_apply (Pi.π (fun t : seen
      (y : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len).right ↦ A t.1) t) a (v m y)).symm
  · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hge t.1 e t.2 he)
    exact (hv _ e t).symm

end Extension

section SeenPoints

variable {J : Type} [SmallCategory J] {R : SegalGamma} {G : J ⥤ SegalGamma}
  (q : (Functor.const J).obj R ⟶ G)

/-- The points which are not sent to the base point. -/
def seenPoints (a : J) : Set (Fin R.card) :=
  {t | (q.app a).toFun t ≠ none}

theorem toFun_app {a b : J} (f : a ⟶ b) (t : Fin R.card) :
    (q.app b).toFun t = ((q.app a).toFun t).bind (G.map f).toFun :=
  congrArg (fun g : R ⟶ G.obj b ↦ g.toFun t) (q.naturality f)

theorem seenPoints_antitone {a b : J} (f : a ⟶ b) : seenPoints q b ⊆ seenPoints q a :=
  fun t ht h ↦ ht ((toFun_app q f t).trans (by rw [h]; rfl))

/-- The image of a point which is not sent to the base point. -/
def seenValue (a : J) (t : seenPoints q a) : Fin (G.obj a).card :=
  ((q.app a).toFun t.1).get (Option.ne_none_iff_isSome.1 t.2)

theorem toFun_seenValue (a : J) (t : seenPoints q a) :
    (q.app a).toFun t.1 = some (seenValue q a t) :=
  (Option.some_get _).symm

variable (hq : ∀ a, SegalGamma.IsInert (q.app a))

include hq in
theorem bijective_seenValue (a : J) : Function.Bijective (seenValue q a) := by
  refine ⟨fun t t' h ↦ Subtype.ext ((hq a _).unique ((toFun_seenValue q a t).trans
    (congrArg some h)) (toFun_seenValue q a t')), fun j ↦ ?_⟩
  obtain ⟨t, ht, -⟩ := hq a j
  exact ⟨⟨t, fun h ↦ by simp [h] at ht⟩,
    Option.some.inj ((toFun_seenValue q a _).symm.trans ht)⟩

include hq in
theorem map_comp_proj_seenValue {a b : J} (f : a ⟶ b) (t : seenPoints q b) :
    G.map f ≫ SegalGamma.proj _ (seenValue q b t) =
      SegalGamma.proj _ (seenValue q a ⟨t.1, seenPoints_antitone q f t.2⟩) := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show ((G.map f).toFun i).bind (fun j ↦ if j = seenValue q b t then some 0 else none) =
    if i = seenValue q a ⟨t.1, seenPoints_antitone q f t.2⟩ then some 0 else none
  have hv := toFun_app q f t.1
  rw [toFun_seenValue q b t, toFun_seenValue q a ⟨t.1, seenPoints_antitone q f t.2⟩] at hv
  by_cases h : i = seenValue q a ⟨t.1, seenPoints_antitone q f t.2⟩
  · subst h
    rw [show (G.map f).toFun _ = some _ from hv.symm, if_pos rfl]
    exact if_pos rfl
  · rw [if_neg h]
    rcases hf : (G.map f).toFun i with _ | j
    · rfl
    refine if_neg fun hj ↦ h ?_
    obtain ⟨t', ht', -⟩ := hq a i
    have : (q.app b).toFun t' = some (seenValue q b t) := by
      rw [toFun_app q f t', ht', ← hj]
      exact hf
    obtain rfl : t' = t.1 := (hq b _).unique this (toFun_seenValue q b t)
    exact Option.some.inj (ht'.symm.trans
      (toFun_seenValue q a ⟨t.1, seenPoints_antitone q f t.2⟩))

variable (S : SymmetricMonoidalQuasicategory.{u})

/-- The comparison with the products of the values at the single points. -/
noncomputable def toSeenProduct :
    G ⋙ S.diagram ⟶ seenProduct (seenPoints q) (seenPoints_antitone q) fun _ ↦ S.underlying where
  app a := Pi.lift fun t : seenPoints q a ↦ S.diagram.map (SegalGamma.proj _ (seenValue q a t))
  naturality a b f := Pi.hom_ext _ _ fun t ↦ by
    simp only [seenProduct, Functor.comp_map, Category.assoc, Pi.lift_π]
    exact (S.diagram.map_comp _ _).symm.trans
      (congrArg S.diagram.map (map_comp_proj_seenValue q hq f t))

theorem hasHomotopyLifts_toSeenProduct (a : J) :
    SSet.HasHomotopyLifts ((toSeenProduct q hq S).app a) := by
  have := S.isQuasicategory
  have : SSet.Quasicategory ((G ⋙ S.diagram).obj a) := S.isQuasicategory _
  have : SSet.Quasicategory ((seenProduct (seenPoints q) (seenPoints_antitone q)
      fun _ ↦ S.underlying).obj a) :=
    SSet.quasicategory_pi (P := fun _ : seenPoints q a ↦ S.underlying)
  have h := (S.segal (G.obj a).card).lift_reindex
    (Equiv.ofBijective _ (bijective_seenValue q hq a)) (B := fun _ ↦ S.underlying)
    fun _ ↦ Iso.refl _
  refine SSet.IsCategoricalEquivalence_o.hasHomotopyLifts ?_
  refine Eq.subst (motive := fun f ↦ SSet.IsCategoricalEquivalence_o f) ?_ h
  exact Pi.hom_ext _ _ fun t ↦ by simp [toSeenProduct]

end SeenPoints

variable (ω : ComposableArrows SegalGamma k) (H : E ⥤ Under ω.right)

/-- The chain followed by the maps out of its last object. -/
def joinFunctor : Fin (k + 1) ⋆ E ⥤ SegalGamma :=
  Join.mkFunctor ω (H ⋙ Under.forget _)
    { app := fun x ↦ ω.map (homOfLE (Fin.le_last x.1)) ≫ (H.obj x.2).hom
      naturality := fun x y f ↦ by
        show ω.map f.1 ≫ ω.map (homOfLE _) ≫ (H.obj y.2).hom =
          (ω.map (homOfLE _) ≫ (H.obj x.2).hom) ≫ (H.map f.2).right
        rw [Category.assoc, Under.w (H.map f.2), ← Category.assoc, ← ω.map_comp]
        rfl }

/-- A section on the chains missing an object of a chain followed by inert maps out of its last
object, such that the maps keeping a point have weakly contractible nerve, extends to all chains
when the legs go to equivalences, and then they still do. -/
theorem exists_extension (S : SymmetricMonoidalQuasicategory.{u})
    (hH : ∀ U, SegalGamma.IsInert (H.obj U).hom)
    (hE : ∀ t : Fin ω.right.card, IsWeakEquivalence (terminal.from
      (nerve (ObjectProperty.FullSubcategory fun U : E ↦ (H.obj U).hom.toFun t ≠ none))))
    (s : NerveSection ((missingChains k E).ι ≫ nerveMap (joinFunctor ω H)) S.diagram)
    (hs : ∀ e : (missingChains k E : SSet.{0}) _⦋1⦌, IsLeg e.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e))) :
    ∃ t : NerveSection (nerveMap (joinFunctor ω H)) S.diagram,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (missingChains k E : SSet.{0}).obj m),
        t.app x.1 = s.app x) ∧
      ∀ e, IsLeg e → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)) := by
  let G : Fin (k + 1) ⋆ E ⥤ SegalGamma :=
    Join.mkFunctor ((Functor.const _).obj ω.right) (H ⋙ Under.forget _)
      { app := fun x ↦ (H.obj x.2).hom
        naturality := fun x y f ↦ (Category.id_comp _).trans (Under.w (H.map f.2)).symm }
  let q : (Functor.const (Fin (k + 1) ⋆ E)).obj ω.right ⟶ G :=
    { app := fun a ↦ match a with
        | .left _ => 𝟙 ω.right
        | .right U => (H.obj U).hom
      naturality := fun a b f ↦ by
        rcases a with i | U <;> rcases b with j | V
        · rfl
        · exact (Category.id_comp _).trans (Category.id_comp _).symm
        · exact (Join.false_of_right_to_left f).elim
        · exact (Category.id_comp _).trans (Under.w (H.map f.down)).symm }
  have hq : ∀ a, SegalGamma.IsInert (q.app a) := fun a ↦ by
    rcases a with i | U
    exacts [fun j ↦ ⟨j, rfl, fun i hi ↦ Option.some.inj hi⟩, hH U]
  let ψ : joinFunctor ω H ⟶ G :=
    { app := fun a ↦ match a with
        | .left i => ω.map (homOfLE (Fin.le_last i))
        | .right U => 𝟙 _
      naturality := fun a b f ↦ by
        rcases a with i | U <;> rcases b with j | V
        · show ω.map f.down ≫ ω.map (homOfLE _) = ω.map (homOfLE _) ≫ 𝟙 _
          rw [← ω.map_comp, Category.comp_id]
          rfl
        · exact Category.comp_id _
        · exact (Join.false_of_right_to_left f).elim
        · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  have hψ : ∀ a : Fin (k + 1) ⋆ E, (∀ i, a = .left i → i = Fin.last k) →
      IsIso ((Functor.whiskerRight ψ S.diagram).app a) := fun a ha ↦ by
    have : IsIso (ψ.app a) := by
      rcases a with i | U
      · obtain rfl := ha i rfl
        show IsIso (ω.map (homOfLE _))
        rw [show homOfLE (Fin.le_last (Fin.last k)) = 𝟙 _ from rfl, ω.map_id]
        exact IsIso.id _
      · exact IsIso.id _
    exact inferInstanceAs (IsIso (S.diagram.map (ψ.app a)))
  let φ := toSeenProduct q hq S
  have hφ := hasHomotopyLifts_toSeenProduct q hq S
  let s₀ : NerveSection ((missingChains k E).ι ≫ 𝟙 _) (joinFunctor ω H ⋙ S.diagram) :=
    NerveSection.toComp (q := (missingChains k E).ι ≫ 𝟙 _) s
  let s₁ := s₀.push (Functor.whiskerRight ψ S.diagram ≫ SSet.pathDiagramConst φ)
  let s₂ := s₁.push (SSet.pathDiagramEnd φ)
  obtain ⟨t₂, ht₂, ht₂e⟩ := exists_extension_seenProduct (seen := seenPoints q)
    (fun t _ ↦ Option.some_ne_none t) (fun _ ↦ S.isQuasicategory _) hE s₂
    fun e he ↦ SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app (hs e he) _) _
  obtain ⟨t₁, ht₁, ht₁'⟩ := NerveSection.exists_lift_of_rlp (SSet.pathDiagramEnd φ)
    (fun a ↦ SSet.rlp_pathEnd (hφ a)) s₁ t₂ fun y ↦ (ht₂ y).symm
  let t₀ := t₁.push (SSet.pathDiagramStart φ)
  obtain ⟨t, ht, ht'⟩ := NerveSection.exists_of_push (p := 𝟙 (nerve (Fin (k + 1) ⋆ E)))
    (Functor.whiskerRight ψ S.diagram)
    (fun {m} y hy ↦ hψ _ fun i hi ↦ by
      let z : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len := y
      by_contra hne
      refine hy ⟨Fin.last k, fun l hl ↦ hne (le_antisymm (Fin.le_last i) ?_)⟩
      have f := z.map (homOfLE (Fin.le_last l))
      rw [hl, show z.obj (Fin.last _) = .left i from hi] at f
      exact leOfHom f.down)
    s₀ t₀ fun y ↦ (congrArg ((SSet.pathDiagramStart φ).app _ |>.app _) (ht₁ y)).symm
  refine ⟨NerveSection.ofComp (q := 𝟙 _) t, fun x ↦ ht x, fun e he ↦ ?_⟩
  obtain ⟨U, hU, -⟩ := id he
  have h₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t₀.app e)) := by
    refine SSet.isEquivalenceEdge_mk'_app ?_ _
    refine SSet.isEquivalenceEdge_of_rlp (SSet.rlp_pathEnd (hφ _))
      (SSet.isEquivalenceEdge_of_edge_eq ?_ (ht₂e e he))
    exact (ht₁' e).symm
  have : IsIso ((Functor.whiskerRight ψ S.diagram).app
      (NerveSection.chain (𝟙 (nerve (Fin (k + 1) ⋆ E))) e).right) :=
    hψ _ fun i hi ↦ absurd (hU.symm.trans hi) (by simp)
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    (SSet.isEquivalenceEdge_mk'_app h₁ (inv ((Functor.whiskerRight ψ S.diagram).app _)))
  show (inv ((Functor.whiskerRight ψ S.diagram).app _)).app _ (t₀.app e) = t.app e
  rw [← ht' e]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.hom_inv_id ((Functor.whiskerRight ψ S.diagram).app _)) _) _

end Canon.InertLimit
