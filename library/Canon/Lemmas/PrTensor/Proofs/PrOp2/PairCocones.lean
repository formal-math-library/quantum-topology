/-
Cocones under the pairs with a fixed second member.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ImageCocone
import Canon.Lemmas.PrTensor.Proofs.PrOp2.PairRow

/-!
# Cocones under the pairs with a fixed second member

A diagram of locally presentable categories and a category `V` give the diagram of the pairs with
second member `V`.  The cocones of functors of two variables under it are families of cocones under
the given diagram that are indexed by the objects of `V`.

* `PrTensor.PrOp2.fixSnd`: a functor of two variables as a family of functors of the first one.
* `PrTensor.PrOp2.curryCocone`: the family of cocones of a cocone under the pairs.
* `PrTensor.PrOp2.exists_pairCocone_iso`, `PrTensor.PrOp2.bijective_post_pairCocone`: a bicolimit
  cocone gives, with second member `V`, a cocone that is universal for functors of two variables.
-/

universe u w

open CategoryTheory Bicategory SSet Simplicial
open InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] {P Q V W : Pr.{w, w, w + 1} k}

variable (P V) in
/-- The pairs with a given second member. -/
def pairAt : V ⥤ P ⥤ (pair P V).total where
  obj v :=
    { obj a := pairObj a v
      map f := pairHom f (𝟙 v)
      map_id a := funext fun i => by fin_cases i <;> rfl
      map_comp f g := funext fun i => by
        fin_cases i
        · rfl
        · exact (Category.comp_id _).symm }
  map s :=
    { app a := pairHom (𝟙 a) s
      naturality a b f := funext fun i => by
        fin_cases i
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.id_comp _).trans (Category.comp_id _).symm }
  map_id v := NatTrans.ext (funext fun a => funext fun i => by fin_cases i <;> rfl)
  map_comp s t := NatTrans.ext (funext fun a => funext fun i => by
    fin_cases i
    · exact (Category.comp_id _).symm
    · rfl)

/-- The pairs with a given second member let the first variable vary. -/
theorem pairAt_obj_eq_single (v : V) (a : P) :
    (pairAt P V).obj v = single (((pairAt P V).obj v).obj a) (0 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_self (((pairAt P V).obj v).obj a) (0 : Fin 2)).symm
    · exact (single_comp_eval_of_ne (((pairAt P V).obj v).obj a)
        (by decide : (0 : Fin 2) ≠ 1)).symm

/-- The pairs with a given first member let the second variable vary. -/
theorem pairAt_flip_obj_eq_single (v : V) (a : P) :
    (pairAt P V).flip.obj a = single (((pairAt P V).obj v).obj a) (1 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_of_ne (((pairAt P V).obj v).obj a)
        (by decide : (1 : Fin 2) ≠ 0)).symm
    · exact (single_comp_eval_self (((pairAt P V).obj v).obj a) (1 : Fin 2)).symm

/-- A 1-cell from a pair to a one-member family is a functor of two variables if it uses both
members of the pair. -/
abbrev IsFold (f : pair P V ⟶ one W) : Prop :=
  ∀ i : Fin 2, f.index i = some (0 : Fin 1)

/-- The functors of the first variable that a functor of two variables gives, one for every object
of the second category. -/
def fixSnd {f : pair P V ⟶ one W} (hf : IsFold f) : V ⥤ (P ⟶ W) where
  obj v :=
    have h : IsCocontinuousLinear k ((pairAt P V).obj v ⋙ Hom.multi f) := by
      rw [pairAt_obj_eq_single v (nonempty_carrier P).some]
      exact Hom.isCocontinuousLinear_single_comp f (hf 0) _
    { functor := (pairAt P V).obj v ⋙ Hom.multi f
      additive := h.1
      linear := h.2.1
      preservesColimits := h.2.2 }
  map s := Functor.whiskerRight ((pairAt P V).map s) (Hom.multi f)
  map_id v := (congrArg (fun u => Functor.whiskerRight u (Hom.multi f))
    ((pairAt P V).map_id v)).trans (Functor.whiskerRight_id _)
  map_comp s t := (congrArg (fun u => Functor.whiskerRight u (Hom.multi f))
    ((pairAt P V).map_comp s t)).trans (Functor.whiskerRight_comp _ _ _)

variable (P V) in
/-- The pairs, as a functor of both members. -/
def pairProd : P × V ⥤ (pair P V).total where
  obj p := pairObj p.1 p.2
  map f := pairHom f.1 f.2
  map_id _ := funext fun i => by fin_cases i <;> rfl
  map_comp _ _ := funext fun i => by fin_cases i <;> rfl

instance : (pairProd P V).Full :=
  ⟨fun {_ _} f => ⟨(f (0 : Fin 2), f (1 : Fin 2)), funext fun i => by fin_cases i <;> rfl⟩⟩

instance : (pairProd P V).EssSurj := Functor.essSurj_of_surj fun x =>
  ⟨(x (0 : Fin 2), x (1 : Fin 2)), funext fun i => by fin_cases i <;> rfl⟩

/-- A morphism of pairs is one of the first members followed by one of the second members. -/
theorem pairHom_eq_comp {a a' : P} {v v' : V} (f : a ⟶ a') (s : v ⟶ v') :
    (pairHom f s : pairObj a v ⟶ pairObj a' v') =
      ((pairAt P V).obj v).map f ≫ ((pairAt P V).map s).app a' := by
  funext i
  fin_cases i
  · exact (Category.comp_id _).symm
  · exact (Category.id_comp _).symm

/-- The 2-cells between functors of two variables are the natural transformations between the
functors of the second variable. -/
theorem existsUnique_fixSnd {f g : pair P V ⟶ one W} (hf : IsFold f) (hg : IsFold g)
    (θ : fixSnd hf ⟶ fixSnd hg) : ∃! η : f ⟶ g, ∀ (v : V) (a : P),
      η.natTrans.app (pairObj a v) (0 : Fin 1) = NatTrans.app (θ.app v) a := by
  obtain ⟨η, hη, huniq⟩ := Hom.existsUnique_whiskerLeft_multi_eq (pairProd P V) (f := f) (g := g)
    (funext fun i => (hf i).trans (hg i).symm)
    { app p := NatTrans.app (θ.app p.2) p.1
      naturality p q u := by
        have h₁ := NatTrans.naturality (θ.app p.2) u.1
        have h₂ := congrArg (fun η => NatTrans.app η q.1) (θ.naturality u.2)
        have hm (h : pair P V ⟶ one W) : (Hom.multi h).map (pairHom u.1 u.2) =
            (Hom.multi h).map (((pairAt P V).obj p.2).map u.1) ≫
              (Hom.multi h).map (((pairAt P V).map u.2).app q.1) :=
          (congrArg (Hom.multi h).map (pairHom_eq_comp u.1 u.2)).trans ((Hom.multi h).map_comp _ _)
        refine (congrArg (· ≫ _) (hm f)).trans ((Category.assoc _ _ _).trans ?_)
        refine (congrArg (_ ≫ ·) h₂).trans ?_
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hm g).symm) }
  exact ⟨η, fun v a => hη (a, v), fun η' h => huniq η' fun p => h p.2 p.1⟩

/-- A 2-cell between functors of two variables is determined by its values at the pairs. -/
theorem hom₂_ext_pairObj {f g : pair P V ⟶ one W} {η θ : f ⟶ g} (h : ∀ (v : V) (a : P),
    η.natTrans.app (pairObj a v) (0 : Fin 1) = θ.natTrans.app (pairObj a v) (0 : Fin 1)) :
    η = θ := by
  refine hom₂_ext (NatTrans.ext (funext fun x => funext fun j => ?_))
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨a, v, rfl⟩ : ∃ (a : P) (v : V), pairObj a v = x :=
    ⟨x (0 : Fin 2), x (1 : Fin 2), funext fun i => by fin_cases i <;> rfl⟩
  exact h v a

variable (P W) in
/-- Cocontinuous linear functors as functors. -/
def functors : (P ⟶ W) ⥤ (P.carrier ⥤ W.carrier) where
  obj F := F.functor
  map η := η

/-- A family of functors of the first variable comes from a functor of two variables if it is
cocontinuous and linear in the second one. -/
theorem exists_fixSnd_iso (B : V ⥤ (P ⟶ W))
    (hB : ∀ a : P, IsCocontinuousLinear k ((B ⋙ functors P W).flip.obj a)) :
    ∃ (h : pair P V ⟶ one W) (hh : IsFold h), Nonempty (fixSnd hh ≅ B) := by
  have hT : IsCocontinuousBilinear k (B ⋙ functors P W).flip :=
    ⟨hB, fun v => ⟨(B.obj v).additive, (B.obj v).linear, (B.obj v).preservesColimits⟩⟩
  refine ⟨Hom.ofBifunctor _ hT, fun _ => rfl, ⟨NatIso.ofComponents (fun v =>
    Pr.Hom.mkIso (NatIso.ofComponents (fun a => Iso.refl _) fun {a a'} f => ?_))
      fun {v v'} s => NatTrans.ext (funext fun a => ?_)⟩⟩
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (_ ≫ ·) (((B ⋙ functors P W).flip.obj a').map_id v)).trans (Category.comp_id _)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (· ≫ _) ((B.obj v).functor.map_id a)).trans (Category.id_comp _)

section

variable {K : SSet.{u}} {X : Diagrams K (Pr.{w, w, w + 1} k)}

variable (V X) in
/-- The diagram of the pairs with second member `V`. -/
abbrev pairs : Diagrams K (PrOp2.{w} k) :=
  ⟨mapDiagram (pairPseudofunctor V) X.as⟩

/-- The family of 2-cells that a 2-cell between functors of two variables gives. -/
def fixCell {f g : pair P V ⟶ one W} (hf : IsFold f) (hg : IsFold g) (η : f ⟶ g) :
    fixSnd hf ⟶ fixSnd hg where
  app v := Functor.whiskerLeft ((pairAt P V).obj v) (Functor.whiskerRight η.natTrans (Pi.eval _ 0))
  naturality _ _ s := NatTrans.ext (funext fun a =>
    congrFun (η.natTrans.naturality (((pairAt P V).map s).app a)) (0 : Fin 1))

/-- The family of invertible 2-cells that an invertible 2-cell gives. -/
def fixIso {f g : pair P V ⟶ one W} (hf : IsFold f) (hg : IsFold g) (e : f ≅ g) :
    fixSnd hf ≅ fixSnd hg where
  hom := fixCell hf hg e.hom
  inv := fixCell hg hf e.inv
  hom_inv_id := NatTrans.ext (funext fun v => NatTrans.ext (funext fun a => congrFun
    (NatTrans.congr_app (congrArg Hom₂.natTrans e.hom_inv_id) (pairObj a v)) (0 : Fin 1)))
  inv_hom_id := NatTrans.ext (funext fun v => NatTrans.ext (funext fun a => congrFun
    (NatTrans.congr_app (congrArg Hom₂.natTrans e.inv_hom_id) (pairObj a v)) (0 : Fin 1)))

variable {G H : pairs V X ⟶ Diagrams.const K (one W)}

/-- The 2-cell of a cocone under the pairs at an edge and an object of the second category. -/
def fixEdge (hG : ∀ x, IsFold (Diagrams.leg G x)) (v : V) {x y : K _⦋0⦌} (e : Edge x y) :
    X.as.map e ≫ (fixSnd (hG y)).obj v ≅ (fixSnd (hG x)).obj v :=
  have h : IsFold ((pairs V X).as.map e ≫ Diagrams.leg G y) := fun i => hG y i
  (fixIso h (hG x) (Diagrams.cell G e)).app v

/-- The 2-cells of a cocone under the pairs at an object of the second category are compatible with
composition. -/
theorem fixEdge_comp (hG : ∀ x, IsFold (Diagrams.leg G x)) (v : V) {x y z : K _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g) :
    (X.as.comp t).hom ▷ (fixSnd (hG z)).obj v ≫ (fixEdge hG v g).hom =
      (α_ _ _ _).hom ≫ X.as.map e ◁ (fixEdge hG v f).hom ≫ (fixEdge hG v e).hom := by
  refine NatTrans.ext (funext fun a => ?_)
  have h := congrFun (NatTrans.congr_app (congrArg Hom₂.natTrans (Diagrams.cell_comp G t))
    (pairObj a v)) (0 : Fin 1)
  refine Eq.trans (congrArg (· ≫ _) ?_) h
  refine congrFun (congrArg (Diagrams.leg G z).functor.map (funext fun i => ?_)) (0 : Fin 1)
  fin_cases i
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

/-- The 2-cells of a cocone under the pairs are natural in the object of the second category. -/
theorem fixEdge_naturality (hG : ∀ x, IsFold (Diagrams.leg G x)) {v v' : V} (s : v ⟶ v')
    {x y : K _⦋0⦌} (e : Edge x y) :
    X.as.map e ◁ (fixSnd (hG y)).map s ≫ (fixEdge hG v' e).hom =
      (fixEdge hG v e).hom ≫ (fixSnd (hG x)).map s := by
  refine NatTrans.ext (funext fun a => ?_)
  have h := congrFun ((Diagrams.cell G e).hom.natTrans.naturality
    (((pairAt (X.as.obj x) V).map s).app a)) (0 : Fin 1)
  refine Eq.trans (congrArg (· ≫ _) ?_) h
  refine congrFun (congrArg (Diagrams.leg G y).functor.map (funext fun i => ?_)) (0 : Fin 1)
  fin_cases i
  · exact ((X.as.map e).functor.map_id a).symm
  · rfl

/-- The cocones under the diagram that a cocone under the pairs with second member `V` gives. -/
def curryCocone (hG : ∀ x, IsFold (Diagrams.leg G x)) : V ⥤ (X ⟶ Diagrams.const K W) where
  obj v := Diagrams.ofCells (fun x => (fixSnd (hG x)).obj v) (fixEdge hG v) (fixEdge_comp hG v)
  map {v v'} s := Diagrams.cellMod
    (F := Diagrams.ofCells (fun x => (fixSnd (hG x)).obj v) (fixEdge hG v) (fixEdge_comp hG v))
    (G := Diagrams.ofCells (fun x => (fixSnd (hG x)).obj v') (fixEdge hG v') (fixEdge_comp hG v'))
    (fun x => (fixSnd (hG x)).map s) fun {x y} e => by
      rw [Diagrams.cell_ofCells, Diagrams.cell_ofCells]
      exact fixEdge_naturality hG s e
  map_id v := Diagrams.modification_ext fun x => (fixSnd (hG x)).map_id v
  map_comp s t := Diagrams.modification_ext fun x => (fixSnd (hG x)).map_comp s t

/-- The 2-cells of the cocones that a cocone under the pairs gives. -/
theorem cell_curryCocone (hG : ∀ x, IsFold (Diagrams.leg G x)) (v : V) {x y : K _⦋0⦌}
    (e : Edge x y) : Diagrams.cell ((curryCocone hG).obj v) e = fixEdge hG v e :=
  Diagrams.cell_ofCells (h := fixEdge_comp hG v) e

/-- The morphisms of cocones under the pairs are the natural transformations between the families of
cocones. -/
theorem existsUnique_curryCocone (hG : ∀ x, IsFold (Diagrams.leg G x))
    (hH : ∀ x, IsFold (Diagrams.leg H x)) (θ : curryCocone hG ⟶ curryCocone hH) :
    ∃! m : G ⟶ H, ∀ (x : K _⦋0⦌) (v : V) (a : X.as.obj x),
      (m.app x).natTrans.app (pairObj a v) (0 : Fin 1) = NatTrans.app ((θ.app v).app x) a := by
  choose m hm huniq using fun x => existsUnique_fixSnd (hG x) (hH x)
    { app v := (θ.app v).app x
      naturality v v' s := congrArg (fun m => m.app x) (θ.naturality s) }
  refine ⟨Diagrams.cellMod (F := G) (G := H) m fun {x y} e => hom₂_ext_pairObj fun v a => ?_, hm,
    fun m' hm' => Diagrams.modification_ext fun x => huniq x _ (hm' x)⟩
  have h := congrArg (fun η => NatTrans.app η a) (Diagrams.comm (θ.app v) e)
  rw [cell_curryCocone, cell_curryCocone] at h
  exact (congrArg (· ≫ _) (hm y v ((X.as.map e).functor.obj a))).trans
    (h.trans (congrArg (_ ≫ ·) (hm x v a).symm))

/-- The natural transformation of a morphism of cocones under the pairs. -/
def curryMod (hG : ∀ x, IsFold (Diagrams.leg G x)) (hH : ∀ x, IsFold (Diagrams.leg H x))
    (m : G ⟶ H) : curryCocone hG ⟶ curryCocone hH where
  app v := Diagrams.cellMod (F := (curryCocone hG).obj v) (G := (curryCocone hH).obj v)
    (fun x => (fixCell (hG x) (hH x) (m.app x)).app v) fun {x y} e => by
      rw [cell_curryCocone, cell_curryCocone]
      exact NatTrans.ext (funext fun a => congrFun (NatTrans.congr_app
        (congrArg Hom₂.natTrans (Diagrams.comm m e)) (pairObj a v)) (0 : Fin 1))
  naturality _ _ s := Diagrams.modification_ext fun x =>
    (fixCell (hG x) (hH x) (m.app x)).naturality s

/-- A morphism of cocones under the pairs is determined by its values at the pairs. -/
theorem mod_ext_pairObj {m m' : G ⟶ H} (h : ∀ (x : K _⦋0⦌) (v : V) (a : X.as.obj x),
    (m.app x).natTrans.app (pairObj a v) (0 : Fin 1) =
      (m'.app x).natTrans.app (pairObj a v) (0 : Fin 1)) : m = m' :=
  Diagrams.modification_ext fun x => hom₂_ext_pairObj (h x)

/-- The isomorphisms of cocones under the pairs are the natural isomorphisms. -/
theorem exists_iso_of_curryCocone {hG : ∀ x, IsFold (Diagrams.leg G x)}
    {hH : ∀ x, IsFold (Diagrams.leg H x)} (θ : curryCocone hG ≅ curryCocone hH) :
    ∃ i : G ≅ H, ∀ (x : K _⦋0⦌) (v : V) (a : X.as.obj x),
      (i.hom.app x).natTrans.app (pairObj a v) (0 : Fin 1) =
        NatTrans.app ((θ.hom.app v).app x) a := by
  obtain ⟨m, hm, -⟩ := existsUnique_curryCocone hG hH θ.hom
  obtain ⟨n, hn, -⟩ := existsUnique_curryCocone hH hG θ.inv
  refine ⟨⟨m, n, mod_ext_pairObj fun x v a => ?_, mod_ext_pairObj fun x v a => ?_⟩, hm⟩
  · exact (congrArg₂ (· ≫ ·) (hm x v a) (hn x v a)).trans
      (congrArg (fun t => NatTrans.app (t.app x) a) (θ.hom_inv_id_app v))
  · exact (congrArg₂ (· ≫ ·) (hn x v a) (hm x v a)).trans
      (congrArg (fun t => NatTrans.app (t.app x) a) (θ.inv_hom_id_app v))

end

section

variable {K : SSet.{u}} {X : Diagrams K (Pr.{w, w, w + 1} k)} {L : Pr.{w, w, w + 1} k}
  (c : X ⟶ Diagrams.const K L)

variable (V) in
/-- The cocone under the pairs that a cocone under the first members gives. -/
abbrev pairCocone : pairs V X ⟶ Diagrams.const K (pair L V) :=
  Diagrams.mapCocone (pairPseudofunctor V) c

/-- The cocone under the pairs composed with a functor of two variables consists of functors of two
variables. -/
theorem isFold_pairCocone_comp {h : pair L V ⟶ one W} (hh : IsFold h) (x : K _⦋0⦌) :
    IsFold (Diagrams.leg (pairCocone V c ≫ Diagrams.constMap K h) x) :=
  fun i => hh i

/-- The 2-cells of the cocone under the pairs composed with a functor of two variables. -/
theorem fixEdge_pairCocone {h : pair L V ⟶ one W} (hh : IsFold h) (v : V) {x y : K _⦋0⦌}
    (e : Edge x y) : fixEdge (isFold_pairCocone_comp c hh) v e =
      Diagrams.cell (c ≫ Diagrams.constMap K ((fixSnd hh).obj v)) e := by
  refine Iso.ext (NatTrans.ext (funext fun a => ?_))
  refine (congrFun (congrArg (fun η => η.natTrans.app (pairObj a v))
    (Diagrams.cell_comp_constMap (pairCocone V c) h e)) (0 : Fin 1)).trans
      (Eq.trans ?_ (congrArg (fun η => NatTrans.app η a)
        (Diagrams.cell_comp_constMap c ((fixSnd hh).obj v) e)).symm)
  refine congrArg (_ ≫ ·) (congrFun (congrArg h.functor.map ?_) (0 : Fin 1))
  refine (congrArg (fun η => η.natTrans.app (pairObj a v))
    (Diagrams.cell_mapCocone (pairPseudofunctor V) c e)).trans (funext fun i => ?_)
  fin_cases i
  · exact Category.id_comp _
  · exact Category.id_comp _

/-- The family of cocones of the cocone under the pairs composed with a functor of two variables. -/
def curryPairCocone {h : pair L V ⟶ one W} (hh : IsFold h) :
    fixSnd hh ⋙ Diagrams.post c W ≅ curryCocone (isFold_pairCocone_comp c hh) :=
  NatIso.ofComponents (fun v => Diagrams.isoMk (fun x => Iso.refl _)
    (Diagrams.cellMod (F := c ≫ Diagrams.constMap K ((fixSnd hh).obj v))
      (G := (curryCocone (isFold_pairCocone_comp c hh)).obj v) (fun x => 𝟙 _) fun {x y} e => by
        rw [cell_curryCocone, fixEdge_pairCocone c hh]
        exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)).naturality)
    fun {v v'} s => Diagrams.modification_ext fun x => NatTrans.ext (funext fun a => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrFun (congrArg h.functor.map (funext fun i => ?_)) (0 : Fin 1)
      fin_cases i
      · exact ((Diagrams.leg c x).functor.map_id a).symm
      · rfl)

/-- Being cocontinuous and linear passes along natural isomorphisms. -/
theorem isCocontinuousLinear_of_iso {F F' : V.carrier ⥤ W.carrier} (e : F ≅ F')
    (h : IsCocontinuousLinear k F) : IsCocontinuousLinear k F' := by
  obtain ⟨_, _, _⟩ := h
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e,
    Limits.preservesColimits_of_natIso e⟩

/-- A functor of two variables is cocontinuous and linear in the second one. -/
theorem isCocontinuousLinear_flip {f : pair P V ⟶ one W} (hf : IsFold f) (a : P) :
    IsCocontinuousLinear k ((pairAt P V).flip.obj a ⋙ Hom.multi f) := by
  rw [pairAt_flip_obj_eq_single (nonempty_carrier V).some a]
  exact Hom.isCocontinuousLinear_single_comp f (hf 1) _

variable (X W) in
/-- The value of the 1-cell of a cocone at an object. -/
def evalCocone (x : K _⦋0⦌) (a : X.as.obj x) : (X ⟶ Diagrams.const K W) ⥤ W.carrier where
  obj F := (Diagrams.leg F x).functor.obj a
  map m := NatTrans.app (m.app x) a

/-- A cocone of locally presentable categories *detects cocontinuity* if a family of cocontinuous
linear functors on its vertex is cocontinuous and linear in the index as soon as this holds at the
objects that come from the diagram. -/
def Detects : Prop :=
  ∀ {V W : Pr.{w, w, w + 1} k} (B : V ⥤ (L ⟶ W)), (∀ (x : K _⦋0⦌) (a : X.as.obj x),
    IsCocontinuousLinear k ((B ⋙ functors L W).flip.obj ((Diagrams.leg c x).functor.obj a))) →
      ∀ l : L, IsCocontinuousLinear k ((B ⋙ functors L W).flip.obj l)

variable {c} (hc : Diagrams.IsBicolimit c)
include hc

/-- Every cocone of functors of two variables under the pairs is the composite of the cocone of a
bicolimit with a functor of two variables. -/
theorem exists_pairCocone_iso (hd : Detects c) {G : pairs V X ⟶ Diagrams.const K (one W)}
    (hG : ∀ x, IsFold (Diagrams.leg G x)) : ∃ h : pair L V ⟶ one W, IsFold h ∧
      Nonempty (pairCocone V c ≫ Diagrams.constMap K h ≅ G) := by
  have := hc W
  let ε : (curryCocone hG ⋙ (Diagrams.post c W).inv) ⋙ Diagrams.post c W ≅ curryCocone hG :=
    Functor.isoWhiskerLeft (curryCocone hG) (Diagrams.post c W).asEquivalence.counitIso
  obtain ⟨h, hh, ⟨i⟩⟩ := exists_fixSnd_iso (curryCocone hG ⋙ (Diagrams.post c W).inv)
    (hd _ fun x a => isCocontinuousLinear_of_iso
      (Functor.isoWhiskerRight ε.symm (evalCocone W X x a)) (isCocontinuousLinear_flip (hG x) a))
  obtain ⟨j, -⟩ := exists_iso_of_curryCocone
    ((curryPairCocone c hh).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ ε)
  exact ⟨h, hh, ⟨j⟩⟩

/-- The 2-cells between functors of two variables out of the vertex are the morphisms of cocones
under the pairs. -/
theorem bijective_post_pairCocone {h h' : pair L V ⟶ one W} (hh : IsFold h) (hh' : IsFold h') :
    Function.Bijective fun η : h ⟶ h' => (Diagrams.post (pairCocone V c) (one W)).map η := by
  have := hc W
  refine ⟨fun η θ H => hom₂_ext_pairObj fun v l => ?_, fun m => ?_⟩
  · have key : (fixCell hh hh' η).app v = (fixCell hh hh' θ).app v := by
      refine (Diagrams.post c W).map_injective (Diagrams.modification_ext fun x => ?_)
      exact NatTrans.ext (funext fun a => congrArg (fun m : pairCocone V c ≫
        Diagrams.constMap K h ⟶ pairCocone V c ≫ Diagrams.constMap K h' =>
          (m.app x).natTrans.app (pairObj a v) (0 : Fin 1)) H)
    exact congrArg (fun η => NatTrans.app η l) key
  · let τ : fixSnd hh ⋙ Diagrams.post c W ⟶ fixSnd hh' ⋙ Diagrams.post c W :=
      (curryPairCocone c hh).hom ≫ curryMod _ _ m ≫ (curryPairCocone c hh').inv
    obtain ⟨η, hη, -⟩ := existsUnique_fixSnd hh hh'
      { app v := (Diagrams.post c W).preimage (τ.app v)
        naturality v v' s := (Diagrams.post c W).map_injective (by
          rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
          exact τ.naturality s) }
    refine ⟨η, mod_ext_pairObj fun x v a => (hη v _).trans ?_⟩
    exact (congrArg (fun m => NatTrans.app (m.app x) a)
      ((Diagrams.post c W).map_preimage (τ.app v))).trans
        ((Category.id_comp _).trans (Category.comp_id _))

end

end PrTensor.PrOp2

end
