import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFaces

/-!
# Moving the last vertex of slices along an arrow

An arrow between the objects of two vertices of a coherent nerve gives a map of slices: compose
the maps to the last vertex with it. This commutes with forgetting the last vertex, and it is a
bijection on the simplices with vertices in a class of objects on which composition with the arrow
is bijective.

## Main definitions

* `Canon.coherentNerve.push`

## Main results

* `Canon.coherentNerve.push_comp_forget`
* `Canon.coherentNerve.existsUnique_push_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m : SimplexCategoryᵒᵖ}

section ofUnique

variable (o : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → C)
  (R : ∀ a b (L : SimplexCategoryᵒᵖ), (nerve (a ⟶ b)).obj L → (o a ⟶[SSet.{0}] o b).obj L → Prop)
  (h : ∀ a b L p, ∃! f, R a b L p f)
  (hmap : ∀ a b L L' (g : L ⟶ L') p f, R a b L p f →
    R a b L' ((nerve (a ⟶ b)).map g p) ((o a ⟶[SSet.{0}] o b).map g f))
  (hid : ∀ a L z, R a a L ((eId SSet.{0} a).app L z) ((eId SSet.{0} (o a)).app L PUnit.unit))
  (hcomp : ∀ a b c L p q f g, R a b L p f → R b c L q g →
    R a c L ((eComp SSet.{0} a b c).app L (p, q)) (compAt f g))

/-- The simplex with given objects whose maps are singled out by a relation which restrictions,
identities and composites satisfy. -/
noncomputable def ofUnique : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj a := ForgetEnrichment.of SSet.{0} (o a)
  map a b :=
    { app := fun L ↦ ↾fun p ↦ (h a b L p).choose
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        ((h a b L' _).choose_spec.2 _ (hmap a b L L' g p _ (h a b L p).choose_spec.1)).symm }
  map_id a := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ((h a a L _).choose_spec.2 _ (hid a L z)).symm)
  map_comp a b c := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    ((h a c L _).choose_spec.2 _ (hcomp a b c L p.1 p.2 _ _ (h a b L p.1).choose_spec.1
      (h b c L p.2).choose_spec.1)).symm)

theorem ofUnique_spec {a b} {L : SimplexCategoryᵒᵖ} (p : (nerve (a ⟶ b)).obj L) :
    R a b L p (((ofUnique o R h hmap hid hcomp).map a b).app L p) :=
  (h a b L p).choose_spec.1

theorem eq_ofUnique {a b} {L : SimplexCategoryᵒᵖ} {p : (nerve (a ⟶ b)).obj L}
    {f : (o a ⟶[SSet.{0}] o b).obj L} (hf : R a b L p f) :
    f = ((ofUnique o R h hmap hid hcomp).map a b).app L p :=
  (h a b L p).choose_spec.2 f hf

end ofUnique

/-- Simplices of a coherent nerve with equal objects and maps are equal. -/
theorem simplex_hext {σ σ' : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    (hobj : ∀ a, objAt σ a = objAt σ' a)
    (hmap : ∀ a b L (p : (nerve (a ⟶ b)).obj L), (σ.map a b).app L p ≍ (σ'.map a b).app L p) :
    σ = σ' := by
  obtain ⟨o, f, _, _⟩ := σ
  obtain ⟨o', f', _, _⟩ := σ'
  obtain rfl : o = o' := funext hobj
  obtain rfl : f = f' := funext fun a ↦ funext fun b ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ eq_of_heq (hmap a b L p))
  rfl

theorem eq_last_of_path {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (a ⟶ b)).obj L) (ha : a.as.down = Fin.last _) :
    a = b := by
  have h : a.as.down ≤ b.as.down :=
    ULift.down_le.2 (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0))
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain rfl : a = Fin.last _ := ha
  obtain rfl : b = Fin.last _ := le_antisymm (Fin.le_last _) h
  rfl

/-- An arrow out of an object. -/
structure Out (A : C) where
  /-- The target of the arrow. -/
  obj : C
  /-- The arrow. -/
  hom : (A ⟶[SSet.{0}] obj).obj (op ⦋0⦌)

/-- An arrow as one out of an equal object. -/
def Out.ofEq {A A' : C} (e : A = A') (o : Out A) : Out A' :=
  e ▸ o

theorem Out.ofEq_obj {A A' : C} (e : A = A') (o : Out A) : (o.ofEq e).obj = o.obj := by
  subst e
  rfl

theorem Out.ofEq_hom_heq {A A' : C} (e : A = A') (o : Out A) : (o.ofEq e).hom ≍ o.hom := by
  subst e
  rfl

theorem Out.ofEq_eq {A A' B B' : C} (eA : A = A') (eB : B = B')
    {ι : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)} {ι' : (A' ⟶[SSet.{0}] B').obj (op ⦋0⦌)} (h : ι' ≍ ι) :
    Out.ofEq eA ⟨B, ι⟩ = ⟨B', ι'⟩ := by
  subst eA eB
  rw [eq_of_heq h]
  rfl

variable {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌)) (x' : (SSet.overVertex w).obj m)

/-- The given arrow at the last vertex, identities at the others. -/
noncomputable def outArrow (a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    Out (objAt x'.1 a) :=
  if h : a.as.down = Fin.last _ then Out.ofEq (point_eq x' a h) ⟨point v, φ⟩
  else ⟨_, (eId SSet.{0} (objAt x'.1 a)).app (op ⦋0⦌) PUnit.unit⟩

/-- A map of the composed simplex: it agrees with the given maps composed with the arrows and is
the identity at the last vertex. -/
def IsPushed {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (a ⟶ b)).obj L)
    (f : ((outArrow φ x' a).obj ⟶[SSet.{0}] (outArrow φ x' b).obj).obj L) : Prop :=
  compAt (constAt (outArrow φ x' a).hom L) f =
      compAt ((x'.1.map a b).app L p) (constAt (outArrow φ x' b).hom L) ∧
    (a.as.down = Fin.last _ → f ≍ (eId SSet.{0} (outArrow φ x' a).obj).app L PUnit.unit)

theorem constAt_outArrow_comp {a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (ha : a.as.down ≠ Fin.last _) {B : C} {L : SimplexCategoryᵒᵖ}
    (f : ((outArrow φ x' a).obj ⟶[SSet.{0}] B).obj L) :
    compAt (constAt (outArrow φ x' a).hom L) f ≍ f := by
  have e : outArrow φ x' a = ⟨_, (eId SSet.{0} (objAt x'.1 a)).app (op ⦋0⦌) PUnit.unit⟩ :=
    dif_neg ha
  revert f
  rw [e]
  exact fun f ↦ heq_of_eq ((congrArg (fun g ↦ compAt g f) (constAt_eId _ L)).trans
    (coherentTriangle.eId_comp_apply _))

theorem existsUnique_isPushed {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (a ⟶ b)).obj L) : ∃! f, IsPushed φ x' p f := by
  by_cases ha : a.as.down = Fin.last _
  · obtain rfl := eq_last_of_path p ha
    refine ⟨(eId SSet.{0} (outArrow φ x' a).obj).app L PUnit.unit, ⟨?_, fun _ ↦ HEq.rfl⟩,
      fun f hf ↦ eq_of_heq (hf.2 ha)⟩
    rw [map_self_eq_eId x'.1 a L p]
    exact (coherentTriangle.comp_eId_apply _).trans (coherentTriangle.eId_comp_apply _).symm
  · let g := compAt ((x'.1.map a b).app L p) (constAt (outArrow φ x' b).hom L)
    have e : (outArrow φ x' a).obj = objAt x'.1 a :=
      congrArg Out.obj (dif_neg ha : outArrow φ x' a = _)
    let f : ((outArrow φ x' a).obj ⟶[SSet.{0}] (outArrow φ x' b).obj).obj L :=
      cast (congrArg (fun A ↦ (A ⟶[SSet.{0}] (outArrow φ x' b).obj).obj L) e.symm) g
    refine ⟨f, ⟨eq_of_heq ((constAt_outArrow_comp φ x' ha f).trans (cast_heq _ g)),
      fun h ↦ absurd h ha⟩, fun f' hf' ↦ eq_of_heq ?_⟩
    exact ((constAt_outArrow_comp φ x' ha f').symm.trans (heq_of_eq hf'.1)).trans
      (cast_heq _ g).symm

theorem IsPushed.map {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L L' : SimplexCategoryᵒᵖ} {p : (nerve (a ⟶ b)).obj L} {f} (hf : IsPushed φ x' p f)
    (g : L ⟶ L') : IsPushed φ x' ((nerve (a ⟶ b)).map g p)
      (((outArrow φ x' a).obj ⟶[SSet.{0}] (outArrow φ x' b).obj).map g f) := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · refine (congrArg (fun c ↦ compAt c _) (map_constAt _ g).symm).trans ?_
    refine (map_compAt g _ _).symm.trans ((congrArg _ hf.1).trans ?_)
    refine (map_compAt g _ _).trans (congrArg₂ compAt ?_ (map_constAt _ g))
    exact (NatTrans.naturality_apply (x'.1.map a b) g p).symm
  · obtain rfl := eq_last_of_path p ha
    exact heq_of_eq ((congrArg _ (eq_of_heq (hf.2 ha))).trans
      (NatTrans.naturality_apply (eId SSet.{0} (outArrow φ x' a).obj) g PUnit.unit).symm)

/-- A simplex of the slice with the arrow composed at the last vertex. -/
noncomputable def pushed : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj
    (op ⦋m.unop.len + 1⦌) :=
  ofUnique (fun a ↦ (outArrow φ x' a).obj) (fun _ _ _ p f ↦ IsPushed φ x' p f)
    (fun _ _ _ p ↦ existsUnique_isPushed φ x' p) (fun _ _ _ _ g _ _ hf ↦ hf.map φ x' g)
    (fun a L z ↦ ⟨by
      rw [map_self_eq_eId x'.1 a L]
      exact (coherentTriangle.comp_eId_apply _).trans (coherentTriangle.eId_comp_apply _).symm,
      fun _ ↦ HEq.rfl⟩)
    (fun a b c L p q f g hf hg ↦ ⟨by
      refine (compAt_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun q ↦ compAt q g) hf.1).trans ?_
      refine (compAt_assoc _ _ _).trans ?_
      refine (congrArg (compAt _) hg.1).trans ?_
      refine (compAt_assoc _ _ _).symm.trans ?_
      exact congrArg (fun r ↦ compAt r (constAt (outArrow φ x' c).hom L))
        (congr_arg (fun F ↦ F.app L (p, q)) (x'.1.map_comp a b c)).symm,
    fun ha ↦ by
      obtain rfl := eq_last_of_path p ha
      obtain rfl := eq_last_of_path q ha
      refine heq_of_eq ?_
      rw [eq_of_heq (hf.2 ha), eq_of_heq (hg.2 ha)]
      exact coherentTriangle.eId_comp_apply _⟩)

theorem isPushed_map {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (a ⟶ b)).obj L) :
    IsPushed φ x' p (((pushed φ x').map a b).app L p) :=
  (existsUnique_isPushed φ x' p).choose_spec.1

theorem eq_pushed {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1⦌)}
    (o : ∀ a, Out (objAt x'.1 a)) (ho : ∀ a, outArrow φ x' a = o a)
    (hobj : ∀ a, (o a).obj = objAt σ a)
    (hσ : ∀ a b L (p : (nerve (a ⟶ b)).obj L), ∃ g : ((o a).obj ⟶[SSet.{0}] (o b).obj).obj L,
      g ≍ (σ.map a b).app L p ∧
      compAt (constAt (o a).hom L) g = compAt ((x'.1.map a b).app L p) (constAt (o b).hom L)) :
    pushed φ x' = σ := by
  obtain rfl : outArrow φ x' = o := funext ho
  refine simplex_hext (fun a ↦ hobj a) fun a b L p ↦ ?_
  obtain ⟨g, hg, hg'⟩ := hσ a b L p
  refine (heq_of_eq ((existsUnique_isPushed φ x' p).choose_spec.2 g ⟨hg', fun ha ↦ ?_⟩).symm).trans
    hg
  obtain rfl := eq_last_of_path p ha
  exact hg.trans ((heq_of_eq (map_self_eq_eId σ a L p)).trans
    (congr_arg_heq (fun B ↦ (eId SSet.{0} B).app L PUnit.unit) (hobj a).symm))

variable {φ x'}

theorem objAt_pushed_of_last {a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (ha : a.as.down = Fin.last _) : objAt (pushed φ x') a = point v :=
  (congrArg Out.obj (dif_pos ha : outArrow φ x' a = _)).trans (Out.ofEq_obj _ _)

/-- The arrows at the vertices commute with restriction. -/
theorem outArrow_map {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (a : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1 + 1)))) :
    outArrow φ ((SSet.overVertex w).map g x') a = outArrow φ x'
      ((SimplicialThickening.functor
        (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap).obj a) := by
  let F := SimplicialThickening.functor (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap
  by_cases h : a.as.down = Fin.last _
  · have h' : (F.obj a).as.down = Fin.last _ :=
      (congrArg (SSet.overVertex.extendLast g.unop).toOrderHom h).trans
        (SSet.overVertex.extendLast_last g.unop)
    exact (dif_pos h).trans (dif_pos h' : outArrow φ x' (F.obj a) = _).symm
  · have h' : (F.obj a).as.down ≠ Fin.last _ := extendLast_ne_last g.unop h
    exact (dif_neg h).trans (dif_neg h' : outArrow φ x' (F.obj a) = _).symm

/-- Composing with the arrow at the last vertex commutes with restriction. -/
theorem pushed_map {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') :
    pushed φ ((SSet.overVertex w).map g x') =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SSet.overVertex.extendLast g.unop).op (pushed φ x') :=
  eq_pushed φ _ _ (outArrow_map g) (fun _ ↦ rfl) fun _ _ L p ↦
    ⟨_, HEq.rfl, (isPushed_map φ x'
      (((SimplicialThickening.functor
        (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap).map _ _).app L p)).1⟩

variable (φ)

/-- Composing the maps to the last vertex with an arrow, as a map of slices. -/
noncomputable def push : SSet.overVertex w ⟶ SSet.overVertex v where
  app _ := ↾fun x' ↦ ⟨pushed φ x', vertex_ext (objAt_pushed_of_last (φ := φ) (x' := x')
    (a := ⟨⟨Fin.last _⟩⟩) rfl)⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (pushed_map g)

variable {φ} in
/-- Away from the last vertex the maps of the composed simplex are the given ones. -/
theorem pushed_map_heq {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (ha : a.as.down ≠ Fin.last _) (hb : b.as.down ≠ Fin.last _) {L : SimplexCategoryᵒᵖ}
    (p : (nerve (a ⟶ b)).obj L) :
    ((pushed φ x').map a b).app L p ≍ (x'.1.map a b).app L p := by
  have h : compAt ((x'.1.map a b).app L p) (constAt (outArrow φ x' b).hom L) ≍
      (x'.1.map a b).app L p := by
    rw [show outArrow φ x' b = ⟨_, (eId SSet.{0} (objAt x'.1 b)).app (op ⦋0⦌) PUnit.unit⟩
      from dif_neg hb]
    exact heq_of_eq ((congrArg (compAt _) (constAt_eId _ L)).trans
      (coherentTriangle.comp_eId_apply _))
  exact ((constAt_outArrow_comp φ x' ha _).symm.trans
    (heq_of_eq (isPushed_map φ x' p).1)).trans h

variable {φ} in
/-- Into the last vertex the maps of the composed simplex are the given ones followed by the
arrow. -/
theorem pushed_map_heq_comp {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (ha : a.as.down ≠ Fin.last _) (hb : b.as.down = Fin.last _) {L : SimplexCategoryᵒᵖ}
    (p : (nerve (a ⟶ b)).obj L) {f : (objAt x'.1 a ⟶[SSet.{0}] point w).obj L}
    (hf : f ≍ (x'.1.map a b).app L p) :
    ((pushed φ x').map a b).app L p ≍ compAt f (constAt φ L) := by
  refine ((constAt_outArrow_comp φ x' ha _).symm.trans
    (heq_of_eq (isPushed_map φ x' p).1)).trans ?_
  have key : ∀ {B : C} (e : point w = B) (o : Out B), o = Out.ofEq e ⟨point v, φ⟩ →
      ∀ g : (objAt x'.1 a ⟶[SSet.{0}] B).obj L, g ≍ f →
      compAt g (constAt o.hom L) ≍ compAt f (constAt φ L) := by
    rintro _ rfl _ rfl g hg
    rw [eq_of_heq hg]
    rfl
  exact key (point_eq x' b hb) _ (dif_pos hb) _ hf.symm

/-- Composing with an arrow at the last vertex keeps the other vertices. -/
theorem push_comp_forget : push φ ≫ SSet.overVertex.forget v = SSet.overVertex.forget w := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x' ↦ ?_
  let F := SimplicialThickening.functor (SSet.overVertex.initialFace m.unop).toOrderHom.uliftMap
  have ha : ∀ a, (F.obj a).as.down ≠ Fin.last _ := fun a ↦ (Fin.castSucc_lt_last a.as.down).ne
  exact simplex_hext (fun a ↦ congrArg Out.obj (dif_neg (ha a) : outArrow φ x' (F.obj a) = _))
    fun a b L p ↦ pushed_map_heq (ha a) (ha b) ((F.map a b).app L p)

/-- An arrow into an object. -/
structure In (B : C) where
  /-- The source of the arrow. -/
  obj : C
  /-- The arrow. -/
  hom : (obj ⟶[SSet.{0}] B).obj (op ⦋0⦌)

/-- An arrow as one into an equal object. -/
def In.ofEq {B B' : C} (e : B = B') (i : In B) : In B' :=
  e ▸ i

theorem In.ofEq_obj {B B' : C} (e : B = B') (i : In B) : (i.ofEq e).obj = i.obj := by
  subst e
  rfl

theorem In.ofEq_hom_heq {B B' : C} (e : B = B') (i : In B) : (i.ofEq e).hom ≍ i.hom := by
  subst e
  rfl

theorem In.out_eq_of_eq_id {B : C} (i : In B)
    (e : i = ⟨B, (eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit⟩) :
    (⟨i.obj, (eId SSet.{0} i.obj).app (op ⦋0⦌) PUnit.unit⟩ : Out i.obj) = ⟨B, i.hom⟩ := by
  subst e
  rfl

variable {φ} in
theorem In.bijective_comp_ofEq {X B : C} (e : point v = B) {L : SimplexCategoryᵒᵖ}
    (h : Function.Bijective fun f : (X ⟶[SSet.{0}] point w).obj L ↦ compAt f (constAt φ L)) :
    Function.Bijective fun f : (X ⟶[SSet.{0}] ((⟨point w, φ⟩ : In (point v)).ofEq e).obj).obj L ↦
      compAt f (constAt ((⟨point w, φ⟩ : In (point v)).ofEq e).hom L) := by
  subst e
  exact h

theorem In.bijective_comp_id {X B : C} (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun f : (X ⟶[SSet.{0}] B).obj L ↦
      compAt f (constAt ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit) L) :=
  have h : ∀ f : (X ⟶[SSet.{0}] B).obj L,
      compAt f (constAt ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit) L) = f := fun f ↦
    (congrArg (compAt f) (constAt_eId _ L)).trans (coherentTriangle.comp_eId_apply _)
  ⟨fun f f' e ↦ (h f).symm.trans (e.trans (h f')), fun f ↦ ⟨f, h f⟩⟩

variable (Q : C → Prop)

/-- Composing with an arrow is bijective on the simplices of the slices with vertices in a class
of objects on whose maps to the source it is bijective. -/
theorem existsUnique_push_eq
    (hQ : ∀ {X : C}, Q X → ∀ L, Function.Bijective
      fun f : (X ⟶[SSet.{0}] point w).obj L ↦ compAt f (constAt φ L))
    (y : (SSet.overVertex v).obj m) (hy : ∀ a, a.as.down ≠ Fin.last _ → Q (objAt y.1 a)) :
    ∃! x, (push φ).app m x = y := by
  classical
  let ι (a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) : In (objAt y.1 a) :=
    if h : a.as.down = Fin.last _ then (⟨point w, φ⟩ : In (point v)).ofEq (point_eq y a h)
    else ⟨_, (eId SSet.{0} (objAt y.1 a)).app (op ⦋0⦌) PUnit.unit⟩
  have hι : ∀ {a}, a.as.down ≠ Fin.last _ →
      ι a = ⟨_, (eId SSet.{0} (objAt y.1 a)).app (op ⦋0⦌) PUnit.unit⟩ := fun h ↦ dif_neg h
  let R (a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
      (L : SimplexCategoryᵒᵖ) (p : (nerve (a ⟶ b)).obj L)
      (f : ((ι a).obj ⟶[SSet.{0}] (ι b).obj).obj L) : Prop :=
    compAt f (constAt (ι b).hom L) = compAt (constAt (ι a).hom L) ((y.1.map a b).app L p) ∧
      (a.as.down = Fin.last _ → f ≍ (eId SSet.{0} (ι a).obj).app L PUnit.unit)
  have hR : ∀ a b L p, ∃! f, R a b L p f := by
    intro a b L p
    by_cases ha : a.as.down = Fin.last _
    · obtain rfl := eq_last_of_path p ha
      refine ⟨(eId SSet.{0} (ι a).obj).app L PUnit.unit, ⟨?_, fun _ ↦ HEq.rfl⟩,
        fun f hf ↦ eq_of_heq (hf.2 ha)⟩
      rw [map_self_eq_eId y.1 a L p]
      exact (coherentTriangle.eId_comp_apply _).trans (coherentTriangle.comp_eId_apply _).symm
    · have hb : Function.Bijective fun f : ((ι a).obj ⟶[SSet.{0}] (ι b).obj).obj L ↦
          compAt f (constAt (ι b).hom L) := by
        by_cases hb : b.as.down = Fin.last _
        · rw [show ι b = (⟨point w, φ⟩ : In (point v)).ofEq (point_eq y b hb) from dif_pos hb]
          exact In.bijective_comp_ofEq _
            (hQ ((congrArg (fun i ↦ Q (In.obj i)) (hι ha)).mpr (hy a ha)) L)
        · rw [hι hb]
          exact In.bijective_comp_id L
      obtain ⟨f, hf⟩ := hb.2 (compAt (constAt (ι a).hom L) ((y.1.map a b).app L p))
      exact ⟨f, ⟨hf, fun h ↦ absurd h ha⟩, fun f' hf' ↦ hb.1 (hf'.1.trans hf.symm)⟩
  let x₀ := ofUnique (m := op ⦋m.unop.len + 1⦌) (fun a ↦ (ι a).obj) R hR
    (fun a b L L' g p f hf ↦ by
      refine ⟨?_, fun ha ↦ ?_⟩
      · refine (congrArg (compAt _) (map_constAt _ g).symm).trans ?_
        refine (map_compAt g _ _).symm.trans ((congrArg _ hf.1).trans ?_)
        refine (map_compAt g _ _).trans (congrArg₂ compAt (map_constAt _ g) ?_)
        exact (NatTrans.naturality_apply (y.1.map a b) g p).symm
      · obtain rfl := eq_last_of_path p ha
        exact heq_of_eq ((congrArg _ (eq_of_heq (hf.2 ha))).trans
          (NatTrans.naturality_apply (eId SSet.{0} (ι a).obj) g PUnit.unit).symm))
    (fun a L z ↦ ⟨by
      rw [map_self_eq_eId y.1 a L]
      exact (coherentTriangle.eId_comp_apply _).trans (coherentTriangle.comp_eId_apply _).symm,
      fun _ ↦ HEq.rfl⟩)
    (fun a b c L p q f g hf hg ↦ ⟨by
      refine (compAt_assoc _ _ _).trans ?_
      refine (congrArg (compAt f) hg.1).trans ?_
      refine (compAt_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun r ↦ compAt r _) hf.1).trans ?_
      refine (compAt_assoc _ _ _).trans ?_
      exact congrArg (compAt (constAt (ι a).hom L))
        (congr_arg (fun F ↦ F.app L (p, q)) (y.1.map_comp a b c)).symm,
    fun ha ↦ by
      obtain rfl := eq_last_of_path p ha
      obtain rfl := eq_last_of_path q ha
      refine heq_of_eq ?_
      rw [eq_of_heq (hf.2 ha), eq_of_heq (hg.2 ha)]
      exact coherentTriangle.eId_comp_apply _⟩)
  let x : (SSet.overVertex w).obj m := ⟨x₀, vertex_ext <| by
    show (ι ⟨⟨Fin.last _⟩⟩).obj = point w
    exact (congrArg In.obj (dif_pos rfl : ι ⟨⟨Fin.last _⟩⟩ = _)).trans (In.ofEq_obj _ _)⟩
  have hx : (push φ).app m x = y := Subtype.ext <| by
    refine eq_pushed φ x (fun a ↦ ⟨objAt y.1 a, (ι a).hom⟩) (fun a ↦ ?_) (fun _ ↦ rfl)
      fun a b L p ↦ ⟨_, HEq.rfl, (hR a b L p).choose_spec.1.1.symm⟩
    by_cases h : a.as.down = Fin.last _
    · refine (dif_pos h : outArrow φ x a = _).trans ?_
      exact Out.ofEq_eq _ (point_eq y a h)
        ((congr_arg_heq In.hom (dif_pos h : ι a = _)).trans (In.ofEq_hom_heq _ _))
    · exact (dif_neg h : outArrow φ x a = _).trans (In.out_eq_of_eq_id _ (hι h))
  refine ⟨x, hx, fun x' hx' ↦ Subtype.ext ?_⟩
  have hxx : (push φ).app m x' = (push φ).app m x := hx'.trans hx.symm
  have hobj : ∀ a, objAt x'.1 a = objAt x.1 a := fun a ↦ by
    by_cases h : a.as.down = Fin.last _
    · exact (point_eq x' a h).symm.trans (point_eq x a h)
    · refine (congrArg Out.obj (dif_neg h : outArrow φ x' a = _)).symm.trans
        (Eq.trans ?_ (congrArg Out.obj (dif_neg h : outArrow φ x a = _)))
      exact congrArg (fun z ↦ objAt z.1 a) hxx
  refine simplex_hext hobj fun a b L p ↦ ?_
  by_cases ha : a.as.down = Fin.last _
  · obtain rfl := eq_last_of_path p ha
    rw [map_self_eq_eId, map_self_eq_eId]
    exact congr_arg_heq (fun B ↦ (eId SSet.{0} B).app L PUnit.unit) (hobj a)
  have hm : ((pushed φ x').map a b).app L p ≍ ((pushed φ x).map a b).app L p :=
    congr_arg_heq (fun z : (SSet.overVertex v).obj m ↦ (z.1.map a b).app L p) hxx
  by_cases hb : b.as.down = Fin.last _
  · have key : ∀ {A A' B B' : C} (eA : A = A') (eB : B = point w) (eB' : B' = point w)
        (f : (A ⟶[SSet.{0}] B).obj L) (f' : (A' ⟶[SSet.{0}] B').obj L), Q A →
        (∀ g : (A ⟶[SSet.{0}] point w).obj L, g ≍ f →
          ∀ g' : (A' ⟶[SSet.{0}] point w).obj L, g' ≍ f' →
          compAt g (constAt φ L) ≍ compAt g' (constAt φ L)) → f ≍ f' := by
      rintro A _ _ _ rfl rfl rfl f f' hA h
      exact heq_of_eq ((hQ hA L).1 (eq_of_heq (h f HEq.rfl f' HEq.rfl)))
    refine key (hobj a) (point_eq x' b hb).symm (point_eq x b hb).symm _ _ ?_ fun g hg g' hg' ↦ ?_
    · rw [hobj a]
      show Q (ι a).obj
      rw [hι ha]
      exact hy a ha
    · exact ((pushed_map_heq_comp ha hb p hg).symm.trans hm).trans
        (pushed_map_heq_comp ha hb p hg')
  · exact ((pushed_map_heq ha hb p).symm.trans hm).trans (pushed_map_heq ha hb p)

end Canon.coherentNerve
