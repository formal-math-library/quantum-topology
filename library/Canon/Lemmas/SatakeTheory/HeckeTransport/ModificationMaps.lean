import Canon.Lemmas.SatakeTheory.HeckeTransport.ModificationChain
import Canon.Lemmas.SatakeTheory.LocalHecke.StepRoots

/-!
# Morphisms of modifications as morphisms of chains with one step

A morphism between the modifications made by two chains with one step, over a map of their
operations, is that of a morphism of the chains.

## Main results

* `SatakeTheory.HeckeTransport.exists_runMap_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.HeckeTransport

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint
open SatakeTheory.LocalHecke

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

/-- A morphism of the modifications of two spans comes with a map of the torsors of the spans. -/
theorem exists_spanMap {Y Y' U U' : Over B} {P P₁ : SchemeTorsor G Y} {Q Q₁ : SchemeTorsor G Y'}
    {S : SchemeTorsor G U} {S' : SchemeTorsor G U'} {f : Y' ⟶ Y} {d : SchemeTorsor.MapOver f Q P}
    {d₁ : SchemeTorsor.MapOver f Q₁ P₁} {j : U ⟶ Y} {j' : U' ⟶ Y'} {fU : U' ⟶ U}
    {w : fU ≫ j = j' ≫ f} {e : SchemeTorsor.MapOver j S P} {e₁ : SchemeTorsor.MapOver j S P₁}
    {e' : SchemeTorsor.MapOver j' S' Q} {e₁' : SchemeTorsor.MapOver j' S' Q₁}
    (h : e'.isoPullback.symm ≪≫ e₁'.isoPullback =
      d.pullIso d₁ fU w (e.isoPullback.symm ≪≫ e₁.isoPullback)) :
    ∃ t : SchemeTorsor.MapOver fU S' S,
      t.compOver e w = e'.compOver d rfl ∧ t.compOver e₁ w = e₁'.compOver d₁ rfl := by
  let t := e.lift (e'.compOver d rfl) fU w
  have ht : t.hom ≫ e.hom = e'.hom ≫ d.hom := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  refine ⟨t, SchemeTorsor.MapOver.ext ht, SchemeTorsor.MapOver.ext ?_⟩
  change t.hom ≫ e₁.hom = e₁'.hom ≫ d₁.hom
  have hi {V : Over B} {P P₁ S : SchemeTorsor G V} (a : S ≅ P) (b : S ≅ P₁) :
      a.hom.hom ≫ (a.symm ≪≫ b).hom.hom = b.hom.hom := by
    rw [← SchemeTorsor.comp_hom]
    exact congrArg SchemeTorsor.Hom.hom (by simp)
  rw [← e₁.isoPullback_hom_fst, ← hi e.isoPullback, ← e₁'.isoPullback_hom_fst,
    ← hi e'.isoPullback e₁'.isoPullback]
  simp only [Category.assoc]
  rw [SchemeTorsor.MapOver.eq_pullIso_iff.1 h, ← Category.assoc t.hom,
    ← SchemeTorsor.MapOver.isoPullback_hom_restrict w ht, Category.assoc]

/-- A map of the restrictions of two torsors is that of the torsors, when the first restriction is
along an isomorphism. -/
theorem exists_mapOver_restrict {Y Y' Z Z' : Over B} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Z}
    {f : Y' ⟶ Y} {g : Y ⟶ Y'} (hgf : g ≫ f = 𝟙 Y) (hfg : f ≫ g = 𝟙 Y') {q : Z' ⟶ Z} {a : Y' ⟶ Z'}
    {c : Y ⟶ Z} (w : a ≫ q = f ≫ c) (s : SchemeTorsor.MapOver a (P.pullback f) (Q.pullback q)) :
    ∃ t : SchemeTorsor.MapOver c P Q, t.restrict a w = s := by
  let v := (SchemeTorsor.MapOver.ofPullback P f).lift (.idMap P rfl) g hgf
  have hv : v.hom ≫ P.pullbackFst f = 𝟙 _ := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have hv' : P.pullbackFst f ≫ v.hom = 𝟙 _ := (P.isPullback_pullbackFst f).hom_ext
    (by rw [Category.assoc, hv, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, v.isPullback.w, ← Category.assoc, (P.isPullback_pullbackFst f).w,
      Category.assoc, hfg, Category.comp_id, Category.id_comp])
  refine ⟨(v.compOver s rfl).compOver (.ofPullback Q q) ?_, ?_⟩
  · rw [Category.assoc, w, ← Category.assoc, hgf, Category.id_comp]
  · refine (SchemeTorsor.MapOver.ofPullback Q q).hom_ext_of_comp ?_
    refine (SchemeTorsor.MapOver.restrict_hom_fst _ _ _).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s.hom) hv').trans (Category.id_comp _)))))

/-- Maps of torsors commute when their restrictions do, when the first one is along a split
epimorphism. -/
theorem comp_eq_of_restrict {Y U Z V Y' U' Z' V' : Over B} {T : SchemeTorsor G U}
    {T₀ : SchemeTorsor G Y} {S : SchemeTorsor G U'} {S₀ : SchemeTorsor G Y'} {c : U ⟶ Y}
    {c' : U' ⟶ Y'} {r : SchemeTorsor.MapOver c T T₀} {r' : SchemeTorsor.MapOver c' S S₀}
    {a : U ⟶ U'} {a₀ : Y ⟶ Y'} {t : SchemeTorsor.MapOver a T S} {t₀ : SchemeTorsor.MapOver a₀ T₀ S₀}
    {f : V ⟶ U} {g : U ⟶ V} (hgf : g ≫ f = 𝟙 U) {f₀ : Z ⟶ Y} {j : V ⟶ Z} {w : j ≫ f₀ = f ≫ c}
    {f' : V' ⟶ U'} {f₀' : Z' ⟶ Y'} {j' : V' ⟶ Z'} {w' : j' ≫ f₀' = f' ≫ c'} {b : V ⟶ V'}
    {b₀ : Z ⟶ Z'} {v : b ≫ f' = f ≫ a} {v₀ : b₀ ≫ f₀' = f₀ ≫ a₀}
    {s : SchemeTorsor.MapOver b (T.pullback f) (S.pullback f')} (hs : t.restrict b v = s)
    {s₀ : SchemeTorsor.MapOver b₀ (T₀.pullback f₀) (S₀.pullback f₀')} (hs₀ : t₀.restrict b₀ v₀ = s₀)
    {x : b ≫ j' = j ≫ b₀}
    (h : s.compOver (r'.restrict j' w') x = (r.restrict j w).compOver s₀ rfl) :
    t.hom ≫ r'.hom = r.hom ≫ t₀.hom := by
  subst hs hs₀
  let u := (SchemeTorsor.MapOver.ofPullback T f).lift (.idMap T rfl) g hgf
  have hu : u.hom ≫ T.pullbackFst f = 𝟙 _ := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  replace h : (t.restrict b v).hom ≫ (r'.restrict j' w').hom =
    (r.restrict j w).hom ≫ (t₀.restrict b₀ v₀).hom := congrArg SchemeTorsor.MapOver.hom h
  have key := congrArg (u.hom ≫ · ≫ S₀.pullbackFst f₀') h
  simp only [Category.assoc, SchemeTorsor.MapOver.restrict_hom_fst,
    SchemeTorsor.MapOver.restrict_hom_fst_assoc] at key
  rw [← Category.assoc, hu, Category.id_comp, ← Category.assoc, hu, Category.id_comp] at key
  exact key

/-- Maps of torsors agree when their restrictions do, along a split epimorphism. -/
theorem hom_eq_of_restrict {Y Y' Z Z' : Over B} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Z}
    {f : Y' ⟶ Y} {g : Y ⟶ Y'} (hgf : g ≫ f = 𝟙 Y) {q : Z' ⟶ Z} {a a' : Y' ⟶ Z'} {c c' : Y ⟶ Z}
    {t : SchemeTorsor.MapOver c P Q} {t' : SchemeTorsor.MapOver c' P Q} {w : a ≫ q = f ≫ c}
    {w' : a' ≫ q = f ≫ c'} (h : (t.restrict a w).hom = (t'.restrict a' w').hom) :
    t.hom = t'.hom := by
  let u := (SchemeTorsor.MapOver.ofPullback P f).lift (.idMap P rfl) g hgf
  have hu : u.hom ≫ P.pullbackFst f = 𝟙 _ := SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have key := congrArg (u.hom ≫ · ≫ Q.pullbackFst q) h
  simp only [SchemeTorsor.MapOver.restrict_hom_fst] at key
  rw [← Category.assoc, hu, Category.id_comp, ← Category.assoc, hu, Category.id_comp] at key
  exact key

end Torsors

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] {ι : Type} [Finite ι] {A B : ChainPoint.{u, w} X G} {l : ι → Label A.operation}
  {l' : ι → Label B.operation}

omit [GrpObj G] in
/-- Maps of discs that are inverse to each other on algebras are so on test schemes. -/
theorem functionsTestHom_comp_eq_id {D D' : PuncturedDiscData X} {f : D ⟶ D'} {g : D' ⟶ D}
    (h : f.map ≫ g.map = 𝟙 _) : functionsTestHom X g ≫ functionsTestHom X f = 𝟙 _ := by
  rw [functionsTestHom_comp f g (𝟙 D) h, functionsTestHom, CategoryTheory.Functor.map_id,
    PuncturedDiscData.testHom_id]

section Node

variable {s : Set ι} {N : ChainNode A.operation} {N' : ChainNode B.operation}
  (h : Set.range l = N.support) (hs : l '' s = N.punctured) (h' : Set.range l' = N'.support)
  (hs' : l' '' s = N'.punctured) {φ : A.algebra ⟶ B.algebra}
  (hq : ∀ i, (B.points ∘ l') i = testHom φ ≫ (A.points ∘ l) i)
  {d : N.disc A.points ⟶ N'.disc B.points} (hd : d.map = φ)

include hd in
theorem tupleDiscMap_comp_tupleHom :
    tupleDiscMap φ hq s ≫ functionsTestHom X (A.tupleHom h hs) =
      functionsTestHom X (B.tupleHom h' hs') ≫ functionsTestHom X d :=
  (functionsTestHom_comp (A.tupleHom h hs) (tupleDiscHom φ hq subset_rfl)
    (A.tupleHom h hs ≫ tupleDiscHom φ hq subset_rfl) rfl).trans
      (functionsTestHom_comp d (B.tupleHom h' hs') _
        ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm))).symm

/-- A map of the bundles of nodes on the discs around tuples is one at the nodes. -/
theorem exists_nodeMap
    (S : SchemeTorsor.MapOver (tupleDiscMap φ hq s) (B.tupleTorsor h' hs') (A.tupleTorsor h hs)) :
    ∃ t : SchemeTorsor.MapOver (functionsTestHom X d) (B.torsor N') (A.torsor N),
      t.restrict _ (tupleDiscMap_comp_tupleHom h hs h' hs' hq hd) = S :=
  exists_mapOver_restrict (g := functionsTestHom X (nodeTupleHom N' h'.ge hs'.le))
    (functionsTestHom_comp_eq_id (Category.id_comp _))
    (functionsTestHom_comp_eq_id (Category.id_comp _)) _ S

omit hq hd in
/-- Maps of chains agree at nodes when they do on the discs around tuples. -/
theorem nodePush_eq_of_tupleMap {f g : ChainPoint.Hom A B} {hf : N ≤ N'.lift f.operation}
    {hg : N ≤ N'.lift g.operation} {ef : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i)}
    {eg : ∀ i, B.points (l' i) = testHom g.map ≫ A.points (l i)}
    (e : (tupleMap f hf h hs h' hs' ef).hom = (tupleMap g hg h hs h' hs' eg).hom) :
    (f.torsor N').hom ≫ (A.restrict hf).hom = (g.torsor N').hom ≫ (A.restrict hg).hom :=
  hom_eq_of_restrict (g := functionsTestHom X (nodeTupleHom N' h'.ge hs'.le))
    (functionsTestHom_comp_eq_id (Category.id_comp _)) e

end Node

/-- A morphism of the modifications of two spans comes with a map off the points. -/
theorem exists_map_of_ofSpan {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} {P₀ P₁ : SchemeTorsor G (tupleDiscScheme x ∅)}
    {Q : SchemeTorsor G (tupleDiscScheme x Set.univ)}
    {P₀' P₁' : SchemeTorsor G (tupleDiscScheme x' ∅)}
    {Q' : SchemeTorsor G (tupleDiscScheme x' Set.univ)}
    {e₀ : SchemeTorsor.MapOver (tuplePuncture x) Q P₀}
    {e₁ : SchemeTorsor.MapOver (tuplePuncture x) Q P₁}
    {e₀' : SchemeTorsor.MapOver (tuplePuncture x') Q' P₀'}
    {e₁' : SchemeTorsor.MapOver (tuplePuncture x') Q' P₁'}
    (m : LocalHeckePoint.Hom (.ofSpan e₀ e₁) (.ofSpan e₀' e₁')) :
    ∃ t : SchemeTorsor.MapOver (tupleDiscMap m.map m.points_eq Set.univ) Q' Q,
      t.compOver e₀ (tupleDiscMap_puncture m.map m.points_eq) = e₀'.compOver m.source rfl ∧
        t.compOver e₁ (tupleDiscMap_puncture m.map m.points_eq) = e₁'.compOver m.target rfl :=
  exists_spanMap m.modification_eq

section Maps

variable (hA : (heckeInputs A.operation).Subsingleton) (hB : (heckeInputs B.operation).Subsingleton)
  {D : RootSet A.operation} {E : RootSet B.operation} (hl : Set.range l = D.labels)
  (hl' : Set.range l' = E.labels) {o : A.operation ⟶ B.operation} (h : RootSet.IsComap o D E)
  (e : ∀ i, l i = labelMap o (l' i))

include hA hB in
/-- Maps of the bundles of chains with one step, on the discs around tuples, are those of a
morphism. -/
theorem exists_tupleMap_eq {φ : A.algebra ⟶ B.algebra}
    {hq : ∀ i, (B.points ∘ l') i = testHom φ ≫ (A.points ∘ l) i}
    (S₀ : SchemeTorsor.MapOver (tupleDiscMap φ hq ∅)
      (B.tupleTorsor (N := E.before) hl' (Set.image_empty l'))
      (A.tupleTorsor (N := D.before) hl (Set.image_empty l)))
    (S₁ : SchemeTorsor.MapOver (tupleDiscMap φ hq ∅)
      (B.tupleTorsor (N := E.after) hl' (Set.image_empty l'))
      (A.tupleTorsor (N := D.after) hl (Set.image_empty l)))
    (s : SchemeTorsor.MapOver (tupleDiscMap φ hq Set.univ)
      (B.tupleTorsor (N := E.after.offPoints E.labels) hl' (Set.image_univ.trans hl'))
      (A.tupleTorsor (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl)))
    (hs₀ : s.compOver (A.tupleRestrict (N := D.before) (N' := D.after.offPoints D.labels) hl
      (Set.image_empty l) hl (Set.image_univ.trans hl) D.agreesOff_before_after.around_le)
        (tupleDiscMap_puncture φ hq) =
        (B.tupleRestrict (N := E.before) (N' := E.after.offPoints E.labels) hl' (Set.image_empty l')
          hl' (Set.image_univ.trans hl') E.agreesOff_before_after.around_le).compOver S₀ rfl)
    (hs₁ : s.compOver (A.tupleRestrict (N := D.after) (N' := D.after.offPoints D.labels) hl
      (Set.image_empty l) hl (Set.image_univ.trans hl) (D.after.around_le_offPoints D.labels))
        (tupleDiscMap_puncture φ hq) =
        (B.tupleRestrict (N := E.after) (N' := E.after.offPoints E.labels) hl' (Set.image_empty l')
          hl' (Set.image_univ.trans hl') (E.after.around_le_offPoints E.labels)).compOver S₁ rfl) :
    ∃ (f : ChainPoint.Hom A B) (ho : f.operation = o), f.map = φ ∧
      (runMap f hl hl' (ho ▸ h) (ho ▸ e)).source.hom = S₀.hom ∧
        (runMap f hl hl' (ho ▸ h) (ho ▸ e)).target.hom = S₁.hom := by
  have hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i) := fun i => by
    obtain ⟨i, rfl⟩ : i ∈ Set.range l' := hl'.ge ((labels_eq_univ hB E).ge trivial)
    exact (hq i).trans (congrArg (fun j => testHom φ ≫ A.points j) (e i))
  have hoff : D.after.offPoints D.labels ≤ (E.after.offPoints E.labels).lift o :=
    offPoints_le hA D
      (h.before_le_lift.trans (ChainNode.lift_monotone o E.agreesOff_before_after.around_le))
      (h.after_le_lift.trans (ChainNode.lift_monotone o (E.after.around_le_offPoints E.labels)))
  obtain ⟨t₀, ht₀⟩ := exists_nodeMap (N := D.before) (N' := E.before) hl (Set.image_empty l) hl'
    (Set.image_empty l') hq (d := ChainNode.discHom A.disjoint h.before_le_lift ≫
      liftDiscHom o φ hp E.before) (Category.id_comp _) S₀
  obtain ⟨t₁, ht₁⟩ := exists_nodeMap (N := D.after) (N' := E.after) hl (Set.image_empty l) hl'
    (Set.image_empty l') hq (d := ChainNode.discHom A.disjoint h.after_le_lift ≫
      liftDiscHom o φ hp E.after) (Category.id_comp _) S₁
  obtain ⟨t, ht⟩ := exists_nodeMap (N := D.after.offPoints D.labels)
    (N' := E.after.offPoints E.labels) hl (Set.image_univ.trans hl) hl' (Set.image_univ.trans hl')
    hq (d := ChainNode.discHom A.disjoint hoff ≫ liftDiscHom o φ hp (E.after.offPoints E.labels))
    (Category.id_comp _) s
  have hE : functionsTestHom X (nodeTupleHom (E.after.offPoints E.labels) hl'.ge
      (Set.image_univ.trans hl').le) ≫ functionsTestHom X (B.tupleHom hl'
        (Set.image_univ.trans hl')) = 𝟙 _ := functionsTestHom_comp_eq_id (Category.id_comp _)
  obtain ⟨f, rfl, rfl, k₀, k₁⟩ := exists_chainHom hp h.before_le_lift h.after_le_lift hoff
    D.agreesOff_before_after.around_le (D.after.around_le_offPoints D.labels)
    E.agreesOff_before_after.around_le (E.after.around_le_offPoints E.labels)
    (before_le_or_after_le hB E) (fun n => offPoints_le hB E) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _) t₀ t₁ t (comp_eq_of_restrict hE ht ht₀ hs₀)
    (comp_eq_of_restrict hE ht ht₁ hs₁)
  exact ⟨f, rfl, rfl, congrArg SchemeTorsor.MapOver.hom
      ((congrArg (SchemeTorsor.MapOver.restrict · _ _) k₀).trans ht₀),
    congrArg SchemeTorsor.MapOver.hom
      ((congrArg (SchemeTorsor.MapOver.restrict · _ _) k₁).trans ht₁)⟩

include hA hB in
/-- **Morphisms of the modifications of chains with one step are those of the chains.** -/
theorem exists_runMap_eq (m : LocalHeckePoint.Hom (A.runPoint D l hl) (B.runPoint E l' hl')) :
    ∃ (f : ChainPoint.Hom A B) (ho : f.operation = o), runMap f hl hl' (ho ▸ h) (ho ▸ e) = m := by
  obtain ⟨s, hs₀, hs₁⟩ := exists_map_of_ofSpan m
  obtain ⟨f, ho, hf, h₀, h₁⟩ := exists_tupleMap_eq hA hB hl hl' h e m.source m.target s hs₀ hs₁
  exact ⟨f, ho, LocalHeckePoint.Hom.ext hf h₀ h₁⟩

omit h e in
include hB in
/-- **Morphisms of chains with one step are determined by those of their modifications.** -/
theorem eq_of_runMap_eq {f g : ChainPoint.Hom A B} (ho : f.operation = g.operation)
    {hf : RootSet.IsComap f.operation D E} {ef : ∀ i, l i = labelMap f.operation (l' i)}
    {hg : RootSet.IsComap g.operation D E} {eg : ∀ i, l i = labelMap g.operation (l' i)}
    (h : runMap f hl hl' hf ef = runMap g hl hl' hg eg) : f = g := by
  have hm : f.map = g.map := congrArg LocalHeckePoint.Hom.map h
  have h₀ : (runMap f hl hl' hf ef).source.hom = (runMap g hl hl' hg eg).source.hom :=
    congrArg (fun m => (LocalHeckePoint.Hom.source m).hom) h
  have h₁ : (runMap f hl hl' hf ef).target.hom = (runMap g hl hl' hg eg).target.hom :=
    congrArg (fun m => (LocalHeckePoint.Hom.target m).hom) h
  have k₀ := nodePush_eq_of_tupleMap (N := D.before) (N' := E.before) (hf := hf.before_le_lift)
    (hg := hg.before_le_lift) (ef := points_comp_eq f ef) (eg := points_comp_eq g eg) hl
    (Set.image_empty l) hl' (Set.image_empty l') h₀
  have k₁ := nodePush_eq_of_tupleMap (N := D.after) (N' := E.after) (hf := hf.after_le_lift)
    (hg := hg.after_le_lift) (ef := points_comp_eq f ef) (eg := points_comp_eq g eg) hl
    (Set.image_empty l) hl' (Set.image_empty l') h₁
  exact chainHom_ext ho hm (before_le_or_after_le hB E) hf.before_le_lift hf.after_le_lift
    (hd₀ := nodeDiscHom_map f hf.before_le_lift) (hd₁ := nodeDiscHom_map f hf.after_le_lift) k₀ k₁

end Maps

end SatakeTheory.HeckeTransport

end
