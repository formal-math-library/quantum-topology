import Canon.Lemmas.MainEquivalence.Hecke.OffPoints

/-!
# Modifications as isomorphisms of bundles off moving points

A modification of a bundle at some points of a tuple is an isomorphism of the restrictions of two
bundles to the complement of these points.  Maps of both bundles are those of modifications exactly
when they commute with these isomorphisms.

## Main definitions and results

* `SatakeTheory.MainEquivalence.OffPoint.ofIso`: the isomorphism.
* `SatakeTheory.MainEquivalence.OffPoint.restrictionMap_comp_ofIso`,
  `SatakeTheory.MainEquivalence.OffPoint.exists_heckeHom`: maps of modifications.
* `SatakeTheory.MainEquivalence.OffPoint.exists_eq_ofIso_comp`: every isomorphism is one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
  LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

namespace OffPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι σ : Type u} [Fintype ι] {l : ι → σ}

section Inverse

variable {B : Scheme.{u}} {H : Over B} [GrpObj H] {Y Y' U U' : Over B}

/-- The inverse of an isomorphism of torsors as a map over an identity. -/
def invMap {P P' : SchemeTorsor H Y} (β : P ≅ P') {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    MapOver f P' P :=
  (MapOver.ofIso β.symm).compOver (.idMap P hf) (Category.id_comp f)

/-- Maps of torsors that commute with isomorphisms of restrictions commute with their inverses. -/
theorem invMap_compOver_restrict {S Q : SchemeTorsor H Y} {S' Q' : SchemeTorsor H Y'}
    {f : Y' ⟶ Y} (s : MapOver f S' S) (t : MapOver f Q' Q) {j : U ⟶ Y} {j' : U' ⟶ Y'} (fU : U' ⟶ U)
    (w : fU ≫ j = j' ≫ f) {β : S.pullback j ≅ Q.pullback j} {β' : S'.pullback j' ≅ Q'.pullback j'}
    (h : β'.hom.hom ≫ Q'.pullbackFst j' ≫ t.hom =
      (s.restrict fU w).hom ≫ β.hom.hom ≫ Q.pullbackFst j) {i : U ⟶ U} (hi : i = 𝟙 U) {i' : U' ⟶ U'}
    (hi' : i' = 𝟙 U') {g : U' ⟶ U} (e : i' ≫ fU = g) (e' : fU ≫ i = g) :
    (invMap β' hi').compOver (s.restrict fU w) e =
      (t.restrict fU w).compOver (invMap β hi) e' := by
  have e : β'.hom.hom ≫ (t.restrict fU w).hom = (s.restrict fU w).hom ≫ β.hom.hom := by
    refine (Q.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, h]
    · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, SchemeTorsor.Hom.hom_proj,
        SchemeTorsor.Hom.hom_proj_assoc, MapOver.restrict_hom_proj]
  have h₁ : β'.inv.hom ≫ β'.hom.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom β'.inv_hom_id
  have h₂ : β.hom.hom ≫ β.inv.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom β.hom_inv_id
  refine MapOver.ext ?_
  change (β'.inv.hom ≫ 𝟙 _) ≫ (s.restrict fU w).hom = (t.restrict fU w).hom ≫ β.inv.hom ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, ← Category.comp_id (s.restrict fU w).hom, ← h₂,
    reassoc_of% e.symm, reassoc_of% h₁]

/-- Maps of torsors commute with isomorphisms of restrictions when they commute with the
inverses. -/
theorem comp_fst_eq_of_invMap {S Q : SchemeTorsor H Y} {S' Q' : SchemeTorsor H Y'}
    {f : Y' ⟶ Y} {s : MapOver f S' S} {t : MapOver f Q' Q} {j : U ⟶ Y} {j' : U' ⟶ Y'} {fU : U' ⟶ U}
    {w : fU ≫ j = j' ≫ f} {β : S.pullback j ≅ Q.pullback j} {β' : S'.pullback j' ≅ Q'.pullback j'}
    {i : U ⟶ U} {hi : i = 𝟙 U} {i' : U' ⟶ U'} {hi' : i' = 𝟙 U'} {g : U' ⟶ U} {e : i' ≫ fU = g}
    {e' : fU ≫ i = g} (h : (invMap β' hi').compOver (s.restrict fU w) e =
      (t.restrict fU w).compOver (invMap β hi) e') :
    β'.hom.hom ≫ Q'.pullbackFst j' ≫ t.hom =
      (s.restrict fU w).hom ≫ β.hom.hom ≫ Q.pullbackFst j := by
  have h₁ : β'.hom.hom ≫ β'.inv.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom β'.hom_inv_id
  have h₂ : β.inv.hom ≫ β.hom.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom β.inv_hom_id
  have h₃ : (β'.inv.hom ≫ 𝟙 _) ≫ (s.restrict fU w).hom = (t.restrict fU w).hom ≫ β.inv.hom ≫ 𝟙 _ :=
    congrArg MapOver.hom h
  rw [Category.comp_id, Category.comp_id] at h₃
  rw [← MapOver.restrict_hom_fst t fU w, ← Category.id_comp (s.restrict fU w).hom, ← h₁,
    Category.assoc, Category.assoc, reassoc_of% h₃, reassoc_of% h₂]

/-- A map over an identity is the inverse of an isomorphism. -/
theorem invMap_toIso {P P' : SchemeTorsor H Y} {f : Y ⟶ Y} (m : MapOver f P' P) (hf : f = 𝟙 Y) :
    invMap (m.toIso hf).symm hf = m :=
  MapOver.ext (Category.comp_id m.hom)

end Inverse

omit [GrpObj G] [IsSeparated X.hom] [Fintype ι] in
/-- Points are kept by identities. -/
theorem eq_map_id_comp {R : CommAlgCat.{u} k} (x : (algSpec k).obj (op R) ⟶ X) :
    x = (algSpec k).map (𝟙 R).op ≫ x := by
  simp

/-- **A modification** as a morphism of the restrictions of the two bundles. -/
def ofIso {R : CommAlgCat.{u} k} {x : σ → ((algSpec k).obj (op R) ⟶ X)}
    {S Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    (β : S.pullback (graphsComplementι fun i => x (l i)) ≅
      Q.pullback (graphsComplementι fun i => x (l i))) :
    restriction l ⟨R, S⟩ x ⟶ restriction l ⟨R, Q⟩ x :=
  ⟨𝟙 R, fun i => eq_map_id_comp (x i), invMap β (graphsComplementMap_id _)⟩

/-- Squares of such points commute when those of their maps do. -/
theorem comp_eq_comp {A C D E : OffPoint X G l} {m : A ⟶ C} {n : C ⟶ E} {m' : A ⟶ D} {n' : D ⟶ E}
    (h : m.map ≫ n.map = m'.map ≫ n'.map)
    {f : graphsComplement (fun i => E.points (l i)) ⟶ graphsComplement fun i => A.points (l i)}
    {e : graphsComplementMap _ _ _ (fun i => n.points_eq (l i)) ≫
      graphsComplementMap _ _ _ (fun i => m.points_eq (l i)) = f}
    {e' : graphsComplementMap _ _ _ (fun i => n'.points_eq (l i)) ≫
      graphsComplementMap _ _ _ (fun i => m'.points_eq (l i)) = f}
    (hb : n.bundle.compOver m.bundle e = n'.bundle.compOver m'.bundle e') : m ≫ n = m' ≫ n' :=
  Hom.ext h (congrArg MapOver.hom hb)

/-- **Maps of modifications** restrict to commutative squares. -/
theorem restrictionMap_comp_ofIso {R R' : CommAlgCat.{u} k} {x : σ → ((algSpec k).obj (op R) ⟶ X)}
    {x' : σ → ((algSpec k).obj (op R') ⟶ X)} {S Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    {S' Q' : SchemeTorsor G (X ⊗ (algSpec k).obj (op R'))}
    {β : S.pullback (graphsComplementι fun i => x (l i)) ≅
      Q.pullback (graphsComplementι fun i => x (l i))}
    {β' : S'.pullback (graphsComplementι fun i => x' (l i)) ≅
      Q'.pullback (graphsComplementι fun i => x' (l i))}
    (m : HeckePoint.Hom (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X G ι)
      ⟨R', fun i => x' (l i), S', Q', β'⟩) (h : ∀ j, x' j = (algSpec k).map m.map.op ≫ x j) :
    restrictionMap (l := l) (b := ⟨R, S⟩) (b' := ⟨R', S'⟩) ⟨m.map, m.source⟩ h ≫ ofIso β' =
      ofIso β ≫ restrictionMap (b := ⟨R, Q⟩) (b' := ⟨R', Q'⟩) ⟨m.map, m.target⟩ h :=
  comp_eq_comp ((Category.comp_id _).trans (Category.id_comp _).symm)
    (invMap_compOver_restrict m.source m.target
      (graphsComplementMap _ (fun i => x (l i)) (fun i => x' (l i)) m.points_eq)
      (graphsComplementMap_ι _ _ _ _) m.modification_comm (graphsComplementMap_id _)
      (graphsComplementMap_id _) ((congrArg (· ≫ _) (graphsComplementMap_id _)).trans
        (Category.id_comp _)) ((congrArg (_ ≫ ·) (graphsComplementMap_id _)).trans
          (Category.comp_id _)))

/-- The maps of torsors of a commutative square of such points. -/
theorem compOver_eq_of_comp_eq {A C D E : OffPoint X G l} {m : A ⟶ C} {n : C ⟶ E} {m' : A ⟶ D}
    {n' : D ⟶ E} (h : m ≫ n = m' ≫ n')
    {f : graphsComplement (fun i => E.points (l i)) ⟶ graphsComplement fun i => A.points (l i)}
    (e : graphsComplementMap _ _ _ (fun i => n.points_eq (l i)) ≫
      graphsComplementMap _ _ _ (fun i => m.points_eq (l i)) = f)
    (e' : graphsComplementMap _ _ _ (fun i => n'.points_eq (l i)) ≫
      graphsComplementMap _ _ _ (fun i => m'.points_eq (l i)) = f) :
    n.bundle.compOver m.bundle e = n'.bundle.compOver m'.bundle e' :=
  MapOver.ext (congrArg (fun z : A ⟶ E => z.bundle.hom) h)

/-- **Maps of both bundles that commute with the modifications** are those of a map of
modifications. -/
theorem exists_heckeHom {R R' : CommAlgCat.{u} k} {x : σ → ((algSpec k).obj (op R) ⟶ X)}
    {x' : σ → ((algSpec k).obj (op R') ⟶ X)} {S Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    {S' Q' : SchemeTorsor G (X ⊗ (algSpec k).obj (op R'))}
    {β : S.pullback (graphsComplementι fun i => x (l i)) ≅
      Q.pullback (graphsComplementι fun i => x (l i))}
    {β' : S'.pullback (graphsComplementι fun i => x' (l i)) ≅
      Q'.pullback (graphsComplementι fun i => x' (l i))}
    {s : (⟨R, S⟩ : BunPoint X G) ⟶ ⟨R', S'⟩} {t : (⟨R, Q⟩ : BunPoint X G) ⟶ ⟨R', Q'⟩}
    {hs : ∀ j, x' j = (algSpec k).map s.map.op ≫ x j}
    {ht : ∀ j, x' j = (algSpec k).map t.map.op ≫ x j}
    (h : restrictionMap (l := l) s hs ≫ ofIso β' = ofIso β ≫ restrictionMap t ht) :
    ∃ m : HeckePoint.Hom (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X G ι)
        ⟨R', fun i => x' (l i), S', Q', β'⟩,
      (⟨m.map, m.source⟩ : (⟨R, S⟩ : BunPoint X G) ⟶ ⟨R', S'⟩) = s ∧
        (⟨m.map, m.target⟩ : (⟨R, Q⟩ : BunPoint X G) ⟶ ⟨R', Q'⟩) = t := by
  obtain ⟨f, s⟩ := s
  obtain ⟨g, t⟩ := t
  obtain rfl : f = g := (Category.comp_id _).symm.trans
    ((congrArg OffPoint.Hom.map h).trans (Category.id_comp _))
  have h' : (invMap β' (graphsComplementMap_id _)).compOver
        (s.restrict _ (graphsComplementMap_ι _ _ _ fun i => hs (l i)))
        ((congrArg (· ≫ _) (graphsComplementMap_id _)).trans (Category.id_comp _)) =
      (t.restrict _ (graphsComplementMap_ι _ _ _ fun i => hs (l i))).compOver
        (invMap β (graphsComplementMap_id _))
        ((congrArg (_ ≫ ·) (graphsComplementMap_id _)).trans (Category.comp_id _)) :=
    compOver_eq_of_comp_eq h _ _
  exact ⟨⟨f, fun i => hs (l i), s, t, comp_fst_eq_of_invMap h'⟩, rfl, rfl⟩

/-- Identities of bundles restrict to identities. -/
theorem restrictionMap_eq_id {b : BunPoint X G} {m : b ⟶ b} (hm : m = 𝟙 b)
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)} (h : ∀ i, x i = (algSpec k).map m.map.op ≫ x i) :
    restrictionMap (l := l) m h = 𝟙 _ := by
  subst hm
  exact Hom.ext rfl (restrictionMap_id_hom b h)

/-- Composites of bundles restrict to composites. -/
theorem restrictionMap_eq_comp {b b' b'' : BunPoint X G} {m : b ⟶ b'} {n : b' ⟶ b''} {p : b ⟶ b''}
    (hp : p = m ≫ n) {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    {x' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    {x'' : σ → ((algSpec k).obj (op b''.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i)
    (h' : ∀ i, x'' i = (algSpec k).map n.map.op ≫ x' i)
    (h'' : ∀ i, x'' i = (algSpec k).map p.map.op ≫ x i) :
    restrictionMap (l := l) p h'' = restrictionMap m h ≫ restrictionMap n h' := by
  subst hp
  exact restrictionMap_comp m n h h' h''

/-- Commutative squares of bundles restrict to commutative squares. -/
theorem restrictionMap_square {b c c' d : BunPoint X G} {m : b ⟶ c} {n : c ⟶ d} {m' : b ⟶ c'}
    {n' : c' ⟶ d} (hm : m ≫ n = m' ≫ n') {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    {y : σ → ((algSpec k).obj (op c.algebra) ⟶ X)} {y' : σ → ((algSpec k).obj (op c'.algebra) ⟶ X)}
    {z : σ → ((algSpec k).obj (op d.algebra) ⟶ X)}
    (h : ∀ i, y i = (algSpec k).map m.map.op ≫ x i) (h' : ∀ i, z i = (algSpec k).map n.map.op ≫ y i)
    (h₁ : ∀ i, y' i = (algSpec k).map m'.map.op ≫ x i)
    (h₁' : ∀ i, z i = (algSpec k).map n'.map.op ≫ y' i) :
    restrictionMap (l := l) m h ≫ restrictionMap n h' =
      restrictionMap m' h₁ ≫ restrictionMap n' h₁' := by
  have e (i) : z i = (algSpec k).map (m ≫ n).map.op ≫ x i := by
    rw [h', h, ← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact (restrictionMap_comp m n h h' e).symm.trans (restrictionMap_eq_comp hm h₁ h₁' e)

/-- **Every isomorphism of restrictions** is a modification. -/
theorem exists_eq_ofIso_comp {R : CommAlgCat.{u} k} {x x' : σ → ((algSpec k).obj (op R) ⟶ X)}
    {S Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    (m : restriction l ⟨R, S⟩ x ⟶ restriction l ⟨R, Q⟩ x') (hm : m.map = 𝟙 R) :
    ∃ (β : S.pullback (graphsComplementι fun i => x (l i)) ≅
        Q.pullback (graphsComplementι fun i => x (l i)))
      (h : ∀ j, x' j = (algSpec k).map (𝟙 R).op ≫ x j),
      m = ofIso β ≫ restrictionMap (b := ⟨R, Q⟩) (b' := ⟨R, Q⟩) (𝟙 _) h := by
  obtain ⟨f, h, b⟩ := m
  obtain rfl : f = 𝟙 R := hm
  obtain rfl : x' = x := funext fun j => (h j).trans (eq_map_id_comp (x j)).symm
  have hb := invMap_toIso b (graphsComplementMap_id _)
  let β : S.pullback (graphsComplementι fun i => x' (l i)) ≅
    Q.pullback (graphsComplementι fun i => x' (l i)) := (b.toIso (graphsComplementMap_id _)).symm
  have h₁ : ofIso (l := l) (x := x') β = ⟨𝟙 R, h, b⟩ :=
    congrArg (fun z => (⟨𝟙 R, h, z⟩ : Hom (restriction l ⟨R, S⟩ x') (restriction l ⟨R, Q⟩ x'))) hb
  have h₂ := restrictionMap_eq_id (l := l) (m := 𝟙 (⟨R, Q⟩ : BunPoint X G)) rfl (x := x') h
  exact ⟨β, h, h₁.symm.trans ((Category.comp_id _).symm.trans (congrArg (ofIso β ≫ ·) h₂.symm))⟩

end OffPoint

end SatakeTheory.MainEquivalence

end
