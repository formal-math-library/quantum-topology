import Canon.LanglandsStatement.Hecke.RunPoint
import Canon.Lemmas.SatakeTheory.LocalHecke.NodeChains
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# Modifications as chains with one step

Every modification on the disc around a tuple of points is that of the run of a chain over an
operation with one step.

## Main results

* `SatakeTheory.HeckeTransport.exists_runPoint`
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.HeckeTransport

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint
open SatakeTheory.LocalHecke

/-- Two commuting squares side by side. -/
theorem comp_eq_of_squares {C : Type*} [Category* C] {A B D E F A' B' D' : C} {p : A ⟶ B}
    {e : B ⟶ D} {q : D ⟶ E} {s : E ⟶ F} {t : A ⟶ A'} {p' : A' ⟶ B'} {e' : B' ⟶ D'} {q' : D' ⟶ F}
    {r : B ⟶ B'} (h : t ≫ p' = p ≫ r) (h' : e ≫ q ≫ s = r ≫ e' ≫ q') :
    (p ≫ e ≫ q) ≫ s = t ≫ p' ≫ e' ≫ q' := by
  rw [← Category.assoc t, h, Category.assoc, Category.assoc, Category.assoc, h']

/-- A commuting square above another one. -/
theorem comp_eq_of_comp_eq {C : Type*} [Category* C] {A B A' B' D E : C} {e : A ⟶ B} {a : B ⟶ B'}
    {r : A ⟶ A'} {e' : A' ⟶ B'} {q' : B' ⟶ E} {q : B ⟶ D} {s : D ⟶ E} (h : e ≫ a = r ≫ e')
    (h' : a ≫ q' = q ≫ s) : e ≫ q ≫ s = r ≫ e' ≫ q' := by
  rw [← h', ← Category.assoc, h, Category.assoc]

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U : Over B} {j : U ⟶ Y}
  {P Q : SchemeTorsor G Y} (m : P.pullback j ≅ Q.pullback j)

/-- A modification as that between the restrictions of one torsor off the points. -/
theorem modification_eq_isoPullback :
    m = (SchemeTorsor.MapOver.ofPullback P j).isoPullback.symm ≪≫
      ((SchemeTorsor.MapOver.ofIso m).compOver (.ofPullback Q j)
        (Category.id_comp j)).isoPullback := by
  have h : (SchemeTorsor.MapOver.ofPullback P j).isoPullback = Iso.refl _ :=
    Iso.ext (SchemeTorsor.Hom.ext ((P.isPullback_pullbackFst j).hom_ext
      ((SchemeTorsor.MapOver.isoPullback_hom_fst _).trans (Category.id_comp _).symm)
      ((SchemeTorsor.MapOver.ofPullback P j).isoPullback.hom.hom_proj.trans
        (Category.id_comp _).symm)))
  let e := (SchemeTorsor.MapOver.ofIso m).compOver (.ofPullback Q j) (Category.id_comp j)
  rw [h]
  exact (Iso.ext (SchemeTorsor.Hom.ext ((Q.isPullback_pullbackFst j).hom_ext
    e.isoPullback_hom_fst.symm (m.hom.hom_proj.trans e.isoPullback.hom.hom_proj.symm)))).trans
      (Iso.refl_trans _).symm

/-- An isomorphism to an inverse image gives a map from other inverse images. -/
theorem exists_mapOver_of_iso {Y' Z : Over B} {T : SchemeTorsor G Z} {a : Y' ⟶ Z} {b : Z ⟶ Y}
    {f : Y' ⟶ Y} (e : T ≅ P.pullback b) (w : a ≫ b = f) :
    ∃ t : SchemeTorsor.MapOver f (T.pullback a) P,
      t.hom = T.pullbackFst a ≫ e.hom.hom ≫ P.pullbackFst b :=
  ⟨(SchemeTorsor.MapOver.ofPullback T a).compOver
    ((SchemeTorsor.MapOver.ofIso e).compOver (.ofPullback P b) (Category.id_comp b)) w, rfl⟩

variable {N₀ N₁ N₂ : Over B} {T₀ : SchemeTorsor G N₀} {T₁ : SchemeTorsor G N₁}
  {T₂ : SchemeTorsor G N₂} {d₀ : N₂ ⟶ N₀} {d₁ : N₂ ⟶ N₁} (r₀ : SchemeTorsor.MapOver d₀ T₂ T₀)
  (r₁ : SchemeTorsor.MapOver d₁ T₂ T₁) (b₀ : N₀ ⟶ Y) (b₁ : N₁ ⟶ Y) (b₂ : N₂ ⟶ U)

/-- The bundles of a span are inverse images of those of a modification, compatibly with the maps of
the span. -/
def IsInverseImage : Prop :=
  ∃ (e₀ : T₀ ≅ P.pullback b₀) (e₁ : T₁ ≅ Q.pullback b₁) (e₂ : T₂ ≅ (P.pullback j).pullback b₂),
    e₂.hom.hom ≫ (P.pullback j).pullbackFst b₂ ≫ P.pullbackFst j =
        r₀.hom ≫ e₀.hom.hom ≫ P.pullbackFst b₀ ∧
      e₂.hom.hom ≫ (P.pullback j).pullbackFst b₂ ≫ m.hom.hom ≫ Q.pullbackFst j =
        r₁.hom ≫ e₁.hom.hom ≫ Q.pullbackFst b₁

variable {m r₀ r₁ b₀ b₁ b₂}

/-- Bundles that are inverse images of those of a modification, compatibly, map to it. -/
theorem IsInverseImage.exists_map (h : IsInverseImage m r₀ r₁ b₀ b₁ b₂) {Y' U' : Over B}
    {j' : U' ⟶ Y'} {a₀ : Y' ⟶ N₀} {a₁ : Y' ⟶ N₁} {a₂ : U' ⟶ N₂} (w₀ : j' ≫ a₀ = a₂ ≫ d₀)
    (w₁ : j' ≫ a₁ = a₂ ≫ d₁) {f : Y' ⟶ Y} {fU : U' ⟶ U} (v₀ : a₀ ≫ b₀ = f) (v₁ : a₁ ≫ b₁ = f)
    (v₂ : a₂ ≫ b₂ = fU) (w : fU ≫ j = j' ≫ f) :
    ∃ (ψ₀ : SchemeTorsor.MapOver f (T₀.pullback a₀) P)
      (ψ₁ : SchemeTorsor.MapOver f (T₁.pullback a₁) Q)
      (t : SchemeTorsor.MapOver fU (T₂.pullback a₂) (P.pullback j)),
      t.compOver (.ofPullback P j) w = (r₀.restrict j' w₀).compOver ψ₀ rfl ∧
        t.compOver ((SchemeTorsor.MapOver.ofIso m).compOver (.ofPullback Q j) (Category.id_comp j))
          w = (r₁.restrict j' w₁).compOver ψ₁ rfl := by
  obtain ⟨e₀, e₁, e₂, h₀, h₁⟩ := h
  obtain ⟨ψ₀, hψ₀⟩ := exists_mapOver_of_iso e₀ v₀
  obtain ⟨ψ₁, hψ₁⟩ := exists_mapOver_of_iso e₁ v₁
  obtain ⟨t, ht⟩ := exists_mapOver_of_iso e₂ v₂
  refine ⟨ψ₀, ψ₁, t, SchemeTorsor.MapOver.ext ?_, SchemeTorsor.MapOver.ext ?_⟩
  · exact (congrArg (· ≫ P.pullbackFst j) ht).trans ((comp_eq_of_squares
      (SchemeTorsor.MapOver.restrict_hom_fst r₀ j' w₀) h₀).trans (congrArg (_ ≫ ·) hψ₀).symm)
  · exact (congrArg (· ≫ m.hom.hom ≫ Q.pullbackFst j) ht).trans ((comp_eq_of_squares
      (SchemeTorsor.MapOver.restrict_hom_fst r₁ j' w₁) h₁).trans (congrArg (_ ≫ ·) hψ₁).symm)

/-- **A modification is a step of a compatible family of bundles.** -/
theorem exists_chain_isInverseImage {N : Type v} [Preorder N] {V : N → Over B}
    {d : ∀ {n n' : N}, n ≤ n' → (V n' ⟶ V n)} (hd : ∀ n, d (le_refl n) = 𝟙 (V n))
    (hdd : ∀ {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n''), d h' ≫ d h = d (h.trans h'))
    {n₀ n₁ n₂ : N} (h₀ : n₀ ≤ n₂) (h₁ : n₁ ≤ n₂) (hcover : ∀ n, n₀ ≤ n ∨ n₁ ≤ n)
    (hboth : ∀ n, n₀ ≤ n → n₁ ≤ n → n₂ ≤ n) (m : P.pullback j ≅ Q.pullback j) {b₀ : V n₀ ⟶ Y}
    {b₁ : V n₁ ⟶ Y} {b₂ : V n₂ ⟶ U} (w₀ : d h₀ ≫ b₀ = b₂ ≫ j) (w₁ : d h₁ ≫ b₁ = b₂ ≫ j) :
    ∃ (T : ∀ n, SchemeTorsor G (V n))
      (r : ∀ {n n' : N} (h : n ≤ n'), SchemeTorsor.MapOver (d h) (T n') (T n))
      (_ : ∀ n, (r (le_refl n)).hom = 𝟙 _)
      (_ : ∀ {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n''),
        (r h').hom ≫ (r h).hom = (r (h.trans h')).hom),
      IsInverseImage m (r h₀) (r h₁) b₀ b₁ b₂ := by
  obtain ⟨T, r, hr, hrr, e₀, e₁, e, he₀, he₁⟩ := exists_chain_of_nodes hd hdd h₀ h₁ hcover hboth
    ((SchemeTorsor.MapOver.ofPullback P j).restrict (d h₀) w₀)
    (((SchemeTorsor.MapOver.ofIso m).compOver (.ofPullback Q j) (Category.id_comp j)).restrict
      (d h₁) w₁)
  exact ⟨T, r, hr, hrr, e₀, e₁, e,
    comp_eq_of_comp_eq he₀ (SchemeTorsor.MapOver.restrict_hom_fst _ _ _),
    comp_eq_of_comp_eq he₁ (SchemeTorsor.MapOver.restrict_hom_fst _ _ _)⟩

end Torsors

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} {ι : Type} [Finite ι]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {l : ι → Label ρ}

/-- The map from the disc around a tuple with the labels of a node to that of the node. -/
def nodeTupleHom (N : ChainNode ρ) {s : Set ι} (h : N.support ⊆ Set.range l)
    (hs : l '' s ⊆ N.punctured) : tupleDisc (x ∘ l) s ⟶ N.disc x where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨_, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := h hj
    exact ⟨x (l i), by simp, (congrArg (· ≫ x (l i)) (PuncturedDiscData.testHom_id R)).trans
      (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨l i, hs ⟨i, hi, rfl⟩,
      ((congrArg (· ≫ x (l i)) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)).symm⟩)

variable [IsProper X.hom] [GrpObj G]

variable (hx : IsClusterDisjoint X (colour ρ) x)

theorem functionsTestHom_discHom_refl (n : ChainNode ρ) :
    functionsTestHom X (ChainNode.discHom hx (le_refl n)) = 𝟙 _ := by
  rw [functionsTestHom, show ChainNode.discHom hx (le_refl n) = 𝟙 _ from
    PuncturedDiscData.Hom.ext rfl, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

omit hx in
theorem tuplePuncture_tupleHom (C : ChainPoint.{u, w} X G) {N N' : ChainNode C.operation}
    {l : ι → Label C.operation} (h : Set.range l = N.support) (hs : l '' ∅ = N.punctured)
    (h' : Set.range l = N'.support) (hs' : l '' Set.univ = N'.punctured) (hN : N ≤ N') :
    tuplePuncture (C.points ∘ l) ≫ functionsTestHom X (C.tupleHom h hs) =
      functionsTestHom X (C.tupleHom h' hs') ≫
        functionsTestHom X (ChainNode.discHom C.disjoint hN) :=
  (functionsTestHom_comp (C.tupleHom h hs) (tupleDiscHom _ _ (Set.subset_univ ∅))
    (C.tupleHom h hs ≫ tupleDiscHom _ _ (Set.subset_univ ∅)) rfl).trans
      (functionsTestHom_comp (ChainNode.discHom C.disjoint hN) (C.tupleHom h' hs') _ rfl).symm

omit hx in
/-- The bundles of a run of a chain that are inverse images of those of a modification give a
morphism of modifications. -/
theorem exists_hom_runPoint (C : ChainPoint.{u, w} X G) (D : RootSet C.operation)
    {l : ι → Label C.operation} (hl : Set.range l = D.labels)
    {P Q : SchemeTorsor G (tupleDiscScheme (C.points ∘ l) ∅)}
    (m : P.pullback (tuplePuncture (C.points ∘ l)) ≅ Q.pullback (tuplePuncture (C.points ∘ l)))
    {g₀ : tupleDisc (C.points ∘ l) ∅ ⟶ D.before.disc C.points} (hg₀ : g₀.map = 𝟙 C.algebra)
    {g₁ : tupleDisc (C.points ∘ l) ∅ ⟶ D.after.disc C.points} (hg₁ : g₁.map = 𝟙 C.algebra)
    {g : tupleDisc (C.points ∘ l) Set.univ ⟶ (D.after.offPoints D.labels).disc C.points}
    (hg : g.map = 𝟙 C.algebra)
    (h : IsInverseImage m (C.restrict (n := D.before) D.agreesOff_before_after.around_le)
      (C.restrict (n := D.after) (D.after.around_le_offPoints D.labels)) (functionsTestHom X g₀)
      (functionsTestHom X g₁) (functionsTestHom X g)) :
    ∃ ψ : LocalHeckePoint.Hom ⟨C.algebra, C.points ∘ l, P, Q, m⟩ (C.runPoint D l hl),
      ψ.map = 𝟙 C.algebra := by
  have hp (i : ι) : (C.points ∘ l) i = testHom (𝟙 C.algebra) ≫ (C.points ∘ l) i :=
    ((congrArg (· ≫ (C.points ∘ l) i) (PuncturedDiscData.testHom_id C.algebra)).trans
      (Category.id_comp _)).symm
  have w₀ := tuplePuncture_tupleHom C (N := D.before) (N' := D.after.offPoints D.labels) hl
    (Set.image_empty l) hl (Set.image_univ.trans hl) D.agreesOff_before_after.around_le
  have w₁ := tuplePuncture_tupleHom C (N := D.after) (N' := D.after.offPoints D.labels) hl
    (Set.image_empty l) hl (Set.image_univ.trans hl) (D.after.around_le_offPoints D.labels)
  obtain ⟨ψ₀, ψ₁, t, k₀, k₁⟩ := h.exists_map w₀ w₁
    (f := tupleDiscMap (𝟙 C.algebra) hp ∅) (fU := tupleDiscMap (𝟙 C.algebra) hp Set.univ)
    (functionsTestHom_comp g₀ (C.tupleHom (N := D.before) hl (Set.image_empty l)) _
      ((congrArg (· ≫ 𝟙 C.algebra) hg₀).trans (Category.id_comp _)))
    (functionsTestHom_comp g₁ (C.tupleHom (N := D.after) hl (Set.image_empty l)) _
      ((congrArg (· ≫ 𝟙 C.algebra) hg₁).trans (Category.id_comp _)))
    (functionsTestHom_comp g (C.tupleHom (N := D.after.offPoints D.labels) hl
      (Set.image_univ.trans hl)) _ ((congrArg (· ≫ 𝟙 C.algebra) hg).trans (Category.id_comp _)))
    (tupleDiscMap_puncture (𝟙 C.algebra) hp)
  have key : ∀ m₀, m₀ = (SchemeTorsor.MapOver.ofPullback P _).isoPullback.symm ≪≫
      ((SchemeTorsor.MapOver.ofIso m).compOver (.ofPullback Q _) (Category.id_comp _)).isoPullback →
      ∃ ψ : LocalHeckePoint.Hom ⟨C.algebra, C.points ∘ l, P, Q, m₀⟩ (C.runPoint D l hl),
        ψ.map = 𝟙 C.algebra := by
    rintro _ rfl
    exact ⟨LocalHeckePoint.ofSpanMap (𝟙 C.algebra) hp ψ₀ ψ₁ t k₀ k₁, rfl⟩
  exact key m (modification_eq_isoPullback m)

/-- Restricting a node to a punctured disc, on the discs around the tuple of its labels. -/
theorem discHom_comp_eq {N N' : ChainNode ρ} (h : N ≤ N') {g : tupleDisc (x ∘ l) ∅ ⟶ N.disc x}
    (hg : g.map = 𝟙 R) {g' : tupleDisc (x ∘ l) Set.univ ⟶ N'.disc x} (hg' : g'.map = 𝟙 R) :
    functionsTestHom X (ChainNode.discHom hx h) ≫ functionsTestHom X g =
      functionsTestHom X g' ≫ tuplePuncture (x ∘ l) :=
  (functionsTestHom_comp g (ChainNode.discHom hx h) (g ≫ ChainNode.discHom hx h) rfl).trans
    (functionsTestHom_comp (tupleDiscHom _ _ (Set.subset_univ ∅)) g' _
      ((Category.id_comp _).trans (hg'.trans
        ((congrArg (· ≫ 𝟙 R) hg).trans (Category.id_comp _)).symm))).symm

/-- **Modifications are those of chains with one step.** -/
theorem exists_runPoint (hρ : (heckeInputs ρ).Subsingleton) (D : RootSet ρ)
    (hl : Set.range l = D.labels) (P Q : SchemeTorsor G (tupleDiscScheme (x ∘ l) ∅))
    (m : P.pullback (tuplePuncture (x ∘ l)) ≅ Q.pullback (tuplePuncture (x ∘ l))) :
    ∃ (T : ∀ n : ChainNode ρ,
        SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
      (r : ∀ {n n' : ChainNode ρ} (h : n ≤ n'),
        SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T n') (T n))
      (h₁ : ∀ n : ChainNode ρ, (r (le_refl n)).hom = 𝟙 _)
      (h₂ : ∀ {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
        (r h').hom ≫ (r h).hom = (r (h.trans h')).hom)
      (ψ : LocalHeckePoint.Hom ⟨R, x ∘ l, P, Q, m⟩
        (ChainPoint.runPoint ⟨ρ, R, x, hx, T, r, h₁, h₂⟩ D l hl)), ψ.map = 𝟙 R := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : tupleDisc (x ∘ l) ∅ ⟶ D.before.disc x, g₀.map = 𝟙 R :=
    ⟨nodeTupleHom D.before hl.ge (by simp), rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : tupleDisc (x ∘ l) ∅ ⟶ D.after.disc x, g₁.map = 𝟙 R :=
    ⟨nodeTupleHom D.after hl.ge (by simp), rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : tupleDisc (x ∘ l) Set.univ ⟶ (D.after.offPoints D.labels).disc x,
      g.map = 𝟙 R :=
    ⟨nodeTupleHom (D.after.offPoints D.labels) hl.ge (Set.image_univ.trans hl).le, rfl⟩
  obtain ⟨T, r, hT, hT', h⟩ := exists_chain_isInverseImage (G := G) (N := ChainNode ρ)
    (V := fun n => testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))
    (d := fun h => functionsTestHom X (ChainNode.discHom hx h)) (functionsTestHom_discHom_refl hx)
    (fun h h' => functionsTestHom_comp _ _ _ (Category.id_comp _))
    D.agreesOff_before_after.around_le (D.after.around_le_offPoints D.labels)
    (before_le_or_after_le hρ D) (fun n => offPoints_le hρ D) m
    (discHom_comp_eq hx _ hg₀ hg) (discHom_comp_eq hx _ hg₁ hg)
  obtain ⟨ψ, hψ⟩ := exists_hom_runPoint ⟨ρ, R, x, hx, T, r, hT, hT'⟩ D hl m hg₀ hg₁ hg h
  exact ⟨T, r, hT, hT', ψ, hψ⟩

end SatakeTheory.HeckeTransport

end
