import Canon.LanglandsStatement.Hecke.Projections
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.RestrictedMaps

/-!
# Modifications between two families of bundles

Let `P` and `Q` be families of bundles over algebras of finite type.  Modifications at constant
points, with affine complement, of a bundle that comes from `P` to one that comes from `Q` are
classified by an ind-affine functor.

## Main results

* `SatakeTheory.CoarseFunctor.exists_heckeClasses`: the functor of classes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

section Restrictions

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S] {S' : Type u} [CommRing S'] [Algebra k S']
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y'}

/-- The map of affine restrictions of a map of torsors is its restriction. -/
theorem algHomEquivSpec_comp_inv (r : AffineRestriction P j) (r' : AffineRestriction P₁ j')
    {ψ : S →ₐ[k] S'} {f : Y' ⟶ Y} (e : MapOver f P₁ P) (w : algHomEquivSpec ψ ≫ j = j' ≫ f)
    {φ : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (h : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ e.hom) :
    algHomEquivSpec φ.toAlgHom ≫ r.iso.inv =
      r'.iso.inv ≫ (e.restrict (algHomEquivSpec ψ) w).hom := by
  apply (P.isPullback_pullbackFst j).hom_ext
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, ← Category.assoc r'.iso.inv]
    exact h
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, r.isModel.inv_proj,
      ← Category.assoc, r'.isModel.inv_proj]
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext φ.map_algebraMap)).trans (algHomEquivSpec_comp _ _))

end Restrictions

section Charts

variable {k H O : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [CommRing O] [Algebra k O] [Algebra.FiniteType k O] {X : Over (Spec (CommRingCat.of k))}
  {j : ∀ A : CommAlgCat.{u} k, (Spec (.of (A ⊗[k] O))).asOver (Spec (.of k)) ⟶ X ⊗ testScheme A}
  (hj : ∀ {A A' : CommAlgCat.{u} k} (f : A ⟶ A'),
    algHomEquivSpec (mapTimes O f.hom) ≫ j A = j A' ≫ X ◁ testHom f)

/-- **The classes of maps between the restrictions of two families of torsors** to affine charts. -/
theorem exists_restrictionClasses {B C : CommAlgCat.{u} k} [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] (P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B))
    (Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme C)) :
    ∃ (F : CommAlgCat.{u} k ⥤ Type u)
      (cl : ∀ (A : CommAlgCat.{u} k) (S T : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A))
        (_ : MapOver (j A) (S.pullback (j A)) T) (f : B ⟶ A) (g : C ⟶ A)
        (_ : MapOver (X ◁ testHom f) S P) (_ : MapOver (X ◁ testHom g) T Q), F.obj A),
      IsIndAffine F ∧
      (∀ {A A' : CommAlgCat.{u} k} (a : A ⟶ A') {S T e S' T' e' f g f' g'}
        (s : MapOver (X ◁ testHom a) S' S) (t : MapOver (X ◁ testHom a) T' T)
        (m : MapOver (X ◁ testHom f) S P) (n : MapOver (X ◁ testHom g) T Q)
        (m' : MapOver (X ◁ testHom f') S' P) (n' : MapOver (X ◁ testHom g') T' Q), f ≫ a = f' →
          g ≫ a = g' → s.hom ≫ m.hom = m'.hom → t.hom ≫ n.hom = n'.hom →
          (F.map a (cl A S T e f g m n) = cl A' S' T' e' f' g' m' n' ↔
            e'.hom ≫ t.hom =
              (s.restrict (algHomEquivSpec (mapTimes O a.hom)) (hj a)).hom ≫ e.hom)) ∧
      (∀ {A A' : CommAlgCat.{u} k} (a : A ⟶ A') {S T e f g m n S' T' e' f' g' m' n'},
        F.map a (cl A S T e f g m n) = cl A' S' T' e' f' g' m' n' → f ≫ a = f' ∧ g ≫ a = g') ∧
      ∀ {A : CommAlgCat.{u} k} (p : F.obj A), ∃ (f : B ⟶ A) (g : C ⟶ A), ∀ S T m n,
        ∃ e, cl A S T e f g m n = p := by
  let r (A : CommAlgCat.{u} k) (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)) :
    AffineRestriction S (j A) := Classical.choice (exists_affineRestriction S (j A))
  obtain ⟨F, cl, hF, h₁, h₂, h₃, h₄⟩ := exists_pairClasses (r B P).torsor (r C Q).torsor
  -- The maps from the restrictions of the two families.
  have hu {A : CommAlgCat.{u} k} {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)} {f : B ⟶ A}
      (m : MapOver (X ◁ testHom f) S P) :
      ∃ u : AffineTorsor.Hom (mapTimes O f.hom) (r B P).torsor (r A S).torsor,
        algHomEquivSpec u.toAlgHom ≫ (r B P).point = (r A S).point ≫ m.hom :=
    (r B P).exists_hom _ m (hj f)
  have hv {A : CommAlgCat.{u} k} {S T : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
      (e : MapOver (j A) (S.pullback (j A)) T) {g : C ⟶ A} (n : MapOver (X ◁ testHom g) T Q) :
      ∃ v : AffineTorsor.Hom (mapTimes O g.hom) (r C Q).torsor (r A S).torsor,
        algHomEquivSpec v.toAlgHom ≫ (r C Q).point = (r A S).iso.inv ≫ e.hom ≫ n.hom :=
    (r C Q).exists_hom_of_mapOver _ (e.comp n) (hj g)
  choose u hu using @hu
  choose v hv using @hv
  refine ⟨F, fun A S T e f g m n => cl A f.hom g.hom _ (u m) (v e n), hF, ?_, ?_, ?_⟩
  · intro A A' a S T e S' T' e' f g f' g' s t m n m' n' hf hg hm hn
    obtain ⟨τ, hτ⟩ := (r A S).exists_hom (r A' S') s (hj a)
    have hτ' := algHomEquivSpec_comp_inv _ _ _ (hj a) hτ
    have hf' : a.hom.comp f.hom = f'.hom := congrArg CommAlgCat.Hom.hom hf
    have hg' : a.hom.comp g.hom = g'.hom := congrArg CommAlgCat.Hom.hom hg
    let v' : AffineTorsor.Hom (mapTimes O g'.hom) (r C Q).torsor (r A' S').torsor :=
      τ.comp (v e n) (mapTimes_apply_apply hg')
    have hu' : τ.toAlgHom.comp (u m).toAlgHom = (u m').toAlgHom := by
      refine congrArg AffineTorsor.Hom.toAlgHom ((r B P).hom_ext (r A' S')
        (φ := τ.comp (u m) (mapTimes_apply_apply hf')) ?_)
      refine (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·) (hu m)).trans ?_)
      exact ((reassoc_of% hτ) _).trans ((congrArg (_ ≫ ·) hm).trans (hu m').symm)
    have key : algHomEquivSpec v'.toAlgHom ≫ (r C Q).point = (r A' S').iso.inv ≫
        (s.restrict (algHomEquivSpec (mapTimes O a.hom)) (hj a)).hom ≫ e.hom ≫ n.hom :=
      (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·) (hv e n)).trans
        ((reassoc_of% hτ') _))
    rw [h₁ a (u m) (v e n) (u m') v' τ hf' hg' hu' rfl]
    have key' : algHomEquivSpec (v e' n').toAlgHom ≫ (r C Q).point =
        (r A' S').iso.inv ≫ e'.hom ≫ t.hom ≫ n.hom := by rw [hv, hn]
    refine ⟨fun h => n.isPullback.hom_ext ?_ ?_, fun h => ?_⟩
    · have h' := h₃ _ _ _ h
      rw [← h', key, cancel_epi] at key'
      rw [Category.assoc, Category.assoc, key']
    · rw [Category.assoc, Category.assoc, t.isPullback.w, e.isPullback.w, e'.isPullback.w_assoc,
        MapOver.restrict_hom_proj_assoc, hj]
    · refine congrArg (cl A' f'.hom g'.hom _ (u m')) ((r C Q).hom_ext (r A' S') ?_)
      rw [key, key', reassoc_of% h]
  · intro A A' a S T e f g m n S' T' e' f' g' m' n' h
    let τ := (r A S).torsor.baseChangeHom (mapTimes O a.hom)
    rw [h₁ a (u m) (v e n) (τ.comp (u m) (mapTimes_apply_apply rfl))
      (τ.comp (v e n) (mapTimes_apply_apply rfl)) τ rfl rfl rfl rfl] at h
    exact ⟨CommAlgCat.hom_ext (h₂ _ _ _ _ h).1, CommAlgCat.hom_ext (h₂ _ _ _ _ h).2⟩
  · intro A p
    obtain ⟨f, g, h⟩ := h₄ p
    refine ⟨CommAlgCat.ofHom f, CommAlgCat.ofHom g, fun S T m n => ?_⟩
    obtain ⟨v', hv'⟩ := h _ (u m)
    obtain ⟨m₀, hm₀⟩ := (r C Q).isModel.exists_mapOver_of_algHom (r A S).isModel v'.toAlgHom
      v'.map_algebraMap v'.isEquivariant
    let e := n.lift (m₀.compOver (MapOver.ofPullback Q (j C)) (hj (CommAlgCat.ofHom g))) (j A) rfl
    refine ⟨e, Eq.trans (congrArg (cl A f g _ (u m)) ((r C Q).hom_ext (r A S) ?_)) hv'⟩
    have he : e.hom ≫ n.hom = m₀.hom ≫ Q.pullbackFst (j C) := MapOver.lift_hom_fst ..
    rw [hv, he, hm₀]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

end Charts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom] {ι : Type u}
  [Fintype ι]

omit [IsSeparated X.hom] [LocallyOfFiniteType X.hom] in
/-- The maps of products with spectra compose. -/
theorem whiskerLeft_testHom_comp {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {a : B ⟶ C} {f' : A ⟶ C}
    (h : f ≫ a = f') : X ◁ testHom a ≫ X ◁ testHom f = X ◁ testHom f' := by
  rw [← h, ← whiskerLeft_comp, ← Functor.map_comp, ← op_comp]

/-- **The classes of modifications between two families of bundles** at constant points with affine
complement. -/
theorem exists_heckeClasses (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))
    [IsAffine (graphsComplement x).left] (P Q : (bunStack X (hopfGroup k H)).obj)
    [Algebra.FiniteType k (BunPoint.algebra P)] [Algebra.FiniteType k (BunPoint.algebra Q)] :
    ∃ (F : CommAlgCat.{u} k ⥤ Type u)
      (cl : ∀ w : HeckePoint X (hopfGroup k H) ι, (∀ i, w.points i = groundTuple x w.algebra i) →
        (P ⟶ (heckeSource X (hopfGroup k H) ι).obj w) →
        (Q ⟶ (heckeModified X (hopfGroup k H) ι).obj w) → F.obj w.algebra),
      IsIndAffine F ∧
      (∀ {w w' : HeckePoint X (hopfGroup k H) ι} (φ : w ⟶ w') (hw hw' m n),
        F.map (HeckePoint.Hom.map φ) (cl w hw m n) =
          cl w' hw' (m ≫ (heckeSource X (hopfGroup k H) ι).map φ)
            (n ≫ (heckeModified X (hopfGroup k H) ι).map φ)) ∧
      (∀ {w w' : HeckePoint X (hopfGroup k H) ι} (a : w.algebra ⟶ w'.algebra) (hw hw' m n m' n'),
        F.map a (cl w hw m n) = cl w' hw' m' n' → ∃ φ : w ⟶ w', HeckePoint.Hom.map φ = a ∧
          m ≫ (heckeSource X (hopfGroup k H) ι).map φ = m' ∧
          n ≫ (heckeModified X (hopfGroup k H) ι).map φ = n') ∧
      ∀ {A : CommAlgCat.{u} k} (p : F.obj A),
        ∃ (S T : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A))
          (β : S.pullback (graphsComplementι (groundTuple x A)) ≅
            T.pullback (graphsComplementι (groundTuple x A))) (m : _) (n : _),
          cl ⟨A, groundTuple x A, S, T, β⟩ (fun _ => rfl) m n = p := by
  obtain ⟨O, _, _, j, hO, hj, hi⟩ := exists_offPointCharts x
  choose i hi hij using hi
  obtain ⟨F, cl, hF, h₁, h₂, h₃⟩ := exists_restrictionClasses hj (BunPoint.torsor P)
    (BunPoint.torsor Q)
  let mo (w : HeckePoint X (hopfGroup k H) ι) (hw : ∀ i, w.points i = groundTuple x w.algebra i) :=
    MapOver.ofRestriction w.modification (i w.algebra w.points hw) (hij w.algebra w.points hw)
  -- Maps of modifications on the affine charts.
  have comm {w w' : HeckePoint X (hopfGroup k H) ι} (hw hw') (a : w.algebra ⟶ w'.algebra)
      (hp : ∀ i, w'.points i = testHom a ≫ w.points i)
      (s : MapOver (X ◁ testHom a) w'.source w.source)
      (t : MapOver (X ◁ testHom a) w'.target w.target) :
      w'.modification.hom.hom ≫ w'.target.pullbackFst (graphsComplementι w'.points) ≫ t.hom =
        (s.restrict (graphsComplementMap _ w.points w'.points hp)
          (graphsComplementMap_ι _ w.points w'.points hp)).hom ≫
            w.modification.hom.hom ≫ w.target.pullbackFst (graphsComplementι w.points) ↔
      (mo w' hw').hom ≫ t.hom =
        (s.restrict (algHomEquivSpec (mapTimes O a.hom)) (hj a)).hom ≫ (mo w hw).hom := by
    have := hi w'.algebra w'.points hw'
    refine MapOver.ofRestriction_comm_iff s t _ _ _ _ (graphsComplement.hom_ext ?_)
    rw [Category.assoc, Category.assoc, hij, graphsComplementMap_ι, ← Category.assoc, hij]
    exact hj a
  refine ⟨F, fun w hw m n => cl w.algebra w.source w.target (mo w hw) (BunPoint.Hom.map m)
    (BunPoint.Hom.map n) (BunPoint.Hom.torsor m) (BunPoint.Hom.torsor n), hF, ?_, ?_, ?_⟩
  · intro w w' φ hw hw' m n
    have e := (comm hw hw' _ (HeckePoint.Hom.points_eq φ) (HeckePoint.Hom.source φ)
      (HeckePoint.Hom.target φ)).1 (HeckePoint.Hom.modification_comm φ)
    let m' := m ≫ (heckeSource X (hopfGroup k H) ι).map φ
    let n' := n ≫ (heckeModified X (hopfGroup k H) ι).map φ
    have hm : BunPoint.Hom.map m' = BunPoint.Hom.map m ≫ HeckePoint.Hom.map φ := rfl
    have hn : BunPoint.Hom.map n' = BunPoint.Hom.map n ≫ HeckePoint.Hom.map φ := rfl
    have hm' : (BunPoint.Hom.torsor m').hom =
      (HeckePoint.Hom.source φ).hom ≫ (BunPoint.Hom.torsor m).hom := rfl
    have hn' : (BunPoint.Hom.torsor n').hom =
      (HeckePoint.Hom.target φ).hom ≫ (BunPoint.Hom.torsor n).hom := rfl
    exact (h₁ (HeckePoint.Hom.map φ) (HeckePoint.Hom.source φ) (HeckePoint.Hom.target φ)
      (BunPoint.Hom.torsor m) (BunPoint.Hom.torsor n) (BunPoint.Hom.torsor m')
      (BunPoint.Hom.torsor n') hm.symm hn.symm hm'.symm hn'.symm).2 e
  · intro w w' a hw hw' m n m' n' h
    obtain ⟨hf, hg⟩ := h₂ a h
    let s := (BunPoint.Hom.torsor m).lift (BunPoint.Hom.torsor m') (X ◁ testHom a)
      (whiskerLeft_testHom_comp hf)
    let t := (BunPoint.Hom.torsor n).lift (BunPoint.Hom.torsor n') (X ◁ testHom a)
      (whiskerLeft_testHom_comp hg)
    have hs : s.hom ≫ (BunPoint.Hom.torsor m).hom = (BunPoint.Hom.torsor m').hom :=
      MapOver.lift_hom_fst ..
    have ht : t.hom ≫ (BunPoint.Hom.torsor n).hom = (BunPoint.Hom.torsor n').hom :=
      MapOver.lift_hom_fst ..
    have hp (i) : w'.points i = testHom a ≫ w.points i := by rw [hw', hw, testHom_groundTuple]
    exact ⟨⟨a, hp, s, t, (comm hw hw' a hp s t).2 ((h₁ a s t _ _ _ _ hf hg hs ht).1 h)⟩, rfl,
      BunPoint.Hom.ext hf hs, BunPoint.Hom.ext hg ht⟩
  · intro A p
    obtain ⟨f, g, h⟩ := h₃ p
    let S := (BunPoint.torsor P).pullback (X ◁ testHom f)
    let T := (BunPoint.torsor Q).pullback (X ◁ testHom g)
    obtain ⟨e, he⟩ := h S T (.ofPullback _ _) (.ofPullback _ _)
    have := hi A (groundTuple x A) fun _ => rfl
    obtain ⟨β, hβ⟩ := MapOver.exists_ofRestriction_eq (i A (groundTuple x A) fun _ => rfl)
      (hij _ _ _) e
    exact ⟨S, T, β, ⟨f, .ofPullback _ _⟩, ⟨g, .ofPullback _ _⟩,
      (congrArg (fun e => cl A S T e f g _ _) hβ).trans he⟩

end SatakeTheory.CoarseFunctor
