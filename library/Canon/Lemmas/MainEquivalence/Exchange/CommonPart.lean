import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Bundles that agree off two points

A loop at a point `x` of a curve changes a bundle into another one that is the same off `x`. Let
both be modified at points off `x`. Off all these points the modified bundles have a common part,
namely the torsor off `x` from which the bundles are glued.

## Main results

* `AlgebraicGeometry.SchemeTorsor.MapOver.exists_comp_of_pullback`: maps read in inverse images.
* `SatakeTheory.MainEquivalence.exists_commonTorsor`: **the common part.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.SchemeTorsor.MapOver

/-- A map of torsors on an inverse image, read on a part where the torsor is given. -/
theorem exists_comp_of_pullback {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y₀ Z V W : Over B}
    {c : V ⟶ Y₀} {q : Z ⟶ Y₀} {l : Z ⟶ Y} {r₀ : W ⟶ V} {r : W ⟶ Z} (w : r ≫ q = r₀ ≫ c)
    {P : SchemeTorsor G V} {E : SchemeTorsor G Y₀} {S : SchemeTorsor G Y} {R : SchemeTorsor G W}
    (m : MapOver r₀ R P) (e : MapOver c P E) (a : MapOver l (E.pullback q) S) :
    ∃ b : MapOver (r ≫ l) R S, ∀ {T : Over B} (s : T ⟶ R.tot) (z : T ⟶ (E.pullback q).tot),
      z ≫ E.pullbackFst q = s ≫ m.hom ≫ e.hom → z ≫ (E.pullback q).proj = s ≫ R.proj ≫ r →
        s ≫ b.hom = z ≫ a.hom := by
  let n := (ofPullback E q).lift (m.comp e) r w
  refine ⟨n.comp a, fun {T} s z h h' => ?_⟩
  have hn : n.hom ≫ E.pullbackFst q = m.hom ≫ e.hom := lift_hom_fst _ _ _ _
  have hz : s ≫ n.hom = z := (E.isPullback_pullbackFst q).hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hn).trans h.symm))
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) n.isPullback.w).trans h'.symm))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) hz)

end AlgebraicGeometry.SchemeTorsor.MapOver

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry.SchemeTorsor (MapOver)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (C : DiscCover X)

/-- The maps of the open parts are natural. -/
theorem off_map_comp_offMap {S S' : CommAlgCat.{u} k} (φ : S ⟶ S') :
    C.off.map φ.op ≫ C.offMap.app (op S) = C.offMap.app (op S') ≫ X ◁ testHom φ :=
  C.offMap.naturality φ.op

/-- They are monomorphisms. -/
instance mono_offMap (S : CommAlgCat.{u} k) : Mono (C.offMap.app (op S)) :=
  have : Mono (C.offMap.app (op S)).left := have := (C.hasGlueCharts (op S)).1; inferInstance
  Over.mono_of_mono_left _

variable {C} {H : Type u} [CommRing H] [HopfAlgebra k H] {P : OffPoint (hopfGroup k H) C}
  (E : Glueing P) {A : CommAlgCat.{u} k} (f : P.algebra ⟶ A)
  (g : C.meet.obj (op A) ⟶ hopfGroup k H) (Q : Glueing ((P.push f).move g))
  {B A' : CommAlgCat.{u} k} {j : P.algebra ⟶ B} {f' : B ⟶ A'} {τ : A ⟶ A'} (w : j ≫ f' = f ≫ τ)
  {I : Type u} {y : I → (testScheme P.algebra ⟶ X)}

include w in
/-- The points over two algebras agree over a common one. -/
theorem paramTuple_eq_comp (i : I) : paramTuple (fun i => testHom f ≫ y i) τ.hom i =
    testHom f' ≫ paramTuple y j.hom i := by
  show testHom τ ≫ testHom f ≫ y i = testHom f' ≫ testHom j ≫ y i
  rw [← Category.assoc, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
    ← PuncturedDiscData.testHom_comp, w]

variable [Fintype I]

/-- The section on the disc of a glued bundle, off the graphs of points that do not meet the
disc. -/
theorem exists_frame_off {v : C.disc.obj (op B) ⟶ graphsComplement (paramTuple y j.hom)}
    (hv : v ≫ graphsComplementι _ = C.discMap.app (op B)) :
    ∃ F : C.disc.obj (op B) ⟶ (E.torsor.pullback (offToBase y j.hom)).tot,
      F ≫ E.torsor.pullbackFst _ = C.disc.map j.op ≫ E.frame ∧
        F ≫ (E.torsor.pullback _).proj = v := by
  refine ⟨(E.torsor.isPullback_pullbackFst _).lift (C.disc.map j.op ≫ E.frame) v ?_,
    IsPullback.lift_fst _ _ _ _, IsPullback.lift_snd _ _ _ _⟩
  rw [Category.assoc, E.frame_proj, offToBase, ← Category.assoc v, hv]
  exact C.discMap.naturality j.op

/-- **The common part** of modifications of two bundles that are the same off a point, and its maps
to them in terms of points. -/
theorem exists_commonTorsor [IsSeparated X.hom]
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
    (a : MapOver (graphsComplementι (paramTuple y j.hom)) (E.torsor.pullback (offToBase y j.hom)) S)
    {S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A')}
    (a' : MapOver (graphsComplementι (paramTuple (fun i => testHom f ≫ y i) τ.hom))
      (Q.torsor.pullback (offToBase (fun i => testHom f ≫ y i) τ.hom)) S')
    {W : Over (Spec (CommRingCat.of k))}
    {r : W ⟶ graphsComplement (paramTuple (fun i => testHom f ≫ y i) τ.hom)}
    {r' : W ⟶ C.off.obj (op A')} (hW : r ≫ graphsComplementι _ = r' ≫ C.offMap.app (op A')) :
    ∃ (b : MapOver r' (P.torsor.pullback (r' ≫ C.off.map (f ≫ τ).op))
        ((S.pullback (C.offMap.app (op B))).pullback (C.off.map f'.op)))
      (b' : MapOver (r ≫ graphsComplementι _) (P.torsor.pullback (r' ≫ C.off.map (f ≫ τ).op)) S'),
      (∀ {T : Over (Spec (CommRingCat.of k))} (s : T ⟶ (P.torsor.pullback _).tot)
        (q : T ⟶ (E.torsor.pullback (offToBase y j.hom)).tot),
        q ≫ E.torsor.pullbackFst _ = s ≫ P.torsor.pullbackFst _ ≫ E.off.hom →
        q ≫ (E.torsor.pullback _).proj = s ≫ (P.torsor.pullback _).proj ≫ r ≫
          graphsComplementMap (testHom f') _ _ (paramTuple_eq_comp f w) →
        (s ≫ b.hom) ≫ (S.pullback _).pullbackFst _ ≫ S.pullbackFst _ = q ≫ a.hom) ∧
      ∀ {T : Over (Spec (CommRingCat.of k))} (s : T ⟶ (P.torsor.pullback _).tot)
        (s' : T ⟶ (P.push f).torsor.tot)
        (q : T ⟶ (Q.torsor.pullback (offToBase (fun i => testHom f ≫ y i) τ.hom)).tot),
        s' ≫ P.torsor.pullbackFst _ = s ≫ P.torsor.pullbackFst _ →
        q ≫ Q.torsor.pullbackFst _ = s' ≫ Q.off.hom →
        q ≫ (Q.torsor.pullback _).proj = s ≫ (P.torsor.pullback _).proj ≫ r →
        s ≫ b'.hom = q ≫ a'.hom := by
  have hq (V : Over (Spec (CommRingCat.of k))) (v : V ⟶ X ⊗ testScheme A') :
      v ≫ X ◁ testHom f' ≫ X ◁ testHom j = v ≫ X ◁ testHom (f ≫ τ) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, w]
  have hr : (r ≫ graphsComplementMap (testHom f') _ _ (paramTuple_eq_comp f w)) ≫
      offToBase y j.hom = (r' ≫ C.off.map (f ≫ τ).op) ≫ C.offMap.app (op P.algebra) := by
    rw [Category.assoc, Category.assoc, off_map_comp_offMap, ← Category.assoc r', ← hW]
    refine Eq.trans ?_ (hq W (r ≫ graphsComplementι _))
    rw [offToBase, graphsComplementMap_ι_assoc, Category.assoc]
    rfl
  let m := MapOver.ofPullback P.torsor (r' ≫ C.off.map (f ≫ τ).op)
  obtain ⟨b₀, hb₀⟩ := MapOver.exists_comp_of_pullback hr m E.off a
  let n := (MapOver.ofPullback (S.pullback (C.offMap.app (op B))) (C.off.map f'.op)).comp
    (.ofPullback S _)
  let b := n.lift b₀ r' (by
    rw [off_map_comp_offMap, ← Category.assoc, ← hW, Category.assoc, Category.assoc,
      graphsComplementMap_ι])
  have hb : b.hom ≫ n.hom = b₀.hom := MapOver.lift_hom_fst _ _ _ _
  let m' := (MapOver.ofPullback P.torsor (C.off.map f.op)).lift m (r' ≫ C.off.map τ.op) (by
    rw [Category.assoc, ← Functor.map_comp, ← op_comp])
  have hm' : m'.hom ≫ P.torsor.pullbackFst (C.off.map f.op) = m.hom := MapOver.lift_hom_fst _ _ _ _
  obtain ⟨b', hb'⟩ := MapOver.exists_comp_of_pullback (r := r) (r₀ := r' ≫ C.off.map τ.op)
    (q := offToBase (fun i => testHom f ≫ y i) τ.hom) (by
      rw [Category.assoc, off_map_comp_offMap, ← Category.assoc r', ← hW, Category.assoc]
      rfl) m' Q.off a'
  refine ⟨b, b', fun {T} s q h h' => ?_, fun {T} s s' q h h' h'' => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hb).trans (hb₀ s q h h'))
  · have hs : s ≫ m'.hom = s' := by
      refine (P.torsor.isPullback_pullbackFst (C.off.map f.op)).hom_ext
        ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hm').trans h.symm)) ?_
      rw [← cancel_mono (C.offMap.app (op A))]
      refine Eq.trans ?_ ((congrArg (· ≫ Q.torsor.proj) h').trans ((Category.assoc _ _ _).trans
        ((congrArg (s' ≫ ·) Q.off.isPullback.w).trans (Category.assoc _ _ _).symm)))
      rw [Category.assoc, Category.assoc, reassoc_of% m'.isPullback.w, off_map_comp_offMap,
        ← Category.assoc r', ← hW]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
        (Q.torsor.isPullback_pullbackFst _).w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ offToBase _ _) h'')))).symm
      simp only [Category.assoc]
      rfl
    exact hb' s q (h'.trans ((congrArg (· ≫ Q.off.hom) hs.symm).trans (Category.assoc _ _ _))) h''

end SatakeTheory.MainEquivalence

end
