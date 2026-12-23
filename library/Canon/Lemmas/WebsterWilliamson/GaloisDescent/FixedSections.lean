import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Coverings
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Invariants
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Models

/-!
# The fixed sections of a Weil sheaf form a system of sheaves over the base field

Let `k` be a finite field. The sections of a Weil sheaf on a quotient stack over `k` that the
Frobenius automorphism fixes form a projective system of sheaves on the schemes over `k`.

## Main definition

* `WebsterWilliamson.QuotientStack.fixedSections S F R`: the functor of the fixed sections.
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

namespace Chart.Model

variable [S.IsAlgebraic] {P : Chart S F} {q q' r : LisseEtale S k}

/-- Two maps from a chart to schemes over `k` factor through a common model. -/
theorem exists_common (a : (Chart.toAffine S F).obj P ⟶ (LisseEtale.toAffine S k).obj q)
    (a' : (Chart.toAffine S F).obj P ⟶ (LisseEtale.toAffine S k).obj q') :
    ∃ (M : P.Model) (e : M.scheme ⟶ q) (e' : M.scheme ⟶ q'),
      M.hom ≫ (LisseEtale.toAffine S k).map e = a ∧
        M.hom ≫ (LisseEtale.toAffine S k).map e' = a' := by
  obtain ⟨M₀⟩ := nonempty_model P
  obtain ⟨M₁, -, e, -, -, he⟩ := M₀.exists_factor a
  obtain ⟨M, b, e', -, hb, he'⟩ := M₁.exists_factor a'
  exact ⟨M, b ≫ e, e', by rw [Functor.map_comp, ← Category.assoc, hb, he], he'⟩

end Chart.Model

namespace invariants

variable {W W' : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R} {m n l : ℕ} {q r t : LisseEtale S k}

theorem map_id (s : invariants W m q) : map W (𝟙 q) (le_refl m) s = s :=
  ext_of_pull (by rw [pull_map, CategoryTheory.Functor.map_id, Category.comp_id])

theorem map_map (e : q ⟶ r) (e' : r ⟶ t) (h : m ≤ n) (h' : n ≤ l) (s : invariants W l t) :
    map W e h (map W e' h' s) = map W (e ≫ e') (h.trans h') s :=
  ext_of_pull (by rw [pull_map, pull_map, pull_map, Functor.map_comp, Category.assoc])

theorem map_map_id (h : m ≤ n) (h' : n ≤ l) (s : invariants W l q) :
    map W (𝟙 q) h (map W (𝟙 q) h' s) = map W (𝟙 q) (h.trans h') s := by
  rw [map_map, Category.comp_id]

/-- The presheaf of the fixed sections. -/
def presheaf (W : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) (m : ℕ) :
    (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj q := .of R (invariants W m q.unop)
  map e := ModuleCat.ofHom (map W e.unop (le_refl m))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext map_id)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun s ↦
    (map_map _ _ (le_refl m) (le_refl m) s).symm)

/-- Compatible fixed sections have the same restriction to a chart. -/
theorem pull_eq_pull [S.IsAlgebraic] {P : Chart S F} {r' : LisseEtale S k} {e : r ⟶ q} {e' : r' ⟶ q}
    {s : invariants W m r} {s' : invariants W m r'}
    (hs : ∀ (t : LisseEtale S k) (g : t ⟶ r) (g' : t ⟶ r'), g ≫ e = g' ≫ e' →
      map W g (le_refl m) s = map W g' (le_refl m) s')
    {b : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj r}
    {b' : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj r'}
    (h : b ≫ (toAffine S k).map e = b' ≫ (toAffine S k).map e') (hP : P.level ≤ m) :
    pull b hP s = pull b' hP s' := by
  obtain ⟨M, g, g', rfl, rfl⟩ := Chart.Model.exists_common b b'
  rw [← pull_map _ hP _ (le_refl m), ← pull_map _ hP _ (le_refl m),
    hs _ g g' (M.hom_ext (by simpa using h))]

attribute [local instance] hasSheafCompose_forget in
/-- The fixed sections of a sheaf form a sheaf. -/
theorem isSheaf [S.IsAlgebraic] (hW : Presheaf.IsSheaf (etaleTopology S F) W) (m : ℕ) :
    Presheaf.IsSheaf (lisseEtaleTopology S k) (presheaf W m) := by
  have hW' := (isSheaf_iff_isSheaf_of_type _ _).1 (GrothendieckTopology.HasSheafCompose.isSheaf
    (F := forget (ModuleCat.{0} R)) W hW)
  refine isSheaf_of_isSheaf_forget fun q T hT x hx ↦ ?_
  let x' {r : LisseEtale S k} (e : r ⟶ q) (he : T e) : invariants W m r := x e he
  have hx' {r r' : LisseEtale S k} {e : r ⟶ q} {e' : r' ⟶ q} (he : T e) (he' : T e') {P : Chart S F}
      {b : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj r}
      {b' : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj r'}
      (h : b ≫ (toAffine S k).map e = b' ≫ (toAffine S k).map e') (hP : P.level ≤ m) :
      pull b hP (x' e he) = pull b' hP (x' e' he') :=
    pull_eq_pull (fun t g g' h ↦ hx g g' he he' h) h hP
  let T' := Chart.pullbackSieve (extendProj (F := F) m q) T
  have hT' := hW' T' (Chart.pullbackSieve_mem _ hT)
  have hl {Q : Chart S F} (f : Q ⟶ q.extend F m) : Q.level ≤ m := f.level_le
  have key (Q : Chart S F) (f : Q ⟶ q.extend F m) (hf : T' f) : ∃ y : W.obj (op Q),
      ∀ (r : LisseEtale S k) (e : r ⟶ q) (b : (Chart.toAffine S F).obj Q ⟶ (toAffine S k).obj r)
        (he : T e), b ≫ (toAffine S k).map e = (Chart.toAffine S F).map f ≫ extendProj m q →
          y = pull b (hl f) (x' e he) := by
    obtain ⟨r, e, b, he, h⟩ := hf
    exact ⟨pull b (hl f) (x' e he), fun r' e' b' he' h' ↦ hx' he he' (h.trans h'.symm) _⟩
  choose y hy using key
  obtain ⟨s, hs, -⟩ := hT' y fun Q₁ Q₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h ↦ by
    obtain ⟨r₁, e₁, b₁, he₁, h₁⟩ := id hf₁
    obtain ⟨r₂, e₂, b₂, he₂, h₂⟩ := id hf₂
    change W.map g₁.op (y _ _ _) = W.map g₂.op (y _ _ _)
    rw [hy _ f₁ hf₁ r₁ e₁ b₁ he₁ h₁, hy _ f₂ hf₂ r₂ e₂ b₂ he₂ h₂, map_pull, map_pull]
    refine hx' he₁ he₂ ?_ _
    rw [Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, h]
  have hs' : s ∈ invariants W m q := fun i ↦ hT'.isSeparatedFor.ext fun Q f hf ↦ by
    obtain ⟨r, e, b, he, h⟩ := id hf
    have h' : b ≫ (toAffine S k).map e =
        (Chart.toAffine S F).map (f ≫ extendFrobenius F m q i) ≫ extendProj m q := by
      rw [Functor.map_comp, Category.assoc, extendFrobenius_comp_proj, h]
    change W.map f.op (W.map (extendFrobenius F m q i).op s) = W.map f.op s
    refine Eq.trans ?_ ((hs (f ≫ extendFrobenius F m q i) ⟨r, e, b, he, h'⟩).trans
      ((hy _ _ ⟨r, e, b, he, h'⟩ r e b he h').trans
        ((hs f hf).trans (hy _ f hf r e b he h)).symm))
    exact congr($(W.map_comp (extendFrobenius F m q i).op f.op) s).symm
  have hs'' {Q : Chart S F} {f : Q ⟶ q.extend F m} {r : LisseEtale S k} {e : r ⟶ q}
      {b : (Chart.toAffine S F).obj Q ⟶ (toAffine S k).obj r}
      (h : b ≫ (toAffine S k).map e = (Chart.toAffine S F).map f ≫ extendProj m q)
      (t : invariants W m q) : W.map f.op t.1 = pull b (hl f) (map W e (le_refl m) t) := by
    rw [pull_map, ← pull_eq f (hl f) t]
    congr 2
    exact h.symm
  refine ⟨⟨s, hs'⟩, fun r e he ↦ ?_, fun t ht ↦ ?_⟩
  · refine ext_of_pull (s := map W e (le_refl m) ⟨s, hs'⟩) (t := x' e he) ?_
    let f : r.extend F m ⟶ q.extend F m := extendMap F m e
    have h : extendProj m r ≫ (toAffine S k).map e =
      (Chart.toAffine S F).map f ≫ extendProj m q := (extendMap_comp_proj F m e).symm
    exact (hs'' h ⟨s, hs'⟩).symm.trans
      ((hs f ⟨r, e, _, he, h⟩).trans (hy _ f ⟨r, e, _, he, h⟩ r e _ he h))
  · refine Subtype.ext (hT'.isSeparatedFor.ext fun Q f hf ↦ ?_)
    obtain ⟨r, e, b, he, h⟩ := id hf
    refine (hs'' h t).trans (Eq.trans ?_ ((hs f hf).trans (hy _ f hf r e b he h)).symm)
    exact congrArg (pull b (hl f)) (ht e he)

variable (f : W ⟶ W')

/-- A map of presheaves maps fixed sections to fixed sections. -/
def mapHom (m : ℕ) (q : LisseEtale S k) : invariants W m q →ₗ[R] invariants W' m q :=
  LinearMap.restrict (f.app (op (q.extend F m))).hom fun s hs i ↦
    congr($(f.naturality (extendFrobenius F m q i).op) s).symm.trans
      (congrArg (f.app (op (q.extend F m))) (hs i))

theorem pull_mapHom {P : Chart S F} (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
    (h : P.level ≤ m) (s : invariants W m q) :
    pull a h (mapHom f m q s) = f.app (op P) (pull a h s) :=
  congr($(f.naturality (extendHom a 0 h).op) s.1).symm

theorem map_mapHom (e : q ⟶ r) (h : m ≤ n) (s : invariants W n r) :
    map W' e h (mapHom f n r s) = mapHom f m q (map W e h s) :=
  ext_of_pull (by rw [pull_map, pull_mapHom, pull_mapHom, pull_map])

end invariants

open invariants Charts

/-- The fixed sections of a Weil sheaf, as a projective system of sheaves over the base field. -/
@[simps]
def fixedSections (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    WeilSheaf S F R ⥤ ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R) where
  obj W :=
    { obj m := ⟨presheaf W.obj m.unop, isSheaf W.property m.unop⟩
      map {m n} h := ⟨
        { app q := ModuleCat.ofHom (map W.obj (𝟙 q.unop) h.unop.le)
          naturality q r e := ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
            refine (map_map (𝟙 r.unop) e.unop h.unop.le (le_refl _) s).trans
              (Eq.trans ?_ (map_map e.unop (𝟙 q.unop) (le_refl _) h.unop.le s).symm)
            congr 1
            rw [Category.id_comp, Category.comp_id]) }⟩
      map_id m := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ map_id s)))
      map_comp h h' := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ (map_map_id h'.unop.le h.unop.le s).symm))) }
  map f :=
    { app m := ⟨
        { app q := ModuleCat.ofHom (mapHom f.hom m.unop q.unop)
          naturality q r e := ModuleCat.hom_ext (LinearMap.ext fun s ↦
            (map_mapHom f.hom e.unop (le_refl _) s).symm) }⟩
      naturality m n h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦
          (map_mapHom f.hom (𝟙 q.unop) h.unop.le s).symm))) }

end WebsterWilliamson.QuotientStack
