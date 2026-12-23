import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.RightHom
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePart

/-!
# Cones over chains in a coherent nerve

A chain of morphisms carried into a simplicial category together with compatible simplices of maps
from its objects to one object gives a simplex of the slice over that object: on a chain of paths
to the last vertex it takes the simplex of maps of the first vertex, read on the last vertices
before the end.

## Main definitions

* `Canon.coherentNerve.ConeData`
* `Canon.coherentNerve.ConeData.cone`

## Main results

* `Canon.coherentNerve.ConeData.forget_cone`
* `Canon.coherentNerve.ConeData.map_cone`
* `Canon.coherentNerve.ConeData.cone_eq_fibreUnit`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt)

namespace Canon.coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]
  {G : CoherentInclusion C D} {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  {m m' : SimplexCategoryᵒᵖ}

variable (G v) in
/-- A chain and compatible simplices of maps from its objects to the object of a vertex. -/
structure ConeData (m : SimplexCategoryᵒᵖ) where
  /-- The chain. -/
  chain : (nerve D).obj m
  /-- The simplices of maps. -/
  arrow : ∀ i : Fin (m.unop.len + 1), (G.obj (chain.obj i) ⟶[SSet.{0}] point v).obj m
  comp : ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j),
    compAt (G.map (chain.map (homOfLE h)) m) (arrow j) = arrow i

namespace ConeData

/-- The place of a vertex of a cone: a vertex of the chain, or the top for the last one. -/
def coneIndex {k : ℕ} (a : Fin (k + 1 + 1)) : WithTop (Fin (k + 1)) :=
  Fin.lastCases (motive := fun _ ↦ WithTop (Fin (k + 1))) ⊤ (↑·) a

theorem coneIndex_castSucc {k : ℕ} (a : Fin (k + 1)) : coneIndex a.castSucc = (a : WithTop _) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ WithTop (Fin (k + 1))) a

theorem coneIndex_last (k : ℕ) : coneIndex (Fin.last (k + 1)) = ⊤ :=
  Fin.lastCases_last (motive := fun _ ↦ WithTop (Fin (k + 1)))

theorem coneIndex_eq_top_iff {k : ℕ} {a : Fin (k + 1 + 1)} :
    coneIndex a = ⊤ ↔ a = Fin.last _ := by
  induction a using Fin.lastCases with
  | last => simp [coneIndex_last]
  | cast a => simp [coneIndex_castSucc, (Fin.castSucc_lt_last a).ne]

theorem coneIndex_mono {k : ℕ} : Monotone (coneIndex (k := k)) := fun a b h ↦ by
  induction b using Fin.lastCases with
  | last => simp [coneIndex_last]
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last b))
    | cast a =>
      rw [coneIndex_castSucc, coneIndex_castSucc]
      exact WithTop.coe_le_coe.2 (Fin.castSucc_le_castSucc_iff.1 h)

variable (d : ConeData G v m)

/-- The objects of a cone. -/
def coneObj (o : WithTop (Fin (m.unop.len + 1))) : C :=
  match o with
  | ⊤ => point v
  | (i : Fin (m.unop.len + 1)) => G.obj (d.chain.obj i)

/-- The maps of a cone between two places at given times. -/
def coneHom {L : SimplexCategoryᵒᵖ} (t : L.unop ⟶ m.unop)
    {o o' : WithTop (Fin (m.unop.len + 1))} (h : o ≤ o') :
    (d.coneObj o ⟶[SSet.{0}] d.coneObj o').obj L :=
  match o, o', h with
  | ⊤, ⊤, _ => (eId SSet.{0} (point v)).app L PUnit.unit
  | ⊤, (j : Fin (m.unop.len + 1)), h => absurd h (WithTop.not_top_le_coe j)
  | (i : Fin (m.unop.len + 1)), ⊤, _ => (_ ⟶[SSet.{0}] point v).map t.op (d.arrow i)
  | (i : Fin (m.unop.len + 1)), (j : Fin (m.unop.len + 1)), h =>
    G.map (d.chain.map (homOfLE (WithTop.coe_le_coe.1 h))) L

theorem coneHom_self {L : SimplexCategoryᵒᵖ} (t : L.unop ⟶ m.unop)
    (o : WithTop (Fin (m.unop.len + 1))) :
    d.coneHom t (le_refl o) = (eId SSet.{0} (d.coneObj o)).app L PUnit.unit := by
  cases o with
  | top => rfl
  | coe i =>
    show G.map (d.chain.map (homOfLE (le_refl i))) L = _
    rw [show homOfLE (le_refl i) = 𝟙 i from rfl, d.chain.map_id]
    exact G.map_id _ L

theorem map_coneHom {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') (t : L.unop ⟶ m.unop)
    {o o' : WithTop (Fin (m.unop.len + 1))} (h : o ≤ o') :
    (d.coneObj o ⟶[SSet.{0}] d.coneObj o').map g (d.coneHom t h) = d.coneHom (g.unop ≫ t) h := by
  cases o with
  | top =>
    cases o' with
    | top => exact (NatTrans.naturality_apply (eId SSet.{0} (point v)) g PUnit.unit).symm
    | coe j => exact absurd h (WithTop.not_top_le_coe j)
  | coe i =>
    cases o' with
    | top => exact ((G.obj (d.chain.obj i) ⟶[SSet.{0}] point v).map_comp_apply t.op g _).symm
    | coe j => exact G.map_restrict _ g

/-- Maps of a cone compose when the time at the end is that of the maps to the end. -/
theorem coneHom_comp {L : SimplexCategoryᵒᵖ} {t t' t'' : L.unop ⟶ m.unop}
    {o o' o'' : WithTop (Fin (m.unop.len + 1))} (h : o ≤ o') (h' : o' ≤ o'')
    (h₁ : o' ≠ ⊤ → t'' = t') (h₂ : o' = ⊤ → t'' = t) :
    d.coneHom t'' (h.trans h') = compAt (d.coneHom t h) (d.coneHom t' h') := by
  cases o'' with
  | top =>
    cases o' with
    | top =>
      obtain rfl := h₂ rfl
      exact (coherentTriangle.comp_eId_apply _).symm
    | coe j =>
      cases o with
      | top => exact absurd h (WithTop.not_top_le_coe j)
      | coe i =>
        obtain rfl := h₁ WithTop.coe_ne_top
        show (_ ⟶[SSet.{0}] point v).map t''.op (d.arrow i) =
          compAt (G.map _ L) ((_ ⟶[SSet.{0}] point v).map t''.op (d.arrow j))
        rw [← d.comp i j (WithTop.coe_le_coe.1 h)]
        exact (map_compAt t''.op _ _).trans (congrArg (compAt · _) (G.map_restrict _ t''.op))
  | coe l =>
    cases o' with
    | top => exact absurd h' (WithTop.not_top_le_coe l)
    | coe j =>
      cases o with
      | top => exact absurd h (WithTop.not_top_le_coe j)
      | coe i =>
        refine Eq.trans ?_ (G.map_comp _ _ L)
        exact congrArg (G.map · L) ((congrArg d.chain.map (Subsingleton.elim _ _)).trans
          (d.chain.map_comp _ _))

/-- The last vertices before the end on a chain of paths. -/
noncomputable def penultHom {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (z ⟶ w)).obj L) : L.unop ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ penult (p.obj i), fun _ _ hij ↦
    penult_mono (leOfHom (p.map (homOfLE hij)).1)⟩

theorem coneIndex_le {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (P : z ⟶ w) : coneIndex z.as.down ≤ coneIndex w.as.down :=
  coneIndex_mono (ULift.down_le.2 (SimplicialThickening.Path.le (i := z.as) (j := w.as) P))

/-- The simplex of the coherent nerve of a cone. -/
noncomputable def simplex :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1⦌) where
  obj a := ForgetEnrichment.of SSet.{0} (d.coneObj (coneIndex a.as.down))
  map z w :=
    { app := fun L ↦ ↾fun p ↦ d.coneHom (penultHom p) (coneIndex_le (p.obj 0))
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (d.map_coneHom g (penultHom p) (coneIndex_le (p.obj 0))).symm }
  map_id z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    d.coneHom_self _ _)
  map_comp z y w := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine d.coneHom_comp (t := penultHom p.1) (t' := penultHom p.2) (coneIndex_le (p.1.obj 0))
      (coneIndex_le (p.2.obj 0)) ?_ ?_
    · exact fun hy ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        penult_comp (fun e ↦ hy (coneIndex_eq_top_iff.2 e)) (p.1.obj i) (p.2.obj i)))
    · exact fun hy ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        penult_comp_last (coneIndex_eq_top_iff.1 hy) (p.1.obj i) (p.2.obj i))))

/-- A cone as a simplex of the slice over the vertex. -/
noncomputable def cone : (SSet.overVertex v).obj m :=
  ⟨d.simplex, vertex_ext (congrArg d.coneObj (coneIndex_last m.unop.len))⟩

/-- Equal places at equal times carry the same maps. -/
theorem coneHom_heq {L : SimplexCategoryᵒᵖ} {t t' : L.unop ⟶ m.unop}
    {o o' u u' : WithTop (Fin (m.unop.len + 1))} (ho : o = u) (ho' : o' = u') (ht : t = t')
    (h : o ≤ o') (h' : u ≤ u') : d.coneHom t h ≍ d.coneHom t' h' := by
  subst ho ho' ht
  rfl

/-- A cone lies over its chain. -/
theorem forget_cone : (SSet.overVertex.forget v).app m d.cone = G.ofNerve.app m d.chain := by
  refine simplex_hext (fun a ↦ congrArg d.coneObj (coneIndex_castSucc a.as.down))
    fun a b L p ↦ ?_
  have h : a.as.down ≤ b.as.down :=
    ULift.down_le.2 (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0))
  exact d.coneHom_heq (coneIndex_castSucc a.as.down) (coneIndex_castSucc b.as.down) rfl _
    (WithTop.coe_le_coe.2 h)

/-- Cone data restrict along maps of simplices. -/
def restrict (g : m ⟶ m') : ConeData G v m' where
  chain := (nerve D).map g d.chain
  arrow i := (_ ⟶[SSet.{0}] point v).map g (d.arrow (g.unop.toOrderHom i))
  comp i j h := by
    refine Eq.trans ?_
      (congrArg ((_ ⟶[SSet.{0}] point v).map g) (d.comp _ _ (g.unop.toOrderHom.monotone h)))
    refine Eq.trans ?_ (map_compAt g _ _).symm
    exact congrArg (compAt · _) (G.map_restrict _ g).symm

/-- Restricting a cone gives the cone of the restricted data. -/
theorem map_cone (g : m ⟶ m') : (SSet.overVertex v).map g d.cone = (d.restrict g).cone := by
  refine Subtype.ext ?_
  let E := (SSet.overVertex.extendLast g.unop).toOrderHom
  have hidx : ∀ a, coneIndex (E a) = (coneIndex a).map g.unop.toOrderHom := fun a ↦ by
    induction a using Fin.lastCases with
    | last =>
      rw [show E (Fin.last _) = _ from SSet.overVertex.extendLast_last g.unop, coneIndex_last,
        coneIndex_last]
      rfl
    | cast a =>
      rw [show E a.castSucc = _ from SSet.overVertex.extendLast_castSucc g.unop a,
        coneIndex_castSucc, coneIndex_castSucc]
      rfl
  have hobj : ∀ o, d.coneObj (o.map g.unop.toOrderHom) = (d.restrict g).coneObj o := fun o ↦ by
    cases o <;> rfl
  have hhom : ∀ {L : SimplexCategoryᵒᵖ} (s : L.unop ⟶ m'.unop) (t : L.unop ⟶ m.unop)
      {o o' : WithTop (Fin (m'.unop.len + 1))} (h : o ≤ o')
      (h' : o.map g.unop.toOrderHom ≤ o'.map g.unop.toOrderHom),
      (o ≠ ⊤ → t = s ≫ g.unop) →
      d.coneHom t h' ≍ (d.restrict g).coneHom s h := by
    intro L s t o o' h h' ht
    cases o' with
    | top =>
      cases o with
      | top => rfl
      | coe i =>
        rw [ht WithTop.coe_ne_top]
        exact heq_of_eq ((G.obj _ ⟶[SSet.{0}] point v).map_comp_apply g s.op _)
    | coe j =>
      cases o with
      | top => exact absurd h (WithTop.not_top_le_coe j)
      | coe i => exact heq_of_eq (congrArg (G.map · L) (congrArg d.chain.map
          (Subsingleton.elim _ _)))
  refine simplex_hext (fun a ↦ (congrArg d.coneObj (hidx a.as.down)).trans (hobj _))
    fun a b L p ↦ ?_
  let q : (nerve (pt.{0} (E a.as.down) ⟶ pt.{0} (E b.as.down))).obj L :=
    ((SimplicialThickening.functor E.uliftMap).map a b).app L p
  have hle := coneIndex_mono (ULift.down_le.2
    (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0)))
  refine HEq.trans (d.coneHom_heq (hidx a.as.down) (hidx b.as.down) (rfl : penultHom q = _) _
    ((hidx a.as.down).symm.trans_le ((coneIndex_mono (E.monotone (ULift.down_le.2
      (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0))))).trans_eq
        (hidx b.as.down)))) ?_
  exact hhom (penultHom p) _ hle _ fun ha ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ penult_map g.unop (fun e ↦ ha (coneIndex_eq_top_iff.2 e)) (p.obj i)))

variable {w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- A cone over a constant chain is the point of the fibre of the slice of its maps. -/
theorem cone_eq_fibreUnit (f : (point w ⟶[SSet.{0}] point v).obj m)
    (hobj : ∀ i, G.obj (d.chain.obj i) = point w)
    (hmap : ∀ i j (h : i ≤ j) (L : SimplexCategoryᵒᵖ),
      G.map (d.chain.map (homOfLE h)) L ≍ (eId SSet.{0} (point w)).app L PUnit.unit)
    (harr : ∀ i, d.arrow i ≍ f) :
    d.cone = ((fibreUnit v w).app m ⟨f⟩).1 := by
  have hmem : d.cone ∈ (fibre v w).obj m := by
    refine d.forget_cone.trans (simplex_hext (fun a ↦ hobj _) fun a b L p ↦ ?_)
    exact (hmap _ _ _ L).trans (heq_of_eq (map_self_eq_eId w ⟨⟨0⟩⟩ L _).symm)
  refine congrArg Subtype.val (a₁ := (⟨d.cone, hmem⟩ : (fibre v w : SSet.{0}).obj m)) ?_
  refine ((isIso_iff_bijective ((fibreIso v w).hom.app m)).1 inferInstance).1
    (SSet.hom_ext fun L ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
  refine ULift.ext _ _ ?_
  refine Eq.trans ?_ (chainValue_fibreUnit ⟨f⟩ T).symm
  refine eq_of_heq ((castHom_heq _ _ _).trans ?_)
  refine (d.coneHom_heq (coneIndex_castSucc _) (coneIndex_last _) rfl _ le_top).trans ?_
  have ht : penultHom (pathOf T) =
      (SimplexCategory.Hom.mk ⟨T.top, T.top_mono⟩ : L.unop ⟶ m.unop) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
      show penult ((pathOf T).obj k) = T.top k
      refine le_antisymm (penult_le _ fun i hi ↦ ?_) (le_penult _ ?_)
      · rcases hi with hi | ⟨i', hi', e⟩
        · exact absurd hi (Fin.castSucc_lt_last i).ne
        · exact (Fin.castSucc_injective _ e) ▸ T.le_top hi'
      · exact Or.inr ⟨T.top k, T.top_mem k, rfl⟩))
  show (_ ⟶[SSet.{0}] point v).map (penultHom (pathOf T)).op (d.arrow (T.top 0)) ≍ _
  rw [ht]
  have key : ∀ {A : C} (_ : A = point w) (a : (A ⟶[SSet.{0}] point v).obj m), a ≍ f →
      ∀ u : m ⟶ L, (A ⟶[SSet.{0}] point v).map u a ≍ (point w ⟶[SSet.{0}] point v).map u f := by
    rintro A rfl a ha u
    rw [eq_of_heq ha]
  exact key (hobj _) _ (harr _) _

end ConeData

end Canon.coherentNerve
