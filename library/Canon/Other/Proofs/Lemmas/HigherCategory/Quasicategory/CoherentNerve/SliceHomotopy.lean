import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right

/-!
# Moving the arrows into the vertex of a slice

In a coherent nerve let the maps into the object of a vertex `v`, from the objects with some
property, be deformed into subspaces, naturally in precomposition. The slice over `v` is then
deformed by moving the arrows to the last vertex, by the time read off at the last vertex before it
on each path, onto the simplices whose arrows lie in the subspaces: their inclusion is right
anodyne.

## Main definitions

* `Canon.coherentNerve.ArrowHomotopy`: such a deformation of the maps into `v`.
* `Canon.coherentNerve.ArrowHomotopy.landingPart`: the simplices whose arrows lie in the subspaces.

## Main results

* `Canon.coherentNerve.ArrowHomotopy.rightAnodyne_landingPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}

/-- The last vertex before the end on a path. -/
noncomputable def penult {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (P : z ⟶ w) : Fin (k + 1) := by
  classical exact (Finset.univ.filter fun i ↦ (⟨i.castSucc⟩ : ULift _) ∈ P.I).sup id

theorem le_penult {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (P : z ⟶ w) {i : Fin (k + 1)} (hi : (⟨i.castSucc⟩ : ULift _) ∈ P.I) : i ≤ penult P := by
  classical exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

theorem penult_le {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (P : z ⟶ w) {j : Fin (k + 1)}
    (h : ∀ i : Fin (k + 1), (⟨i.castSucc⟩ : ULift _) ∈ P.I → i ≤ j) : penult P ≤ j := by
  classical exact Finset.sup_le fun i hi ↦ h i (Finset.mem_filter.1 hi).2

theorem penult_mem {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (hz : z.as.down ≠ Fin.last _) (P : z ⟶ w) :
    (⟨(penult P).castSucc⟩ : ULift _) ∈ P.I := by
  classical
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hz
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun i ↦ (⟨i.castSucc⟩ : ULift _) ∈ P.I)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hi]; exact P.left⟩⟩ id
  rw [show penult P = j from hj']
  exact (Finset.mem_filter.1 hj).2

theorem penult_mono {k : ℕ} {z w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    {P Q : z ⟶ w} (h : P.I ⊆ Q.I) : penult P ≤ penult Q :=
  penult_le P fun _ hi ↦ le_penult Q (h hi)

/-- Before the end only the second of two paths counts. -/
theorem penult_comp {k : ℕ} {z y w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (hy : y.as.down ≠ Fin.last _) (P : z ⟶ y) (Q : y ⟶ w) : penult (P ≫ Q) = penult Q := by
  refine le_antisymm (penult_le _ fun i hi ↦ ?_)
    (penult_le Q fun i hi ↦ le_penult (P ≫ Q) (Or.inr hi))
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hy
  rcases hi with hi | hi
  · refine le_trans ?_ (le_penult Q (i := j) (by rw [hj]; exact Q.left))
    have h : i.castSucc ≤ y.as.down := P.le_right _ hi
    rwa [← hj, Fin.castSucc_le_castSucc_iff] at h
  · exact le_penult Q hi

/-- A path which only stays at the end changes nothing. -/
theorem penult_comp_last {k : ℕ} {z y w : SimplicialThickening (ULift.{0} (Fin (k + 1 + 1)))}
    (hy : y.as.down = Fin.last _) (P : z ⟶ y) (Q : y ⟶ w) : penult (P ≫ Q) = penult P := by
  refine le_antisymm (penult_le _ fun i hi ↦ ?_) (penult_le _ fun i hi ↦ le_penult _ (Or.inl hi))
  rcases hi with hi | hi
  · exact le_penult P hi
  · have h : y.as.down ≤ i.castSucc := Q.left_le _ hi
    exact absurd (lt_of_lt_of_le (Fin.castSucc_lt_last i) (hy.ge.trans h)) (lt_irrefl _)

/-- The last vertex before the end on the image of a path. -/
theorem penult_map {a b : SimplexCategory} (g : a ⟶ b)
    {z w : SimplicialThickening (ULift.{0} (Fin (a.len + 1 + 1)))} (hz : z.as.down ≠ Fin.last _)
    (P : z ⟶ w) :
    penult ((SimplicialThickening.functorMap
        (SSet.overVertex.extendLast g).toOrderHom.uliftMap z w).obj P) =
      g.toOrderHom (penult P) := by
  refine le_antisymm (penult_le _ fun i hi ↦ ?_) (le_penult _
    ⟨⟨(penult P).castSucc⟩, penult_mem hz P,
      ULift.ext _ _ (SSet.overVertex.extendLast_castSucc g _)⟩)
  obtain ⟨⟨k⟩, hk, hki⟩ := hi
  have hki' : (SSet.overVertex.extendLast g).toOrderHom k = i.castSucc := congrArg ULift.down hki
  induction k using Fin.lastCases with
  | last =>
    rw [SSet.overVertex.extendLast_last] at hki'
    exact absurd hki'.symm (Fin.castSucc_lt_last i).ne
  | cast k =>
    rw [SSet.overVertex.extendLast_castSucc, Fin.castSucc_inj] at hki'
    exact hki' ▸ g.toOrderHom.monotone (le_penult P hk)

/-- The time at a simplex of paths: that of the last vertex before the end. -/
noncomputable def pathTime {a : SimplexCategory} (θ : a ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (a.len + 1 + 1)))} {L : SimplexCategoryᵒᵖ}
    (p : (nerve (z ⟶ w)).obj L) : (Δ[1] : SSet.{0}).obj L :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ θ.toOrderHom (penult (p.obj i)), fun _ _ hij ↦
      θ.toOrderHom.monotone (penult_mono (leOfHom (p.map (homOfLE hij)).1))⟩)

theorem pathTime_congr {a b : SimplexCategory} {θ : a ⟶ ⦋1⦌} {θ' : b ⟶ ⦋1⦌}
    {z w : SimplicialThickening (ULift.{0} (Fin (a.len + 1 + 1)))}
    {z' w' : SimplicialThickening (ULift.{0} (Fin (b.len + 1 + 1)))} {L : SimplexCategoryᵒᵖ}
    {p : (nerve (z ⟶ w)).obj L} {q : (nerve (z' ⟶ w')).obj L}
    (h : ∀ i, θ.toOrderHom (penult (p.obj i)) = θ'.toOrderHom (penult (q.obj i))) :
    pathTime θ p = pathTime θ' q :=
  congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

theorem pathTime_const {a : SimplexCategory} (e : Fin 2) {θ : a ⟶ ⦋1⦌}
    (hθ : ∀ i, θ.toOrderHom i = e) {z w : SimplicialThickening (ULift.{0} (Fin (a.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (z ⟶ w)).obj L) :
    pathTime θ p = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ e) :=
  congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ hθ _)))

variable (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) (Q : C → Prop)

/-- A deformation of the maps into the object of `v` into subspaces, natural in precomposition
with the maps between objects with the property `Q`. -/
structure ArrowHomotopy where
  /-- The subspaces. -/
  good : ∀ B : C, (B ⟶[SSet.{0}] point v).Subcomplex
  /-- The deformation. -/
  homotopy : ∀ B : C, (B ⟶[SSet.{0}] point v) ⊗ Δ[1] ⟶ (B ⟶[SSet.{0}] point v)
  ι₀_homotopy : ∀ B, Q B → ∀ (L : SimplexCategoryᵒᵖ) (g : (B ⟶[SSet.{0}] point v).obj L),
    (homotopy B).app L (g, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)) = g
  ι₁_homotopy : ∀ B, Q B → ∀ (L : SimplexCategoryᵒᵖ) (g : (B ⟶[SSet.{0}] point v).obj L),
    (homotopy B).app L (g, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 1)) ∈
      (good B).obj L
  homotopy_mem : ∀ B, Q B → ∀ (L : SimplexCategoryᵒᵖ) (g : (B ⟶[SSet.{0}] point v).obj L)
    (t : (Δ[1] : SSet.{0}).obj L), g ∈ (good B).obj L →
      (homotopy B).app L (g, t) ∈ (good B).obj L
  homotopy_comp : ∀ A B, Q A → Q B → ∀ (L : SimplexCategoryᵒᵖ) (f : (A ⟶[SSet.{0}] B).obj L)
    (g : (B ⟶[SSet.{0}] point v).obj L) (t : (Δ[1] : SSet.{0}).obj L),
      (homotopy A).app L (compAt f g, t) = compAt f ((homotopy B).app L (g, t))

namespace ArrowHomotopy

variable {v Q} (R : ArrowHomotopy v Q) {B B' : C} {L L' : SimplexCategoryᵒᵖ}

/-- The deformation of the maps into an object equal to that of the vertex. -/
def moveAt (e : point v = B') :
    (B ⟶[SSet.{0}] B') ⊗ Δ[1] ⟶ (B ⟶[SSet.{0}] B') :=
  e ▸ R.homotopy B

/-- The subspace of the maps into an object equal to that of the vertex. -/
def goodAt (e : point v = B') : (B ⟶[SSet.{0}] B').Subcomplex :=
  e ▸ R.good B

theorem moveAt_ι₀ (e : point v = B') (hB : Q B) (g : (B ⟶[SSet.{0}] B').obj L) :
    (R.moveAt e).app L (g, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)) =
      g := by
  subst e
  exact R.ι₀_homotopy B hB L g

theorem moveAt_ι₁ (e : point v = B') (hB : Q B) (g : (B ⟶[SSet.{0}] B').obj L) :
    (R.moveAt e).app L (g, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 1)) ∈
      (R.goodAt e).obj L := by
  subst e
  exact R.ι₁_homotopy B hB L g

theorem moveAt_mem (e : point v = B') (hB : Q B) (g : (B ⟶[SSet.{0}] B').obj L)
    (t : (Δ[1] : SSet.{0}).obj L) (hg : g ∈ (R.goodAt e).obj L) :
    (R.moveAt e).app L (g, t) ∈ (R.goodAt e).obj L := by
  subst e
  exact R.homotopy_mem B hB L g t hg

theorem moveAt_comp {A : C} (e : point v = B') (hA : Q A) (hB : Q B)
    (f : (A ⟶[SSet.{0}] B).obj L) (g : (B ⟶[SSet.{0}] B').obj L)
    (t : (Δ[1] : SSet.{0}).obj L) :
    (R.moveAt e).app L (compAt f g, t) = compAt f ((R.moveAt e).app L (g, t)) := by
  subst e
  exact R.homotopy_comp A B hA hB L f g t

theorem moveAt_map (e : point v = B') (u : L ⟶ L') (g : (B ⟶[SSet.{0}] B').obj L)
    (t : (Δ[1] : SSet.{0}).obj L) :
    (R.moveAt e).app L' ((B ⟶[SSet.{0}] B').map u g, (Δ[1] : SSet.{0}).map u t) =
      (B ⟶[SSet.{0}] B').map u ((R.moveAt e).app L (g, t)) :=
  NatTrans.naturality_apply (R.moveAt e) u
    ((g, t) : (((B ⟶[SSet.{0}] B') ⊗ Δ[1] : SSet.{0})).obj L)

theorem moveAt_congr {B₁ B₂ B₁' B₂' : C} (e : point v = B₁') (e' : point v = B₂') (h : B₁ = B₂)
    {g : (B₁ ⟶[SSet.{0}] B₁').obj L} {g' : (B₂ ⟶[SSet.{0}] B₂').obj L} (hg : HEq g g')
    {t t' : (Δ[1] : SSet.{0}).obj L} (ht : t = t') :
    HEq ((R.moveAt e).app L (g, t)) ((R.moveAt e').app L (g', t')) := by
  subst h ht e e'
  obtain rfl := eq_of_heq hg
  rfl

/-- The objects of a simplex of the slice before the last one have the property. -/
def InPart (Q : C → Prop) (x : (SSet.overVertex v).obj m) : Prop :=
  ∀ z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
    z.as.down ≠ Fin.last _ → Q (objAt x.1 z)

open scoped Classical in
/-- The maps of a simplex of the slice with the arrows to the last vertex moved. -/
noncomputable def movedMap (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (p : (nerve (z ⟶ w)).obj L) : (objAt x.1 z ⟶[SSet.{0}] objAt x.1 w).obj L :=
  if h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _ then
    (R.moveAt (point_eq x w h.1)).app L ((x.1.map z w).app L p, pathTime θ p)
  else (x.1.map z w).app L p

theorem movedMap_of_arrow (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (hw : w.as.down = Fin.last _) (hz : z.as.down ≠ Fin.last _) (p : (nerve (z ⟶ w)).obj L) :
    R.movedMap x θ p =
      (R.moveAt (point_eq x w hw)).app L ((x.1.map z w).app L p, pathTime θ p) :=
  dif_pos ⟨hw, hz⟩

theorem movedMap_of_not (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (h : ¬(w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _)) (p : (nerve (z ⟶ w)).obj L) :
    R.movedMap x θ p = (x.1.map z w).app L p :=
  dif_neg h

theorem movedMap_map (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))} (u : L ⟶ L')
    (p : (nerve (z ⟶ w)).obj L) :
    R.movedMap x θ ((nerve (z ⟶ w)).map u p) =
      (objAt x.1 z ⟶[SSet.{0}] objAt x.1 w).map u (R.movedMap x θ p) := by
  have hnat : (x.1.map z w).app L' ((nerve (z ⟶ w)).map u p) =
      (objAt x.1 z ⟶[SSet.{0}] objAt x.1 w).map u ((x.1.map z w).app L p) :=
    NatTrans.naturality_apply (x.1.map z w) u p
  by_cases h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _
  · refine (R.movedMap_of_arrow x θ h.1 h.2 _).trans (Eq.trans ?_ (congrArg
      (fun q ↦ (objAt x.1 z ⟶[SSet.{0}] objAt x.1 w).map u q)
      (R.movedMap_of_arrow x θ h.1 h.2 p).symm))
    exact (congrArg₂ (fun g t ↦ (R.moveAt (point_eq x w h.1)).app L' (g, t)) hnat rfl).trans
      (R.moveAt_map (point_eq x w h.1) u _ (pathTime θ p))
  · exact (R.movedMap_of_not x θ h _).trans (hnat.trans (congrArg
      (fun q ↦ (objAt x.1 z ⟶[SSet.{0}] objAt x.1 w).map u q)
      (R.movedMap_of_not x θ h p).symm))

/-- The simplex with moved arrows. -/
noncomputable def moved (x : (SSet.overVertex v).obj m) (hx : InPart Q x) (θ : m.unop ⟶ ⦋1⦌) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1⦌) where
  obj z := x.1.obj z
  map z w :=
    { app := fun L ↦ ↾fun p ↦ R.movedMap x θ p
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ R.movedMap_map x θ u p }
  map_id z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
    refine (dif_neg (fun h ↦ h.2 h.1) : R.movedMap x θ (z := z) (w := z) _ = _).trans ?_
    exact congr_arg (fun F ↦ F.app L u) (x.1.map_id z))
  map_comp z y w := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    change R.movedMap x θ (p.1.prod' p.2 ⋙ SimplicialThickening.compFunctor z y w) =
      compAt (R.movedMap x θ p.1) (R.movedMap x θ p.2)
    have hcomp : (x.1.map z w).app L (p.1.prod' p.2 ⋙ SimplicialThickening.compFunctor z y w) =
        compAt ((x.1.map z y).app L p.1) ((x.1.map y w).app L p.2) :=
      congr_arg (fun F ↦ F.app L p) (x.1.map_comp z y w)
    have hyw : y.as ≤ w.as := SimplicialThickening.Path.le (p.2.obj 0)
    have hzy : z.as ≤ y.as := SimplicialThickening.Path.le (p.1.obj 0)
    by_cases h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _
    · refine (R.movedMap_of_arrow x θ h.1 h.2 _).trans ?_
      refine (congrArg (fun g ↦ (R.moveAt (point_eq x w h.1)).app L (g, _)) hcomp).trans ?_
      by_cases hy : y.as.down = Fin.last _
      · obtain rfl : y = w := congrArg SimplicialThickening.mk (ULift.ext _ _ (hy.trans h.1.symm))
        refine Eq.trans ?_ (congrArg₂ compAt (R.movedMap_of_arrow x θ hy h.2 p.1).symm
          ((R.movedMap_of_not x θ (fun h' ↦ h'.2 h'.1) p.2).trans
            (map_self_eq_eId x.1 y L p.2)).symm)
        refine Eq.trans ?_ (coherentTriangle.comp_eId_apply _).symm
        exact congrArg₂ (fun g t ↦ (R.moveAt (point_eq x y h.1)).app L (g, t))
          ((congrArg (compAt _) (map_self_eq_eId x.1 y L p.2)).trans
            (coherentTriangle.comp_eId_apply _))
          (pathTime_congr fun i ↦ congrArg θ.toOrderHom
            (penult_comp_last hy (p.1.obj i) (p.2.obj i)))
      · refine Eq.trans ?_ (congrArg₂ compAt (R.movedMap_of_not x θ (fun h' ↦ hy h'.1) p.1).symm
          (R.movedMap_of_arrow x θ h.1 hy p.2).symm)
        refine (congrArg (fun t ↦ (R.moveAt (point_eq x w h.1)).app L (_, t))
          (pathTime_congr (q := p.2) fun i ↦ congrArg θ.toOrderHom
            (penult_comp hy (p.1.obj i) (p.2.obj i)))).trans ?_
        exact R.moveAt_comp _ (hx z h.2) (hx y hy) _ _ _
    · refine (R.movedMap_of_not x θ h _).trans (hcomp.trans (congrArg₂ compAt
        (R.movedMap_of_not x θ (fun h' ↦ h ⟨le_antisymm (Fin.le_last _) (h'.1.ge.trans hyw),
          h'.2⟩) p.1).symm
        (R.movedMap_of_not x θ (fun h' ↦ h ⟨h'.1, fun hz ↦
          h'.2 (le_antisymm (Fin.le_last _) (hz.ge.trans hzy))⟩) p.2).symm)))

theorem moved_congr (x : (SSet.overVertex v).obj m) (hx : InPart Q x) (θ : m.unop ⟶ ⦋1⦌)
    (y : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1⦌))
    (hobj : ∀ z, x.1.obj z = y.obj z)
    (hmap : ∀ z w L (p : (nerve (z ⟶ w)).obj L),
      HEq (R.movedMap x θ p) ((y.map z w).app L p)) :
    R.moved x hx θ = y := by
  have hobj' : x.1.obj = y.obj := funext hobj
  obtain ⟨yobj, ymap, _, _⟩ := y
  simp only at hobj' hmap
  subst hobj'
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun z w ↦ (Category.comp_id _).trans ?_
  exact NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    eq_of_heq (hmap z w L p))

/-- Moving keeps the vertex of the slice. -/
theorem moved_last (x : (SSet.overVertex v).obj m) (hx : InPart Q x) (θ : m.unop ⟶ ⦋1⦌) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op (R.moved x hx θ) = v := by
  refine Eq.trans ?_ x.2
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun a b ↦ (Category.comp_id _).trans ?_
  exact NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    dif_neg fun h ↦ h.2 rfl)

/-- Moving commutes with restriction. -/
theorem map_moved (g : m ⟶ m') (x : (SSet.overVertex v).obj m) (hx : InPart Q x)
    (θ : m.unop ⟶ ⦋1⦌) (hx' : InPart Q ((SSet.overVertex v).map g x)) :
    R.moved ((SSet.overVertex v).map g x) hx' (g.unop ≫ θ) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SSet.overVertex.extendLast g.unop).op (R.moved x hx θ) := by
  refine R.moved_congr _ _ _ _ (fun _ ↦ rfl) fun z w L p ↦ heq_of_eq ?_
  let F := (SimplicialThickening.functor
    (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap)
  change R.movedMap ((SSet.overVertex v).map g x) (g.unop ≫ θ) p =
    R.movedMap x θ ((F.map z w).app L p)
  by_cases h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _
  · have h' : (F.obj w).as.down = Fin.last _ ∧ (F.obj z).as.down ≠ Fin.last _ :=
      ⟨(congrArg (SSet.overVertex.extendLast g.unop).toOrderHom h.1).trans
        (SSet.overVertex.extendLast_last _), extendLast_ne_last g.unop h.2⟩
    refine (R.movedMap_of_arrow ((SSet.overVertex v).map g x) _ h.1 h.2 p).trans
      (Eq.trans ?_ (R.movedMap_of_arrow x θ h'.1 h'.2 _).symm)
    refine eq_of_heq (R.moveAt_congr _ _ rfl (heq_of_eq rfl) (pathTime_congr fun i ↦ ?_))
    exact congrArg θ.toOrderHom (penult_map g.unop h.2 (p.obj i)).symm
  · refine (R.movedMap_of_not ((SSet.overVertex v).map g x) _ h p).trans (Eq.trans rfl
      (R.movedMap_of_not x θ (fun h' ↦ h ⟨?_, fun hz ↦ h'.2 ?_⟩) _).symm)
    · by_contra hw
      exact extendLast_ne_last g.unop hw h'.1
    · exact (congrArg (SSet.overVertex.extendLast g.unop).toOrderHom hz).trans
        (SSet.overVertex.extendLast_last _)

/-- The simplices all whose arrows lie in the subspaces. -/
noncomputable def landingPart : (SSet.overVertex v).Subcomplex where
  obj _ := {x | ∀ z w, ∀ hw : w.as.down = Fin.last _, z.as.down ≠ Fin.last _ → ∀ L p,
    (x.1.map z w).app L p ∈ (R.goodAt (point_eq x w hw)).obj L}
  map g x hx z w hw hz L p := by
    have key : ∀ (B' : C) (e e' : point v = B') (q : (objAt ((SSet.overVertex v).map g x).1 z
        ⟶[SSet.{0}] B').obj L), q ∈ (R.goodAt e).obj L → q ∈ (R.goodAt e').obj L :=
      fun _ _ _ _ h ↦ h
    exact key _ _ _ _ (hx _ _ ((congrArg (SSet.overVertex.extendLast g.unop).toOrderHom hw).trans
      (SSet.overVertex.extendLast_last _)) (extendLast_ne_last g.unop hz) L _)

/-- A part of the slice deforms onto its simplices with arrows in the subspaces when moving
keeps it. -/
theorem rightAnodyne_landingPart (W : (SSet.overVertex v).Subcomplex)
    (hW : ∀ m, ∀ x ∈ W.obj m, InPart Q x)
    (hstable : ∀ m x (hx : x ∈ W.obj m) (θ : m.unop ⟶ ⦋1⦌),
      (⟨R.moved x (hW m x hx) θ, R.moved_last x _ θ⟩ : (SSet.overVertex v).obj m) ∈ W.obj m) :
    SSet.rightAnodyne (R.landingPart.preimage W.ι).ι := by
  let H : (W : SSet.{u}) ⊗ Δ[1] ⟶ (W : SSet.{u}) :=
    { app := fun m ↦ ↾fun e ↦
        ⟨⟨R.moved e.1.1 (hW m _ e.1.2) (SSet.stdSimplex.objEquiv e.2), R.moved_last _ _ _⟩,
          hstable m _ e.1.2 _⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun e ↦ Subtype.ext (Subtype.ext
        (R.map_moved g e.1.1 (hW m _ e.1.2) (SSet.stdSimplex.objEquiv e.2)
          (hW m' _ (W.map g e.1.2)))) }
  refine SSet.rightAnodyne_of_deformation _ H ?_ ?_
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Subtype.ext ?_)
    refine R.moved_congr x.1 (hW m _ x.2) _ x.1.1 (fun _ ↦ rfl) fun z w L p ↦ heq_of_eq ?_
    by_cases h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _
    · refine (R.movedMap_of_arrow x.1 _ h.1 h.2 p).trans ?_
      rw [pathTime_const 0 fun i ↦ ?_]
      · exact R.moveAt_ι₀ _ (hW m _ x.2 z h.2) _
      · rfl
    · exact R.movedMap_of_not x.1 _ h p
  rintro m ⟨x, e⟩ hxe z w hw hz L p
  change R.movedMap x.1 (SSet.stdSimplex.objEquiv e) p ∈ _
  rw [R.movedMap_of_arrow _ _ hw hz]
  rcases hxe with ⟨-, he⟩ | ⟨hx, -⟩
  · have hθ : ∀ i, (SSet.stdSimplex.objEquiv e).toOrderHom i = 1 := fun i ↦ by
      by_contra hne
      refine he (Set.eq_univ_of_forall fun j ↦ ?_)
      fin_cases j
      · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
      · exact Or.inr rfl
    rw [pathTime_const 1 hθ]
    exact R.moveAt_ι₁ _ (hW m _ x.2 z hz) _
  · exact R.moveAt_mem _ (hW m _ x.2 z hz) _ _ (hx z w hw hz L p)

end ArrowHomotopy

end Canon.coherentNerve
