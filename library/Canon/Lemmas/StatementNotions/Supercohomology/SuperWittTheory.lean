import Canon.Lemmas.StatementNotions.Supercohomology.ReducedClass
import Canon.Lemmas.StatementNotions.Supercohomology.WittSurjective
import Mathlib.Algebra.Exact.Basic

/-!
# Supercohomology modulo the point and reduced classes with coefficients in `sW`

The spectrum `sW` of fermionic topological orders up to Morita equivalence extends supercohomology
to degree `-4`, where its homotopy group is the fermionic Witt group.  A reduced class of a
superspace `X` with these coefficients is a pair `(α, β)` of an anomaly `α` on the point and a
trivialisation `β` of its pullback to `X`.  The reduced classes form an exact sequence with the
classes of the point, those of `X` and the anomalies.

Let `(G, ε)` be a finite supergroup.  The reduced classes of `BG` without an anomaly are the classes
of `BG` modulo those of the point.  As `BG` is connected and every element of the fermionic Witt
group comes from a class of the point (`exists_isSuperization_of`), they are the supercohomology
classes modulo the point.

## Main definitions

* `StatementNotions.SuperWittTheory`: a superspace with the properties of that of degree four of `sW`.

## Main results

* `StatementNotions.SuperWittTheory.exists_addEquiv_ker_anomaly`: supercohomology modulo the point
  consists of the reduced classes without an anomaly.
* `StatementNotions.SuperWittTheory.exists_natural_addEquiv_ker_anomaly`: this identification is
  natural in the finite supergroup.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat TensorCat
open AdditionalLemmas (borel)

namespace StatementNotions

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory

/-- The component of the value of an equivariant map from `X` to `Y` at a vertex.  Such a map is
defined on the product of `X` with the universal space. -/
def valueComponent {X Y : Superspace.{0}} [SSet.KanComplex Y.X]
    (f : (Superspace.mapSpace X Y) _⦋0⦌) (p : (borel X) _⦋0⦌) : SSet.π₀ Y.X :=
  SSet.π₀.mk (f.1.app (op ⦋0⦌) (𝟙 _) p)

/-- A superspace with the properties of that of degree four of the spectrum `sW` of fermionic
topological orders up to Morita equivalence: its components are the elements of the fermionic Witt
group, the component of the unit is the space of supercohomology, and bosonic topological orders are
classes of the point.  The classes of a superspace `X` are the homotopy classes of equivariant maps
from `X` to it.

That a superspace has these properties is `nonempty_superWittTheory`.  That the source's `sW` has
them is cited (johnson-freyd-classification-topological-orders, Remark V.2, p. 26). -/
structure SuperWittTheory where
  /-- The superspace. -/
  space : Superspace.{0}
  [kan : SSet.KanComplex space.X]
  /-- The components are the elements of the fermionic Witt group. -/
  witt : SSet.π₀ space.X ≃ SuperWittGroup.{0, 0} ℂ
  /-- The inclusion of the space of supercohomology. -/
  incl : supercohomologySpace ⟶ space
  incl_injective (n : SimplexCategoryᵒᵖ) : Function.Injective (incl.hom.app n)
  /-- The space of supercohomology is the component of the unit. -/
  mem_range_iff {n : SimplexCategoryᵒᵖ} (x : space.X.obj n) : x ∈ Set.range (incl.hom.app n) ↔
    ∀ θ : n ⟶ op ⦋0⦌, witt (SSet.π₀.mk (space.X.map θ x)) = 1
  /-- The classes of a superspace form a group. -/
  [group (X : Superspace.{0}) : AddCommGroup (SSet.π₀ (Superspace.mapSpace X space))]
  pullback_add {X Y : Superspace.{0}} (f : X ⟶ Y) (a b : SSet.π₀ (Superspace.mapSpace Y space)) :
    SSet.mapπ₀ (Superspace.mapSpacePre f space) (a + b) =
      SSet.mapπ₀ (Superspace.mapSpacePre f space) a + SSet.mapπ₀ (Superspace.mapSpacePre f space) b
  /-- The sum of supercohomology classes is their sum as classes of `sW`. -/
  incl_add {X : Superspace.{0}} (a b : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :
    SSet.mapπ₀ (Superspace.mapSpacePost X incl) (a + b) =
      SSet.mapπ₀ (Superspace.mapSpacePost X incl) a + SSet.mapπ₀ (Superspace.mapSpacePost X incl) b
  /-- The sum of classes is that of the fermionic Witt group on components. -/
  witt_add {X : Superspace.{0}} {f g h : (Superspace.mapSpace X space) _⦋0⦌} (p : (borel X) _⦋0⦌) :
    SSet.π₀.mk f + SSet.π₀.mk g = SSet.π₀.mk h →
      witt (valueComponent f p) * witt (valueComponent g p) = witt (valueComponent h p)
  /-- A non-degenerate braided fusion category `C` gives a class of the point, in the component of
  `C ⊠ sVect`. -/
  exists_point (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ) :
    IsSuperization ℂ C.Obj P.emb →
      ∃ f : (Superspace.mapSpace (classifyingSuperspace .point) space) _⦋0⦌,
        ∀ p, witt (valueComponent f p) = PresentedGroup.of P

/-- The vertices of a simplex lie in one component. -/
theorem mk_map_eq {Y : SSet.{0}} {n : SimplexCategoryᵒᵖ} (x : Y.obj n) (θ θ' : n ⟶ op ⦋0⦌) :
    SSet.π₀.mk (Y.map θ x) = SSet.π₀.mk (Y.map θ' x) := by
  wlog h : θ.unop.toOrderHom 0 ≤ θ'.unop.toOrderHom 0 generalizing θ θ'
  · exact (this θ' θ (le_of_not_ge h)).symm
  let f : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe _ _ h
  have h1 : θ = f.op ≫ (SimplexCategory.δ 1).op := Quiver.Hom.unop_inj (by
    ext i
    fin_cases i
    rfl)
  have h0 : θ' = f.op ≫ (SimplexCategory.δ 0).op := Quiver.Hom.unop_inj (by
    ext i
    fin_cases i
    rfl)
  rw [h0, h1, Functor.map_comp_apply, Functor.map_comp_apply]
  exact SSet.π₀.sound (SSet.Edge.mk' (Y.map f.op x))

/-- The space `BG` has one vertex, also after the product with the universal space. -/
theorem vertex_eq (S : FiniteSupergroup.{0}) (p q : (borel (classifyingSuperspace S)) _⦋0⦌) :
    p = q := by
  have h {C : Type} [Group C] (x y : ComposableArrows (SingleObj C) 0) : x = y := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    obtain rfl : f = 𝟙 i := Subsingleton.elim f _
    simp
  exact Prod.ext (funext fun i => h _ _) (h _ _)

/-- The vertex of the product of `BG` with the universal space. -/
noncomputable def baseVertex (S : FiniteSupergroup.{0}) : (borel (classifyingSuperspace S)) _⦋0⦌ :=
  (fun _ => oneApp BZTwo.X _, (Functor.const _).obj (SingleObj.star _))

namespace SuperWittTheory

variable (T : SuperWittTheory)

instance : SSet.KanComplex T.space.X := T.kan

instance (X : Superspace.{0}) : AddCommGroup (SSet.π₀ (Superspace.mapSpace X T.space)) := T.group X

theorem map_mem_range_iff {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : T.space.X.obj m) :
    T.space.X.map θ x ∈ Set.range (T.incl.hom.app n) ↔ x ∈ Set.range (T.incl.hom.app m) := by
  have h (φ : n ⟶ op ⦋0⦌) : T.space.X.map φ (T.space.X.map θ x) = T.space.X.map (θ ≫ φ) x :=
    (Functor.map_comp_apply _ _ _ _).symm
  rw [T.mem_range_iff, T.mem_range_iff]
  refine ⟨fun H φ => ?_, fun H φ => (h φ).symm ▸ H _⟩
  have := H (SimplexCategory.const ⦋0⦌ n.unop 0).op
  rwa [h, mk_map_eq x _ φ] at this

/-- The inclusion of supercohomology, on spaces of equivariant maps. -/
noncomputable abbrev post (X : Superspace.{0}) :
    Superspace.mapSpace X supercohomologySpace ⟶ Superspace.mapSpace X T.space :=
  Superspace.mapSpacePost X T.incl

variable {T}

theorem post_injective {X : Superspace.{0}} (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((T.post X).app n) := fun f g h =>
  Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => by
    ext p
    exact T.incl_injective c (congrArg (fun f => f.1.app c b p) h)))

/-- A map whose values lie in the component of the unit is one to the space of supercohomology. -/
theorem exists_post_eq {X : Superspace.{0}} {n : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X T.space).obj n)
    (hf : ∀ c (b : n ⟶ c) p, f.1.app c b p ∈ Set.range (T.incl.hom.app c)) :
    ∃ g, (T.post X).app n g = f := by
  choose g hg using hf
  have hi {c : SimplexCategoryᵒᵖ} := T.incl_injective c
  refine ⟨⟨{ app := fun c b => ↾(g c b), naturality := fun {c d} θ b => ?_ },
    fun c b z p => ?_⟩, ?_⟩
  · ext p
    apply hi
    refine (hg _ _ _).trans ?_
    refine (congrArg (fun m => m p) (f.1.naturality θ b)).trans ?_
    refine (congrArg (T.space.X.map θ) (hg c b p).symm).trans ?_
    exact (NatTrans.naturality_apply T.incl.hom θ _).symm
  · apply hi
    refine (hg _ _ _).trans ((f.2 c b z p).trans ?_)
    refine (congrArg (smulApp BZTwo.X T.space.X z) (hg c b p).symm).trans ?_
    exact (congrArg (fun f => f.app c (z, g c b p))
      (IsModHom.smul_hom (A := BZTwo.{0}.X) (f := T.incl.hom))).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact hg c b p

variable {S : FiniteSupergroup.{0}}

/-- All values of an equivariant map from `BG` lie in one component. -/
theorem app_mem_range_iff {n : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace (classifyingSuperspace S) T.space).obj n) {c d : SimplexCategoryᵒᵖ}
    (b : n ⟶ c) (p : (borel (classifyingSuperspace S)).obj c)
    (b' : n ⟶ d) (q : (borel (classifyingSuperspace S)).obj d) :
    f.1.app c b p ∈ Set.range (T.incl.hom.app c) ↔
      f.1.app d b' q ∈ Set.range (T.incl.hom.app d) := by
  let P := borel (classifyingSuperspace S)
  have hf {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (b : n ⟶ c) (p : P.obj c) :
      f.1.app d (b ≫ θ) (P.map θ p) = T.space.X.map θ (f.1.app c b p) :=
    congrArg (fun m => m p) (f.1.naturality θ b)
  have key (r : P.obj n) {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (p : P.obj c) :
      f.1.app c b p ∈ Set.range (T.incl.hom.app c) ↔
        f.1.app n (𝟙 n) r ∈ Set.range (T.incl.hom.app n) := by
    let θ : c ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ c.unop 0).op
    rw [← T.map_mem_range_iff θ, ← T.map_mem_range_iff (b ≫ θ), ← hf, ← hf, Category.id_comp,
      vertex_eq S (P.map θ p) (P.map (b ≫ θ) r)]
  let r : P.obj n := P.map (n.unop.const ⦋0⦌ 0).op (baseVertex S)
  exact (key r b p).trans (key r b' q).symm

/-- If one of two homotopic maps from `BG` is a supercohomology class, so is the other. -/
theorem exists_post_eq_of_edge {f g : (Superspace.mapSpace (classifyingSuperspace S) T.space) _⦋0⦌}
    (e : SSet.Edge f g) :
    (∀ x, (T.post _).app _ x = f → ∃ y, (T.post _).app _ y = g ∧ SSet.π₀.mk x = SSet.π₀.mk y) ∧
      ∀ y, (T.post _).app _ y = g → ∃ x, (T.post _).app _ x = f ∧ SSet.π₀.mk y = SSet.π₀.mk x := by
  have key (i : Fin 2)
      (x : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌)
      (h : (T.post _).app _ x = (Superspace.mapSpace _ T.space).δ i e.edge) :
      ∃ E, (T.post _).app _ E = e.edge ∧
        x = (Superspace.mapSpace _ supercohomologySpace).δ i E := by
    have hq : e.edge.1.app (op ⦋0⦌) ((SimplexCategory.δ i).op ≫ 𝟙 _) (baseVertex S) ∈
        Set.range (T.incl.hom.app (op ⦋0⦌)) :=
      ⟨x.1.app _ (𝟙 _) (baseVertex S), congrArg (fun f => f.1.app (op ⦋0⦌) (𝟙 _) (baseVertex S)) h⟩
    obtain ⟨E, hE⟩ := T.exists_post_eq e.edge fun c b p =>
      (app_mem_range_iff e.edge b p _ (baseVertex S)).2 hq
    refine ⟨E, hE, T.post_injective _ (h.trans ?_)⟩
    rw [← hE]
    exact (NatTrans.naturality_apply (T.post _) (SimplexCategory.δ i).op E).symm
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨E, hE, rfl⟩ := key 1 x (hx.trans e.src_eq.symm)
    refine ⟨_, ?_, SSet.π₀.sound (SSet.Edge.mk' E)⟩
    rw [← e.tgt_eq, ← hE]
    exact NatTrans.naturality_apply (T.post _) (SimplexCategory.δ 0).op E
  · obtain ⟨E, hE, rfl⟩ := key 0 y (hy.trans e.tgt_eq.symm)
    refine ⟨_, ?_, (SSet.π₀.sound (SSet.Edge.mk' E)).symm⟩
    rw [← e.src_eq, ← hE]
    exact NatTrans.naturality_apply (T.post _) (SimplexCategory.δ 1).op E

theorem exists_post_eq_of_mk_eq
    {x : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌}
    {f : (Superspace.mapSpace (classifyingSuperspace S) T.space) _⦋0⦌}
    (h : SSet.π₀.mk ((T.post _).app _ x) = SSet.π₀.mk f) :
    ∃ y, (T.post _).app _ y = f ∧ SSet.π₀.mk x = SSet.π₀.mk y := by
  have key : ∀ f g, Relation.EqvGen SSet.π₀Rel f g →
      (∀ x, (T.post (classifyingSuperspace S)).app _ x = f →
        ∃ y, (T.post _).app _ y = g ∧ SSet.π₀.mk x = SSet.π₀.mk y) ∧
      ∀ y, (T.post _).app _ y = g →
        ∃ x, (T.post _).app _ x = f ∧ SSet.π₀.mk y = SSet.π₀.mk x := by
    intro f g h
    induction h with
    | rel f g h => exact exists_post_eq_of_edge h.some
    | refl f => exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩
    | symm f g _ h => exact h.symm
    | trans f g k _ _ h h' =>
      refine ⟨fun x hx => ?_, fun z hz => ?_⟩
      · obtain ⟨y, hy, e⟩ := h.1 x hx
        obtain ⟨z, hz, e'⟩ := h'.1 y hy
        exact ⟨z, hz, e.trans e'⟩
      · obtain ⟨y, hy, e⟩ := h'.2 z hz
        obtain ⟨x, hx, e'⟩ := h.2 y hy
        exact ⟨x, hx, e.trans e'⟩
  exact (key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)).1 x rfl

/-- A supercohomology class, as a class with coefficients in `sW`. -/
noncomputable def ofClass (T : SuperWittTheory) (X : Superspace.{0}) :
    supercohomologyFour.obj (op X) →+ SSet.π₀ (Superspace.mapSpace X T.space) :=
  AddMonoidHom.mk' (SSet.mapπ₀ (T.post X)) T.incl_add

/-- The pullback of classes along a map of superspaces. -/
noncomputable def pullback (T : SuperWittTheory) {X Y : Superspace.{0}} (f : X ⟶ Y) :
    SSet.π₀ (Superspace.mapSpace Y T.space) →+ SSet.π₀ (Superspace.mapSpace X T.space) :=
  AddMonoidHom.mk' (SSet.mapπ₀ (Superspace.mapSpacePre f T.space)) (T.pullback_add f)

theorem ofClass_injective : Function.Injective (T.ofClass (classifyingSuperspace S)) := by
  intro a b h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨z, hz, e⟩ := exists_post_eq_of_mk_eq h
  rwa [T.post_injective _ hz] at e

theorem pullback_ofClass {X Y : Superspace.{0}} (f : X ⟶ Y) (a : supercohomologyFour.obj (op Y)) :
    T.pullback f (T.ofClass Y a) = T.ofClass X ((supercohomologyFour.map f.op).hom a) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  rfl

/-- A class of `BG` is one of supercohomology as soon as a pullback of it is. -/
theorem mem_range_of_pullback {R : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom R S)
    {a : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space)}
    (h : T.pullback (classifyingMap φ) a ∈ (T.ofClass (classifyingSuperspace R)).range) :
    a ∈ (T.ofClass (classifyingSuperspace S)).range := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, hb⟩ := h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨y, hy, -⟩ := exists_post_eq_of_mk_eq hb
  let q := baseVertex R
  obtain ⟨z, hz⟩ := T.exists_post_eq f fun c b p =>
    (app_mem_range_iff f b p (𝟙 _) (q.1, (classifyingMap φ).hom.app _ q.2)).2
      ⟨y.1.app _ (𝟙 _) q, congrArg (fun f => f.1.app (op ⦋0⦌) (𝟙 _) q) hy⟩
  exact ⟨SSet.π₀.mk z, congrArg SSet.π₀.mk hz⟩

/-- Every class of `BG` is the sum of a supercohomology class and a class of the point. -/
theorem exists_add_pullback
    (a : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space)) :
    ∃ b w, T.ofClass _ b + T.pullback (classifyingMap S.toPoint) w = a := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
  let q := baseVertex S
  obtain ⟨C, P, hP, hx⟩ := exists_isSuperization_of (T.witt (valueComponent f q))
  obtain ⟨g, hg⟩ := T.exists_point C P hP
  obtain ⟨h, hh⟩ := SSet.π₀.mk_surjective
    (SSet.π₀.mk f - T.pullback (classifyingMap S.toPoint) (SSet.π₀.mk g))
  have h1 := T.witt_add (f := h) (h := f)
    (g := (Superspace.mapSpacePre (classifyingMap S.toPoint) T.space).app _ g) q
    (eq_sub_iff_add_eq.1 hh)
  have h2 : T.witt (valueComponent h q) = 1 := mul_eq_right.1 (h1.trans (hx.symm.trans
    (hg (q.1, (classifyingMap S.toPoint).hom.app _ q.2)).symm))
  obtain ⟨z, hz⟩ := T.exists_post_eq h fun c b p => (app_mem_range_iff h b p (𝟙 _) q).2
    ((T.mem_range_iff _).2 fun θ => by rwa [mk_map_eq _ θ (𝟙 _), Functor.map_id_apply])
  exact ⟨SSet.π₀.mk z, SSet.π₀.mk g, eq_sub_iff_add_eq.1 ((congrArg SSet.π₀.mk hz).trans hh)⟩

/-- **Supercohomology modulo the point consists of the reduced classes without an anomaly.**  Let
`R` be the group of the reduced classes of `BG` with coefficients in `sW`, pairs `(α, β)` of an
anomaly on the point and a trivialisation of its pullback (Definition V.1, p. 24), or any other
group in an exact sequence with the classes of the point, those of `BG` and the anomalies.  For the
pairs themselves see `Delooping.exists_injective_reducedClass`. -/
theorem exists_addEquiv_ker_anomaly (T : SuperWittTheory) (S : FiniteSupergroup.{0}) {R H : Type}
    [AddCommGroup R] [AddCommGroup H]
    (toReduced : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+ R)
    (anomaly : R →+ H) (h1 : Function.Exact (T.pullback (classifyingMap S.toPoint)) toReduced)
    (h2 : Function.Exact toReduced anomaly) :
    ∃ e : SupercohomologyModPoint S ≃+ anomaly.ker, ∀ a,
      (e (QuotientAddGroup.mk a) : R) = toReduced (T.ofClass _ a) := by
  let f : supercohomologyFour.obj (op (classifyingSuperspace S)) →+ anomaly.ker :=
    (toReduced.comp (T.ofClass _)).codRestrict _ fun a => h2.apply_apply_eq_zero _
  have hf : Function.Surjective f := by
    rintro ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := (h2 r).1 hr
    obtain ⟨b, w, rfl⟩ := exists_add_pullback (T := T) a
    refine ⟨b, Subtype.ext (Eq.trans ?_ (map_add toReduced _ _).symm)⟩
    rw [h1.apply_apply_eq_zero, add_zero]
    rfl
  have hk : f.ker = (supercohomologyFour.map (classifyingMap S.toPoint).op).hom.range := by
    ext a
    refine (Subtype.ext_iff.trans (h1 _)).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      obtain ⟨b, rfl⟩ := mem_range_of_pullback (T := T) S.toPoint ⟨a, hw.symm⟩
      exact ⟨b, ofClass_injective (T := T) ((pullback_ofClass _ b).symm.trans hw)⟩
    · rintro ⟨b, rfl⟩
      exact ⟨T.ofClass _ b, pullback_ofClass _ b⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf), fun _ => rfl⟩

/-- The identification of the classes modulo the point with the reduced classes without an anomaly
is natural in the finite supergroup. -/
theorem exists_natural_addEquiv_ker_anomaly (T : SuperWittTheory) {R : FiniteSupergroup.{0} → Type}
    {H : Type} [∀ S, AddCommGroup (R S)] [AddCommGroup H]
    (toReduced : ∀ S, SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+ R S)
    (anomaly : ∀ S, R S →+ H)
    (restrict : ∀ {S S' : FiniteSupergroup.{0}}, FiniteSupergroup.Hom S S' → (R S' →+ R S))
    (h1 : ∀ S, Function.Exact (T.pullback (classifyingMap S.toPoint)) (toReduced S))
    (h2 : ∀ S, Function.Exact (toReduced S) (anomaly S))
    (h3 : ∀ {S S' : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S S') a,
      restrict φ (toReduced S' a) = toReduced S (T.pullback (classifyingMap φ) a)) :
    ∃ e : ∀ S, SupercohomologyModPoint S ≃+ (anomaly S).ker,
      (∀ S a, (e S (QuotientAddGroup.mk a) : R S) = toReduced S (T.ofClass _ a)) ∧
        ∀ {S S' : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S S')
          (ω : SupercohomologyModPoint S'),
            (e S (SupercohomologyModPoint.pullback φ ω) : R S) = restrict φ (e S' ω) := by
  choose e he using fun S =>
    T.exists_addEquiv_ker_anomaly S (toReduced S) (anomaly S) (h1 S) (h2 S)
  refine ⟨e, he, fun φ ω => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective ω
  rw [he, h3, pullback_ofClass]
  exact he _ _

end SuperWittTheory

end StatementNotions
