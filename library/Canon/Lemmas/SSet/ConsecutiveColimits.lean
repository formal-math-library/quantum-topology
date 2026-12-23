import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.AlgebraicTopology.CodiscreteSSet
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.CoconeApexFixed
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# A simplicial set with colimits that is no quasi-category

A simplex of `SSet.consecutive` is a tuple of booleans whose `true` entries are consecutive.  The
inner horn `true ⟶ false ⟶ true` has no filler, so `consecutive` is no quasi-category.  All the same
every diagram in it has a colimit cocone, its mapping spaces are points, and every vertex is the
colimit of the diagram with the one value `false`, which is compact.

A map to `consecutive` is determined by its values at the vertices, and it stays a map when its
values on the first part of every simplex, or on the last part, are replaced by `false`.

## Main results

* `SSet.consecutive.exists_isColimitCocone`: every diagram has a colimit cocone.
* `SSet.consecutive.isPresentableRelativeTo`: `consecutive` satisfies the clauses of a presentable
  ∞-category.
* `SSet.consecutive.not_quasicategory`: it is no ∞-category.
-/

universe w

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet.consecutive

/-! ### Maps to `consecutive` -/

variable {A K L W Z : SSet.{0}}

/-- The values of a map to `consecutive` at a simplex are its values at the vertices. -/
theorem vertices_app (F : A ⟶ consecutive) {n : ℕ} (a : A _⦋n⦌) (j : Fin (n + 1)) :
    vertices (F.app _ a) j =
      vertices (F.app _ (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a)) 0 := by
  have e := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) a
  exact (congrArg (fun v : consecutive _⦋0⦌ => vertices v 0) e).symm

/-- Maps to `consecutive` that agree on vertices are equal. -/
theorem hom_ext {F G : A ⟶ consecutive} (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G := by
  ext ⟨⟨n⟩⟩ a
  refine Subtype.ext (funext fun j => ?_)
  exact (vertices_app F a j).trans ((congrArg (fun v => vertices v 0) (h _)).trans
    (vertices_app G a j).symm)

/-- The map to `consecutive` with the given values at the vertices. -/
def ofVertices (g : A _⦋0⦌ → Bool) (hg : ∀ (n : ℕ) (a : A _⦋n⦌),
    IsConsecutive fun j => g (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a)) :
    A ⟶ consecutive where
  app n := ↾fun a => ⟨fun j => g (A.map (SimplexCategory.const ⦋0⦌ n.unop j).op a),
    hg n.unop.len a⟩
  naturality k k' θ := by
    ext a
    refine Subtype.ext (funext fun j => ?_)
    exact congrArg g
      (Functor.map_comp_apply A θ (SimplexCategory.const ⦋0⦌ k'.unop j).op a).symm

/-- The map `ofVertices g hg` has the given values at the vertices. -/
theorem vertices_ofVertices (g : A _⦋0⦌ → Bool) (hg : ∀ (n : ℕ) (a : A _⦋n⦌),
    IsConsecutive fun j => g (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a)) (a : A _⦋0⦌) :
    vertices ((ofVertices g hg).app _ a) 0 = g a := by
  change g (A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) = g a
  rw [SimplexCategory.const_eq_id, op_id]
  simp

/-- The vertex of `consecutive` with the given value. -/
def vertex (b : Bool) : consecutive _⦋0⦌ := mk (fun _ => b) (isConsecutive_const b)

/-- Every vertex of `consecutive` is the one with its value. -/
theorem eq_vertex (v : consecutive _⦋0⦌) : v = vertex (vertices v 0) :=
  Subtype.ext (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; rfl)

/-- A set of vertices that contains, with a vertex of a simplex, all later vertices of it. -/
def IsUpper (T : A _⦋0⦌ → Prop) : Prop :=
  ∀ (n : ℕ) (a : A _⦋n⦌) (i j : Fin (n + 1)), i ≤ j →
    T (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op a) →
      T (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a)

/-- The two vertices of `Δ[1]` are different. -/
theorem zero_ne_one : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≠
    stdSimplex.obj₀Equiv.symm 1 :=
  stdSimplex.obj₀Equiv.symm.injective.ne (by decide)

/-- The vertices over the vertex `1` of `Δ[1]` form an upper set. -/
theorem isUpper_one (t : A ⟶ Δ[1]) :
    IsUpper fun a : A _⦋0⦌ => t.app _ a = stdSimplex.obj₀Equiv.symm 1 := by
  intro n a i j hij hi
  have e (k : Fin (n + 1)) : t.app _ (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op a) =
      stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom (t.app _ a) k) :=
    ConcreteCategory.congr_hom (t.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) a
  simp only [e, Equiv.apply_eq_iff_eq] at hi ⊢
  have h := (stdSimplex.asOrderHom (t.app _ a)).monotone hij
  rw [hi] at h
  exact le_antisymm (Fin.le_last _) h

/-- A map to `consecutive` stays a map when its values on an upper set are replaced by `false`. -/
theorem exists_cut_after (f : A ⟶ consecutive) {T : A _⦋0⦌ → Prop} (hT : IsUpper T) :
    ∃ h : A ⟶ consecutive,
      ∀ a, (T a → h.app _ a = vertex false) ∧ (¬ T a → h.app _ a = f.app _ a) := by
  classical
  let g : A _⦋0⦌ → Bool := fun a => if T a then false else vertices (f.app _ a) 0
  have hg : ∀ (n : ℕ) (a : A _⦋n⦌),
      IsConsecutive fun j => g (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a) := by
    intro n a i j k hij hjk hi hk
    simp only [g, Bool.if_false_left, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← vertices_app f a] at hi hk ⊢
    exact ⟨fun h => hk.1 (hT n a j k hjk h), (f.app _ a).2 i j k hij hjk hi.2 hk.2⟩
  refine ⟨ofVertices g hg, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [eq_vertex ((ofVertices g hg).app _ a), vertices_ofVertices]
    simp [g, h]
  · rw [eq_vertex ((ofVertices g hg).app _ a), vertices_ofVertices, eq_vertex (f.app _ a)]
    simp only [g, h, if_false]

/-- A map to `consecutive` stays a map when its values off an upper set are replaced by `false`. -/
theorem exists_cut_before (f : A ⟶ consecutive) {T : A _⦋0⦌ → Prop} (hT : IsUpper T) :
    ∃ h : A ⟶ consecutive,
      ∀ a, (T a → h.app _ a = f.app _ a) ∧ (¬ T a → h.app _ a = vertex false) := by
  classical
  let g : A _⦋0⦌ → Bool := fun a => if T a then vertices (f.app _ a) 0 else false
  have hg : ∀ (n : ℕ) (a : A _⦋n⦌),
      IsConsecutive fun j => g (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op a) := by
    intro n a i j k hij hjk hi hk
    simp only [g, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq,
      ← vertices_app f a] at hi hk ⊢
    exact ⟨hT n a i j hij hi.1, (f.app _ a).2 i j k hij hjk hi.2 hk.2⟩
  refine ⟨ofVertices g hg, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [eq_vertex ((ofVertices g hg).app _ a), vertices_ofVertices, eq_vertex (f.app _ a)]
    simp only [g, h, if_true]
  · rw [eq_vertex ((ofVertices g hg).app _ a), vertices_ofVertices]
    simp [g, h]

/-- Any two vertices of `consecutive` are joined by an edge. -/
theorem exists_edge (x y : Bool) : ∃ v : (Δ[1] : SSet.{0}) ⟶ consecutive,
    v.app _ (stdSimplex.obj₀Equiv.symm 0) = vertex x ∧
      v.app _ (stdSimplex.obj₀Equiv.symm 1) = vertex y := by
  have h1 := isUpper_one (𝟙 (Δ[1] : SSet.{0}))
  match x, y with
  | true, true => exact ⟨const (vertex true), const_app_vertex _ _, const_app_vertex _ _⟩
  | false, false => exact ⟨const (vertex false), const_app_vertex _ _, const_app_vertex _ _⟩
  | true, false =>
    obtain ⟨v, hv⟩ := exists_cut_after (const (vertex true)) h1
    exact ⟨v, ((hv _).2 zero_ne_one).trans (const_app_vertex _ _), (hv _).1 rfl⟩
  | false, true =>
    obtain ⟨v, hv⟩ := exists_cut_before (const (vertex true)) h1
    exact ⟨v, (hv _).2 zero_ne_one, ((hv _).1 rfl).trans (const_app_vertex _ _)⟩

/-- The mapping spaces of `consecutive` are points. -/
theorem nonempty_isTerminal_homSpace (x y : consecutive _⦋0⦌) :
    Nonempty (IsTerminal (homSpace consecutive x y)) := by
  obtain ⟨v, h0, h1⟩ := exists_edge (vertices x 0) (vertices y 0)
  exact ⟨isTerminalHomSpaceOfVertexSeparated (fun _ _ => hom_ext) v (h0.trans (eq_vertex x).symm)
    (h1.trans (eq_vertex y).symm)⟩

/-! ### Colimits -/

/-- A map to the space of cocones under a diagram in `consecutive` is determined by its apex
map. -/
theorem coconeSpace_hom_ext (p : K ⟶ consecutive) {f f' : Z ⟶ coconeSpace p}
    (h : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' := by
  refine pullback.hom_ext (uncurry_injective (uncurry_injective (hom_ext ?_))) h
  rintro ⟨t, k, z⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have e := uncurry_uncurry_fst_app p f k z
  have e' := uncurry_uncurry_fst_app p f' k z
  fin_cases i
  · exact e.1.trans e'.1.symm
  · exact e.2.trans ((congrArg (fun F : Z ⟶ consecutive => F.app _ z) h).trans e'.2.symm)

/-- A cocone under a diagram in `consecutive` is determined by its apex. -/
theorem coconeApex_injective (p : K ⟶ consecutive) :
    Function.Injective (coconeApex : (coconeSpace p) _⦋0⦌ → consecutive _⦋0⦌) := by
  intro c c' h
  apply yonedaEquiv.symm.injective
  apply coconeSpace_hom_ext
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_comp, const_comp]
  exact congrArg const h

/-- A cocone in `consecutive` is a colimit cocone if it is joined to every other cocone by an edge
of cocones. -/
theorem isColimitCocone_of_forall_exists {p : K ⟶ consecutive} (c : (coconeSpace p) _⦋0⦌)
    (h : ∀ d : (coconeSpace p) _⦋0⦌, ∃ E : (Δ[1] : SSet.{0}) ⟶ coconeSpace p,
      (E ≫ pullback.snd _ _).app _ (stdSimplex.obj₀Equiv.symm 0) = coconeApex c ∧
        (E ≫ pullback.snd _ _).app _ (stdSimplex.obj₀Equiv.symm 1) = coconeApex d) :
    IsColimitCocone c := by
  intro d
  obtain ⟨E, h0, h1⟩ := h d
  exact trivialFibrations_toUnit_of_isTerminal_obj (isTerminalHomSpaceOfVertexSeparated
    (fun F G hFG => coconeSpace_hom_ext p (hom_ext fun a =>
      congrArg ((pullback.snd _ _ : coconeSpace p ⟶ consecutive).app _) (hFG a))) E
    (coconeApex_injective p h0) (coconeApex_injective p h1))

/-- Every diagram in `consecutive` has a colimit cocone: its apex is `true` if there is a cocone
with this apex, and `false` otherwise. -/
theorem exists_isColimitCocone (p : K ⟶ consecutive) :
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  have hconst (c d : (coconeSpace p) _⦋0⦌) (hcd : coconeApex c = coconeApex d) :
      ∃ E : (Δ[1] : SSet.{0}) ⟶ coconeSpace p,
        (E ≫ pullback.snd _ _).app _ (stdSimplex.obj₀Equiv.symm 0) = coconeApex c ∧
          (E ≫ pullback.snd _ _).app _ (stdSimplex.obj₀Equiv.symm 1) = coconeApex d :=
    ⟨const c, congrArg coconeApex (const_app_vertex _ _),
      (congrArg coconeApex (const_app_vertex _ _)).trans hcd⟩
  by_cases hc : ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = vertex true
  · obtain ⟨c, hc⟩ := hc
    refine ⟨c, isColimitCocone_of_forall_exists c fun d => ?_⟩
    rcases hd : vertices (coconeApex d) 0 with _ | _
    · obtain ⟨v, hv⟩ := exists_cut_after (const (vertex true)) (isUpper_one (𝟙 (Δ[1] : SSet.{0})))
      obtain ⟨G, hG⟩ := exists_cut_after ((fst K Δ[1] ▷ Δ[1]) ≫ coconeCylinder c)
        (T := fun a => (fst _ _ ≫ snd K Δ[1]).app _ a = stdSimplex.obj₀Equiv.symm 1 ∧
          (snd (K ⊗ Δ[1]) Δ[1]).app _ a = stdSimplex.obj₀Equiv.symm 1)
        (fun n a i j hij h => ⟨isUpper_one _ n a i j hij h.1, isUpper_one _ n a i j hij h.2⟩)
      have h₀ : ι₀ ≫ G = fst K Δ[1] ≫ p := hom_ext fun a =>
        ((hG _).2 fun h => zero_ne_one h.2).trans
          (congrArg (fun F : K ⟶ consecutive => F.app _ a.1) (ι₀_coconeCylinder c))
      have h₁ : ι₁ ≫ G = snd K Δ[1] ≫ v := hom_ext fun a => by
        by_cases ha : a.2 = stdSimplex.obj₀Equiv.symm 1
        · exact ((hG (a, stdSimplex.obj₀Equiv.symm 1)).1 ⟨ha, rfl⟩).trans ((hv _).1 ha).symm
        · refine ((hG (a, stdSimplex.obj₀Equiv.symm 1)).2 fun h => ha h.1).trans
            (Eq.trans ?_ ((hv _).2 ha).symm)
          refine (congrArg (fun F : K ⟶ consecutive => F.app _ a.1) (ι₁_coconeCylinder c)).trans ?_
          rw [hc]
          exact (const_app_vertex _ _).trans (const_app_vertex _ _).symm
      obtain ⟨E, -, hE⟩ := exists_coconeSpaceCylinder_eq (p := p) G v h₀ h₁
      have hE' (i : Fin 2) := congrArg (fun F : (Δ[1] : SSet.{0}) ⟶ consecutive =>
        F.app _ (stdSimplex.obj₀Equiv.symm i)) hE
      refine ⟨E, (hE' 0).trans ?_, (hE' 1).trans ?_⟩
      · rw [hc]
        exact ((hv _).2 zero_ne_one).trans (const_app_vertex _ _)
      · rw [eq_vertex (coconeApex d), hd]
        exact (hv _).1 rfl
    · exact hconst c d (by rw [hc, eq_vertex (coconeApex d), hd])
  · obtain ⟨G, hG⟩ := exists_cut_after (fst K Δ[1] ≫ p) (isUpper_one (snd K Δ[1]))
    obtain ⟨c, -, hc'⟩ := exists_coconeCylinder_eq (p := p) G (vertex false)
      (hom_ext fun k => (hG _).2 zero_ne_one)
      (hom_ext fun k => ((hG _).1 rfl).trans (const_app_vertex _ _).symm)
    refine ⟨c, isColimitCocone_of_forall_exists c fun d => hconst c d ?_⟩
    rcases hd : vertices (coconeApex d) 0 with _ | _
    · rw [hc', eq_vertex (coconeApex d), hd]
    · exact absurd ⟨d, by rw [eq_vertex (coconeApex d), hd]⟩ hc

/-- Under a diagram that is constant at `false` every map to `consecutive` is the apex map of a
family of cocones. -/
theorem exists_hom_coconeSpace_const (v : Z ⟶ consecutive) :
    ∃ f : Z ⟶ coconeSpace (const (vertex false) : K ⟶ consecutive),
      f ≫ pullback.snd _ _ = v := by
  obtain ⟨G, hG⟩ := exists_cut_before (fst (K ⊗ Z) Δ[1] ≫ snd K Z ≫ v)
    (isUpper_one (snd (K ⊗ Z) Δ[1]))
  obtain ⟨f, -, hf⟩ := exists_coconeSpaceCylinder_eq (p := const (vertex false)) G v
    (hom_ext fun a => ((hG _).2 zero_ne_one).trans (const_app_vertex _ _).symm)
    (hom_ext fun a => (hG _).1 rfl)
  exact ⟨f, hf⟩

/-- Every vertex of `consecutive` is the colimit of the diagram with the one value `false`. -/
theorem exists_isColimitCocone_const (x : consecutive _⦋0⦌) :
    ∃ c : (coconeSpace (const (vertex false) : (Δ[0] : SSet.{0}) ⟶ consecutive)) _⦋0⦌,
      IsColimitCocone c ∧ coconeApex c = x := by
  obtain ⟨f, hf⟩ := exists_hom_coconeSpace_const (K := Δ[0])
    (const x : (Δ[0] : SSet.{0}) ⟶ consecutive)
  have hc : coconeApex (yonedaEquiv f) = x := by
    rw [coconeApex_eq_app, Equiv.symm_apply_apply, hf]
    exact const_app_vertex _ _
  refine ⟨yonedaEquiv f, isColimitCocone_of_forall_exists _ fun d => ?_, hc⟩
  obtain ⟨v, h0, h1⟩ := exists_edge (vertices x 0) (vertices (coconeApex d) 0)
  obtain ⟨E, hE⟩ := exists_hom_coconeSpace_const (K := Δ[0]) v
  refine ⟨E, ?_, ?_⟩
  · rw [hE, hc, h0, ← eq_vertex]
  · rw [hE, h1, ← eq_vertex]

/-! ### Compactness -/

/-- A map to a comma object over `consecutive` is determined by its two components. -/
theorem comma_hom_ext {p : A ⟶ consecutive} {q : L ⟶ consecutive} {f f' : W ⟶ comma p q}
    (h : f ≫ comma.toProd p q = f' ≫ comma.toProd p q) : f = f' := by
  refine pullback.hom_ext (uncurry_injective (hom_ext ?_)) h
  rintro ⟨t, a⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  obtain ⟨e₀, e₁⟩ := comma_ends p q f
  obtain ⟨e₀', e₁'⟩ := comma_ends p q f'
  rw [← Category.assoc, h, Category.assoc] at e₀ e₁
  have key {g g' : Δ[1] ⊗ W ⟶ consecutive}
      (hg : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ g =
        lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ g') :
      g.app _ (stdSimplex.obj₀Equiv.symm i, a) = g'.app _ (stdSimplex.obj₀Equiv.symm i, a) :=
    congrArg (fun F : W ⟶ consecutive => F.app _ a) hg
  fin_cases i
  · exact key (e₀.trans e₀'.symm)
  · exact key (e₁.trans e₁'.symm)

/-- The comma object of the vertex `false` and a map to `consecutive` is the product. -/
theorem isIso_comma_toProd (q : L ⟶ consecutive) :
    IsIso (comma.toProd (const (X := Δ[0]) (vertex false)) q) := by
  obtain ⟨H, hH⟩ := exists_cut_before (snd Δ[1] (Δ[0] ⊗ L) ≫ snd Δ[0] L ≫ q)
    (isUpper_one (fst Δ[1] (Δ[0] ⊗ L)))
  obtain ⟨l, -, hl⟩ := exists_commaLift (const (X := Δ[0]) (vertex false)) q (𝟙 _) H
    (hom_ext fun a => ((hH _).2 zero_ne_one).trans (const_app_vertex _ _).symm)
    (hom_ext fun a => (hH _).1 rfl)
  exact ⟨l, comma_hom_ext (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp]), hl⟩

/-- If the comma object of a vertex and a cylinder `q` is the product, the inclusion of its part
over the start of the cylinder is a deformation retract. -/
theorem isWeakEquivalence_fibre_of_isIso {K X : SSet.{0}} (x : X _⦋0⦌) (q : Δ[1] ⊗ K ⟶ X)
    [IsIso (comma.toProd (const (X := Δ[0]) x) q)] :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x) q)
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
  set T := comma.toProd (const (X := Δ[0]) x) q
  set j : (Δ[0] : SSet.{0}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let D : ((Δ[0] : SSet.{0}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    lift (fst _ _ ≫ fst _ _) (lift
      (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _) ≫
        InfinityCat.mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩)
      (fst _ _ ≫ snd _ _ ≫ snd _ _))
  have hD₀ : ι₀ ≫ D = (Δ[0] ◁ snd Δ[1] K) ≫ j := by
    ext n y
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => min_eq_right (Fin.zero_le _))))
    · rfl
  have hD₁ : ι₁ ≫ D = 𝟙 _ := by
    ext n y
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => min_eq_left (Fin.le_last _))))
    · rfl
  have hj : j ≫ (Δ[0] ◁ snd Δ[1] K) = 𝟙 _ := by
    rw [← whiskerLeft_comp, lift_snd, MonoidalCategory.whiskerLeft_id]
  have hc : inv (pullback.snd T j) ≫ pullback.fst T j = j ≫ inv T := by
    rw [IsIso.eq_comp_inv, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine isWeakEquivalence_of_simplicialHomotopyEquiv _
    (T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ inv (pullback.snd T j))
    (InfinityCat.homotopyOfCylinder (fst _ _) ?_ (ι₁_fst _))
    (InfinityCat.homotopyOfCylinder (T ▷ Δ[1] ≫ D ≫ inv T) ?_ ?_)
  · rw [ι₀_fst, reassoc_of% pullback.condition, reassoc_of% hj, IsIso.hom_inv_id]
  · rw [ι₀_comp_assoc, reassoc_of% hD₀, Category.assoc, Category.assoc, hc]
  · rw [ι₁_comp_assoc, reassoc_of% hD₁, IsIso.hom_inv_id]

/-- The vertex `false` is `κ`-compact for every `κ`. -/
theorem isCardinalCompact_false (κ : Cardinal.{w}) : IsCardinalCompact.{w} κ (vertex false) :=
  fun _ _ _ c _ _ =>
    have := isIso_comma_toProd (coconeHomotopy c)
    isWeakEquivalence_fibre_of_isIso _ _

/-- Every diagram in `consecutive` has a colimit, its mapping spaces are small, and the vertex
`false`, compact for every `κ`, generates it. -/
theorem isPresentableRelativeTo (κ : Cardinal.{w}) :
    InfinityCat.IsPresentableRelativeTo κ consecutive := by
  refine ⟨fun _ _ p => exists_isColimitCocone p, fun x y => ?_, {vertex false}, inferInstance,
    fun s hs => hs ▸ isCardinalCompact_false κ, fun x => ?_⟩
  · obtain ⟨h⟩ := nonempty_isTerminal_homSpace x y
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ h (h.from Δ[0])
    exact ⟨Δ[0], fun _ => Countable.toSmall _, h.from _, isWeakEquivalence_of_isIso _⟩
  · obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_const x
    refine ⟨Δ[0], fun _ => Countable.toSmall _, _, c,
      ⟨ChainColimit.quasicategory_stdSimplex 0, fun _ p _ => ?_⟩,
      fun _ => const_app_vertex _ _, hc, hx⟩
    obtain ⟨d, -⟩ := exists_coconeApex_eq_of_contractible
      (trivialFibrations_toUnit_of_isTerminal_obj stdSimplex.isTerminalObj₀) p
      (stdSimplex.obj₀Equiv.symm 0)
    exact ⟨d⟩

/-! ### A horn without a filler -/

/-- The inner horn `true ⟶ false ⟶ true` of `consecutive` has no filler. -/
theorem not_quasicategory : ¬ consecutive.Quasicategory := by
  intro _
  let g : (Λ[2, 1] : SSet.{0}) _⦋0⦌ → Bool := fun a => decide (stdSimplex.obj₀Equiv a.1 ≠ 1)
  have e (n : ℕ) (a : (Λ[2, 1] : SSet.{0}) _⦋n⦌) (i : Fin (n + 1)) :
      stdSimplex.obj₀Equiv ((Λ[2, 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op a).1 =
        stdSimplex.asOrderHom a.1 i := rfl
  have hg (n : ℕ) (a : (Λ[2, 1] : SSet.{0}) _⦋n⦌) : IsConsecutive fun i =>
      g ((Λ[2, 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op a) := by
    intro i j k hij hjk hi hk
    simp only [g, e, decide_eq_true_eq] at hi hk ⊢
    intro hj
    have h1 := (stdSimplex.asOrderHom a.1).monotone hij
    have h2 := (stdSimplex.asOrderHom a.1).monotone hjk
    rw [hj] at h1 h2
    refine a.2 (Set.eq_univ_of_forall fun x => ?_)
    fin_cases x
    · exact .inl ⟨i, by lia⟩
    · exact .inr rfl
    · exact .inl ⟨k, by lia⟩
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (by decide) (by decide) (ofVertices g hg)
  have h (i : Fin 3) :
      vertices (σ.app _ (yonedaEquiv (𝟙 (Δ[2] : SSet.{0})))) i = decide (i ≠ 1) := by
    have hi : (stdSimplex.obj₀Equiv.symm i : (Δ[2] : SSet.{0}) _⦋0⦌) ∈ Λ[2, 1].obj (op ⦋0⦌) := by
      rw [horn_obj_zero]
      trivial
    have hv := congrArg
      (fun F : (Λ[2, 1] : SSet.{0}) ⟶ consecutive => vertices (F.app _ ⟨_, hi⟩) 0) hσ
    rw [vertices_app]
    refine hv.symm.trans ((vertices_ofVertices g hg _).trans ?_)
    simp only [g, Equiv.apply_symm_apply]
  have h2 := (σ.app _ (yonedaEquiv (𝟙 (Δ[2] : SSet.{0})))).2 0 1 2 (by decide) (by decide)
    (h 0) (h 2)
  exact absurd ((h 1).symm.trans h2) (by decide)

end SSet.consecutive
