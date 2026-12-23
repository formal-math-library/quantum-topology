import Canon.CobordismProgram.Descent.Proofs.Fibre
import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Simplices

/-!
# Maps of bisimplicial sets with unique lifts from the last vertex

For a simplicial category `C` and a compatible family of presheaves on it, the nerve of the
categories of elements maps to the nerve of `C` so that a chain lifts uniquely once a lift of its
last object is given. For such a map of bisimplicial sets suppose that, in degree zero, each vertex
part over a simplex is trivial in homology and that the lifts of each edge map to the fibre over
its source by an isomorphism in homology. Then each vertex part of the diagonal over a simplex is
trivial in homology.

## Main definitions

* `StableMappingClass.GroupCompletion.LiftsUniquely`: unique lifts from the last vertex.
* `StableMappingClass.GroupCompletion.alongPath`: base changes in one degree map to base changes
  of the diagonal.

## Main results

* `StableMappingClass.GroupCompletion.bijective_fibreToDiag`: the fibre of the diagonal over a
  vertex of degree zero.
* `StableMappingClass.GroupCompletion.vertexTrivial_diag`: the vertex parts of the diagonal.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet (baseChange.complex)
open CobordismProgram.Descent CobordismProgram.Bisimplicial

namespace StableMappingClass.GroupCompletion

variable {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The last vertex of a simplex. -/
abbrev lastVertex (n : ℕ) : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.const _ _ (Fin.last n)

/-- A simplex in one degree lifts uniquely once a lift of its last vertex is given. -/
def LiftsUniquely (α : W ⟶ Z) : Prop :=
  ∀ (n : ℕ) l (z : (Z.obj (op ⦋n⦌)).obj l) (w : (W.obj (op ⦋0⦌)).obj l),
    (α.app _).app l w = act Z (lastVertex n) z →
      ∃! y, (α.app _).app l y = z ∧ act W (lastVertex n) y = w

/-- Maps commute with the action. -/
theorem app_act (α : W ⟶ Z) {a b : SimplexCategory} {l : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (y : (W.obj (op b)).obj l) :
    (α.app (op a)).app l (act W g y) = act Z g ((α.app (op b)).app l y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g.op) l) y

/-- A lift is determined by the last vertex. -/
theorem LiftsUniquely.ext {α : W ⟶ Z} (hα : LiftsUniquely α) {n : ℕ} {l : SimplexCategoryᵒᵖ}
    {y y' : (W.obj (op ⦋n⦌)).obj l} (h : (α.app _).app l y = (α.app _).app l y')
    (h' : act W (lastVertex n) y = act W (lastVertex n) y') : y = y' :=
  (hα n l _ _ (app_act α _ y')).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- Operators that keep the last vertex are bijective on lifts. -/
theorem bijective_pairMap_act {α : W ⟶ Z} (hα : LiftsUniquely α) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (hg : lastVertex m ≫ g = lastVertex n) {A : SSet.{u}} (a : A ⟶ Z.obj (op ⦋n⦌)) :
    ∀ l, Function.Bijective
      ((pairMap (q := α.app _) (q' := α.app _) (W.map g.op) (Z.map g.op)
        (α.naturality g.op) a).app l) := by
  refine fun l => ⟨fun ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e => ?_, fun ⟨⟨y, t⟩, hy⟩ => ?_⟩
  · obtain rfl : t = t' := congrArg (fun w => w.1.2) e
    have e₁ : act W g y = act W g y' := congrArg (fun w => w.1.1) e
    refine Subtype.ext (Prod.ext (hα.ext (hy.trans hy'.symm) ?_) rfl)
    rw [← hg, act_comp, e₁, act_comp]
  · obtain ⟨y', ⟨h₁, h₂⟩, -⟩ := hα n l (a.app l t) (act W (lastVertex m) y) (by
      rw [app_act, show (α.app _).app l y = act Z g (a.app l t) from hy, ← act_comp, hg])
    refine ⟨⟨(y', t), h₁⟩, Subtype.ext (Prod.ext (hα.ext ?_ ?_) rfl)⟩
    · exact (app_act α g y').trans ((congrArg (act Z g) h₁).trans hy.symm)
    · change act W (lastVertex m) (act W g y') = act W (lastVertex m) y
      rw [← act_comp, hg, h₂]

/-- The fibre of the diagonal over a vertex of degree zero is the fibre in degree zero. -/
theorem bijective_fibreToDiag {α : W ⟶ Z} (hα : LiftsUniquely α) (b : Δ[0] ⟶ Z.obj (op ⦋0⦌)) :
    ∀ l, Function.Bijective ((fibreToDiag α b).app l) := by
  rintro ⟨⟨m⟩⟩
  let d : (⦋m⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from _
  have hd : lastVertex m ≫ d = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  refine ⟨fun ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e => ?_, fun ⟨⟨y, t⟩, hy⟩ => ?_⟩
  · obtain rfl : t = t' := congrArg (fun w => w.1.2) e
    have e₁ : act W d y = act W d y' := congrArg (fun w => w.1.1) e
    refine Subtype.ext (Prod.ext ?_ rfl)
    change y = y'
    calc y = act W (lastVertex m ≫ d) y := by rw [hd, act_id]
      _ = act W (lastVertex m ≫ d) y' := by rw [act_comp, e₁, act_comp]
      _ = y' := by rw [hd, act_id]
  · have hy' : (α.app _).app _ y = act Z d (b.app _ t) := hy
    have hw : (α.app _).app (op ⦋m⦌) (act W (lastVertex m) y) = b.app _ t :=
      (app_act α (lastVertex m) _).trans ((congrArg (act Z (lastVertex m)) hy').trans
        (by rw [← act_comp, hd, act_id]))
    refine ⟨⟨(act W (lastVertex m) y, t), hw⟩, Subtype.ext (Prod.ext (hα.ext ?_ ?_) rfl)⟩
    · exact (app_act α d _).trans ((congrArg (act Z d) hw).trans hy'.symm)
    · exact ((act_comp W (lastVertex m) d _).symm.trans
        ((congrArg (fun f => act W f (act W (lastVertex m) y)) hd).trans (act_id W _)) :)

section Path

/-- An operator acts on the diagonal in both directions. -/
theorem diag_map_apply (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (y : (Z.obj (op l.unop)).obj l) :
    (diag.obj Z).map f y = act Z f.unop ((Z.obj (op l.unop)).map f y) :=
  (map_act Z f.unop f y)

variable (α : W ⟶ Z) {n : ℕ} {σ : Δ[n] ⟶ diag.obj Z}

/-- The simplex of one degree that gives a simplex of the diagonal. -/
def pathOf (σ : Δ[n] ⟶ diag.obj Z) : Δ[n] ⟶ Z.obj (op ⦋n⦌) :=
  SSet.yonedaEquiv.symm (SSet.yonedaEquiv (X := diag.obj Z) σ : (Z.obj (op ⦋n⦌)).obj (op ⦋n⦌))

/-- A simplex of the diagonal is the action on its path. -/
theorem app_eq_act_pathOf (σ : Δ[n] ⟶ diag.obj Z) (m : ℕ) (t : (Δ[n] : SSet.{u}) _⦋m⦌) :
    σ.app _ t = act Z (SSet.stdSimplex.objEquiv t) ((pathOf σ).app _ t) := by
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  have h : (pathOf σ).app _ (SSet.stdSimplex.objEquiv.symm f) =
      (Z.obj (op ⦋n⦌)).map f.op
        (SSet.yonedaEquiv (X := diag.obj Z) σ : (Z.obj (op ⦋n⦌)).obj (op ⦋n⦌)) :=
    SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  rw [Equiv.apply_symm_apply, h]
  obtain ⟨x, rfl⟩ := (SSet.yonedaEquiv (X := diag.obj Z)).symm.surjective σ
  rw [Equiv.apply_symm_apply]
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (diag_map_apply Z f.op x)

variable {α} {A : SSet.{u}} (a : A ⟶ Δ[n]) {b : A ⟶ Z.obj (op ⦋n⦌)} {b' : A ⟶ diag.obj Z}

/-- Base changes in one degree map to base changes of the diagonal by restricting to the vertices
of each simplex. -/
def alongPath (h : a ≫ pathOf σ = b) (h' : a ≫ σ = b') :
    (baseChange.complex b (α.app (op ⦋n⦌)) : SSet.{u}) ⟶
      baseChange.complex b' (diag.map α) where
  app l := ↾fun z => ⟨(act W (SSet.stdSimplex.objEquiv (a.app l z.1.2)) z.1.1, z.1.2), by
    subst h h'
    refine (app_act α _ z.1.1).trans ?_
    rw [show (α.app _).app l z.1.1 = (pathOf σ).app l (a.app l z.1.2) from z.2]
    exact (app_eq_act_pathOf σ l.unop.len (a.app l z.1.2)).symm⟩
  naturality l l' f := by
    ext z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change act W (SSet.stdSimplex.objEquiv (a.app l' (A.map f z.1.2))) ((W.obj _).map f z.1.1) =
      (diag.obj W).map f (act W (SSet.stdSimplex.objEquiv (a.app l z.1.2)) z.1.1)
    rw [NatTrans.naturality_apply a f z.1.2,
      show SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map f (a.app l z.1.2)) =
        f.unop ≫ SSet.stdSimplex.objEquiv (a.app l z.1.2) from rfl, act_comp, ← map_act]
    exact (diag_map_apply W f _).symm

end Path

/-- A class closed under attaching is invariant under bijective maps. -/
theorem _root_.StableMappingClass.AttachingStable.of_bijective {R : ∀ {K : SSet.{u}},
    K.Subcomplex → K.Subcomplex → Prop}
    (hR : AttachingStable R) {K P : SSet.{u}} {A : K.Subcomplex} (φ : P ⟶ K)
    (hφ : ∀ l, Function.Bijective (φ.app l)) (h : R (A.preimage φ) ⊤) : R A ⊤ :=
  hR.attach (ι := PUnit) (Q := fun _ => P) le_top (fun _ => φ) (fun _ _ _ => trivial)
    (fun l x _ => Or.inr ((hφ l).2 x |>.elim fun z hz => ⟨PUnit.unit, z, hz⟩))
    (fun l _ _ _ _ _ e => congrArg (Sigma.mk PUnit.unit) ((hφ l).1 e)) fun _ => h

/-- The hypothesis on vertex parts passes from degree zero to every degree. -/
theorem VertexTrivial.degree {R : ∀ {K : SSet.{u}}, K.Subcomplex → K.Subcomplex → Prop}
    (hR : AttachingStable R) {α : W ⟶ Z} (hα : LiftsUniquely α)
    (h : VertexTrivial R (α.app (op ⦋0⦌))) (m : ℕ) : VertexTrivial R (α.app (op ⦋m⦌)) := by
  intro n σ v
  let e := pairMap (q := α.app _) (q' := α.app _) (W.map (lastVertex m).op)
      (Z.map (lastVertex m).op)
    (α.naturality _) σ
  have he := bijective_pairMap_act hα (lastVertex m) (by
    rw [SimplexCategory.isTerminalZero.hom_ext (lastVertex 0) (𝟙 _), Category.id_comp]) σ
  have := isIso_of_bijective e he
  refine hR.of_bijective (inv e) (fun l => ⟨fun x y hxy => ?_, fun x => ?_⟩) ?_
  · exact (Function.LeftInverse.injective (g := e.app l) (fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) l) z)) hxy
  · exact ⟨e.app l x, ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id e) l) x⟩
  · convert h n (σ ≫ Z.map (lastVertex m).op) v using 1
    ext l z
    have hz : ((inv e).app l z).1.2 = z.1.2 :=
      congrArg (fun w => w.1.2)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) l) z)
    exact Iff.of_eq (congrArg (· ∈ (SSet.stdSimplex.face {v}).obj l) hz)

variable {k : Type u} [CommRing k]

/-- The inclusion of the part over the image of an injective map is trivial in homology exactly
when the map of base changes is an isomorphism in homology. -/
theorem isHomologyTrivial_over_range_iff {E B A A' : SSet.{u}} (p : E ⟶ B) (a : A ⟶ B)
    (c : A' ⟶ A) (hc : ∀ l, Function.Injective (c.app l)) {a' : A' ⟶ B} (h : c ≫ a = a') :
    IsHomologyTrivial k (over p a (SSet.Subcomplex.range c)) ⊤ ↔
      IsHomologyIso k (reindex c h p) := by
  subst h
  rw [isHomologyIso_iff_range]
  · rw [show SSet.Subcomplex.range (reindex (a := a) c rfl p) =
      over p a (SSet.Subcomplex.range c) from ?_]
    ext l z
    refine ⟨?_, fun ⟨q, hq⟩ => ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.1.2, rfl⟩
    · exact ⟨⟨(z.1.1, q), z.2.trans (congrArg (a.app l) hq).symm⟩,
        Subtype.ext (Prod.ext rfl hq)⟩
  · rintro l ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e
    exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) e :)
      (hc l (congrArg (fun w => w.1.2) e)))

/-- A point of a simplicial set is injective in each degree. -/
theorem injective_point {A : SSet.{u}} (c : Δ[0] ⟶ A) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (c.app l) := fun _ _ _ =>
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The inclusion of the vertex part is trivial in homology exactly when the map from the fibre
over the vertex is an isomorphism in homology. -/
theorem isHomologyTrivial_over_iff {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ} (σ : Δ[n] ⟶ B)
    (v : Fin (n + 1)) :
    IsHomologyTrivial k (over p σ (SSet.stdSimplex.face {v})) ⊤ ↔
      IsHomologyIso k (reindex (a := σ) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :
        Δ[0] ⟶ Δ[n]) rfl p) := by
  rw [← isHomologyTrivial_over_range_iff p σ _ (injective_point _) rfl,
    show SSet.Subcomplex.range (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[n]) =
      SSet.stdSimplex.face {v} from ?_]
  ext ⟨⟨m⟩⟩ t
  refine ⟨?_, fun ht => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
    SSet.stdSimplex.ext _ _ fun i =>
      (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 ht i)).symm⟩⟩
  rintro ⟨q, rfl⟩
  exact (SSet.stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 rfl

/-- The edge from the first vertex to the last. -/
abbrev longEdge (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨![0, Fin.last n], fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The long edge keeps the last vertex. -/
theorem lastVertex_longEdge (n : ℕ) : lastVertex 1 ≫ longEdge n = lastVertex n := by
  ext i
  rfl

/-- Over the last vertex a simplex of one degree and its diagonal have the same lifts. -/
theorem bijective_alongPath_last {α : W ⟶ Z} (hα : LiftsUniquely α) {n : ℕ}
    (σ : Δ[n] ⟶ diag.obj Z) :
    ∀ l, Function.Bijective ((alongPath (α := α)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n])
      (σ := σ) rfl rfl).app l) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))
  rintro ⟨⟨m⟩⟩
  have hg : ∀ t : (Δ[0] : SSet.{u}) _⦋m⦌,
      lastVertex m ≫ SSet.stdSimplex.objEquiv (v.app _ t) = lastVertex n := fun t => by
    ext i
    rfl
  refine ⟨fun ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e => ?_, fun ⟨⟨y, t⟩, hy⟩ => ?_⟩
  · obtain rfl : t = t' := congrArg (fun w => w.1.2) e
    have e₁ : act W (SSet.stdSimplex.objEquiv (v.app _ t)) y =
        act W (SSet.stdSimplex.objEquiv (v.app _ t)) y' := congrArg (fun w => w.1.1) e
    refine Subtype.ext (Prod.ext (hα.ext (hy.trans hy'.symm) ?_) rfl)
    rw [← hg t, act_comp, e₁, act_comp]
  · have hy₁ : (α.app _).app (op ⦋m⦌) y = act Z (SSet.stdSimplex.objEquiv (v.app _ t))
        ((pathOf σ).app _ (v.app _ t)) := hy.trans (app_eq_act_pathOf σ m (v.app _ t))
    obtain ⟨y', ⟨h₁, h₂⟩, -⟩ := hα n (op ⦋m⦌) ((pathOf σ).app _ (v.app _ t))
      (act W (lastVertex m) y) ((app_act α (lastVertex m) y).trans
        ((congrArg (act Z (lastVertex m)) hy₁).trans (by rw [← act_comp, hg t])))
    refine ⟨⟨(y', t), h₁⟩, Subtype.ext (Prod.ext (hα.ext ?_ ?_) rfl)⟩
    · exact (app_act α _ y').trans ((congrArg (act Z _) h₁).trans hy₁.symm)
    · change act W (lastVertex m) (act W (SSet.stdSimplex.objEquiv (v.app _ t)) y') = _
      rw [← act_comp, hg t]
      exact h₂

/-- Over the first vertex the lifts map to those of the diagonal by an isomorphism in homology,
when the lifts of edges do to the fibres over their sources. -/
theorem isHomologyIso_alongPath_zero {α : W ⟶ Z} (hα : LiftsUniquely α)
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso k (pairMap (q := α.app _)
      (q' := α.app _) (W.map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
      (α.naturality _) f))
    {n : ℕ} (σ : Δ[n] ⟶ diag.obj Z) :
    IsHomologyIso k (alongPath (α := α)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n]) (σ := σ) rfl rfl) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let f := (v ≫ pathOf σ) ≫ Z.map (longEdge n).op
  let b := f ≫ Z.map (SimplexCategory.δ 1).op
  have key : ∀ (m : ℕ) (t : (Δ[0] : SSet.{u}) _⦋m⦌),
      (SimplexCategory.isTerminalZero.from ⦋m⦌ ≫ SimplexCategory.δ 1) ≫ longEdge n =
        SSet.stdSimplex.objEquiv (v.app _ t) := fun m t => by
    ext i
    rfl
  have hb : b ≫ vertexToDiag Z = v ≫ σ := by
    ext ⟨⟨m⟩⟩ t
    change act Z (SimplexCategory.isTerminalZero.from ⦋m⦌) (act Z (SimplexCategory.δ 1)
      (act Z (longEdge n) ((pathOf σ).app _ (v.app _ t)))) = σ.app _ (v.app _ t)
    rw [← act_comp, ← act_comp, key m t]
    exact (app_eq_act_pathOf σ m (v.app _ t)).symm
  let E := pairMap (q := α.app _) (q' := α.app _) (W.map (longEdge n).op) (Z.map (longEdge n).op)
    (α.naturality _) (v ≫ pathOf σ)
  let c := reindex (a := v ≫ σ) (a' := b ≫ vertexToDiag Z) (𝟙 _)
    ((Category.id_comp _).trans hb.symm) (diag.map α)
  have hc : ∀ l, Function.Bijective (c.app l) := fun l =>
    ⟨fun z z' e => Subtype.ext (congrArg Subtype.val e :), fun z =>
      ⟨⟨z.1, z.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hb l) z.1.2).symm⟩, rfl⟩⟩
  have h := ((IsHomologyIso.of_bijective (k := k) (bijective_pairMap_act hα (longEdge n)
      (lastVertex_longEdge n) (v ≫ pathOf σ))).comp (hedge f)).comp
    ((IsHomologyIso.of_bijective (bijective_fibreToDiag hα b)).comp
      (IsHomologyIso.of_bijective hc))
  convert h using 1
  ext ⟨⟨m⟩⟩ ⟨⟨y, t⟩, hy⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  change act W (SSet.stdSimplex.objEquiv (v.app _ t)) y =
    act W (SimplexCategory.isTerminalZero.from ⦋m⦌) (act W (SimplexCategory.δ 1)
      (act W (longEdge n) y))
  rw [← act_comp, ← act_comp, key m t]

/-- **The vertex parts of the diagonal.** For a map with unique lifts from the last vertex suppose
that in degree zero the vertex parts are trivial in homology and that the lifts of each edge map to
the fibre over its source by an isomorphism in homology. Then the vertex parts of the diagonal are
trivial in homology. -/
theorem vertexTrivial_diag {α : W ⟶ Z} (hα : LiftsUniquely α)
    (hbase : VertexTrivial (fun {K : SSet.{u}} (A C : K.Subcomplex) => IsHomologyTrivial k A C)
      (α.app (op ⦋0⦌)))
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso k (pairMap (q := α.app _)
      (q' := α.app _) (W.map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
      (α.naturality _) f)) :
    VertexTrivial (fun {K : SSet.{u}} (A C : K.Subcomplex) => IsHomologyTrivial k A C)
      (diag.map α) := by
  classical
  have hR := attachingStable_homology k
  intro n
  induction n with
  | zero =>
    intro σ v
    have e : SSet.stdSimplex.face.{u} ({v} : Finset (Fin 1)) = ⊤ := by
      rw [show ({v} : Finset (Fin 1)) = Finset.univ from
        Finset.eq_univ_of_forall fun i => Finset.mem_singleton.2 (Subsingleton.elim i v)]
      exact SSet.stdSimplex.face_univ 0
    rw [e]
    exact hR.refl _
  | succ n ih =>
    intro σ
    let ψ := alongPath (α := α) (𝟙 (Δ[n + 1] : SSet.{u})) (σ := σ) (Category.id_comp _)
      (Category.id_comp _)
    let S : Finset (Fin (n + 2)) := Finset.univ.erase (Fin.last (n + 1))
    have hL := hbase.degree hR hα (n + 1)
    have hS : IsHomologyTrivial k (over (diag.map α) σ (SSet.stdSimplex.face S)) ⊤ := by
      refine IsHomologyTrivial.attach_one le_top ψ (fun _ _ => trivial) ?_ ?_ ?_
      · rintro ⟨⟨m⟩⟩ ⟨⟨y, t⟩, hy⟩ -
        by_cases ht : t (Fin.last m) = Fin.last (n + 1)
        · refine Or.inr ?_
          have hg : lastVertex m ≫ SSet.stdSimplex.objEquiv t = lastVertex (n + 1) := by
            ext i
            exact congrArg Fin.val ht
          have hy₁ : (α.app _).app (op ⦋m⦌) y = act Z (SSet.stdSimplex.objEquiv t)
              ((pathOf σ).app _ t) := hy.trans (app_eq_act_pathOf σ m t)
          obtain ⟨y', ⟨h₁, h₂⟩, -⟩ := hα (n + 1) (op ⦋m⦌) ((pathOf σ).app _ t)
            (act W (lastVertex m) y) ((app_act α (lastVertex m) y).trans
              ((congrArg (act Z (lastVertex m)) hy₁).trans (by rw [← act_comp, hg])))
          refine ⟨⟨(y', t), h₁⟩, Subtype.ext (Prod.ext (hα.ext ?_ ?_) rfl)⟩
          · exact (app_act α _ y').trans ((congrArg (act Z _) h₁).trans hy₁.symm)
          · change act W (lastVertex m) (act W (SSet.stdSimplex.objEquiv t) y') = _
            rw [← act_comp, hg]
            exact h₂
        · refine Or.inl ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_)
          refine Finset.mem_erase.2 ⟨fun e => ht (le_antisymm (Fin.le_last _) ?_),
            Finset.mem_univ _⟩
          exact e ▸ SSet.stdSimplex.monotone_apply t (Fin.le_last i)
      · rintro ⟨⟨m⟩⟩ ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ hz e
        obtain rfl : t = t' := congrArg (fun w => w.1.2) e
        have e₁ : act W (SSet.stdSimplex.objEquiv t) y = act W (SSet.stdSimplex.objEquiv t) y' :=
          congrArg (fun w => w.1.1) e
        have hg : lastVertex m ≫ SSet.stdSimplex.objEquiv t = lastVertex (n + 1) := by
          ext i
          refine congrArg Fin.val (?_ : t (Fin.last m) = Fin.last (n + 1))
          by_contra ht
          refine hz ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_)
          refine Finset.mem_erase.2 ⟨fun e => ht (le_antisymm (Fin.le_last _) ?_),
            Finset.mem_univ _⟩
          exact e ▸ SSet.stdSimplex.monotone_apply t (Fin.le_last i)
        refine Subtype.ext (Prod.ext (hα.ext (hy.trans hy'.symm) ?_) rfl)
        rw [← hg, act_comp, e₁, act_comp]
      · exact hR.of_left (hL.face hR (pathOf σ) (S := S) (v := 0) (by simp [S, Fin.ext_iff]))
          (hL (n + 1) (pathOf σ) 0) le_top
    have hlow : ∀ v : Fin (n + 2), v ≠ Fin.last (n + 1) →
        IsHomologyTrivial k (over (diag.map α) σ (SSet.stdSimplex.face {v})) ⊤ := fun v hv =>
      IsHomologyTrivial.trans (vertexTrivial_face_of_card hR ih σ (S := S)
        (by simp [S]) (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)) hS
    intro v
    by_cases hv : v = Fin.last (n + 1)
    · subst hv
      rw [isHomologyTrivial_over_iff]
      let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
      let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] :=
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))
      have hψ : IsHomologyIso k ψ := by
        refine ((isHomologyTrivial_over_iff _ _ _).1 (hL (n + 1) (pathOf σ) 0)).of_comp_left ?_
        rw [show reindex v₀ rfl (α.app _) ≫ ψ =
          alongPath (α := α) v₀ (σ := σ) rfl rfl ≫ reindex v₀ rfl (diag.map α) from rfl]
        exact (isHomologyIso_alongPath_zero hα hedge σ).comp
          ((isHomologyTrivial_over_iff _ _ _).1 (hlow 0 (by simp [Fin.ext_iff])))
      refine (IsHomologyIso.of_bijective (bijective_alongPath_last hα σ)).of_comp_left ?_
      rw [show alongPath (α := α) v₁ (σ := σ) rfl rfl ≫ reindex v₁ rfl (diag.map α) =
        reindex v₁ rfl (α.app _) ≫ ψ from rfl]
      exact ((isHomologyTrivial_over_iff _ _ _).1 (hL (n + 1) (pathOf σ) _)).comp hψ
    · exact hlow v hv

end StableMappingClass.GroupCompletion
