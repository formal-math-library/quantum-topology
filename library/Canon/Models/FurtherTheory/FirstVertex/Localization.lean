import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom
import Canon.Models.FurtherTheory.FirstVertex.Fibration

/-!
# The first vertex map is a localisation

The end of pairs is a trivial fibration onto the maps that invert the operators fixing first
vertices. A filling of such maps with parameters lifts to a map out of `X` with a homotopy with
invertible sides, constant where it was prescribed. So restriction along the first vertex map is
full, faithful and has the inverting maps as its image: the first vertex map is the localisation
of the nerve of the category of elements at these operators.

## Main results

* `CobordismGeneral.FirstVertex.isLocalizationAt_firstVertex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open InfinityCat InfinityCat.LocalizationExistence CobordismGeneral.Localisation

noncomputable section

namespace CobordismGeneral.FirstVertex

variable {X K L E : SSet.{u}}

/-- The pair of a map on `X` with parameters and the constant homotopy. -/
def constPair (U : X ⊗ K ⟶ E) : Pair X K E where
  base := U
  path := ((fst _ _ ≫ firstVertex X) ▷ K) ≫ U
  path_zero _ _ _ := rfl
  invertible y κ := by
    refine Eq.subst (motive := E.IsInvertibleEdge) ?_
      (isInvertibleEdge_map_const E (U.app (op ⦋0⦌)
        (((firstVertex X).app _ y, κ) : (X ⊗ K : SSet.{u}) _⦋0⦌)))
    refine (deg_app U _).symm.trans ?_
    exact congrArg (fun x => U.app (op ⦋1⦌) (x, deg κ)) (deg_app (firstVertex X) y).symm

/-- A map that inverts the operators fixing first vertices, as a map to the simplicial set of
these. -/
def toInverting (V : nerve X.Elements ⊗ K ⟶ E) (hV : InvertsFixing V) :
    K ⟶ (inverting E).obj (op X) where
  app l := ↾fun κ =>
    ⟨restrictMap (𝟙 X) (SSet.yonedaEquiv.symm κ : SSet.stdSimplex.obj l.unop ⟶ K) V,
      hV.restrictMap _ _⟩
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun κ => Subtype.ext (by
    change restrictMap (𝟙 X) (SSet.yonedaEquiv.symm (K.map θ κ)) V =
      restrictMap (𝟙 X) (SSet.stdSimplex.map θ.unop) (restrictMap (𝟙 X) (SSet.yonedaEquiv.symm κ) V)
    rw [show SSet.yonedaEquiv.symm (K.map θ κ) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm κ
      from (SSet.yonedaEquiv_symm_naturality_left θ.unop κ).symm]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The map with parameters of the map to inverting maps of a map. -/
theorem mapOfHom_toInverting (V : nerve X.Elements ⊗ K ⟶ E) (hV : InvertsFixing V) :
    mapOfHom (toInverting V hV) = V :=
  SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ =>
    congrArg (fun k => V.app l (y, k)) (SSet.yonedaEquiv.apply_symm_apply κ)

variable [E.Quasicategory]

/-- A map that inverts the operators fixing first vertices and comes from `U` on part of the
parameters is the end of a pair that is constant at `U` there. -/
theorem exists_pair (j : L ⟶ K) [Mono j] (U : X ⊗ L ⟶ E) (V : nerve X.Elements ⊗ K ⟶ E)
    (hV : InvertsFixing V) (w : (_ ◁ j) ≫ V = (firstVertex X ▷ L) ≫ U) :
    ∃ p : Pair X K E, p.fin = V ∧ p.restrict (𝟙 X) j = constPair U := by
  have sq : CommSq (constPair U).toHom j ((endMap E).app (op X)) (toInverting V hV) := ⟨by
    refine mapOfHom_injective ?_
    rw [← fin_pairOfHom, pairOfHom_toHom, mapOfHom_comp, mapOfHom_toInverting]
    refine (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun _ => ?_ :
      (constPair U).fin = (firstVertex X ▷ L) ≫ U).trans (Eq.trans w.symm ?_)
    · exact (constPair U).fin_app _ _
    · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
  have := rlp_endMap (E := E) X j (MorphismProperty.monomorphisms.infer_property j)
  refine ⟨pairOfHom sq.lift, ?_, ?_⟩
  · rw [fin_pairOfHom, sq.fac_right, mapOfHom_toInverting]
  · rw [← pairOfHom_comp, sq.fac_left, pairOfHom_toHom]

omit [E.Quasicategory] in
/-- A map with parameters inverts the operators fixing first vertices as soon as it does so at
every vertex of parameters. -/
theorem invertsFixing_uncurry {n : ℕ} (v : Δ[n] ⟶ (ihom (nerve X.Elements)).obj E)
    (hv : ∀ k, InvertsEdges (FixesFirst X) (homOfVertex (v.app _ k))) :
    InvertsFixing (uncurry v) := by
  intro e he κ
  refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (hv κ e he)
  rw [homOfVertex, ← SSet.yonedaEquiv.apply_symm_apply κ, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply, uncurry_natural_left]
  rfl

/-- The simplicial map of a homotopy of maps on the nerve of the category of elements. -/
def pathHom (p : Pair X K E) : Δ[1] ⊗ K ⟶ (ihom (nerve X.Elements)).obj E :=
  curry ((α_ _ _ _).inv ≫ p.path)

omit [E.Quasicategory] in
/-- The homotopy starts at the composite with the first vertex map. -/
theorem pathHom_zero (p : Pair X K E) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ pathHom p =
      curry p.base ≫ (pre (firstVertex X)).app E := by
  rw [pathHom, ← curry_natural_left, curry_pre_app]
  refine congrArg curry (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => ?_)
  refine (congrArg (fun t => p.path.app l ((y, t), κ))
    (eq_stdSimplex_const _ fun _ => rfl)).trans ?_
  exact p.path_zero l y κ

omit [E.Quasicategory] in
/-- The homotopy ends at the end of the pair. -/
theorem pathHom_one (p : Pair X K E) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ pathHom p = curry p.fin := by
  rw [pathHom, ← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => ?_)
  exact (congrArg (fun t => p.path.app l ((y, t), κ)) (eq_stdSimplex_const _ fun _ => rfl)).trans
    (p.fin_app y κ).symm

/-- The sides of the homotopy are invertible in the simplicial set of maps. -/
theorem isInvertibleEdge_pathHom (p : Pair X K E) (κ : K _⦋0⦌) :
    ((ihom (nerve X.Elements)).obj E).IsInvertibleEdge ((pathHom p).app _ (interval, deg κ)) := by
  refine isInvertibleEdge_of_components _ fun y => ?_
  refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (p.invertible y κ)
  change p.path.app _ ((deg y, interval), deg κ) = p.path.app _ ((deg y,
    (Δ[1] : SSet.{u}).map (𝟙 (op ⦋1⦌)) interval), K.map (𝟙 (op ⦋1⦌)) (deg κ))
  rw [Functor.map_id_apply, Functor.map_id_apply]

omit [E.Quasicategory] in
/-- The homotopy is constant where the pair is constant. -/
theorem pathHom_restrict (j : L ⟶ K) {p : Pair X K E} {U : X ⊗ L ⟶ E}
    (hp : p.restrict (𝟙 X) j = constPair U) :
    (Δ[1] ◁ j) ≫ pathHom p = snd _ _ ≫ curry U ≫ (pre (firstVertex X)).app E := by
  rw [pathHom, curry_pre_app, ← curry_natural_left, ← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, t, κ⟩ => ?_)
  exact congrArg (fun q : Pair X L E => q.path.app l ((y, t), κ)) hp

omit [E.Quasicategory] in
/-- An extension of a map of the boundary of `Δ[1]` is an edge between its values. -/
theorem exists_edge_of_boundary {M : SSet.{u}} {σ : (∂Δ[1] : SSet.{u}) ⟶ M} {τ : Δ[1] ⟶ M}
    (hτ : ∂Δ[1].ι ≫ τ = σ) {w w' : M _⦋0⦌} (h₀ : σ.app _ (boundaryVertex 0 0) = w)
    (h₁ : σ.app _ (boundaryVertex 0 1) = w') :
    ∃ ε : Edge w w', ε.edge = SSet.yonedaEquiv τ := by
  subst hτ
  exact ⟨(edgeOfHom τ).ofEq h₀ h₁, rfl⟩

omit [E.Quasicategory] in
/-- The edge over the vertex `v` of a map on the square. -/
theorem app_interval_eq {M : SSet.{u}} {S : Δ[1] ⊗ Δ[1] ⟶ M} {v : Fin 2} {f : Δ[1] ⟶ M}
    (hS : lift (SSet.const (stdSimplex.obj₀Equiv.symm v)) (𝟙 _) ≫ S = f) :
    S.app _ (stdSimplex.const 1 v _, interval) = SSet.yonedaEquiv f := by
  subst hS
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (fun t => S.app _ t) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)

omit [E.Quasicategory] in
/-- The side over a vertex of a map on the square that is constant on the boundary. -/
theorem app_side_eq {M M' : SSet.{u}} {S : Δ[1] ⊗ Δ[1] ⟶ M} {σ : (∂Δ[1] : SSet.{u}) ⟶ M'}
    {P : M' ⟶ M} (hS : (Δ[1] ◁ ∂Δ[1].ι) ≫ S = snd _ _ ≫ σ ≫ P) (v : Fin 2) :
    S.app _ (interval, stdSimplex.const 1 v _) = deg (P.app _ (σ.app _ (boundaryVertex 0 v))) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋1⦌))
    ((interval, deg (boundaryVertex 0 v)) : (Δ[1] ⊗ (∂Δ[1] : SSet.{u}) : SSet.{u}) _⦋1⦌)
  refine Eq.trans ?_ (this.trans (deg_app (σ ≫ P) (boundaryVertex 0 v)))
  exact congrArg (fun t => S.app (op ⦋1⦌) (interval, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)

omit [E.Quasicategory] in
/-- The edge of a homotopy at a vertex of parameters. -/
theorem exists_edge_of_homotopy {M : SSet.{u}} {S : Δ[1] ⊗ K ⟶ M} {f g : K ⟶ M}
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ S = f)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ S = g) (κ : K _⦋0⦌) :
    ∃ ζ : Edge (f.app _ κ) (g.app _ κ), ζ.edge = S.app _ (interval, deg κ) := by
  subst h₀ h₁
  have hd : ∀ j : Fin 2, K.δ j (deg κ) = κ := fun j => by
    rw [SimplicialObject.δ, deg, ← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ j ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, Functor.map_id_apply]
  refine ⟨Edge.mk (S.app _ (interval, deg κ)) ?_ ?_, rfl⟩
  · refine (NatTrans.naturality_apply S (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans ?_
    exact congrArg (fun t => S.app (op ⦋0⦌) t)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl) (hd 1))
  · refine (NatTrans.naturality_apply S (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans ?_
    exact congrArg (fun t => S.app (op ⦋0⦌) t)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl) (hd 0))

omit [E.Quasicategory] in
/-- In a quasicategory two parallel edges that bound a square with two degenerate sides have one
class in the homotopy category. -/
theorem homMk_eq_of_square {M : SSet.{u}} [M.Quasicategory] (S : Δ[1] ⊗ Δ[1] ⟶ M) {a b : M _⦋0⦌}
    (p q : Edge a b) (h₀ : S.app _ (stdSimplex.const 1 0 _, interval) = p.edge)
    (h₁ : S.app _ (stdSimplex.const 1 1 _, interval) = q.edge)
    (ha : S.app _ (interval, stdSimplex.const 1 0 _) = deg a)
    (hb : S.app _ (interval, stdSimplex.const 1 1 _) = deg b) :
    Truncated.HomotopyCategory.homMk p.toTruncated =
      Truncated.HomotopyCategory.homMk q.toTruncated := by
  have hc : ∀ v : Fin 2, yonedaEquiv
      (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm v) : Δ[1] ⟶ (Δ[1] : SSet.{u})) =
        stdSimplex.const 1 v _ := fun v => by
    rw [yonedaEquiv_const_one]
    exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
  have hdeg : ∀ c : M _⦋0⦌, deg c = yonedaEquiv (SSet.const c : Δ[1] ⟶ M) := fun c => by
    rw [yonedaEquiv_const_one]
    exact congrArg (fun g => M.map (Quiver.Hom.op g) c)
      (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (0 : Fin 1)))
  refine Localisation.homMk_eq_of_square ((β_ _ _).hom ≫ S) p q ?_ ?_
    (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_)
  · rw [lift_braiding_hom_assoc, yonedaEquiv_comp, ← h₀, ← hc]; rfl
  · rw [lift_braiding_hom_assoc, yonedaEquiv_comp, ← h₁, ← hc]; rfl
  · rw [lift_braiding_hom_assoc, yonedaEquiv_comp, ← hdeg, ← ha, ← hc]; rfl
  · rw [lift_braiding_hom_assoc, yonedaEquiv_comp, ← hdeg, ← hb, ← hc]; rfl

omit [E.Quasicategory] in
/-- The maps restricted along the first vertex map invert the operators fixing first vertices. -/
theorem invertsEdges_pre (w : ((ihom X).obj E) _⦋0⦌) :
    InvertsEdges (FixesFirst X) (homOfVertex (((pre (firstVertex X)).app E).app _ w)) := by
  intro e he
  rw [homOfVertex_pre_app_vertex, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine isInvertibleEdge_app _ ?_
  obtain ⟨x, hx⟩ := firstVertex_app_of_fixesFirst he
  rw [hx]
  exact ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

omit [E.Quasicategory] in
/-- A map on a simplex that comes from maps on `X` on the boundary inverts the operators fixing
first vertices at every vertex. -/
theorem invertsEdges_boundary {n : ℕ} (u : (∂Δ[n] : SSet.{u}) ⟶ (ihom X).obj E)
    (v : Δ[n] ⟶ (ihom (nerve X.Elements)).obj E)
    (huv : u ≫ (pre (firstVertex X)).app E = ∂Δ[n].ι ≫ v) (hn : 0 < n)
    (k : (Δ[n] : SSet.{u}) _⦋0⦌) :
    InvertsEdges (FixesFirst X) (homOfVertex (v.app _ k)) := by
  obtain ⟨z, rfl⟩ := (boundary_ι_app_bijective hn).2 k
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app huv (op ⦋0⦌)) z) ▸ invertsEdges_pre _

/-- A filling in the maps on the nerve of the category of elements gives one in the maps on `X`,
up to a homotopy that is constant on the boundary. -/
theorem exists_filling_pre {n : ℕ} (u : (∂Δ[n] : SSet.{u}) ⟶ (ihom X).obj E)
    (v : Δ[n] ⟶ (ihom (nerve X.Elements)).obj E)
    (huv : u ≫ (pre (firstVertex X)).app E = ∂Δ[n].ι ≫ v)
    (hv : ∀ k, InvertsEdges (FixesFirst X) (homOfVertex (v.app _ k))) :
    ∃ (τ : Δ[n] ⟶ (ihom X).obj E) (S : Δ[1] ⊗ Δ[n] ⟶ (ihom (nerve X.Elements)).obj E),
      ∂Δ[n].ι ≫ τ = u ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S =
          τ ≫ (pre (firstVertex X)).app E ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = v ∧
        (∀ k, ((ihom (nerve X.Elements)).obj E).IsInvertibleEdge (S.app _ (interval, deg k))) ∧
        (Δ[1] ◁ ∂Δ[n].ι) ≫ S = snd _ _ ≫ u ≫ (pre (firstVertex X)).app E := by
  obtain ⟨p, hfin, hp⟩ := exists_pair ∂Δ[n].ι (uncurry u) (uncurry v)
    (invertsFixing_uncurry v hv) (by rw [← uncurry_natural_left, ← huv, uncurry_pre_app])
  refine ⟨curry p.base, pathHom p, ?_, pathHom_zero p, ?_, isInvertibleEdge_pathHom p, ?_⟩
  · rw [← curry_natural_left]
    refine (congrArg curry ?_).trans (curry_uncurry u)
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun q : Pair X (∂Δ[n] : SSet.{u}) E => q.base.app l z) hp
  · rw [pathHom_one, hfin, curry_uncurry]
  · rw [pathHom_restrict _ hp, curry_uncurry]

/-- Two edges of maps on `X` with one class after restriction along the first vertex map have
one class. -/
theorem homMk_eq_of_homMk_map_pre_eq {w w' : ((ihom X).obj E) _⦋0⦌} (e e' : Edge w w')
    (hm : Truncated.HomotopyCategory.homMk (e.map ((pre (firstVertex X)).app E)).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map ((pre (firstVertex X)).app E)).toTruncated) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  let P := (pre (firstVertex X)).app E
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (P.app _ w)) (e.map P) (e'.map P)).2
    ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans hm))
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (n := 0)
    ![SSet.yonedaEquiv.symm e.edge, SSet.yonedaEquiv.symm e'.edge,
      SSet.yonedaEquiv.symm (Edge.id w).edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> simp [e.src_eq, e.tgt_eq, e'.src_eq, e'.tgt_eq] at hjk ⊢
    exacts [(Edge.id w).tgt_eq.symm, (Edge.id w).src_eq.symm])
  have hface : ∀ j, SSet.yonedaEquiv (boundary.ι j ≫ σ) =
      (![e.edge, e'.edge, (Edge.id w).edge] : Fin 3 → ((ihom X).obj E) _⦋1⦌) j := fun j => by
    rw [hσ]
    fin_cases j <;> exact Equiv.apply_symm_apply _ _
  have huv : σ ≫ P = ∂Δ[2].ι ≫ SSet.yonedaEquiv.symm c.simplex := by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases j
    exacts [c.d₀, c.d₁, c.d₂.trans (congrArg Edge.edge (Edge.map_id w P)).symm]
  obtain ⟨τ, -, hτ, -⟩ := exists_filling_pre σ _ huv (invertsEdges_boundary σ _ huv two_pos)
  have hf := (boundary_ι_comp_eq_iff σ τ).1 hτ
  have h := (TwoCells.nonempty_compStruct_iff (Edge.id w) e e').1
    ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) ((hf 2).trans (hface 2)) ((hf 0).trans (hface 0))
      ((hf 1).trans (hface 1))⟩
  exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.id_comp _)).symm.trans h

/-- Restriction along the first vertex map is full and faithful on homotopy categories of maps,
with the maps that invert the operators fixing first vertices as its image. -/
theorem restrict_full_faithful_essImage (X : SSet.{u}) :
    (hoFunctor.map ((pre (firstVertex X)).app E)).toFunctor.Full ∧
    (hoFunctor.map ((pre (firstVertex X)).app E)).toFunctor.Faithful ∧
    ∀ G : ((ihom (nerve X.Elements)).obj E) _⦋0⦌,
      (hoFunctor.map ((pre (firstVertex X)).app E)).toFunctor.essImage (SSet.hoObj G) ↔
      ∀ e, FixesFirst X e → E.IsInvertibleEdge ((homOfVertex G).app _ e) := by
  let P := (pre (firstVertex X)).app E
  refine ⟨⟨fun {a b} m => ?_⟩, ⟨fun {a b} m m' hm => ?_⟩, fun G => ⟨?_, fun hG => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
    obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := P.app _ w) (y := P.app _ w') m
    obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one w w'
    have huv : σ ≫ P = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge := by
      refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
      rw [Equiv.apply_symm_apply, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      fin_cases j
      · exact e.tgt_eq.trans (congrArg (P.app _) hσ₁.symm)
      · exact e.src_eq.trans (congrArg (P.app _) hσ₀.symm)
    obtain ⟨τ, S, hτ, hS₀, hS₁, -, hSc⟩ :=
      exists_filling_pre σ _ huv (invertsEdges_boundary σ _ huv one_pos)
    obtain ⟨ε, hε⟩ := exists_edge_of_boundary hτ hσ₀ hσ₁
    refine ⟨Truncated.HomotopyCategory.homMk ε.toTruncated, Eq.trans ?_ he⟩
    refine homMk_eq_of_square S (ε.map P) e ?_ ?_ ?_ ?_
    · exact (app_interval_eq hS₀).trans
        ((SSet.yonedaEquiv_comp τ P).trans (congrArg (P.app _) hε.symm))
    · exact (app_interval_eq hS₁).trans (Equiv.apply_symm_apply _ _)
    · exact app_side_eq hSc 0 |>.trans (congrArg (fun z => deg (P.app _ z)) hσ₀)
    · exact app_side_eq hSc 1 |>.trans (congrArg (fun z => deg (P.app _ z)) hσ₁)
  · obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
    obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    exact homMk_eq_of_homMk_map_pre_eq e e' hm
  · rintro ⟨Y', ⟨m⟩⟩
    obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ Y'
    exact invertsEdges_of_iso m (invertsEdges_pre w)
  · have hempty : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => by
      exact z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    obtain ⟨u⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) ((ihom X).obj E)
    have hG0 : ∀ k, (SSet.yonedaEquiv.symm G).app (op ⦋0⦌) k = G := fun k => by
      rw [SSet.yonedaEquiv_symm_zero]
      exact SSet.const_app_vertex _ _
    obtain ⟨τ, S, -, hS₀, hS₁, hinv, -⟩ := exists_filling_pre u
      (SSet.yonedaEquiv.symm G) (by ext) fun k => by
      rw [hG0]
      exact hG
    obtain ⟨ζ, hζ⟩ := exists_edge_of_homotopy hS₀ hS₁ (stdSimplex.obj₀Equiv.symm 0)
    refine ⟨SSet.hoObj (τ.app _ (stdSimplex.obj₀Equiv.symm 0)), ?_⟩
    have := (isInvertibleEdge_iff_isIso_homMk ζ).1 (hζ ▸ hinv (stdSimplex.obj₀Equiv.symm 0))
    rw [← hG0 (stdSimplex.obj₀Equiv.symm 0)]
    exact ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk ζ.toTruncated) this⟩

/-- **The first vertex map is a localisation** at the edges that fix first vertices. -/
theorem isLocalizationAt_firstVertex (X : SSet.{u}) :
    IsLocalizationAt (FixesFirst X) (firstVertex X) := by
  refine ⟨fun e he => ?_, fun E _ => restrict_full_faithful_essImage X⟩
  obtain ⟨x, hx⟩ := firstVertex_app_of_fixesFirst he
  rw [hx]
  exact ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

end CobordismGeneral.FirstVertex
