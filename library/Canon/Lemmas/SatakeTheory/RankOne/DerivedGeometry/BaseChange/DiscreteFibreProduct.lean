import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.InfinityCat.CorepresentedTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscretePiZero

/-!
# Fibre products of affine prestacks along flat maps

Let `X` be a left fibration over animated algebras corepresented over the discrete algebra `B`,
and `Y`, `P` left fibrations over it corepresented by lifts of `φ : B ⟶ A` and `ψ : B ⟶ C`.  If
`φ` is flat, `Y ×_X P` is corepresented over the discrete algebra of the pushout `D` of algebras,
by any vertex whose projections receive edges that are the two maps to `D` on `π₀`.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pullback_ofAlgebra`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  SatakeTheory.RankOne.InfinityCat MonoidalCategory CartesianMonoidalCategory CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map of resolutions of a map of algebras, as an edge of animated algebras. -/
abbrev resolvedEdge {R R' : (semifreeAlgebras k).Obj} (f : R.1 ⟶ R'.1) :
    SSet.Edge ((toAnimated k).app _ (CoherentNerve.vertexOf R))
      ((toAnimated k).app _ (CoherentNerve.vertexOf R')) :=
  (morphismEdge (homOfMap (X := R) (Y := R') f)).map (toAnimated k)

/-- The map of `π₀` of an edge. -/
@[reducible] def edgeZeroHom {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :=
  nerve.homEquiv (e.map (animatedAlgebras.piZero k))

omit [Algebra ℚ k] in
/-- The edges of maps of semifree algebras are functorial on `π₀`. -/
theorem edgeZeroHom_resolvedEdge_comp {R R' R'' : (semifreeAlgebras k).Obj} (f : R.1 ⟶ R'.1)
    (g : R'.1 ⟶ R''.1) :
    edgeZeroHom (resolvedEdge f) ≫ edgeZeroHom (resolvedEdge g) =
      edgeZeroHom (resolvedEdge (f ≫ g)) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfMap (X := R) (Y := R') f)
    (homOfMap (X := R') (Y := R'') g) (homOfMap (X := R) (Y := R'') (f ≫ g))).2
      (homOfMap_comp f g).symm
  exact nerve.homEquiv_comp
    (((t.map (ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k)).map
      (animatedAlgebras.piZero k))

variable {H : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
  (h₀ : ι₀ ≫ H = animatedAlgebras.ofAlgebraFunctor k)
  (h₁ : ι₁ ≫ H = resolvedPoints k ≫ toAnimated k)

/-- The resolved point of an algebra is the vertex of its resolution. -/
theorem resolvedPoints_app_vertex (A : CommAlgCat.{u} k) :
    (resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A) =
      (toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k A)) :=
  congrArg (fun c => (toAnimated k).app _ ((ofNerve (semifreeAlgebras k).Obj).app _ c))
    (ComposableArrows.ext₀ rfl)

/-- The resolved edge of a map is the edge of the map of resolutions. -/
theorem resolvedPoints_app_edge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (resolvedPoints k ≫ toAnimated k).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      (resolvedEdge (R := resolvedObj k A) (R' := resolvedObj k B)
        (resolutionMap ((degreeZeroAlgebras k).map f))).edge :=
  congrArg (fun c => (toAnimated k).app _ ((ofNerve (semifreeAlgebras k).Obj).app _ c))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The component at an algebra of a homotopy to the resolved points. -/
abbrev resolutionComponent (A : CommAlgCat.{u} k) :
    SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k A))) :=
  (InfinityCat.componentEdge H h₀ h₁ (nerveEquiv.symm A)).ofEq rfl (resolvedPoints_app_vertex A)

/-- The components are natural on `π₀`. -/
theorem resolutionComponent_naturality {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    edgeZeroHom (ofAlgebraEdge k f) ≫ edgeZeroHom (resolutionComponent h₀ h₁ B) =
      edgeZeroHom (resolutionComponent h₀ h₁ A) ≫ edgeZeroHom
        (resolvedEdge (R := resolvedObj k A) (R' := resolvedObj k B)
          (resolutionMap ((degreeZeroAlgebras k).map f))) := by
  let d : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k B))) :=
    (homotopyDiagonal H (nerve.edgeMk f)).ofEq
      (congrArg (fun φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm A)) h₀)
      ((congrArg (fun φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm B)) h₁).trans (resolvedPoints_app_vertex B))
  refine (homEquiv_map_comp_of_compStruct (𝟙 _) _ (homotopyUpper H (nerve.edgeMk f))
    (ofAlgebraEdge k f) (resolutionComponent h₀ h₁ B) d ?_ rfl rfl).trans
      (homEquiv_map_comp_of_compStruct (𝟙 _) _ (homotopyLower H (nerve.edgeMk f))
        (resolutionComponent h₀ h₁ A) _ d rfl ?_ rfl).symm
  · exact congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk f).edge) h₀
  · exact (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk f).edge) h₁).trans
      (resolvedPoints_app_edge f)

open CellExtension in
include h₀ h₁ in
/-- A lift of the edge of a map of algebras gives a lift of the edge of a cell extension resolving
it, from the end of the component at the source. -/
theorem exists_resolving_lift (hH : IsInvertibleTransformation H) {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p) {B A : CommAlgCat.{u} k}
    (φ : B ⟶ A) {x x₁ : X _⦋0⦌} (ε : SSet.Edge x x₁)
    (hε : p.app _ ε.edge = (resolutionComponent h₀ h₁ B).edge) {Y : SSet.{u + 1}} {g : Y ⟶ X}
    (hg : SSet.leftFibrations g) {y : Y _⦋0⦌} (hy : IsStronglyInitial y)
    (α : SSet.Edge x (g.app _ y)) (hα : p.app _ α.edge = (ofAlgebraEdge k φ).edge) :
    ∃ (E : CellExtension (resolvedObj k B).1) (q : E.total ⟶ (resolvedObj k A).1) (y' : Y _⦋0⦌),
      IsHomologyBijective q ∧ E.incl ≫ q = resolutionMap ((degreeZeroAlgebras k).map φ) ∧
      IsStronglyInitial y' ∧
      (∃ γ : SSet.Edge x₁ (g.app _ y'), p.app _ γ.edge =
        (resolvedEdge (R := resolvedObj k B) (R' := semifreeTotal E) E.incl).edge) ∧
      ∃ (a : SSet.Edge y y') (εa : SSet.Edge
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
          ((toAnimated k).app _ (CoherentNerve.vertexOf (semifreeTotal E)))),
        (g ≫ p).app _ a.edge = εa.edge ∧
          edgeZeroHom εa ≫ edgeZeroHom
              (resolvedEdge (R := semifreeTotal E) (R' := resolvedObj k A) q) =
            edgeZeroHom (resolutionComponent h₀ h₁ A) := by
  have := animatedAlgebras.quasicategory k
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨y₁, γ₁, hγ₁, e, he, hep⟩ := hp.exists_lift_along_homotopy H hH (nerve.edgeMk φ) ε
    (hε.trans (component_eq_app_σ H (nerveEquiv.symm B)).symm) α
    (hα.trans (congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk φ).edge) h₀).symm)
  replace hep : p.app _ e.edge = (resolutionComponent h₀ h₁ A).edge :=
    hep.trans (component_eq_app_σ H (nerveEquiv.symm A))
  replace hγ₁ : p.app _ γ₁.edge = (resolvedEdge (R := resolvedObj k B) (R' := resolvedObj k A)
      (resolutionMap ((degreeZeroAlgebras k).map φ))).edge :=
    hγ₁.trans ((congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk φ).edge) h₁).trans
      (resolvedPoints_app_edge φ))
  obtain ⟨y₀, f₁, hy₀, hy₀e, hf₁⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    hg hy rfl e he
  obtain ⟨E, q, hqφ, -, hq, -⟩ := exists_semifree_factorization
    (B := resolvedObj k B) (C := resolvedObj k A) (resolutionMap ((degreeZeroAlgebras k).map φ))
  let ι := resolvedEdge (R := resolvedObj k B) (R' := semifreeTotal E) E.incl
  let κ := resolvedEdge (R := semifreeTotal E) (R' := resolvedObj k A) q
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfMap (X := resolvedObj k B)
    (Y := semifreeTotal E) E.incl) (homOfMap (X := semifreeTotal E) (Y := resolvedObj k A) q)
    (homOfMap (X := resolvedObj k B) (Y := resolvedObj k A)
      (resolutionMap ((degreeZeroAlgebras k).map φ)))).2
    ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hqφ))
  let τ₀ : SSet.Edge.CompStruct ι κ (resolvedEdge (R := resolvedObj k B) (R' := resolvedObj k A)
      (resolutionMap ((degreeZeroAlgebras k).map φ))) :=
    (t.map (ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k)
  have hx₁ : p.app _ x₁ = (toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k B)) := by
    rw [← ε.tgt_eq, δ_naturality_apply, hε]
    exact (resolutionComponent h₀ h₁ B).tgt_eq
  obtain ⟨γ, hγx, hγp⟩ := SSet.leftFibrations.exists_lift_edge hp x₁ ι.edge
    (ι.src_eq.trans hx₁.symm)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle γ γ₁.edge τ₀.simplex
    (hγx.trans γ₁.src_eq.symm) (τ₀.d₂.trans hγp.symm) (τ₀.d₁.trans hγ₁.symm)
  let γ' : SSet.Edge x₁ (X.δ 0 γ) := SSet.Edge.mk γ hγx rfl
  let e₂ : SSet.Edge (X.δ 0 γ) y₁ := SSet.Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans (congrArg (X.δ 0) hτ₂))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans γ₁.tgt_eq))
  have he₂ : p.app _ e₂.edge = κ.edge :=
    (δ_naturality_apply p 0 τ).trans ((congrArg _ hτ).trans τ₀.d₀)
  have hκ : InfinityCat.IsInvertibleEdge κ :=
    isInvertibleEdge_of_edge_eq rfl
      ((IsHomologyBijective.isInvertibleEdge (X := semifreeTotal E) (Y := resolvedObj k A) hq).map
        (toAnimated k))
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e₂).2 (hp.isInvertibleEdge_of_map
    (he₂ ▸ (isInvertibleEdge_iff_edge κ).1 hκ))).nonempty_invStruct
  have hI : Nonempty I.inv.InvStruct := ⟨⟨e₂, I.invHomId, I.homInvId⟩⟩
  obtain ⟨y', f₂, hy', hy'e, hf₂⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    hg hy₀ hy₀e I.inv hI
  refine ⟨E, q, y', hq, hqφ, hy', ⟨γ'.ofEq rfl hy'e.symm, hγp⟩, ?_⟩
  have hy₁ : p.app _ y₁ = (toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k A)) := by
    rw [← e.tgt_eq, δ_naturality_apply, hep]
    exact (resolutionComponent h₀ h₁ A).tgt_eq
  have hy₂ : p.app _ (X.δ 0 γ) = (toAnimated k).app _ (CoherentNerve.vertexOf (semifreeTotal E)) :=
    by
    rw [δ_naturality_apply, hγp]
    exact ι.tgt_eq
  let ν : SSet.Edge ((toAnimated k).app _ (CoherentNerve.vertexOf (resolvedObj k A)))
      ((toAnimated k).app _ (CoherentNerve.vertexOf (semifreeTotal E))) :=
      (I.inv.map p).ofEq hy₁ hy₂
  obtain ⟨a, εa, ha, hεa⟩ := exists_edge_map_comp (g ≫ p) (animatedAlgebras.piZero k) hy f₁ f₂
    (resolutionComponent h₀ h₁ A) ν ((congrArg (p.app _) hf₁).trans hep)
    (congrArg (p.app _) hf₂)
  refine ⟨a, εa, ha, ?_⟩
  change nerve.homEquiv _ ≫ _ = _
  rw [hεa, Category.assoc, homEquiv_map_comp_of_compStruct p (animatedAlgebras.piZero k)
    I.invHomId ν κ (SSet.Edge.id _) rfl he₂
      ((σ_naturality_apply p 0 y₁).trans (congrArg _ hy₁))]
  exact (congrArg (_ ≫ ·) (homEquiv_map_id (animatedAlgebras.piZero k) _)).trans
    (Category.comp_id _)

omit [Algebra ℚ k] in
open CellExtension in
/-- An edge to the identity of a slice continues to the vertex of an arrow of the slice. -/
theorem exists_edge_arrow {U X : SSet.{u + 1}} {r : U ⟶ X} {p : X ⟶ animatedAlgebras k}
    {R M : (semifreeAlgebras k).Obj} (n : R.1 ⟶ M.1) {r₀ r₁ : U _⦋0⦌} (hr₀ : IsStronglyInitial r₀)
    (a : SSet.Edge r₀ r₁) {G : (animatedAlgebras k) _⦋0⦌}
    (εr : SSet.Edge G ((toAnimated k).app _ (CoherentNerve.vertexOf R)))
    (ha : (r ≫ p).app _ a.edge = εr.edge)
    (f : CoherentNerve.underSlice R ⟶ U) (hf : f ≫ r ≫ p = altSlice.forget _ ≫ toAnimated k)
    (e : SSet.Edge r₁ (f.app _ (altSlice.coconeVertexOf (p :=
      (SSet.const (CoherentNerve.vertexOf R) :
      (Δ[0] : SSet.{u + 1}) ⟶ _)) (SSet.const _) _ (SSet.comp_const _ _) (SSet.comp_const _ _))))
    (he : (r ≫ p).app _ e.edge = (animatedAlgebras k).σ 0 ((r ≫ p).app _ r₁))
    {v : U _⦋0⦌}
    (hv : v = f.app _ (altSlice.edgeVertex (CoherentNerve.vertexOf R)
      (morphismEdge (homOfMap (X := R) (Y := M) n)))) :
    ∃ (c : SSet.Edge r₀ v) (εc : SSet.Edge G ((toAnimated k).app _ (CoherentNerve.vertexOf M))),
      (r ≫ p).app _ c.edge = εc.edge ∧
        edgeZeroHom εc = edgeZeroHom εr ≫ edgeZeroHom (resolvedEdge (R := R) (R' := M) n) := by
  subst hv
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity (morphismEdge (homOfMap (X := R) (Y := M) n))
  have hr₁ : (r ≫ p).app _ r₁ = (toAnimated k).app _ (CoherentNerve.vertexOf R) := by
    rw [← a.tgt_eq, δ_naturality_apply, ha]
    exact εr.tgt_eq
  obtain ⟨c₁, εc₁, hc₁, hεc₁⟩ := exists_edge_map_comp (r ≫ p) (animatedAlgebras.piZero k) hr₀
    a e εr (SSet.Edge.id _) ha (he.trans (congrArg _ hr₁))
  obtain ⟨c, εc, hc', hεc⟩ := exists_edge_map_comp (r ≫ p) (animatedAlgebras.piZero k) hr₀
    c₁ (η.map f) εc₁ (resolvedEdge (R := R) (R' := M) n) hc₁
    ((congrArg (fun φ : CoherentNerve.underSlice R ⟶ animatedAlgebras k => φ.app _ η.edge) hf).trans
      (congrArg ((toAnimated k).app _) hη))
  refine ⟨c, εc, hc', hεc.trans (congrArg (· ≫ _) (hεc₁.trans ?_))⟩
  exact (congrArg (_ ≫ ·) (homEquiv_map_id (animatedAlgebras.piZero k) _)).trans
    (Category.comp_id _)

open CellExtension in
include h₀ h₁ in
/-- An edge over a map into a resolution continues, along the resolving edges, to one over the map
of algebras on `π₀`. -/
theorem exists_edge_piZero {U X W : SSet.{u + 1}} {r : U ⟶ X} {p : X ⟶ animatedAlgebras k}
    {π : W ⟶ animatedAlgebras k} (pr : W ⟶ U) (hpr : pr ≫ r ≫ p = π)
    {G D : CommAlgCat.{u} k} {R M : (semifreeAlgebras k).Obj} (qg : R.1 ⟶ (resolvedObj k G).1)
    (l : G ⟶ D) (n : R.1 ⟶ M.1) (v : M.1 ⟶ (resolvedObj k D).1)
    (hn : n ≫ v = qg ≫ resolutionMap ((degreeZeroAlgebras k).map l))
    {r₀ : U _⦋0⦌} (hr₀ : IsStronglyInitial r₀)
    (εr : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm G))
      ((toAnimated k).app _ (CoherentNerve.vertexOf R)))
    (hεr : edgeZeroHom εr ≫ edgeZeroHom (resolvedEdge (R := R) (R' := resolvedObj k G) qg) =
      edgeZeroHom (resolutionComponent h₀ h₁ G))
    {w₀ w₁ w₂ : W _⦋0⦌} (f₁ : SSet.Edge w₀ w₁) (f₂ : SSet.Edge w₁ w₂)
    (hf₁ : π.app _ f₁.edge = (resolvedEdge (R := M) (R' := resolvedObj k D) v).edge)
    (J : (resolutionComponent h₀ h₁ D).InvStruct) (hf₂ : π.app _ f₂.edge = J.inv.edge)
    (a : SSet.Edge r₀ (pr.app _ w₀))
    (εc : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm G))
      ((toAnimated k).app _ (CoherentNerve.vertexOf M)))
    (ha : (r ≫ p).app _ a.edge = εc.edge)
    (hεc : edgeZeroHom εc = edgeZeroHom εr ≫ edgeZeroHom (resolvedEdge (R := R) (R' := M) n)) :
    ∃ a' : SSet.Edge r₀ (pr.app _ w₂), (r ≫ p ≫ animatedAlgebras.piZero k).app _ a'.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k l).edge := by
  have hm : ∀ {v v' : W _⦋0⦌} (f : SSet.Edge v v'),
      (r ≫ p).app _ (f.map pr).edge = π.app _ f.edge := fun f =>
    congrArg (fun φ : W ⟶ animatedAlgebras k => φ.app _ f.edge) hpr
  obtain ⟨a', εa', ha', hεa'⟩ := exists_edge_map_comp (r ≫ p) (animatedAlgebras.piZero k) hr₀
    a (f₁.map pr) εc (resolvedEdge (R := M) (R' := resolvedObj k D) v) ha ((hm f₁).trans hf₁)
  obtain ⟨a'', εa'', ha'', hεa''⟩ := exists_edge_map_comp (r ≫ p) (animatedAlgebras.piZero k) hr₀
    a' (f₂.map pr) εa' J.inv ha' ((hm f₂).trans hf₂)
  refine ⟨a'', ?_⟩
  have hJ : edgeZeroHom (resolutionComponent h₀ h₁ D) ≫ edgeZeroHom J.inv = 𝟙 _ :=
    (nerve.homEquiv_comp (J.homInvId.map (animatedAlgebras.piZero k))).trans
      (homEquiv_map_id (animatedAlgebras.piZero k) _)
  have e : edgeZeroHom εa'' = edgeZeroHom (ofAlgebraEdge k l) := by
    change nerve.homEquiv _ = _
    rw [hεa'', hεa']
    change (edgeZeroHom εc ≫ edgeZeroHom (resolvedEdge v)) ≫ edgeZeroHom J.inv = _
    rw [hεc, Category.assoc (edgeZeroHom εr), edgeZeroHom_resolvedEdge_comp, hn,
      ← edgeZeroHom_resolvedEdge_comp (R' := resolvedObj k G), ← Category.assoc (edgeZeroHom εr),
      hεr, ← resolutionComponent_naturality h₀ h₁ l, Category.assoc, hJ, Category.comp_id]
  exact (congrArg ((animatedAlgebras.piZero k).app _) ha'').trans
    (congrArg SSet.Edge.edge (nerve.homEquiv.injective e))

omit [Algebra ℚ k] in
/-- A vertex over a discrete pushout of algebras whose projections receive, on `π₀`, the two maps
to it is strongly initial when some strongly initial vertex has this property. -/
theorem isStronglyInitial_of_piZero {W U V X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k}
    {π : W ⟶ animatedAlgebras k} (hπ : SSet.leftFibrations π) {r : U ⟶ X} {s : V ⟶ X}
    (pr : W ⟶ U) (ps : W ⟶ V) (hpr : pr ≫ r ≫ p = π) (hps : ps ≫ s ≫ p = π)
    {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C} {i : A ⟶ D} {j : C ⟶ D}
    (hD : IsPushout φ ψ i j) {r₀ : U _⦋0⦌} (hr₀ : IsStronglyInitial r₀) {s₀ : V _⦋0⦌}
    (hs₀ : IsStronglyInitial s₀)
    (hr₀p : (r ≫ p).app _ r₀ =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
    (hs₀p : (s ≫ p).app _ s₀ =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm C))
    {z z' : W _⦋0⦌} (hz : IsStronglyInitial z)
    (hzp : π.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D))
    (hz'p : π.app _ z' = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D))
    (a : SSet.Edge r₀ (pr.app _ z)) (b : SSet.Edge s₀ (ps.app _ z))
    (a' : SSet.Edge r₀ (pr.app _ z')) (b' : SSet.Edge s₀ (ps.app _ z'))
    (ha : (r ≫ p ≫ animatedAlgebras.piZero k).app _ a.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge)
    (hb : (s ≫ p ≫ animatedAlgebras.piZero k).app _ b.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k j).edge)
    (ha' : (r ≫ p ≫ animatedAlgebras.piZero k).app _ a'.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge)
    (hb' : (s ≫ p ≫ animatedAlgebras.piZero k).app _ b'.edge =
      (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k j).edge) :
    IsStronglyInitial z' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, hcn⟩ := exists_piZero_ofAlgebraFunctor_iso k
  obtain ⟨e⟩ := hz.nonempty_edge z'
  let OD := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D)
  let εe : SSet.Edge OD OD := (e.map π).ofEq hzp hz'p
  have same : ∀ {U : SSet.{u + 1}} {r : U ⟶ X} (pr : W ⟶ U) (_ : pr ≫ r ≫ p = π)
      {G : CommAlgCat.{u} k} (l : G ⟶ D) {r₀ : U _⦋0⦌} (_ : IsStronglyInitial r₀)
      (_ : (r ≫ p).app _ r₀ =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm G))
      (a₀ : SSet.Edge r₀ (pr.app _ z)) (a' : SSet.Edge r₀ (pr.app _ z'))
      (_ : (r ≫ p ≫ animatedAlgebras.piZero k).app _ a₀.edge =
        (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k l).edge)
      (_ : (r ≫ p ≫ animatedAlgebras.piZero k).app _ a'.edge =
        (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k l).edge),
      l ≫ ((c D).inv ≫ edgeZeroHom εe ≫ (c D).hom) = l := by
    intro U r pr hpr G l r₀ hr₀ hr₀p a₀ a' ha₀ ha'
    have hv : ∀ v : W _⦋0⦌, π.app _ v = OD → (r ≫ p).app _ (pr.app _ v) = OD :=
      fun v hv => (congrArg (fun φ : W ⟶ animatedAlgebras k => φ.app _ v) hpr).trans hv
    let ε₀ := (a₀.map (r ≫ p)).ofEq hr₀p (hv _ hzp)
    let ε' := (a'.map (r ≫ p)).ofEq hr₀p (hv _ hz'p)
    have k₀ : edgeZeroHom ε₀ = edgeZeroHom (ofAlgebraEdge k l) :=
      congrArg nerve.homEquiv (SSet.Edge.ext ha₀)
    have k' : edgeZeroHom ε' = edgeZeroHom (ofAlgebraEdge k l) :=
      congrArg nerve.homEquiv (SSet.Edge.ext ha')
    have hk := homEquiv_map_comp_of_isStronglyInitial (r ≫ p) (animatedAlgebras.piZero k) hr₀
      a₀ (e.map pr) a' ε₀ εe ε' rfl
      (congrArg (fun φ : W ⟶ animatedAlgebras k => φ.app _ e.edge) hpr) rfl
    rw [← cancel_epi (c G).hom, ← Category.assoc, ← hcn l, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc]
    exact congrArg (· ≫ (c D).hom) ((congrArg (· ≫ _) k₀.symm).trans (hk.trans k'))
  have hr : (c D).inv ≫ edgeZeroHom εe ≫ (c D).hom = 𝟙 D :=
    hD.hom_ext ((same pr hpr i hr₀ hr₀p a a' ha ha').trans (Category.comp_id _).symm)
      ((same ps hps j hs₀ hs₀p b b' hb hb').trans (Category.comp_id _).symm)
  have he : edgeZeroHom εe ≫ (c D).hom = (c D).hom :=
    ((Iso.inv_comp_eq _).1 hr).trans (Category.comp_id _)
  have hiso : IsIso (edgeZeroHom εe) := by
    have : IsIso (edgeZeroHom εe ≫ (c D).hom) := he.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (c D).hom
  have hinv := isInvertibleEdge_of_isIso_piZero εe
    (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)
    (ofAlgebraFunctor_mem_discreteAnimatedObjects k _) hiso
  have := hπ.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration π
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e).2
    (hπ.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge εe).1 hinv))).nonempty_invStruct
  exact hz.of_invStruct I

open CellExtension in
/-- **The fibre product of affine prestacks along a flat map is the affine of the pushout.**  It is
corepresented over the discrete algebra of the pushout, and by every vertex over it whose
projections receive edges that are the two maps to the pushout on `π₀`. -/
theorem exists_isStronglyInitial_pullback_ofAlgebra (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X Y P : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p)
    {g : Y ⟶ X} {h : P ⟶ X} (hg : SSet.leftFibrations g) (hh : SSet.leftFibrations h)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {y : Y _⦋0⦌} (hy : IsStronglyInitial y)
    {q : P _⦋0⦌} (hq : IsStronglyInitial q) {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C}
    {i : A ⟶ D} {j : C ⟶ D} (hD : IsPushout φ ψ i j) (hφ : φ.hom.toRingHom.Flat)
    (α : SSet.Edge x (g.app _ y)) (hα : p.app _ α.edge = (ofAlgebraEdge k φ).edge)
    (β : SSet.Edge x (h.app _ q)) (hβ : p.app _ β.edge = (ofAlgebraEdge k ψ).edge) :
    (∃ z : (pullback g h) _⦋0⦌, IsStronglyInitial z ∧
      (pullback.fst g h ≫ g ≫ p).app _ z =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D) ∧
      (∃ a : SSet.Edge y ((pullback.fst g h).app _ z),
        (g ≫ p ≫ animatedAlgebras.piZero k).app _ a.edge =
          (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge) ∧
      ∃ b : SSet.Edge q ((pullback.snd g h).app _ z),
        (h ≫ p ≫ animatedAlgebras.piZero k).app _ b.edge =
          (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k j).edge) ∧
      ∀ z : (pullback g h) _⦋0⦌,
        (pullback.fst g h ≫ g ≫ p).app _ z =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm D) →
        ∀ (a : SSet.Edge y ((pullback.fst g h).app _ z))
          (b : SSet.Edge q ((pullback.snd g h).app _ z)),
          (g ≫ p ≫ animatedAlgebras.piZero k).app _ a.edge =
              (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k i).edge →
            (h ≫ p ≫ animatedAlgebras.piZero k).app _ b.edge =
              (animatedAlgebras.piZero k).app _ (ofAlgebraEdge k j).edge →
            IsStronglyInitial z := by
  have := animatedAlgebras.quasicategory k
  have hDG : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := hDG
  have : ∀ U V : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom U V) :=
    fun U V => kanComplex_mapsUnderForms V.1 U.2
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  have hc : ∀ U, InfinityCat.IsInvertibleEdge (resolutionComponent h₀ h₁ U) := fun U =>
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const
        (nerveEquiv.symm U : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌))
        (𝟙 Δ[1]) ≫ H))) (component_eq_app_σ H (nerveEquiv.symm U)) (hH _)
  have hxB : p.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B) :=
    by
    rw [← α.src_eq, δ_naturality_apply, hα]
    exact (ofAlgebraEdge k φ).src_eq
  obtain ⟨x₁, ε, hx₁, hx₁p, hε⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible hp
    hx hxB (resolutionComponent h₀ h₁ B) (hc B).nonempty_invStruct
  obtain ⟨E, qa, y', hqa, hqaφ, hy', ⟨γa, hγa⟩, a₁, εa, ha₁, hεa⟩ :=
    exists_resolving_lift h₀ h₁ hH hp φ ε hε hg hy α hα
  obtain ⟨F, qb, q', hqb, hqbψ, hq', ⟨γb, hγb⟩, b₁, εb, hb₁, hεb⟩ :=
    exists_resolving_lift h₀ h₁ hH hp ψ ε hε hh hq β hβ
  obtain ⟨u, hu, hua, hub⟩ := exists_bijective_semifreePushout hD hφ hqa hqb hqaφ hqbψ
  obtain ⟨w, hw, hwa, hwb⟩ := CellExtension.exists_isStronglyInitial_pullback_restrictSlice E F
  obtain ⟨z₀, fa, fb, hz₀, hfa, hfb, hza, hzb, -, ⟨ea, hea⟩, eb, heb⟩ :=
    SSet.leftFibrations.exists_maps_isStronglyInitial_pullback_of_arrows hT hp hx₁ hx₁p hg hh
      (leftFibrations_restrictSlice_incl E) (leftFibrations_restrictSlice_incl F) hy' hq'
      (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _)
      (morphismEdge (homOfMap (X := resolvedObj k B) (Y := semifreeTotal E) E.incl))
      (morphismEdge (homOfMap (X := resolvedObj k B) (Y := semifreeTotal F) F.incl))
      (restrictSlice_identity _) (restrictSlice_identity _) γa hγa γb hγb hw
  let π := pullback.fst g h ≫ g ≫ p
  have hπ : SSet.leftFibrations π := by
    have := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (SSet.leftFibrations.fst_comp_pullback hg hh) hp
    rwa [Category.assoc] at this
  have hπ' : π = pullback.snd g h ≫ h ≫ p := pullback.condition_assoc p
  -- the edges from `y` and `q` to the projections of the fibre product
  obtain ⟨a₂, εa₂, ha₂, hεa₂⟩ := exists_edge_arrow (R := semifreeTotal E) (M := semifreePushout E F)
    (F.push E.incl).incl hy a₁ εa ha₁ fa
    (hfa.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictSlice_forget _))))
    ea hea (hza.trans (congrArg (fa.app _) hwa))
  obtain ⟨b₂, εb₂, hb₂, hεb₂⟩ := exists_edge_arrow (R := semifreeTotal F) (M := semifreePushout E F)
    (F.pushHom E.incl) hq b₁ εb hb₁ fb
    (hfb.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictSlice_forget _))))
    eb heb (hzb.trans (congrArg (fb.app _) hwb))
  -- the move to the algebra of the pushout
  let κ := resolvedEdge (R := semifreePushout E F) (R' := resolvedObj k D) u
  have hκ : InfinityCat.IsInvertibleEdge κ :=
    isInvertibleEdge_of_edge_eq rfl
      ((IsHomologyBijective.isInvertibleEdge (X := semifreePushout E F) (Y := resolvedObj k D)
        hu).map (toAnimated k))
  obtain ⟨J⟩ := (hc D).nonempty_invStruct
  have hz₀p : π.app _ z₀ = (toAnimated k).app _ (CoherentNerve.vertexOf (semifreePushout E F)) := by
    change (g ≫ p).app _ ((pullback.fst g h).app _ z₀) = _
    rw [← a₂.tgt_eq, δ_naturality_apply, ha₂]
    exact εa₂.tgt_eq
  obtain ⟨z₁, f₁, hz₁, hz₁p, hf₁⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    hπ hz₀ hz₀p κ hκ.nonempty_invStruct
  obtain ⟨z₂, f₂, hz₂, hz₂p, hf₂⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    hπ hz₁ hz₁p J.inv ⟨⟨_, J.invHomId, J.homInvId⟩⟩
  obtain ⟨a₃, ha₃⟩ := exists_edge_piZero h₀ h₁ (π := π) (R := semifreeTotal E)
    (M := semifreePushout E F) (pullback.fst g h) rfl qa i (F.push E.incl).incl u hua hy εa hεa
    f₁ f₂ hf₁ J hf₂ a₂ εa₂ ha₂ hεa₂
  obtain ⟨b₃, hb₃⟩ := exists_edge_piZero h₀ h₁ (π := π) (R := semifreeTotal F)
    (M := semifreePushout E F) (pullback.snd g h) hπ'.symm qb j (F.pushHom E.incl) u hub hq εb hεb
    f₁ f₂ hf₁ J hf₂ b₂ εb₂ hb₂ hεb₂
  have hy₀ : (g ≫ p).app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A) := by
    rw [← a₁.src_eq, δ_naturality_apply, ha₁]
    exact εa.src_eq
  have hq₀ : (h ≫ p).app _ q =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm C) := by
    rw [← b₁.src_eq, δ_naturality_apply, hb₁]
    exact εb.src_eq
  exact ⟨⟨z₂, hz₂, hz₂p, ⟨a₃, ha₃⟩, b₃, hb₃⟩, fun z hz a b ha hb =>
    isStronglyInitial_of_piZero hπ (pullback.fst g h) (pullback.snd g h) rfl hπ'.symm hD hy hq
      hy₀ hq₀ hz₂ hz₂p hz a₃ b₃ a b ha₃ hb₃ ha hb⟩

end SatakeTheory.RankOne.DerivedGeometry
