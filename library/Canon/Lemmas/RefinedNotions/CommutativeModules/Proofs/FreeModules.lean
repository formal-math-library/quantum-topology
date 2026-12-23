import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionAdjunction
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.TrivialTransport
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.UniversalTransport
import Canon.Lemmas.RefinedNotions.ModuleComparison.VerticalEdges

/-!
# Free modules over a commutative algebra

Let `C` be a symmetric monoidal infinity-category with geometric realisations that the tensor
product preserves in each variable, and `A` a commutative algebra.  An arrow `x ⟶ U m` to the
underlying object of a module is universal for the functor `U` that forgets the action if the
composite `A ⊗ x ⟶ A ⊗ U m ⟶ U m` is invertible (compare Lurie, *Higher algebra*,
Corollary 4.2.4.8).

## Main results

* `RefinedNotions.isUniversalArrow_of_isFreeModuleEdge`
* `RefinedNotions.isUniversalArrow_moduleForget`: the criterion in terms of squares of edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.commutativeModules InfinityCat.Operators AdditionalLemmas
open InfinityCat.LocalizationExistence (pairEdge)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace RefinedNotions

section

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A : (commutativeAlgebras C.proj) _⦋0⦌}
  {x : (underlying C.proj : SSet.{u}) _⦋0⦌}

variable (A x) in
/-- **Free modules exist**: the transport of an object from a trivial algebra. -/
theorem exists_isUniversalArrow_isFreeModuleEdge (h : HasTransports C.proj) :
    ∃ (m : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌)
      (e : Edge x ((moduleForget C.proj A).app _ m)),
      IsUniversalArrow (moduleForget C.proj A) e ∧
        IsFreeModuleEdge ((toAllModules A).app _ m) e.edge.1 := by
  obtain ⟨A₀, hA₀⟩ := FurtherNotions.exists_trivialAlgebra C
  obtain ⟨f⟩ := (ComplementaryLemmas.isStronglyInitial_of_isCoCartesianEdge hA₀).nonempty_edge A
  -- the object as a module over the trivial algebra
  obtain ⟨m₀, rfl⟩ : ∃ m₀, (moduleForget C.proj A₀).app _ m₀ = x := by
    have := FurtherNotions.trivialFibrations_moduleForget (hA₀ (NFin.fold 0).edge)
      (Limits.initial.to (Δ[0] : SSet.{u})) (.infer_property _)
    have sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (moduleForget C.proj A₀)
      (SSet.const x : Δ[0] ⟶ _) := ⟨Limits.initial.hom_ext _ _⟩
    exact ⟨sq.lift.app _ (stdSimplex.obj₀Equiv.symm 0),
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) _).trans
        (SSet.const_app_vertex _ _)⟩
  -- its transport
  let S : SSet.{u} := (InfinityCat.operadAlgebras (𝟙 NFin.{u}) C.proj : SSet.{u})
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨ε, hεs, hεp, hεt⟩ := exists_lift_isTransport h m₀.1.1
    ((f.edge, NFin.{u}.σ 0 (NFin.pt 1)) : (S ⊗ NFin.{u}) _⦋1⦌) (Prod.ext
      (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 m₀.1.2).symm)
      ((δ_comp_σ_succ_apply (0 : Fin 1) _).trans ((vertex_mem_fibre_iff _ _ _).1 m₀.2).symm))
  have hεa : (toAlgebras C.proj).app _ ε = f.edge := congrArg Prod.fst hεp
  have hεn : (toFinPointed C.proj).app _ ε = NFin.{u}.σ 0 (NFin.pt 1) := congrArg Prod.snd hεp
  let m : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌ :=
    ⟨⟨(commutativeModules C.proj).δ 0 ε, (vertex_mem_fibre_iff _ _ _).2
      ((δ_naturality_apply _ 0 ε).trans ((congrArg _ hεa).trans f.tgt_eq))⟩,
      (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply (toFinPointed C.proj) 0 ε).trans
        ((congrArg _ hεn).trans (δ_comp_σ_self_apply (0 : Fin 1) _)))⟩
  let η : Edge ((toAllModules A₀).app _ m₀) ((toAllModules A).app _ m) :=
    Edge.mk ⟨ε, mem_fibre_of_app_eq (SimplexCategory.σ 0) hεn⟩ (Subtype.ext hεs) rfl
  have hu := isUniversalArrow_map_allForget hA₀ η (IsCoCartesianEdge.of_isPullback
    (FurtherTheory.isPullback_fibre_toAlgebras C.proj) (isCoCartesianEdge_of_isTransport h ε hεt))
  have h₁ : ((pairEdge (Edge.id (nerveEquiv.symm oneArrow)) η).map (moduleValues C)).edge =
      (η.map allForget).edge.1 := app_oneArrow η.edge
  have h₂ := commutativeModulesOver.hasFreeAction_of_isTransport f hA₀ η
      ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
        (hεn.trans (ComposableArrows.ext₁ rfl rfl rfl))))
      ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hεa)) h hεt
  have h₃ : IsFreeModuleEdge ((toAllModules A).app _ m) (η.map allForget).edge.1 := ⟨_, _, h₁, h₂⟩
  exact ⟨m, η.map allForget, hu, h₃⟩

/-- **An edge that makes a module free is a universal arrow** for the functor that forgets the
action: it differs from the universal one by an invertible map of modules. -/
theorem isUniversalArrow_of_isFreeModuleEdge (h : HasTransports C.proj)
    {m : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌}
    (e : Edge x ((moduleForget C.proj A).app _ m))
    (he : IsFreeModuleEdge ((toAllModules A).app _ m) e.edge.1) :
    IsUniversalArrow (moduleForget C.proj A) e := by
  have := C.isSymmetricMonoidal
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  have := commutativeModules.quasicategory_underlying C.proj A
  obtain ⟨m', e', hu, x₁, e₁, he₁, hf₁⟩ := exists_isUniversalArrow_isFreeModuleEdge A x h
  obtain ⟨k, ⟨s⟩⟩ := hu.exists_compStruct e
  refine hu.of_isInvertibleEdge k (FurtherTheory.isConservative_moduleForget A k ?_) s
  obtain ⟨x₂, e₂, he₂, hf₂⟩ := he
  obtain rfl : x.1 = x₁ := (congrArg Subtype.val e'.src_eq).symm.trans
    ((congrArg (C.total.δ 1) he₁.symm).trans e₁.src_eq)
  obtain rfl : x.1 = x₂ := (congrArg Subtype.val e.src_eq).symm.trans
    ((congrArg (C.total.δ 1) he₂.symm).trans e₂.src_eq)
  let k' := k.map (toAllModules A)
  have hk₀ : ((pairEdge (Edge.id (nerveEquiv.symm oneArrow)) k').map (moduleValues C)).edge =
      (k.map (moduleForget C.proj A)).edge.1 := app_oneArrow k'.edge
  have hk : HomotopyCategory.homMk e₁.toTruncated ≫ moduleComponent oneArrow k' =
      HomotopyCategory.homMk e₂.toTruncated := by
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
      (e₁₂ := (pairEdge (Edge.id (nerveEquiv.symm oneArrow)) k').map (moduleValues C))
      s.simplex.1 ?_ ?_ ?_).toTruncated
    · exact (congrArg Subtype.val s.d₂).trans he₁.symm
    · exact (congrArg Subtype.val s.d₀).trans hk₀.symm
    · exact (congrArg Subtype.val s.d₁).trans he₂.symm
  -- the component at the algebra is an identity
  have hn : IsIso (moduleComponent nullArrow k') := by
    refine (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.id ((algebraObject C).app _ A)) ?_ (isInvertibleEdge_id _))
    exact ((app_nullArrow k'.edge).trans ((congrArg _ (eq_σ_of_mem_fibre k.edge.1.2)).trans
      (SSet.σ_naturality_apply (algebraObject C) 0 A))).symm
  have hi : IsIso (moduleComponent oneArrow k') := hf₁.isIso (isOperatorCategory_homotopyIndex C)
    (isStronglyCocartesian_moduleMap algebraArrow (isInert_rho 0) _)
    (isStronglyCocartesian_moduleMap moduleArrow (isInert_rho 1) _) hn
    (isHomLift_moduleComponent nullArrow k') (isHomLift_moduleComponent oneArrow k')
    (moduleMap_component algebraArrow k') (moduleMap_component moduleArrow k')
    (moduleMap_component actionArrow k') (by rwa [hk])
  have hi' := isInvertibleEdge_of_edge_eq (f' := Edge.mk' ((commutativeModules.forget C.proj).app _
    k'.edge.1)) hk₀ ((isInvertibleEdge_iff_isIso_class _).2 hi)
  have := isInvertibleEdge_map_allForget k' hi'
  exact this

/-- The corners of a square of edges. -/
theorem IsEdgeSquare.corners {X : SSet.{u}} {e b a c : X _⦋1⦌} (h : IsEdgeSquare e b a c) :
    X.δ 0 e = X.δ 1 b ∧ X.δ 1 a = X.δ 1 e ∧ X.δ 1 c = X.δ 0 a ∧ X.δ 0 c = X.δ 0 b := by
  obtain ⟨t, t', rfl, rfl, h₁, rfl, rfl⟩ := h
  refine ⟨δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t, ?_,
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t').symm, ?_⟩
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) t').symm.trans
      ((congrArg (X.δ 1) h₁).trans (δ_comp_δ_self_apply (i := (1 : Fin 2)) t))
  · exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t').trans
      ((congrArg (X.δ 0) h₁).trans (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm)

/-- A module is free on an edge `e` if an edge `v` over `⟨2⟩` has an invertible first component,
the second component `e`, and with the action an invertible composite, up to coCartesian edges. -/
theorem isFreeModuleEdge_of_isEdgeSquare {N : (allModules C : SSet.{u}) _⦋0⦌} {v e : C.total _⦋1⦌}
    (hv : C.proj.app _ v = NFin.{u}.σ 0 (NFin.pt 2))
    (h₀ : ∃ (b a : C.total _⦋1⦌) (y z : C.total _⦋0⦌) (r : Edge y z), IsEdgeSquare v b a r.edge ∧
      IsInvertibleEdge r ∧ IsCoCartesianEdge C.proj a ∧ IsCoCartesianEdge C.proj b ∧
        C.proj.app _ b = (NFin.rho 2 0).edge)
    (h₁ : ∃ a : C.total _⦋1⦌, IsEdgeSquare v ((pairEdge (nerve.edgeMk moduleArrow) (Edge.id N)).map
      (moduleValues C)).edge a e ∧ IsCoCartesianEdge C.proj a ∧
        C.proj.app _ a = (NFin.rho 2 1).edge)
    (h₂ : ∃ (a : C.total _⦋1⦌) (y z : C.total _⦋0⦌) (r : Edge y z), IsEdgeSquare v
      ((pairEdge (nerve.edgeMk actionArrow) (Edge.id N)).map (moduleValues C)).edge a r.edge ∧
        IsInvertibleEdge r ∧ IsCoCartesianEdge C.proj a) : IsFreeModuleEdge N e := by
  obtain ⟨a₁, s₁, ha₁, ha₁p⟩ := h₁
  let p₁ := (pairEdge (nerve.edgeMk moduleArrow) (Edge.id N)).map (moduleValues C)
  let μ := (pairEdge (nerve.edgeMk actionArrow) (Edge.id N)).map (moduleValues C)
  let v' : Edge (C.total.δ 1 v) ((moduleValues C).app _ (nerveEquiv.symm secondArrow, N)) :=
    Edge.mk v rfl (s₁.corners.1.trans p₁.src_eq)
  let a₁' : Edge (C.total.δ 1 v) (C.total.δ 0 a₁) := Edge.mk a₁ s₁.corners.2.1 rfl
  let e' : Edge (C.total.δ 0 a₁) ((moduleValues C).app _ (nerveEquiv.symm oneArrow, N)) :=
    Edge.mk e s₁.corners.2.2.1 (s₁.corners.2.2.2.trans p₁.tgt_eq)
  refine ⟨_, e', rfl, _, HomotopyCategory.homMk v'.toTruncated,
    HomotopyCategory.homMk a₁'.toTruncated, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, a, y, z, r, s, hr, ha, hb, hbp⟩ := h₀
    let b' : Edge ((moduleValues C).app _ (nerveEquiv.symm secondArrow, N)) z :=
      Edge.mk b (s.corners.1.symm.trans v'.tgt_eq) (s.corners.2.2.2.symm.trans r.tgt_eq)
    let a' : Edge (C.total.δ 1 v) y :=
      Edge.mk a s.corners.2.1 (s.corners.2.2.1.symm.trans r.src_eq)
    have := (isInvertibleEdge_iff_isIso_class _).1 hr
    have hu := (isUniversalArrow_edgeClass C (e := a') ha).comp
      (isUniversalArrow_of_isIso (HomotopyCategory.homMk r.toTruncated))
    exact isStronglyCocartesian_comp_of_comp
      (isHomLift_homMk (projNerve C) v' _ (hv.trans (ComposableArrows.ext₁ rfl rfl rfl)))
      (IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) (e := b') hb _ hbp)
      (isStronglyCocartesian_moduleMap algebraArrow (isInert_rho 0) N)
      (((isEdgeSquare_iff v' b' a' r).1 s).symm ▸ hu)
  · exact IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) (e := a₁') ha₁ _ ha₁p
  · exact (isEdgeSquare_iff v' p₁ a₁' e').1 s₁
  · obtain ⟨a, y, z, r, s, hr, ha⟩ := h₂
    let a' : Edge (C.total.δ 1 v) y :=
      Edge.mk a s.corners.2.1 (s.corners.2.2.1.symm.trans r.src_eq)
    let r' : Edge y ((moduleValues C).app _ (nerveEquiv.symm oneArrow, N)) :=
      Edge.mk r.edge r.src_eq (s.corners.2.2.2.trans μ.tgt_eq)
    have := (isInvertibleEdge_iff_isIso_class r').1 (isInvertibleEdge_of_edge_eq (f := r) rfl hr)
    have hu := (isUniversalArrow_edgeClass C (e := a') ha).comp
      (isUniversalArrow_of_isIso (HomotopyCategory.homMk r'.toTruncated))
    exact ((isEdgeSquare_iff v' μ a' r').1 s).symm ▸ hu

end

/-- A square from a semi-inert map to the identity of `⟨1⟩`, over this identity, is an arrow between
semi-inert maps out of `⟨1⟩`. -/
theorem exists_eq_arrows {n : ℕ} {φ : FinPtd.of.{u} n ⟶ FinPtd.of 1}
    {s : semiInertArrows.{u} _⦋1⦌}
    (hsrc : semiInertArrows.source.app _ s = NFin.{u}.σ 0 (NFin.pt 1))
    (htgt : semiInertArrows.target.app _ s = (nerve.edgeMk φ).edge)
    (hs₀ : semiInertArrows.{u}.δ 0 s = semiInertArrows.diagonal.app _ (NFin.pt 1)) :
    ∃ (i : FinPtd.of.{u} 1 ⟶ FinPtd.of n) (hi : FinPtd.IsSemiInert i) (w : i ≫ φ = 𝟙 _),
      s = (SemiInertFrom.arrows 1).app _ (nerve.edgeMk
        (SemiInertFrom.homMk φ w : SemiInertFrom.mk i hi ⟶ oneArrow)).edge := by
  obtain ⟨⟨⟨l, r, i⟩, hi⟩, b, g, rfl⟩ := ComposableArrows.mk₁_surjective s
  obtain rfl : b = ⟨Arrow.mk (𝟙 (FinPtd.of 1)), FinPtd.isSemiInert_id _⟩ :=
    congrArg (fun F : ComposableArrows FinPtd.SemiInertArrow.{u} 0 => F.obj 0) hs₀
  obtain rfl : l = FinPtd.of 1 :=
    congrArg (fun F : ComposableArrows FinPtd.{u} 1 => F.obj 0) hsrc
  obtain rfl : r = FinPtd.of n :=
    congrArg (fun F : ComposableArrows FinPtd.{u} 1 => F.obj 0) htgt
  have hl : g.hom.left = 𝟙 _ := Arrow.mk_injective _ _
    (congrArg (ComposableArrows.arrowEquiv (C := FinPtd.{u})) hsrc)
  have hr : g.hom.right = φ := Arrow.mk_injective _ _
    (congrArg (ComposableArrows.arrowEquiv (C := FinPtd.{u})) htgt)
  have w : i ≫ φ = 𝟙 _ := by
    have := g.hom.w
    rw [hl, hr] at this
    exact this.symm.trans (Category.id_comp _)
  exact ⟨i, hi, w, ComposableArrows.arrowEquiv.injective (congrArg Arrow.mk
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (hl.trans rfl) hr)))⟩

/-- The two squares from the map onto the second point of `⟨2⟩` to the identity of `⟨1⟩`. -/
theorem eq_moduleArrow_and_actionArrow {s t : semiInertArrows.{u} _⦋1⦌}
    (hst : semiInertArrows.{u}.δ 1 s = semiInertArrows.{u}.δ 1 t)
    (hs : semiInertArrows.target.app _ s = (NFin.rho 2 1).edge)
    (ht : semiInertArrows.target.app _ t = (NFin.fold 2).edge)
    (hs₀ : semiInertArrows.{u}.δ 0 s = semiInertArrows.diagonal.app _ (NFin.pt 1))
    (ht₀ : semiInertArrows.{u}.δ 0 t = semiInertArrows.diagonal.app _ (NFin.pt 1))
    (hs₁ : semiInertArrows.source.app _ s = NFin.{u}.σ 0 (NFin.pt 1))
    (ht₁ : semiInertArrows.source.app _ t = NFin.{u}.σ 0 (NFin.pt 1)) :
    s = (SemiInertFrom.arrows 1).app _ (nerve.edgeMk moduleArrow).edge ∧
      t = (SemiInertFrom.arrows 1).app _ (nerve.edgeMk actionArrow).edge := by
  obtain ⟨i, hi, w, rfl⟩ := exists_eq_arrows hs₁ hs hs₀
  obtain ⟨i', hi', w', rfl⟩ := exists_eq_arrows ht₁ ht ht₀
  obtain rfl : i = i' := Arrow.mk_injective _ _ (congrArg
    (fun F : ComposableArrows FinPtd.SemiInertArrow.{u} 0 => (F.obj 0).obj) hst)
  obtain rfl : i = fun _ => some (1 : Fin 2) := funext fun j : Fin 1 => by
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 (congrFun w j)
    exact hz.trans (congrArg some (commutativeModulesOver.eq_of_rho.{u} h))
  exact ⟨rfl, rfl⟩

/-- **An arrow to the underlying object of a module with invertible action is universal.**  The edge
`v` from `(A, x)` to `(A, U m)` has an invertible first component and the second component `e`, and
`A ⊗ x ⟶ A ⊗ U m ⟶ U m` is invertible. -/
theorem isUniversalArrow_moduleForget {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    {x : (underlying q : SSet.{u}) _⦋0⦌}
    {m : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (e : Edge x ((moduleForget q A).app _ m)) {s t : semiInertArrows.{u} _⦋1⦌}
    (hst : semiInertArrows.{u}.δ 1 s = semiInertArrows.{u}.δ 1 t)
    (hs : semiInertArrows.target.app _ s = (NFin.rho 2 1).edge)
    (ht : semiInertArrows.target.app _ t = (NFin.fold 2).edge)
    (hs₀ : semiInertArrows.{u}.δ 0 s = semiInertArrows.diagonal.app _ (NFin.pt 1))
    (ht₀ : semiInertArrows.{u}.δ 0 t = semiInertArrows.diagonal.app _ (NFin.pt 1))
    (hsm : (toFinPointed q).app _ ((commutativeModules q).σ 0 m.1.1) =
      semiInertArrows.source.app _ s)
    (htm : (toFinPointed q).app _ ((commutativeModules q).σ 0 m.1.1) =
      semiInertArrows.source.app _ t)
    {v : C _⦋1⦌} (hv : q.app _ v = NFin.{u}.σ 0 (NFin.pt 2))
    (h₀ : ∃ (b a : C _⦋1⦌) (y z : C _⦋0⦌) (r : Edge y z), IsEdgeSquare v b a r.edge ∧
      IsInvertibleEdge r ∧ IsCoCartesianEdge q a ∧ IsCoCartesianEdge q b ∧
        q.app _ b = (NFin.rho 2 0).edge)
    (h₁ : ∃ a : C _⦋1⦌,
      IsEdgeSquare v (value ((commutativeModules q).σ 0 m.1.1) s hsm) a e.edge.1 ∧
        IsCoCartesianEdge q a ∧ q.app _ a = (NFin.rho 2 1).edge)
    (h₂ : ∃ (a : C _⦋1⦌) (y z : C _⦋0⦌) (r : Edge y z),
      IsEdgeSquare v (value ((commutativeModules q).σ 0 m.1.1) t htm) a r.edge ∧
        IsInvertibleEdge r ∧ IsCoCartesianEdge q a) : IsUniversalArrow (moduleForget q A) e := by
  have hm : (toFinPointed q).app _ ((commutativeModules q).σ 0 m.1.1) = NFin.{u}.σ 0 (NFin.pt 1) :=
    (SSet.σ_naturality_apply (toFinPointed q) 0 m.1.1).trans
      (congrArg (NFin.{u}.σ 0) ((vertex_mem_fibre_iff _ _ _).1 m.2))
  obtain ⟨rfl, rfl⟩ := eq_moduleArrow_and_actionArrow hst hs ht hs₀ ht₀ (hsm.symm.trans hm)
    (htm.symm.trans hm)
  let D : SymmetricMonoidalInfinityCategory.{u} := ⟨C, q, ‹_›⟩
  exact isUniversalArrow_of_isFreeModuleEdge (C := D) (commutativeModules.hasTransports hq) e
    (isFreeModuleEdge_of_isEdgeSquare (C := D) hv h₀ h₁ h₂)

end RefinedNotions
