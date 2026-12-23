import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Levels
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Classifications are Segal spaces

The pinned maps out of a simplex restrict by a trivial fibration onto the composable pairs of
pinned maps, as the union of a front and a back face is inner anodyne in the simplex, and the
evaluations at vertices are Kan fibrations. So the classification of a quasicategory relative to
a Kan complex of objects in its core is a Segal space.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {P Q L C Z : SSet.{u}} (f : P ⟶ L) (g : Q ⟶ L)

/-- Maps out of two simplicial sets with a factor glue over the union of their images, if they
agree where the images do. -/
theorem exists_desc_sup_range [Mono f] [Mono g] (φ : P ⊗ C ⟶ Z) (ψ : Q ⊗ C ⟶ Z)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (a : P.obj m) (b : Q.obj m) (c : C.obj m),
      f.app m a = g.app m b → φ.app m (a, c) = ψ.app m (b, c)) :
    ∃ χ : ((Subcomplex.range f ⊔ Subcomplex.range g : L.Subcomplex) : SSet.{u}) ⊗ C ⟶ Z,
      (∀ (m : SimplexCategoryᵒᵖ) (a : P.obj m) (c : C.obj m),
        χ.app m (⟨f.app m a, Or.inl ⟨a, rfl⟩⟩, c) = φ.app m (a, c)) ∧
      ∀ (m : SimplexCategoryᵒᵖ) (b : Q.obj m) (c : C.obj m),
        χ.app m (⟨g.app m b, Or.inr ⟨b, rfl⟩⟩, c) = ψ.app m (b, c) := by
  classical
  let χ₀ : ∀ m, (((Subcomplex.range f ⊔ Subcomplex.range g : L.Subcomplex) : SSet.{u}) ⊗ C).obj m →
      Z.obj m := fun m x ↦
    if hx : ∃ a, f.app m a = x.1.1 then φ.app m (hx.choose, x.2)
    else ψ.app m ((x.1.2.resolve_left hx).choose, x.2)
  have h₁ : ∀ m a (c : C.obj m) hm, χ₀ m (⟨f.app m a, hm⟩, c) = φ.app m (a, c) := fun m a c hm ↦ by
    have hx : ∃ a', f.app m a' = f.app m a := ⟨a, rfl⟩
    simp only [χ₀, dif_pos hx]
    rw [injective_of_mono (f.app m) hx.choose_spec]
  have h₂ : ∀ m b (c : C.obj m) hm, χ₀ m (⟨g.app m b, hm⟩, c) = ψ.app m (b, c) := fun m b c hm ↦ by
    by_cases hx : ∃ a', f.app m a' = g.app m b
    · simp only [χ₀, dif_pos hx]
      exact h m _ b c hx.choose_spec
    · simp only [χ₀, dif_neg hx]
      rw [injective_of_mono (g.app m)
        (Or.resolve_left (a := ∃ a', f.app m a' = g.app m b) hm hx).choose_spec]
  refine ⟨{ app := fun m ↦ ↾(χ₀ m)
            naturality := fun m m' t ↦ ?_ }, fun m a c ↦ h₁ m a c _, fun m b c ↦ h₂ m b c _⟩
  ext ⟨⟨x, hx⟩, c⟩
  rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change χ₀ m' (⟨L.map t (f.app m a), _⟩, C.map t c) = Z.map t (χ₀ m (⟨f.app m a, _⟩, c))
    rw [h₁ m a c (Or.inl ⟨a, rfl⟩)]
    simp only [← NatTrans.naturality_apply f]
    rw [h₁ m' _ _ (Or.inl ⟨_, rfl⟩)]
    exact NatTrans.naturality_apply φ t ((a, c) : (P ⊗ C).obj m)
  · change χ₀ m' (⟨L.map t (g.app m b), _⟩, C.map t c) = Z.map t (χ₀ m (⟨g.app m b, _⟩, c))
    rw [h₂ m b c (Or.inr ⟨b, rfl⟩)]
    simp only [← NatTrans.naturality_apply g]
    rw [h₂ m' _ _ (Or.inr ⟨_, rfl⟩)]
    exact NatTrans.naturality_apply ψ t ((b, c) : (Q ⊗ C).obj m)

/-- Maps out of two simplicial sets and a map on a subcomplex, compatible with each other, extend
together if the union of the two images is inner anodyne. -/
theorem exists_extension_sup_range [Mono f] [Mono g] [Quasicategory Z]
    (hfg : innerAnodyneExtensions (Subcomplex.range f ⊔ Subcomplex.range g : L.Subcomplex).ι)
    (K : C.Subcomplex) (U : L ⊗ (K : SSet.{u}) ⟶ Z) (φ : P ⊗ C ⟶ Z) (ψ : Q ⊗ C ⟶ Z)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (a : P.obj m) (b : Q.obj m) (c : C.obj m),
      f.app m a = g.app m b → φ.app m (a, c) = ψ.app m (b, c))
    (hU₁ : f ▷ (K : SSet.{u}) ≫ U = P ◁ K.ι ≫ φ) (hU₂ : g ▷ (K : SSet.{u}) ≫ U = Q ◁ K.ι ≫ ψ) :
    ∃ G : L ⊗ C ⟶ Z, L ◁ K.ι ≫ G = U ∧ f ▷ C ≫ G = φ ∧ g ▷ C ≫ G = ψ := by
  obtain ⟨χ, hχ₁, hχ₂⟩ := exists_desc_sup_range f g φ ψ h
  let A : L.Subcomplex := Subcomplex.range f ⊔ Subcomplex.range g
  have po := Subcomplex.unionProd.isPushout A K
  have w : A.ι ▷ _ ≫ U = _ ◁ K.ι ≫ χ := by
    refine SSet.hom_ext fun k ↦ ?_
    ext ⟨⟨x, hx⟩, y⟩
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hU₁ k)
        ((a, y) : (P ⊗ (K : SSet.{u})).obj k)).trans (hχ₁ k a y.1).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hU₂ k)
        ((b, y) : (Q ⊗ (K : SSet.{u})).obj k)).trans (hχ₂ k b y.1).symm
  have sq : CommSq (po.desc U χ w) (A.unionProd K).ι (terminal.from Z) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have := innerAnodyneExtensions_unionProd_ι' A K hfg (terminal.from Z)
    (by rw [← innerFibration_iff]; infer_instance)
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc (S := A), sq.fac_left, po.inl_desc]
  · refine SSet.hom_ext fun k ↦ ?_
    ext ⟨a, c⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left k)
      ⟨(_, c), Or.inr ⟨Or.inl ⟨a, rfl⟩, trivial⟩⟩).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (po.inr_desc _ _ w) k)
      ((⟨_, Or.inl ⟨a, rfl⟩⟩, c) : ((A : SSet.{u}) ⊗ C).obj k)).trans (hχ₁ k a c)
  · refine SSet.hom_ext fun k ↦ ?_
    ext ⟨b, c⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left k)
      ⟨(_, c), Or.inr ⟨Or.inr ⟨b, rfl⟩, trivial⟩⟩).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (po.inr_desc _ _ w) k)
      ((⟨_, Or.inr ⟨b, rfl⟩⟩, c) : ((A : SSet.{u}) ⊗ C).obj k)).trans (hχ₂ k b c)

end SSet

namespace Canon

/-- A simplicial object in Kan complexes whose vertex maps are Kan fibrations and whose maps onto
composable pairs are trivial fibrations is a Segal space. -/
theorem SimplicialSpace.isSegalSpace_of_rlp_spineMap (X : SimplicialSpace.{u})
    (hK : ∀ a, SSet.KanComplex (X.obj a))
    (hf : ∀ (m : ℕ) (i : Fin (m + 1)), Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op))
    (hs : ∀ m l, (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X m l)) :
    X.IsSegalSpace := by
  refine ⟨hK, fun m l ↦ ?_⟩
  have := hK
  have := hf m (Fin.last m)
  have := hf l 0
  let f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
  let g := X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op
  have key := isWeakEquivalence_pullback_lift f g (IsPullback.of_hasPullback f g)
  have e : homotopyFiberProduct.lift (f := f) (g := g) (X.map (frontIncl m l).op)
      (X.map (backIncl m l).op) (X.map_frontIncl_last m l) =
      spineMap X m l ≫ homotopyFiberProduct.lift (pullback.fst f g) (pullback.snd f g)
        pullback.condition := by
    apply SSet.hom_ext
    intro k
    ext x
    have h₁ := (pullback.lift_fst (X.map (frontIncl m l).op) (X.map (backIncl m l).op)
      (X.map_frontIncl_last m l) : spineMap X m l ≫ pullback.fst f g = _)
    have h₂ := (pullback.lift_snd (X.map (frontIncl m l).op) (X.map (backIncl m l).op)
      (X.map_frontIncl_last m l) : spineMap X m l ≫ pullback.snd f g = _)
    refine HomotopyFiberProductSimplex.ext
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) x).symm)
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ k) x).symm) ?_
    exact congrArg (fun y ↦ CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm (f.app k y))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) x).symm
  unfold IsHomotopyPullback
  rw [e, IsWeakEquivalence.comp_iff_left key]
  exact IsWeakEquivalence.of_rlp (hs m l)

variable {S C D : SSet.{u}} {T : S.Subcomplex} {a b : SimplexCategory}

/-- A family of pinned maps out of a simplex as a map out of a product. -/
noncomputable def pinnedUncurry (w : C ⟶ (pinnedDiagram T).obj (op a)) :
    SSet.stdSimplex.{u}.obj a ⊗ C ⟶ S :=
  uncurry ((show C ⟶ (pinnedMaps T (SSet.stdSimplex.obj a) : SSet.{u}) from w) ≫
    (pinnedMaps T (SSet.stdSimplex.obj a)).ι)

theorem pinnedUncurry_comp (f : D ⟶ C) (w : C ⟶ (pinnedDiagram T).obj (op a)) :
    pinnedUncurry (f ≫ w) = _ ◁ f ≫ pinnedUncurry w :=
  (congrArg uncurry (Category.assoc _ _ _)).trans (uncurry_natural_left _ _)

theorem pinnedUncurry_map (θ : a ⟶ b) (w : C ⟶ (pinnedDiagram T).obj (op b)) :
    pinnedUncurry (w ≫ (pinnedDiagram T).map θ.op) =
      SSet.stdSimplex.map θ ▷ C ≫ pinnedUncurry w := by
  rw [pinnedUncurry, pinnedUncurry, ← uncurry_pre_app]
  rfl

theorem pinnedUncurry_injective :
    Function.Injective (pinnedUncurry (C := C) (T := T) (a := a)) := fun _ _ h ↦
  (cancel_mono (pinnedMaps T (SSet.stdSimplex.obj a)).ι).1 (uncurry_injective h)

theorem pinnedUncurry_vertex_mem (w : C ⟶ (pinnedDiagram T).obj (op a))
    (p : (SSet.stdSimplex.{u}.obj a) _⦋0⦌) :
    SSet.Subcomplex.range (lift (SSet.const p) (𝟙 C) ≫ pinnedUncurry w) ≤ T := by
  refine (range_le_pinnedMaps_iff T _).1 ?_ p
  rintro k _ ⟨c, rfl⟩
  exact ((show C ⟶ (pinnedMaps T (SSet.stdSimplex.obj a) : SSet.{u}) from w).app k c).2

/-- Maps out of a product with vertices in the objects are families of pinned maps. -/
theorem exists_pinnedUncurry_eq (G : SSet.stdSimplex.{u}.obj a ⊗ C ⟶ S)
    (h : ∀ p, SSet.Subcomplex.range (lift (SSet.const p) (𝟙 C) ≫ G) ≤ T) :
    ∃ w : C ⟶ (pinnedDiagram T).obj (op a), pinnedUncurry w = G := by
  refine ⟨SSet.Subcomplex.lift (curry G)
    ((range_le_pinnedMaps_iff T _).2 fun p ↦ by rw [uncurry_curry]; exact h p), ?_⟩
  exact (congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (uncurry_curry _)

/-- Reindexing pinned maps and evaluating is evaluating at the image. -/
theorem pinnedDiagram_map_evalPinned {a b : SimplexCategory} (θ : a ⟶ b)
    (p : (SSet.stdSimplex.{u}.obj a) _⦋0⦌) :
    (pinnedDiagram T).map θ.op ≫ evalPinned T p =
      evalPinned T ((SSet.stdSimplex.map θ).app _ p) := by
  refine (cancel_mono T.ι).1 ?_
  show ((pinnedDiagram T).map θ.op ≫ (pinnedMaps T _).ι) ≫ evalVertex p S =
    (pinnedMaps T _).ι ≫ evalVertex _ S
  exact (Category.assoc _ _ _).trans (congrArg ((pinnedMaps T _).ι ≫ ·) (pre_evalVertex _ _ _))

/-- At the point the pinned maps are the objects. -/
instance isIso_evalPinned_point (p : (SSet.stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌) :
    IsIso (evalPinned T p) := by
  refine ⟨SSet.Subcomplex.lift (curry (snd _ _ ≫ T.ι))
    ((range_le_pinnedMaps_iff T _).2 fun q ↦ ?_), ?_, ?_⟩
  · rw [uncurry_curry, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    rintro _ _ ⟨x, rfl⟩
    exact x.2
  · rw [← cancel_mono (pinnedMaps T _).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      evalPinned_ι, comp_evalVertex, ← Category.assoc]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp)
  · rw [← cancel_mono T.ι, Category.assoc, evalPinned_ι, SSet.Subcomplex.lift_ι_assoc,
      comp_evalVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

variable [SSet.Quasicategory S] (hS : S.HasEquivalenceHornFillers) (hT : T ≤ S.core)
  [SSet.KanComplex (T : SSet.{u})]

include hS hT

/-- Restriction of pinned maps to a vertex is a Kan fibration. -/
theorem fibration_pinnedDiagram_vertex (m : ℕ) (i : Fin (m + 1)) :
    Fibration ((pinnedDiagram T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) := by
  let p : (SSet.stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have := fibration_evalPinned hS hT
    ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).app _ p)
  have e := pinnedDiagram_map_evalPinned (T := T) (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) p
  exact ((IsIso.eq_comp_inv (evalPinned T p)).2 e).symm ▸
    (inferInstance : Fibration (evalPinned T ((SSet.stdSimplex.map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).app _ p) ≫ inv (evalPinned T p)))

omit hS hT [SSet.KanComplex (T : SSet.{u})] in
/-- The map onto composable pairs of pinned maps is a trivial fibration. -/
theorem rlp_spineMap_pinnedDiagram (m l : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (pinnedDiagram T) m l) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let F := SimplicialSpace.frontIncl m l
  let B := SimplicialSpace.backIncl m l
  let Λ : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  have : Mono F := SimplexCategory.mono_iff_injective.2 fun i j h ↦ Fin.ext (congrArg Fin.val h :)
  have : Mono B := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : m + (i : ℕ) = m + (j : ℕ)))
  have := mono_stdSimplexMap F
  have := mono_stdSimplexMap B
  let v₁ := v ≫ pullback.fst _ _
  let v₂ := v ≫ pullback.snd _ _
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = pinnedUncurry v₁ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = pinnedUncurry v₂ := ⟨_, rfl⟩
  have hφψ : ∀ (k : SimplexCategoryᵒᵖ) (a : (SSet.stdSimplex.{u}.obj ⦋m⦌).obj k)
      (b : (SSet.stdSimplex.{u}.obj ⦋l⦌).obj k) (c : (Δ[n] : SSet.{u}).obj k),
      (SSet.stdSimplex.map F).app k a = (SSet.stdSimplex.map B).app k b →
        φ.app k (a, c) = ψ.app k (b, c) := fun k a b c h ↦ by
    let z : (SSet.stdSimplex.{u}.obj ⦋0⦌).obj k :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0)
    have hh : ∀ i, (SSet.stdSimplex.objEquiv a).toOrderHom i = Fin.last m ∧
        (SSet.stdSimplex.objEquiv b).toOrderHom i = 0 := fun i ↦ by
      have h' : (((SSet.stdSimplex.objEquiv a).toOrderHom i : Fin (m + 1)) : ℕ) =
          m + ((SSet.stdSimplex.objEquiv b).toOrderHom i : Fin (l + 1)) :=
        congrArg (fun x ↦ ((SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv x) i :
          Fin (m + l + 1)) : ℕ)) h
      have := ((SSet.stdSimplex.objEquiv a).toOrderHom i).isLt
      simp only [SimplexCategory.len_mk] at this
      exact ⟨Fin.ext (show _ = m by omega), Fin.ext (show _ = 0 by omega)⟩
    have ha : a = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).app k z := by
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      exact (hh i).1
    have hb : b = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)).app k z := by
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      exact (hh i).2
    have e := congrArg pinnedUncurry
      ((Category.assoc v _ _).trans ((congrArg (v ≫ ·) pullback.condition).trans
        (Category.assoc v _ _).symm))
    rw [pinnedUncurry_map, pinnedUncurry_map, ← hφ, ← hψ] at e
    rw [ha, hb]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e k)
      ((z, c) : (SSet.stdSimplex.{u}.obj ⦋0⦌ ⊗ (Δ[n] : SSet.{u})).obj k)
  have h₁ : u ≫ (pinnedDiagram T).map F.op = Λ.ι ≫ v₁ :=
    ((congrArg (u ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((sq.w =≫ pullback.fst _ _).trans (Category.assoc _ _ _))
  have h₂ : u ≫ (pinnedDiagram T).map B.op = Λ.ι ≫ v₂ :=
    ((congrArg (u ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((sq.w =≫ pullback.snd _ _).trans (Category.assoc _ _ _))
  have e₁ := congrArg pinnedUncurry h₁
  have e₂ := congrArg pinnedUncurry h₂
  rw [pinnedUncurry_map, pinnedUncurry_comp, ← hφ] at e₁
  rw [pinnedUncurry_map, pinnedUncurry_comp, ← hψ] at e₂
  obtain ⟨G, hG, hG₁, hG₂⟩ := SSet.exists_extension_sup_range _ _
    (SimplicialSpace.innerAnodyne_spine m l) Λ (pinnedUncurry u) φ ψ hφψ e₁ e₂
  obtain ⟨L, hL⟩ := exists_pinnedUncurry_eq (T := T) G fun p ↦ by
    let j : Fin (m + l + 1) := SSet.stdSimplex.obj₀Equiv p
    by_cases hj : (j : ℕ) ≤ m
    · let q : (SSet.stdSimplex.{u}.obj ⦋m⦌) _⦋0⦌ :=
        SSet.stdSimplex.obj₀Equiv.symm (⟨j, by omega⟩ : Fin (m + 1))
      have hp : (SSet.stdSimplex.map F).app _ q = p := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        exact Fin.ext rfl
      rw [show lift (SSet.const p) (𝟙 _) ≫ G = lift (SSet.const q) (𝟙 _) ≫ φ by
        rw [← hG₁, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, hp]]
      exact hφ ▸ pinnedUncurry_vertex_mem v₁ q
    · let q : (SSet.stdSimplex.{u}.obj ⦋l⦌) _⦋0⦌ :=
        SSet.stdSimplex.obj₀Equiv.symm (⟨j - m, by omega⟩ : Fin (l + 1))
      have hp : (SSet.stdSimplex.map B).app _ q = p := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        exact Fin.ext (show m + ((j : ℕ) - m) = (j : ℕ) by omega)
      rw [show lift (SSet.const p) (𝟙 _) ≫ G = lift (SSet.const q) (𝟙 _) ≫ ψ by
        rw [← hG₂, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, hp]]
      exact hψ ▸ pinnedUncurry_vertex_mem v₂ q
  refine CommSq.HasLift.mk' ⟨L, ?_, pullback.hom_ext ?_ ?_⟩
  · apply pinnedUncurry_injective
    rw [pinnedUncurry_comp, hL]
    exact hG
  · rw [Category.assoc]
    refine (congrArg (L ≫ ·) (pullback.lift_fst _ _ _)).trans (pinnedUncurry_injective ?_)
    rw [pinnedUncurry_map, hL]
    exact hG₁.trans hφ
  · rw [Category.assoc]
    refine (congrArg (L ≫ ·) (pullback.lift_snd _ _ _)).trans (pinnedUncurry_injective ?_)
    rw [pinnedUncurry_map, hL]
    exact hG₂.trans hψ

/-- The classification of a quasicategory relative to a Kan complex of objects in its core is a
Segal space. -/
theorem isSegalSpace_pinnedDiagram : (pinnedDiagram T).IsSegalSpace :=
  SimplicialSpace.isSegalSpace_of_rlp_spineMap _ (fun _ ↦ kanComplex_pinnedMaps hS hT _)
    (fibration_pinnedDiagram_vertex hS hT) rlp_spineMap_pinnedDiagram

end Canon
