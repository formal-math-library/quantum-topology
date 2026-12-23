import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Simplicial spaces as functions of a simplicial set

Restriction of mapping spaces out of discrete simplicial spaces along monomorphisms of simplicial
sets gives the comparison maps of a simplicial space. If these are Kan fibrations, a Segal space
is strict, and it is complete exactly when restriction of the walking chain of invertible edges to
its first vertex is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon

/-- The map of discrete simplicial spaces given by a map of simplicial sets. -/
abbrev discreteSpaceMap {K L : SSet.{u}} (c : K ⟶ L) : discreteSpace K ⟶ discreteSpace L :=
  Functor.whiskerRight c (Functor.const SimplexCategoryᵒᵖ)

/-- Discrete simplicial spaces are left adjoint to taking vertices levelwise. -/
noncomputable def discreteSpaceAdjunction :=
  (constLimAdj (C := Type u) (J := SimplexCategoryᵒᵖ)).whiskerRight SimplexCategoryᵒᵖ

/-- Discrete simplicial spaces preserve pushouts. -/
theorem isPushout_discreteSpaceMap {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) :
    IsPushout (discreteSpaceMap a) (discreteSpaceMap b) (discreteSpaceMap c)
      (discreteSpaceMap d) := by
  have := discreteSpaceAdjunction.{u}.leftAdjoint_preservesColimits.{0, 0}
  exact sq.map ((Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ))

/-- A map of standard simplices given by an injective map of vertices is a monomorphism. -/
theorem mono_stdSimplexMap {a b : SimplexCategory} (f : a ⟶ b) [Mono f] :
    Mono (SSet.stdSimplex.{u}.map f) := by
  have : ∀ c, Mono ((SSet.stdSimplex.{u}.map f).app c) := fun c ↦ by
    rw [mono_iff_injective]
    intro x y h
    exact SSet.stdSimplex.objEquiv.injective
      ((cancel_mono f).1 (congrArg SSet.stdSimplex.objEquiv h))
  exact NatTrans.mono_of_mono_app _

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- The discrete simplicial space on a standard simplex is corepresentable. -/
def stdDiscIso (a : SimplexCategory) :
    discreteSpace (SSet.stdSimplex.{u}.obj a) ≅ mapSpace.uliftCorep (op a) :=
  Functor.isoWhiskerRight (H := coyoneda.obj (op (op a)) ⋙ uliftFunctor.{u, 0})
    (NatIso.ofComponents (fun b ↦
      ((SSet.stdSimplex.objEquiv.trans (opEquiv (op a) b).symm).trans Equiv.ulift.symm).toIso)
      (fun _ ↦ rfl)) _

/-- The level at an ordinal as a space of maps out of a discrete standard simplex. -/
noncomputable def evalStd (a : SimplexCategory) (X : SimplicialSpace.{u}) :
    mapSpace (discreteSpace (SSet.stdSimplex.{u}.obj a)) X ≅ X.obj (op a) :=
  ({ hom := mapSpace.precomp (stdDiscIso a).inv X
     inv := mapSpace.precomp (stdDiscIso a).hom X
     hom_inv_id := by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id]
     inv_hom_id := by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id] } :
    mapSpace (discreteSpace (SSet.stdSimplex.{u}.obj a)) X ≅
      mapSpace (mapSpace.uliftCorep (op a)) X) ≪≫ mapSpace.evalUliftCorep (op a) X

/-- Restriction along a map of standard simplices is the structure map. -/
theorem evalStd_naturality {a b : SimplexCategory} (f : a ⟶ b) (X : SimplicialSpace.{u}) :
    mapSpace.precomp (discreteSpaceMap (SSet.stdSimplex.{u}.map f)) X ≫ (evalStd a X).hom =
      (evalStd b X).hom ≫ X.map f.op := by
  simp only [evalStd, Iso.trans_hom]
  rw [Category.assoc, ← mapSpace.precomp_uliftCorepMap, ← Category.assoc, ← Category.assoc,
    ← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  rfl

/-- Restriction along every monomorphism of discrete simplicial spaces is a Kan fibration. -/
def IsDiscretelyFibrant (X : SimplicialSpace.{u}) : Prop :=
  ∀ ⦃K L : SSet.{u}⦄ (c : K ⟶ L), Mono c → Fibration (mapSpace.precomp (discreteSpaceMap c) X)

/-- It suffices to ask restriction along the boundary inclusions to be Kan fibrations. -/
theorem isDiscretelyFibrant_of_boundary
    (h : ∀ a, Fibration (mapSpace.precomp (discreteSpaceMap (∂Δ[a] : SSet.Subcomplex Δ[a]).ι) X)) :
    IsDiscretelyFibrant X := by
  intro K L c hc
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have := hc
  rw [mapSpace.hasLiftingProperty_precomp_iff]
  refine (discreteSpaceAdjunction.hasLiftingProperty_iff c _).2 ?_
  have : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (((Functor.whiskeringRight _ _ _).obj lim).map
        (Functor.whiskerLeft X ((MonoidalClosed.pre i)))) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨a⟩
    refine (discreteSpaceAdjunction.hasLiftingProperty_iff _ _).1 ?_
    exact (mapSpace.hasLiftingProperty_precomp_iff i _).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (h a) i hi)
  exact this c hc

/-- The levels of a discretely fibrant simplicial space map by Kan fibrations along injective
maps. -/
theorem IsDiscretelyFibrant.fibration_map (hF : X.IsDiscretelyFibrant) {a b : SimplexCategory}
    (f : a ⟶ b) [Mono f] : Fibration (X.map f.op) := by
  have := hF _ (mono_stdSimplexMap f)
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  exact (J.rlp.arrow_mk_iso_iff (Arrow.isoMk (evalStd b X) (evalStd a X)
    (evalStd_naturality f X).symm)).1 this

variable {p q r N : SimplexCategory} {u : p ⟶ N} {v : q ⟶ N} {a : r ⟶ p} {b : r ⟶ q}

/-- The map onto the fibre product of two levels given by two maps into a third ordinal. -/
noncomputable def pairMap (X : SimplicialSpace.{u}) (w : a ≫ u = b ≫ v) :
    X.obj (op N) ⟶ pullback (X.map a.op) (X.map b.op) :=
  pullback.lift (X.map u.op) (X.map v.op) (by rw [← X.map_comp, ← X.map_comp, ← op_comp,
    ← op_comp, w])

/-- The union of two faces of a simplex. -/
noncomputable abbrev pairShape (u : p ⟶ N) (v : q ⟶ N) : (Δ[N.len] : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.range (SSet.stdSimplex.{u}.map u) ⊔
    SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v)

/-- Restriction to the union of two faces is the map onto the fibre product over their common
face. -/
theorem nonempty_arrowIso_pairMap [Mono u] [Mono v] [Mono a] (X : SimplicialSpace.{u})
    (w : a ≫ u = b ≫ v) (hab : ∀ i j, u.toOrderHom i = v.toOrderHom j →
      ∃ k, a.toOrderHom k = i ∧ b.toOrderHom k = j) :
    Nonempty (Arrow.mk (mapSpace.precomp (discreteSpaceMap (pairShape u v).ι) X) ≅
      Arrow.mk (pairMap X w)) := by
  let std := fun {m n : SimplexCategory} (f : m ⟶ n) ↦ SSet.stdSimplex.{u}.map f
  have := mono_stdSimplexMap u
  have := mono_stdSimplexMap v
  have := mono_stdSimplexMap (a ≫ u)
  let A₂ := SSet.Subcomplex.range (std u)
  let A₃ := SSet.Subcomplex.range (std v)
  let A₁ := SSet.Subcomplex.range (std (a ≫ u))
  have bic : SSet.Subcomplex.BicartSq A₁ A₂ A₃ (A₂ ⊔ A₃) := by
    refine { sup_eq := rfl, inf_eq := ?_ }
    ext l x
    constructor
    · rintro ⟨⟨y, hy⟩, z, hz⟩
      have hyz : ∀ i, u.toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom i) =
          v.toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom i) := fun i ↦
        congrArg (fun f ↦ SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv f) i)
          (hy.trans hz.symm)
      choose k hk hk' using fun i ↦ hab _ _ (hyz i)
      have ha := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono a)
      let t : l.unop ⟶ r := SimplexCategory.Hom.mk ⟨k, fun i j hij ↦ by
        by_contra hlt
        have h₁ : a.toOrderHom (k j) ≤ a.toOrderHom (k i) :=
          a.toOrderHom.monotone (le_of_lt (not_le.1 hlt))
        have h₂ := (SSet.stdSimplex.objEquiv y).toOrderHom.monotone hij
        rw [← hk i, ← hk j] at h₂
        exact hlt (ha (le_antisymm h₂ h₁)).le⟩
      refine ⟨SSet.stdSimplex.objEquiv.symm t, Eq.trans ?_ hy⟩
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i ↦ ?_)))
      exact congrArg u.toOrderHom (hk i)
    · rintro ⟨t, ht⟩
      refine ⟨⟨(std a).app l t, Eq.trans ?_ ht⟩, (std b).app l t, Eq.trans ?_ ht⟩
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.stdSimplex.{u}.map_comp a u) l) t).symm
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.stdSimplex.{u}.map_comp b v) l) t).symm.trans
            (congrArg (fun f ↦ (SSet.stdSimplex.{u}.map f).app l t) w.symm)
  have sq : IsPushout (std a) (std b)
      (SSet.Subcomplex.toRange (std u) ≫ SSet.Subcomplex.homOfLE bic.le₂₄)
      (SSet.Subcomplex.toRange (std v) ≫ SSet.Subcomplex.homOfLE bic.le₃₄) := by
    refine bic.isPushout.of_iso (asIso (SSet.Subcomplex.toRange (std (a ≫ u)))).symm
      (asIso (SSet.Subcomplex.toRange (std u))).symm
      (asIso (SSet.Subcomplex.toRange (std v))).symm (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq,
        Category.assoc, IsIso.eq_inv_comp, ← cancel_mono A₂.ι]
      exact SSet.stdSimplex.{u}.map_comp a u
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq,
        Category.assoc, IsIso.eq_inv_comp, ← cancel_mono A₃.ι]
      exact (congrArg _ w).trans (SSet.stdSimplex.{u}.map_comp b v)
    · simp
    · simp
  have pb := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) X
  let U := A₂ ⊔ A₃
  have pb' : IsPullback
      (mapSpace.precomp (discreteSpaceMap
        (SSet.Subcomplex.toRange (std u) ≫ SSet.Subcomplex.homOfLE bic.le₂₄)) X ≫
          (evalStd p X).hom)
      (mapSpace.precomp (discreteSpaceMap
        (SSet.Subcomplex.toRange (std v) ≫ SSet.Subcomplex.homOfLE bic.le₃₄)) X ≫
          (evalStd q X).hom) (X.map a.op) (X.map b.op) :=
    pb.of_iso (Iso.refl _) (evalStd p X) (evalStd q X) (evalStd r X) (by simp) (by simp)
      (evalStd_naturality a X) (evalStd_naturality b X)
  refine ⟨Arrow.isoMk (evalStd N X) pb'.isoPullback ?_⟩
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((evalStd N X).hom ≫ ·) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
      (congrArg (mapSpace.precomp (discreteSpaceMap U.ι) X ≫ ·)
        (IsPullback.isoPullback_hom_fst _)).symm)
    refine (evalStd_naturality _ X).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    congr 1
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((evalStd N X).hom ≫ ·) (pullback.lift_snd _ _ _)).trans (Eq.trans ?_
      (congrArg (mapSpace.precomp (discreteSpaceMap U.ι) X ≫ ·)
        (IsPullback.isoPullback_hom_snd _)).symm)
    refine (evalStd_naturality _ X).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    congr 1

/-- A map onto the fibre product over the common face of two faces is a Kan fibration. -/
theorem IsDiscretelyFibrant.fibration_pairMap (hF : X.IsDiscretelyFibrant) [Mono u] [Mono v]
    [Mono a] (w : a ≫ u = b ≫ v) (hab : ∀ i j, u.toOrderHom i = v.toOrderHom j →
      ∃ k, a.toOrderHom k = i ∧ b.toOrderHom k = j) :
    Fibration (pairMap X w) := by
  obtain ⟨e⟩ := nonempty_arrowIso_pairMap X w hab
  have := hF (pairShape u v).ι inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  exact (J.rlp.arrow_mk_iso_iff e).1 this

/-- The map onto the composable pairs, as a fibre product. -/
noncomputable abbrev spineMap (X : SimplicialSpace.{u}) (m l : ℕ) :=
  pairMap X (frontIncl_comp_last m l)

/-- The lifting property of a map onto a fibre product depends only on the four maps. -/
theorem rlp_pairMap_congr {W : MorphismProperty SSet.{u}} {p q r N : SimplexCategory}
    {u u' : p ⟶ N} {v v' : q ⟶ N} {a a' : r ⟶ p} {b b' : r ⟶ q} (w : a ≫ u = b ≫ v)
    (hu : u = u') (hv : v = v') (ha : a = a') (hb : b = b') (w' : a' ≫ u' = b' ≫ v')
    (h : W.rlp (pairMap X w)) : W.rlp (pairMap X w') := by
  subst hu hv ha hb
  exact h

/-- Restriction to the union of a front and a back face is the map onto composable pairs. -/
theorem nonempty_arrowIso_spineMap (X : SimplicialSpace.{u}) (m l : ℕ) :
    Nonempty (Arrow.mk (mapSpace.precomp
        (discreteSpaceMap (pairShape (frontIncl m l) (backIncl m l)).ι) X) ≅
      Arrow.mk (spineMap X m l)) := by
  have hf : Mono (frontIncl m l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (congrArg Fin.val h :)
  have hb : Mono (backIncl m l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : m + (i : ℕ) = m + (j : ℕ)))
  have hc : Mono (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) :=
    SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
  refine nonempty_arrowIso_pairMap X _ fun i j h ↦ ?_
  have h' : (i : ℕ) = m + (j : ℕ) := congrArg Fin.val h
  have hi : (i : ℕ) < m + 1 := i.isLt
  refine ⟨0, Fin.ext ?_, Fin.ext ?_⟩
  · change m = (i : ℕ)
    omega
  · change 0 = (j : ℕ)
    omega

/-- The spines are Kan fibrations. -/
theorem IsDiscretelyFibrant.fibration_spineMap (hF : X.IsDiscretelyFibrant) (m l : ℕ) :
    Fibration (spineMap X m l) := by
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap X m l
  have := hF (pairShape (frontIncl m l) (backIncl m l)).ι inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  exact (J.rlp.arrow_mk_iso_iff e).1 this

/-- Vertices give Kan fibrations. -/
theorem IsDiscretelyFibrant.fibration_vertex (hF : X.IsDiscretelyFibrant) (m : ℕ)
    (i : Fin (m + 1)) : Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) := by
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) :=
    SimplexCategory.mono_iff_injective.2 fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b
  exact hF.fibration_map _

/-- For a discretely fibrant simplicial space the Segal square is a homotopy pullback exactly
when the map onto composable pairs is a trivial fibration. -/
theorem IsDiscretelyFibrant.isHomotopyPullback_iff (hF : X.IsDiscretelyFibrant)
    (hK : ∀ a, SSet.KanComplex (X.obj a)) (m l : ℕ) :
    haveI := hK (op ⦋0⦌)
    IsHomotopyPullback (f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (g := X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
        (X.map (frontIncl m l).op) (X.map (backIncl m l).op) (X.map_frontIncl_last m l) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X m l) := by
  have := hK
  have := hF.fibration_vertex m (Fin.last m)
  have := hF.fibration_vertex l 0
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
  have := hF.fibration_spineMap m l
  have : SSet.KanComplex (pullback f g) := by
    have := fibration_pullback_snd f g
    exact isFibrant_of_fibration (pullback.snd f g)
  exact ⟨fun h ↦ h.rlp_of_fibration, IsWeakEquivalence.of_rlp⟩

/-- A discretely fibrant Segal space is strict. -/
theorem IsDiscretelyFibrant.isStrictSegal (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    X.IsStrictSegal := by
  have hspine := fun m l ↦ (hF.isHomotopyPullback_iff hX.isKan m l).1 (hX.segal m l)
  have face : ∀ {n : ℕ} (i : Fin (n + 2)), Fibration (X.δ i : X _⦋n + 1⦌ ⟶ X _⦋n⦌) := fun i ↦
    hF.fibration_map (SimplexCategory.δ i)
  have htri : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (X.face₂ 2) (X.face₂ 0) δ_two_δ_zero) := by
    exact rlp_pairMap_congr (u := frontIncl 1 1) (u' := SimplexCategory.δ (2 : Fin 3))
      (v' := SimplexCategory.δ (0 : Fin 3)) (a' := SimplexCategory.δ (0 : Fin 2))
      (b' := SimplexCategory.δ (1 : Fin 2)) (frontIncl_comp_last 1 1)
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
      (SimplexCategory.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) (hspine 1 1)
  refine ⟨hX.isKan, fun i ↦ face i, face 1, ?_, ?_, htri, ?_⟩
  · have := hF.fibration_pairMap (X := X) (u := SimplexCategory.δ (2 : Fin 3))
      (v := SimplexCategory.δ (1 : Fin 3)) (a := SimplexCategory.δ (1 : Fin 2))
      (b := SimplexCategory.δ (1 : Fin 2))
      (SimplexCategory.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl) (by decide)
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 this
  · have := hF.fibration_pairMap (X := X) (u := SimplexCategory.δ (1 : Fin 3))
      (v := SimplexCategory.δ (0 : Fin 3)) (a := SimplexCategory.δ (0 : Fin 2))
      (b := SimplexCategory.δ (0 : Fin 2))
      (SimplexCategory.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl) (by decide)
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 this
  · have hfib := hF.fibration_pairMap (X := X) (u := SimplexCategory.δ (3 : Fin 4))
      (v := SimplexCategory.δ (1 : Fin 4)) (a := SimplexCategory.δ (1 : Fin 3))
      (b := SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.δ_comp_δ (i := (1 : Fin 3)) (j := 2) (by decide)) (by decide)
    -- the two triangles project onto the spine by a trivial fibration
    let ρ : pullback (X.face₂ 1) (X.face₂ 2) ⟶
        pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ X.face₂ 0) (by
        have e₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op =
            X.face₂ 1 ≫ X.face₁ 0 :=
          (congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)).trans
            (X.map_comp _ _)
        have e₂ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = X.face₁ 1 :=
          congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)
        rw [e₁, e₂, pullback.condition_assoc, Category.assoc, δ_two_δ_zero])
    have hρ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ := by
      intro A B i hi
      refine ⟨fun {s t} w ↦ ?_⟩
      have w₁ : s ≫ pullback.fst _ _ = i ≫ t ≫ pullback.fst _ _ := by
        simpa [ρ] using w.w =≫ pullback.fst _ _
      have w₂ : s ≫ pullback.snd _ _ ≫ X.face₂ 0 = i ≫ t ≫ pullback.snd _ _ := by
        simpa [ρ] using w.w =≫ pullback.snd _ _
      have e : (t ≫ pullback.fst _ _ ≫ X.face₂ 1) ≫ X.face₁ 0 =
          (t ≫ pullback.snd _ _) ≫ X.face₁ 1 := by
        refine Eq.trans ?_ ((t ≫= pullback.condition).trans ((Category.assoc _ _ _).symm.trans
          (congrArg ((t ≫ pullback.snd _ _) ≫ ·) ?_)))
        · simp only [Category.assoc]
          congr 2
          exact ((congrArg (fun f ↦ X.map (Quiver.Hom.op f))
            (by ext i; fin_cases i; rfl)).trans (X.map_comp _ _)).symm
        · exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)
      obtain ⟨y, hy, hy₂, hy₀⟩ := exists_lift_pullback htri hi (u := s ≫ pullback.snd _ _)
        (a := t ≫ pullback.fst _ _ ≫ X.face₂ 1) (b := t ≫ pullback.snd _ _) e
        (by rw [Category.assoc, ← pullback.condition, reassoc_of% w₁])
        (by simpa using w₂)
      exact CommSq.HasLift.mk' ⟨pullback.lift (t ≫ pullback.fst _ _) y (by simpa using hy₂.symm),
        pullback.hom_ext (by simpa using w₁.symm) (by simpa using hy),
        pullback.hom_ext (by simp [ρ]) (by simpa [ρ] using hy₀)⟩
    let τ := pullback.lift (X.face₃ 3) (X.face₃ 1) δ_three_δ_one
    have : τ ≫ ρ = spineMap X 2 1 := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))
        exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (by ext i; fin_cases i <;> rfl)
      · refine (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)))
        exact (X.map_comp _ _).symm.trans
          (congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (by ext i; fin_cases i <;> rfl))
    have hw : IsWeakEquivalence τ :=
      (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hρ)).1
        (this ▸ IsWeakEquivalence.of_rlp (hspine 2 1))
    have : Fibration τ := hfib
    have : SSet.KanComplex (pullback (X.face₂ 1) (X.face₂ 2)) := by
      have : Fibration (X.face₂ 1) := face 1
      have := hX.isKan (op ⦋2⦌)
      have := fibration_pullback_snd (X.face₂ 1) (X.face₂ 2)
      exact isFibrant_of_fibration (pullback.snd (X.face₂ 1) (X.face₂ 2))
    exact hw.rlp_of_fibration

/-- The triangle with long edge collapsed to a point. -/
noncomputable abbrev retractionShape : SSet.{u} :=
  pushout (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3)))
    (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 1)))

/-- An edge of the triangle with collapsed long edge. -/
noncomputable abbrev retractionShapeEdge (i : Fin 3) :
    SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ retractionShape :=
  SSet.stdSimplex.{u}.map (SimplexCategory.δ i) ≫ pushout.inl _ _

/-- The walking chain of three edges, adjacent two of which compose to identities. -/
noncomputable abbrev invertibleChainShape : SSet.{u} :=
  pushout (retractionShapeEdge 0) (retractionShapeEdge 2)

/-- The first vertex of the walking chain. -/
noncomputable def invertibleChainVertex :
    SSet.stdSimplex.{u}.obj ⦋0⦌ ⟶ invertibleChainShape.{u} :=
  (pushout.inr _ _ : _ ⟶ retractionShape.{u}) ≫ pushout.inl _ _

/-- The first vertex of the walking chain is a monomorphism. -/
instance mono_invertibleChainVertex : Mono invertibleChainVertex.{u} :=
  ⟨fun g h _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext g h⟩

/-- Restriction along the first vertex of the walking chain is inverse to the degenerate chains
up to weak equivalence. -/
theorem isWeakEquivalence_toInvertibleChains_iff :
    IsWeakEquivalence X.toInvertibleChains ↔
      IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap invertibleChainVertex.{u}) X) := by
  let T := mapSpace (discreteSpace retractionShape.{u}) X
  let fT : T ⟶ X _⦋2⦌ :=
    mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ (evalStd ⦋2⦌ X).hom
  let gT : T ⟶ X _⦋0⦌ :=
    mapSpace.precomp (discreteSpaceMap (pushout.inr _ _)) X ≫ (evalStd ⦋0⦌ X).hom
  have pbT : IsPullback fT gT (X.face₂ 1) X.deg₀ :=
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap
        (IsPushout.of_hasPushout _ _)) X).of_iso
      (Iso.refl _) (evalStd ⦋2⦌ X) (evalStd ⦋0⦌ X) (evalStd ⦋1⦌ X) (by simp [fT]) (by simp [gT])
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
      (evalStd_naturality (SimplexCategory.σ (0 : Fin 1)) X)
  let eT : T ≅ X.retractions := pbT.isoPullback
  have hT : ∀ i : Fin 3, mapSpace.precomp (discreteSpaceMap (retractionShapeEdge i)) X ≫
      (evalStd ⦋1⦌ X).hom = eT.hom ≫ pullback.fst _ _ ≫ X.face₂ i := fun i ↦ by
    rw [← Category.assoc eT.hom, show eT.hom ≫ pullback.fst _ _ = fT from
      pbT.isoPullback_hom_fst]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (evalStd_naturality (SimplexCategory.δ i) X))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
  let Q := mapSpace (discreteSpace invertibleChainShape.{u}) X
  have pbQ : IsPullback (mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ eT.hom)
      (mapSpace.precomp (discreteSpaceMap (pushout.inr _ _)) X ≫ eT.hom)
      X.retractionInverse X.retractionEdge :=
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap
        (IsPushout.of_hasPushout _ _)) X).of_iso
      (Iso.refl Q) eT eT (evalStd ⦋1⦌ X) (Category.id_comp _).symm (Category.id_comp _).symm
      (hT 0) (hT 2)
  let eQ : Q ≅ X.invertibleChains := pbQ.isoPullback
  let r : X.invertibleChains ⟶ X _⦋0⦌ := pullback.fst _ _ ≫ pullback.snd _ _
  have hr : X.toInvertibleChains ≫ r = 𝟙 _ := by
    simp [r, toInvertibleChains, toRetractions]
  have e : mapSpace.precomp (discreteSpaceMap invertibleChainVertex.{u}) X ≫ (evalStd ⦋0⦌ X).hom =
      eQ.hom ≫ r := by
    have h₁ : eQ.hom ≫ pullback.fst _ _ =
        mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ eT.hom := pbQ.isoPullback_hom_fst
    have h₂ : eT.hom ≫ pullback.snd _ _ = gT := pbT.isoPullback_hom_snd
    rw [reassoc_of% h₁, h₂]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
  have h₁ : IsWeakEquivalence X.toInvertibleChains ↔ IsWeakEquivalence r := by
    constructor
    · intro h
      have := hr ▸ IsWeakEquivalence.id (X _⦋0⦌)
      exact (IsWeakEquivalence.comp_iff_right h).1 this
    · intro h
      have := hr ▸ IsWeakEquivalence.id (X _⦋0⦌)
      exact (IsWeakEquivalence.comp_iff_left h).1 this
  rw [h₁, ← IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso eQ.hom), ← e,
    IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (evalStd ⦋0⦌ X).hom)]

/-- A discretely fibrant Segal space is complete exactly when restriction to the first vertex of
the walking chain is a weak equivalence. -/
theorem IsDiscretelyFibrant.isWeakEquivalence_toInvertibleEdges_iff
    (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    IsWeakEquivalence X.toInvertibleEdges ↔
      IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap invertibleChainVertex.{u}) X) :=
  (hF.isStrictSegal hX).isWeakEquivalence_toInvertibleEdges_iff.trans
    isWeakEquivalence_toInvertibleChains_iff

end SimplicialSpace

end Canon
