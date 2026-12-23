import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The space of subcomplexes

Subcomplexes of `X ⊗ Δ[l]` form the `l`-simplices of a contractible simplicial set, functorial in
`X`, into which `X` embeds by graphs of simplices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {X Y : SSet.{u}}

/-- The simplicial set whose `l`-simplices are the subcomplexes of `X ⊗ Δ[l]`. -/
def subobjectSpace (X : SSet.{u}) : SSet.{u} where
  obj l := (X ⊗ SSet.stdSimplex.obj l.unop).Subcomplex
  map a := ↾fun S ↦ S.preimage (X ◁ SSet.stdSimplex.map a.unop)
  map_id l := by
    refine ConcreteCategory.hom_ext _ _ fun S ↦ ?_
    exact (congrArg (fun f ↦ S.preimage (X ◁ f)) (SSet.stdSimplex.map_id _)).trans
      (by rw [whiskerLeft_id]; rfl)
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun S ↦ ?_
    exact (congrArg (fun f ↦ S.preimage (X ◁ f)) (SSet.stdSimplex.map_comp b.unop a.unop)).trans
      (by rw [whiskerLeft_comp]; rfl)

namespace subobjectSpace

/-- Direct images along a map. -/
def map (f : X ⟶ Y) : subobjectSpace X ⟶ subobjectSpace Y where
  app l := ↾fun S ↦ S.image (f ▷ SSet.stdSimplex.obj l.unop)
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun S ↦ Subfunctor.ext (funext fun m ↦ Set.ext ?_)
    rintro ⟨y, t⟩
    constructor
    · rintro ⟨⟨x, t'⟩, hx, e⟩
      have e₁ : f.app m x = y := (Prod.mk.inj e).1
      have e₂ : t' = t := (Prod.mk.inj e).2
      exact ⟨(x, (SSet.stdSimplex.map a.unop).app m t'), hx,
        Prod.ext e₁ (congrArg ((SSet.stdSimplex.map a.unop).app m) e₂)⟩
    · rintro ⟨⟨x, t'⟩, hx, e⟩
      have e₁ : f.app m x = y := (Prod.mk.inj e).1
      have e₂ : t' = (SSet.stdSimplex.map a.unop).app m t := (Prod.mk.inj e).2
      subst e₂
      exact ⟨(x, t), hx, Prod.ext e₁ rfl⟩

theorem map_id : map (𝟙 X) = 𝟙 _ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun (S : (X ⊗ SSet.stdSimplex.obj l.unop).Subcomplex) ↦ ?_
  change S.image (𝟙 X ▷ _) = S
  rw [id_whiskerRight, SSet.Subcomplex.image_id]

theorem map_comp {W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ W) : map (f ≫ g) = map f ≫ map g := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun (S : (X ⊗ SSet.stdSimplex.obj l.unop).Subcomplex) ↦ ?_
  change S.image ((f ≫ g) ▷ _) = (S.image (f ▷ _)).image (g ▷ _)
  rw [comp_whiskerRight, SSet.Subcomplex.image_comp]

/-- The graph of a simplex. -/
def graph (X : SSet.{u}) : X ⟶ subobjectSpace X where
  app l := ↾fun x ↦ Subfunctor.range (lift (SSet.yonedaEquiv (n := l.unop).symm x) (𝟙 _))
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subfunctor.ext (funext fun m ↦ Set.ext ?_)
    rintro ⟨y, t⟩
    have key := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.yonedaEquiv_symm_naturality_left a.unop x) m) t
    constructor
    · rintro ⟨t', e⟩
      have e₁ : (SSet.yonedaEquiv (n := l'.unop).symm (X.map a x)).app m t' = y :=
        (Prod.mk.inj e).1
      have e₂ : t' = t := (Prod.mk.inj e).2
      subst e₂
      exact ⟨(SSet.stdSimplex.map a.unop).app m t', Prod.ext (key.trans e₁) rfl⟩
    · rintro ⟨t', e⟩
      have e₁ : (SSet.yonedaEquiv (n := l.unop).symm x).app m t' = y := (Prod.mk.inj e).1
      have e₂ : t' = (SSet.stdSimplex.map a.unop).app m t := (Prod.mk.inj e).2
      subst e₂
      exact ⟨t, Prod.ext (key.symm.trans e₁) rfl⟩

theorem graph_injective (l : SimplexCategoryᵒᵖ) : Function.Injective ((graph X).app l) := by
  intro x y h
  let t : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj l := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hx : ((SSet.yonedaEquiv (n := l.unop).symm x).app l t, t) ∈
      (Subfunctor.range (lift (SSet.yonedaEquiv (n := l.unop).symm y) (𝟙 _))).obj l := by
    rw [show Subfunctor.range (lift (SSet.yonedaEquiv (n := l.unop).symm y) (𝟙 _)) =
      Subfunctor.range (lift (SSet.yonedaEquiv (n := l.unop).symm x) (𝟙 _)) from h.symm]
    exact ⟨t, rfl⟩
  obtain ⟨t', e⟩ := hx
  have e₁ : (SSet.yonedaEquiv (n := l.unop).symm y).app l t' =
      (SSet.yonedaEquiv (n := l.unop).symm x).app l t := (Prod.mk.inj e).1
  have e₂ : t' = t := (Prod.mk.inj e).2
  subst e₂
  have hv : ∀ z : X.obj l, (SSet.yonedaEquiv (n := l.unop).symm z).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)) = z := fun z ↦
    SSet.yonedaEquiv.apply_symm_apply z
  exact ((hv y).symm.trans (e₁.trans (hv x))).symm

theorem graph_naturality (f : X ⟶ Y) : f ≫ graph Y = graph X ≫ map f := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ Subfunctor.ext (funext fun m ↦ Set.ext ?_)
  rintro ⟨y, t⟩
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.yonedaEquiv_symm_comp x f) m)
  constructor
  · rintro ⟨t', e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨_, ⟨t', rfl⟩, Prod.ext (key t') rfl⟩
  · rintro ⟨_, ⟨t', rfl⟩, e⟩
    have e₁ : f.app m ((SSet.yonedaEquiv (n := l.unop).symm x).app m t') = y := (Prod.mk.inj e).1
    have e₂ : t' = t := (Prod.mk.inj e).2
    exact ⟨t', Prod.ext ((key t').symm.trans e₁) e₂⟩

/-- The empty subcomplex. -/
def empty (X : SSet.{u}) : (subobjectSpace X) _⦋0⦌ := (⊥ : (X ⊗ Δ[0]).Subcomplex)

/-- The contraction to the empty subcomplex: at time `t` keep the simplices lying over `t = 1`. -/
def contraction (X : SSet.{u}) : subobjectSpace X ⊗ Δ[1] ⟶ subobjectSpace X where
  app l := ↾fun p ↦
    { obj := fun m ↦ {z | z ∈ (show (X ⊗ SSet.stdSimplex.obj l.unop).Subcomplex from p.1).obj m ∧
        ∀ i, SSet.stdSimplex.asOrderHom
          ((SSet.yonedaEquiv (n := l.unop).symm p.2).app m z.2) i = 1}
      map := fun {m m'} a z hz ↦ ⟨Subfunctor.map _ a hz.1, fun i ↦ by
        have := NatTrans.naturality_apply (SSet.yonedaEquiv (n := l.unop).symm p.2) a z.2
        exact (congrArg (SSet.stdSimplex.asOrderHom · i) this).trans
          (hz.2 (a.unop.toOrderHom i))⟩ }
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨S, t⟩ ↦ Subfunctor.ext (funext fun m ↦ Set.ext ?_)
    rintro ⟨y, u⟩
    have key := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.yonedaEquiv_symm_naturality_left a.unop t) m) u
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦
      Iff.of_eq (congrArg (fun z ↦ SSet.stdSimplex.asOrderHom z i = 1) key.symm)

theorem ι₀_contraction : SSet.ι₀ ≫ contraction X = SSet.const (empty X) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun S ↦ Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ?_)
  refine ⟨fun hz ↦ ?_, fun hz ↦ False.elim hz⟩
  exact absurd ((show _ ∧ _ from hz).2 0) (by
    change ¬ ((0 : Fin 2) = 1)
    exact Fin.zero_ne_one)

theorem ι₁_contraction : SSet.ι₁ ≫ contraction X = 𝟙 _ := by
  refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subfunctor.ext
    (funext fun _ ↦ Set.ext fun _ ↦ ?_)
  exact ⟨fun hz ↦ (show _ ∧ _ from hz).1, fun hz ↦ ⟨hz, fun _ ↦ rfl⟩⟩

theorem map_empty (f : X ⟶ Y) : (map f).app _ (empty X) = empty Y :=
  Subfunctor.ext (funext fun _ ↦ Set.image_empty _)

theorem contraction_naturality (f : X ⟶ Y) :
    map f ▷ Δ[1] ≫ contraction Y = contraction X ≫ map f := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun ⟨S, t⟩ ↦ Subfunctor.ext (funext fun m ↦ Set.ext ?_)
  rintro ⟨y, u⟩
  constructor
  · rintro ⟨⟨z, hz, e⟩, hu⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨z, ⟨hz, hu⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hu⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨⟨z, hz, rfl⟩, hu⟩

theorem graph_contraction_naturality (f : X ⟶ Y) :
    f ▷ Δ[1] ≫ graph Y ▷ Δ[1] ≫ contraction Y = (graph X ▷ Δ[1] ≫ contraction X) ≫ map f := by
  rw [← comp_whiskerRight_assoc, graph_naturality, comp_whiskerRight_assoc,
    contraction_naturality, Category.assoc]

theorem comp_lift_eq {A B W V V' : SSet.{u}} (h : A ⟶ B) {a' : B ⟶ W} {b' : B ⟶ V'}
    {a : A ⟶ W} {b : A ⟶ V} {g : V ⟶ V'} (ha : h ≫ a' = a) (hb : h ≫ b' = b ≫ g) :
    h ≫ lift a' b' = lift a b ≫ W ◁ g := by
  rw [comp_lift, ha, hb, lift_whiskerLeft]

end subobjectSpace

end Canon
