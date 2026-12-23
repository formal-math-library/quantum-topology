import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Extending maps simplex by simplex of a base

Let `π : P ⟶ T`. A map on a subcomplex of `P` extends to `P` as soon as, over every simplex of
`T`, a map given over its boundary and on that subcomplex extends over the simplex: the partial
maps over the simplices of `T` form a simplicial set over `T` with the right lifting property
against boundary inclusions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {P T E : SSet.{u}} (π : P ⟶ T)

/-- The pullback of `P` to a simplex of `T`. -/
def overSimplex {m : SimplexCategoryᵒᵖ} (t : T.obj m) :
    (stdSimplex.obj m.unop ⊗ P).Subcomplex where
  obj l := {z | T.map (stdSimplex.objEquiv z.1).op t = π.app l z.2}
  map {l l'} φ := by
    rintro ⟨p, x⟩ h
    change T.map (stdSimplex.objEquiv ((stdSimplex.obj m.unop).map φ p)).op t =
      π.app l' (P.map φ x)
    rw [NatTrans.naturality_apply, ← h, ← T.map_comp_apply]
    rfl

/-- The part of the pullback of `P` to a simplex which lies over its boundary or over a given
subcomplex of `P`. -/
def overPart (A : P.Subcomplex) {n : ℕ} (t : T _⦋n⦌) : ((Δ[n] : SSet.{u}) ⊗ P).Subcomplex :=
  overSimplex π t ⊓ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd A

theorem overPart_le (A : P.Subcomplex) {n : ℕ} (t : T _⦋n⦌) : overPart π A t ≤ overSimplex π t :=
  inf_le_left

variable {A : P.Subcomplex} (f : (A : SSet.{u}) ⟶ E)

/-- A map over a simplex of `T` extending a given map. -/
structure OverExtension (m : SimplexCategoryᵒᵖ) where
  /-- The simplex of `T`. -/
  point : T.obj m
  /-- The map over it. -/
  hom : (overSimplex π point : SSet.{u}) ⟶ E
  /-- It extends the given map. -/
  agrees : ∀ {l} (z : (overSimplex π point : SSet.{u}).obj l) (h : z.1.2 ∈ A.obj l),
    hom.app l z = f.app l ⟨z.1.2, h⟩

namespace OverExtension

variable {π f}

theorem eq_of {m : SimplexCategoryᵒᵖ} {r r' : OverExtension π f m} (h : r.point = r'.point)
    (h' : ∀ l z hz hz', r.hom.app l ⟨z, hz⟩ = r'.hom.app l ⟨z, hz'⟩) : r = r' := by
  obtain ⟨t, g, _⟩ := r
  obtain ⟨t', g', _⟩ := r'
  obtain rfl : t = t' := h
  obtain rfl : g = g' :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ h' l z.1 z.2 z.2
  rfl

end OverExtension

/-- The maps over simplices of `T` which extend a given map. -/
noncomputable def overExtensions : SSet.{u} where
  obj m := OverExtension π f m
  map {m m'} φ := ↾fun r ↦
    { point := T.map φ r.point
      hom := Subcomplex.lift ((overSimplex π (T.map φ r.point)).ι ≫ stdSimplex.map φ.unop ▷ P)
        (by
          rintro l - ⟨⟨⟨p, x⟩, h⟩, rfl⟩
          refine Eq.trans ?_ h
          rw [← T.map_comp_apply]
          rfl) ≫ r.hom
      agrees := fun z h ↦ r.agrees _ h }
  map_id m := ConcreteCategory.hom_ext _ _ fun r ↦ OverExtension.eq_of (T.map_id_apply _ _)
    fun l z _ hz ↦ by
      change r.hom.app l ⟨((stdSimplex.map (𝟙 m.unop)).app l z.1, z.2), _⟩ = r.hom.app l ⟨z, hz⟩
      exact congrArg (r.hom.app l) (Subtype.ext (Prod.ext
        (stdSimplex.objEquiv.injective (Category.comp_id (stdSimplex.objEquiv z.1))) rfl))
  map_comp {X Y Z} φ ψ := ConcreteCategory.hom_ext _ _ fun r ↦
    OverExtension.eq_of (T.map_comp_apply _ _ _) fun l z _ _ ↦ by
      change r.hom.app l ⟨((stdSimplex.map (ψ.unop ≫ φ.unop)).app l z.1, z.2), _⟩ =
        r.hom.app l ⟨((stdSimplex.map φ.unop).app l ((stdSimplex.map ψ.unop).app l z.1), z.2), _⟩
      exact congrArg (r.hom.app l) (Subtype.ext (Prod.ext
        (stdSimplex.objEquiv.injective
          (Category.assoc (stdSimplex.objEquiv z.1) ψ.unop φ.unop).symm) rfl))

namespace overExtensions

/-- The simplex below a map over a simplex. -/
noncomputable def proj : overExtensions π f ⟶ T where
  app _ := ↾fun r ↦ OverExtension.point r
  naturality _ _ _ := rfl

variable {π f}

/-- The value of a map over a simplex at the simplices over the simplex itself. -/
noncomputable def value {l : SimplexCategoryᵒᵖ} (r : (overExtensions π f).obj l) (x : P.obj l)
    (h : (proj π f).app l r = π.app l x) : E.obj l :=
  (OverExtension.hom r).app l ⟨(stdSimplex.objEquiv.symm (𝟙 l.unop), x), by
    change T.map (stdSimplex.objEquiv _).op r.point = π.app l x
    rw [Equiv.apply_symm_apply]
    exact (T.map_id_apply _ _).trans h⟩

theorem value_congr {l : SimplexCategoryᵒᵖ} {r r' : (overExtensions π f).obj l} (hr : r = r')
    {x : P.obj l} (h : (proj π f).app l r = π.app l x) (h' : (proj π f).app l r' = π.app l x) :
    value r x h = value r' x h' := by
  subst hr
  rfl

theorem value_eq {l : SimplexCategoryᵒᵖ} (r : (overExtensions π f).obj l) (x : P.obj l)
    (h : (proj π f).app l r = π.app l x) (hx : x ∈ A.obj l) :
    value r x h = f.app l ⟨x, hx⟩ :=
  OverExtension.agrees r _ hx

theorem value_map {l l' : SimplexCategoryᵒᵖ} (φ : l ⟶ l') (r : (overExtensions π f).obj l)
    (x : P.obj l) (h : (proj π f).app l r = π.app l x)
    (h' : (proj π f).app l' ((overExtensions π f).map φ r) = π.app l' (P.map φ x)) :
    value ((overExtensions π f).map φ r) (P.map φ x) h' = E.map φ (value r x h) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (OverExtension.hom r) φ _)
  refine congrArg ((OverExtension.hom r).app l') (Subtype.ext (Prod.ext ?_ rfl))
  refine stdSimplex.objEquiv.injective ?_
  change 𝟙 l'.unop ≫ φ.unop = φ.unop ≫ 𝟙 l.unop
  rw [Category.id_comp, Category.comp_id]

/-- Maps over the simplices lift against boundary inclusions when they extend from boundaries. -/
theorem hasLiftingProperty_boundary
    (hext : ∀ {n : ℕ} (t : T _⦋n⦌) (g : (overPart π A t : SSet.{u}) ⟶ E),
      (∀ l z (h : z.1.2 ∈ A.obj l), g.app l z = f.app l ⟨z.1.2, h⟩) →
      ∃ g' : (overSimplex π t : SSet.{u}) ⟶ E,
        Subcomplex.homOfLE (overPart_le π A t) ≫ g' = g) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (proj π f) := by
  classical
  refine ⟨fun {u σ} sq ↦ ?_⟩
  let t : T _⦋n⦌ := yonedaEquiv σ
  have hσ : ∀ {l} (p : (Δ[n] : SSet.{u}).obj l),
      σ.app l p = T.map (stdSimplex.objEquiv p).op t := fun {l} p ↦ by
    refine Eq.trans ?_ (NatTrans.naturality_apply σ _ _)
    exact congrArg (σ.app l) (stdSimplex.objEquiv.injective
      (Category.comp_id (stdSimplex.objEquiv p)).symm)
  have mem : ∀ {l} {z : ((Δ[n] : SSet.{u}) ⊗ P).obj l}, z ∈ (overPart π A t).obj l →
      z.2 ∉ A.obj l → z.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l := by
    rintro l z ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ hA
    exacts [absurd h hA, h]
  have base : ∀ {l} {z : ((Δ[n] : SSet.{u}) ⊗ P).obj l} (hz : z ∈ (overPart π A t).obj l)
      (hp : z.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l),
      (proj π f).app l (u.app l ⟨z.1, hp⟩) = π.app l z.2 := fun {l z} hz hp ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) ⟨z.1, hp⟩).trans
      ((hσ z.1).trans hz.1)
  let g : (overPart π A t : SSet.{u}) ⟶ E :=
    { app := fun l ↦ ↾fun z ↦ if h : z.1.2 ∈ A.obj l then f.app l ⟨z.1.2, h⟩
        else value (u.app l ⟨z.1.1, mem z.2 h⟩) z.1.2 (base z.2 _)
      naturality := fun l l' φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨p, x⟩, hz⟩ ↦ by
        change (if h : P.map φ x ∈ A.obj l' then f.app l' ⟨_, h⟩
            else value (u.app l' ⟨(Δ[n] : SSet.{u}).map φ p, _⟩) (P.map φ x) _) =
          E.map φ (if h : x ∈ A.obj l then f.app l ⟨x, h⟩
            else value (u.app l ⟨p, _⟩) x _)
        by_cases h : x ∈ A.obj l
        · rw [dif_pos h, dif_pos (show P.map φ x ∈ A.obj l' from A.map φ h)]
          exact NatTrans.naturality_apply f φ ⟨x, h⟩
        · rw [dif_neg h]
          have hu : u.app l' ⟨(Δ[n] : SSet.{u}).map φ p, Subfunctor.map _ φ (mem hz h)⟩ =
              (overExtensions π f).map φ (u.app l ⟨p, mem hz h⟩) :=
            NatTrans.naturality_apply u φ ⟨p, mem hz h⟩
          have h' := base ((overPart π A t).map φ hz) (Subfunctor.map _ φ (mem hz h))
          have key : value _ (P.map φ x) h' = E.map φ (value _ x (base hz (mem hz h))) :=
            (value_congr hu h' (hu ▸ h')).trans (value_map φ _ _ _ _)
          split_ifs with h''
          · rw [← key]
            exact (value_eq _ _ h' h'').symm
          · exact key }
  have hg : ∀ l z (h : z.1.2 ∈ A.obj l), g.app l z = f.app l ⟨z.1.2, h⟩ :=
    fun l z h ↦ dif_pos h
  obtain ⟨g', hg'⟩ := hext t g hg
  let r : OverExtension π f (op ⦋n⦌) :=
    { point := t
      hom := g'
      agrees := fun {l} z h ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app hg' l)
        ⟨z.1, z.2, Or.inl ⟨trivial, h⟩⟩).trans (hg l _ h) }
  let R : (Δ[n] : SSet.{u}) ⟶ overExtensions π f := yonedaEquiv.symm r
  refine ⟨⟨⟨R, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, hp⟩ ↦ ?_
    have hpoint : (proj π f).app l ((overExtensions π f).map (stdSimplex.objEquiv p).op r) =
        (proj π f).app l (u.app l ⟨p, hp⟩) :=
      (hσ p).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) ⟨p, hp⟩).symm
    refine OverExtension.eq_of hpoint fun k ⟨e, x⟩ hz hz' ↦ ?_
    have hp' : (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv e).op p ∈
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj k := Subfunctor.map _ _ hp
    have hov : (((Δ[n] : SSet.{u}).map (stdSimplex.objEquiv e).op p, x) :
        ((Δ[n] : SSet.{u}) ⊗ P).obj k) ∈ (overPart π A t).obj k := by
      refine ⟨?_, Or.inr ⟨hp', trivial⟩⟩
      refine Eq.trans ?_ hz
      change T.map (stdSimplex.objEquiv e ≫ stdSimplex.objEquiv p).op t =
        T.map (stdSimplex.objEquiv e).op (T.map (stdSimplex.objEquiv p).op t)
      rw [← T.map_comp_apply, ← op_comp]
    change g'.app k ⟨_, hov.1⟩ = _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg' k) ⟨_, hov⟩).trans ?_
    by_cases hx : x ∈ A.obj k
    · exact (hg k ⟨_, hov⟩ hx).trans (OverExtension.agrees (u.app l ⟨p, hp⟩) ⟨_, hz'⟩ hx).symm
    · refine (dif_neg hx).trans ?_
      have hu : u.app k ⟨(Δ[n] : SSet.{u}).map (stdSimplex.objEquiv e).op p, hp'⟩ =
          (overExtensions π f).map (stdSimplex.objEquiv e).op (u.app l ⟨p, hp⟩) :=
        NatTrans.naturality_apply u _ ⟨p, hp⟩
      refine (value_congr hu (base hov hp') (hu ▸ base hov hp')).trans ?_
      refine congrArg ((OverExtension.hom (u.app l ⟨p, hp⟩)).app k) (Subtype.ext (Prod.ext ?_ rfl))
      exact stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv e))
  · refine yonedaEquiv.injective ?_
    exact yonedaEquiv_comp R (proj π f) ▸
      congrArg ((proj π f).app _) (yonedaEquiv.apply_symm_apply r)

end overExtensions

/-- A map on a subcomplex extends if, over each simplex of the base, maps given over the boundary
and on the subcomplex extend over the simplex. -/
theorem exists_extension_of_overSimplex
    (hext : ∀ {n : ℕ} (t : T _⦋n⦌) (g : (overPart π A t : SSet.{u}) ⟶ E),
      (∀ l z (h : z.1.2 ∈ A.obj l), g.app l z = f.app l ⟨z.1.2, h⟩) →
      ∃ g' : (overSimplex π t : SSet.{u}) ⟶ E,
        Subcomplex.homOfLE (overPart_le π A t) ≫ g' = g) :
    ∃ F : P ⟶ E, A.ι ≫ F = f := by
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (overExtensions.proj π f) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact overExtensions.hasLiftingProperty_boundary hext n
  have := hq (⊥ : T.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : T.Subcomplex).ι
      (overExtensions.proj π f) (𝟙 T) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : ∀ {l} (x : P.obj l),
      (overExtensions.proj π f).app l (sq.lift.app l (π.app l x)) = π.app l x := fun {l} x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right l) (π.app l x)
  refine ⟨{ app := fun l ↦ ↾fun x ↦ overExtensions.value (sq.lift.app l (π.app l x)) x (hs x)
            naturality := fun l l' φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }, ?_⟩
  · have h := (NatTrans.naturality_apply π φ x)
    have hu : sq.lift.app l' (π.app l' (P.map φ x)) =
        (overExtensions π f).map φ (sq.lift.app l (π.app l x)) := by
      rw [h]
      exact NatTrans.naturality_apply sq.lift φ _
    exact (overExtensions.value_congr hu (hs _) (hu ▸ hs _)).trans
      (overExtensions.value_map φ _ x (hs x) _)
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      overExtensions.value_eq _ _ (hs x.1) x.2

end SSet
