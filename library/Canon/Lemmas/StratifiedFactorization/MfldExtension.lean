/-
Maps into manifolds with a structure as maps out of basics.
-/
import Canon.Lemmas.StratifiedFactorization.BasicsOverExtension

/-!
# Maps into `Mfld(B)` over a map to singular manifolds

For `φ : K ⟶ Snglr` and a simplicial subset `K₀` of `K`, a map `K₀ ⟶ Mfld(B)` over `φ` gives a
map over `Bsc` to `B` on the basics over `φ` with point in `K₀`, and every extension of the
latter to all basics over `φ` gives an extension of the former to `K`.

## Main results

* `BManifold.mfld_ext`: simplices of `Mfld(B)` are equal when their manifolds and their values on
  all basics agree.
* `BManifold.exists_extension_of_value`: extensions of maps into `Mfld(B)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics}

/-- Simplices of `Mfld(B)` are equal when their manifolds agree and their lifts take equal values
on the basics with the same data. -/
theorem mfld_ext {m : SimplexCategoryᵒᵖ} {x y : (mfld B).obj m} (h : x.1 = y.1)
    (h' : ∀ (l : SimplexCategoryᵒᵖ) (z : (basicsOver x.1).obj l) (z' : (basicsOver y.1).obj l),
      z.1 = z'.1 → x.2.1.app l z = y.2.1.app l z') : x = y := by
  obtain ⟨σ, g, hg⟩ := x
  obtain ⟨τ, k, hk⟩ := y
  change σ = τ at h
  subst h
  obtain rfl : g = k := by
    apply NatTrans.ext
    funext l
    exact ConcreteCategory.hom_ext _ _ fun z => h' l z z rfl
  rfl

/-- Equal simplices of `Mfld(B)` take equal values on the basics with the same data. -/
theorem mfld_app_congr {m : SimplexCategoryᵒᵖ} {x y : (mfld B).obj m} (h : x = y)
    {l : SimplexCategoryᵒᵖ} (z : (basicsOver x.1).obj l) (z' : (basicsOver y.1).obj l)
    (hz : z.1 = z'.1) : x.2.1.app l z = y.2.1.app l z' := by
  subst h
  rw [Subtype.ext hz]

section Value

variable {K : SSet.{1}} (φ : K ⟶ snglrNerve) (K₀ : K.Subcomplex)
  (g₀ : (K₀ : SSet.{1}) ⟶ mfld B) (h : g₀ ≫ forget B = K₀.ι ≫ φ)

include h in
/-- The manifold of the value of a map at the point of a simplex of basics over it. -/
theorem value_fst {m : SimplexCategoryᵒᵖ}
    (x : (K₀.preimage (basicsOver.base φ) : SSet.{1}).obj m) :
    (g₀.app m ⟨_, x.2⟩).1 = (Subtype.val x.1).2.1 ≫ φ := by
  apply yonedaEquiv.injective
  exact (ConcreteCategory.congr_hom (congr_app h m) ⟨_, x.2⟩).trans
    (yonedaEquiv_comp (Subtype.val x.1).2.1 φ).symm

/-- The map to `B` on the basics with point in `K₀` that a map of `K₀` to `Mfld(B)` gives. -/
def value : (K₀.preimage (basicsOver.base φ) : SSet.{1}) ⟶ B.carrier where
  app m := ↾fun x => (g₀.app m ⟨_, x.2⟩).2.1.app m
    ⟨((Subtype.val x.1).1, 𝟙 _, (Subtype.val x.1).2.2), x.1.2.1,
      x.1.2.2.trans ((value_fst φ K₀ g₀ h x).symm.trans (Category.id_comp _).symm)⟩
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (g₀.app m ⟨_, x.2⟩).2.1 θ _)
    have e : g₀.app l ⟨_, ((K₀.preimage (basicsOver.base φ) : SSet.{1}).map θ x).2⟩ =
          (mfld B).map θ (g₀.app m ⟨_, x.2⟩) := by
      refine Eq.trans (congrArg (g₀.app l) (Subtype.ext ?_)) (NatTrans.naturality_apply g₀ θ _)
      exact NatTrans.naturality_apply (basicsOver.base φ) θ x.1
    refine (mfld_app_congr e _ ⟨((SSet.stdSimplex.map θ.unop ≫ (Subtype.val x.1).1), 𝟙 _,
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ (Subtype.val x.1).2.2),
      by rw [ι₀_comp_assoc, x.1.2.1, Category.assoc],
      by rw [ι₁_comp_assoc, x.1.2.2, ← value_fst φ K₀ g₀ h x, Category.id_comp]; rfl⟩ rfl).trans ?_
    exact congrArg ((g₀.app m ⟨_, x.2⟩).2.1.app l) (Subtype.ext (Prod.ext rfl
      (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl)))

/-- The map on the basics lies over the basics. -/
theorem value_toBsc : value φ K₀ g₀ h ≫ B.toBsc = Subcomplex.ι _ ≫ basicsOver.toBsc φ := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact ConcreteCategory.congr_hom (congr_app (g₀.app m ⟨_, x.2⟩).2.2 m) _

/-- An extension of the map on the basics gives one of the map into `Mfld(B)`. -/
theorem exists_extension_of_value (G : basicsOver φ ⟶ B.carrier)
    (hG : G ≫ B.toBsc = basicsOver.toBsc φ) (hG' : Subcomplex.ι _ ≫ G = value φ K₀ g₀ h) :
    ∃ g : K ⟶ mfld B, g ≫ forget B = φ ∧ K₀.ι ≫ g = g₀ := by
  let g : K ⟶ mfld B :=
    { app := fun m => ↾fun k => ⟨(yonedaEquiv (n := m.unop)).symm k ≫ φ,
        basicsOver.map ((yonedaEquiv (n := m.unop)).symm k) φ ≫ G, by
          rw [Category.assoc, hG, basicsOver.map_toBsc]⟩,
      naturality := fun m l θ => by
        refine ConcreteCategory.hom_ext _ _ fun k => ?_
        have e : (yonedaEquiv (n := l.unop)).symm (K.map θ k) =
            SSet.stdSimplex.map θ.unop ≫ (yonedaEquiv (n := m.unop)).symm k :=
          (yonedaEquiv_symm_naturality_left _ _).symm
        refine mfld_ext ((congrArg (· ≫ φ) e).trans (Category.assoc _ _ _)) fun j z z' hz => ?_
        change G.app j _ = G.app j _
        refine congrArg (G.app j) (Subtype.ext ?_)
        change ((Subtype.val z).1, (Subtype.val z).2.1 ≫ (yonedaEquiv (n := l.unop)).symm (K.map θ k),
            (Subtype.val z).2.2) =
          ((Subtype.val z').1, ((Subtype.val z').2.1 ≫ SSet.stdSimplex.map θ.unop) ≫
            (yonedaEquiv (n := m.unop)).symm k, (Subtype.val z').2.2)
        rw [hz, e, Category.assoc] }
  refine ⟨g, ?_, ?_⟩
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun k => ?_
    change yonedaEquiv ((yonedaEquiv (n := m.unop)).symm k ≫ φ) = φ.app m k
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    have hu : (g₀.app m u).1 = (yonedaEquiv (n := m.unop)).symm u.1 ≫ φ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (congr_app h m) u
    refine mfld_ext hu.symm fun l z z' hz => ?_
    obtain ⟨a, ha⟩ : ∃ a : l.unop ⟶ m.unop, SSet.stdSimplex.map a = (Subtype.val z).2.1 :=
      ⟨_, SSet.stdSimplex.map_preimage _⟩
    let x : (basicsOver φ).obj l := ⟨((Subtype.val z).1,
      (Subtype.val z).2.1 ≫ (yonedaEquiv (n := m.unop)).symm u.1, (Subtype.val z).2.2), z.2.1,
      z.2.2.trans (Category.assoc _ _ _).symm⟩
    have hxu : (basicsOver.base φ).app l x = K.map a.op u.1 := by
      change yonedaEquiv ((Subtype.val z).2.1 ≫ _) = _
      rw [← ha]
      exact (yonedaEquiv_naturality a _).symm.trans
        (congrArg _ (Equiv.apply_symm_apply _ _))
    have hx : (basicsOver.base φ).app l x ∈ K₀.obj l := by
      rw [hxu]
      exact K₀.map a.op u.2
    have e : g₀.app l ⟨_, hx⟩ = (mfld B).map a.op (g₀.app m u) :=
      (congrArg (g₀.app l) (Subtype.ext hxu)).trans (NatTrans.naturality_apply g₀ a.op u)
    refine (ConcreteCategory.congr_hom (congr_app hG' l) ⟨x, hx⟩).trans ?_
    change (g₀.app l ⟨_, hx⟩).2.1.app l _ = _
    refine (mfld_app_congr e _ ⟨((Subtype.val z).1, 𝟙 _, (Subtype.val z).2.2), z.2.1,
      (z.2.2.trans ?_).trans (Category.id_comp _).symm⟩ rfl).trans
      (congrArg ((g₀.app m u).2.1.app l) (Subtype.ext ?_))
    · change _ = SSet.stdSimplex.map a ≫ (g₀.app m u).1
      rw [hu, ha]
      rfl
    · refine Eq.trans ?_ hz
      exact Prod.ext rfl (Prod.ext ((Category.id_comp _).trans ha) rfl)

end Value

end BManifold
