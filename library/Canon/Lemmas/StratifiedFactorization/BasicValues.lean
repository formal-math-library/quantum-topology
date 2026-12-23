import Canon.Lemmas.StratifiedFactorization.MfldExtension

/-!
# The universal property of `Mfld(B)`

A `B`-manifold has a value in `B` on each basic over it.  A map to `Mfld(B)` over a map `φ` to
singular manifolds is the same as a map over `Bsc` to `B` from the basics over `φ`.

## Main definitions and results

* `BManifold.basicValue`: the value of a `B`-manifold on a basic over it.
* `BManifold.ofBasicValue`: the map to `Mfld(B)` of a map from the basics.
* `BManifold.hom_ext_basicValue`: a map to `Mfld(B)` is determined by its values.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {A A' : SSet.{1}}

/-- The manifold of a simplex of `Mfld(B)`. -/
theorem yonedaEquiv_fst {m : SimplexCategory} (a : SSet.stdSimplex.obj m ⟶ mfld B) :
    (yonedaEquiv a).1 = a ≫ forget B :=
  yonedaEquiv.injective (yonedaEquiv_comp a (forget B)).symm

variable (B) in
/-- The value of a `B`-manifold on a basic over it, for simplices of both. -/
def basicValue : basicsOver (forget B) ⟶ B.carrier where
  app m := ↾fun x => (yonedaEquiv (Subtype.val x).2.1).2.1.app m
    ⟨((Subtype.val x).1, 𝟙 _, (Subtype.val x).2.2), (Subtype.property x).1,
      (Subtype.property x).2.trans ((yonedaEquiv_fst _).symm.trans (Category.id_comp _).symm)⟩
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (yonedaEquiv (Subtype.val x).2.1).2.1 θ _)
    have e : yonedaEquiv (SSet.stdSimplex.map θ.unop ≫ (Subtype.val x).2.1) =
        (mfld B).map θ (yonedaEquiv (Subtype.val x).2.1) :=
      (yonedaEquiv_naturality θ.unop _).symm
    refine (mfld_app_congr e _ ⟨((SSet.stdSimplex.map θ.unop ≫ (Subtype.val x).1), 𝟙 _,
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ (Subtype.val x).2.2), ?_, ?_⟩ rfl).trans ?_
    · rw [ι₀_comp_assoc, (Subtype.property x).1, Category.assoc]
    · rw [ι₁_comp_assoc, (Subtype.property x).2, Category.id_comp, ← yonedaEquiv_fst]
      rfl
    · exact congrArg ((yonedaEquiv (Subtype.val x).2.1).2.1.app l) (Subtype.ext (Prod.ext rfl
        (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl)))

variable (B) in
/-- The value lies over the basic. -/
theorem basicValue_toBsc : basicValue B ≫ B.toBsc = basicsOver.toBsc (forget B) := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact ConcreteCategory.congr_hom (congr_app (yonedaEquiv (Subtype.val x).2.1).2.2 m) _

/-- The map to `Mfld(B)` over `φ` with given values on the basics over `φ`. -/
def ofBasicValue (φ : A ⟶ snglrNerve) (G : basicsOver φ ⟶ B.carrier)
    (hG : G ≫ B.toBsc = basicsOver.toBsc φ) : A ⟶ mfld B where
  app m := ↾fun k => ⟨(yonedaEquiv (n := m.unop)).symm k ≫ φ,
    basicsOver.map ((yonedaEquiv (n := m.unop)).symm k) φ ≫ G, by
      rw [Category.assoc, hG, basicsOver.map_toBsc]⟩
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun k => ?_
    have e : (yonedaEquiv (n := l.unop)).symm (A.map θ k) =
        SSet.stdSimplex.map θ.unop ≫ (yonedaEquiv (n := m.unop)).symm k :=
      (yonedaEquiv_symm_naturality_left _ _).symm
    refine mfld_ext ((congrArg (· ≫ φ) e).trans (Category.assoc _ _ _)) fun j z z' hz => ?_
    change G.app j _ = G.app j _
    refine congrArg (G.app j) (Subtype.ext ?_)
    change ((Subtype.val z).1, (Subtype.val z).2.1 ≫ (yonedaEquiv (n := l.unop)).symm (A.map θ k),
        (Subtype.val z).2.2) =
      ((Subtype.val z').1, ((Subtype.val z').2.1 ≫ SSet.stdSimplex.map θ.unop) ≫
        (yonedaEquiv (n := m.unop)).symm k, (Subtype.val z').2.2)
    rw [hz, e, Category.assoc]

section OfValue

variable (φ : A ⟶ snglrNerve) (G : basicsOver φ ⟶ B.carrier)
  (hG : G ≫ B.toBsc = basicsOver.toBsc φ)

/-- The map with given values lies over `φ`. -/
theorem ofBasicValue_forget : ofBasicValue φ G hG ≫ forget B = φ := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun k => ?_
  change yonedaEquiv ((yonedaEquiv (n := m.unop)).symm k ≫ φ) = φ.app m k
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The map with given values has these values. -/
theorem comap_ofBasicValue :
    basicsOver.comap (ofBasicValue φ G hG) (ofBasicValue_forget φ G hG) ≫ basicValue B = G := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : yonedaEquiv ((Subtype.val x).2.1 ≫ ofBasicValue φ G hG) =
      (ofBasicValue φ G hG).app m (yonedaEquiv (Subtype.val x).2.1) := yonedaEquiv_comp _ _
  refine (mfld_app_congr e _ ⟨((Subtype.val x).1, 𝟙 _, (Subtype.val x).2.2),
    (Subtype.property x).1, ?_⟩ rfl).trans ?_
  · refine (Subtype.property x).2.trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact congrArg (· ≫ φ) (Equiv.symm_apply_apply yonedaEquiv (Subtype.val x).2.1).symm
  · refine congrArg (G.app m) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl)))
    exact (Category.id_comp _).trans (Equiv.symm_apply_apply yonedaEquiv (Subtype.val x).2.1)

end OfValue

/-- The values of a map to `Mfld(B)` are those of the lifts that are its simplices. -/
theorem comap_basicValue_app {φ : A ⟶ snglrNerve} {u : A ⟶ mfld B} (hu : u ≫ forget B = φ)
    {m l : SimplexCategoryᵒᵖ} (k : A.obj m) (z : (basicsOver (u.app m k).1).obj l)
    (z' : (basicsOver φ).obj l) (hz : z'.1 = ((Subtype.val z).1,
      (Subtype.val z).2.1 ≫ (yonedaEquiv (n := m.unop)).symm k, (Subtype.val z).2.2)) :
    (basicsOver.comap u hu ≫ basicValue B).app l z' = (u.app m k).2.1.app l z := by
  obtain ⟨α, hα⟩ : ∃ α : l.unop ⟶ m.unop, SSet.stdSimplex.map α = (Subtype.val z).2.1 :=
    ⟨_, SSet.stdSimplex.map_preimage _⟩
  have e : yonedaEquiv ((Subtype.val z').2.1 ≫ u) = (mfld B).map α.op (u.app m k) := by
    rw [hz, ← hα]
    refine (congrArg yonedaEquiv (Category.assoc _ _ _)).trans ?_
    refine (yonedaEquiv_naturality α _).symm.trans (congrArg ((mfld B).map α.op) ?_)
    exact (yonedaEquiv_comp _ _).trans (congrArg (u.app m) (Equiv.apply_symm_apply _ k))
  refine (mfld_app_congr e _ ⟨((Subtype.val z).1, 𝟙 _, (Subtype.val z).2.2),
    (Subtype.property z).1, ?_⟩ (congrArg
      (fun t => (t.1, 𝟙 (SSet.stdSimplex.obj l.unop), t.2.2)) hz)).trans ?_
  · refine (Subtype.property z).2.trans ?_
    rw [← hα]
    exact (Category.id_comp _).symm
  · exact congrArg ((u.app m k).2.1.app l) (Subtype.ext (Prod.ext rfl
      (Prod.ext ((Category.id_comp _).trans hα) rfl)))

/-- A map to `Mfld(B)` is determined by its manifolds and its values on the basics over them. -/
theorem hom_ext_basicValue {φ : A ⟶ snglrNerve} {v w : A ⟶ mfld B} (hv : v ≫ forget B = φ)
    (hw : w ≫ forget B = φ)
    (h : basicsOver.comap v hv ≫ basicValue B = basicsOver.comap w hw ≫ basicValue B) : v = w := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun k => ?_
  have hφ : ∀ {u : A ⟶ mfld B}, u ≫ forget B = φ →
      (u.app m k).1 = (yonedaEquiv (n := m.unop)).symm k ≫ φ := fun {u} hu => by
    refine SSet.yonedaEquiv.injective ?_
    refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (φ.app m) (Equiv.apply_symm_apply _ k))).symm
    exact ConcreteCategory.congr_hom (congr_app hu m) k
  refine mfld_ext ((hφ hv).trans (hφ hw).symm) fun l z z' hz => ?_
  obtain ⟨x, hx⟩ : ∃ x : (basicsOver φ).obj l, x.1 = ((Subtype.val z).1,
      (Subtype.val z).2.1 ≫ (yonedaEquiv (n := m.unop)).symm k, (Subtype.val z).2.2) :=
    ⟨⟨_, (Subtype.property z).1, (Subtype.property z).2.trans
      ((congrArg (_ ≫ ·) (hφ hv)).trans (Category.assoc _ _ _).symm)⟩, rfl⟩
  refine (comap_basicValue_app hv k z x hx).symm.trans ?_
  rw [h]
  exact comap_basicValue_app hw k z' x (hx.trans (congrArg
    (fun t => (t.1, t.2.1 ≫ (yonedaEquiv (n := m.unop)).symm k, t.2.2)) hz))

end BManifold
