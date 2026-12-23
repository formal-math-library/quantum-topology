import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne

/-!
# Transitivity of colimits of left extended diagrams

If a diagram on the nerve of `L` is left extended along a full inclusion `j : K ⥤ L`, restriction
of its cocones to `K` is a trivial fibration, so a cocone is a colimit cocone when its restriction
is. Families of cocones are extended as sections of a constant diagram on a point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {X : SSet.{u}}

/-- The functor to a point. -/
abbrev pointBase (L : Type) [SmallCategory L] : L ⥤ Discrete PUnit.{1} :=
  (Functor.const L).obj ⟨⟨⟩⟩

namespace NerveSection

variable {Y : SSet.{0}} {p : Y ⟶ nerve (Discrete PUnit.{1})}

/-- A map as a section of a constant diagram. -/
def ofMap (f : SSet.uliftFunctor.{u, 0}.obj Y ⟶ X) :
    NerveSection p ((Functor.const (Discrete PUnit.{1})).obj X) where
  app {m} y := f.app m (⟨y⟩ : ULift.{u} (Y.obj m))
  compat {_ _} g y := NatTrans.naturality_apply f g (⟨y⟩ : ULift.{u} (Y.obj _))

/-- A section of a constant diagram as a map. -/
def toMap (s : NerveSection p ((Functor.const (Discrete PUnit.{1})).obj X)) :
    SSet.uliftFunctor.{u, 0}.obj Y ⟶ X where
  app _ := ↾fun y ↦ s.app y.down
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun y ↦ s.compat g y.down

/-- For a constant diagram, left extended means that the cone over each comma category is a
colimit. -/
theorem isLeftExtended_of_toMap {K L : Type} [SmallCategory K] [SmallCategory L] {j : K ⥤ L}
    (t : NerveSection (nerveMap (pointBase L)) ((Functor.const (Discrete PUnit.{1})).obj X))
    (f : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X) (hf : t.toMap = f)
    (h : ∀ d : L, SSet.IsColimitCylinder
      (nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (commaProj j d)) ≫ f)
      (f.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩)) :
    t.IsLeftExtended j := by
  subst hf
  intro d c a β _
  exact (h d).exists_homotopy

end NerveSection

/-- A faithful functor injective on objects gives an inclusion of nerves. -/
theorem mono_uliftFunctor_map_nerveMap {K L : Type} [SmallCategory K] [SmallCategory L]
    (j : K ⥤ L) [j.Faithful] (hj : Function.Injective j.obj) :
    Mono (SSet.uliftFunctor.{u, 0}.map (nerveMap j)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  refine (mono_iff_injective _).2 fun x y h ↦ ?_
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  replace h : (show ComposableArrows K m.unop.len from x) ⋙ j =
      (show ComposableArrows K m.unop.len from y) ⋙ j := congrArg ULift.down h
  refine congrArg ULift.up (CategoryTheory.Functor.ext
    (fun i ↦ hj (CategoryTheory.Functor.congr_obj h i)) fun i i' f ↦ j.map_injective ?_)
  rw [j.map_comp, j.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

open SSet in
/-- Restriction of cocones under a left extended diagram along a full inclusion is a trivial
fibration. -/
theorem rlp_reindex_of_leftExtended {K L : Type} [SmallCategory K] [SmallCategory L] (j : K ⥤ L)
    [j.Full] [j.Faithful] (hj : Function.Injective j.obj) [SSet.Quasicategory X]
    (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X)
    (hconst : ∀ (d : L) (x : X _⦋0⦌), IsColimitCylinder (SSet.const x :
      SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j d)) ⊗ Δ[1] ⟶ X) x)
    (hext : ∀ d : L, IsColimitCylinder (nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F)
      (F.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex (SSet.uliftFunctor.{u, 0}.map (nerveMap j)) F) := by
  have := mono_uliftFunctor_map_nerveMap.{u} j hj
  refine coconeSpace_o.rlp_reindex_of_extension _ F fun n a k k₀ k₁ ↦ ?_
  let R := Subcomplex.range (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
  let U := R.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let C := U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let A₀ : ((Δ[n] : SSet.{0}) ⊗ Δ[1]).Subcomplex := (∂Δ[n]).unionProd ∂Δ[1]
  have w := coconeEnds_compat U F a k k₀ k₁
  have hC := Subcomplex.unionProd.isPushout U (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let f : (C : SSet.{u}) ⟶ X := hC.desc (coconeEnds F a) k w
  -- the point of the cylinder given by a chain and two simplices
  let pt : ∀ {m}, (nerve L).obj m → ((Δ[n] : SSet.{0}) ⊗ Δ[1]).obj m →
      ((SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[n]) ⊗ Δ[1]).obj m := fun {m} b y ↦
    ((⟨b⟩, (stdSimplexUliftIso n).hom.app m ⟨y.1⟩), (stdSimplexUliftIso 1).hom.app m ⟨y.2⟩)
  have fk : ∀ {m} (z : (U : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m)
      (hz : ((z.1, e) : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) ∈ C.obj m),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc (coconeEnds F a) k w) m)
      ((z, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) (hp : p ∈ C.obj m)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m),
      f.app m ⟨p, hp⟩ = if stdSimplex.asOrderHom p.2 0 = 0 then F.app m p.1.1
        else a.app m p.1.2 := fun {m} p hp he ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) k w) m)
      ((p.1, ⟨p.2, he⟩) : ((_ ⊗ Δ[n]) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  have up₁ : ∀ {m} {e : (Δ[1] : SSet.{0}).obj m},
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
      (stdSimplexUliftIso 1).hom.app m ⟨e⟩ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
    fun h ↦ h
  have memA : ∀ {m} (b : (nerve L).obj m) (y : ((Δ[n] : SSet.{0}) ⊗ Δ[1]).obj m),
      y ∈ A₀.obj m → pt b y ∈ C.obj m := fun b y hy ↦
    hy.imp (fun h ↦ ⟨trivial, h.2⟩) fun h ↦ ⟨Or.inl ⟨trivial, h.1⟩, trivial⟩
  have memB : ∀ {m} (b : (nerve K).obj m) (y : ((Δ[n] : SSet.{0}) ⊗ Δ[1]).obj m),
      pt ((nerveMap j).app m b) y ∈ C.obj m := fun b y ↦
    Or.inr ⟨Or.inr ⟨⟨⟨b⟩, rfl⟩, trivial⟩, trivial⟩
  have hv : ∀ e : (Δ[1] : SSet.{0}) _⦋0⦌,
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun e ↦ by
    rw [boundary_obj_eq_univ 0 1]; trivial
  let gA : SSet.uliftFunctor.{u, 0}.obj (nerve L ⊗ (A₀ : SSet.{0})) ⟶ X :=
    { app m := ↾fun p ↦ f.app m ⟨pt p.down.1 p.down.2.1, memA _ _ p.down.2.2⟩
      naturality m m' g := ConcreteCategory.hom_ext _ _ fun p ↦
        (NatTrans.naturality_apply f g
          (⟨pt p.down.1 p.down.2.1, memA _ _ p.down.2.2⟩ : (C : SSet.{u}).obj m)) }
  let gB : SSet.uliftFunctor.{u, 0}.obj (nerve K ⊗ ((Δ[n] : SSet.{0}) ⊗ Δ[1])) ⟶ X :=
    { app m := ↾fun p ↦ f.app m ⟨pt ((nerveMap j).app m p.down.1) p.down.2, memB _ _⟩
      naturality m m' g := ConcreteCategory.hom_ext _ _ fun p ↦
        (NatTrans.naturality_apply f g
          (⟨pt ((nerveMap j).app m p.down.1) p.down.2, memB _ _⟩ : (C : SSet.{u}).obj m)) }
  let sA : NerveSection (fst (nerve L) (A₀ : SSet.{0}) ≫ nerveMap (pointBase L))
      ((Functor.const (Discrete PUnit.{1})).obj X) := NerveSection.ofMap gA
  have hA : ∀ v : (A₀ : SSet.{0}) _⦋0⦌,
      (sA.pullback (lift (𝟙 _) (SSet.const v))).IsLeftExtended j := by
    rintro ⟨⟨x, e⟩, hv'⟩
    by_cases h : stdSimplex.asOrderHom e 0 = 0
    · refine NerveSection.isLeftExtended_of_toMap _ F ?_ hext
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
      refine (fe (pt b (((A₀ : SSet.{0}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
          ⟨(x, e), hv'⟩)).1)
        _ (up₁ ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv e)))).trans (if_pos ?_)
      exact h
    · let z := a.app (op ⦋0⦌) ((stdSimplexUliftIso n).hom.app _ ⟨x⟩)
      refine NerveSection.isLeftExtended_of_toMap _ (SSet.const z) ?_ fun d ↦ ?_
      · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
        refine (fe (pt b (((A₀ : SSet.{0}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
            ⟨(x, e), hv'⟩)).1)
          _ (up₁ ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv e)))).trans
          ((if_neg ?_).trans ?_)
        · exact h
        · exact NatTrans.naturality_apply a _ ((stdSimplexUliftIso n).hom.app (op ⦋0⦌) ⟨x⟩)
      · simpa using hconst d z
  obtain ⟨s, hs₁, hs₂, -⟩ := NerveSection.exists_leftExtension (fun _ ↦ ‹SSet.Quasicategory X›) j hj
    A₀.ι sA (NerveSection.ofMap gB)
    (fun {m} x ↦ HEq.rfl) hA fun v ↦
      ⟨sA.pullback (lift (𝟙 _) (SSet.const ⟨v, Or.inl ⟨trivial, hv v.2⟩⟩)), hA _,
        fun {m} x ↦ HEq.rfl⟩
  let q : (SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[n]) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u, 0}.obj (nerve L ⊗ ((Δ[n] : SSet.{0}) ⊗ Δ[1])) :=
    { app m := ↾fun p ↦ ⟨(p.1.1.down, (((stdSimplexUliftIso n).inv.app m p.1.2).down,
        ((stdSimplexUliftIso 1).inv.app m p.2).down))⟩ }
  refine ⟨q ≫ s.toMap, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv (stdSimplex.obj₀Equiv.symm 0))
    refine (eq_of_heq (hs₁ (m := m) (b, ⟨(_, _), Or.inl ⟨trivial, he⟩⟩))).trans ?_
    exact (fe (pt b _) _ (up₁ he)).trans (if_pos rfl)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₁ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv (stdSimplex.obj₀Equiv.symm 1))
    refine (eq_of_heq (hs₁ (m := m) (b, ⟨(_, _), Or.inl ⟨trivial, he⟩⟩))).trans ?_
    exact (fe (pt b _) _ (up₁ he)).trans (if_neg one_ne_zero)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨b⟩, x⟩, hz⟩, e⟩ ↦ ?_
    let x₀ := ((stdSimplexUliftIso n).inv.app m x).down
    let e₀ := ((stdSimplexUliftIso 1).inv.app m e).down
    rcases hz with ⟨-, hx⟩ | ⟨⟨⟨b'⟩, hb⟩, -⟩
    · have hx₀ : x₀ ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj m := hx
      refine (eq_of_heq (hs₁ (m := m) (b, ⟨(x₀, e₀), Or.inr ⟨hx₀, trivial⟩⟩))).trans ?_
      exact fk ⟨(⟨b⟩, x), Or.inl ⟨trivial, hx⟩⟩ e _
    · obtain rfl : (nerveMap j).app m b' = b := congrArg ULift.down hb
      refine (eq_of_heq (hs₂ (m := m) (b', (x₀, e₀)))).trans ?_
      exact fk ⟨(⟨(nerveMap j).app m b'⟩, x), Or.inr ⟨⟨⟨b'⟩, rfl⟩, trivial⟩⟩ e _

open SSet in
/-- A cocone under a left extended diagram is a colimit cocone exactly when its restriction along
the inclusion is one. -/
theorem isColimitCocone_reindex_of_leftExtended {K L : Type} [SmallCategory K] [SmallCategory L]
    (j : K ⥤ L) [j.Full] [j.Faithful] (hj : Function.Injective j.obj) [SSet.Quasicategory X]
    (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X)
    (hconst : ∀ (d : L) (x : X _⦋0⦌), IsColimitCylinder (SSet.const x :
      SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j d)) ⊗ Δ[1] ⟶ X) x)
    (hext : ∀ d : L, IsColimitCylinder (nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F)
      (F.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩))
    {z : X _⦋0⦌} (H : Homotopy F (SSet.const z))
    (H' : Homotopy (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ F) (SSet.const z))
    (h : H'.h = SSet.uliftFunctor.{u, 0}.map (nerveMap j) ▷ Δ[1] ≫ H.h) :
    IsColimitCocone_o (coconeSpace_o.ofHomotopy H') ↔ IsColimitCocone_o (coconeSpace_o.ofHomotopy H) := by
  have e : (coconeSpace_o.reindex (SSet.uliftFunctor.{u, 0}.map (nerveMap j)) F).app _
      (coconeSpace_o.ofHomotopy H) = coconeSpace_o.ofHomotopy H' := by
    refine CoconeSimplex.ext rfl ?_
    show (_ ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ H.h = fst _ _ ▷ Δ[1] ≫ H'.h
    rw [h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]
  rw [← e]
  exact isInitialVertex_map_iff_of_rlp (rlp_reindex_of_leftExtended j hj F hconst hext) _

end Canon
