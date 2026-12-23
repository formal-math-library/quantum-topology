import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SectionArrows
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyObjects

/-!
# Families of objects and their adjuncts

Let `F` be left adjoint to `G` over a base, and consider families of objects.  A family of arrows
that are bijective on the arrows out of the values of `F` becomes an equivalence under `G`, and a
family of couniversal arrows from `F a` to `b` gives an equivalence of `a` with `G b`.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_of_bijective_comp`,
  `SatakeTheory.areNaturallyEquivalentOver_of_couniversal`: the two kinds of arrows.
* `SatakeTheory.IsFamilyObject.exists_map_iso`: families with equivalent values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

variable {B K : SSet.{u}} {M N : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B}
  [InnerFibration m] [InnerFibration n] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}
  (hadj : adj.IsOver m n) {t : K ⟶ B}

/-- **Arrows that the values of `F` see as isomorphisms** become equivalences under the right
adjoint, also in families. -/
theorem areNaturallyEquivalentOver_of_bijective_comp {h : K ⊗ Δ[1] ⟶ N.obj}
    (hh : h ≫ n = fst _ _ ≫ t)
    (hk : ∀ k : K _⦋0⦌, ∃ (x y : (fibre n (t.app _ k) : SSet.{u}) _⦋0⦌) (e : Edge x y),
      e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
        ∀ z : (fibre m (t.app _ k) : SSet.{u}) _⦋0⦌, Function.Bijective
          fun f : HomotopyCategory.mk (V := (truncation 2).obj (fibre n _ : SSet.{u}))
              ((fibreMap F.hom hadj.1 _).app _ z) ⟶ HomotopyCategory.mk x =>
            f ≫ HomotopyCategory.homMk e.toTruncated) :
    AreNaturallyEquivalentOver m (ι₀ ≫ h ≫ G.hom) (ι₁ ≫ h ≫ G.hom) := by
  have hG : h ≫ G.hom ≫ m = fst _ _ ≫ t := by rw [hadj.2.1, hh]
  have h₀ : (ι₀ ≫ h ≫ G.hom) ≫ m = t := by
    rw [Category.assoc, Category.assoc, hG, ι₀_fst_assoc]
  refine ⟨‹_›, h ≫ G.hom, rfl, rfl, by rw [h₀, Category.assoc, hG], fun k => ?_⟩
  rw [h₀]
  obtain ⟨x, y, e, he, hb⟩ := hk k
  obtain ⟨a⟩ := hadj.exists_fibreAdjunction (t.app _ k)
  have : Quasicategory (fibre m (t.app _ k) : SSet.{u}) := quasicategory_fibre _ _
  have hi := (a.homotopyCategoryAdjunction.isIso_map_iff_bijective
    (HomotopyCategory.homMk e.toTruncated)).2 fun z => by
      obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
      exact hb z
  have hi' : InfinityCat.IsInvertibleEdge (e.map (fibreMap G.hom hadj.2.1 _)) :=
    (isInvertibleEdge_iff_isIso_class _).2
      ((congrArg (fun k => IsIso k) (Truncated.mapHomotopyCategory_homMk _ _)).mp hi)
  refine ⟨(e.map (fibreMap G.hom hadj.2.1 _)).edge, ?_,
    isInvertibleEdge_of_edge_eq (f := e.map (fibreMap G.hom hadj.2.1 _)) rfl hi'⟩
  rw [← Category.assoc, SSet.yonedaEquiv_comp, ← he]
  rfl

/-- **Couniversal arrows to a family** give the family of their adjuncts. -/
theorem areNaturallyEquivalentOver_of_couniversal {a : K ⟶ M.obj} (ha : a ≫ m = t)
    {θ : K ⊗ Δ[1] ⟶ N.obj} (hθ : θ ≫ n = fst _ _ ≫ t) (h₀ : ι₀ ≫ θ = a ≫ F.hom)
    (hk : ∀ k : K _⦋0⦌, ∃ (x : (fibre m (t.app _ k) : SSet.{u}) _⦋0⦌)
      (y : (fibre n (t.app _ k) : SSet.{u}) _⦋0⦌)
      (e : Edge ((fibreMap F.hom hadj.1 _).app _ x) y), x.1 = a.app _ k ∧
        e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ) ∧
        ∀ z, Function.Bijective
          fun f : HomotopyCategory.mk (V := (truncation 2).obj (fibre m _ : SSet.{u})) z ⟶
              HomotopyCategory.mk x =>
            (mapHomotopyCategory ((truncation 2).map (fibreMap F.hom hadj.1 _))).map f ≫
              HomotopyCategory.homMk e.toTruncated) :
    AreNaturallyEquivalentOver m a (ι₁ ≫ θ ≫ G.hom) := by
  have := M.property
  have hη := hadj.2.2.1
  obtain ⟨σ, hσ₂, hσ₀, hσm⟩ := exists_prism_over (q := m) (a ▷ Δ[1] ≫ adj.unit) (θ ≫ G.hom)
    (by rw [ι₁_comp_assoc, adj.ι₁_unit, ← Category.assoc ι₀, h₀, Category.assoc])
    (fst K Δ[2] ≫ t)
    (by rw [whiskerLeft_fst_assoc, Category.assoc, hη, whiskerRight_fst_assoc, ha])
    (by rw [whiskerLeft_fst_assoc, Category.assoc, hadj.2.1, hθ])
  refine ⟨‹_›, K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · have h : ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ = ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ σ := by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      ext d x
      apply SSet.stdSimplex.ext
      intro l
      rfl
    rw [h, hσ₂, ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id]
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (ι₁_whiskerLeft_δ_zero _).symm
  · rw [Category.assoc, hσm, whiskerLeft_fst_assoc, ha]
  · obtain ⟨x, y, e, hx, he, hb⟩ := hk k
    obtain ⟨e', he', hi⟩ := exists_isIso_homEquiv_of_fibre hadj e hb
    have face : ∀ i : Fin 3, M.obj.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
        rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have f₂ := face 2
    have f₀ := (face 0).trans (b := _) (c := G.hom.app _ e'.edge) (by
      rw [hσ₀, ← Category.assoc]
      exact (SSet.yonedaEquiv_comp _ _).trans (congrArg (G.hom.app _) (he.symm.trans he'.symm)))
    rw [hσ₂, lift_whiskerRight_assoc, const_comp, ← hx] at f₂
    let u := TwoCells.componentEdge (f := 𝟙 M) (g := F ≫ G) adj.unit adj.ι₀_unit adj.ι₁_unit x.1
    obtain ⟨c, hc⟩ : ∃ c : Edge x.1 (G.hom.app _ y.1), c.edge = M.obj.δ 1
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) :=
      ⟨Edge.mk _ ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans
        ((congrArg _ f₂).trans u.src_eq)) ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl
          _).trans ((congrArg _ f₀).trans (e'.map G.hom).tgt_eq)), rfl⟩
    have hc' : InfinityCat.IsInvertibleEdge c := by
      refine (isInvertibleEdge_iff_isIso_class c).2 ((congrArg (fun t => IsIso t) ?_).mp hi)
      exact (adj.homotopyCategoryAdjunction.homEquiv_unit _ _ _).trans
        ((TwoCells.nonempty_compStruct_iff u (e'.map G.hom) c).1
          ⟨Edge.CompStruct.mk _ f₂ f₀ hc.symm⟩)
    obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := m) (s := t.app _ k) hc' (by
      refine (congrArg (m.app _) (hc.trans (face 1))).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
        (Eq.trans ?_ (yonedaEquiv_const_edge (t.app _ k))))
      rw [Category.assoc, Category.assoc, hσm, whiskerLeft_fst_assoc, lift_fst_assoc, const_comp])
    rw [ha]
    exact ⟨w, hw.trans (hc.trans (face 1)), hwi⟩

/-- **Families of objects with equivalent values are equivalent**: let families of objects form `S`,
and let `κ` be a family over `Q`.  Then `Q` maps to `S`, and an object of `S` with the values of `κ`
at `x` is the image of `x`. -/
theorem IsFamilyObject.exists_map_iso {R C S Q : SSet.{u}} [Quasicategory S]
    {r : R ⟶ C} {f : K ⟶ C} {ev : K ⊗ S ⟶ R} (hS : IsFamilyObject r f ev) (κ : K ⊗ Q ⟶ R)
    (hκ : κ ≫ r = fst _ _ ≫ f) : ∃ g : Q ⟶ S, ∀ {s : S _⦋0⦌} {x : Q _⦋0⦌},
      AreNaturallyEquivalentOver r (lift (𝟙 K) (SSet.const s) ≫ ev)
        (lift (𝟙 K) (SSet.const x) ≫ κ) → Nonempty (hoObj s ≅ hoObj (g.app _ x)) := by
  obtain ⟨g, hg⟩ := hS.exists_map κ hκ
  refine ⟨g, fun {s x} h => ?_⟩
  have e : AreNaturallyEquivalent (SSet.const s : Δ[0] ⟶ S) (SSet.const x ≫ g) := by
    refine hS.equivalent ?_
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (fst K Δ[0]) h
    rw [whiskerLeft_comp_assoc, hg]
    have e₁ {Z : SSet.{u}} (z : Z _⦋0⦌) : K ◁ (SSet.const z : Δ[0] ⟶ Z) =
        fst K Δ[0] ≫ lift (𝟙 K) (SSet.const z) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rwa [e₁, e₁, Category.assoc, Category.assoc]
  have i := nonempty_hoObj_iso_of_areNaturallyEquivalent e (SSet.yonedaEquiv (𝟙 Δ[0]))
  rwa [const_app_zero, NatTrans.comp_app_apply, const_app_zero] at i

end SatakeTheory
