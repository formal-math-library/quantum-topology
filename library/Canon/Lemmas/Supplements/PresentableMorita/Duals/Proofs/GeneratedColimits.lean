import Canon.Lemmas.InfinityCat.PointedColimitObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallObjectValues

/-!
# Objects of colimits of pointed small infinity-categories

Every object of a colimit of pointed small infinity-categories comes from a member of the diagram,
if there is one.

## Main result

* `Supplements.exists_isCoCartesianEdge_of_isColimitCocone`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace Supplements

/-- Infinity-categories are the families with one member. -/
theorem exists_singleMember : ∃ ρ : (fibre CatInftyTimes.proj.{u} (NFin.pt 1) : SSet.{u + 1}) ⟶
    CatInfty.{u}, ρ ≫ CatInftyTimes.single = (fibre CatInftyTimes.proj.{u} (NFin.pt 1)).ι := by
  let φ : CatInfty.{u} ⟶ (fibre CatInftyTimes.proj.{u} (NFin.pt 1) : SSet.{u + 1}) :=
    Subcomplex.lift CatInftyTimes.single CatInftyTimes.range_single_le
  have (d : SimplexCategoryᵒᵖ) : IsIso (φ.app d) := (isIso_iff_bijective _).2
    ⟨fun x y h => CatInftyTimes.single_app_injective d (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := CatInftyTimes.exists_single_eq (n := d.unop.len) z.2
      exact ⟨x, Subtype.ext hx⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app _
  refine ⟨inv φ, ?_⟩
  rw [IsIso.inv_comp_eq]
  exact (Subcomplex.lift_ι _ _).symm

/-- Families with one member lie over the set with one element. -/
theorem single_comp_proj :
    CatInftyTimes.single.{u} ≫ CatInftyTimes.proj = SSet.const (NFin.pt 1) := by
  rw [← Subcomplex.lift_ι CatInftyTimes.single CatInftyTimes.range_single_le, Category.assoc]
  exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)

/-- Different infinity-categories are different families. -/
instance mono_single : Mono CatInftyTimes.single.{u} := by
  have (d : SimplexCategoryᵒᵖ) : Mono (CatInftyTimes.single.{u}.app d) :=
    (mono_iff_injective _).2 (CatInftyTimes.single_app_injective d)
  exact NatTrans.mono_of_mono_app _

section Colimits

variable {V X : SSet.{1}} [Quasicategory V] {D D' : SSet.uliftFunctor.{2}.obj V ⟶ CatInfty.{1}}
  {σ : CatInfty.{0} ⟶ V}

/-- **An object of a small infinity-category comes from the source of an edge** if the functor of
the edge reaches it. -/
theorem exists_isCoCartesianEdge_of_isReached (hD : KeepsReached D D')
    (hs : ∀ (m : CatInfty.{0} _⦋0⦌) (c' : (CatInfty.obj (D.app _ ⟨σ.app _ m⟩)).obj _⦋0⦌),
      ∃ c : (CatInfty.obj m).obj _⦋0⦌, ∀ {x : CatInfty.{0} _⦋0⦌} (e : Edge x m),
        CatInfty.IsReached e c → CatInfty.IsReached ((Ulift.edgeUp (e.map σ)).map D) c')
    {m : CatInfty.{0} _⦋0⦌} {y : (catElements D') _⦋0⦌}
    (hy : (catElements.proj D').app _ y = σ.app _ m) :
    ∃ c : (CatInfty.obj m).obj _⦋0⦌, ∀ {x : CatInfty.{0} _⦋0⦌} (e : Edge x m),
      CatInfty.IsReached e c → ∃ ε : (catElements D') _⦋1⦌,
        IsCoCartesianEdge (catElements.proj D') ε ∧
          (catElements.proj D').app _ ε = σ.app _ e.edge ∧
            (catElements D').δ 0 ε = y := by
  obtain ⟨c₂, h₂⟩ := exists_object_of_element _ hy
  obtain ⟨c₁, h₁⟩ := hD.exists_isReached c₂
  obtain ⟨c, h⟩ := hs m c₁
  exact ⟨c, fun e he => h₂ (e.map σ) (h₁ _ (h e he))⟩

variable {N : SSet.{1}} {q : V ⟶ N} {n : N _⦋0⦌} {U : X ⟶ V}

/-- **Every object of a colimit of pointed small infinity-categories comes from a member.** -/
theorem exists_isCoCartesianEdge_of_isColimitCocone (hD : KeepsReached D D')
    (hs : ∀ (m : CatInfty.{0} _⦋0⦌) (c' : (CatInfty.obj (D.app _ ⟨σ.app _ m⟩)).obj _⦋0⦌),
      ∃ c : (CatInfty.obj m).obj _⦋0⦌, ∀ {x : CatInfty.{0} _⦋0⦌} (e : Edge x m),
        CatInfty.IsReached e c → CatInfty.IsReached ((Ulift.edgeUp (e.map σ)).map D) c')
    (hU : leftFibrations U) [Mono σ] (hσ : σ ≫ q = SSet.const n)
    (hρ : ∃ ρ : (fibre q n : SSet.{1}) ⟶ CatInfty.{0}, ρ ≫ σ = (fibre q n).ι)
    {i : (fibre (U ≫ q) n : SSet.{1}) _⦋0⦌} (hi : IsStronglyInitial i) {K : SSet.{1}} (k₀ : K _⦋0⦌)
    {h : K ⊗ Δ[1] ⟶ (fibre (U ≫ q) n : SSet.{1})} {x : (fibre (U ≫ q) n : SSet.{1}) _⦋0⦌}
    (hx : IsColimitCocone h x) {y : (catElements D') _⦋0⦌}
    (hy : (catElements.proj D').app _ y = U.app _ x.1) :
    ∃ (k : K _⦋0⦌) (ε : (catElements D') _⦋1⦌),
      IsCoCartesianEdge (catElements.proj D') ε ∧
        (catElements.proj D').app _ ε =
          U.app _ ((SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)).1) ∧
            (catElements D').δ 0 ε = y := by
  obtain ⟨ρ, hρ⟩ := hρ
  obtain ⟨P, e, he, heU⟩ := exists_under_of_isStronglyInitial hU hσ hρ hi
  obtain ⟨m, hm, H⟩ := exists_isReached_of_isColimitCocone he heU k₀ hx
  obtain ⟨c, hc⟩ := exists_isCoCartesianEdge_of_isReached hD hs (hy.trans hm.symm)
  obtain ⟨k, s, a, ha, hk⟩ := H c
  obtain ⟨ε, hε, hε', hεy⟩ := hc a ha
  exact ⟨k, ε, hε, hε'.trans hk, hεy⟩

end Colimits

end Supplements

end
