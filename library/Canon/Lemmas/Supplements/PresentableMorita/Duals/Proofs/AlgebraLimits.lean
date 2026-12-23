import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Limits of algebras with several multiplications

In an infinity-category with `n` compatible tensor products the value of an algebra at an object
`J` is the family of its values at the cells of `J`. So the algebras of every shape have the limits
that the underlying infinity-category has, and these are computed place by place (Lurie, *Higher
algebra*, Corollary 3.2.2.5).

## Main results

* `Supplements.isDeltaAlg_of_corolla`: algebras are detected at the corolla.
* `Supplements.isFinalCone_fullSections`: limits of sections are detected place by place.
* `Supplements.exists_isFinalCone_algebras`: limits of algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ComplementaryLemmas.CochainAlgebras

noncomputable section

namespace Supplements

variable {n : ℕ} {C L : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- An inert map from the corolla picks out a cell. -/
theorem exists_eq_cellHom {f : DeltaN.corolla.{u} n ⟶ DeltaN.of I} (hf : DeltaN.IsInert f) :
    ∃ c : DeltaN.Cell I, f = DeltaN.cellHom.{u} I c := by
  have h (k : Fin n) : ((f k).toOrderHom 1 : ℕ) = ((f k).toOrderHom 0 : ℕ) + 1 := hf k 1
  refine ⟨fun k => ⟨(f k).toOrderHom 0, ?_⟩, funext fun k => ?_⟩
  · have := ((f k).toOrderHom 1).isLt
    rw [h k] at this
    exact Nat.lt_of_succ_lt_succ this
  · ext i : 3
    fin_cases i
    · rfl
    · exact Fin.ext (h k)

/-- A map over the base is an algebra once it sends the inert arrows to the corolla to coCartesian
edges. -/
theorem isDeltaAlg_of_corolla (hp : IsDeltaMonoidal n p) {t : NDelta.over.{u} I ⟶ C}
    (ht : t ≫ p = NDelta.overProj.{u} I)
    (h : ∀ (a : (Over (DeltaN.of.{u} I))ᵒᵖ) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)
      (f : a ⟶ op (Over.mk ξ)), DeltaN.IsInert f.unop.left →
        IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ f))) :
    IsDeltaAlg (NDelta.overProj.{u} I) p t := by
  have hc := hp.isCoCartesianFibration
  have : InnerFibration p := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  let c (b : (Over (DeltaN.of.{u} I))ᵒᵖ) (i : DeltaN.Cell b.unop.left.shape) :
      (Over (DeltaN.of.{u} I))ᵒᵖ :=
    op (Over.mk (DeltaN.cellHom.{u} b.unop.left.shape i ≫ b.unop.hom))
  let ρ (b : (Over (DeltaN.of.{u} I))ᵒᵖ) (i : DeltaN.Cell b.unop.left.shape) : b ⟶ c b i :=
    (Over.homMk (DeltaN.cellHom.{u} b.unop.left.shape i) rfl :
      Over.mk (DeltaN.cellHom.{u} b.unop.left.shape i ≫ b.unop.hom) ⟶ b.unop).op
  have key := SectionKan.mem_cartesianCondition_of_cells (B := (DeltaN.{u} n)ᵒᵖ)
    (J := (Over (DeltaN.of.{u} I))ᵒᵖ) (p := p) hc (Over.forget (DeltaN.of.{u} I)).op t ht
    (fun _ _ f => DeltaN.IsInert f.unop) (fun f g hf hg k i => by
      change ((f.unop k).toOrderHom ((g.unop k).toOrderHom i) : ℕ) =
        ((f.unop k).toOrderHom ((g.unop k).toOrderHom 0) : ℕ) + i
      rw [hf k, hf k ((g.unop k).toOrderHom 0), hg k i]
      omega) c ρ
    (fun b i => DeltaN.isInert_cellHom b.unop.left.shape i)
    (fun b => hp.segal b.unop.left.shape) (fun a b i f hf => h a _ f hf)
  refine ⟨ht, fun e _ he => ?_⟩
  have := key e he
  rwa [Equiv.symm_apply_apply] at this

/-- A cone of sections that satisfy a condition is a limit cone if its values are. -/
theorem isFinalCone_fullSections {K S X : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {v : K ⟶ S}
    {P : Set (((ihom K).obj X) _⦋0⦌)} (hq : IsCoCartesianFibration q)
    {h : L ⊗ Δ[1] ⟶ (fullSections q v P : SSet.{u})} {x : (fullSections q v P : SSet.{u}) _⦋0⦌}
    (hk : ∀ k, IsFinalCone (h ≫ fullSectionsValue q v P k)
      ((fullSectionsValue q v P k).app _ x)) : IsFinalCone h x := by
  refine IsFinalCone.of_isFullInclusion (isFullInclusion_fullSections q v P)
    (isFinalCone_sections fun k z hz hz' => relativeLimitCones.isFinalOver_toDiagrams hq z ?_)
  intro s h' x' hh' hx'
  have hx : ((fullSectionsValue q v P k).app _ x).1 = x'.1 :=
    (fullSectionsValue_app_val k x).trans (hz'.symm.trans hx'.symm)
  obtain rfl : v.app _ k = s := ((vertex_mem_fibre_iff q _ _).1
    ((fullSectionsValue q v P k).app _ x).2).symm.trans
      ((congrArg (q.app _) hx).trans ((vertex_mem_fibre_iff q _ _).1 x'.2))
  have hh : h ≫ fullSectionsValue q v P k = h' := by
    rw [← cancel_mono (fibre q (v.app _ k)).ι, hh', hz]
    ext m a
    rfl
  exact hh ▸ Subtype.ext hx ▸ hk k

/-- **Limits of algebras** exist and are computed place by place. -/
theorem exists_isFinalCone_algebras (hp : IsDeltaMonoidal n p)
    (hlim : ∀ d : L ⟶ (deltaUnderlying n p : SSet.{u}),
      ∃ (h : L ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}))
        (y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌),
        ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y)
    {P : Set (((ihom (NDelta.over.{u} I)).obj C) _⦋0⦌)}
    (hP : ∀ t : NDelta.over.{u} I ⟶ C, t ≫ p = NDelta.overProj.{u} I →
      (homVertexEquiv _ C t ∈ P ↔ IsDeltaAlg (NDelta.overProj.{u} I) p t))
    (d : L ⟶ (fullSections p (NDelta.overProj.{u} I) P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections p (NDelta.overProj.{u} I) P : SSet.{u}))
      (x : (fullSections p (NDelta.overProj.{u} I) P : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧
        ∀ k, IsFinalCone (h ≫ fullSectionsValue p (NDelta.overProj.{u} I) P k)
          ((fullSectionsValue p (NDelta.overProj.{u} I) P k).app _ x) := by
  have hc := hp.isCoCartesianFibration
  have : InnerFibration p := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  let E : Set ((NDelta.over.{u} I) _⦋1⦌) := {e | ∃ (a : (Over (DeltaN.of.{u} I))ᵒᵖ)
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) (f : a ⟶ op (Over.mk ξ)),
      DeltaN.IsInert f.unop.left ∧ e = ComposableArrows.mk₁ f}
  refine exists_isFinalCone_fullSections (E := E) hc (fun s => ?_) ?_ (fun v hv => ?_) d
  · obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨F, -, hE⟩ := hp.segal J.unop.shape
    have : Quasicategory (fibre (S := NDelta.{u} n) p (nerveEquiv.symm J) : SSet.{u}) :=
      quasicategory_fibre p _
    have := hE.2.1
    refine exists_isFinalCone_of_isEquivalence hE fun d => ?_
    obtain ⟨h, x, h₁, h₀, hh, -⟩ := exists_isFinalCone_pi (fun _ => hlim) d
    exact ⟨h, x, h₁, h₀, hh⟩
  · rintro _ ⟨a, ξ, f, hf, rfl⟩
    obtain ⟨c, hc⟩ := exists_eq_cellHom hf
    obtain ⟨F, hF, hE⟩ := hp.segal a.unop.left.shape
    have : Quasicategory (fibre p (NDelta.pt a.unop.left.shape) : SSet.{u}) :=
      quasicategory_fibre p _
    refine ⟨_, _, NDelta.cellEdge a.unop.left.shape c, F c, ?_, hF c, fun h x hx hh =>
      isFinalCone_comp_of_isEquivalence_pi hE (fun _ => hlim) c hx hh⟩
    exact (congrArg (fun g => ComposableArrows.mk₁ (Quiver.Hom.op g)) hc.symm).trans
      (CategoryTheory.nerveMap_app_mk₁ (Over.forget (DeltaN.of.{u} I)).op f).symm
  · obtain ⟨t, rfl⟩ := (homVertexEquiv (NDelta.over.{u} I) C).surjective v
    have ht : t ≫ p = NDelta.overProj.{u} I := by
      simpa only [Equiv.symm_apply_apply] using sections_vertex_comp ⟨_, hv⟩
    rw [Equiv.symm_apply_apply, hP t ht]
    refine ⟨fun h => ?_, fun h => isDeltaAlg_of_corolla hp ht fun a ξ f hf =>
      h _ ⟨a, ξ, f, hf, rfl⟩⟩
    rintro _ ⟨a, ξ, f, hf, rfl⟩
    refine h.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) ?_
    exact (congrArg NDelta.IsInertEdge
      (CategoryTheory.nerveMap_app_mk₁ (Over.forget (DeltaN.of.{u} I)).op f)).mpr hf

end Supplements

end
