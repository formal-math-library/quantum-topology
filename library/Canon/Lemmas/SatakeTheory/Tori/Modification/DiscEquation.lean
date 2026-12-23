import Canon.Lemmas.LanglandsTheory.Tori.ModificationClass
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction

/-!
# A local equation of a point on the disc

An equation of the graph of a point of a curve becomes on the disc around the point a generator of
the ideal of the graph.

## Main results

* `SatakeTheory.Tori.map_graphsFunctionsIdeal_eq_span`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The functions that vanish on a closed subscheme with one equation. -/
theorem ker_ideal_eq_span {Z Y : Scheme.{u}} (i : Z ⟶ Y) [QuasiCompact i] {V : Y.affineOpens}
    {r : Γ(idealModule i, V.1)} (hr : IsGenerator (idealModule i) r) :
    i.ker.ideal V = Ideal.span {idealFun i r} := by
  refine Ideal.ext fun a => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, Ideal.mem_span_singleton']
  refine (mem_range_idealModuleι_app i a).symm.trans ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨c, rfl⟩ := (hr V.1 le_rfl).2 s
    exact ⟨c, ((congrArg (idealFun i) (congrArg (c • ·) (res_self r))).trans
      ((idealModuleι i).app_smul c _)).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • r, (idealModuleι i).app_smul c _⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X} {R : CommAlgCat.{u} k}
  {φ : R ⟶ D.algebra} {z : testScheme R ⟶ X}
  {g : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme R}

omit [IsAlgClosed k] in
/-- The ideal of the graph on the disc is the inverse image of that on the curve. -/
theorem graphsIdeal_eq_comap (hz : D.points = {testHom φ ≫ z}) :
    graphsIdeal D.tuple = (lift z (𝟙 (testScheme R))).left.ker.comap (X ◁ testHom φ).left := by
  have h := comap_graphsIdeal (X := X) (testHom φ) fun _ : PUnit.{u + 1} => z
  rw [graphsIdeal, Fintype.prod_unique] at h
  refine Eq.trans ?_ h.symm
  have hp : ∀ p : {p // p ∈ D.points}, p.1 = testHom φ ≫ z := fun p =>
    Finset.mem_singleton.1 (hz ▸ p.2)
  let : Unique {p // p ∈ D.points} :=
    ⟨⟨⟨testHom φ ≫ z, hz ▸ Finset.mem_singleton_self _⟩⟩, fun p => Subtype.ext (hp p)⟩
  rw [graphsIdeal, graphsIdeal, Fintype.prod_unique, Fintype.prod_unique]
  rfl

/-- The disc lies in every open that contains the graph. -/
theorem top_le_preimage_disc (hz : D.points = {testHom φ ≫ z}) (hg : IsDiscToCurve D φ g)
    {V : (X ⊗ testScheme R).left.Opens} (hV : ∀ t, (lift z (𝟙 (testScheme R))).left t ∈ V) :
    ⊤ ≤ g.left ⁻¹ᵁ V := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_toDisc_comp hg
  let W : (pullback X.hom (testScheme D.algebra).hom).Opens := (X ◁ testHom φ).left ⁻¹ᵁ V
  have h : ((graphsIdeal D.tuple).support : Set ↑(pullback X.hom (testScheme D.algebra).hom)) ⊆
      W := by
    rw [support_graphsIdeal]
    refine Set.iUnion_subset fun q => ?_
    rintro _ ⟨t, rfl⟩
    have hq : q.1 = testHom φ ≫ z := Finset.mem_singleton.1 (hz ▸ q.2)
    have : lift q.1 (𝟙 (testScheme D.algebra)) ≫ X ◁ testHom φ =
        testHom φ ≫ lift z (𝟙 (testScheme R)) := by
      rw [hq, lift_whiskerLeft, comp_lift, Category.id_comp, Category.comp_id]
    exact (congrArg (fun f => f.left t ∈ V) this).mpr (hV _)
  exact fun p _ => hi.top_le_preimage W h
    (trivial : (PuncturedDiscData.toDisc hi).left p ∈ (⊤ : (Spec (discRing D.tuple)).Opens))

/-- **On the disc an equation of the graph generates the ideal of the graph.** -/
theorem map_graphsFunctionsIdeal_eq_span (hz : D.points = {testHom φ ≫ z})
    (hg : IsDiscToCurve D φ g)
    {V : (X ⊗ testScheme R).left.affineOpens} (hV : ⊤ ≤ g.left ⁻¹ᵁ V.1)
    {r : Γ(idealModule (lift z (𝟙 _)).left, V.1)}
    (hr : IsGenerator (idealModule (lift z (𝟙 _)).left) r) :
    (graphsFunctionsIdeal D).map (DiscSections.globalHom D) =
      Ideal.span {g.left.appLE V.1 ⊤ hV (idealFun (lift z (𝟙 _)).left r)} := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_toDisc_comp hg
  have h := ideal_comap_toDisc_pow hi 1
  have : IsClosedImmersion (lift z (𝟙 (testScheme R))).left := isClosedImmersion_graph z
  rw [pow_one, pow_one, graphsIdeal_eq_comap hz, ← Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.ideal_comap_eq_map _ _ V _ hV, ker_ideal_eq_span _ hr, Ideal.map_span,
    Set.image_singleton] at h
  exact h.symm

end SatakeTheory.Tori

end
