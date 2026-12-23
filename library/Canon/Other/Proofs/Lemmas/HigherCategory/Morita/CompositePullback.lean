import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CollapseFactorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCollapse
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarStable

/-!
# Composite algebras restrict to composite algebras

A map of multi-simplices is a composite of elementary collapses and injective maps. Along a
collapse a composite algebra stays composite as composition with it is final between bar indices;
along an injective map it does so as the bar constructions of a composite algebra are tensor
stable. So families composite at every vertex restrict to such families.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

open MultiSimplex EnMonoidalQuasicategory

variable {C : EnMonoidalQuasicategory.{u} n} {k' k : MultiSimplex n}

/-- The pullback of an algebra is an algebra. -/
theorem NerveSection.PreservesCocartesian.pullback_map
    {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (halg : s.PreservesCocartesian (MultiSimplex.inert n)) (g : k' ⟶ k) :
    NerveSection.PreservesCocartesian (G := (Over.forget k').op)
      (s.pullback (nerveMap (Over.map g).op))
      (MultiSimplex.inert n) :=
  fun e _ he ↦ halg (e ⋙ (Over.map g).op) (isStronglyCocartesian_forget_op _ _) he

/-- The pullback of a composite section along a composite map is composite when the iterated
pullback is. -/
theorem IsCompositeAlgebra.pullback_comp {k'' : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) C.diagram} (f : k'' ⟶ k') (g : k' ⟶ k)
    (h : IsCompositeAlgebra (k := k'')
      ((show NerveSection (nerveMap (Over.forget k').op) C.diagram from
        s.pullback (nerveMap (Over.map g).op)).pullback (nerveMap (Over.map f).op))) :
    IsCompositeAlgebra (k := k'') (s.pullback (nerveMap (Over.map (f ≫ g)).op)) := by
  intro φ
  obtain ⟨x, H, hH, hx⟩ := h φ
  have e : barMap (k := k'')
      ((show NerveSection (nerveMap (Over.forget k').op) C.diagram from
        s.pullback (nerveMap (Over.map g).op)).pullback (nerveMap (Over.map f).op)) φ =
      barMap (k := k'') (s.pullback (nerveMap (Over.map (f ≫ g)).op)) φ :=
    rfl
  exact ⟨x, ((show SSet.IsColimitCylinder _ x from ⟨_, H, hH.trans e, hx⟩)).exists_homotopy⟩

/-- The pullback of a composite algebra along any map is composite, when lines have tensor stable
bar colimits and cylinders of cellular maps under a map are stable with their cells. -/
theorem IsCompositeAlgebra.pullback
    (hline : C.HasStableLineColimits)
    (hcells : ∀ {k : MultiSimplex n} (s : NerveSection (nerveMap (Over.forget k).op) C.diagram),
      s.PreservesCocartesian (MultiSimplex.inert n) → ∀ ξ : ActiveOver k,
      (∀ c : Cell ξ.obj.left, ∃ z,
        C.IsTensorStable (barMap s (cellMap c ≫ ξ.obj.hom)) z) →
        C.IsTensorStable (s.cylinderMap (activeCylinder (op ξ.obj)))
          (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩))
    {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (hs : IsCompositeAlgebra s) (halg : s.PreservesCocartesian (MultiSimplex.inert n))
    (g : k' ⟶ k) :
    IsCompositeAlgebra (k := k') (s.pullback (nerveMap (Over.map g).op)) := by
  have : SSet.Quasicategory (C.diagram.obj (op (one n))) := C.isQuasicategory _
  induction g using hom_induction with
  | injective g hg =>
    intro φ'
    have hstab := hs.exists_isTensorStable_barMap hline hcells halg
    obtain ⟨z, H, hH, hz⟩ := hs (φ' ≫ g)
    have hb : SSet.IsColimitCylinder (barMap s (φ' ≫ g)) z := ⟨_, H, hH, hz⟩
    obtain rfl := s.eq_activePush_of_isColimitCylinder hb
    have key := (isColimitCylinder_barMap_pullback_iff s (𝟙 _) hg φ' fun ξ _ ↦ by
      simpa using (hcells s halg ξ fun d ↦ hstab _).1).1
    have h := key (by simpa using hb)
    exact ⟨_, (by simpa using h :
      SSet.IsColimitCylinder (barMap (k := _) (s.pullback (nerveMap (Over.map g).op)) φ') _
      ).exists_homotopy⟩
  | collapse g hg hc => exact hs.pullback_collapse hc hg
  | comp f g hf hg =>
    exact IsCompositeAlgebra.pullback_comp f g (hf (hg hs halg) (halg.pullback_map g))

/-- A family composite at every vertex restricts to one along any map of the indices. -/
theorem BimoduleFamily.IsRelativeTensorComposite.restrict
    (hline : C.HasStableLineColimits)
    (hcells : ∀ {k : MultiSimplex n} (s : NerveSection (nerveMap (Over.forget k).op) C.diagram),
      s.PreservesCocartesian (MultiSimplex.inert n) → ∀ ξ : ActiveOver k,
      (∀ c : Cell ξ.obj.left, ∃ z,
        C.IsTensorStable (barMap s (cellMap c ≫ ξ.obj.hom)) z) →
        C.IsTensorStable (s.cylinderMap (activeCylinder (op ξ.obj)))
          (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩))
    {v v' : MultiSimplex (n + 1)} {B : BimoduleFamily C.diagram v}
    (hB : B.IsRelativeTensorComposite) (g : v' ⟶ v) :
    (B.restrict g).IsRelativeTensorComposite := fun i ↦
  (hB ((g (Fin.last n)).toOrderHom i)).pullback hline hcells
    (B.isAlgebra ((g (Fin.last n)).toOrderHom i)) ((MultiSimplex.firstIndices n).map g)

end Canon
