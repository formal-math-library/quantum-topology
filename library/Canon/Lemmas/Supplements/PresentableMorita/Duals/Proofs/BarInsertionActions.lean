import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarInsertionMaps

/-!
# The last face of the bar construction acts

The last face of the bar construction moves the last letter of a small word to the last member.  So
it takes the insertion of the word to the action of this letter, followed by an insertion.

## Main result

* `Supplements.IsWordInsertion.exists_isObjectAction`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

universe u

noncomputable section

namespace InfinityCat.FinPtd

/-- The map sends only the base point to the base point. -/
def IsTotal (f : Arrow FinPtd.{u}) : Prop := ∀ i, f.hom i ≠ none

/-- Composites of such maps. -/
theorem IsTotal.comp {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c} (hf : IsTotal (Arrow.mk f))
    (hg : IsTotal (Arrow.mk g)) : IsTotal (Arrow.mk (f ≫ g)) := fun i h => by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  exact hg j ((congrArg (fun x : Option _ => x.bind g) hj).symm.trans h)

/-- The first map of such a composite. -/
theorem IsTotal.of_comp {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c}
    (h : IsTotal (Arrow.mk (f ≫ g))) : IsTotal (Arrow.mk f) := fun i hi =>
  h i (congrArg (fun x : Option _ => x.bind g) hi)

/-- There is one such map between sets with one point. -/
theorem IsTotal.eq_eqToHom {a b : FinPtd.{u}} {f : a ⟶ b} (h : IsTotal (Arrow.mk f))
    (ha : a = FinPtd.of 1) (hb : b = FinPtd.of 1) : f = eqToHom (ha.trans hb.symm) := by
  subst ha hb
  funext i
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (h i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

end InfinityCat.FinPtd

namespace Supplements

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  (hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1)
  (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
    fst _ _ ≫ N₀ ≫ F.functor)

/-- Active maps of words forget no member. -/
theorem isTotal_wordValues_map {A B : Over (DeltaN.of.{1} DeltaN.two)} (g : A ⟶ B)
    (hg : DeltaN.IsActive g.left) :
    FinPtd.IsTotal (Arrow.mk ((homotopyIndex S.families.proj).map ((wordValues hΦ).map g.op))) := by
  have h : Arrow.mk ((homotopyIndex S.families.proj).map ((wordValues hΦ).map g.op)) =
      Arrow.mk ((DeltaN.cut.{1} 1).map g.left.op) := by
    let e := (nerve.edgeMk g.op).map (pointwiseDiagram S.monoidal hΦ)
    refine (congrArg Arrow.mk (homotopyIndex_map_edgeClass S.families e)).trans
      (ComposableArrows.arrowEquiv.symm.injective ((mk₁_arrowBelow (projNerve S.families) e).trans
        ((congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk g.op).edge)
          (pointwiseDiagram_proj hΦ)).trans ?_)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h]
  exact DeltaN.cut_map_ne_none_of_isActive hg

/-- A triangle of classes of edges gives a triangle of families. -/
theorem exists_triangle {x y z : S.families.total _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk f.toTruncated =
      HomotopyCategory.homMk g.toTruncated) : ∃ t : (arrowFamilies S.V) _⦋2⦌,
    (arrowFamilies S.V).δ 2 t = (pointwiseFun S.monoidal Δ[1]).app _ e.edge ∧
      (arrowFamilies S.V).δ 0 t = (pointwiseFun S.monoidal Δ[1]).app _ f.edge ∧
        (arrowFamilies S.V).δ 1 t = (pointwiseFun S.monoidal Δ[1]).app _ g.edge := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e f g).2 h
  let s' := s.map (pointwiseFun S.monoidal Δ[1])
  exact ⟨s'.simplex, s'.d₂, s'.d₀, s'.d₁⟩

/-- The values of a family of algebras at a map of words. -/
theorem pointwiseFun_wordEdge {x y : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ} (f : x ⟶ y) :
    (pointwiseFun S.monoidal Δ[1]).app _
      ((nerve.edgeMk f).map (pointwiseDiagram S.monoidal hΦ)).edge = wordFamilyEdge Φ f := by
  have h : pointwiseDiagram S.monoidal hΦ ≫ pointwiseFun S.monoidal Δ[1] = wordFamily Φ :=
    pointwiseDiagram_fun hΦ
  exact congrArg (fun g : NDelta.over.{1} DeltaN.two ⟶ arrowFamilies S.V =>
    g.app (op ⦋1⦌) (nerve.edgeMk f).edge) h

include hN in
/-- **The last face acts** on the last member with the last letter of the word. -/
theorem IsWordInsertion.exists_isObjectAction {b : ℕ} {w : CatInftyTimes.{0} _⦋1⦌}
    {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj (nextOrdinal b)))}
    (he : IsWordInsertion F N₀ hΦ (nextOrdinal b) w e) :
    ∃ (s : CatInftyTimes.{0} _⦋1⦌) (u : (arrowFamilies (underlying S.proj : SSet.{1})) _⦋1⦌)
      (a : Edge (wordObject hΦ (moduleWords.obj (ordinal 0)))
        (wordObject hΦ (moduleWords.obj (ordinal 0)))),
      IsObjectAction F N₀ Φ s u ∧ a.edge = (underlyingFamilies S.monoidal Δ[1]).app _ u ∧
        e ≫ (wordValues hΦ).map (barOver.map (lastBarFace b)).op ≫
          (wordValues hΦ).map (lastPart _).op = HomotopyCategory.homMk a.toTruncated := by
  obtain ⟨hs, ht, hl, o, v, u, hv, hr⟩ := he
  let M := wordValues hΦ
  let Ψ := pointwiseDiagram S.monoidal hΦ
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (e ≫ M.map (lastTwoPart b).op)
  -- the last member
  have h₁ : (e ≫ M.map (lastTwoPart b).op) ≫ M.map (moduleWords.map (vertexHom 1 1)) = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp]
    refine Eq.trans ?_ hl
    exact congrArg (fun g => e ≫ M.map (Quiver.Hom.op g)) (lastPart_nextOrdinal b).symm
  -- the action
  have h₀ : e ≫ M.map (barOver.map (lastBarFace b)).op ≫ M.map (lastPart _).op =
      (e ≫ M.map (lastTwoPart b).op) ≫ M.map (moduleWords.map (vertexHom 1 0)) := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun g => e ≫ M.map (Quiver.Hom.op g)) (lastPart_comp_lastFace b)
  have hL : (homotopyIndex S.families.proj).obj (lastMember hΦ) = FinPtd.of 1 :=
    homotopyIndex_obj_word (k := 1) S.families (pointwiseDiagram_proj hΦ)
      (moduleWords.obj (ordinal 0)).unop.hom
  have hP : FinPtd.IsTotal (Arrow.mk ((homotopyIndex S.families.proj).map
      ((e ≫ M.map (lastTwoPart b).op) ≫ M.map (moduleWords.map (vertexHom 1 0))))) := by
    rw [Functor.map_comp]
    refine FinPtd.IsTotal.comp (FinPtd.IsTotal.of_comp
      (g := (homotopyIndex S.families.proj).map (M.map (moduleWords.map (vertexHom 1 1)))) ?_)
        (isTotal_wordValues_map hΦ _ fun _ => ⟨rfl, rfl⟩)
    rw [← Functor.map_comp, h₁, CategoryTheory.Functor.map_id]
    exact fun i => Option.some_ne_none i
  have hL' := (mem_fibre_iff S.families _).2 hL
  obtain ⟨a, ha⟩ := Operators.exists_fibre_edge (C := S.families) (x := ⟨_, hL'⟩) (y := ⟨_, hL'⟩) _
    (hP.eq_eqToHom hL hL)
  obtain ⟨u', hu'⟩ := exists_comp_underlyingFamilies S.monoidal Δ[1]
    (SSet.yonedaEquiv.symm a.edge ≫ (fibre S.families.proj (NFin.pt 1)).ι)
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const])
  have hu : (a.map (fibre S.families.proj (NFin.pt 1)).ι).edge =
      (underlyingFamilies S.monoidal Δ[1]).app _ (SSet.yonedaEquiv u') := by
    rw [← SSet.yonedaEquiv_comp, hu', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  -- the letter that acts
  obtain ⟨T, hT₂, hT₀⟩ := exists_comp_smallWord (lastFirst b) ht
  obtain ⟨v', hv', hvv'⟩ := exists_smallEdge F hΦ hN (lastFirst b) hT₀ (hT₂.symm ▸ hv)
  have h₂ : (e ≫ M.map (lastTwoPart b).op) ≫ M.map (moduleToAlgebra.app (ordinal 1)) =
      u ≫ HomotopyCategory.homMk v'.toTruncated := by
    have h : (e ≫ M.map (lastTwoPart b).op) ≫ M.map (moduleToAlgebra.app (ordinal 1)) =
        e ≫ M.map (firstPart.app (nextOrdinal b)).op ≫ M.map (toTwo.map (lastFirst b)).op := by
      rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun g => e ≫ M.map (Quiver.Hom.op g)) (moduleToAlgebra_comp_lastTwoPart b)
    exact h.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
      ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) hvv'))))
  obtain ⟨υ, hυ⟩ := TwoCells.exists_homMk_eq u
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (u ≫ HomotopyCategory.homMk v'.toTruncated)
  obtain ⟨t₁, t₁₂, t₁₀, t₁₁⟩ := exists_triangle (e := ε)
    (f := (nerve.edgeMk (moduleWords.map (vertexHom 1 1))).map Ψ) (g := Edge.id _)
    ((congrArg (· ≫ _) hε).trans (h₁.trans (HomotopyCategory.homMk_id _).symm))
  obtain ⟨t₂, t₂₂, t₂₀, t₂₁⟩ := exists_triangle (e := ε)
    (f := (nerve.edgeMk (moduleToAlgebra.app (ordinal 1))).map Ψ) (g := g)
    ((congrArg (· ≫ _) hε).trans (h₂.trans hg.symm))
  obtain ⟨t₃, t₃₂, t₃₀, t₃₁⟩ := exists_triangle (e := υ) (f := v') (g := g)
    ((congrArg (· ≫ _) hυ).trans hg.symm)
  obtain ⟨t₄, t₄₂, t₄₀, t₄₁⟩ := exists_triangle (e := ε)
    (f := (nerve.edgeMk (moduleWords.map (vertexHom 1 0))).map Ψ)
    (g := a.map (fibre S.families.proj (NFin.pt 1)).ι) ((congrArg (· ≫ _) hε).trans ha.symm)
  refine ⟨CatInftyTimes.{0}.δ 1 T, SSet.yonedaEquiv u', _, ⟨_, ⟨?_, ?_, ⟨t₁, t₁₂, ?_, ?_⟩,
    ⟨t₂, t₃, t₂₂, ?_, t₂₁.trans t₃₁.symm, ?_⟩⟩, t₄, t₄₂, ?_, ?_⟩, hu, h₀.trans ha.symm⟩
  · rw [← hs, ← hT₂]
    exact congrArg _ (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm
  · refine (SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm.trans ((congrArg _ hT₀).trans ?_)
    refine ((nerve.edgeMk (lastFirst b).op).map N₀).tgt_eq.trans (congrArg (N₀.app (op ⦋0⦌)) ?_)
    exact ComposableArrows.ext₀ rfl
  · exact t₁₀.trans (pointwiseFun_wordEdge hΦ _)
  · exact t₁₁.trans ((σ_naturality_apply (pointwiseFun S.monoidal Δ[1]) 0 _).trans
      (congrArg ((arrowFamilies S.V).σ 0) (ε.map (pointwiseFun S.monoidal Δ[1])).src_eq.symm))
  · exact t₂₀.trans (pointwiseFun_wordEdge hΦ _)
  · refine t₃₀.trans ((congrArg _ hv').trans ?_)
    exact congrArg (fun f => f.app (op ⦋1⦌) (F.functor.app _ (CatInftyTimes.{0}.δ 1 T)))
      (pointwiseConstMap_fst S.monoidal Δ[1])
  · exact t₄₀.trans (pointwiseFun_wordEdge hΦ _)
  · refine t₄₁.trans ((congrArg _ hu).trans ?_)
    exact congrArg (fun f => f.app (op ⦋1⦌) (SSet.yonedaEquiv u'))
      (underlyingFamilies_comp_pointwiseFun S.monoidal Δ[1])

end Supplements

end
