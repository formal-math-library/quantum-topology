import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PulledBackMaps
import Canon.Lemmas.MainEquivalence.Push.PairMaps

/-!
# Pushes of bundles exist

Let `V₀` be the push of a bundle `V` for `M` along a section of a line, and let `P → M` respect
contractions. Then every bundle for `P` of type `V` has a push of type `V₀`, which maps to all
others. So a natural function on the bundles of type `V₀` has an inverse image on those of type `V`.

## Main results

* `MainEquivalence.TypePush.exists_push`: bundles have pushes.
* `MainEquivalence.TypePush.exists_function`: functions have inverse images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- The identity of a base change. -/
theorem whiskerLeft_algSpec_id {k : CommRingCat.{u}} (X : Over (Spec k)) (A : CommAlgCat.{u} k) :
    X ◁ (algSpec k).map (𝟙 A).op = 𝟙 _ := by
  simp

/-- Base changes compose. -/
theorem whiskerLeft_algSpec_comp {k : CommRingCat.{u}} (X : Over (Spec k))
    {A B C : CommAlgCat.{u} k} (a : A ⟶ B) (b : B ⟶ C) :
    X ◁ (algSpec k).map b.op ≫ X ◁ (algSpec k).map a.op = X ◁ (algSpec k).map (a ≫ b).op := by
  simp

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}

/-- The map to the type is natural. -/
theorem BundlesOfType.hom_toType {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    m.right.torsor.hom ≫ E.toType = E'.toType := by
  have h : (inducedMapOver π m.right.torsor).hom ≫ E.hom.torsor.hom = E'.hom.torsor.hom :=
    congrArg (fun n ↦ n.torsor.hom) (StructuredArrow.w m)
  exact (toInducedAlong_inducedMapOver_assoc _ _).symm.trans (congrArg (_ ≫ ·) h)

namespace TypePush

section Pairs

variable {t : TypePush c' V V₀}

theorem pairMap_fst (E : BundlesOfType X π V) :
    t.pairMap E ≫ V.torsor.prodFst t.line = E.right.torsor.prodFst _ ≫ E.toType :=
  (V.torsor.isPullback_prodFst t.line).lift_fst _ _ _

theorem pairMap_snd (E : BundlesOfType X π V) : t.pairMap E ≫ V.torsor.prodSnd t.line =
    E.right.torsor.prodSnd _ ≫ t.line.pullbackFst _ :=
  (V.torsor.isPullback_prodFst t.line).lift_snd _ _ _

end Pairs

variable (t : TypePush c' V V₀)

/-- The push of a base change. -/
theorem exists_push_map {E E' : BundlesOfType X π V} (m : E ⟶ E') {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) :
    ∃ p' : t.Push c E' E₀, p'.base = p.base ≫ m.right.map := by
  have hm : E.hom.map ≫ m.right.map = E'.hom.map := congrArg (fun n ↦ n.map) (StructuredArrow.w m)
  have hq : X ◁ (algSpec (.of k)).map m.right.map.op ≫ X ◁ (algSpec (.of k)).map E.hom.map.op =
      X ◁ (algSpec (.of k)).map E'.hom.map.op := by
    rw [← hm]
    exact whiskerLeft_algSpec_comp X _ _
  obtain ⟨l, hl⟩ := SchemeTorsor.exists_pullback_mapOver t.line hq
  refine ⟨⟨p.base ≫ m.right.map, ?_, pushBaseChange p.map m.right.torsor l ?_
    (whiskerLeft_algSpec_comp X _ _), ?_⟩, rfl⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.right.map) p.map_comp_base)).trans
      ((Category.assoc _ _ _).trans (congrArg (t.base ≫ ·) hm))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.sec.toFun) hl)
  · exact comp_eq_of_pairs_comp m.right.torsor.isPullback.w l p.hom_toType rfl (pairMap_fst E)
      (pairMap_snd E) (pairMap_fst E') (pairMap_snd E') (BundlesOfType.hom_toType m) hl

variable (E : BundlesOfType X π V)

/-- The push of types as a map from the pairs for a bundle. -/
def pairs (hc : c.IsCompatible c' π) : (E.right.torsor.prod _).CocycleMap
    (pushCocycle c (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) E.right.torsor ≫ π)
    (X ◁ (algSpec (.of k)).map (t.base ≫ E.hom.map).op) V₀.torsor :=
  pushPairs E.toType_proj (.ofPullback t.line _) t.map
    (SchemeTorsor.act_toInducedAlong_comp E.right.torsor E.hom.torsor) hc rfl
      (whiskerLeft_algSpec_comp X t.base _)

variable [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]

/-- **Bundles have pushes**, and one of them maps to all others. -/
theorem exists_universal_push (hc : c.IsCompatible c' π) :
    ∃ (E₁ : BundlesOfType X π V₀) (p₁ : t.Push c E E₁), ∀ (E₀ : BundlesOfType X π V₀)
      (p₀ : t.Push c E E₀), ∃ m : E₀ ⟶ E₁, m.right.map ≫ p₁.base = p₀.base := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c
    (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) E.right.torsor)
  obtain ⟨m, hm, -⟩ := (τ.induced π).existsUnique_mapOver (t.pairs E hc)
  let R : BunPoint X P := ⟨E.right.algebra, T⟩
  let E₁ : BundlesOfType X π V₀ := StructuredArrow.mk (Y := R) ⟨t.base ≫ E.hom.map, m⟩
  refine ⟨E₁, ⟨𝟙 _, Category.comp_id _, { τ with hom_proj := ?_ }, ?_⟩, fun E₀ p₀ ↦ ?_⟩
  · exact τ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm)
  · exact (Category.assoc _ _ _).symm.trans hm
  · obtain ⟨m₀, hm₀, -⟩ := τ.existsUnique_mapOver p₀.map
    let n : E₀.right ⟶ R := ⟨p₀.base, m₀⟩
    refine ⟨StructuredArrow.homMk n (BunPoint.Hom.ext p₀.map_comp_base ?_), Category.comp_id _⟩
    have hm' : (τ.hom ≫ toInducedAlong π T) ≫ m.hom = t.pairMap E ≫ t.map.hom := hm
    have h₀ := (congrArg (· ≫ E₀.toType) hm₀).trans (p₀.hom_toType.trans hm'.symm)
    have hq : X ◁ (algSpec (.of k)).map p₀.base.op ≫ X ◁ (algSpec (.of k)).map E₀.hom.map.op =
        X ◁ (algSpec (.of k)).map (t.base ≫ E.hom.map).op := by
      rw [← p₀.map_comp_base]
      exact whiskerLeft_algSpec_comp X _ _
    exact τ.inducedMapOver_comp m₀ E₀.hom.torsor hq m h₀

/-- **Bundles have pushes.** -/
theorem exists_push (hc : c.IsCompatible c' π) (t : TypePush c' V V₀) (E : BundlesOfType X π V) :
    ∃ E₀ : BundlesOfType X π V₀, Nonempty (t.Push c E E₀) :=
  let ⟨E₁, p₁, _⟩ := t.exists_universal_push E hc
  ⟨E₁, ⟨p₁⟩⟩

/-- **Functions have inverse images.** -/
theorem exists_function (hc : c.IsCompatible c' π) (t : TypePush c' V V₀)
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E') :
    ∃ ψ : ∀ E : BundlesOfType X π V, E.right.algebra,
      (∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E') ∧
        t.IsPullbackFunction c ψ ψ₀ := by
  choose E₁ p₁ h₁ using fun E ↦ t.exists_universal_push E hc
  have key : t.IsPullbackFunction c (fun E ↦ (p₁ E).base (ψ₀ (E₁ E))) ψ₀ := fun E E₀ p₀ ↦ by
    obtain ⟨m, hm⟩ := h₁ E E₀ p₀
    change (p₁ E).base (ψ₀ (E₁ E)) = _
    rw [← hψ₀ m, ← hm]
    rfl
  refine ⟨_, fun {E E'} m ↦ ?_, key⟩
  obtain ⟨p', hp'⟩ := t.exists_push_map m (p₁ E)
  refine Eq.symm ((key E' _ p').trans ?_)
  rw [hp']
  rfl

end TypePush

end MainEquivalence

end
