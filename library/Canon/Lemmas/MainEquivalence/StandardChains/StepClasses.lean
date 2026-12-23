import Canon.Lemmas.LanglandsTheory.Grassmannian.Position
import Canon.Lemmas.MainEquivalence.StandardChains.UnitMaps
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# The class of a standard chain with one step

A chain with one step may be glued by a cocharacter `κ` at an equation of its label.  In a
coordinate the equation is the variable times a unit on the disc, so the point of the affine
Grassmannian of the chain is the class of the loop `t^κ`.

## Main results

* `MainEquivalence.exists_map_openLaurent_eq`: equations of a point in a coordinate.
* `MainEquivalence.openClass_eq_of_isMove`: moves by the value of a cocharacter at an equation.
* `MainEquivalence.exists_frame_of_units`: the class of the chain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open LanglandsTheory (cocharacterUnitPoint loopTranslation variableUnit)
open LanglandsTheory.ChainMoves
open LanglandsTheory.LoopFamilies (isMove_image imageHom imageHom_map)
open LanglandsSpectral (graphsFunctionsIdeal)
open LanglandsStatement.FactorisationOperation (colour identity Reaches Label)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture allPunctured lastNode firstNode_le_offNode)
open scoped LaurentSeries PowerSeries

namespace MainEquivalence

/-- **Equations of a point on the punctured disc** are the coordinate times units of the disc. -/
theorem exists_map_openLaurent_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
    {s : Γ(X.left, V)} {D : PuncturedDiscData X} (hD : IsDiscIn V D) (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {f : (functionsFunctor.obj D : Type u)}
    (hf : graphsFunctionsIdeal D = Ideal.span {f})
    {u : (functionsFunctor.obj (allPunctured D) : Type u)ˣ}
    (hu : (functionsFunctor.map (puncture D)).hom f = u) :
    ∃ c : D.algebra⟦X⟧ˣ, Units.map (openLaurent hD hV hs : _ →* D.algebra⸨X⸩) u =
      variableUnit D.algebra *
        Units.map (LaurentSeries.ofPowerSeriesAlgHom k D.algebra : _ →* D.algebra⸨X⸩) c := by
  have h := (span_openCoordinate hD hV hs).symm.trans hf
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (h.ge (Ideal.mem_span_singleton_self f))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (h.le (Ideal.mem_span_singleton_self _))
  have hcd : openSeries hD hV hs c * openSeries hD hV hs d = 1 := PowerSeries.X_mul_cancel <| by
    rw [← openSeries_openCoordinate hD hV hs, ← map_mul, ← map_mul, ← mul_assoc, ← hc, ← hd,
      mul_one]
  refine ⟨⟨_, _, hcd, (mul_comm _ _).trans hcd⟩, Units.ext ((congrArg (openLaurent hD hV hs)
    hu.symm).trans ((openLaurent_puncture hD hV hs f).trans ?_))⟩
  rw [hc, map_mul, map_mul, openSeries_openCoordinate]
  exact congrArg (· * _) HahnSeries.ofPowerSeries_X

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  (κ : Λ →+ ℤ)

/-- The values of a cocharacter multiply. -/
theorem cocharacterUnitPoint_mul {R : Type*} [CommRing R] [Algebra k R] (u v : Rˣ) :
    cocharacterUnitPoint T κ (u * v) = cocharacterUnitPoint T κ u * cocharacterUnitPoint T κ v := by
  rw [cocharacterUnitPoint, cocharacterUnitPoint, cocharacterUnitPoint, ← torusPoint_mul]
  exact congrArg _ (MonoidHom.ext fun z => by simp [mul_zpow])

variable [Algebra.FinitePresentation k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

/-- **Moves by the value of a cocharacter** `κ` at an equation of the point give the class of the
loop `t^κ`. -/
theorem openClass_eq_of_isMove {A : RootedGrassmannianPoint k H X 0} (hA : IsLabelIn V A)
    {f : (functionsFunctor.obj (A.point.chain.discOn Set.univ) : Type u)}
    (hf : graphsFunctionsIdeal (A.point.chain.discOn Set.univ) = Ideal.span {f})
    {u : (functionsFunctor.obj (allPunctured (A.point.chain.discOn Set.univ)) : Type u)ˣ}
    (hu : (functionsFunctor.map (puncture (A.point.chain.discOn Set.univ))).hom f = u)
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    {ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _}
    (h : IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht
        (cocharacterPoint T κ u)) :
    openClass hV hs hA = loopTorsorClass k H A.point.chain.algebra (loopTranslation T κ _) := by
  obtain ⟨c, hc⟩ := exists_map_openLaurent_eq hA.isDiscIn hV hs hf hu
  have e := (pointMap_toAlgHom _ _).trans
    ((LanglandsTheory.testPointsEquiv_cocharacterPoint T (openLaurent hA.isDiscIn hV hs) κ u).trans
      ((congrArg (cocharacterUnitPoint T κ) hc).trans (cocharacterUnitPoint_mul T κ _ _)))
  exact (openClass_eq_loopTorsorClass hV hs hA h).trans ((congrArg _ e).trans
    ((congrArg (fun g => loopTorsorClass k H _ (_ * g))
      (LanglandsTheory.pointsMap_cocharacterUnitPoint T κ _ c).symm).trans
        (loopTorsorClass_mul k H _ _ _)))

variable {T κ}

/-- **The class of a chain with one step** that is glued by a cocharacter `κ` at an equation of its
label is that of the loop `t^κ`. -/
theorem exists_frame_of_units {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ = identity (FactorisationColour.whole 0 true)) {C : RootedChainPoint.{u, u + 1} k H X}
    (hC : C.chain.operation = ρ) (hl : ∀ i, ⊤ ≤ (C.chain.points i).left ⁻¹ᵁ V)
    {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
    {hx : IsClusterDisjoint X (colour ρ) x} {z : LabelFunctions hx}
    (hz : ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
      graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n})
    {e : Fin ρ.src.index.card → Label ρ → ℤ} {he : ∀ a j, e a j ≠ 0 → Reaches ρ a j}
    (he' : ∀ a j, e a j = 1) {m : ChainPoint.Hom ((z.units e he).chain T κ) C.chain}
    (hm : m.operation = eqToHom hC.symm) :
    ∃ (f : _) (hf : _) (hA : IsLabelIn V
      (⟨C, hC.trans hρ, f, hf⟩ : RootedGrassmannianPoint k H X 0)),
      openClass hV hs hA = loopTorsorClass k H C.chain.algebra (loopTranslation T κ _) := by
  subst hρ
  let ρ := identity (FactorisationColour.whole.{u + 1} 0 true)
  have hρ : (colour ρ).isHecke = true := rfl
  have hC' : (colour C.chain.operation).isHecke = true :=
    (congrArg (fun ρ => (colour ρ).isHecke) hC).trans hρ
  obtain ⟨e₀, e₁, e₂⟩ := LanglandsTheory.lift_nodes_of_eqToHom hC.symm hm hρ hC'
  let n₀ : ChainNode ρ := (ChainPoint.startNode hρ).around Set.univ
  let n₁ : ChainNode ρ := (ChainPoint.endNode hρ).around Set.univ
  let N : ChainNode ρ := (ChainPoint.endNode hρ).offPoints Set.univ
  have h₀ (τ : FactorisationOperation.{u + 1}) (h : (colour τ).isHecke = true) :
      (ChainPoint.startNode h).around Set.univ ≤ (ChainPoint.endNode h).offPoints Set.univ :=
    ⟨subset_rfl, fun _ h => h.elim, fun _ _ _ _ _ => trivial⟩
  have h₁ : n₁ ≤ N := (ChainPoint.endNode hρ).around_le_offPoints Set.univ
  let i : Label ρ := (0 : Fin 1)
  have hi (j : Label ρ) : j = i := Subsingleton.elim (α := Fin 1) j 0
  have hu : ∏ j, unitOrOne (z.fn j N) ^
      (setMultiplicity e n₁.inputs j - setMultiplicity e n₀.inputs j) = unitOrOne (z.fn i N) := by
    classical
    have hn₀ : setMultiplicity e n₀.inputs i = 0 := finsum_mem_empty
    have hn₁ : setMultiplicity e n₁.inputs i = 1 :=
      (finsum_eq_single _ (0 : Fin 1) fun a ha =>
        (ha (Subsingleton.elim (α := Fin 1) a 0)).elim).trans
          (finsum_eq_if.trans ((if_pos ⟨rfl, rfl⟩).trans (he' _ _)))
    rw [Finset.prod_eq_single i (fun j _ hj => (hj (hi j)).elim) fun h =>
      (h (Finset.mem_univ i)).elim, hn₁, hn₀, sub_zero, zpow_one]
  -- the unit sections and the move between them on the disc of the chain
  let ψ := (functionsFunctor.map (imageHom m e₂.ge)).hom
  obtain ⟨s₀, hs₀, s₁, hs₁, h⟩ : ∃ (s₀ : _) (hs₀ : _) (s₁ : _) (hs₁ : _),
      IsMove (s := s₀) (t := s₁) (h₀ C.chain.operation hC')
        ((ChainPoint.endNode hC').around_le_offPoints Set.univ) hs₀ hs₁
        (cocharacterPoint T κ (Units.map (MonoidHomClass.toMonoidHom ψ) (unitOrOne (z.fn i N)))) :=
    ⟨_, _, _, _, (congrArg (IsMove _ _ _ _)
      (LanglandsTheory.Grassmannian.testHom_comp_cocharacterPoint T κ _ _)).mp
        (isMove_image m e₀.ge e₁.ge e₂.ge (isMove_units z e he (h₀ ρ hρ) h₁ hu))⟩
  have hA : IsLabelIn V (⟨C, hC, s₀, hs₀⟩ : RootedGrassmannianPoint k H X 0) := hl
  refine ⟨s₀, hs₀, hA, openClass_eq_of_isMove T κ hV hs hA
    (f := (functionsFunctor.map (imageHom m e₁.ge)).hom (z.fn i n₁)) ?_ ?_ h⟩
  · have hn : n₁.support = {i} := Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun j _ => hi j⟩
    exact (LanglandsTheory.map_graphsFunctionsIdeal (imageHom m e₁.ge) (card_points_disc_eq_one hn)
      hA.isDiscIn.card_points).symm.trans ((congrArg (Ideal.map _) (hz i n₁ hn rfl)).trans
        ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)))
  · have hd : (imageHom m e₁.ge).map = (imageHom m e₂.ge).map :=
      (imageHom_map m e₁.ge).trans (imageHom_map m e₂.ge).symm
    exact (map_map_functions (f₁ := imageHom m e₁.ge) (g₁ := puncture (C.chain.discOn Set.univ))
      (f₂ := ChainNode.discHom hx h₁) (g₂ := imageHom m e₂.ge)
      ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm)) (z.fn i n₁)).trans
        (congrArg ψ ((z.map_fn i h₁).trans (val_unitOrOne (z.isUnit_fn i N fun _ => trivial)).symm))

end MainEquivalence

end
