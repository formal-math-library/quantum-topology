import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingPairs

/-!
# The looping comparison exists

For a symmetric monoidal Segal space receiving all bordisms, the map of bordisms in one direction
to its loops at `e` gives on homotopy categories a functor which sends a manifold or bordism to
the loop to which any lift of it among all bordisms is moved.

## Main results

* `Canon.Bordism.map_loopingClass`: the classes commute with maps of the inner direction.
* `Canon.Bordism.exists_isLoopingCompatible`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

namespace PathGroupoid

/-- A class equal to the moved image of a class is that image, up to the equality of its source. -/
theorem heq_map_of_eq {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y] (χ : X ⟶ Y)
    {a b : X _⦋0⦌} {τ : Y _⦋0⦌}
    (hτ : τ = χ.app (op ⦋0⦌) a) (c : vertex a ⟶ vertex b)
    (c' : vertex τ ⟶ vertex (χ.app (op ⦋0⦌) b))
    (h : c' = eqToHom (congrArg vertex hτ) ≫ (PathGroupoid.map χ).map c) :
    c' ≍ (PathGroupoid.map χ).map c :=
  (heq_of_eq h).trans (eqToHom_comp_heq _ _)

end PathGroupoid

namespace GammaSpace

variable {k n : ℕ} {B : GammaSpace.{0} (k + n)}
  {e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}

/-- The strict loops act on the inner directions by the maps of loops. -/
theorem strictLoops_levels_obj_map (m : SegalGamma) {j j' : MultiSimplex n} (g : j' ⟶ j) :
    ((strictLoops (k := k) (n := n) B e₀).levels.obj m).map g.op =
      (MultiSimplicialSpace.loops (B.levels.obj m) (B.levelUnit e₀ m)).map g.op :=
  (congrArg (· ≫ (MultiSimplicialSpace.loops (B.levels.obj m) (B.levelUnit e₀ m)).map g.op)
    (NatTrans.congr_app ((MultiSimplicialSpace.loopsMapTo_congr (B.levels.map_id m)
      (levelUnit_map e₀ (𝟙 m))
      (by rfl)).trans (MultiSimplicialSpace.loopsMapTo_id _)) (op j))).trans (Category.id_comp _)

/-- A map of Gamma-objects commutes with the vertices of the edges of their Segal spaces. -/
theorem app_vertexMap {A A' : GammaSpace.{0} 1} (g : A ⟶ A') (m : SegalGamma) (i : Fin 2)
    (x : ((A.segalSpaces.obj m) _⦋1⦌) _⦋0⦌) :
    (g.app (m, op lineVertex)).app (op ⦋0⦌)
        (((A.segalSpaces.obj m).vertexMap ⦋1⦌ i).app (op ⦋0⦌) x) =
      ((A'.segalSpaces.obj m).vertexMap ⦋1⦌ i).app (op ⦋0⦌)
        ((((segalSpacesMap g).app m).app (op ⦋1⦌)).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (((segalSpacesMap g).app m).naturality
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (op ⦋0⦌)) x

open SimplicialSpace.HomotopyCategory in
/-- Along a class of paths from the image of an edge to an edge the image of the class of the edge
and that of the target are exchanged. -/
theorem map_imageEdge_comp_ofPaths {A A' : GammaSpace.{0} 1}
    {hA : A.IsSymmetricMonoidalNFoldSegalSpace} {hA' : A'.IsSymmetricMonoidalNFoldSegalSpace}
    (g : A ⟶ A') [∀ a, SSet.KanComplex ((A'.segalSpaces.obj (SegalGamma.mk 1)).obj a)]
    (v : ((A.segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌)
    {σ : ((A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌}
    (c : PathGroupoid.vertex
      ((((segalSpacesMap g).app (SegalGamma.mk 1)).app (op ⦋1⦌)).app (op ⦋0⦌) v) ⟶
        PathGroupoid.vertex σ)
    {c₀ : PathGroupoid.vertex (X := (A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌)
      ((g.app (SegalGamma.mk 1, op lineVertex)).app (op ⦋0⦌)
        (((A.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v)) ⟶
      PathGroupoid.vertex (X := (A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌)
        (((A'.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ)}
    {c₁ : PathGroupoid.vertex (X := (A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌)
      ((g.app (SegalGamma.mk 1, op lineVertex)).app (op ⦋0⦌)
        (((A.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v)) ⟶
      PathGroupoid.vertex (X := (A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌)
        (((A'.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) σ)}
    (h₀ : c₀ ≍ (PathGroupoid.map ((A'.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0)).map c)
    (h₁ : c₁ ≍ (PathGroupoid.map ((A'.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1)).map c) :
    (homotopyMap (hA := hA) (hB := hA') g).map
        (imageEdge (hA.isSegalSpace_segalSpaces (SegalGamma.mk 1))
          ((segalSpacesMap (𝟙 A)).app (SegalGamma.mk 1)) v) ≫
        (ofPaths (hA'.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map c₁ =
      (ofPaths (hA'.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map c₀ ≫
        imageEdge (hA'.isSegalSpace_segalSpaces (SegalGamma.mk 1))
          (𝟙 (A'.segalSpaces.obj (SegalGamma.mk 1))) σ := by
  refine (congrArg (· ≫ _) (map_imageEdge_eq _ _ v)).trans ?_
  have he : ∀ i, PathGroupoid.vertex (X := (A'.segalSpaces.obj (SegalGamma.mk 1)) _⦋0⦌) _ = _ :=
    fun i ↦ congrArg PathGroupoid.vertex (app_vertexMap g _ i v)
  exact ofSimplex_comp_ofPaths (X := A'.segalSpaces.obj (SegalGamma.mk 1)) c _ _ _ _
    ((eq_of_heq (h₀.trans (eqToHom_comp_heq _ (he 0)).symm)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    ((eq_of_heq (h₁.trans (eqToHom_comp_heq _ (he 1)).symm)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm))

end GammaSpace

namespace Bordism

open GammaSpace

variable {d : ℕ} {B : GammaSpace.{0} (d + 1)} (η : PBord (d + 1) ⟶ B)
  (e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
  (hB : B.IsSymmetricMonoidalNFoldSegalSpace)
  {m : SegalGamma} {j j' : MultiSimplex 1}
  [SSet.KanComplex (receivedLoops η e m j : SSet.{0})]
  [SSet.KanComplex (receivedLoops η e m j' : SSet.{0})]
  {v : ((PBordOfDim (d + 1) 1).obj (m, op j)) _⦋0⦌}
  {w : ((PBord (d + 1)).obj ((innerIndex d 1).obj (m, op j))) _⦋0⦌}
  {σ : (receivedLoops η e m j : SSet.{0}) _⦋0⦌}
  {H : ((InjectiveReplacement.obj B).obj ((innerIndex d 1).obj (m, op j))) _⦋1⦌}

/-- The classes commute with maps of the inner direction. -/
theorem map_loopingClass (g : j' ⟶ j)
    {χ : (receivedLoops η e m j : SSet.{0}) ⟶ receivedLoops η e m j'}
    (hχ : χ = ((symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).levels.obj m).map g.op)
    (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (s : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e w σ H)
    (h' : IsLoopingOf ((((PBordOfDim (d + 1) 1).levels.obj m).map g.op).app (op ⦋0⦌) v)
      (BordismFamily.toOfDim ((((PBord (d + 1)).levels.obj m).map
        ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).map g).op).app (op ⦋0⦌) w)))
    (s' : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e
      ((((PBord (d + 1)).levels.obj m).map
        ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).map g).op).app (op ⦋0⦌) w)
      (χ.app (op ⦋0⦌) σ)
      ((((GammaSpace.levels (InjectiveReplacement.obj B)).obj m).map
        ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).map g).op).app (op ⦋1⦌) H))
    (hv : (show (receivedLoops η e m j' : SSet.{0}) _⦋0⦌ from
        ((receivedLoopingMap η e).app (m, op j')).app (op ⦋0⦌)
          ((((PBordOfDim (d + 1) 1).levels.obj m).map g.op).app (op ⦋0⦌) v)) =
      χ.app (op ⦋0⦌) (((receivedLoopingMap η e).app (m, op j)).app (op ⦋0⦌) v)) :
    loopingClass η e hB h' s' ≍ (PathGroupoid.map χ).map (loopingClass η e hB h s) := by
  let ψ := ((GammaSpace.levels (InjectiveReplacement.obj B)).obj m).map
    ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).map g).op
  have hG : ψ.app (op ⦋1⦌) (receivedLoopingEdge η e h) = receivedLoopingEdge η e h' :=
    map_receivedLoopingEdge η e
      ((𝟙 m, g.op) : ((m, op j) : SegalGamma × (MultiSimplex 1)ᵒᵖ) ⟶ (m, op j')) h h' rfl rfl
  let χ₀ : (receivedLoops η e m j : SSet.{0}) ⟶ receivedLoops η e m j' :=
    (MultiSimplicialSpace.loops (k := d) (n := 1)
      ((GammaSpace.levels (InjectiveReplacement.obj B)).obj m)
      (levelUnit (k := d) (n := 1) (InjectiveReplacement.obj B)
        (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)) m)).map g.op
  obtain rfl : χ = χ₀ := hχ.trans (strictLoops_levels_obj_map m g)
  have key : ∀ (τ : (receivedLoops η e m j' : SSet.{0}) _⦋0⦌)
      (hτ : τ = χ₀.app (op ⦋0⦌)
        (((receivedLoopingMap η e).app (m, op j)).app (op ⦋0⦌) v))
      (G : (loopCell (k := d) (InjectiveReplacement.obj B) m j') _⦋1⦌)
      (_ : ψ.app (op ⦋1⦌) (receivedLoopingEdge η e h) = G)
      (z : (loopCell (k := d) (InjectiveReplacement.obj B) m j') _⦋0⦌)
      (k₁ : SimplicialObject.δ (loopCell (k := d) (InjectiveReplacement.obj B) m j') 1 G = z)
      (k₀ : SimplicialObject.δ (loopCell (k := d) (InjectiveReplacement.obj B) m j') 0 G = τ.1)
      (oG : IsOverUnit G)
      (k₁' : SimplicialObject.δ (loopCell (k := d) (InjectiveReplacement.obj B) m j') 1
        (ψ.app (op ⦋1⦌) H) = z)
      (k₀' : SimplicialObject.δ (loopCell (k := d) (InjectiveReplacement.obj B) m j') 0
        (ψ.app (op ⦋1⦌) H) = (χ₀.app (op ⦋0⦌) σ).1)
      (oH : IsOverUnit (ψ.app (op ⦋1⦌) H)),
      loopClass (m := m) (j := j') (σ := τ) (σ' := χ₀.app (op ⦋0⦌) σ)
          hB.isInjectivelyFibrant_replacement hB.isWeakEquivalence_from_zero_replacement
          k₁ k₀ oG k₁' k₀' oH =
        eqToHom (congrArg PathGroupoid.vertex hτ) ≫
          (PathGroupoid.map χ₀).map
            (loopingClass η e hB h s) := by
    rintro τ rfl G rfl z k₁ k₀ oG k₁' k₀' oH
    obtain rfl : z = ψ.app (op ⦋0⦌) (((η ≫ InjectiveReplacement.unit B).app _).app (op ⦋0⦌) w) :=
      k₁'.symm.trans ((NatTrans.naturality_apply ψ _ H).symm.trans (congrArg _ s.1))
    exact ((Category.id_comp _).trans (map_loopClass_inner (k := d) (n := 1) (m := m) (j := j)
      (j' := j') (σ := ((receivedLoopingMap η e).app (m, op j)).app (op ⦋0⦌) v) (σ' := σ)
      hB.isInjectivelyFibrant_replacement hB.isWeakEquivalence_from_zero_replacement g
      (δ_one_receivedLoopingEdge η e h) (δ_zero_receivedLoopingEdge η e h)
      (isOverUnit_loopingEdge e η h) s.1 s.2.1 (isOverUnit_of_isLoopAlong s))).symm
  exact PathGroupoid.heq_map_of_eq χ₀ hv (loopingClass η e hB h s) _
    (key _ hv _ hG _ _ _ _ _ _ _)

/-- The index of the edges of a line. -/
abbrev lineEdge : MultiSimplex 1 :=
  (MultiSimplicialSpace.directionFunctor 0 fun _ ↦ ⦋0⦌).obj ⦋1⦌

/-- A vertex of the edges of a line. -/
abbrev lineEnd (i : Fin 2) : lineVertex ⟶ lineEdge :=
  (MultiSimplicialSpace.directionFunctor 0 fun _ ↦ ⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

omit [SSet.KanComplex (receivedLoops η e m j : SSet.{0})]
  [SSet.KanComplex (receivedLoops η e m j' : SSet.{0})] in
include hB in
/-- Bordisms in one direction compare with the loops in a receiver of all bordisms. -/
theorem exists_isLoopingCompatible (h : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)
    (hΛ : (symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app
      (op ⦋0⦌) e)).IsSymmetricMonoidalNFoldSegalSpace) :
    ∃ (K : (PBordOfDim (d + 1) 1).HomotopyCategory h ⥤ (symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).HomotopyCategory hΛ)
      (_ : K.Braided), IsLoopingCompatible (𝟙 _) η e K := by
  let g := receivedLoopingMap η e
  let K := homotopyMap (hA := h) (hB := hΛ) g
  refine ⟨K, inferInstance, fun v w σ H l s ↦ loopingIso η e hB l s,
    fun v w σ H l₀ l₁ s₀ s₁ l s ↦ ?_, fun v w σ H l₀ s₀ l₁ s₁ l s l' s' ↦
      μ_map_imageSumIso_loopingIso η e hB v w σ H l' s' l₀ s₀ l₁ s₁ l s⟩
  have hf := hB.isInjectivelyFibrant_replacement
  have := kanComplex_loops (k := d) (n := 1) hf
    (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))
    (SegalGamma.mk 1) lineEdge
  have := kanComplex_loops (k := d) (n := 1) hf
    (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))
    (SegalGamma.mk 1) lineVertex
  let L := (symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).segalSpaces.obj (SegalGamma.mk 1)
  have : ∀ a, SSet.KanComplex (L.obj a) := (hΛ.isSegalSpace_segalSpaces _).isKan
  let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
  have hv := fun i ↦ GammaSpace.app_vertexMap g (SegalGamma.mk 1) i v
  let c := loopingClass η e hB (m := SegalGamma.mk 1) (j := lineEdge) l s
  have h₀ := map_loopingClass η e hB (m := SegalGamma.mk 1) (lineEnd 0)
    (χ := L.vertexMap ⦋1⦌ 0) rfl l s l₀ s₀ (hv 0)
  have h₁ := map_loopingClass η e hB (m := SegalGamma.mk 1) (lineEnd 1)
    (χ := L.vertexMap ⦋1⦌ 1) rfl l s l₁ s₁ (hv 1)
  exact GammaSpace.map_imageEdge_comp_ofPaths (A' := symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)) g v c h₀ h₁

end Bordism

end Canon
