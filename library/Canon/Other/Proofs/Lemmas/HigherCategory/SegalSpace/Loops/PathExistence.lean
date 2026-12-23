import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PathClass

/-!
# Paths moving cells to loops exist

Into an injectively fibrant diagram over finite pointed sets a cell whose boundary comes from
`⟨0⟩` is moved to a loop along every path at `⟨0⟩` from that boundary to the unit, as the boundary
of cells is a fibration.

## Main results

* `Canon.MultiSimplicialSpace.exists_edge_of_collapsed`
* `Canon.GammaSpace.exists_isLoopAlong`
* `Canon.GammaSpace.IsLoopAlong.map_gamma`: maps of finite pointed sets keep such paths.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {k n : ℕ}

/-- In an injectively fibrant space a cell follows an edge of cells on the maps collapsing an
outer direction if it agrees there with the source of the edge. -/
theorem exists_edge_of_collapsed {X : MultiSimplicialSpace.{u} (k + n)}
    (hX : IsInjectivelyFibrant X) {j : MultiSimplex n}
    (y : (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋0⦌)
    (Y : (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋1⦌)
    (h : ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
      CollapsesOuter f → (X.map f.op).app (op ⦋0⦌)
          (SimplicialObject.δ (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦
              ⦋1⦌).obj j))) 1 Y) =
        (X.map f.op).app (op ⦋0⦌) y) :
    ∃ H, SimplicialObject.δ
        (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) 1 H = y ∧
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
        CollapsesOuter f → (X.map f.op).app (op ⦋1⦌) H = (X.map f.op).app (op ⦋1⦌) Y := by
  let b := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  let D : Subfunctor (coyoneda.obj (op (op b))) :=
    { obj := fun _ ↦ {f | CollapsesOuter f.unop}
      map := fun a f ⟨i, e, he⟩ ↦
        ⟨i, e, by
          change (a.unop ≫ f.unop) _ = _
          rw [Pi.comp_apply, he]
          rfl⟩ }
  let ι : D.toFunctor ⋙ uliftFunctor.{u, 0} ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      mapSpace.uliftCorep.{u} (op b) :=
    Functor.whiskerRight D.ι _
  have : Mono ι := @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun p ↦ by
    have : ∀ l, Mono ((ι.app p).app l) := fun l ↦ (mono_iff_injective _).2 fun a a' e ↦
      ULift.ext _ _ (Subtype.ext (congrArg ULift.down e :))
    exact NatTrans.mono_of_mono_app _
  let q := (mapSpace.evalUliftCorep (op b) X).inv ≫ mapSpace.precomp ι X
  have := mapSpace.fibration_precomp ι hX
  have : Fibration q := inferInstance
  have key : ∀ {l} (z : (X.obj (op b)).obj l) (p : MultiSimplex (k + n)) (f : p ⟶ b)
      (hf : CollapsesOuter f),
      ((q.app l z).app (op p)).app l (⟨⟨f.op, hf⟩⟩, mapSpace.idSimplex l) =
        (X.map f.op).app l z := fun {l} z p f hf ↦ by
    show (X.map f.op).app l ((X.obj _).map (𝟙 l.unop).op z) = _
    simp
  have hy : SimplicialObject.δ (mapSpace _ X) 1 (q.app (op ⦋1⦌) Y) = q.app (op ⦋0⦌) y := by
    refine ((NatTrans.naturality_apply q (SimplexCategory.δ 1).op Y).symm).trans ?_
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨⟨f, hf⟩⟩, t⟩
    show (X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op
        (SimplicialObject.δ (X.obj (op b)) 1 Y)) =
      (X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op y)
    rw [NatTrans.naturality_apply (X.map f), NatTrans.naturality_apply (X.map f)]
    exact congrArg _ (h p.unop f.unop hf)
  obtain ⟨H, hH₁, hH⟩ := exists_lift_edge q y 1 _ hy
  exact ⟨H, hH₁, fun p f hf ↦ ((key H p f hf).symm.trans
    (congrArg (fun z ↦ (z.app (op p)).app (op ⦋1⦌) (⟨⟨f.op, hf⟩⟩, mapSpace.idSimplex _)) hH)).trans
      (key Y p f hf)⟩

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

section Existence

variable {k n : ℕ} {A B : GammaSpace.{u} (k + n)}
  {e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌} {m : SegalGamma} {j : MultiSimplex n}

/-- A cell whose boundary comes from `⟨0⟩` is moved to a loop along each path there to the unit. -/
theorem exists_isLoopAlong (F : A ⟶ B) (hB : IsInjectivelyFibrant B)
    {w : (A.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋0⦌}
    (γ : (A.obj (SegalGamma.mk 0, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋1⦌)
    (h₁ : SimplicialObject.δ (A.obj (SegalGamma.mk 0,
        op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) 1 γ =
      ((A.levels.map (X := m) (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩).app
        (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app (op ⦋0⦌) w)
    (h₀ : SimplicialObject.δ (A.obj (SegalGamma.mk 0,
        op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) 0 γ =
      ((A.levels.obj (SegalGamma.mk 0)).map
        (MultiSimplex.toZero ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)).op).app
          (op ⦋0⦌) e)
    (hw : ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
      CollapsesOuter f → ((A.levels.obj m).map f.op).app (op ⦋0⦌) w =
        ((A.levels.map (X := SegalGamma.mk 0) (Y := m) ⟨Fin.elim0⟩).app (op p)).app (op ⦋0⦌)
          (((A.levels.obj (SegalGamma.mk 0)).map f.op).app (op ⦋0⦌)
            (((A.levels.map (X := m) (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩).app
              (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app (op ⦋0⦌) w))) :
    ∃ σ H, IsLoopAlong F e w σ H := by
  let b : MultiSimplex (k + n) := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  let ins := A.levels.map (X := SegalGamma.mk 0) (Y := m) ⟨Fin.elim0⟩
  let Fm : A.levels.obj m ⟶ B.levels.obj m := (Functor.curry.map F).app m
  let z : ((A.levels.obj m).obj (op b)) _⦋1⦌ := (ins.app (op b)).app (op ⦋1⦌) γ
  let Y : ((B.levels.obj m).obj (op b)) _⦋1⦌ := (Fm.app (op b)).app (op ⦋1⦌) z
  let G := ins ≫ Fm
  have hδ : ∀ (i : Fin 2), SimplicialObject.δ ((B.levels.obj m).obj (op b)) i Y =
      (G.app (op b)).app (op ⦋0⦌)
        (SimplicialObject.δ ((A.levels.obj (SegalGamma.mk 0)).obj (op b)) i γ) := fun i ↦
    (NatTrans.naturality_apply (G.app (op b)) (SimplexCategory.δ i).op γ).symm
  have hnat : ∀ {p : MultiSimplex (k + n)} (f : p ⟶ b) (l : SimplexCategoryᵒᵖ)
      (x : ((A.levels.obj (SegalGamma.mk 0)).obj (op b)).obj l),
      ((B.levels.obj m).map f.op).app l ((G.app (op b)).app l x) =
        (G.app (op p)).app l (((A.levels.obj (SegalGamma.mk 0)).map f.op).app l x) :=
    fun f l x ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality f.op) l) x).symm
  obtain ⟨H, hH₁, hH⟩ := exists_edge_of_collapsed (hB.gammaLevel m)
    ((Fm.app (op b)).app (op ⦋0⦌) w) Y fun p f hf ↦ by
      refine (congrArg _ ((hδ 1).trans (congrArg _ h₁))).trans ((hnat f _ _).trans ?_)
      exact (congrArg ((Fm.app (op p)).app (op ⦋0⦌)) (hw p f hf).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Fm.naturality f.op) (op ⦋0⦌)) w)
  refine ⟨⟨SimplicialObject.δ ((B.levels.obj m).obj (op b)) 0 H, mem_loopsSubcomplex.2
    fun p f hf ↦ ?_⟩, H, hH₁, rfl, γ, h₁, h₀, fun p f hf ↦ (hH p f hf).trans (hnat f _ _)⟩
  have hn : ∀ X, ((B.levels.obj m).map f.op).app (op ⦋0⦌)
      (SimplicialObject.δ ((B.levels.obj m).obj (op b)) 0 X) =
        SimplicialObject.δ ((B.levels.obj m).obj (op p)) 0
          (((B.levels.obj m).map f.op).app (op ⦋1⦌) X) := fun X ↦
    NatTrans.naturality_apply ((B.levels.obj m).map f.op) (SimplexCategory.δ (0 : Fin 2)).op X
  have he : ((B.levels.obj m).map f.op).app (op ⦋0⦌)
      (SimplicialObject.δ ((B.levels.obj m).obj (op b)) 0 H) =
        degenerate (B.levelUnit ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app
            (op ⦋0⦌) e) m) p := by
    refine ((hn H).trans (congrArg _ (hH p f hf))).trans ((hn Y).symm.trans ?_)
    refine (congrArg _ ((hδ 0).trans (congrArg _ h₀))).trans ?_
    refine (congrArg _ (map_degenerate G e b)).trans ((map_degenerate_self _ f).trans ?_)
    refine congrArg (degenerate · p) ?_
    exact map_levelUnit F e m
  exact he ▸ SSet.Subcomplex.mem_ofSimplex_obj _

end Existence

variable {k n : ℕ} {A B : GammaSpace.{0} (k + n)} {F : A ⟶ B}
  {e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌} {m : SegalGamma} {j : MultiSimplex n}

/-- A map of finite pointed sets carries a path moving a cell to a loop to such a path. -/
theorem IsLoopAlong.map_gamma {m' : SegalGamma} (a : m ⟶ m')
    {w : (A.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋0⦌}
    {σ : (unitLoops B ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m j
        : SSet.{0}) _⦋0⦌}
    {σ' : (unitLoops B ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m' j
        : SSet.{0}) _⦋0⦌}
    {H : (loopCell B m j) _⦋1⦌} (h : IsLoopAlong F e w σ H)
    (hσ : σ'.1 = ((B.levels.map a).app
      (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app (op ⦋0⦌) σ.1) :
    IsLoopAlong F e
      (((A.levels.map a).app (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app
        (op ⦋0⦌) w) σ'
      (((B.levels.map a).app (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app
        (op ⦋1⦌) H) := by
  obtain ⟨h₁, h₀, γ, hγ₁, hγ₀, hγ⟩ := h
  let b : MultiSimplex (k + n) := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  let Fm := Functor.curry.map F
  have hz : a ≫ (⟨fun _ ↦ none⟩ : m' ⟶ SegalGamma.mk 0) = ⟨fun _ ↦ none⟩ :=
    SegalGamma.Hom.ext (funext fun i ↦ by
      show (a.toFun i).bind (fun _ ↦ none) = none
      cases a.toFun i <;> rfl)
  have hins : (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m) ≫ a = ⟨Fin.elim0⟩ :=
    SegalGamma.Hom.ext (funext fun i ↦ i.elim0)
  have hδ : ∀ (i : Fin 2), SimplicialObject.δ (loopCell B m' j) i
      (((B.levels.map a).app (op b)).app (op ⦋1⦌) H) =
        ((B.levels.map a).app (op b)).app (op ⦋0⦌) (SimplicialObject.δ (loopCell B m j) i H) :=
    fun i ↦ (NatTrans.naturality_apply ((B.levels.map a).app (op b))
      (SimplexCategory.δ i).op H).symm
  refine ⟨?_, ?_, γ, ?_, hγ₀, fun p f hf ↦ ?_⟩
  · refine (hδ 1).trans ((congrArg (((B.levels.map a).app (op b)).app (op ⦋0⦌)) h₁).trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Fm.naturality a) (op b)) (op ⦋0⦌)) w).symm
  · exact (hδ 0).trans ((congrArg (((B.levels.map a).app (op b)).app (op ⦋0⦌)) h₀).trans hσ.symm)
  · refine hγ₁.trans ?_
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((A.levels.map_comp a ⟨fun _ ↦ none⟩).symm.trans (congrArg A.levels.map hz)) (op b))
        (op ⦋0⦌))) w).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((B.levels.map a).naturality f.op)
      (op ⦋1⦌)) H).symm.trans ((congrArg (((B.levels.map a).app (op p)).app (op ⦋1⦌))
        (hγ p f hf)).trans ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Fm.naturality a) (op p)) (op ⦋1⦌)) _).symm.trans
        (congrArg (((Fm.app m').app (op p)).app (op ⦋1⦌)) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((A.levels.map_comp ⟨Fin.elim0⟩ a).symm.trans (congrArg A.levels.map hins)) (op p))
        (op ⦋1⦌)) _

end GammaSpace

end Canon
