import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitPointing
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeProductExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CommaSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DesignatedLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PrismExtension

/-!
# Paths inserting units

At a partial grid a family of objects at all cells is approximated by one at the occupied cells
with paths from its image with units inserted. Among these, the ones whose paths are equivalences
at the occupied cells are designated: every boundary ending at a designated vertex fills, as the
units are initial among the objects under them.

## Main results

* `Canon.PartialGrid.IsDesignated`
* `Canon.PartialGrid.exists_designated`
* `Canon.PartialGrid.exists_filler_comma`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.PartialGrid

variable {n : ℕ}

/-- The retraction of all cells onto the occupied ones. -/
noncomputable def lookupHom (X : PartialGrid n) :
    SegalGamma.mk (∏ i, (X.index i).len) ⟶ X.size :=
  ⟨X.lookup⟩

theorem cellHom_comp_lookupHom (X : PartialGrid n) : X.cellHom ≫ X.lookupHom = 𝟙 _ :=
  SegalGamma.Hom.ext (funext fun _ ↦ X.lookup_eq_some_iff.2 rfl)

theorem lookupHom_comp_proj (X : PartialGrid n) (s : Fin X.size.card) :
    X.lookupHom ≫ SegalGamma.proj X.size.card s = SegalGamma.proj _ (X.cell s) := by
  refine SegalGamma.Hom.ext (funext fun γ ↦ ?_)
  show (X.lookup γ).bind (SegalGamma.proj X.size.card s).toFun = _
  rcases h : X.lookup γ with - | t
  · exact (if_neg fun e ↦ by rw [X.lookup_eq_some_iff.2 e.symm] at h; cases h).symm
  · obtain rfl := X.lookup_eq_some_iff.1 h
    simp [SegalGamma.proj, X.cell_injective.eq_iff]

theorem cellHom_comp_proj_of_lookup_eq_none (X : PartialGrid n)
    {γ : Fin (∏ i, (X.index i).len)} (h : X.lookup γ = none) :
    X.cellHom ≫ SegalGamma.proj _ γ = SegalGamma.zeroHom _ _ :=
  SegalGamma.Hom.ext (funext fun s ↦ if_neg fun e ↦ by
    rw [X.lookup_eq_some_iff.2 e] at h
    cases h)

variable (S : SymmetricMonoidalQuasicategory.{u}) (O : SegalGamma)
  (e : (S.diagram.obj O) _⦋0⦌)

/-- The objects at the occupied cells. -/
noncomputable abbrev occupiedObjects : PartialGrid n ⥤ SSet.{u} :=
  occupied n ⋙ S.pointed O e

/-- The objects at all cells. -/
noncomputable abbrev cellObjects : PartialGrid n ⥤ SSet.{u} :=
  (toBase n ⋙ SegalGamma.ofSimplices n) ⋙ S.pointed O e

/-- Inserting units at the empty cells. -/
noncomputable def insertUnits : occupiedObjects (n := n) S O e ⟶ cellObjects S O e :=
  Functor.whiskerRight (insertEmpty n) (S.pointed O e)

/-- Restricting to the occupied cells. -/
noncomputable def toOccupied (X : PartialGrid n) :
    (cellObjects S O e).obj X ⟶ (occupiedObjects S O e).obj X :=
  (S.pointed O e).map X.lookupHom

/-- The objects under the units, forgetting the pointing. -/
noncomputable abbrev underlyingObjects (X : SegalGamma) :
    (S.pointed O e).obj X ⟶ S.diagram.obj X :=
  (SSet.pointedDiagram.forget S.diagram (S.pointing O e)).app X

theorem insertUnits_toOccupied (X : PartialGrid n) :
    (insertUnits S O e).app X ≫ toOccupied S O e X = 𝟙 _ :=
  ((S.pointed O e).map_comp _ _).symm.trans
    ((congrArg (S.pointed O e).map X.cellHom_comp_lookupHom).trans ((S.pointed O e).map_id _))

variable {S O e}

/-- Lines from inserted units extend, with prescribed restriction to the occupied cells up to
homotopy. -/
theorem exists_line (hO : O.card = 0) (X : PartialGrid n) {m : ℕ}
    (x : (Δ[m] : SSet.{u}) ⟶ (occupiedObjects S O e).obj X)
    (b : (Δ[m] : SSet.{u}) ⟶ (cellObjects S O e).obj X)
    (k : (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ (cellObjects S O e).obj X)
    (k₀ : SSet.ι₀ ≫ k = ∂Δ[m].ι ≫ x ≫ (insertUnits S O e).app X)
    (k₁ : SSet.ι₁ ≫ k = ∂Δ[m].ι ≫ b)
    (L : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ (occupiedObjects S O e).obj X)
    (L₀ : SSet.ι₀ ≫ L = x) (L₁ : SSet.ι₁ ≫ L = b ≫ toOccupied S O e X)
    (hL : ∂Δ[m].ι ▷ Δ[1] ≫ L = k ≫ toOccupied S O e X) :
    ∃ H : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ (cellObjects S O e).obj X,
      SSet.ι₀ ≫ H = x ≫ (insertUnits S O e).app X ∧ SSet.ι₁ ≫ H = b ∧
      ∂Δ[m].ι ▷ Δ[1] ≫ H = k ∧
      ∀ s : Fin X.size.card, ∃ M : SSet.Homotopy
          (H ≫ toOccupied S O e X ≫ underlyingObjects S O e X.size ≫
            S.diagram.map (SegalGamma.proj X.size.card s))
          (L ≫ underlyingObjects S O e X.size ≫ S.diagram.map (SegalGamma.proj X.size.card s)),
        M.IsInvertible := by
  let N := ∏ i, (X.index i).len
  let φ := (insertUnits S O e).app X
  let π := toOccupied S O e X
  let W' : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let C : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).Subcomplex := W'.unionProd ∂Δ[1]
  have hC := SSet.Subcomplex.unionProd.isPushout W' (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let ends : (Δ[m] : SSet.{u}) ⊗ (∂Δ[1] : SSet.{u}) ⟶ (cellObjects S O e).obj X :=
    lift (lift (fst _ _) (fst _ _)) (snd _ _) ≫ SSet.coconeEnds (x ≫ φ) b
  have w : W'.ι ▷ (∂Δ[1] : SSet.{u}) ≫ ends =
      (W' : SSet.{u}) ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ k := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, t, ht⟩ ↦ ?_
    change (if SSet.stdSimplex.asOrderHom t 0 = 0 then (x ≫ φ).app l z.1 else b.app l z.1) =
      k.app l (z, t)
    rcases SSet.eq_or_eq_of_mem_boundary_one ht with h | h
    · rw [if_pos (h 0), SSet.app_end_zero k z h, k₀]; rfl
    · rw [if_neg (by rw [h 0]; exact one_ne_zero), SSet.app_end_one k z h, k₁]; rfl
  let a : (C : SSet.{u}) ⟶ (cellObjects S O e).obj X := hC.desc ends k w
  have ha : a ≫ π = C.ι ≫ L := by
    refine hC.hom_ext ?_ ((hC.inr_desc_assoc _ _ _ π).trans (hL.symm.trans rfl))
    refine (hC.inl_desc_assoc _ _ _ π).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, t, ht⟩ ↦ ?_
    change π.app l (if SSet.stdSimplex.asOrderHom t 0 = 0 then (x ≫ φ).app l z else b.app l z) =
      L.app l (z, t)
    rcases SSet.eq_or_eq_of_mem_boundary_one ht with h | h
    · rw [if_pos (h 0), SSet.app_end_zero L z h, L₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (insertUnits_toOccupied S O e X) l)
        (x.app l z)
    · rw [if_neg (by rw [h 0]; exact one_ne_zero), SSet.app_end_one L z h, L₁]
      rfl
  let q : ∀ γ : Fin N, (cellObjects S O e).obj X ⟶ (S.pointed O e).obj (SegalGamma.mk 1) :=
    fun γ ↦ (S.pointed O e).map (SegalGamma.proj N γ)
  have hcomp : ∀ γ : Fin N, ∃ bγ : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶
      (S.pointed O e).obj (SegalGamma.mk 1), C.ι ≫ bγ = a ≫ q γ ∧
        ∀ s, X.lookup γ = some s →
          bγ = L ≫ (S.pointed O e).map (SegalGamma.proj X.size.card s) := by
    intro γ
    rcases h : X.lookup γ with - | s
    · let v : (Δ[m] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
      let y := (q γ).app _ (φ.app _ (x.app _ v))
      have hy : SSet.IsInitialVertex_o y := by
        have e₁ : φ ≫ q γ = (S.pointed O e).map (SegalGamma.zeroHom X.size (SegalGamma.mk 1)) :=
          ((S.pointed O e).map_comp _ _).symm.trans
            (congrArg (S.pointed O e).map (X.cellHom_comp_proj_of_lookup_eq_none h))
        show SSet.IsInitialVertex_o ((φ ≫ q γ).app _ (x.app _ v))
        rw [e₁]
        exact S.isInitialVertex_map_zeroHom hO (SegalGamma.mk 1) (x.app _ v)
      have hb : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
          t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun t ↦ by
        rw [SSet.boundary_obj_eq_univ 0 1]; trivial
      obtain ⟨g, hg⟩ := SSet.exists_extension_of_isInitialVertex hy C (a ≫ q γ)
        (fun v ↦ Or.inl ⟨trivial, hb v.2⟩) fun l z _ hz ↦ by
          refine congrArg ((q γ).app _) ?_
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc ends k w) _)
            ((_, ⟨_, hb ((((Δ[m] : SSet.{u}) ⊗ Δ[1]).map
              (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ 0).op z).2)⟩) :
              ((Δ[m] : SSet.{u}) ⊗ (∂Δ[1] : SSet.{u})).obj _)).trans ?_
          refine (if_pos ?_).trans (congrArg ((x ≫ φ).app _) ?_)
          · by_contra h0
            refine hz (Or.inl ⟨trivial, fun hs ↦ ?_⟩)
            obtain ⟨i, hi⟩ := hs 0
            exact h0 (Fin.le_zero_iff.1
              (((SSet.stdSimplex.asOrderHom z.2).monotone (Fin.zero_le i)).trans_eq hi))
          · refine SSet.stdSimplex.obj₀Equiv.injective (Eq.trans ?_
              (Equiv.apply_symm_apply _ _).symm)
            by_contra h0
            refine hz (Or.inr ⟨fun hs ↦ ?_, trivial⟩)
            obtain ⟨i, hi⟩ := hs 0
            exact h0 (Fin.le_zero_iff.1
              (((SSet.stdSimplex.asOrderHom z.1).monotone (Fin.zero_le i)).trans_eq hi))
      exact ⟨g, hg, fun _ hs ↦ by cases hs⟩
    · refine ⟨L ≫ (S.pointed O e).map (SegalGamma.proj X.size.card s), ?_, fun t ht ↦ by
        obtain rfl := Option.some.inj ht
        rfl⟩
      rw [← Category.assoc, ← ha, Category.assoc]
      refine congrArg (a ≫ ·) (((S.pointed O e).map_comp _ _).symm.trans ?_)
      exact congrArg (S.pointed O e).map
        ((X.lookupHom_comp_proj s).trans (congrArg (SegalGamma.proj N) (X.lookup_eq_some_iff.1 h)))
  choose bγ hbγ hbs using hcomp
  have := S.isQuasicategory (SegalGamma.mk 1)
  have := S.isQuasicategory (SegalGamma.mk N)
  have := S.isQuasicategory ((toBase n ⋙ SegalGamma.ofSimplices n).obj X)
  have := SSet.quasicategory_pi (P := fun _ : Fin N ↦ S.underlying)
  let Y := SegalGamma.mk N
  let pr : ∀ γ : Fin N, S.diagram.obj Y ⟶ S.underlying :=
    fun γ ↦ S.diagram.map (SegalGamma.proj N γ)
  have hpr : ∀ γ : Fin N, Pi.lift pr ≫ Pi.π _ γ = pr γ := fun γ ↦ Pi.lift_π pr γ
  obtain ⟨H, hH, M, hM⟩ := SSet.coconeSpace_o.exists_extension_of_pi
    (F' := fun _ ↦ (S.pointing O e).app (SegalGamma.mk 1)) (S.segal N).hasHomotopyLifts
    (fun γ ↦ (congrArg ((S.pointing O e).app Y ≫ ·) (hpr γ)).trans
      (((S.pointing O e).naturality (SegalGamma.proj N γ)).symm.trans (Category.id_comp _)))
    a bγ
    (fun γ ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hbγ γ))).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·)
        (((SSet.pointedDiagram.forget S.diagram (S.pointing O e)).naturality
          (SegalGamma.proj N γ)).trans (congrArg (_ ≫ ·) (hpr γ).symm)))))
    (fun γ ↦ (congrArg SSet.coconeSpace_o.cylinderOf (hbγ γ)).trans
      (congrArg (SSet.coconeSpace_o.cylinderOf a ≫ ·) (hpr γ).symm))
  refine ⟨H, ?_, ?_, ?_, fun s ↦ ?_⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have ht : (SSet.ι₀.app l z : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj l).2 ∈
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 1
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH l)
      ⟨SSet.ι₀.app l z, Or.inl ⟨trivial, ht⟩⟩).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc ends k w) l)
        ((z, ⟨_, ht⟩) : ((Δ[m] : SSet.{u}) ⊗ (∂Δ[1] : SSet.{u})).obj l)).trans ?_)
    change (if (0 : Fin 2) = 0 then (x ≫ φ).app l z else b.app l z) = _
    exact if_pos rfl
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have ht : (SSet.ι₁.app l z : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj l).2 ∈
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 0
      exact (by decide : (1 : Fin 2) ≠ 0) hi
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH l)
      ⟨SSet.ι₁.app l z, Or.inl ⟨trivial, ht⟩⟩).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc ends k w) l)
        ((z, ⟨_, ht⟩) : ((Δ[m] : SSet.{u}) ⊗ (∂Δ[1] : SSet.{u})).obj l)).trans ?_)
    change (if (1 : Fin 2) = 0 then (x ≫ φ).app l z else b.app l z) = _
    exact if_neg (by decide)
  · exact ((congrArg (SSet.Subcomplex.unionProd.ι₂ W' ∂Δ[1] ≫ ·) hH).trans
      (hC.inr_desc ends k w))
  · let γ : Fin N := X.cell s
    have hs : bγ γ = L ≫ (S.pointed O e).map (SegalGamma.proj X.size.card s) :=
      hbs γ s (X.lookup_eq_some_iff.2 rfl)
    have hM' := hM.postcomp (Pi.π (fun _ : Fin N ↦ S.underlying) γ)
    refine ⟨SSet.Homotopy.ofCylinder (M.postcomp (Pi.π _ γ)).h ?_ ?_, fun z ↦
      SSet.isEquivalenceEdge_of_edge_eq (e := (M.postcomp (Pi.π _ γ)).track z) rfl (hM' z)⟩
    · refine (M.postcomp (Pi.π _ γ)).h₀.trans ?_
      simp only [Category.assoc]
      refine congrArg (H ≫ ·) ((congrArg (underlyingObjects S O e Y ≫ ·) (hpr γ)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ S.diagram.map (SegalGamma.proj X.size.card s))
        ((SSet.pointedDiagram.forget S.diagram (S.pointing O e)).naturality X.lookupHom).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (underlyingObjects S O e Y ≫ ·)
        ((congrArg S.diagram.map (X.lookupHom_comp_proj s).symm).trans (S.diagram.map_comp _ _))
    · refine (M.postcomp (Pi.π _ γ)).h₁.trans ((Pi.lift_π _ γ).trans ?_)
      refine (congrArg (· ≫ _) hs).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (L ≫ ·) ((SSet.pointedDiagram.forget S.diagram (S.pointing O e)).naturality _)

/-- The path of a point of the comma space of inserting units, as an edge. -/
noncomputable def track (X : PartialGrid n)
    (r : (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u}) _⦋0⦌) :
    ((cellObjects S O e).obj X) _⦋1⦌ :=
  (SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm r)).app _
    (SSet.stdSimplex.objMk₁ 1, (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 _)))

theorem track_app (X : PartialGrid n) {W : SSet.{u}}
    (a : W ⟶ (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u})) (w : W _⦋0⦌) :
    track X (a.app _ w) =
      (SSet.commaSpace.cylinder a).app _ (SSet.stdSimplex.objMk₁ 1, W.σ 0 w) := by
  rw [track, ← SSet.yonedaEquiv_symm_comp, SSet.commaSpace.cylinder, Category.assoc,
    MonoidalClosed.uncurry_natural_left]
  refine congrArg ((MonoidalClosed.uncurry (a ≫ SSet.commaSpace.path _)).app _)
    (Prod.ext rfl ?_)
  exact (NatTrans.naturality_apply (SSet.yonedaEquiv.symm w) _ _).trans
    (congrArg (W.σ 0) ((SSet.yonedaEquiv_symm_app_objEquiv_symm w (𝟙 _)).trans
      (W.map_id_apply _ _)))

/-- A path from inserted units is designated when at the occupied cells it is an equivalence. -/
def IsDesignated (X : PartialGrid n)
    (r : (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u}) _⦋0⦌) : Prop :=
  SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((underlyingObjects S O e X.size).app _
    ((toOccupied S O e X).app _ (track X r))))

/-- Every family of objects at all cells is the end of a designated path. -/
theorem exists_designated (hO : O.card = 0) (X : PartialGrid n)
    (b : ((cellObjects S O e).obj X) _⦋0⦌) :
    ∃ r, IsDesignated X r ∧
      (SSet.commaSpace.finish ((insertUnits S O e).app X)).app _ r = b := by
  let b' : (Δ[0] : SSet.{u}) ⟶ (cellObjects S O e).obj X := SSet.yonedaEquiv.symm b
  let x := b' ≫ toOccupied S O e X
  have h0 : ∀ {Z : SSet.{u}} (f g : (∂Δ[0] : SSet.{u}) ⟶ Z), f = g := fun f g ↦
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      (z.2 fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
  have h0' : ∀ {Z : SSet.{u}} (f g : (∂Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Z), f = g := fun f g ↦
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      (z.1.2 fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
  obtain ⟨H, H₀, H₁, -, hM⟩ := exists_line hO X x b' (∂Δ[0].ι ▷ Δ[1] ≫ fst _ _ ≫ b') (h0 _ _)
    (h0 _ _) (fst _ _ ≫ x) rfl rfl (h0' _ _)
  refine ⟨SSet.yonedaEquiv (SSet.commaSpace.ofCylinder x ((β_ _ _).hom ≫ H) H₀), ?_, ?_⟩
  · refine S.isEquivalenceEdge_of_proj X.size _ fun s ↦ ?_
    obtain ⟨M, hM⟩ := hM s
    have := S.isQuasicategory (SegalGamma.mk 1)
    have := hM.isEquivalenceEdge_of_target
      ((Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 _)), SSet.stdSimplex.objMk₁ 1)
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (NatTrans.naturality_apply (x ≫ underlyingObjects S O e X.size ≫
          S.diagram.map (SegalGamma.proj X.size.card s)) _ _).symm (SSet.isEquivalenceEdge_σ _))
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ this
    rfl
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv.apply_symm_apply b))
    refine (SSet.commaSpace.atTime_one_cylinder _).symm.trans ?_
    exact (congrArg (SSet.atTime 1 _ ≫ ·) (SSet.commaSpace.cylinder_ofCylinder _ _ _)).trans H₁

/-- A boundary of paths ending at a designated one fills over a simplex of ends. -/
theorem exists_filler_comma (hO : O.card = 0) (X : PartialGrid n) {m : ℕ}
    (a : (∂Δ[m + 1] : SSet.{u}) ⟶
      (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u}))
    (b : (Δ[m + 1] : SSet.{u}) ⟶ (cellObjects S O e).obj X)
    (hab : a ≫ SSet.commaSpace.finish _ = ∂Δ[m + 1].ι ≫ b)
    (ha : IsDesignated X (a.app _ (SSet.boundaryVertexLast m))) :
    ∃ σ : (Δ[m + 1] : SSet.{u}) ⟶ (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u}),
      ∂Δ[m + 1].ι ≫ σ = a ∧ σ ≫ SSet.commaSpace.finish _ = b := by
  let φ := (insertUnits S O e).app X
  let π := toOccupied S O e X
  let k : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (cellObjects S O e).obj X :=
    (β_ _ _).hom ≫ SSet.commaSpace.cylinder a
  have k₀ : SSet.ι₀ ≫ k = (a ≫ SSet.commaSpace.start φ) ≫ φ :=
    SSet.commaSpace.atTime_zero_cylinder a
  have k₁ : SSet.ι₁ ≫ k = ∂Δ[m + 1].ι ≫ b :=
    (SSet.commaSpace.atTime_one_cylinder a).trans hab
  have := S.isQuasicategory X.size
  have : SSet.Quasicategory ((occupiedObjects S O e).obj X) :=
    SSet.coconeSpace_o.quasicategory ((S.pointing O e).app X.size)
  have : SSet.Quasicategory (S.diagram.obj ((occupied n).obj X)) := S.isQuasicategory X.size
  obtain ⟨L, L₁, hL⟩ := SSet.exists_extension_prism (k ≫ π) (b ≫ π)
    (by rw [← Category.assoc, k₁, Category.assoc]) fun v hv ↦ by
      obtain rfl : v = SSet.boundaryVertexLast m :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ by
          obtain rfl := Subsingleton.elim (α := Fin 1) i 0
          exact hv)
      refine SSet.coconeSpace_o.isEquivalenceEdge_of_apex _ ?_
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ ha
      rw [track_app]
      rfl
  let x := SSet.ι₀ ≫ L
  have hx : ∂Δ[m + 1].ι ≫ x = a ≫ SSet.commaSpace.start φ :=
    calc ∂Δ[m + 1].ι ≫ SSet.ι₀ ≫ L = SSet.ι₀ ≫ ∂Δ[m + 1].ι ▷ Δ[1] ≫ L := rfl
      _ = SSet.ι₀ ≫ k ≫ π := by rw [hL]
      _ = a ≫ SSet.commaSpace.start φ := by
        rw [← Category.assoc, k₀, Category.assoc, insertUnits_toOccupied, Category.comp_id]
  obtain ⟨H, H₀, H₁, Hk, -⟩ := exists_line hO X x b k
    (k₀.trans ((congrArg (· ≫ φ) hx.symm).trans (Category.assoc _ _ _))) k₁ L rfl L₁ hL
  let σ := SSet.commaSpace.ofCylinder (f := φ) x ((β_ _ _).hom ≫ H) H₀
  have hσ : SSet.commaSpace.cylinder σ = (β_ _ _).hom ≫ H :=
    SSet.commaSpace.cylinder_ofCylinder _ _ _
  refine ⟨σ, SSet.commaSpace.hom_ext ?_ ?_, ?_⟩
  · exact hx
  · show MonoidalClosed.uncurry (∂Δ[m + 1].ι ≫ σ ≫ SSet.commaSpace.path φ) = _
    rw [MonoidalClosed.uncurry_natural_left]
    show _ ◁ ∂Δ[m + 1].ι ≫ SSet.commaSpace.cylinder σ = _
    rw [hσ, ← Category.assoc,
      BraidedCategory.braiding_naturality_right, Category.assoc, Hk,
      SymmetricCategory.symmetry_assoc]
  · rw [← SSet.commaSpace.atTime_one_cylinder, hσ]
    exact H₁

end Canon.PartialGrid
