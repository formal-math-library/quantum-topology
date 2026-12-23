import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Adjointable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualPart
import Canon.Lemmas.Links2.Proofs.HigherCat.DualCells
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong

/-!
# Cells with adjoints among them lie in the part with duals

In a symmetric monoidal (∞,n)-category of any size let a family of morphisms of all dimensions be
given, each of which is a left and a right adjoint with partner, unit and counit again in the
family.  Then the part with duals contains every cell all of whose nondegenerate faces are in the
family.  For n = 3 it contains a cell with adjointable 2-morphisms as soon as it contains the
objects and the 1-morphisms of the cell.

## Main results

* `Supplements.isDualValue_of_cells`
* `Supplements.isDualValue_of_mem_adjointableCells`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismGeneral.DualPart (levelIndex)
open CobordismLurie.AnyUniverse CobordismLurie.DualizablePart StandardForms.AnySize

noncomputable section

namespace Supplements

/-- In a larger family there are more adjunctions. -/
theorem isAdjointIn_mono {N k : ℕ} {Z : NUpleSimplicialSpace.{w} N}
    {G G' : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))} (h : ∀ k, G k ⊆ G' k) {p q p' q' : Fin 5}
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)} (hc : IsAdjointIn G p q p' q' c) :
    IsAdjointIn G' p q p' q' c := by
  obtain ⟨ω, η, ε, hω, h₀, h₁, h₂, h₃⟩ := hc
  exact ⟨ω, η, ε, hω, h₀, h _ h₁, h _ h₂, h _ h₃⟩

/-- A union of families with adjoints among them is one. -/
theorem hasAdjointsAmong_iUnion {N : ℕ} {Z : NUpleSimplicialSpace.{w} N} {I : Type*}
    {G : I → ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))}
    (h : ∀ s, StandardForms.AnySize.HasAdjointsAmong (G s)) :
    StandardForms.AnySize.HasAdjointsAmong fun k => ⋃ s, G s k := fun k hk hkN c hc => by
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hc
  have hle k : G s k ⊆ ⋃ s, G s k := Set.subset_iUnion (fun s => G s k) s
  exact ⟨isAdjointIn_mono hle (h s k hk hkN c hs).1, isAdjointIn_mono hle (h s k hk hkN c hs).2⟩

/-- Maps commute with passing to the cells of a simplex. -/
theorem mapCells_face {N k : ℕ} {Z Z' : NUpleSimplicialSpace.{w} N} (f : Z ⟶ Z')
    {l : Fin N → SimplexCategory} (θ : (cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌) ⟶ l)
    (c : (Z.obj (op l)) _⦋0⦌) :
    mapCells f k (SSet.π₀.mk ((Z.map θ.op).app (op ⦋0⦌) c)) =
      SSet.π₀.mk ((Z'.map θ.op).app (op ⦋0⦌) ((f.app (op l)).app (op ⦋0⦌) c)) :=
  (SSet.mapπ₀_mk _ _).trans (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) c)) (f.naturality θ.op))

variable {n : ℕ}

/-- **The part with duals contains the cells whose nondegenerate faces have adjoints among given
ones.** -/
theorem isDualValue_of_cells {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (hC : IsSymmetricMonoidalComplete C)
    {G : ∀ k, Set (SSet.π₀ ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌))}
    (hG : StandardForms.AnySize.HasAdjointsAmong G) (K : Fin (n + 1) → SimplexCategory)
    (c : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (hc : ∀ k, 0 < k → k ≤ n + 2 → ∀ (θ : (cellIndexFunctor k (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      levelIndex 1 K) [IsSplitMono θ],
        SSet.π₀.mk (((deloopingSpace C).map θ.op).app (op ⦋0⦌) c) ∈ G k) :
    IsDualValue C ((1 : ℕ), op K) c := by
  let X := Functor.uncurry.obj C
  let i : deloopingSpace C ⟶ barAt.obj X :=
    (deloopingSpaceFunctor (n + 1)).map (Functor.currying.unitIso.app C).hom
  let I := Σ k : {k : ℕ // 0 < k ∧ k ≤ n + 2},
    {θ : (cellIndexFunctor k.1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶ levelIndex 1 K // IsSplitMono θ}
  have small (s : I) := (hG.map i).exists_small hasSupportedLevels_barAt
    ⟨_, @hc s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2, rfl⟩
  choose T hT h₁ using small
  obtain ⟨T₂, hT₂, h₂⟩ := exists_small_subDiagram_mem (X := X) (ι := Unit)
    (fun _ => (((1 : ℕ), op K), op ⦋0⦌)) fun _ => c
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma ((⨆ s, T s) ⊔ T₂)
    ((isSmall_iSup hT).sup hT₂)
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried
    (hret.isSymmetricMonoidalComplete_curried hC)
  choose G' hG' hc' using fun s => h₁ s Y ((le_iSup T s).trans (le_sup_left.trans hTY)) hret
  let y : ((Y.curried.obj (1 : ℕ)).obj (op K)) _⦋0⦌ := ⟨c, hTY _ (by
    rw [Subfunctor.max_obj]
    exact Or.inr (h₂ ()))⟩
  let j : deloopingSpace Y.curried ⟶ deloopingSpace Z ⋙ SSet.uliftFunctor.{w} :=
    (deloopingSpaceFunctor (n + 1)).map e.inv
  let z : ((Z.obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
    (((e.inv.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y).down
  have hH := (hasAdjointsAmong_iUnion hG').map j
  have hz k (hk : 0 < k) (hkn : k ≤ n + 2)
      (θ : (cellIndexFunctor k (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶ levelIndex 1 K) (hθ : IsSplitMono θ) :
      uliftπ₀ (SSet.π₀.mk (((deloopingSpace Z).map θ.op).app (op ⦋0⦌) z)) ∈
        mapCells j k '' ⋃ s, G' s k := by
    refine ⟨SSet.π₀.mk (((deloopingSpace Y.curried).map θ.op).app (op ⦋0⦌) y),
      Set.mem_iUnion.2 ⟨⟨⟨k, hk, hkn⟩, θ, hθ⟩, hc' ⟨⟨k, hk, hkn⟩, θ, hθ⟩ _ ?_⟩, ?_⟩
    · exact (mapCells_face (barAt.map Y.incl) θ y).trans (mapCells_face i θ c).symm
    · exact mapCells_face j θ y
  obtain ⟨D, ι, hD, hd, d, hd'⟩ := exists_dual_of_cells Z hZ _
    (hasAdjointsAmong_iff.1 fun k hk hkn c hc =>
      ⟨(hH k hk hkn _ hc).1.of_ulift, (hH k hk hkn _ hc).2.of_ulift⟩) K z
    fun k hk hkn θ hθ => hz k hk hkn θ hθ
  refine ⟨D, Functor.whiskerRight ι _ ≫ e.hom ≫ Y.curriedIncl, hD, hd, ULift.up d,
    congrArg SSet.π₀.mk ?_⟩
  have h₃ : ((e.hom.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) (ULift.up z) = y :=
    congrArg (fun t => ((t.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y) e.inv_hom_id
  exact (congrArg (fun t => ((((e.hom ≫ Y.curriedIncl).app (1 : ℕ)).app (op K)).app (op ⦋0⦌))
    (ULift.up t)) hd').trans (congrArg ((((Y.curriedIncl).app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) h₃)

/-- All morphisms of a space with adjoints have adjoints among them. -/
theorem hasAdjointsAmong_univ {N : ℕ} {Z : NUpleSimplicialSpace.{w} N}
    (h : ∀ k, 0 < k → k < N → AdmitsAdjointCells (Z.cells k)) :
    StandardForms.AnySize.HasAdjointsAmong (Z := Z) fun _ => Set.univ := by
  intro k hk hkN c _
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨⟨ω, hω, e⟩, ω', hω', e'⟩ := h k hk hkN f
  obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  obtain ⟨η', ε', h'⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω').1 hω'
  exact ⟨⟨ω, η, ε, h, e, trivial, trivial, trivial⟩, ω', η', ε', h', e', trivial, trivial, trivial⟩

/-- The morphisms of the part with duals have adjoints among them. -/
theorem hasAdjointsAmong_dualPart {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (hC : IsSymmetricMonoidalComplete C) :
    StandardForms.AnySize.HasAdjointsAmong (Z := deloopingSpace C) fun k =>
      mapCells ((deloopingSpaceFunctor (n + 1)).map (dualPartIncl C)) k '' Set.univ := by
  obtain ⟨hD, hd⟩ := isSymmetricMonoidalComplete_dualPartGamma (Nat.succ_pos n) hC
  obtain ⟨h₁, h₂⟩ := (Published2.Links.HigherCat.hasDualCells_iff_hasMonoidalDuals hD).2 hd
  refine (hasAdjointsAmong_univ fun k hk hkn => ?_).map _
  obtain _ | _ | k := k
  · exact (lt_irrefl 0 hk).elim
  · exact h₁
  · exact (admitsAdjointCells_cells_deloopingSpace_succ_iff (Nat.succ_pos k) _
      fun m K => (hD.2 m).2.1 K.unop).1 (h₂ _ (Nat.succ_pos k) (Nat.lt_of_succ_lt_succ hkn))

/-- Given 3-morphisms, and all 4-morphisms. -/
def threeMorphisms {Z : NUpleSimplicialSpace.{w} 4} (S : Set (SSet.π₀ (((Z.cells 3) _⦋1⦌) _⦋0⦌)))
    (k : ℕ) : Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) :=
  match k with
  | 3 => S
  | 4 => Set.univ
  | _ => ∅

/-- 3-morphisms of a 4-fold space with adjoints among them, together with all 4-morphisms. -/
theorem hasAdjointsAmong_threeMorphisms {Z : NUpleSimplicialSpace.{w} 4}
    {S : Set (SSet.π₀ (((Z.cells 3) _⦋1⦌) _⦋0⦌))} (hS : HasAdjointsIn (Z.cells 3) S) :
    StandardForms.AnySize.HasAdjointsAmong (threeMorphisms S) := by
  rintro (_ | _ | _ | _ | k) hk hkN c hc
  · exact hc.elim
  · exact hc.elim
  · exact hc.elim
  · obtain ⟨⟨ω, hω, e, h⟩, ω', hω', e', h'⟩ := hS c hc
    obtain ⟨η, ε, hu⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
    obtain ⟨η', ε', hu'⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω').1 hω'
    exact ⟨⟨ω, η, ε, hu, e, h, trivial, trivial⟩, ω', η', ε', hu', e', h', trivial, trivial⟩
  · omega

/-- The 3-morphisms of a cell in the bar construction are its 2-morphisms. -/
theorem exists_joinFirstCellsMap_eq {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    {K : Fin 3 → SimplexCategory} (θ : (cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌) ⟶ levelIndex 1 K)
    [IsSplitMono θ] (c : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ θ' : (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) ⟶ K,
      (((joinFirstCellsMap two_pos (SegalGamma.ofSimplex ⋙ C)).app (op ⦋1⦌)).app (op ⦋0⦌)).app
        (op ⦋0⦌) (((C.obj (1 : ℕ)).map θ'.op).app (op ⦋0⦌) c) =
          ((deloopingSpace C).map θ.op).app (op ⦋0⦌) c := by
  let m := (cellIndexSuccIso 2 3 two_pos).app (⦋1⦌, ⦋0⦌)
  let θ' : (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) ⟶ K := fun j => m.hom j.succ ≫ θ j.succ
  have h₀ : θ 0 = 𝟙 ⦋1⦌ :=
    @SimplexCategory.eq_id_of_mono ⦋1⦌ (θ 0) (inferInstanceAs (Mono ((Pi.eval _ 0).map θ)))
  have e : m.inv ≫ (Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons 3).map θ' = θ := by
    refine funext (Fin.cases ?_ fun j => ?_)
    · exact (Category.id_comp (𝟙 ⦋1⦌)).trans h₀.symm
    · have := congrFun m.inv_hom_id j.succ
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ j.succ) this).trans
        (Category.id_comp _))
  refine ⟨θ', (congrArg (fun t => ((deloopingSpace C).map m.inv.op).app (op ⦋0⦌)
    (t.app (op ⦋0⦌) c)) ((joinFirstLevel (SegalGamma.ofSimplex ⋙ C)).naturality θ'.op)).trans
      ((map_app_map_app (deloopingSpace C) ((Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons 3).map θ')
        m.inv c).trans ?_)⟩
  exact congrArg (fun t : (cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌) ⟶ levelIndex 1 K =>
    ((deloopingSpace C).map t.op).app (op ⦋0⦌) c) e

/-- **A cell of a symmetric monoidal (∞,3)-category lies in the part with duals** when its
2-morphisms are adjointable and the part contains its objects and 1-morphisms. -/
theorem isDualValue_of_mem_adjointableCells {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (hC : IsSymmetricMonoidalComplete C) {K : Fin 3 → SimplexCategory}
    {c : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (hc : SSet.π₀.mk c ∈ adjointableCells (C.obj (1 : ℕ)) (op K))
    (h : ∀ (L : Fin 3 → SimplexCategory) (θ : L ⟶ K), L 1 = ⦋0⦌ →
      IsDualValue C ((1 : ℕ), op L) (((C.obj (1 : ℕ)).map θ.op).app (op ⦋0⦌) c)) :
    IsDualValue C ((1 : ℕ), op K) c := by
  let φ := joinFirstCellsMap (j := 2) two_pos (SegalGamma.ofSimplex ⋙ C)
  let S := SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) '' adjointable ((C.obj (1 : ℕ)).cells 2)
  have hS : HasAdjointsIn ((deloopingSpace C).cells 3) S :=
    (hasAdjointsIn_adjointable ((C.obj (1 : ℕ)).cells 2)).map φ
  refine isDualValue_of_cells hC (hasAdjointsAmong_iUnion (I := Bool) (G := fun b => cond b
    (threeMorphisms S) fun k => mapCells ((deloopingSpaceFunctor 3).map (dualPartIncl C)) k ''
      Set.univ) (Bool.forall_bool.2 ⟨hasAdjointsAmong_dualPart hC,
        hasAdjointsAmong_threeMorphisms hS⟩)) K c fun k hk hkn θ hθ => ?_
  have dual (h₂ : (cellIndexFunctor k 4).obj (⦋1⦌, ⦋0⦌) 2 = ⦋0⦌) :
      SSet.π₀.mk (((deloopingSpace C).map θ.op).app (op ⦋0⦌) c) ∈
        mapCells ((deloopingSpaceFunctor 3).map (dualPartIncl C)) k '' Set.univ := by
    let L (j : Fin 3) : SimplexCategory := (cellIndexFunctor k 4).obj (⦋1⦌, ⦋0⦌) j.succ
    let θ' : L ⟶ K := fun j => θ j.succ
    obtain ⟨p, hp⟩ := mem_range_dualPartIncl_of_isDualValue C ((h L θ' h₂).map
      (d' := (SegalGamma.ofSimplex.obj (op ((cellIndexFunctor k 4).obj (⦋1⦌, ⦋0⦌) 0)), op L))
      (SegalGamma.ofSimplex.map (θ 0).op, 𝟙 (op L)))
    refine ⟨SSet.π₀.mk p, trivial, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (hp.trans ?_))⟩
    exact congrArg (fun t => t.app (op ⦋0⦌) c) ((congrArg ((C.obj (1 : ℕ)).map θ'.op ≫ ·)
      ((congrArg (_ ≫ ·) ((C.obj _).map_id (op L))).trans (Category.comp_id _))).trans
        ((C.map (SegalGamma.ofSimplex.map (θ 0).op)).naturality θ'.op))
  obtain _ | _ | _ | _ | _ | k := k
  · exact (lt_irrefl 0 hk).elim
  · exact Set.mem_iUnion.2 ⟨false, dual rfl⟩
  · exact Set.mem_iUnion.2 ⟨false, dual rfl⟩
  · obtain ⟨θ', hθ'⟩ := exists_joinFirstCellsMap_eq θ c
    exact Set.mem_iUnion.2 ⟨true, _, hc θ'.op, (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hθ'))⟩
  · exact Set.mem_iUnion.2 ⟨true, trivial⟩
  · omega

end Supplements

end
