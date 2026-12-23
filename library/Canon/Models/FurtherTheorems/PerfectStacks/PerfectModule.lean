import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectPullback
import Canon.FurtherTheorems.PerfectStacks.PerfectTransform
import Canon.Models.FurtherTheory.SimplicialModules.Pushforward
import Canon.Models.FurtherTheorems.PerfectStacks.FiniteColimits

/-!
# Perfect complexes as a module over those on a base

The perfect complexes on a prestack are included in the quasi-coherent sheaves by a monoidal
functor, and together with the action of the perfect complexes on a base by a map of modules.  The
map exists, is unique and is full: an object of the module of sheaves comes from perfect complexes
if its acting sheaves and its marked sheaf are perfect.  On the underlying infinity-categories it
is right exact.

## Main results

* `FurtherTheorems.PerfectStacks.isMonoidalFunctor_perfInclusion`
* `FurtherTheorems.PerfectStacks.exists_isModuleInclusion`,
  `FurtherTheorems.PerfectStacks.isModuleInclusion_unique`
* `FurtherTheorems.PerfectStacks.exists_lift_of_isModuleInclusion`
* `FurtherTheorems.PerfectStacks.isRightExact_underlyingInclusion`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y : Prestack k}

section Inclusion

/-- The inclusion of families of perfect complexes, on sheaves. -/
theorem perfInclusion_fst (Y : Prestack k) :
    perfInclusion Y ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (perfTensor Y).ι :=
  pullback.lift_fst _ _ _

instance (Y : Prestack k) : Mono (perfInclusion Y) := ⟨fun a b h =>
  perf_hom_ext (by
    have := congrArg (· ≫ pullback.fst _ _) h
    simpa only [Category.assoc, perfInclusion_fst] using this) (by
    have := congrArg (· ≫ associativeMonoidal (qcProj Y)) h
    simpa only [Category.assoc, perfInclusion_proj] using this)⟩

/-- The perfect complexes form a monoidal infinity-category over `N(Δᵒᵖ)`. -/
theorem isDeltaMonoidal_perf (Y : Prestack k) :
    IsDeltaMonoidal 1 (associativeMonoidal (perfProj Y)) :=
  have := isSymmetricMonoidal_perfProj Y
  isDeltaMonoidal_associativeMonoidal (perfProj Y)

/-- An edge of families of perfect complexes is coCartesian exactly if it is so among sheaves. -/
theorem isCoCartesianEdge_perfInclusion_iff (e : (associativeMonoidalTotal (perfProj Y)) _⦋1⦌) :
    IsCoCartesianEdge (associativeMonoidal (qcProj Y)) ((perfInclusion Y).app _ e) ↔
      IsCoCartesianEdge (associativeMonoidal (perfProj Y)) e := by
  have hq := (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration
  have h := congrArg (fun φ : associativeMonoidalTotal (perfProj Y) ⟶ (QCTensor Y : SSet.{u + 1}) =>
    IsCoCartesianEdge (qcProj Y) (φ.app _ e)) (perfInclusion_fst Y)
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (IsPullback.of_hasPullback (qcProj Y) (NDelta.cut 1)) ((perfInclusion Y).app _ e)).symm.trans
      ((iff_of_eq h).trans (Iff.trans ⟨isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _,
        (isSymMonFunctor_perfTensor_ι Y).2 _⟩ (Straightening.isCoCartesianEdge_app_iff_of_isPullback
          (isSymmetricMonoidal_perfProj Y).isCoCartesianFibration
          (IsPullback.of_hasPullback (perfProj Y) (NDelta.cut 1)) e)))

/-- The inclusion of the perfect complexes is monoidal. -/
theorem isMonoidalFunctor_perfInclusion (Y : Prestack k) :
    IsMonoidalFunctor (associativeMonoidal (perfProj Y)) (associativeMonoidal (qcProj Y))
      (perfInclusion Y) :=
  ⟨perfInclusion_proj Y, fun e he => (isCoCartesianEdge_perfInclusion_iff e).2 he⟩

/-- Pullback of perfect complexes is that of quasi-coherent sheaves. -/
theorem perfMonoidalPullback_inclusion (f : X ⟶ Y) :
    perfMonoidalPullback f ≫ perfInclusion X = perfInclusion Y ≫ qcMonoidalPullback f := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, perfInclusion_fst, perfMonoidalPullback_fst,
      qcMonoidalPullback, pullback.lift_fst, reassoc_of% perfInclusion_fst Y]
  · exact (Category.assoc _ _ _).trans ((congrArg (perfMonoidalPullback f ≫ ·)
      (perfInclusion_proj X)).trans ((perfMonoidalPullback_proj f).trans ((perfInclusion_proj
        Y).symm.trans ((congrArg (perfInclusion Y ≫ ·) (qcMonoidalPullback_proj f).symm).trans
          (Category.assoc _ _ _).symm))))

/-- A family of sheaves lies over the finite set of its entries. -/
theorem qcProj_fst_app {Δ : SimplexCategoryᵒᵖ} (x : (associativeMonoidalTotal (qcProj Y)).obj Δ) :
    (qcProj Y).app Δ ((pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ x) =
      (NDelta.cut 1).app _ ((associativeMonoidal (qcProj Y)).app _ x) :=
  congrArg (fun φ : associativeMonoidalTotal (qcProj Y) ⟶ NFin.{u + 1} => φ.app Δ x)
    pullback.condition

/-- A simplex of sheaves comes from perfect complexes exactly when its family lies in `Perf(Y)`. -/
theorem exists_perfInclusion_iff {Δ : SimplexCategoryᵒᵖ}
    {x : (associativeMonoidalTotal (qcProj Y)).obj Δ} :
    (∃ a, (perfInclusion Y).app _ a = x) ↔
      (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ x ∈ (perfTensor Y).obj Δ := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app Δ a) (perfInclusion_fst Y))
      ((pullback.fst (perfProj Y) (NDelta.cut.{u + 1} 1)).app _ a).2
  · intro h
    obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (perfProj Y)
      (NDelta.cut.{u + 1} 1)) ⟨_, h⟩ ((associativeMonoidal (qcProj Y)).app _ x) (qcProj_fst_app x)
    refine ⟨a, app_ext_of_isPullback (IsPullback.of_hasPullback (qcProj Y)
      (NDelta.cut.{u + 1} 1)) ?_ ?_⟩
    · exact (congrArg (fun φ => φ.app Δ a) (perfInclusion_fst Y)).trans (congrArg Subtype.val ha₁)
    · exact (congrArg (fun φ => φ.app Δ a) (perfInclusion_proj Y)).trans ha₂

/-- A map to the sheaves is one to the perfect complexes if it is so on vertices. -/
theorem exists_lift_perfInclusion {T : SSet.{u + 1}} (g : T ⟶ associativeMonoidalTotal (qcProj Y))
    (h : ∀ t : T _⦋0⦌, ∃ a, (perfInclusion Y).app _ a = g.app _ t) :
    ∃ g', g' ≫ perfInclusion Y = g := by
  have hr : Subcomplex.range (g ≫ pullback.fst _ _) ≤ perfTensor Y :=
    range_le_fullSubcomplex _ fun t =>
      (vertex_mem_fullSubcomplex_iff _).1 (exists_perfInclusion_iff.1 (h t))
  refine ⟨pullback.lift (Subcomplex.lift (g ≫ pullback.fst _ _) hr) (g ≫ pullback.snd _ _) ?_,
    pullback.hom_ext ?_ ?_⟩
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, perfInclusion_fst, pullback.lift_fst_assoc, Subcomplex.lift_ι]
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (perfInclusion_proj Y)).trans
      (pullback.lift_snd _ _ _))

/-- A family of sheaves is one of perfect complexes if its members are. -/
theorem exists_perfInclusion_of_members {n : ℕ} {x : (associativeMonoidalTotal (qcProj Y)) _⦋0⦌}
    (hx : (associativeMonoidal (qcProj Y)).app _ x = NDelta.pt fun _ => ⦋n⦌)
    (h : ∀ i : Fin n, ∃ (y : (associativeMonoidalTotal (perfProj Y)) _⦋0⦌)
      (e : SSet.Edge x ((perfInclusion Y).app _ y)),
        (associativeMonoidal (qcProj Y)).app _ e.edge =
          (NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) fun _ => i).edge ∧
        IsCoCartesianEdge (associativeMonoidal (qcProj Y)) e.edge) :
    ∃ a, (perfInclusion Y).app _ a = x := by
  have hq := (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration
  refine exists_perfInclusion_iff.2 ((vertex_mem_fullSubcomplex_iff _).2 fun m hm i => ?_)
  obtain rfl : DeltaN.numCells (fun _ : Fin 1 => ⦋n⦌) = m := NFin.pt_injective
    ((NDelta.cut_pt _).symm.trans ((congrArg _ hx).symm.trans ((qcProj_fst_app x).symm.trans hm)))
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋n⦌)).surjective i
  obtain ⟨y, e, he, hec⟩ := h (c 0)
  let f := e.map (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1))
  have hf : (qcProj Y).app _ f.edge = (NFin.rho _ (DeltaN.cellEquiv _ c)).edge :=
    (qcProj_fst_app e.edge).trans ((congrArg _ he).trans (by
      rw [← NDelta.cut_cellEdge_edge]
      refine congrArg (fun c => (NDelta.cut 1).app _ (NDelta.cellEdge _ c).edge) ?_
      funext j
      rw [Subsingleton.elim j 0]))
  let z : (QC Y : SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 <| by
    have := (congrArg (NFin.{u + 1}.δ 0) hf).trans (NFin.rho _ (DeltaN.cellEquiv _ c)).tgt_eq
    rw [← δ_naturality_apply, f.tgt_eq] at this
    exact this⟩
  refine ⟨z, mem_perfTensor_iff.1 (exists_perfInclusion_iff.1 ⟨y, rfl⟩), f, hf, ?_⟩
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
      (IsPullback.of_hasPullback (qcProj Y) (NDelta.cut 1)) _).2 hec

end Inclusion

section Module

variable {f : X ⟶ Y}

/-- The sheaves on `X` as a module over those on `Y`. -/
noncomputable abbrev qcModule (f : X ⟶ Y) : SSet.{u + 1} :=
  leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- The acting sheaves on `Y` of an object of the module. -/
noncomputable abbrev qcActing (f : X ⟶ Y) :
    qcModule f ⟶ associativeMonoidalTotal (qcProj Y) :=
  leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- The edge of families of sheaves on `X` that an object of the module consists of. -/
noncomputable abbrev qcArrow (f : X ⟶ Y) :
    qcModule f ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (associativeMonoidalTotal (qcProj X)) :=
  leftModuleOfFunctor.arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- The family of sheaves on `X`, the marked one last, of an object of the module. -/
noncomputable abbrev qcSource (f : X ⟶ Y) :
    qcModule f ⟶ associativeMonoidalTotal (qcProj X) :=
  leftModuleOfFunctor.source (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- Perfect complexes on `X`, with the action of those on `Y`, are included in sheaves. -/
theorem exists_isModuleInclusion (f : X ⟶ Y) : ∃ S, IsModuleInclusion f S :=
  FurtherTheory.exists_moduleMap (isMonoidalFunctor_perfInclusion X)
    (perfMonoidalPullback_inclusion f)

/-- The inclusion of modules is unique. -/
theorem isModuleInclusion_unique {S S'} (h : IsModuleInclusion f S) (h' : IsModuleInclusion f S') :
    S = S' :=
  FurtherTheory.moduleMap_ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- The value of a map into the edges at an end. -/
theorem uncurry_app_end {K Z : SSet.{u}} (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj Z) (t : K _⦋0⦌)
    (i : Fin 2) : (MonoidalClosed.uncurry f).app _ (stdSimplex.obj₀Equiv.symm i, t) =
      (arrowEnd Z i).app _ (f.app _ t) := by
  rw [MonoidalClosed.uncurry_eq]
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app Z).app (op ⦋0⦌))
    (a₁ := (stdSimplex.obj₀Equiv.symm i, f.app _ t))
    (a₂ := ((SSet.const (stdSimplex.obj₀Equiv.symm i) :
      (ihom (Δ[1] : SSet.{u})).obj Z ⟶ Δ[1]).app _ (f.app _ t), f.app _ t)) (Prod.ext ?_ rfl)
  exact (InfinityCat.const_app_vertex _ _).symm

/-- The target of the edge of an object is the pullback of the acting sheaves. -/
theorem qcArrow_target (f : X ⟶ Y) :
    qcArrow f ≫ arrowEnd _ 1 = qcActing f ≫ qcMonoidalPullback f :=
  (Category.assoc _ _ _).trans pullback.condition.symm

variable {S : perfModule f ⟶ qcModule f}

/-- The inclusion of modules is a monomorphism. -/
theorem mono_of_isModuleInclusion (hS : IsModuleInclusion f S) : Mono S := ⟨fun a b h => by
  refine FurtherTheory.moduleMap_ext ((cancel_mono (perfInclusion Y)).1 ?_)
    ((cancel_mono ((ihom (Δ[1] : SSet.{u + 1})).map (perfInclusion X))).1 ?_)
  · rw [Category.assoc, Category.assoc, ← hS.1, reassoc_of% h]
  · rw [Category.assoc, Category.assoc, ← hS.2, reassoc_of% h]⟩

/-- **The inclusion of modules is full**: a family of objects comes from perfect complexes if the
acting sheaves and the marked families of sheaves at its vertices do. -/
theorem exists_lift_of_isModuleInclusion (hS : IsModuleInclusion f S) {T : SSet.{u + 1}}
    (φ : T ⟶ qcModule f)
    (h : ∀ t : T _⦋0⦌,
      (∃ a, (perfInclusion Y).app _ a = (qcActing f).app _ (φ.app _ t)) ∧
      ∃ b, (perfInclusion X).app _ b = (qcSource f).app _ (φ.app _ t)) :
    ∃ ψ, ψ ≫ S = φ := by
  obtain ⟨α, hα⟩ := exists_lift_perfInclusion (φ ≫ qcActing f) fun t => (h t).1
  have ht : φ ≫ qcArrow f ≫ arrowEnd _ 1 =
      (α ≫ perfMonoidalPullback f) ≫ perfInclusion X := by
    rw [Category.assoc, perfMonoidalPullback_inclusion, reassoc_of% hα, qcArrow_target]
  obtain ⟨β, hβ⟩ := exists_lift_perfInclusion (MonoidalClosed.uncurry (φ ≫ qcArrow f))
    fun z => by
      obtain ⟨v, t⟩ := z
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      obtain ⟨b, hb⟩ : ∃ b, (perfInclusion X).app _ b = (arrowEnd _ i).app _
          ((φ ≫ qcArrow f).app _ t) := by
        match i with
        | 0 => exact (h t).2
        | 1 => exact ⟨_, (congrArg (fun ψ => ψ.app (op ⦋0⦌) t) ht).symm⟩
      exact ⟨b, hb.trans (uncurry_app_end (φ ≫ qcArrow f) t i).symm⟩
  let K := MonoidalClosed.curry β
  have hK : K ≫ (ihom (Δ[1] : SSet.{u + 1})).map (perfInclusion X) = φ ≫ qcArrow f := by
    rw [← MonoidalClosed.curry_natural_right, hβ, MonoidalClosed.curry_uncurry]
  have h₁ : K ≫ (ihom (Δ[1] : SSet.{u + 1})).map (associativeMonoidal (perfProj X)) =
      (K ≫ arrowEnd _ 1 ≫ associativeMonoidal (perfProj X)) ≫ NDelta.markedArrow := by
    rw [← perfInclusion_proj, Functor.map_comp, reassoc_of% hK,
      ← reassoc_of% (map_arrowEnd (perfInclusion X) 1), reassoc_of% hK]
    simp only [qcArrow, leftModuleOfFunctor.arrow, Category.assoc]
    rw [selfTensored.ι_map]
    rfl
  have h₂ : ∀ t, IsCoCartesianEdge (associativeMonoidal (perfProj X)) (ihomEdge (K.app _ t)) := by
    intro t
    rw [← isCoCartesianEdge_perfInclusion_iff, ← ihomEdge_map_app]
    exact (congrArg (fun ψ => ψ.app (op ⦋0⦌) t) hK) ▸ selfTensored.isCoCartesianEdge_vertex
      ((φ ≫ pullback.snd _ (selfTensored.toOperad _)).app _ t)
  refine ⟨pullback.lift α (Subcomplex.lift K (selfTensored.range_le K h₁ h₂)) ?_,
    FurtherTheory.moduleMap_ext ?_ ?_⟩
  · rw [← cancel_mono (perfInclusion X), Category.assoc, perfMonoidalPullback_inclusion,
      reassoc_of% hα]
    change φ ≫ pullback.fst _ _ ≫ _ = (Subcomplex.lift K _ ≫ (selfTensored _).ι ≫ arrowEnd _ 1) ≫ _
    rw [Subcomplex.lift_ι_assoc, Category.assoc, ← map_arrowEnd, reassoc_of% hK, qcArrow_target]
    rfl
  · rw [Category.assoc, hS.1]
    exact (pullback.lift_fst_assoc _ _ _ _).trans hα
  · rw [Category.assoc, hS.2]
    refine Eq.trans ?_ hK
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)

/-- The family of an object of the module is one of perfect complexes if the acting sheaves and the
marked sheaf are perfect; here a coCartesian edge forgets the acting sheaves. -/
theorem exists_perfInclusion_source {N : ℕ} {x y : (qcModule f) _⦋0⦌}
    (ha : ∃ a, (perfInclusion Y).app _ a = (qcActing f).app _ x) (e : SSet.Edge x y)
    (he : (qcActing f ≫ associativeMonoidal (qcProj Y)).app _ e.edge =
      (NDelta.lastVertexEdge N).edge)
    (hec : IsCoCartesianEdge (qcActing f ≫ associativeMonoidal (qcProj Y)) e.edge)
    (hy : ∃ b, (perfInclusion X).app _ b = (qcSource f).app _ y) :
    ∃ b, (perfInclusion X).app _ b = (qcSource f).app _ x := by
  have hs : ∀ {Δ} z, (associativeMonoidal (qcProj X)).app Δ ((qcSource f).app _ z) =
      NDelta.addMarked.app _ ((qcActing f ≫ associativeMonoidal (qcProj Y)).app _ z) :=
    fun {Δ} z => congrArg (fun φ => φ.app Δ z)
      (FurtherTheory.ModuleAlong.source_comp (qcMonoidalPullback_proj f))
  have hx : (qcActing f ≫ associativeMonoidal (qcProj Y)).app _ x =
      NDelta.pt fun _ => ⦋N⦌ := by
    rw [← (NDelta.lastVertexEdge N).src_eq, ← he, ← δ_naturality_apply, e.src_eq]
  have hp := (isDeltaMonoidal_associativeMonoidal (qcProj Y)
    (hq := (qcMonoidal _).isSymmetricMonoidal)).isCoCartesianFibration
  have hX := (isDeltaMonoidal_associativeMonoidal (qcProj X)
    (hq := (qcMonoidal _).isSymmetricMonoidal)).isCoCartesianFibration
  refine exists_perfInclusion_of_members (n := N + 1) ((hs x).trans ((congrArg _ hx).trans
    (FoundationalLemmas.SelfTensoredFibres.addMarked_pt N))) fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨b, hb⟩ := hy
    refine ⟨b, (e.map (qcSource f)).ofEq rfl hb.symm, ?_, ?_⟩
    · refine (hs e.edge).trans ((congrArg _ he).trans ?_)
      refine FurtherTheory.ModuleAlong.addMarked_edge (g' := SimplexCategory.mkOfSucc (Fin.last N))
        fun i => ?_
      fin_cases i <;> rfl
    · exact (((isMonoidalFunctor_qcMonoidalPullback
        (isCoCartesianFamily_simplicialModuleFamilyProj k) f).isCoCartesianEdge_module_iff
          hp hX _).1 hec).2
  | cast j =>
    obtain ⟨a, ha⟩ := ha
    let v := (qcArrow f).app _ x
    have hβ : (perfInclusion X).app _ ((perfMonoidalPullback f).app _ a) =
        (arrowEnd _ 1).app _ v :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) a) (perfMonoidalPullback_inclusion f)).trans
        ((congrArg ((qcMonoidalPullback f).app _) ha).trans
          (congrArg (fun φ => φ.app (op ⦋0⦌) x) (qcArrow_target f)).symm)
    let e₁ : SSet.Edge ((qcSource f).app _ x)
        ((perfInclusion X).app _ ((perfMonoidalPullback f).app _ a)) :=
      SSet.Edge.mk (ihomEdge v) (ihomEdge_δ_one_eq v) ((ihomEdge_δ_zero_eq v).trans hβ.symm)
    have hb : (associativeMonoidal (perfProj X)).app _
        ((perfMonoidalPullback f).app _ a) = NDelta.pt fun _ => ⦋N⦌ :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) a) (perfMonoidalPullback_proj f)).trans
        ((congrArg (fun φ => φ.app (op ⦋0⦌) a) (perfInclusion_proj Y)).symm.trans
          ((congrArg _ ha).trans hx))
    obtain ⟨l, hl₁, hl, hlc⟩ := (isDeltaMonoidal_perf X).isCoCartesianFibration.2 _
      (NDelta.cellEdge (fun _ : Fin 1 => ⦋N⦌) fun _ => j).edge (SSet.Edge.src_eq _ |>.trans hb.symm)
    let g := (SSet.Edge.mk l hl₁ rfl).map (perfInclusion X)
    have : Quasicategory (NDelta.{u + 1} 1) := inferInstanceAs (Quasicategory (nerve _))
    have := hX.1
    have : Quasicategory (associativeMonoidalTotal (qcProj X)) :=
      SSet.quasicategory_of_innerFibration (associativeMonoidal (qcProj X))
    obtain ⟨d, ⟨s⟩⟩ := exists_compStruct e₁ g
    refine ⟨_, d, ?_, ?_⟩
    · have h₂ : (associativeMonoidal (qcProj X)).app _ e₁.edge =
          ComposableArrows.mk₁ (DeltaN.skipMarked.{u + 1}.app (DeltaN.of fun _ => ⦋N⦌)).op := by
        refine (ihomEdge_map_app _ _).symm.trans ((congrArg ihomEdge ?_).trans
          (ihomEdge_markedArrow (op (DeltaN.of fun _ => ⦋N⦌))))
        refine (congrArg (fun φ => φ.app (op ⦋0⦌)
          ((pullback.snd _ (selfTensored.toOperad _)).app _ x)) selfTensored.ι_map).trans
            (congrArg (NDelta.markedArrow.app _) ?_)
        exact (congrArg (fun φ : qcModule f ⟶ _ => (associativeMonoidal (qcProj X)).app (op ⦋0⦌)
          (φ.app (op ⦋0⦌) x)) pullback.condition).symm.trans ((congrArg (fun φ => φ.app (op ⦋0⦌)
            ((qcActing f).app _ x)) (qcMonoidalPullback_proj f)).trans hx)
      have h₀ : (associativeMonoidal (qcProj X)).app _ g.edge =
          ComposableArrows.mk₁ (DeltaN.cellHom.{u + 1} (fun _ : Fin 1 => ⦋N⦌) fun _ => j).op :=
        (congrArg (fun φ => φ.app (op ⦋1⦌) l) (perfInclusion_proj X)).trans hl
      have : (NDelta.{u + 1} 1).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
      have key : (associativeMonoidal (qcProj X)).app _ s.simplex = ComposableArrows.mk₂
          (DeltaN.skipMarked.{u + 1}.app (DeltaN.of fun _ => ⦋N⦌)).op
          (DeltaN.cellHom.{u + 1} (fun _ : Fin 1 => ⦋N⦌) fun _ => j).op :=
        eq_of_δ_two_of_δ_zero ((δ_naturality_apply _ 2 _).symm.trans
          ((congrArg _ s.d₂).trans (h₂.trans (nerve.δ₂_mk₂_eq _ _).symm)))
          ((δ_naturality_apply _ 0 _).symm.trans
            ((congrArg _ s.d₀).trans (h₀.trans (nerve.δ₀_mk₂_eq _ _).symm)))
      refine (congrArg _ s.d₁).symm.trans ((δ_naturality_apply _ 1 _).trans
        ((congrArg _ key).trans ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
          (congrArg Quiver.Hom.op (funext fun _ => ?_))))))
      ext i : 3
      change (Fin.last (N + 1)).succAbove ((SimplexCategory.mkOfSucc j).toOrderHom i) =
        (SimplexCategory.mkOfSucc j.castSucc).toOrderHom i
      rw [Fin.succAbove_last]
      fin_cases i <;> rfl
    · refine s.d₁ ▸ IsCoCartesianEdge.long_of_triangle hX.1 s.simplex (s.d₂ ▸ ?_) (s.d₀ ▸ ?_)
      · exact selfTensored.isCoCartesianEdge_vertex
          ((pullback.snd _ (selfTensored.toOperad _)).app _ x)
      · exact (isCoCartesianEdge_perfInclusion_iff l).2 hlc

end Module

section Underlying

/-- The underlying infinity-category of the sheaves on `X` as a module over those on `Y`. -/
noncomputable abbrev qcUnderlying (f : X ⟶ Y) : SSet.{u + 1} :=
  tensoredUnderlying (associativeMonoidal (qcProj Y)) (qcActing f)

/-- The marked sheaf of an object without acting sheaves. -/
noncomputable abbrev qcSheaf (f : X ⟶ Y) : qcUnderlying f ⟶ (QC X : SSet.{u + 1}) :=
  FurtherTheory.ModuleAlong.fibreSource (qcMonoidalPullback_proj f) 0 ≫
    associativeUnderlying (qcProj X)

/-- Objects without acting sheaves are sheaves on `X`. -/
theorem isEquivalence_qcSheaf (f : X ⟶ Y) : InfinityCat.IsEquivalence (qcSheaf f) :=
  (FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero
    (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc _)
    (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc X) (qcMonoidalPullback_proj _)).comp
      (FurtherTheory.SimplicialModules.isEquivalence_associativeUnderlying_qc X)

/-- The marked sheaf is perfect exactly when the family of the object is one of perfect
complexes. -/
theorem isDualisable_qcSheaf_iff {f : X ⟶ Y} {a : (qcUnderlying f) _⦋0⦌} :
    IsDualisable (qcProj X) ((qcSheaf f).app _ a) ↔
      ∃ b, (perfInclusion X).app _ b = (qcSource f).app _ a.1 :=
  mem_perfTensor_iff.symm.trans exists_perfInclusion_iff.symm

/-- The acting perfect complexes on `Y` of an object of the module. -/
noncomputable abbrev perfActing (f : X ⟶ Y) :
    perfModule f ⟶ associativeMonoidalTotal (perfProj Y) :=
  leftModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X))
    (perfMonoidalPullback f)

/-- The underlying infinity-category of the perfect complexes on `X` as a module over those on
`Y`. -/
noncomputable abbrev perfUnderlying (f : X ⟶ Y) : SSet.{u + 1} :=
  tensoredUnderlying (associativeMonoidal (perfProj Y)) (perfActing f)

variable {f : X ⟶ Y} {S : perfModule f ⟶ qcModule f}

/-- The inclusion of modules lies over `N(Δᵒᵖ)`. -/
theorem isModuleInclusion_proj (hS : IsModuleInclusion f S) :
    S ≫ qcActing f ≫ associativeMonoidal (qcProj Y) =
      perfActing f ≫ associativeMonoidal (perfProj Y) := by
  rw [reassoc_of% hS.1, perfInclusion_proj]

/-- The inclusion of modules keeps the family of an object. -/
theorem isModuleInclusion_source (hS : IsModuleInclusion f S) :
    S ≫ qcSource f = leftModuleOfFunctor.source _ _ ≫ perfInclusion X := by
  have h := congrArg (· ≫ arrowEnd _ 0) hS.2
  simp only [Category.assoc, map_arrowEnd] at h
  exact h

/-- The inclusion of perfect complexes in sheaves on underlying infinity-categories. -/
noncomputable abbrev underlyingInclusion (hS : IsModuleInclusion f S) :
    perfUnderlying f ⟶ qcUnderlying f :=
  fibreMap S (isModuleInclusion_proj hS) _

/-- It is the restriction of the inclusion of modules. -/
theorem underlyingInclusion_ι (hS : IsModuleInclusion f S) :
    underlyingInclusion hS ≫
        (tensoredUnderlying (associativeMonoidal (qcProj Y)) (qcActing f)).ι =
      (tensoredUnderlying (associativeMonoidal (perfProj Y)) (perfActing f)).ι ≫ S :=
  Subcomplex.lift_ι _ _

/-- The inclusion of modules is full on underlying infinity-categories. -/
theorem isFullInclusion_underlyingInclusion (hS : IsModuleInclusion f S) :
    IsFullInclusion (underlyingInclusion hS) := by
  have hm := mono_of_isModuleInclusion hS
  have hι := underlyingInclusion_ι hS
  refine ⟨⟨fun a b h => ?_⟩, fun {T} f hf => ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono S, Category.assoc, Category.assoc, ← hι,
      reassoc_of% h]
  · obtain ⟨ψ, hψ⟩ := exists_lift_of_isModuleInclusion hS (f ≫ Subcomplex.ι _) fun t => by
      obtain ⟨m, hm⟩ := hf t
      have hm' : S.app _ m.1 = (f ≫ Subcomplex.ι _).app _ t := congrArg Subtype.val hm
      rw [← hm']
      exact ⟨⟨_, (congrArg (fun φ => φ.app (op ⦋0⦌) m.1) hS.1).symm⟩,
        _, (congrArg (fun φ => φ.app (op ⦋0⦌) m.1) (isModuleInclusion_source hS)).symm⟩
    refine ⟨Subcomplex.lift ψ (range_le_fibre _ _ _ ?_), ?_⟩
    · rw [← isModuleInclusion_proj hS, reassoc_of% hψ, fibre_ι_comp, comp_const]
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hι, Subcomplex.lift_ι_assoc, hψ]

/-- An object is one of perfect complexes exactly when its marked sheaf is perfect. -/
theorem exists_underlyingInclusion_iff (hS : IsModuleInclusion f S) {a : (qcUnderlying f) _⦋0⦌} :
    (∃ m, (underlyingInclusion hS).app _ m = a) ↔
      IsDualisable (qcProj X) ((qcSheaf f).app _ a) := by
  rw [isDualisable_qcSheaf_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, (congrArg (fun φ => φ.app (op ⦋0⦌) m.1) (isModuleInclusion_source hS)).symm⟩
  · intro hb
    have ha := exists_perfInclusion_of_members (n := 0) (x := (qcActing f).app _ a.1)
      ((vertex_mem_fibre_iff _ _ _).1 a.2) fun i => i.elim0
    obtain ⟨ψ, hψ⟩ := exists_lift_of_isModuleInclusion hS (SSet.const (X := Δ[0]) a.1) fun t => by
      rw [InfinityCat.const_app_vertex]
      exact ⟨ha, hb⟩
    have h : S.app _ (ψ.app _ (stdSimplex.obj₀Equiv.symm 0)) = a.1 :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hψ).trans
        (InfinityCat.const_app_vertex _ _)
    refine ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, Subtype.ext h⟩
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (ψ.app _ (stdSimplex.obj₀Equiv.symm 0)))
      (isModuleInclusion_proj hS)).symm.trans ((congrArg _ h).trans
        ((vertex_mem_fibre_iff _ _ _).1 a.2))

/-- **The perfect complexes are closed under finite colimits**: their inclusion is right exact. -/
theorem isRightExact_underlyingInclusion (hS : IsModuleInclusion f S) :
    SSet.IsRightExact (underlyingInclusion hS) := by
  intro K _ p c hc
  have := (isEquivalence_qcSheaf f).1
  have := (isEquivalence_qcSheaf f).2.1
  obtain ⟨d, hd⟩ := ((isEquivalence_qcSheaf f).hasSmallColimits_iff.{u}).2
    (FurtherTheory.SimplicialModules.hasSmallColimits_qc X) K (fun _ => inferInstance)
      (p ≫ underlyingInclusion hS)
  refine mapsToColimit_of_isFullInclusion (isFullInclusion_underlyingInclusion hS) hd ?_ hc
  refine (exists_underlyingInclusion_iff hS).2 (isDualisable_of_isColimitCocone
    ((mapsToColimit_iff_isColimitCocone _ _).1 (((isEquivalence_qcSheaf f).mapsToColimit_iff d).2
      hd)) fun i => ?_)
  have h : ι₀ ≫ coconeCylinder d ≫ qcSheaf f = (p ≫ underlyingInclusion hS) ≫ qcSheaf f := by
    rw [← Category.assoc, ι₀_coconeCylinder]
  rw [h]
  exact (exists_underlyingInclusion_iff hS).1 ⟨p.app _ i, rfl⟩

end Underlying

end FurtherTheorems.PerfectStacks
