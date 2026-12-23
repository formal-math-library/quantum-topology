import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ExactMorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleAlgebras

/-!
# The map from the algebra with trivial ends is exact

Let `N` be an algebra of the shape `([1], [1])` whose two ends are identities. The map to `N` from
the algebra with trivial ends and the same middle part is exact.

## Main results

* `Supplements.exists_isExactMorphism`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping
open LocalizationExistence (isInvertibleEdge_app)

noncomputable section

namespace Supplements

/-- Maps of simplicial infinity-categories commute with the operators. -/
theorem app_map_comm {Φ Ψ : SimplicialObject SSet.{u}} (F : Φ ⟶ Ψ) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) {d : SimplexCategoryᵒᵖ} (x : (Φ.obj a).obj d) :
    (F.app b).app d ((Φ.map f).app d x) = (Ψ.map f).app d ((F.app a).app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality f) d) x

section Abstract

variable {Ψ Ψ₁ Θ : SimplicialObject SSet.{u}} {C U : SSet.{u}} [Quasicategory C]

/-- Let the arrows of `Ψ` have a middle part `M` and two ends `d 0` and `d 1`, the underlying
objects of which are given by `v`. A morphism `ψ` to `N` is exact if it is invertible in the middle,
starts at an arrow `T x` with initial ends, and the ends of `N` are identities. -/
theorem isExactMorphism_of_parts (hΨ : IsSegalFamily Ψ) (hΨ₁ : IsSegalFamily Ψ₁) {M : Ψ ⟶ Ψ₁}
    {T : Ψ₁ ⟶ Ψ} {d : Fin 2 → (Ψ ⟶ Θ)} {s : Θ ⟶ Ψ} {v : Ψ _⦋1⦌ ⟶ C} {ev : Ψ _⦋1⦌ ⟶ U}
    (hM : ∀ e : Ψ _⦋1⦌ _⦋1⦌,
      (∀ i : Fin 2, (Ψ₁ _⦋0⦌).IsInvertibleEdge ((Ψ₁.δ i).app _ ((M.app _).app _ e))) →
        C.IsInvertibleEdge (v.app _ e) → (Ψ₁ _⦋1⦌).IsInvertibleEdge ((M.app _).app _ e))
    (hM' : ∀ e : Ψ _⦋1⦌ _⦋1⦌, (Ψ₁ _⦋1⦌).IsInvertibleEdge ((M.app _).app _ e) →
      C.IsInvertibleEdge (v.app _ e))
    (hev : ∀ e : Ψ _⦋1⦌ _⦋1⦌, U.IsInvertibleEdge (ev.app _ e) ↔ C.IsInvertibleEdge (v.app _ e) ∧
      ∀ i, C.IsInvertibleEdge (v.app _ (((d i ≫ s).app _).app _ e)))
    (hT : ∀ i (x : Ψ₁ _⦋1⦌ _⦋0⦌), IsStronglyInitial (((d i).app _).app _ ((T.app _).app _ x)))
    {ψ : Ψ _⦋1⦌ _⦋1⦌} {N : Ψ _⦋1⦌ _⦋0⦌} {x : Ψ₁ _⦋1⦌ _⦋0⦌}
    (hψ₁ : (Ψ _⦋1⦌).δ 1 ψ = (T.app _).app _ x) (hψ₀ : (Ψ _⦋1⦌).δ 0 ψ = N)
    (hψ : (Ψ₁ _⦋1⦌).IsInvertibleEdge ((M.app _).app _ ψ))
    (hN : ∀ i, ∃ a, ((d i).app _).app _ N = (Θ.σ 0).app _ a) : IsExactMorphism ev ψ := by
  intro E hE₂ hE₀ hEe hi
  obtain ⟨hi₁, hi₂⟩ := (hev _).1 hi
  refine (hev _).2 ⟨hM' _ ?_, fun i => ?_⟩
  · -- the middle
    have hs : (Ψ₁ _⦋1⦌).IsInvertibleEdge ((M.app _).app _ ((Ψ.δ 0).app _ E)) := by
      refine hM _ (fun i => ?_) hi₁
      rw [← show _ = (Ψ₁.δ i).app _ _ from app_map_comm M (SimplexCategory.δ i).op _]
      fin_cases i
      · exact (congrArg (fun x => (Ψ₁ _⦋0⦌).IsInvertibleEdge ((M.app _).app _ x)) hEe).mpr
          (isInvertibleEdge_app _ (isInvertibleEdge_σ _))
      · refine (congrArg (Ψ₁ _⦋0⦌).IsInvertibleEdge ?_).mp (isInvertibleEdge_app (Ψ₁.δ 0) hψ)
        refine (app_map_comm M (SimplexCategory.δ 0).op ψ).symm.trans (congrArg _ ?_)
        rw [← hE₂]
        exact app_map_map_eq (by decide) E
    have h := isInvertibleEdge_app (Ψ₁.δ 1) (hΨ₁.isInvertibleEdge_of_sides ((M.app _).app _ E)
      ((congrArg (Ψ₁ _⦋1⦌).IsInvertibleEdge
        ((app_map_comm M (SimplexCategory.δ 2).op E).symm.trans (congrArg _ hE₂))).mpr hψ)
      ((congrArg (Ψ₁ _⦋1⦌).IsInvertibleEdge (app_map_comm M (SimplexCategory.δ 0).op E)).mp hs))
    exact (congrArg (Ψ₁ _⦋1⦌).IsInvertibleEdge (app_map_comm M (SimplexCategory.δ 1).op E)).mpr h
  · -- the ends
    obtain ⟨a, ha⟩ := hN i
    let F := d i ≫ s
    obtain ⟨ψ', hψ'⟩ : ∃ ψ', ψ' = ((d i).app (op ⦋1⦌)).app _ ψ := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = (Θ.δ 0).app _ ψ' := ⟨_, rfl⟩
    -- the two edges from initial arrows
    have hs : (Θ _⦋1⦌).δ 1 ψ' = ((d i).app _).app _ ((T.app _).app _ x) := by
      rw [hψ', ← δ_naturality_apply, hψ₁]
    have ht : (Θ _⦋1⦌).δ 0 ψ' = ((d i).app _).app _ N := by
      rw [hψ', ← δ_naturality_apply, hψ₀]
    let x' := (Ψ₁.σ 0).app _ ((Ψ₁.δ 0).app _ x)
    have hx' : ((d i).app (op ⦋1⦌)).app _ ((T.app _).app _ x') =
        (Θ.σ 0).app _ ((Θ.δ 0).app _ (((d i).app _).app _ ((T.app _).app _ x))) := by
      rw [show (T.app (op ⦋1⦌)).app _ x' = (Ψ.σ 0).app _ ((Ψ.δ 0).app _ ((T.app _).app _ x)) from
        (app_map_comm T (SimplexCategory.σ 0).op _).trans
          (congrArg _ (app_map_comm T (SimplexCategory.δ 0).op x))]
      exact (app_map_comm (d i) (SimplexCategory.σ 0).op _).trans
        (congrArg _ (app_map_comm (d i) (SimplexCategory.δ 0).op _))
    have hs' : (Θ _⦋1⦌).δ 1 ((Θ.σ 0).app _ φ) =
        ((d i).app _).app _ ((T.app (op ⦋1⦌)).app _ x') := by
      rw [← δ_naturality_apply, hφ, ← δ_naturality_apply, hs, hx']
    have ht' : (Θ _⦋1⦌).δ 0 ((Θ.σ 0).app _ φ) = ((d i).app _).app _ N := by
      rw [← δ_naturality_apply, hφ, ← δ_naturality_apply, ht, ha]
      exact congrArg _ (app_map_map_eq_self (by decide) a)
    obtain ⟨e, ⟨I⟩, ⟨σ⟩⟩ := (hT i x).exists_triangle (hT i x') (Edge.mk ψ' hs ht)
      (Edge.mk ((Θ.σ 0).app _ φ) hs' ht')
    have hFN : (F.app (op ⦋1⦌)).app _ N = (Ψ.σ 0).app _ ((s.app _).app _ a) :=
      (congrArg ((s.app (op ⦋1⦌)).app _) ha).trans (app_map_comm s (SimplexCategory.σ 0).op a)
    have hFE (j : Fin 3) : (Ψ.δ j).app _ ((F.app _).app _ E) =
        (F.app (op ⦋1⦌)).app _ ((Ψ.δ j).app _ E) := (app_map_comm F (SimplexCategory.δ j).op E).symm
    have hFE₀ : (Ψ _⦋2⦌).δ 0 ((F.app _).app _ E) =
        (Ψ.σ 1).app _ ((Ψ.σ 0).app _ ((s.app _).app _ a)) := by
      rw [← δ_naturality_apply, hE₀, hψ₀, ← hFN]
      exact app_map_comm F (SimplexCategory.σ 1).op N
    have hR : (Ψ _⦋1⦌).δ 0 ((Ψ.δ 0).app _ ((F.app _).app _ E)) =
        (Ψ.σ 0).app _ ((s.app _).app _ a) := by
      rw [← δ_naturality_apply, hFE₀]
      have h₁ (y : Ψ _⦋1⦌ _⦋0⦌) : (Ψ.δ 0).app _ ((Ψ.σ 1).app _ y) =
          (Ψ.σ 0).app _ ((Ψ.δ 0).app _ y) :=
        app_map_map_eq (by decide) y
      rw [h₁]
      exact congrArg _ (app_map_map_eq_self (by decide) _)
    have h := hΨ.isInvertibleEdge_of_degenerate_side v ((F.app _).app _ E)
      (φ := (s.app _).app _ φ) ((s.app _).app _ σ.simplex)
      (by
        rw [← δ_naturality_apply, σ.d₁, hFE, hE₂]
        exact congrArg _ hψ')
      (by
        rw [← δ_naturality_apply, σ.d₀]
        exact app_map_comm s (SimplexCategory.σ 0).op φ)
      (by
        rw [← δ_naturality_apply, σ.d₂]
        exact isInvertibleEdge_app _ ⟨I.ofEq rfl⟩)
      (by
        rw [hFE₀, hR]
        exact app_map_map_eq (by decide) _)
      (by
        rw [hFE]
        exact hi₂ i)
    rwa [hFE] at h

end Abstract

/-- The identity of the shape `[1]`, as an object over it. -/
def identityLetter : (NDelta.over.{u} ((lastShape 1).obj ⦋1⦌)) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (𝟙 _)))

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 2} {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C}
  (hP : PredStable p (DeltaAlg.IsComposite p)) (hR : PredStable r (DeltaAlg.IsComposite r))

/-- A map of bimodules is invertible if it is so at the ends and at the identity. -/
theorem isInvertibleEdge_baseFamily (hr : IsDeltaMonoidal 1 r) (e : (baseFamily hR _⦋1⦌) _⦋1⦌)
    (h : ∀ i : Fin 2, (baseFamily hR _⦋0⦌).IsInvertibleEdge (((baseFamily hR).δ i).app _ e))
    (hi : D.IsInvertibleEdge ((valueAtObject r (DeltaAlg.IsComposite r) identityLetter).app _ e)) :
    IsInvertibleEdge (Edge.mk' e) := by
  let e' : (predAlg r (DeltaAlg.IsComposite r) ((lastShape 1).obj ⦋1⦌) : SSet.{u}) _⦋1⦌ := e
  refine isInvertibleEdge_of_letters hr (Edge.mk' e') fun c => ?_
  obtain ⟨v, hv⟩ | hv := hom_interval_cases (c 0)
  · let c' : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} ((lastShape 1).obj ⦋0⦌) :=
      fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    obtain rfl : c = c' ≫
        (DeltaN.lift.{u} 1).map ((lastShape 1).map (SimplexCategory.δ v.rev)) := by
      funext j
      obtain rfl := Subsingleton.elim j 0
      refine hv.trans ?_
      ext k : 3
      fin_cases v <;> rfl
    exact isInvertibleEdge_app ((predAlg r (DeltaAlg.IsComposite r) ((lastShape 1).obj ⦋0⦌)).ι ≫
      SSet.evalAt D (ComparisonTheorems.CompositeAlgebra.corollaVertex c').1) (h v.rev)
  · have hc : (ComparisonTheorems.CompositeAlgebra.corollaVertex c).1 = identityLetter.{u} := by
      refine congrArg nerveEquiv.symm (congrArg op (DeltaN.over_ext (fun j => ?_) fun j => ?_))
      · obtain rfl := Subsingleton.elim j 0
        rfl
      · obtain rfl := Subsingleton.elim j 0
        exact heq_of_eq hv
    exact (congrArg (fun z => D.IsInvertibleEdge ((SSet.evalAt D z).app _ e'.1)) hc).mpr hi

variable {hP hR} {M : wideFamily hP ⟶ baseFamily hR}
  (hM : M.app (op ⦋1⦌) ≫ valueAtObject r (DeltaAlg.IsComposite r) identityLetter ≫ t =
    valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ identityLetter))

include hM

/-- A map is invertible in the middle if it is so at the ends and at the identity. -/
theorem isInvertibleEdge_middle (hp : IsCoCartesianFibration p) (hr : IsDeltaMonoidal 1 r)
    (sq : IsPullback t r p (middleBase.{u} 1)) (e : (wideFamily hP _⦋1⦌) _⦋1⦌)
    (h : ∀ i : Fin 2, (baseFamily hR _⦋0⦌).IsInvertibleEdge
      (((baseFamily hR).δ i).app _ ((M.app _).app _ e)))
    (hi : C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
      ((middleOver.{u} _).app _ identityLetter)).app _ e)) :
    IsInvertibleEdge (Edge.mk' ((M.app (op ⦋1⦌)).app _ e)) := by
  refine isInvertibleEdge_baseFamily hR hr _ h ?_
  refine isInvertibleEdge_valueAtObject hp sq identityLetter ((M.app (op ⦋1⦌)).app _ e) ?_
  rw [← hM] at hi
  exact hi

/-- The value at the identity of a map that is invertible in the middle. -/
theorem isInvertibleEdge_value_of_middle (e : (wideFamily hP _⦋1⦌) _⦋1⦌)
    (h : (baseFamily hR _⦋1⦌).IsInvertibleEdge ((M.app _).app _ e)) :
    C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
      ((middleOver.{u} _).app _ identityLetter)).app _ e) := by
  rw [← hM]
  exact isInvertibleEdge_app (valueAtObject r (DeltaAlg.IsComposite r) identityLetter ≫ t) h

omit hM

variable (hP hR)

/-- **The map from the algebra with trivial ends to `N` is exact** if the ends of `N` are
identities. -/
theorem exists_isExactMorphism (hp : IsDeltaMonoidal 2 p)
    (hg : ∀ (k : Fin 2) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k s → HasGoodRelativeTensorProducts s) (hr : IsDeltaMonoidal 1 r)
    (hgr : ∀ (k : Fin 1) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} 1)) (hΨ : IsSegalFamily (wideFamily hP))
    (hΨ₁ : IsSegalFamily (baseFamily hR)) {U : SSet.{u}} (ev : wideFamily hP _⦋1⦌ ⟶ U)
    (hev : ∀ e : (wideFamily hP _⦋1⦌) _⦋1⦌, U.IsInvertibleEdge (ev.app _ e) ↔
      C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
        ((middleOver.{u} _).app _ identityLetter)).app _ e) ∧
      ∀ v, C.IsInvertibleEdge ((valueAtObject p (DeltaAlg.IsComposite p)
        ((middleOver.{u} _).app _ identityLetter)).app _
          (((restrictToEnd hP v ≫ ofEnd hP).app _).app _ e))) :
    ∃ (M : wideFamily hP ⟶ baseFamily hR) (T : baseFamily hR ⟶ wideFamily hP),
      (∀ (k : SimplexCategoryᵒᵖ) (z : (NDelta.over.{u} ((lastShape 1).obj k.unop)) _⦋0⦌),
        M.app k ≫ valueAtObject r (DeltaAlg.IsComposite r) z ≫ t =
          valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ z)) ∧
      (∀ (k : SimplexCategory) (x : (predAlg p (DeltaAlg.IsComposite p)
          ((wideShape 1).obj ((lastShape 1).obj k)) : SSet.{u}) _⦋0⦌)
        (y : (predAlg r (DeltaAlg.IsComposite r) ((lastShape 1).obj k) : SSet.{u}) _⦋0⦌),
          y = (M.app (op k)).app _ x → (homVertexEquiv _ D).symm y.1 ≫ t =
            middleOver.{u} _ ≫ (homVertexEquiv _ C).symm x.1) ∧
      ∀ N : (wideFamily hP _⦋1⦌) _⦋0⦌, (∀ v, ∃ a : (endFamily hP _⦋0⦌) _⦋0⦌,
        ((restrictToEnd hP v).app _).app _ N = ((endFamily hP).σ 0).app _ a) →
          ∃ ψ : (wideFamily hP _⦋1⦌) _⦋1⦌,
            (wideFamily hP _⦋1⦌).δ 1 ψ = (T.app _).app _ ((M.app _).app _ N) ∧
            (wideFamily hP _⦋1⦌).δ 0 ψ = N ∧ IsExactMorphism ev ψ := by
  have : Quasicategory (NDelta.{u} 2) := inferInstanceAs (Quasicategory (nerve _))
  have := hp.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨M, T, hM, hMd, hT, hψ⟩ := exists_middle hP hR hp hg hr hgr sq
  refine ⟨M, T, hM, hMd, fun N hN => ?_⟩
  obtain ⟨ψ, hψ₁, hψ₀, hψi⟩ := hψ (op ⦋1⦌) N
  have := hΨ₁.isIsofibration_ends.1
  have h₁ := hM (op ⦋1⦌) identityLetter
  have hex : IsExactMorphism ev ψ := isExactMorphism_of_parts (d := restrictToEnd hP)
    (s := ofEnd hP)
    (v := valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ identityLetter))
    (M := M) (T := T) hΨ hΨ₁
    (fun e h hi => (isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_middle h₁ hp.isCoCartesianFibration hr sq e h hi))
    (isInvertibleEdge_value_of_middle h₁) hev (fun i => hT i (op ⦋1⦌)) hψ₁ hψ₀
    ((isInvertibleEdge_iff_edge _).1 hψi) hN
  exact ⟨ψ, hψ₁, hψ₀, hex⟩

end Supplements

end
