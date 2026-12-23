import Canon.Lemmas.InfinityCat.InitialFamilyMap
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingDetection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnitEnds

/-!
# The values of algebras and of their middle parts

## Main definitions and results

* `Supplements.valueAtObject`: the values of the algebras of a shape.
* `Supplements.exists_edge_of_middle`: a map to an algebra from the one with trivial ends and the
  same middle part.
* `Supplements.middle_valueAtObject`: the values of middle parts.
* `Supplements.isInvertibleEdge_valueAtObject`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping

noncomputable section

namespace Supplements

section Values

variable {n : ℕ} {E T : SSet.{u}} {q : E ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop}

/-- The value of algebras at an object over their shape. -/
def valueAtObject (q : E ⟶ NDelta.{u} n)
    (P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop)
    {I : Fin n → SimplexCategory} (z : (NDelta.over.{u} I) _⦋0⦌) :
    (predAlg q P I : SSet.{u}) ⟶ E :=
  lift (SSet.const z) (𝟙 _) ≫ MonoidalClosed.uncurry (predAlg q P I).ι

/-- The values of a family. -/
theorem comp_valueAtObject {I : Fin n → SimplexCategory} (g : T ⟶ (predAlg q P I : SSet.{u}))
    (z : (NDelta.over.{u} I) _⦋0⦌) :
    g ≫ valueAtObject q P z =
      lift (SSet.const z) (𝟙 _) ≫ MonoidalClosed.uncurry (g ≫ (predAlg q P I).ι) := by
  rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, Category.id_comp, valueAtObject,
    ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

/-- The values of restricted algebras. -/
theorem restrAlg_valueAtObject (h : PredStable q P) {I I' : Fin n → SimplexCategory} (f : I' ⟶ I)
    (z : (NDelta.over.{u} I') _⦋0⦌) :
    restrAlg h f ≫ valueAtObject q P z = valueAtObject q P ((overMap.{u} f).app _ z) := by
  rw [comp_valueAtObject, uncurry_restrAlg, lift_whiskerRight_assoc, SSet.const_comp, valueAtObject]

/-- The members of a family of algebras. -/
theorem symm_app_eq {I : Fin n → SimplexCategory} (g : T ⟶ (predAlg q P I : SSet.{u}))
    (x : T _⦋0⦌) : (homVertexEquiv _ E).symm (g.app _ x).1 =
      lift (𝟙 _) (SSet.const x) ≫ MonoidalClosed.uncurry (g ≫ (predAlg q P I).ι) :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (predAlg q P I).ι) x

/-- An algebra as the member of the family of all. -/
theorem symm_eq {I : Fin n → SimplexCategory} (x : (predAlg q P I : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ E).symm x.1 =
      lift (𝟙 _) (SSet.const x) ≫ MonoidalClosed.uncurry (predAlg q P I).ι :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry (predAlg q P I).ι x

/-- Algebras lie over the base. -/
theorem symm_comp {I : Fin n → SimplexCategory} (x : (predAlg q P I : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ E).symm x.1 ≫ q = NDelta.overProj.{u} I := by
  have h := uncurry_predAlg_comp (𝟙 (predAlg q P I : SSet.{u}))
  rw [Category.id_comp] at h
  rw [symm_eq, Category.assoc, h, lift_fst_assoc, Category.id_comp]

/-- A restricted algebra. -/
theorem symm_restrAlg (h : PredStable q P) {I I' : Fin n → SimplexCategory} (f : I' ⟶ I)
    (x : (predAlg q P I : SSet.{u}) _⦋0⦌) : (homVertexEquiv _ E).symm ((restrAlg h f).app _ x).1 =
      overMap.{u} f ≫ (homVertexEquiv _ E).symm x.1 := by
  rw [symm_app_eq, uncurry_restrAlg, symm_eq, lift_whiskerRight_assoc, Category.id_comp,
    ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]

/-- The values lie over the shapes of the objects. -/
theorem valueAtObject_comp {I : Fin n → SimplexCategory} (z : (NDelta.over.{u} I) _⦋0⦌) :
    valueAtObject q P z ≫ q = SSet.const ((NDelta.overProj.{u} I).app _ z) := by
  have h := uncurry_predAlg_comp (𝟙 (predAlg q P I : SSet.{u}))
  rw [Category.id_comp] at h
  rw [valueAtObject, Category.assoc, h, lift_fst_assoc, SSet.const_comp]

/-- The value at an object, as evaluation. -/
theorem valueAtObject_eq_evalAt {I : Fin n → SimplexCategory} (z : (NDelta.over.{u} I) _⦋0⦌) :
    valueAtObject q P z = (predAlg q P I).ι ≫ SSet.evalAt E z := by
  rfl

end Values

/-- A family that moves along coCartesian edges from the identity of the interval maps to every
other one with the same values there. -/
theorem exists_map_of_middle {m : ℕ} {B : SSet.{u}} {q : B ⟶ NDelta.{u} (m + 1)}
    (hq : InnerFibration q) {K : SSet.{u}} {L N : interval.{u} ⊗ K ⟶ B} (hLN : L ≫ q = N ≫ q)
    (h : lift (SSet.const middle) (𝟙 K) ≫ L = lift (SSet.const middle) (𝟙 K) ≫ N)
    (hc : ∀ (e : interval.{u} _⦋1⦌) (y : K _⦋0⦌), IsCoCartesianEdge q (L.app _ (e, K.σ 0 y))) :
    ∃ G : (interval.{u} ⊗ K) ⊗ Δ[1] ⟶ B, ι₀ ≫ G = L ∧ ι₁ ≫ G = N ∧ G ≫ q = fst _ _ ≫ L ≫ q ∧
      IsInvertibleTransformation (lift (SSet.const middle) (𝟙 K) ▷ Δ[1] ≫ G) :=
  exists_map_of_isInitial hq isInitialMiddle.{u} hLN h fun _ y => hc _ y

section Edge

variable {m : ℕ} {B : SSet.{u}} {q : B ⟶ NDelta.{u} (m + 1)} {J : Fin m → SimplexCategory}
  {P : ∀ I : Fin (m + 1) → SimplexCategory, (NDelta.over.{u} I ⟶ B) → Prop}
  (hq : InnerFibration q) (L N : (predAlg q P ((wideShape m).obj J) : SSet.{u}) _⦋0⦌)
  (hm : middleOver.{u} J ≫ (homVertexEquiv _ B).symm L.1 =
    middleOver.{u} J ≫ (homVertexEquiv _ B).symm N.1)
  (hc : ∀ (e : interval.{u} _⦋1⦌) (y : (NDelta.over.{u} J) _⦋0⦌), IsCoCartesianEdge q
    ((intervalPair.{u} J ≫ (homVertexEquiv _ B).symm L.1).app _ (e, (NDelta.over.{u} J).σ 0 y)))

include hq hm hc

/-- Algebras with the same middle part, the first of which moves along coCartesian edges from the
identity of the interval, are joined by a map that is invertible in the middle. -/
theorem exists_edge_of_middle : ∃ ψ : (predAlg q P ((wideShape m).obj J) : SSet.{u}) _⦋1⦌,
    (predAlg q P ((wideShape m).obj J) : SSet.{u}).δ 1 ψ = L ∧
    (predAlg q P ((wideShape m).obj J) : SSet.{u}).δ 0 ψ = N ∧
    ∀ z, B.IsInvertibleEdge ((valueAtObject q P ((middleOver.{u} J).app _ z)).app _ ψ) := by
  have hLp := symm_comp L
  have hNp := symm_comp N
  obtain ⟨G, hG₀, hG₁, hGp, hGi⟩ := exists_map_of_middle hq
    (L := intervalPair.{u} J ≫ (homVertexEquiv _ B).symm L.1)
    (N := intervalPair.{u} J ≫ (homVertexEquiv _ B).symm N.1)
    (by rw [Category.assoc, Category.assoc, hLp, hNp])
    ((Category.assoc _ _ _).symm.trans (hm.trans (Category.assoc _ _ _))) hc
  obtain ⟨G', hG'⟩ : ∃ G', G' = inv (intervalPair.{u} J) ▷ Δ[1] ≫ G := ⟨_, rfl⟩
  have hG'₀ : ι₀ ≫ G' = (homVertexEquiv _ B).symm L.1 := by
    rw [hG', ι₀_comp_assoc, hG₀, IsIso.inv_hom_id_assoc]
  have hG'₁ : ι₁ ≫ G' = (homVertexEquiv _ B).symm N.1 := by
    rw [hG', ι₁_comp_assoc, hG₁, IsIso.inv_hom_id_assoc]
  have hG'p : G' ≫ q = fst _ _ ≫ NDelta.overProj.{u} _ := by
    rw [hG']
    refine (Category.assoc _ _ _).trans ((congrArg (inv (intervalPair.{u} J) ▷ Δ[1] ≫ ·) hGp).trans
      ?_)
    rw [whiskerRight_fst_assoc, Category.assoc, hLp, IsIso.inv_hom_id_assoc]
  obtain ⟨g, hg⟩ := Checks.MoritaMapping.exists_hom_predAlg (q := q) (P := P) G' hG'p (fun s => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (congrArg (P _) hG'₀).mpr ((vertex_mem_fullSubcomplex_iff _).1 L.2.2)
    · exact (congrArg (P _) hG'₁).mpr ((vertex_mem_fullSubcomplex_iff _).1 N.2.2))
  have hv (i : Fin 2) (z : (predAlg q P ((wideShape m).obj J) : SSet.{u}) _⦋0⦌)
      (h : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G' =
        (homVertexEquiv _ B).symm z.1) : g.app _ (stdSimplex.obj₀Equiv.symm i) = z :=
    Subtype.ext ((homVertexEquiv _ B).symm.injective ((symm_app_eq g _).trans (by rw [hg, h])))
  refine ⟨SSet.yonedaEquiv g, ?_, ?_, fun z => ?_⟩
  · refine (yonedaEquiv_symm_app_vertex_zero (SSet.yonedaEquiv g)).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    exact hv 0 L hG'₀
  · refine (yonedaEquiv_symm_app_vertex_one (SSet.yonedaEquiv g)).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    exact hv 1 N hG'₁
  · have e : lift (SSet.const ((middleOver.{u} J).app _ z)) (𝟙 Δ[1]) ≫
        inv (intervalPair.{u} J) ▷ Δ[1] =
          lift (SSet.const z) (𝟙 _) ≫ lift (SSet.const middle) (𝟙 _) ▷ Δ[1] := by
      rw [lift_whiskerRight, lift_whiskerRight, SSet.const_comp, SSet.const_comp,
        ← NatTrans.comp_app_apply, middleOver, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have e' : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 _) ≫
        lift (SSet.const middle) (𝟙 _) ▷ Δ[1] ≫ G) =
          (valueAtObject q P ((middleOver.{u} J).app _ z)).app _ (SSet.yonedaEquiv g) := by
      rw [← SSet.yonedaEquiv_comp, comp_valueAtObject, hg, hG', ← Category.assoc, ← e,
        Category.assoc]
    have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
    have := hq
    have : Quasicategory B := quasicategory_of_innerFibration q
    rw [← e']
    exact (isInvertibleEdge_iff_edge _).1 (hGi z)

end Edge

section Vertices

variable {m : ℕ} {B F : SSet.{u}} {q : B ⟶ NDelta.{u} (m + 1)} {s : F ⟶ NDelta.{u} m} {j : F ⟶ B}
  {J : Fin m → SimplexCategory}
  {P : ∀ I : Fin (m + 1) → SimplexCategory, (NDelta.over.{u} I ⟶ B) → Prop}
  {Q : ∀ I : Fin m → SimplexCategory, (NDelta.over.{u} I ⟶ F) → Prop}

/-- The members of a family of algebras with trivial ends. -/
theorem intervalPair_comp_symm {W : interval.{u} ⊗ F ⟶ B}
    {τ : (predAlg s Q J : SSet.{u}) ⟶ (predAlg q P ((wideShape m).obj J) : SSet.{u})}
    (hτ : intervalPair.{u} J ▷ _ ≫ MonoidalClosed.uncurry (τ ≫ (predAlg q P _).ι) =
      (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry (predAlg s Q J).ι ≫ W)
    (x : (predAlg s Q J : SSet.{u}) _⦋0⦌) :
    intervalPair.{u} J ≫ (homVertexEquiv _ B).symm (τ.app _ x).1 =
      interval.{u} ◁ (homVertexEquiv _ F).symm x.1 ≫ W := by
  have e : intervalPair.{u} J ≫ lift (𝟙 _) (SSet.const x) =
      lift (𝟙 _) (SSet.const x) ≫ intervalPair.{u} J ▷ _ := by
    rw [comp_lift, Category.comp_id, SSet.comp_const, lift_whiskerRight, Category.id_comp]
  have e' : lift (𝟙 _) (SSet.const x) ≫ (α_ interval.{u} (NDelta.over.{u} J) _).hom =
      interval.{u} ◁ lift (𝟙 _) (SSet.const x) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [SSet.comp_const]
  rw [symm_app_eq, symm_eq, reassoc_of% e, hτ, reassoc_of% e',
    MonoidalCategory.whiskerLeft_comp_assoc]

variable {μ : (predAlg q P ((wideShape m).obj J) : SSet.{u}) ⟶ (predAlg s Q J : SSet.{u})}
  (hμ : MonoidalClosed.uncurry (μ ≫ (predAlg s Q J).ι) ≫ j =
    middleOver.{u} J ▷ _ ≫ MonoidalClosed.uncurry (predAlg q P _).ι)

include hμ

/-- The members of a family of middle parts. -/
theorem symm_middle_comp (x : (predAlg q P ((wideShape m).obj J) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ F).symm (μ.app _ x).1 ≫ j =
      middleOver.{u} J ≫ (homVertexEquiv _ B).symm x.1 := by
  rw [symm_app_eq, Category.assoc, hμ, symm_eq, lift_whiskerRight_assoc, Category.id_comp,
    ← Category.assoc (middleOver.{u} J), comp_lift, Category.comp_id, SSet.comp_const]

/-- The values of middle parts. -/
theorem middle_valueAtObject (z : (NDelta.over.{u} J) _⦋0⦌) :
    μ ≫ valueAtObject s Q z ≫ j = valueAtObject q P ((middleOver.{u} J).app _ z) := by
  rw [← Category.assoc, comp_valueAtObject, Category.assoc, hμ, lift_whiskerRight_assoc,
    SSet.const_comp, valueAtObject]

end Vertices

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 2} {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C}

/-- Edges of a base change are invertible if both images are. -/
theorem isInvertibleEdge_of_sq (hp : IsCoCartesianFibration p)
    (sq : IsPullback t r p (middleBase.{u} 1)) {y : D _⦋1⦌} (h₁ : C.IsInvertibleEdge (t.app _ y))
    (h₂ : (NDelta.{u} 1).IsInvertibleEdge (r.app _ y)) : D.IsInvertibleEdge y := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 2) := inferInstanceAs (Quasicategory (nerve _))
  have := hp.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : InnerFibration r := Straightening.innerFibration_of_isPullback sq hp.1
  have : Quasicategory D := quasicategory_of_innerFibration r
  exact (isInvertibleEdge_iff_edge (Edge.mk' y)).1 (IsInvertibleEdge.of_isPullback hp.1 sq.flip _
    ((isInvertibleEdge_iff_edge ((Edge.mk' y).map r)).2 h₂)
    ((isInvertibleEdge_iff_edge ((Edge.mk' y).map t)).2 h₁))

/-- Values of algebras of the base change are invertible if their images are. -/
theorem isInvertibleEdge_valueAtObject (hp : IsCoCartesianFibration p)
    (sq : IsPullback t r p (middleBase.{u} 1)) {I : Fin 1 → SimplexCategory}
    (z : (NDelta.over.{u} I) _⦋0⦌) (y : (predAlg r (DeltaAlg.IsComposite r) I : SSet.{u}) _⦋1⦌)
    (h : C.IsInvertibleEdge (t.app _ ((valueAtObject r (DeltaAlg.IsComposite r) z).app _ y))) :
    D.IsInvertibleEdge ((valueAtObject r (DeltaAlg.IsComposite r) z).app _ y) := by
  refine isInvertibleEdge_of_sq hp sq h ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (valueAtObject_comp (q := r) (P := DeltaAlg.IsComposite r) z) (op ⦋1⦌)) y
  exact (congrArg (NDelta.{u} 1).IsInvertibleEdge
    (h.trans (InfinityCat.const_app_one _ _))).mpr (isInvertibleEdge_σ _)

end Supplements

end
