import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.PointModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ShiftedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.BundleVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartValues

/-!
# Sheaves over the Ran space with the coefficients of a family of local systems

Let `f` be an affine family of local systems on a curve `X` that is trivial at a point `x`, and `M`
a sheaf on `B` spread over the Ran space.  The crystals of maps from the powers of a bundle to
modules on the base of `f`, and those to the shifts of `M`, have coefficients at `x` of their
sections over charts.  If the coefficients are spanned by the same products of families, for all
shifts, then `M` has every property of sheaves that holds for those which come from the stack of
local systems and is closed under triangles and countable products and coproducts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_chartValues`: properties of sheaves with given coefficients.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne DerivedGeometry.Prestack SatakeTheory.Tori
  MonoidalCategory
open CategoryTheory.Triangulated (TStructure)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours

/-- Maps to the shifts of an object without maps from suspensions. -/
theorem eq_zero_of_forall_suspension {C : Type*} [Category* C] [HasZeroMorphisms C] [HasShift C ℤ]
    {Z Q : C} {m : ℤ} (h : ∀ g : (Z⟦-m - 1⟧)⟦(1 : ℤ)⟧ ⟶ Q, g = 0) (f : Z ⟶ Q⟦m⟧) : f = 0 := by
  have h' (g : Z⟦-m⟧ ⟶ Q) : g = 0 :=
    (cancel_epi ((shiftFunctorAdd' C (-m - 1) 1 (-m) (by lia)).inv.app Z)).1
      ((h _).trans comp_zero.symm)
  exact ((shiftEquiv' C (-m) m (by simp)).toAdjunction.homEquiv Z Q).symm.injective
    ((h' _).trans (h' _).symm)

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf without maps from the suspensions of connective sheaves has no homology in negative
degrees. -/
theorem eq_zero_of_forall_connectiveHo {T : Prestack k}
    {Q : StableHomotopy (isStableCategory_qcoh T)}
    (hQ : ∀ Z : StableHomotopy (isStableCategory_qcoh T), connectiveHo T Z →
      ∀ g : Z⟦(1 : ℤ)⟧ ⟶ Q, g = 0) : ∀ m < (0 : ℤ), ∀ f : unitObject T ⟶ Q⟦m⟧, f = 0 := by
  refine fun m hm => eq_zero_of_forall_suspension (hQ _ ?_)
  let := suspensionHasShift (isStableCategory_qcoh T)
  exact connectiveHo_shift_structureSheaf (suspensionShiftIso (isStableCategory_qcoh T)) (by lia)

variable [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))
  -- a faithful bundle `O` with vectors `v₀` at the point `x`
  {V₀ : FDComod.{u, u} k H} [Nontrivial V₀]
  (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤) {c₀ : SheafClasses B}
  (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀) {O : ColoursQCoh hm B}
  (θ : ∀ b, spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ toColours hm _ ≅
    (sheafPullback (spreadProj X B (Labels.{u} b)) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X B) O
        ((List.finRange (b + 1)).map ULift.up)))
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {o : point k ⟶ spreadPrestack X B (Labels.{u} 0)}
  (ho : o ≫ spreadProj X B _ = x) {g : point k ⟶ B} (hg : o ≫ entryValue X B default = g) {d : ℕ}
  [NeZero d] {v₀ : Fin d → (𝟙_ _ ⟶ (pullbackColourMap hm g).obj O)} (hv₀ : IsSpanning v₀)
  -- charts of the powers of the curve
  {x₁ : point k ⟶ (schemePrestack X).deRham} {D : PoleVectors (pullbackColourMap hm x₁)}
  (hD : IsSpanning fun j : ℕ => D.coef (0 : ℕ) (j - (0 : ℕ)))
  (hx : ∀ b a, (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default) ≫ tupleEntry a = x₁)
  {J : ℕ → Type} {W : ∀ b, J b → Prestack k} {q : ∀ b j, W b j ⟶ tuplesDeRham X (Labels.{u} b)}
  (hq : ∀ b
    (t : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))))
    (_ : ∀ Z, t.le 0 Z ↔ connectiveHo _ Z), ∃ (U : J b → Prestack k) (e : ∀ j, U j ⟶ W b j)
      (a : ∀ j, unitObject (U j) ⟶ (hoPull (e j)).obj ((hoPull (q b j)).obj (operatorPower D 0 b))),
      ReadsDegrees t (fun j => chartSections (e j ≫ q b j)) ∧
      (∀ j K, Function.Bijective fun v : (hoPull (q b j)).obj (operatorPower D 0 b) ⟶ K =>
        a j ≫ (hoPull (e j)).map v) ∧
      ∀ j, ∃ (F : _ ⥤ _) (_ : hoPull (q b j) ⊣ F), F.Full ∧ F.Faithful)
  {y : ∀ b j, point k ⟶ W b j} (hy : ∀ b j, y b j ≫ q b j = x ≫ tuplesDiagonal X fun _ => default)
  -- an affine family of local systems and the coefficients of its modules
  {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {f : S ⟶ localSystems X B}
  (hf : f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ o)
  {R : Type u} [CommRing R] [Algebra k R] (φ : R ≃ₐ[k] End (unitObject S))
  {E : ∀ b, J b → Fin (b + 1) → Submodule R (Fin d × ℕ → R)}
  (hE : ∀ {N₀ : StableHomotopy (isStableCategory_qcoh (point k))} (α : R →ₐ[k] End N₀)
    {N : StableHomotopy (isStableCategory_qcoh S)} (_ : ∀ a, ∀ m : ℤ, m ≠ 0 →
      ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes m)
    {ε : (hoPull (toPoint S)).obj N₀ ⟶ N}
    (_ : ∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (hoPull (toPoint S)).map g ≫ ε)
    (_ : ∀ (r : R) (g : unitObject (point k) ⟶ N₀),
      eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ (hoPull (toPoint S)).map (g ≫ α r) ≫ ε =
        φ r ≫ eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ (hoPull (toPoint S)).map g ≫ ε)
    (b : ℕ) {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {e : (sheafPullback (prod.map f (𝟙 _))).obj
      ((sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
        ((spreadFunctor X fun _ => c₀).obj A)) ⟶ (sheafPullback (prod.fst S _)).obj N}
    {ρ : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
      ((spreadFunctor X fun _ => c₀).obj A) ⟶ N₀}
    (_ : ∀ Z, Function.Bijective fun g : Z ⟶ A => (sheafPullback (prod.map f (𝟙 _))).map
      ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
        ((spreadFunctor X fun _ => c₀).map g)) ≫ e)
    (_ : Arrow.mk ((sheafPullback
        (atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
      Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε)) (j : J b),
    HasChartValues (hy b j) (operatorVector D 0 (hx b))
      (fun v => (bundleVector ho hg (θ b) v₀ v).app A ≫ ρ) (productValues α.toRingHom (E b j)))
  (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))]
  [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
  (hP : ∀ (M : qcohHo.obj (op (ranSpread X B))) (K : qcohHo.obj (op (localSystems X B)))
    (θ : (sheafPullback (ranEvaluation X B)).obj M ⟶
      (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj K),
    (∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback (ranEvaluation X B)).map g ≫ θ) → P M)

include hH hη hL hV₀ hc₀ hv₀ hD hq hw hf hE hP

/-- **Sheaves over the Ran space with the coefficients of a family of local systems.**  Here `V n`
is the value of the shift `M⟦n⟧` at the point, with an action of the functions `R` on the base. -/
theorem prop_of_chartValues {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
    {V : ℤ → StableHomotopy (isStableCategory_qcoh (point k))} (α : ∀ n, R →ₐ[k] End (V n))
    (κ₀ : ∀ n : ℤ, (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).obj (M⟦n⟧) ⟶ V n)
    (hM : ∀ (n : ℤ) (b : ℕ)
      (κ : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
        ((hoPull (spreadRange X B (Labels.{u} b))).obj (M⟦n⟧)) ⟶ V n)
      (_ : Arrow.mk κ = Arrow.mk (κ₀ n))
      (A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))))
      (a : (spreadFunctor X fun _ => c₀).obj A ⟶
        (hoPull (spreadRange X B (Labels.{u} b))).obj (M⟦n⟧))
      (_ : ∀ Z, Function.Bijective fun g : Z ⟶ A => (spreadFunctor X fun _ => c₀).map g ≫ a)
      (j : J b), HasChartValues (hy b j) (operatorVector D 0 (hx b))
        (fun v => (bundleVector ho hg (θ b) v₀ v).app A ≫
          (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a ≫ κ)
        (productValues (α n).toRingHom (E b j))) :
    P M := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  choose N₀ Q N α₀ α₁ i π ε hπ hi hVπ hi' hQ hN hε hφ using fun n =>
    exists_moduleSheaf_of_action hw φ (α n)
  choose t _ _ ht _ _ using fun (K : Type u) (_ : Finite K) => exists_tStructure_tuples X K
  have hk (b : ℕ) : hoPull (spreadRange X B (Labels.{u} b)) ⋙
      hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) =
        hoPull (o ≫ spreadRange X B (Labels.{u} 0)) := sheafPullback_constantTuple o b
  let κ (n : ℤ) (b : ℕ) : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b =>
      default)).obj ((hoPull (spreadRange X B (Labels.{u} b))).obj (M⟦n⟧)) ⟶ V n :=
    eqToHom (Functor.congr_obj (hk b) _) ≫ κ₀ n
  have hκ (n : ℤ) (b : ℕ) : Arrow.mk (κ n b) = Arrow.mk (κ₀ n) := mk_eqToHom_comp _ _
  refine prop_of_shiftedCrystals hH hη hL hV₀ hc₀ hw ht hf hN ε i hi' hQ
    (fun b v => bundleVector ho hg (θ b) v₀ v)
    (fun b A Q g g' h => eq_of_bundleVector_comp ho hg (θ b) hv₀ h) P hP (fun n => κ₀ n ≫ π n)
    (fun n b => κ n b ≫ π n) (fun n b => NerveChain.arrow_comp_congr (hκ n b) rfl) fun n b => ?_
  obtain ⟨A, e, ρ, he, hρ, hLE, hGE⟩ := exists_moduleCrystal hw (hN n) ht
    (mem_bundleClasses_of_isRepresentationClass hη hc₀) hf (hε n) fun _ : Labels.{u} b => default
  refine ⟨A, e, ρ, he, hρ, fun r => hGE (Quotient.mk r), fun A' a ha => ?_⟩
  obtain ⟨U, d, a₀, hU, ha₀, hF⟩ := hq b (t (Labels.{u} b) inferInstance) (ht _ _)
  have : (hoPull (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default)).IsLeftAdjoint := by
    have := quasicategory_qcoh (point k)
    obtain ⟨_, h⟩ := exists_isPresentable_qcoh_tuplesDeRham X (Labels.{u} b)
    exact isLeftAdjoint_hoFunctor_map h (isPresentable_qcoh_point inferInstance)
      (preservesSmallColimits_underlyingPullback_field _)
  have hA : (hoPull (tuplesDiagonal X fun l : Labels.{u} b => l)).obj A = A :=
    (congrArg (fun p => (hoPull p).obj A) (tuplesDiagonal_id X)).trans
      (congrArg (fun F : _ ⥤ _ => F.obj A) (sheafPullback_id (tuplesDeRham X (Labels.{u} b))))
  have hA' : (t (Labels.{u} b) inferInstance).IsGE A 0 := by
    rw [← hA]
    exact hGE _
  have h₁ (j : J b) := (hE (α₀ n) (hN n) (hε n) (hφ n) b he hρ j).comp (hi n)
    (hi' n _ (connectiveHo_unitSheaf _))
  have h₂ (j : J b) := (hM n b (κ n b) (hκ n b) A' a ha j).comp (hπ n) (hVπ n)
  obtain ⟨q₁, hq₁, g₁, hg₁⟩ := exists_iso_of_chartValues hU hF a₀ ha₀
    (fun Q g g' h => eq_of_operatorVector_comp D 0 (hx b) hD h)
    (eq_zero_of_forall_connectiveHo (hQ n)) hLE hA' h₁ h₂
  exact ⟨q₁, fun v => (hq₁ v).trans (congrArg _ (by simp only [Category.assoc])), g₁, fun v =>
    (hg₁ v).trans (Category.assoc _ _ _)⟩

end SatakeTheory.CoarseFunctor

end
