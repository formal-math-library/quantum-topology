import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CrystalAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.ExactTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.HeartSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.TruncatedParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.ReductiveTStructure

/-!
# Sheaves over the Ran space with crystals of modules in every degree

Let `X` be a smooth projective curve, `B` the classifying stack of a connected reductive group with
a faithful representation `V₀`, and `f` a family of local systems on `X` over an affine `S` that is
trivial at a point `x`.  A module on `S` has a crystal of maps from `V₀` on every power of the
curve.  Let `M` be a sheaf on `B` spread over the Ran space such that, for every shift of `M`, the
truncation to degree zero of its crystal of maps from `V₀` is that of a module on `S`, compatibly
with values at `x`.  Then `M` has every property of sheaves that holds for those which come from the
stack of local systems and is closed under triangles and countable products and coproducts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_shiftedCrystals`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori
open CategoryTheory.Triangulated (TStructure)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {B : Prestack k} {H : Type u}
  [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hH : HopfAlgebra.IsReductive k H)
  (hη : IsClassifyingStack k H η) (hL : IsPerfectArtinStack (localSystems X B))
  {V₀ : FDComod.{u, u} k H} [Nontrivial V₀]
  (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤) {c₀ : SheafClasses B}
  (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀) {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  {t : ∀ (K : Type u) [Finite K], TStructure
    (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)))}
  (ht : ∀ (K : Type u) [Finite K] Z, (t K).le 0 Z ↔ connectiveHo _ Z)
  {f : S ⟶ localSystems X B} {o : point k ⟶ spreadPrestack X B (Labels.{u} 0)}
  (hf : f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ o)
  {N : ℤ → qcohHo.obj (op S)} (hN : ∀ n a, ∀ m : ℤ, m ≠ 0 →
    ((valueTuple S (N n).as.as w).obj a).toDGModule.HomologyVanishes m)
  {N₀ Q : ℤ → StableHomotopy (isStableCategory_qcoh (point k))}
  (ε : ∀ n, (sheafPullback (toPoint S)).obj (N₀ n) ⟶ N n) (i : ∀ n, N₀ n ⟶ Q n)
  (hi : ∀ n (Z : StableHomotopy (isStableCategory_qcoh (point k))), connectiveHo (point k) Z →
    Function.Bijective fun g : Z ⟶ N₀ n => g ≫ i n)
  (hQ : ∀ n (Z : StableHomotopy (isStableCategory_qcoh (point k))), connectiveHo (point k) Z →
    ∀ g : Z⟦(1 : ℤ)⟧ ⟶ Q n, g = 0)
  {ν : ℕ → Type*}
  (c : ∀ b, ν b → (hoPull (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default) ⟶
    (spreadFunctor X fun _ : Labels.{u} b => c₀) ⋙
      hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)))
  (hc : ∀ b A Q (g g' : ((spreadFunctor X fun _ : Labels.{u} b => c₀) ⋙
      hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj A ⟶ Q),
    (∀ v, (c b v).app A ≫ g = (c b v).app A ≫ g') → g = g')
  (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))]
  [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
  (hP : ∀ (M : qcohHo.obj (op (ranSpread X B))) (K : qcohHo.obj (op (localSystems X B)))
    (θ : (sheafPullback (ranEvaluation X B)).obj M ⟶
      (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj K),
    (∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback (ranEvaluation X B)).map g ≫ θ) → P M)

include hH hη hL hV₀ hc₀ hw ht hf hN hi hQ hc hP

/-- **Sheaves over the Ran space with crystals of modules in every degree.**  Here `N n` is the
module on `S` for the shift `M⟦n⟧`, with vector space `N₀ n`, and `κ₀ n` is a map to a coconnective
object `Q n` from the value of `M⟦n⟧` at `x`.  The maps `c b v` are the vectors of the `b`-th power
of `V₀`, and `A` is the crystal of maps from this power to `N n`. -/
theorem prop_of_shiftedCrystals {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
    (κ₀ : ∀ n : ℤ, (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).obj (M⟦n⟧) ⟶ Q n)
    (κ : ∀ (n : ℤ) (b : ℕ), (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b =>
      default)).obj ((hoPull (spreadRange X B (Labels.{u} b))).obj (M⟦n⟧)) ⟶ Q n)
    (hκ : ∀ n b, Arrow.mk (κ n b) = Arrow.mk (κ₀ n))
    (h : ∀ (n : ℤ) (b : ℕ), ∃ (A : StableHomotopy
        (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))))
      (e : (sheafPullback (prod.map f (𝟙 _))).obj
        ((sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
          ((spreadFunctor X fun _ => c₀).obj A)) ⟶ (sheafPullback (prod.fst S _)).obj (N n))
      (ρ : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
        ((spreadFunctor X fun _ => c₀).obj A) ⟶ N₀ n),
      (∀ Z, Function.Bijective fun g : Z ⟶ A => (sheafPullback (prod.map f (𝟙 _))).map
        ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
          ((spreadFunctor X fun _ => c₀).map g)) ≫ e) ∧
      Arrow.mk ((sheafPullback
          (atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
        Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε n) ∧
      (∀ r : Setoid (Labels.{u} b), (t (Quotient r)).IsGE
        ((hoPull (tuplesDiagonal X (Quotient.mk r))).obj A) 0) ∧
      ∀ (A' : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))))
        (a : (spreadFunctor X fun _ => c₀).obj A' ⟶
          (hoPull (spreadRange X B (Labels.{u} b))).obj (M⟦n⟧)),
        (∀ Z, Function.Bijective fun g : Z ⟶ A' => (spreadFunctor X fun _ => c₀).map g ≫ a) →
        ∃ q : ν b → ((hoPull (x ≫ tuplesDiagonal X fun _ : Labels.{u} b =>
            default)).obj (((t (Labels.{u} b)).truncGELE 0 0).obj A') ⟶ Q n),
          (∀ v, (hoPull _).map (((t (Labels.{u} b)).truncGEπ 0).app _) ≫ q v =
            (hoPull _).map (((t (Labels.{u} b)).truncLEι 0).app A') ≫ (c b v).app A' ≫
              (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a ≫
                κ n b) ∧
          ∃ g : A ≅ ((t (Labels.{u} b)).truncGELE 0 0).obj A',
            ∀ v, (hoPull _).map g.hom ≫ q v = (c b v).app A ≫ ρ ≫ i n) :
    P M := by
  have hb := mem_bundleClasses_of_isRepresentationClass hη hc₀
  have hd : c₀ ∈ codualClasses B := by
    obtain ⟨-, p, p', hp, rfl, hp'⟩ := hb
    exact ⟨p, p', hp, hp', rfl⟩
  obtain ⟨ts, T, h₁, hT⟩ := exists_tStructure_reductive_ran X hη hH hL
  refine prop_of_truncGELE_ranSpread hη hH hL
    (fun n Z hZ K _ g => strataConnective_spreadProj_iff.1 (((h₁ n).1 Z).1 hZ) g)
    (fun n => (h₁ n).2.2.1) (fun n => (h₁ n).2.2.2) hT P fun n => ?_
  suffices hn : P ((T.truncGELE 0 0).obj (M⟦n⟧)) by
    obtain ⟨e⟩ := nonempty_iso_truncGELE_shift T M n n 0 (by simp)
    have := P.le_shift (-n) _ (P.prop_of_iso e.symm hn)
    exact P.prop_of_iso ((shiftFunctorCompIsoId _ n (-n) (by simp)).app _) this
  have hT₀ (Z) := (hT 0 Z).1
  have h₀ (n) := (h₁ n).1
  obtain ⟨κ₂, hκ₂⟩ := exists_value_truncGELE h₀ hT₀ o (hQ n) (κ₀ n)
  have h₂ : T.le 0 ((T.truncGELE 0 0).obj (M⟦n⟧)) := T.le_of_isLE _ 0
  obtain ⟨κ₃, rfl⟩ := (hi n _ (connectiveHo_map_spreadRange h₀ hT₀ o h₂)).2 κ₂
  obtain ⟨K, θ, hθ⟩ := exists_localSystems_of_values hH hη hL hV₀ hc₀ hw (hN n) hf (ε n) κ₃
    fun b => by
      obtain ⟨A, e, ρ, he, hρ, -, hA⟩ := h n b
      obtain ⟨F, R, adj, _, _, hF⟩ := exists_rightAdjoint_spreadFunctor hη hH hL (X := X)
        (v := fun _ : Labels.{u} b => c₀) fun _ => bundleClasses_le _ hb
      subst hF
      obtain ⟨q, hq, g, hg⟩ := hA _ (adj.counit.app _) fun Z => (adj.homEquiv Z _).symm.bijective
      have hφ : hoPull (spreadRange X B (Labels.{u} b)) ⋙
          hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) =
            hoPull (o ≫ spreadRange X B (Labels.{u} 0)) := sheafPullback_constantTuple o b
      obtain ⟨κ', hκ', hκ''⟩ := exists_value_of_eq hφ (hκ n b) hκ₂
      obtain ⟨a, ha, haκ⟩ := exists_couniversal_truncGELE hη hH hL h₀ hT (fun _ => hd)
        (fun _ => hb.1) adj rfl (ht _) (fun r => ht (Quotient r)) (M := M⟦n⟧) (fun m r => by
          obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
            (hC := isStableCategory_qcoh (ranSpread X B))
            (hD := isStableCategory_qcoh (spreadPrestack X B (Labels.{u} b)))
            (preservesSmallColimits_underlyingPullback_field (spreadRange X B (Labels.{u} b)))
          obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
            (hC := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))
            (hD := isStableCategory_qcoh (tuplesDeRham X (Quotient r)))
            (preservesSmallColimits_underlyingPullback_field (tuplesDiagonal X (Quotient.mk r)))
          refine isGE_map_truncGELE (t _) (hoPull (tuplesDiagonal X (Quotient.mk r))) (t _)
            (hoPull (spreadRange X B (Labels.{u} b)) ⋙ R) (fun n => ?_) n m
          obtain ⟨A, _, _, _, _, hA, h'⟩ := h n b
          obtain ⟨_, _, g, _⟩ := h' _ (adj.counit.app _) fun Z => (adj.homEquiv Z _).symm.bijective
          exact ⟨A, hA r, ⟨g⟩⟩) (c b) (hQ n) hκ'' (hc b A _) hq g hg
      refine ⟨A, e, a, κ', he, ha, hκ', hρ.trans ?_⟩
      have h₃ : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a ≫
          κ' = ρ := by
        refine hc b A _ _ _ fun v => (hi n _ (connectiveHo_pullback _ ((ht _ _).1 ?_))).1 ?_
        · exact ((t (Labels.{u} b)).isLE_of_iso g.symm 0).le
        · exact (Category.assoc _ _ _).trans ((congrArg ((c b v).app A ≫ ·)
            ((Category.assoc _ _ _).trans haκ)).trans (Category.assoc _ _ _).symm)
      exact congrArg (fun ρ => Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε n)) h₃.symm
  exact hP _ K θ hθ

end SatakeTheory.CoarseFunctor

end
