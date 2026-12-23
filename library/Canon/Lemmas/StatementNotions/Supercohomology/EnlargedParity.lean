import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Conjugation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Inner
import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedPassage

/-!
# The parity of enlarged contexts

Let endomorphisms `κ i` of order two commute strictly with all morphisms of a linear Gray category
`V`, while super vector spaces pass them by the parity.  Then the enlarged parity of `T` followed by
the conjugation by `κ` is the parity of the completed product of `T` and `V`.

## Main results

* `StatementNotions.KappaPassage.enlarged_map_parity`: this statement.
-/

open CategoryTheory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.GrayCategories (Conjugates Gauge Summand)
open FurtherProofs.MultifusionClassification (enlarged overMap restricted summands)

variable {ι : Type}

section Summands

variable {Y : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {i j : ι} {e e' : (SuperVec ℂ).1}

/-- The action of a morphism of the braided category on a whole object. -/
theorem actMap_whole (x : Y.toGrayCat.hom i j) (s : e ⟶ e') :
    actMap (summands.obj Y) (Summand.whole x) s = mapFun (Summand.wholeFun _) (actMap Y x s) :=
  (actMap_eq _ _ s).trans ((mapFun_tensorRight (Summand.inclusion.app Y.toGrayCat) x
    (cell ((Y.central.fn i).map s))).symm.trans (congrArg _ (actMap_eq Y x s).symm))

theorem half_whole_eq_actMap {x : Y.toGrayCat.hom i j} {s : e ⟶ e} (h : half Y e x = actMap Y x s) :
    half (summands.obj Y) e (Summand.whole x) = actMap (summands.obj Y) (Summand.whole x) s :=
  (IsPart.half_whole e x).trans ((congrArg _ h).trans (actMap_whole x s).symm)

variable {Φ : Y ⟶ Y}

theorem cell_compatIso_map_eq_one (h : cell (compatIso Φ i e).hom = 1) :
    cell (compatIso (summands.map Φ) i e).hom = 1 :=
  (cell_compatIso_map Φ i e).trans ((congrArg _ h).trans (map_one _))

theorem conjugates_summands_map {κ : ∀ i, Y.toGrayCat.hom i i}
    (h : Conjugates Y.toGrayCat κ Φ.functor) : Conjugates (summands.obj Y).toGrayCat
      (fun i => Summand.whole (κ i)) (summands.map Φ).functor :=
  h.summand

end Summands

variable {V : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {κ : ∀ i, V.toGrayCat.hom i i}
  (h : Conjugates V.toGrayCat κ (𝟙 _)) (hκ : ∀ (e : (SuperVec ℂ).1) (i : ι),
    half V e (κ i) = actMap V (κ i) ((parity ℂ).natIso.hom.app e))
  (T : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1)

include h hκ in
/-- The pairs `(1, κ i)` conjugate as the parity of the first factor does. -/
theorem conjugates_overMap : Conjugates (MultifusionClassification.over T V).toGrayCat
    (fun i => Pair.mk (D := restricted (𝟭 _) V) (T.toGrayCat.unit i) (κ i))
      (overMap ((CentralCat.twist (parity ℂ)).app T) (𝟙 V)).functor := by
  have h₁ : Conjugates (relativeProduct T (restricted (𝟭 _) V))
      (fun i => Pair.mk (T.toGrayCat.unit i) (κ i)) _ :=
    conjugates_relativeProduct T (D := restricted (𝟭 _) V) (θ := parity ℂ) h hκ
  have h₂ : spread (𝟭 (SuperVec ℂ).1).leftUnitor.symm (𝟙 V) =
      overIdentity (𝟙 (restricted (𝟭 _) V)) := spread_eq _ rfl fun i e => by
    refine (compat_spread _ (𝟙 V) i e).trans ?_
    rw [cell_compatIso_id, one_mul]
    exact (congrArg cell ((V.central.fn i).map_id _)).trans (cell_id _)
  rw [← h₂] at h₁
  exact @h₁

/-- The isomorphisms of the product of a morphism of the first factor with the second factor. -/
theorem cell_compatIso_overMap (Φ : T ⟶ T) (i : ι) (e : (SuperVec ℂ).1) :
    cell (compatIso (overMap Φ (𝟙 V)) i e).hom = 1 :=
  (liesOver_mapOver _ (overIdentity Φ) (𝟙 V) i e).eq (IsPairWord.one (congrArg₂ PairHom.mk
    (fst_endMap _ _ _) (snd_endMap _ _ _))) rfl (cell_compatIso_id V i e)

include hκ in
/-- Super vector spaces pass the pairs `(1, κ i)` by the parity. -/
theorem half_over (e : (SuperVec ℂ).1) (i : ι) :
    half (MultifusionClassification.over T V) e
        (Pair.mk (D := restricted (𝟭 _) V) (T.toGrayCat.unit i) (κ i)) =
      actMap (MultifusionClassification.over T V)
        (Pair.mk (D := restricted (𝟭 _) V) (T.toGrayCat.unit i) (κ i))
        ((parity ℂ).natIso.hom.app e) := by
  let Q : (relativeProduct T (restricted (𝟭 _) V)).hom i i := Pair.mk (T.toGrayCat.unit i) (κ i)
  have h : (V.toGrayCat.actRight (κ i)).obj ((V.central.fn i).obj e) =
    (V.toGrayCat.actLeft (κ i)).obj ((V.central.fn i).obj e) := ends_eq_of_cell (hκ e i)
  refine (word_productHalf T (D := restricted (𝟭 _) V) V.central e Q).eq
    ((((word_productMap T (D := restricted (𝟭 _) V) V.central i
      ((parity ℂ).natIso.hom.app e)).actRight Q).cast rfl ?_).congr
        (actMap_eq (MultifusionClassification.over T V) Q _).symm rfl rfl) (map_one _).symm
          ((hκ e i).trans (actMap_eq V (κ i) _))
  exact congrArg₂ PairHom.mk ((fst_actRight Q _).trans (fst_actLeft Q _).symm)
    ((snd_actRight Q _).trans (h.trans (snd_actLeft Q _).symm))

/-- **The enlarged parity**, followed by the conjugation by the endomorphisms of order two, is the
parity of the completed product. -/
theorem KappaPassage.enlarged_map_parity {F : FermionLines (SuperVec ℂ).1} {w : ℂ}
    (P : KappaPassage V F w) (h : Conjugates V.toGrayCat P.kappa (𝟙 _))
    (hκ : ∀ (e : (SuperVec ℂ).1) (i : ι), half V e (P.kappa i) =
      actMap V (P.kappa i) ((parity ℂ).natIso.hom.app e)) :
    (enlarged V).map ((CentralCat.twist (parity ℂ)).app T) ≫
        inner ((enlarged V).obj T) (.power (P.enlarge T).mul_self 1) =
      (CentralCat.twist (parity ℂ)).app ((enlarged V).obj T) := by
  have hg : (Gauge.power (P.enlarge T).mul_self 1).obj = (P.enlarge T).kappa := Gauge.power_one _
  refine comp_inner_eq_twist _ _ (parity ℂ) ?_ ?_
    (fun i e => cell_compatIso_map_eq_one (cell_compatIso_overMap T _ i e)) fun e i => ?_
  · rw [← Gauge.power_add, (funext fun _ => CharTwo.add_self_eq_zero 1 : (1 + 1 : ι → ZMod 2) = 0),
      Gauge.power_zero]
  · rw [hg]
    refine @conjugates_summands_map _ (MultifusionClassification.over T V) _ _ ?_
    exact conjugates_overMap h hκ T
  · rw [hg]
    exact half_whole_eq_actMap (Y := MultifusionClassification.over T V) (half_over hκ T e i)

end StatementNotions
