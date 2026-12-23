/-
Resolutions by alternating Čech complexes.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapAugmentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Splitting

/-!
# Resolutions by alternating Čech complexes

Let a functor assign to each object `M` a diagram indexed by the finite subsets of a finite set,
with an isomorphism from `M` to the value at the empty set: restrict a module to the intersections
of the members of a cover and extend it again.  The total complexes of these diagrams are
functorial resolutions of complexes, and every additive functor `H` that inverts the transition
maps along one index carries the resolution to a quasi-isomorphism.  If the values at non-empty
subsets have such an index for every `H`, the resolution of a resolution is therefore carried to a
quasi-isomorphism by every additive functor.

## Main definitions and results

* `FurtherTheory.PushforwardAdjunction.resolve`: the map from a complex to its resolution.
* `FurtherTheory.PushforwardAdjunction.quasiIso_map_resolve`: one index is enough.
* `FurtherTheory.PushforwardAdjunction.quasiIso_map_resolve_total`: resolutions are adapted to every
  additive functor.
-/

universe w v v' u u'

open CategoryTheory Limits AlternatingCech

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {E : Type u} [Category.{v} E] [Abelian E]
  (Φ : E ⥤ Finset ι ⥤ E) [Φ.Additive] (η : 𝟭 E ⟶ Φ ⋙ (evaluation (Finset ι) E).obj ∅)

/-- The map from a complex to the value of its diagram at the empty set. -/
def toEmpty (K : CochainComplex E ℤ) : K ⟶ ((system Φ).obj K).obj ∅ where
  f n := η.app (K.X n)
  comm' _ _ _ := (η.naturality (K.d _ _)).symm

/-- The map from a complex to the total complex of its diagram. -/
def resolve : 𝟭 (CochainComplex E ℤ) ⟶ totalOn Φ (isUpperFamily_nonemptyFamily ι) where
  app K := toEmpty Φ η K ≫ augmentation ((system Φ).obj K)
  naturality K L f := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (toEmpty Φ η K ≫ ·)
      (augmentation_naturality ((system Φ).map f)).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ augmentation _) ?_).trans
      (Category.assoc _ _ _))
    exact HomologicalComplex.hom_ext _ _ fun n ↦ η.naturality (f.f n)

variable {B : Type u'} [Category.{v'} B] [Abelian B] (H : E ⥤ B) [H.Additive]
  [∀ M, IsIso (H.map (η.app M))]

/-- **An additive functor that inverts the transition maps along one index carries the map to the
total complex to a quasi-isomorphism.** -/
theorem quasiIso_map_resolve (K : CochainComplex E ℤ) (j : ι)
    (hj : ∀ n s, IsIso (H.map ((Φ.obj (K.X n)).map (homOfLE (Finset.subset_insert j s))))) :
    QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app K)) := by
  let G := (system Φ).obj K
  have h₁ : IsIso ((H.mapHomologicalComplex (.up ℤ)).map (toEmpty Φ η K)) := by
    have (n : ℤ) : IsIso (((H.mapHomologicalComplex (.up ℤ)).map (toEmpty Φ η K)).f n) :=
      inferInstanceAs (IsIso (H.map (η.app (K.X n))))
    exact HomologicalComplex.Hom.isIso_of_components _
  have (s : Finset ι) : IsIso (FinsetComplex.trans (G ⋙ H.mapHomologicalComplex (.up ℤ))
      (Finset.subset_insert j s)) := by
    have (n : ℤ) : IsIso ((FinsetComplex.trans (G ⋙ H.mapHomologicalComplex (.up ℤ))
      (Finset.subset_insert j s)).f n) := hj n s
    exact HomologicalComplex.Hom.isIso_of_components _
  have : QuasiIso (augmentation (G ⋙ H.mapHomologicalComplex (.up ℤ))) :=
    (inferInstance : QuasiIso (contractionEquiv (G ⋙ H.mapHomologicalComplex (.up ℤ)) j).hom)
  have : QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map (augmentation G)) := by
    rw [← quasiIso_iff_comp_right _
      (mapTotalIso H (isUpperFamily_nonemptyFamily ι) G).hom, map_augmentation_mapTotalIso]
    infer_instance
  have h : (resolve Φ η).app K = toEmpty Φ η K ≫ augmentation G := rfl
  rw [h, Functor.map_comp]
  infer_instance

omit [Fintype ι] [∀ M, IsIso (H.map (η.app M))] in
/-- Total complexes of the diagrams of degreewise split sequences are short exact after an additive
functor. -/
theorem shortExact_map_totalOn_of_splitting {S : ShortComplex (CochainComplex E ℤ)}
    (hS : ∀ n, (S.map (HomologicalComplex.eval E (ComplexShape.up ℤ) n)).Splitting)
    {U : Finset (Finset ι)} (hU : IsUpperFamily U) :
    (S.map (totalOn Φ hU ⋙ H.mapHomologicalComplex (.up ℤ))).ShortExact := by
  let σ (s : Finset ι) (p : ℤ) := (hS p).map (Φ ⋙ (evaluation (Finset ι) E).obj s)
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact ((totalSplitting hU (w := (S.map (totalOn Φ hU)).zero) (fun s p ↦ (σ s p).r)
    (fun s p ↦ (σ s p).s) (fun s p ↦ (σ s p).f_r) (fun s p ↦ (σ s p).s_g)
    (fun s p ↦ (σ s p).id) n).map H).shortExact

omit [∀ M, IsIso (H.map (η.app M))] in
/-- That an additive functor carries the map to the total complex to a quasi-isomorphism passes to
degreewise split extensions. -/
theorem quasiIso_map_resolve_of_splitting {S : ShortComplex (CochainComplex E ℤ)}
    (hS : ∀ n, (S.map (HomologicalComplex.eval E (ComplexShape.up ℤ) n)).Splitting)
    (h₁ : QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app S.X₁)))
    (h₃ : QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app S.X₃))) :
    QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app S.X₂)) :=
  quasiIso_τ₂_of_shortExact
    (S.mapNatTrans (Functor.whiskerRight (resolve Φ η) (H.mapHomologicalComplex (.up ℤ))))
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ((hS n).map H).shortExact)
    (shortExact_map_totalOn_of_splitting Φ H hS (isUpperFamily_nonemptyFamily ι)) h₁ h₃

/-- **Resolutions are adapted to every additive functor** that inverts the map to the value at the
empty set, if at every non-empty subset some index has invertible transition maps. -/
theorem quasiIso_map_resolve_total {U : Finset (Finset ι)} (hU : IsUpperFamily U)
    (G : Finset ι ⥤ CochainComplex E ℤ)
    (hG : ∀ s ∈ U, ∃ j, ∀ n t,
      IsIso ((Φ.obj ((G.obj s).X n)).map (homOfLE (Finset.subset_insert j t)))) :
    QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app (total G hU))) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have hz : IsZero (total G hU) := (IsZero.iff_id_eq_zero _).2
        (HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s hs ↦ absurd hs (Finset.notMem_empty s))
      have h₁ : IsZero ((H.mapHomologicalComplex (.up ℤ)).obj (total G hU)) :=
        Functor.map_isZero _ hz
      have h₂ : IsZero ((H.mapHomologicalComplex (.up ℤ)).obj
          ((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj (total G hU))) :=
        Functor.map_isZero _ (Functor.map_isZero _ hz)
      have : IsIso ((H.mapHomologicalComplex (.up ℤ)).map ((resolve Φ η).app (total G hU))) :=
        ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
      infer_instance
    · obtain ⟨s, hs, hmin⟩ := U.exists_min_image Finset.card hne
      refine quasiIso_map_resolve_of_splitting Φ η H (S := levelSequence G hU hmin)
        (levelSplitting G hU hs hmin) ?_ ?_
      · exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hs) (isUpperFamily_erase hU hmin)
          (fun t ht ↦ hG t (Finset.mem_of_mem_erase ht)) rfl
      · obtain ⟨j, hj⟩ := hG s hs
        exact quasiIso_map_resolve Φ η H _ j fun p t ↦
          have := hj (p + ((1 : ℤ) - s.card)) t
          inferInstanceAs (IsIso (H.map ((Φ.obj ((G.obj s).X (p + ((1 : ℤ) - s.card)))).map
            (homOfLE (Finset.subset_insert j t)))))

end FurtherTheory.PushforwardAdjunction

end
