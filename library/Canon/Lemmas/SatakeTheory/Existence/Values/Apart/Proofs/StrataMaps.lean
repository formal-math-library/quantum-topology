import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.Gluing
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Rigidity

/-!
# Maps to crystals with bounds are seen on strata

Let finitely many loci be cut out in a prestack in groupoids, with affine complements.  A crystal
has no maps to the crystals with a bound at charts as soon as it has none to those that are
supported on one of the loci, and none to those on the intersection of the complements.

## Main results

* `SatakeTheory.eq_of_restrictOver`: maps to crystals that vanish on the loci.
* `SatakeTheory.subsingleton_hom_of_strata`: maps to crystals with a bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open Tori (AcyclicOver)

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {κ : Type*}
  {S O : κ → Set V.obj} (h : ∀ p, CutOut V (S p) (O p))
  (haff : ∀ (p : κ) {U : Prestack k} (t : U ⟶ deRham V), IsAffineMorphism (dgPointsMap
    (subprestackMap U (subprestack.preimage_closed (h p).deRhamSet_open_closed t))))

include haff in
/-- **Maps to sheaves that vanish on some loci** are determined where the complements meet. -/
theorem eq_of_restrictOver (s : Finset κ) {L : Set V.obj}
    (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L) {Q : Prestack k}
    {t : Q ⟶ deRham V} (hs : ∀ y, (∀ p ∈ s, (Hom.points t).app (op ⦋0⦌) y ∈ deRhamSet V (O p)) →
      (Hom.points t).app _ y ∈ deRhamSet V L) {F N : qcohHo.obj (op Q)}
    (hN : ∀ p ∈ s, AcyclicOver t (S p) N) {f g : F ⟶ N}
    (hfg : (restrictOver t hL).map f = (restrictOver t hL).map g) : f = g := by
  classical
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  induction s using Finset.induction generalizing Q with
  | empty =>
    have := Tori.isIso_subprestackMap (subprestack.preimage_closed hL t)
      (Set.eq_univ_of_forall fun y => hs y fun p hp => absurd hp (Finset.notMem_empty p))
    have := isEquivalence_sheafPullback_of_isIso
      (subprestackMap Q (subprestack.preimage_closed hL t))
    exact (restrictOver t hL).map_injective hfg
  | insert p s _ ih =>
    have hO := (h p).deRhamSet_open_closed
    refine (bijective_map_open (h p) (haff p t) (hN p (Finset.mem_insert_self p s)) F).1 ?_
    refine ih (t := subprestackMap Q (subprestack.preimage_closed hO t) ≫ t) (fun y hy => hs _ ?_)
      (fun q hq => acyclicOver_pullback (hN q (Finset.mem_insert_of_mem hq)) _) ?_
    · intro q hq
      obtain rfl | hq := Finset.mem_insert.1 hq
      · exact liesOver_subprestack hO y
      · exact hy q hq
    · have key : ∀ {D : Cat} {G G' : qcohHo.obj (op Q) ⥤ D}, G = G' → G.map f = G.map g →
          G'.map f = G'.map g := by
        rintro _ _ _ rfl e
        exact e
      exact key (sheafPullback_square (subprestack.change_ι hL t
        (subprestackMap Q (subprestack.preimage_closed hO t)))) (congrArg (sheafPullback
          (subprestack.change hL t (subprestackMap Q (subprestack.preimage_closed hO t)))).map hfg)

variable [Finite κ] {L : Set V.obj} (hL : ∀ {a b : V.obj}, (a ⟶ b) → a ∈ L → b ∈ L)
  (hOL : ∀ a, (∀ p, a ∈ O p) → a ∈ L)

include haff hOL in
/-- **Maps to crystals with a bound at charts** are seen on finitely many loci and where their
complements meet. -/
theorem subsingleton_hom_of_strata [IsAlgClosed k] {J : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}
    (hJ : ∀ N, HasChartBound (restrictPoints V (· ∈ L) hL) s N →
      Subsingleton (hoObj ((dmodPullback (restrictPointsι V (· ∈ L) hL)).app _ J) ⟶ hoObj N))
    (hS : ∀ p N, HasChartBound V s N → AcyclicOver (𝟙 V.deRham) (O p) (hoObj N) →
      Subsingleton (hoObj J ⟶ hoObj N)) {N : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : HasChartBound V s N) : Subsingleton (hoObj J ⟶ hoObj N) := by
  classical
  have := Fintype.ofFinite κ
  have hC := isStableCategory_qcoh V.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := fun m => additive_shiftFunctor_hoFunctor hC m
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  suffices key : ∀ (T : Finset κ) (N : hoFunctor.obj (QCoh V.deRham : SSet.{u + 1})),
      HasChartBound V s N.as.as → (∀ p ∉ T, AcyclicOver (𝟙 V.deRham) (S p) N) →
        ∀ f : hoObj J ⟶ N, f = 0 from ⟨fun f g =>
      (key Finset.univ (hoObj N) hN (fun p hp => absurd (Finset.mem_univ p) hp) f).trans
        (key Finset.univ (hoObj N) hN (fun p hp => absurd (Finset.mem_univ p) hp) g).symm⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    intro N hN hNS f
    let ι := restrictPointsι V (· ∈ L) hL
    have hs := hJ _ (hN.pullback ι fun b b' _ ⟨i⟩ => ⟨(ObjectProperty.ι (· ∈ L)).preimageIso i⟩)
    have hL' : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L := fun a b g ha =>
      hL (nerve.homEquiv (g.map (deRhamPoints V))) ha
    obtain ⟨e, he⟩ := exists_iso_deRham_restrictPoints hL hL'
    have key : ∀ F : qcohHo.obj (op V.deRham) ⥤ _,
        F = sheafPullback (deRhamMap ι) ⋙ sheafPullback e.inv →
          ∀ f g : hoObj J ⟶ N, F.map f = F.map g := by
      rintro _ rfl f g
      exact congrArg (sheafPullback e.inv).map (hs.elim _ _)
    exact eq_of_restrictOver h haff Finset.univ hL'
      (fun y hy => hOL _ fun p => hy p (Finset.mem_univ p))
      (fun p _ => hNS p (Finset.notMem_empty p)) (key _ ((congrArg sheafPullback
        ((Iso.eq_inv_comp e).2 he)).trans (sheafPullback_comp _ _)) f 0)
  | insert p T _ ih =>
    intro N hN hNT f
    obtain ⟨K, hK, rfl, h₁O, h₃S, h₁S, h₃O⟩ :=
      (h p).exists_triangle (𝟙 V.deRham) φ (fun _ => Iff.rfl) N
    have hb₁ : HasChartBound V s K.obj₁.as.as := hN.of_cutOut (h p) fun y hy n hv => by
      rcases hy with hy | hy
      · exact (h₁S y hy n).2 hv
      · exact h₁O y hy n
    have hb₃ : HasChartBound V s K.obj₃.as.as := hN.of_cutOut (h p) fun y hy n hv => by
      rcases hy with hy | hy
      · exact h₃S y hy n
      · exact (h₃O y hy n).2 hv
    have hf : f ≫ K.mor₂ = 0 := ih K.obj₃ hb₃ (fun q hq => by
      by_cases e : q = p
      · exact e ▸ h₃S
      · exact fun y hy n => (h p).homologyVanishes_of_subset (𝟙 _) K.obj₃.as.as
          (fun a b g => (h q).deRhamSet_closed _ _ (g.map (Hom.points (𝟙 _))))
          (fun z _ hzS m => h₃S z hzS m)
          (fun z hz hzO m => (h₃O z hzO m).2 (hNT q (by simp [e, hq]) z hz m)) hy n) _
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ K hK f hf
    exact (congrArg (· ≫ K.mor₁) ((hS p K.obj₁.as.as hb₁ h₁O).elim g 0)).trans zero_comp

end SatakeTheory

end
