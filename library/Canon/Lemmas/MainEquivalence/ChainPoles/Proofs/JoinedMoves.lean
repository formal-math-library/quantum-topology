import Canon.Lemmas.MainEquivalence.ChainPoles.JoinedBounds
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.MovesNear
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NearParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VanishingJoins
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.WindowSupport

/-!
# Moves at the points where a join does not vanish

A join of crystals of one label, one at each label, is the product of crystals of one label where
the labels are disjoint, and where labels agree these are the values at tensor products.  So if the
crystals of one label do not vanish only at chains whose moves are bounded, with bounds that are
additive in tensor products, then near each point the moves of a chain at which the join does not
vanish are bounded by the sum over the labels at this point.

## Main results

* `MainEquivalence.exists_part_not_vanishesAt`: parts of chains at which a class does not vanish.
* `MainEquivalence.exists_step_not_vanishesAt`: steps at disjoint labels.
* `MainEquivalence.IsMoveNear.of_isValueJoin`: the moves at points where joins do not vanish.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra SSet InfinityCat
  LanglandsStatement LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke
open DerivedGeometry.Prestack (pullbackClass)
open LanglandsTheory hiding pointDisc
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour labelMap Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (pointDisc IsNearPart isNearPart_toOutputIdentity isNearPart_toStep
  isParallel_identifyApart isUnaryMap_identifyApart identifyApart identifyStep)
open SatakeTheory.PointFibre (allPunctured)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ τ : FactorisationOperation.{u + 1}} {hρ : IsParallel ρ} {hσ : IsParallel σ}
  {hτ : IsParallel τ} {R : CommAlgCat.{u} k} (hR : IsField R) {x : testScheme R ⟶ X}
  {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H}

include hR

include hσ in
omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The moves near a label of the image of a chain over an operation. -/
theorem isMoveNear_localTransport_iff {o : ρ ⟶ σ} (ho : IsNearPart o) {b : (localFibre hL ρ).obj}
    {i : Label σ} :
    IsMoveNear hL x i ((localTransport hL o).obj b) t ↔ IsMoveNear hL x (labelMap o i) b t :=
  (isMoveNear_iff hL hR
    ⟨fun h => ho.mem_range _ ⟨_, ⟨_, rfl⟩, h⟩, fun h => ho.mem_inputsBelow _ h _⟩
    ho.isParallel.not_precedes hσ.isHecke
      (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o b) i).symm

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The moves near a label of the image of a chain with a frame. -/
theorem isMoveNear_firstTransport_iff {o : ρ ⟶ σ} (ho : IsNearPart o)
    {b : (firstChains hL hρ).obj} {i : Label σ} :
    IsMoveNear hL x i ((firstTransport hL hρ hσ o).obj b).1 t ↔
      IsMoveNear hL x (labelMap o i) b.1 t :=
  (iff_of_eq (congrArg (IsMoveNear hL x i · t) (obj_elementsTransport_fst _ _ b))).trans
    (isMoveNear_localTransport_iff (hσ := hσ) hR ho)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The moves near a label do not change along maps that fix the algebra. -/
theorem isMoveNear_iff_of_hom (hσ : IsParallel σ) {a b : (localFibre hL σ).obj} {f : a ⟶ b}
    (hf : ∃ e, (localFibre hL σ).p.map f = eqToHom e) {i : Label σ} :
    IsMoveNear hL x i a t ↔ IsMoveNear hL x i b t := by
  obtain ⟨e, he⟩ := hf
  have h := isMoveNear_iff hL (o := 𝟙 σ) (t := t) hR ⟨fun {_ j} _ =>
    ⟨j, FactorisationOperation.labelMap_id j⟩, fun ha _ => ⟨ha.1, _, trivial, rfl, ha.2⟩⟩
    hσ.not_precedes hσ.isHecke (isMapOver_of_fibreHom hL f e he) i
  rwa [FactorisationOperation.labelMap_id] at h

/-- **Parts of chains at which a class does not vanish**: a class that agrees with it on a common
part with all steps does not vanish at a chain with the same moves. -/
theorem exists_part_not_vanishesAt (hH : IsReductive k H) {o : ρ ⟶ σ} {o' : ρ ⟶ τ}
    (ho : ReachesSteps o) (ho' : IsNearPart o') {s s'}
    (hs : pullbackClass (pointTransport hL o) s = pullbackClass (pointTransport hL o') s')
    {a : (firstChains hL hσ).obj} (ha : ¬ VanishesAt (firstClass hL hσ s) a)
    (hl : a.1 ∈ (labelledPoints hL σ).locus (Setoid.ker (labelMap o))
      ((colour ρ).cluster.comap (labelMap o))) {i : Label σ} (hi : IsMoveNear hL x i a.1 t) :
    ∃ c : (firstChains hL hτ).obj, (firstChains hL hτ).p.obj c = (firstChains hL hσ).p.obj a ∧
      ¬ VanishesAt (firstClass hL hτ s') c ∧
        ∀ j, labelMap o' j = labelMap o i → IsMoveNear hL x j c.1 t := by
  have hρ := ho'.isParallel
  obtain ⟨b, ψ, hψ⟩ := exists_hom_firstTransport hL hH hρ hσ ho hl
  have := BunPicard.isIso_of_isHomLift_id (firstChains hL hσ) ψ
    (R := (firstChains hL hσ).p.obj a)
  have hb := IsHomLift.domain_eq (firstChains hL hσ).p (𝟙 ((firstChains hL hσ).p.obj a)) ψ
  refine ⟨(firstTransport hL hρ hτ o').obj b, ((firstTransport hL hρ hτ o').w_obj b).trans
    (((firstTransport hL hρ hσ o).w_obj b).symm.trans hb), ?_, fun j hj => ?_⟩
  · rw [← vanishesAt_firstTransport_iff hρ hτ, ← hs, vanishesAt_firstTransport_iff hρ hσ]
    exact fun h => ha (h.of_hom (inv ψ))
  · rw [isMoveNear_firstTransport_iff hR ho', hj,
      ← isMoveNear_firstTransport_iff hR (hσ := hσ) (.of_reachesSteps hρ ho)]
    refine (isMoveNear_iff_of_hom hR hσ (f := ψ.1) ⟨hb, ?_⟩).2 hi
    exact (IsHomLift.fac' (firstChains hL hσ).p (𝟙 ((firstChains hL hσ).p.obj a)) ψ).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

variable {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] [InnerFibration (automorphicFamily.proj k H X)]

/-- **Steps at disjoint labels**: where their join does not vanish, no step does. -/
theorem exists_step_not_vanishesAt (hH : IsReductive k H) {l : ℕ} {y z : TwistedHo k H X}
    {θ : y ⟶ z} (hθ : (twistedIndex k H X).IsStronglyCocartesian (separateSteps l) θ)
    (hy : (twistedIndex k H X).obj y = steps (l + 1))
    (hz : (twistedIndex k H X).obj z = FactorisationOperad.single ⟨l, ⊥, true⟩)
    (hσ : IsParallel (colourIdentity (FactorisationOperad.single ⟨l, ⊥, true⟩) (0 : Fin 1)))
    (j : Fin (l + 1)) (hτ : IsParallel (colourIdentity (steps (l + 1)) j))
    {a : (firstChains hL hσ).obj} (e : (firstChains hL hσ).p.obj a ≅ CommAlgCat.of k K)
    (ha : ¬ VanishesAt (firstClass hL hσ (crystalClass hL hz (0 : Fin 1))) a)
    (hj : IsMoveNear hL x j a.1 t) :
    ∃ c : (firstChains hL hτ).obj, (firstChains hL hτ).p.obj c = (firstChains hL hσ).p.obj a ∧
      ¬ VanishesAt (firstClass hL hτ (crystalClass hL hy j)) c ∧
        IsMoveNear hL x (0 : Fin 1) c.1 t := by
  have hρ := isParallel_apartSteps.{u} l
  let T := firstTransport hL hρ hσ (toOutputIdentity (0 : Fin 1) (separateSteps l))
  have hT : CoversLocus T Set.univ := coversLocus_firstTransport hL hρ hσ
    (fun i => ⟨i, labelMap_toOutputPart (apartSteps.{u} l) i⟩)
      (coversLocus_toOutputIdentity hL hH l)
  have : IsReduced ((firstChains hL hσ).p.obj a) :=
    isReduced_of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1
  have : Nontrivial ((firstChains hL hσ).p.obj a) := e.hom.hom.toRingHom.domain_nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((firstChains hL hσ).p.obj a)) := inferInstance
  obtain ⟨b, m, hm, q, -⟩ := hT.exists_smooth a trivial inferInstance p
  have : Nontrivial ((firstChains hL hσ).p.obj (T.obj b)) := q.nontrivial
  obtain ⟨χ⟩ := nonempty_hom_of_smooth m e hm
  obtain ⟨d, i, e', hi⟩ := exists_hom_of_obj_hom χ
  refine ⟨(firstTransport hL hρ hτ (toStep l j)).obj d,
    ((firstTransport hL hρ hτ (toStep l j)).w_obj d).trans ((T.w_obj d).symm.trans e'.symm),
    fun h => ha ?_, ?_⟩
  · refine VanishesAt.of_hom ((vanishesAt_firstTransport_iff hρ hσ).1 ?_) i
    refine (congrArg (VanishesAt · d) (firstClass_join hH (f := separateSteps l)
      (c := (0 : Fin 1)) (positionMap_separateSteps l) (joinsApart_toOutputPart
        (ρ := apartSteps l) (eq_of_meets_apartSteps l)) hθ hy hz hρ)).mpr ?_
    exact VanishesAt.prod (i := j) ((vanishesAt_firstTransport_iff hρ hτ).2 h)
  · refine (isMoveNear_firstTransport_iff hR (hσ := hτ) (isNearPart_toStep l j)).2 ?_
    refine (congrArg (IsMoveNear hL x · d.1 t) (labelMap_toStep l j _)).mpr ?_
    exact (isMoveNear_firstTransport_iff hR (hσ := hσ) (isNearPart_toOutputIdentity hρ)).1
      ((isMoveNear_iff_of_hom hR hσ (f := i.1) ⟨e', hi⟩).1 hj)

variable (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {S : Type*}
  [AddCommMonoid S] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (twistedIndex k H X)} {Q : S → C → Prop}
  (hQ : ∀ {a b : S} {V W : C}, Q a V → Q b W → Q (a + b) (V ⊗ W)) {P : S → Prop}

open Classical in
include hA hQ in
/-- **The moves at the points where a join does not vanish**: if a move has a property for each
bound of the values of one label that do not vanish where it is a move, it has the property for the
sum of the bounds at the labels near which it is a move. -/
theorem IsMoveNear.of_isValueJoin (hH : IsReductive k H)
    (hF : ∀ (m : S) (V : C), Q m V → ∀ a : (firstChains hL (isParallel_identity 0)).obj,
      Nonempty ((firstChains hL (isParallel_identity 0)).p.obj a ≅ CommAlgCat.of k K) →
        ¬ VanishesAt (firstClass hL (isParallel_identity 0)
          (crystalClass hL (F.obj_toFunctor V) (alone (heckeColour.{u} 0)))) a →
            IsMoveNear hL x (0 : Fin 1) a.1 t → P m) {n : ℕ} {m : Fin (n + 1) → S}
    {V : Fin (n + 1) → C} (hV : ∀ i, Q (m i) (V i)) {z : TwistedHo k H X}
    (hJ : F.IsValueJoin V (joinSteps n (Equiv.refl _)) z)
    {a : (firstChains hL (isParallel_identity n)).obj}
    (e : (firstChains hL (isParallel_identity n)).p.obj a ≅ CommAlgCat.of k K)
    (ha : ¬ VanishesAt (firstClass hL (isParallel_identity n)
      (crystalClass hL hJ.obj_eq (alone (heckeColour.{u} n)))) a) {i : Fin (n + 1)}
    (hi : IsMoveNear hL x i a.1 t) :
    P (∑ j with (firstLabels hL (isParallel_identity n)).point j a =
      (firstLabels hL (isParallel_identity n)).point i a, m j) := by
  have hP := hasTuples_automorphicFamily hH hA
  let y := firstLabels hL (isParallel_identity n)
  have ha' : IsField ((firstChains hL (isParallel_identity n)).p.obj a) :=
    (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K)
  let S : Setoid (Fin (n + 1)) := Setoid.ker fun i => y.point i a
  obtain ⟨l, q, ι, hq, hι, hqι⟩ := exists_surjective_injective fun i => (Quotient.mk S i).out
  have hqS : ∀ i j, q i = q j ↔ y.point i a = y.point j a := fun i j => by
    rw [← hι.eq_iff, hqι, hqι]
    exact Quotient.out_inj.trans Quotient.eq
  obtain ⟨w, ζ, hζ⟩ := hP.hasImages (identifyApart hq).hom z hJ.obj_eq
  have hw := IsHomLift.codomain_eq (twistedIndex k H X) (identifyApart hq).hom ζ
  obtain ⟨W, hW, hW'⟩ := hJ.exists_separate_of_add hP hQ hV hq hζ
  obtain ⟨U, hU⟩ := OneLabelFunctor.exists_isValueTuple (F := F) hP W
  obtain ⟨T, t', ht'⟩ := hP.hasImages (joinSteps l (Equiv.refl _)) U hU.1
  obtain ⟨ζ', hζ'⟩ := hW' ⟨U, t', hU, ht'⟩
  -- the join at disjoint labels
  obtain ⟨b, hb, hb₀, hb₁⟩ := exists_part_not_vanishesAt hR hH (hτ := isParallel_colourIdentity
      (FactorisationOperad.single ⟨l, ⊥, true⟩) (0 : Fin 1) rfl) (o := identifyStep hq)
    ((isUnaryMap_identifyApart hq).reachesSteps_toInputIdentity rfl)
    (isNearPart_toOutputIdentity (isParallel_identifyApart hq))
    (pullbackClass_crystalClass_alone hL hH hA rfl hζ hJ.obj_eq hw).symm ha
    ⟨fun i j hij => (hqS i j).1 hij, fun i j hij =>
      liesOffGraphs_of_ne ha' fun h => hij ((hqS i j).2 h)⟩ hi
  -- the step at the label
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_step_not_vanishesAt hR hH (isStronglyCocartesian_comp ht' hζ'
    rfl) hU.1 hw _ (q i) (isParallel_colourIdentity (steps (l + 1)) (q i) rfl)
      (eqToIso hb ≪≫ e) hb₀ (hb₁ (q i) rfl)
  -- the step alone
  obtain ⟨π, hπ⟩ := hU.2 (q i)
  obtain ⟨d, hd, hd₀, hd₁⟩ := exists_part_not_vanishesAt hR hH (hτ := isParallel_identity 0)
    (reachesSteps_memberStep l (q i))
    (.of_reachesSteps (isParallel_memberOperation l (q i)) (reachesSteps_aloneStep l (q i)))
    (pullbackClass_toMember hL hH hA (S := steps (l + 1)) (q i) hπ hU.1 (F.obj_toFunctor _)) hc₀
      ⟨fun i j _ => by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        rfl, fun _ _ hij => absurd trivial hij⟩ hc₁
  have h := hF _ _ (hW (q i)) d ⟨eqToIso (hd.trans (hc.trans hb)) ≪≫ e⟩ hd₀ (hd₁ (0 : Fin 1)
    (Subsingleton.elim (α := Fin 1) _ _))
  exact (congrArg (fun s : Finset _ => P (∑ j ∈ s, m j))
    (Finset.filter_congr fun j _ => hqS j i)).mp h

end MainEquivalence

end
