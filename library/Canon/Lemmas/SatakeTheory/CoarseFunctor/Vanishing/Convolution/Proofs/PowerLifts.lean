import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PulledPushes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.CompactPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedLifts

/-!
# Lifts of internal homomorphisms from tensor powers

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Let a compact sheaf on the framed bundles near `x` and one more point come from bundles without a
frame.  Then couniversal arrows over pairs of tuples give lifts of the internal homomorphisms from
the tensor powers of its pushforward, and the permutations of the factors lift as well.

## Main results

* `SatakeTheory.CoarseFunctor.naturalAlong_colourLift`,
  `SatakeTheory.CoarseFunctor.homEquiv_colourLift_comp`: permutations of tuples.
* `SatakeTheory.CoarseFunctor.exists_powerLift`: tensor powers.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory TensorPullback
  LanglandsStatement
open DerivedGeometry.Prestack (algebraPoints isStableCategory_qcoh IsPerfectArtinStack)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open BraidRep (tensorPow)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

section Squares

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) {J I : Type u}
  [Finite J] [Nonempty J] [Finite I] [Nonempty I]

theorem map_relabel_forgetPoint (φ : J → I) :
    (framedSpreads x e he).map (relabel x φ) ≫ forgetPoint x e he (.tuples X J) =
      forgetPoint x e he (.tuples X I) ≫ (spreads X W).map (SubsetFamily.relabel φ) :=
  (map_forgetTo e he (relabel x φ) SubsetFamily.union.snd).trans
    (forgetTo_map e he (A := tuples x I) SubsetFamily.union.snd (SubsetFamily.relabel φ)).symm

attribute [local instance] Hom.monoid Hom.commMonoid

variable {x} in
theorem comp_toAll_of_comp_eq {A A' : FramedFamily x} {v : A ⊗ A' ⟶ A ⊗ A'} {r : A ⟶ A}
    {r' : A' ⟶ A'} (h : v ≫ fst A A' = fst A A' ≫ r) (h' : v ≫ snd A A' = snd A A' ≫ r')
    (hr : r ≫ toAll A = toAll A) (hr' : r' ≫ toAll A' = toAll A') :
    v ≫ toAll (A ⊗ A') = toAll (A ⊗ A') := by
  change v ≫ ((fst _ _ ≫ toAll _) * (snd _ _ ≫ toAll _)) =
    (fst _ _ ≫ toAll _) * (snd _ _ ≫ toAll _)
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, h, h', Category.assoc, Category.assoc,
    hr, hr']

end Squares

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {hH : HopfAlgebra.IsReductive k H} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} {hη : IsClassifyingStack k H η}
  {hL : IsPerfectArtinStack (localSystems X B)} {Q : Type u} [Finite Q] [Nonempty Q] {κ : Type*}
  {J : κ → Type u} [∀ j, Finite (J j)] [∀ j, Nonempty (J j)] {𝒞 : Type*} [Category* 𝒞]
  {M : 𝒞 ⥤ ColoursQCoh hm ((spreads X B).obj (.ofKind ⊤))}
  {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  {i : N ⋙ toColours hm _ ≅ M ⋙ (colourPullbacks hm).map (forgetAll x _ _)}

open FramedConvolution

section Maps

variable {C C' : ColoursQCoh hm ((spreads X B).obj (.tuples X Q))} {L R L' R' : 𝒞 ⥤ 𝒞} {adj : L ⊣ R}
  {adj' : L' ⊣ R'} {θ : TupleArrows hm B (fun j => Option (J j)) M C R}
  {θ' : TupleArrows hm B (fun j => Option (J j)) M C' R'}
  {c c' : ColoursQCoh hm ((framedBundles x η).obj (tuples x Q))} {hc : factorsFiniteSums.{u} _ c}
  {hc' : factorsFiniteSums.{u} _ c'}
  {κ₁ : c ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).obj C} [IsIso κ₁]
  {κ₁' : c' ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).obj C'} [IsIso κ₁']

/-- The lifts are natural along permutations of the entries. -/
theorem naturalAlong_colourLift (hθ : θ.IsSymmetric) {j : κ}
    {b : ColoursQCoh hm ((framedBundles x η).obj (tuples x (J j)))} (r : Equiv.Perm (J j))
    (f : b ⟶ ((framedPullbacks hm _ _).map (relabel x r)).obj b) :
    (colourLift hH hη hL θ hc κ₁ adj i).NaturalAlong ⟨j, b⟩ ((hasPush_tuples b).pushMap
      (hasPush_tuples b) (relabel x r) (relabel_comp_toAll x r.surjective) f) := by
  have ht : tuples x Q ◁ relabel x r ≫ fst _ _ = fst _ _ ≫ 𝟙 _ :=
    (whiskerLeft_fst _ _).trans (Category.comp_id _).symm
  have ht₁ : tuples x Q ◁ relabel x r ≫ snd _ _ = snd _ _ ≫ relabel x r := whiskerLeft_snd _ _
  exact (hasPush_tuples c).naturalAlong_homLift (F := framedPullbacks hm _ _)
    (fun _ => hasPush_tuples) (fun _ => tensorProductIsBinaryProduct _ _) (fun _ => rfl) adj
    (isNaturalAlong_framedArrows hθ r ht ht₁ (relabel_comp_toAll x r.surjective)
      (comp_toAll_of_comp_eq ht ht₁ (Category.id_comp _) (relabel_comp_toAll x r.surjective))) f

/-- Permutations of the tuple of the sheaf. -/
theorem homEquiv_colourLift_comp {s : Equiv.Perm Q}
    {g : C ⟶ ((colourPullbacks hm).map ((spreads X B).map (SubsetFamily.relabel s))).obj C'} {F : 𝒞}
    {ρ : R'.obj F ⟶ R.obj F} (hρ : θ.IsCompatibleWith θ' s g ρ)
    {f : c ⟶ ((framedPullbacks hm _ _).map (relabel x s)).obj c'}
    {p : (framedBundles x η).obj (tuples x Q) ⟶ (spreads X B).obj (.tuples X Q)}
    {hp : forgetPoint x _ _ (.tuples X Q) ≫ (spreads X B).map (SubsetFamily.relabel s) = p}
    {hp' : (framedBundles x η).map (relabel x s) ≫ forgetPoint x _ _ (.tuples X Q) = p}
    (hf : f ≫ ((colourPullbacks hm).map ((framedBundles x η).map (relabel x s))).map κ₁' ≫
      ((colourPullbacks hm).comp hp').hom.app C' =
        κ₁ ≫ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).map g ≫
          ((colourPullbacks hm).comp hp).hom.app C') (w)
    (j : Σ j, ColoursQCoh hm ((framedBundles x η).obj (tuples x (J j))))
    (m : tuplePush j.2 ⟶ N.obj (R'.obj F)) :
    (colourLift hH hη hL θ hc κ₁ adj i).homEquiv j F (m ≫ N.map ρ) =
      (hasPush_tuples c).pushMap (hasPush_tuples c') (relabel x s) w f ▷ _ ≫
        (colourLift hH hη hL θ' hc' κ₁' adj' i).homEquiv j F m := by
  have ht (j : κ) : relabel x s ▷ tuples x (J j) ≫ fst _ _ = fst _ _ ≫ relabel x s :=
    whiskerRight_fst _ _
  have ht₁ (j : κ) : relabel x s ▷ tuples x (J j) ≫ snd _ _ = snd _ _ ≫ 𝟙 _ :=
    (whiskerRight_snd _ _).trans (Category.comp_id _).symm
  exact (hasPush_tuples c).homEquiv_homLift_comp (F := framedPullbacks hm _ _)
    (fun _ => hasPush_tuples) (fun _ => tensorProductIsBinaryProduct _ _) (fun _ => rfl) adj
    (hasPush_tuples c') adj' w (isCompatible_framedArrows hρ hp hp' hf ht ht₁ fun j =>
      comp_toAll_of_comp_eq (ht j) (ht₁ j) (relabel_comp_toAll x s.surjective)
        (Category.id_comp _)) j m

end Maps

variable (hH hη hL i) {C : ColoursQCoh hm ((spreads X B).obj (.tuples X Q))} {L R : 𝒞 ⥤ 𝒞}
  (adj : L ⊣ R) {θ : TupleArrows hm B (fun j => Option (J j)) M C R} (hθ : θ.IsSymmetric)
  (hθ' : ∀ (s : Equiv.Perm Q) f F, ∃ ρ, θ.IsCompatibleWith θ s (F := F) f ρ) {K : Type u}
  [Finite K] [Unique K] {c : ColoursQCoh hm ((framedBundles x η).obj (tuples x K))}
  (hc : factorsFiniteSums.{u} _ c) {a : ColoursQCoh hm ((spreads X B).obj (.tuples X K))}
  (κ₁ : c ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X K))).obj a) [IsIso κ₁]
  {n : ℕ} (φ : Fin n ≃ Q) (u : (tensorTuple fun j => ((colourPullbacks hm).map
    ((spreads X B).map (SubsetFamily.relabel fun _ : K => φ j))).obj a) ≅ C)

include hH hη hL i adj hθ hθ' hc κ₁ φ u in
/-- **Internal homomorphisms from tensor powers lift**, with the permutations of the factors. -/
theorem exists_powerLift : ∃ H : HomLift (fun i : Σ j, ColoursQCoh hm
      ((framedBundles x η).obj (tuples x (J j))) => tuplePush i.2) N (tensorPow (tuplePush c) n),
    H.left = L ∧ H.LiftsPerm ∧ ∀ (j : κ) (b : ColoursQCoh hm ((framedBundles x η).obj
      (tuples x (J j)))) (r : Equiv.Perm (J j)) (f : b ⟶ ((framedPullbacks hm _ _).map
        (relabel x r)).obj b), H.NaturalAlong ⟨j, b⟩ ((hasPush_tuples b).pushMap
          (hasPush_tuples b) (relabel x r) (relabel_comp_toAll x r.surjective) f) := by
  obtain ⟨c', κ', hκ', hc', he⟩ := (hasPush_tuples c).exists_pulledPower (F := colourPullbacks hm)
    (G := framedBundles x η) (existsUnique_comp_relabel_const x K φ) (prod_relabel_const x K φ)
      (fun j => (map_relabel_forgetPoint x _ _ _).symm) κ₁ u
  obtain ⟨e, he⟩ := he (hasPush_tuples c')
  obtain ⟨v⟩ := hc'
  have hc'' : factorsFiniteSums.{u} _ c' := (factorsFiniteSums.{u} _).prop_of_iso v.symm
    (factorsFiniteSums_tensorTuple hη hH hL hc φ)
  let H₀ := colourLift hH hη hL θ hc'' κ' adj i
  refine ⟨H₀.ofIso e, rfl, H₀.liftsPerm_ofIso e fun σ F => ?_, fun j b r f =>
    (naturalAlong_colourLift hθ r f).ofIso e⟩
  let σ' : Equiv.Perm Q := (φ.symm.trans σ.symm).trans φ
  have h₀ (j : Fin n) : σ' (φ j) = φ (σ.symm j) := congrArg (φ ∘ σ.symm) (φ.symm_apply_apply j)
  have hs (j : Fin n) : relabel x σ' ≫ relabel x (fun _ : K => φ j) =
      relabel x fun _ : K => φ (σ.symm j) :=
    congrArg (FramedFamily.relabel x) (funext fun _ => h₀ j)
  have hr (j : Fin n) : (spreads X B).map (SubsetFamily.relabel σ') ≫
      (spreads X B).map (SubsetFamily.relabel fun _ : K => φ j) =
        (spreads X B).map (SubsetFamily.relabel fun _ : K => φ (σ.symm j)) :=
    ((spreads X B).map_comp _ _).symm.trans
      (congrArg (fun t => (spreads X B).map (SubsetFamily.relabel t)) (funext fun _ => h₀ j))
  obtain ⟨w, f, g, hf, hg⟩ := he σ hs hr (map_relabel_forgetPoint x _ _ σ') rfl
  obtain ⟨ρ, hρ⟩ := hθ' σ' g F
  exact ⟨ρ, fun j m => hf ▸ homEquiv_colourLift_comp hρ hg w j m⟩

end SatakeTheory.CoarseFunctor

end
