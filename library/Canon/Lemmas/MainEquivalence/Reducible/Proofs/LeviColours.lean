import Canon.Lemmas.MainEquivalence.Reducible.LeviFiltration
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExactValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.GeneratedAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows

/-!
# Compact generators from a Levi subgroup

Let `P` be a group with a map to a reductive group `M`, such that every representation of `P` that
is not zero contains one of `M` that is not zero, as a parabolic subgroup with its Levi subgroup.
Let `F` be a prestack over the `P`-local systems on a smooth projective curve that is affine over
the local systems of some reductive group.  Compact generators of the sheaves on the local systems
of `M` pull back to compact generators of the sheaves on `F`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_isAffineMorphism`: pullbacks along affine maps detect zero.
* `SatakeTheory.MainEquivalence.IsColour.subsingleton_of_levi`: maps out of colours.
* `SatakeTheory.MainEquivalence.compactGenerators_of_levi`: the generators.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The objects whose images under an exact functor have no maps to `Z` are closed under
extensions. -/
theorem isClosedUnderExtensions_subsingleton_hom {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D)
    (hF : ∀ S : ShortComplex C, S.ShortExact → ∃ δ : F.obj S.X₃ ⟶ (F.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang D) (Z : D) :
    ObjectProperty.IsClosedUnderExtensions fun M => Subsingleton (F.obj M ⟶ Z) where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨δ, hδ⟩ := hF S hS
    have h₀ (a : F.obj S.X₂ ⟶ Z) : a = 0 := by
      obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hδ a (h₁.elim _ _)
      exact hb.trans ((congrArg _ (h₃.elim b 0)).trans comp_zero)
    exact ⟨fun a b => (h₀ a).trans (h₀ b).symm⟩

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullbacks along an affine map detect zero sheaves.** -/
theorem isZero_of_isAffineMorphism {W A : Prestack k} {g : W ⟶ A}
    (hg : IsAffineMorphism (Hom.points g)) {Z : qcohHo.obj (op W)}
    (h : ∀ N, Subsingleton ((sheafPullback g).obj N ⟶ Z)) : IsZero Z := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  let i := pathReplacement.incl g
  let q := pathReplacement.proj g
  let s : pathReplacement g ⟶ W := fibreProduct.snd (𝟙 A) g
  have hi : (sheafPullback i).IsEquivalence :=
    isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_incl g)
  let K := hoToColours hm (pathReplacement g)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let K' := hoToColours hm A
  have : K'.IsEquivalence := isEquivalence_underlyingToColours _
  let Z' := (sheafPullback s).obj Z
  have hZ : (sheafPullback i).obj Z' = Z := by
    have := congrArg (fun F => F.obj Z) ((sheafPullback_comp i s).symm.trans
      (congrArg sheafPullback (pathReplacement.incl_snd g)))
    exact this.trans (congrArg (fun F => F.obj Z) (sheafPullback_id W))
  have hq := pathReplacement.leftFibrations_points g
  have ha : IsAffineMorphism (Hom.points q) :=
    isAffineMorphism_points_of_dgPointsMap _ ((isAffineMorphism_pathReplacement_iff g).2 hg)
  have hd : PullbackDetects hm q := .of_isAffineMorphism (a := 𝟙 _) (b := 𝟙 _) hq ha
    (IsPullback.id_horiz (Hom.points q))
  have h0 : IsZero (K.obj Z') := hd _ fun N => by
    have e : (pullbackColourMap hm q).obj N ≅ K.obj ((sheafPullback q).obj (K'.objPreimage N)) :=
      (pullbackColourMap hm q).mapIso (K'.objObjPreimageIso N).symm ≪≫
        ((hoToColoursSquare hm q).app _).symm
    refine e.homFromEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := K.map_surjective a
    obtain ⟨b, rfl⟩ := K.map_surjective b
    refine congrArg K.map ((sheafPullback i).map_injective ?_)
    have e' : (sheafPullback i).obj ((sheafPullback q).obj (K'.objPreimage N)) =
        (sheafPullback g).obj (K'.objPreimage N) := congrArg (fun F => F.obj (K'.objPreimage N))
      ((sheafPullback_comp i q).symm.trans (congrArg sheafPullback (pathReplacement.incl_proj g)))
    have := h (K'.objPreimage N)
    rw [← e', ← hZ] at this
    exact this.elim _ _
  exact hZ ▸ isZero_sheafPullback i (.of_full_of_faithful_of_isZero K _ h0)

/-- **Pullback of the class of a representation** along an induced map. -/
theorem isRepresentationClass_restrictRep {A A' : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing A'] [HopfAlgebra k A'] {Z Z' : Prestack k} {π : A →ₐc[k] A'}
    {η : classifyingPoints k A ⟶ Z.obj} {η' : classifyingPoints k A' ⟶ Z'.obj} {f : Z' ⟶ Z}
    (hf : IsInducedClassifyingMap π η' η f) {V : FDComod.{u, u} k A} {c : SheafClasses Z}
    (h : IsRepresentationClass η (degreeZero V) c) :
    IsRepresentationClass η' (degreeZero (restrictRep π V)) (pullbackClass f c) :=
  h.pullbackClass hf

variable {T BP BM : Prestack k} {ι : Type u} [Fintype ι] {P M : Type u} [CommRing P]
  [HopfAlgebra k P] [Algebra.FiniteType k P] [CommRing M] [HopfAlgebra k M]
  {η : classifyingPoints k P ⟶ BP.obj} {η' : classifyingPoints k M ⟶ BM.obj} {π : M →ₐc[k] P}
  {p : BP ⟶ BM} (hη : IsClassifyingStack k P η) (hη' : IsClassifyingStack k M η')
  (hp : IsInducedClassifyingMap π η η' p)
  (hπ : ∀ V : FDComod.{u, u} k P, Nontrivial V →
    ∃ (U : FDComod.{u, u} k M) (i : restrictRep π U ⟶ V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U)

include hη hη' hp hπ

/-- **Maps out of products of values** of representations of `P` vanish if they do for those of
`M`. -/
theorem subsingleton_values_of_levi (f : ι → (T ⟶ BP)) {A Z : qcohHo.obj (op T)}
    (h : ∀ w : ι → SheafClasses BM, Subsingleton
      ((tensorClass (∏ j, pullbackClass (f j) (pullbackClass p (w j)))).obj A ⟶ Z))
    {v : ι → SheafClasses BP} (hv : ∀ i, ∃ V, IsRepresentationClass η (degreeZero V) (v i)) :
    Subsingleton ((tensorClass (∏ j, pullbackClass (f j) (v j))).obj A ⟶ Z) := by
  classical
  suffices hs : ∀ (s : Finset ι) (v : ι → SheafClasses BP),
      (∀ i ∈ s, ∃ V, IsRepresentationClass η (degreeZero V) (v i)) →
      (∀ i ∉ s, ∃ w, pullbackClass p w = v i) →
        Subsingleton ((tensorClass (∏ j, pullbackClass (f j) (v j))).obj A ⟶ Z) from
    hs Finset.univ v (fun i _ => hv i) fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    choose w hw using fun i => hv i (Finset.notMem_empty i)
    simpa only [hw] using h w
  | insert i s hi ih =>
    intro v hv hv'
    obtain ⟨V, hV⟩ := hv i (Finset.mem_insert_self i s)
    obtain ⟨Φ, hΦ, -, hΦV⟩ := exists_exactValues f A v i hη
    let Q : ObjectProperty (Comod.{u, u, u} k P) := fun V => Subsingleton (Φ.obj V ⟶ Z)
    have : Q.IsClosedUnderIsomorphisms :=
      ⟨fun e hM => (Φ.mapIso e).homFromEquiv.subsingleton_congr.1 hM⟩
    have : Q.IsClosedUnderExtensions := isClosedUnderExtensions_subsingleton_hom Φ hΦ Z
    have hQ : Q V.toComod := _root_.MainEquivalence.prop_of_restrictRep hπ Q (fun U => by
      obtain ⟨d, hd, -⟩ := exists_isRepresentationClass hη'
      obtain ⟨e⟩ := hΦV (restrictRep π U) _
        (isRepresentationClass_restrictRep hp (hd (degreeZero U)))
      refine e.homFromEquiv.subsingleton_congr.1 (ih _ (fun j hj => ?_) fun j hj => ?_)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hv j (Finset.mem_insert_of_mem hj)
      · by_cases hj' : j = i
        · subst hj'
          exact ⟨d (degreeZero U), by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hj']
          exact hv' j (by simp [hj, hj'])) V
    obtain ⟨e⟩ := hΦV V _ hV
    rw [Function.update_eq_self] at e
    exact e.homFromEquiv.subsingleton_congr.2 hQ

variable {X : Over (Spec (CommRingCat.of k))}

omit hη hη' hp hπ [Algebra.FiniteType k P] in
/-- Maps out of a colour. -/
theorem IsColour.subsingleton_iff {σ : prod T (schemeDeRham X) ⟶ BP} {v : ι → SheafClasses BP}
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E : qcohHo.obj (op T)} (h : IsColour σ v N E)
    (Z : qcohHo.obj (op T)) : Subsingleton (E ⟶ Z) ↔ Subsingleton
      ((valuesFunctor σ v).obj N ⟶ (sheafPullback (prod.fst T (tuplesDeRham X ι))).obj Z) :=
  have ⟨_, hθ⟩ := h
  (Equiv.ofBijective _ (hθ Z)).subsingleton_congr

omit hη hη' hp hπ [Algebra.FiniteType k P] in
/-- Colours after a map of values. -/
theorem isColour_comp_iff {σ : prod T (schemeDeRham X) ⟶ BP} {v : ι → SheafClasses BM}
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {E : qcohHo.obj (op T)} :
    IsColour (σ ≫ p) v N E ↔ IsColour σ (fun i => pullbackClass p (v i)) N E := by
  rw [IsColour, valuesFunctor, valuesClass_comp, IsColour]

/-- **Colours of representations of `P`** have no maps to a sheaf if those of `M` have none. -/
theorem IsColour.subsingleton_of_levi [IsProper X.hom] {σ : prod T (schemeDeRham X) ⟶ BP}
    {N : qcohHo.obj (op (tuplesDeRham X ι))} {Z : qcohHo.obj (op T)}
    (h : ∀ w E, IsColour (σ ≫ p) w N E → Subsingleton (E ⟶ Z)) {v : ι → SheafClasses BP}
    (hv : ∀ i, ∃ V, IsRepresentationClass η (degreeZero V) (v i)) {E : qcohHo.obj (op T)}
    (hE : IsColour σ v N E) : Subsingleton (E ⟶ Z) := by
  refine (hE.subsingleton_iff Z).2 ?_
  rw [valuesFunctor, Functor.comp_obj, valuesClass]
  refine subsingleton_values_of_levi hη hη' hp hπ _ (fun w => ?_) hv
  obtain ⟨E', hE'⟩ := exists_isColour (σ ≫ p) w N
  have := (hE'.subsingleton_iff Z).1 (h w E' hE')
  rwa [valuesFunctor, Functor.comp_obj, valuesClass_comp, valuesClass] at this

omit hη hη' hp hπ [Algebra.FiniteType k P] [CharZero k] in
/-- The local systems of a family, after a map of values. -/
theorem prodMap_comp_universalMap (r : T ⟶ localSystems X BP) :
    prod.map (r ≫ localSystemsMap X p) (𝟙 (schemeDeRham X)) ≫ universalMap X BM =
      (prod.map r (𝟙 _) ≫ universalMap X BP) ≫ p := by
  rw [Category.assoc, ← prodMap_localSystemsMap_universal, ← Category.assoc, Prestack.prod.map_map,
    Category.comp_id]

variable [IsAlgClosed k] (X) [IsSmoothProjectiveCurve X.hom] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {BA : Prestack k}
  {ζ : classifyingPoints k A ⟶ BA.obj} (hA : HopfAlgebra.IsReductive k A)
  (hζ : IsClassifyingStack k A ζ) {φ : A →ₐc[k] P} {f : BP ⟶ BA}
  (hf : IsInducedClassifyingMap φ η ζ f) {F : Prestack k} (r : F ⟶ localSystems X BP)
  (ha : IsAffineMorphism (Hom.points (r ≫ localSystemsMap X f)))

include hA hζ hf ha

/-- **Pullbacks from the local systems of `M` detect zero sheaves.** -/
theorem isZero_of_levi {Z : StableHomotopy (isStableCategory_qcoh F)}
    (hZ : ∀ N, Subsingleton ((sheafPullback (r ≫ localSystemsMap X p)).obj N ⟶ Z)) : IsZero Z := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k A := hA.1
  let g := r ≫ localSystemsMap X f
  have hL : IsPerfectArtinStack (localSystems X BA) :=
    LanglandsSpectral.isPerfectArtinStack_localSystems hA hζ
  have hF := qcoh_perfect_of_isAffineMorphism_pathReplacement g
    ((isAffineMorphism_pathReplacement_iff g).2 ha) hL
  have := quasicategory_qcoh F
  have := quasicategory_qcoh (localSystems X BA)
  have : (sheafPullback g).IsLeftAdjoint := isLeftAdjoint_hoFunctor_map hL.2.1.isPresentable
    hF.1.isPresentable (preservesSmallColimits_underlyingPullback_field g)
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback g)
  obtain ⟨L, V, x, l₀, hV, h₀, -, hc⟩ := exists_hasWeights_of_simples hA hζ
  have h : IsZero ((sheafPullback g).rightAdjoint.obj Z) :=
    isZero_of_colours X hζ hL hc h₀ fun m l N => by
      obtain ⟨E, hE⟩ := exists_isColour (universalMap X BA) ((fun l => toSkeleton (x l)) ∘ l) N
      refine (hE.subsingleton_iff _).1 ((adj.homEquiv E Z).subsingleton_congr.1 ?_)
      have hE' := hE.pullback g
      rw [prodMap_comp_universalMap, isColour_comp_iff] at hE'
      refine hE'.subsingleton_of_levi hη hη' hp hπ (fun w E₁ h₁ => ?_) fun j =>
        ⟨_, isRepresentationClass_restrictRep hf (hV (l j)).2⟩
      obtain ⟨E₂, h₂⟩ := exists_isColour (universalMap X BM) w N
      have h₂' := h₂.pullback (r ≫ localSystemsMap X p)
      rw [prodMap_comp_universalMap] at h₂'
      exact (h₁.subsingleton_iff Z).2 ((h₂'.subsingleton_iff Z).1 (hZ E₂))
  exact isZero_of_isAffineMorphism ha fun N =>
    (adj.homEquiv N Z).subsingleton_congr.2 ⟨fun a b => h.eq_of_tgt a b⟩

/-- **Compact generators from a Levi subgroup**: compact generators of the sheaves on the local
systems of `M` pull back to compact generators. -/
theorem compactGenerators_of_levi [ConnectedSpace (PrimeSpectrum M)]
    (hM : HopfAlgebra.IsReductive k M) {I : Type*}
    {E : I → StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (hE : ∀ i, factorsFiniteSums.{u} _ (E i))
    (hdet : ∀ Z, (∀ i, Subsingleton (E i ⟶ Z)) → IsZero Z) :
    (∀ i, factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh F))
      ((sheafPullback (r ≫ localSystemsMap X p)).obj (E i))) ∧
    ∀ Z : StableHomotopy (isStableCategory_qcoh F),
      (∀ i, Subsingleton ((sheafPullback (r ≫ localSystemsMap X p)).obj (E i) ⟶ Z)) → IsZero Z := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k A := hA.1
  have : Algebra.Smooth k M := hM.1
  let g := r ≫ localSystemsMap X p
  have hL : IsPerfectArtinStack (localSystems X BM) :=
    LanglandsSpectral.isPerfectArtinStack_localSystems hM hη'
  have hF := qcoh_perfect_of_isAffineMorphism_pathReplacement (r ≫ localSystemsMap X f)
    ((isAffineMorphism_pathReplacement_iff _).2 ha)
    (LanglandsSpectral.isPerfectArtinStack_localSystems hA hζ)
  have := quasicategory_qcoh F
  have := quasicategory_qcoh (localSystems X BM)
  have : (sheafPullback g).IsLeftAdjoint := isLeftAdjoint_hoFunctor_map hL.2.1.isPresentable
    hF.1.isPresentable (preservesSmallColimits_underlyingPullback_field g)
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback g)
  refine ⟨fun i => (StableHomotopy.isCardinalCompact_iff.{u, u + 1} (hC := isStableCategory_qcoh F)
    (isCocomplete_qcoh _) ((underlyingPullback g).app _ (E i).as.as)).1 ((hF.2 _).2
      (isDualisable_underlyingPullback g ((hL.2.2 _).1 ?_))), fun Z hZ => ?_⟩
  · exact (StableHomotopy.isCardinalCompact_iff.{u, u + 1} (hC := isStableCategory_qcoh _)
      (isCocomplete_qcoh _) (E i).as.as).2 (hE i)
  · have h : IsZero ((sheafPullback g).rightAdjoint.obj Z) :=
      hdet _ fun i => (adj.homEquiv (E i) Z).subsingleton_congr.1 (hZ i)
    exact isZero_of_levi hη hη' hp hπ X hA hζ hf r ha fun N =>
      (adj.homEquiv N Z).subsingleton_congr.2 ⟨fun a b => h.eq_of_tgt a b⟩

end SatakeTheory.MainEquivalence
