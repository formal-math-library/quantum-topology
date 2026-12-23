import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.CommonParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SummandClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.CrystalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedSections

/-!
# Parts for the powers of one representation

Let `K` and `G` be sheaves on the prestack `B_Ran` spread over the Ran space of a curve `X`, where
`B` is the classifying stack of a reductive group.  Suppose that over every power of the curve the
two sheaves have one part for the families all of whose entries are a fixed representation `V₀`,
compatibly with maps of their values at one constant tuple to one sheaf.  By restriction to
diagonals they have one part for the families whose entries are powers of `V₀`, and so for the
families of summands of these powers: all families of irreducible representations if `V₀` is
faithful.

## Main results

* `SatakeTheory.CoarseFunctor.exists_keepsCouniversal_of_adjointable`: base change of parts.
* `SatakeTheory.CoarseFunctor.HaveCommonPart.of_diagonal`: families of powers.
* `SatakeTheory.CoarseFunctor.HaveCommonPart.of_isSummand`: families of summands.
* `SatakeTheory.CoarseFunctor.nonempty_iso_of_constantCrystals`: then `K` and `G` are isomorphic, if
  `K` comes from a module on an affine scheme over the local systems.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] uniqueLabels

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change of parts** along a left fibration with left adjoints of pullback. -/
theorem exists_keepsCouniversal_of_adjointable {Y D Y₀ D₀ : Prestack k} {p : Y ⟶ D} {p₀ : Y₀ ⟶ D₀}
    {s : D₀ ⟶ D} {t : Y₀ ⟶ Y} {c : SheafClasses Y} (hc : c ∈ dualisableClasses Y)
    (hs : IsUniversallyLeftAdjointable s) (hs' : SSet.leftFibrations s.hom.left)
    (hY : IsPullback t.hom.left p₀.hom.left p.hom.left s.hom.left) :
    ∃ θ : (sheafPullback p ⋙ tensorClass c) ⋙ sheafPullback t ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t c),
      ∀ V, KeepsCounits θ V := by
  have wY : t ≫ p = p₀ ≫ s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)
  obtain ⟨c', -, θ, hθ⟩ := exists_keepsCouniversal_twist hc (sheafPullback_square wY)
  exact ⟨θ, fun V => hθ V (keepsCouniversal_eqToIso (sheafPullback_square wY) fun M η hη =>
    bijective_push_of_adjointable hs hs' hY wY hη)⟩

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The maps from the point to the tuples of points are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_toTuples {J : Type u} [Finite J]
    (z : point k ⟶ tuplesDeRham X J) : IsUniversallyLeftAdjointable z := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h : IsUniversallyLeftAdjointable (toPoint (point k)) := by
    rw [toPoint_ext (toPoint (point k)) (𝟙 _)]
    exact LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      (isPointwiseEquivalence_id _)
  exact (isUniversallyLeftAdjointable_toSchemeDeRham (isSeparatedFiniteType_power X J)
    (z ≫ tuplesToPower X J) h).of_square (isPointwiseEquivalence_id _)
      (isPointwiseEquivalence_tuplesToPower X J) (Category.id_comp _)

omit [CharZero k] [IsProper X.hom] in
/-- The maps from the point to the tuples of points are left fibrations. -/
theorem leftFibrations_toTuples {J : Type u} (z : point k ⟶ tuplesDeRham X J) :
    SSet.leftFibrations z.hom.left :=
  (IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_nerveElements _ _)
    ((Hom.points_proj z).symm ▸ isDiscreteLeftFibration_point)).leftFibrations

variable {X} {B : Prestack k} {κ : Type u} [Unique κ] {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B κ}

/-- **Common parts restrict to diagonals.** -/
theorem HaveCommonPart.of_diagonal {J J' : Type u} [Fintype J] [Fintype J'] [Nonempty J]
    [Nonempty J'] [DecidableEq J] {φ : J' → J} (hφ : Function.Surjective φ)
    {v : J' → SheafClasses B} (hv : ∀ i, v i ∈ dualisableClasses B)
    {K G : qcohHo.obj (op (ranSpread X B))} {T : Prestack k} {s : T ⟶ B₀}
    {q q' : Arrow (qcohHo.obj (op T))}
    (h : HaveCommonPart (spreadFunctor X v) ((sheafPullback (spreadRange X B J')).obj K)
      ((sheafPullback (spreadRange X B J')).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J' => default) ⋙ sheafPullback s) q q') :
    HaveCommonPart (spreadFunctor X fun j => ∏ i with φ i = j, v i)
      ((sheafPullback (spreadRange X B J)).obj K) ((sheafPullback (spreadRange X B J)).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ⋙ sheafPullback s) q q' := by
  have hl : IsUniversallyLeftAdjointable (tuplesDiagonal X φ) :=
    isUniversallyLeftAdjointable_tuplesDiagonal X
      (AsSmall.up.map (⟨φ, hφ⟩ : (⟨J'⟩ : FiniteSurjections.{u}) ⟶ ⟨J⟩))
  obtain ⟨θ, hθ⟩ := exists_keepsCouniversal_of_adjointable
    (spreadClass_mem_dualisableClasses X hv) hl
    (isDiscreteLeftFibration_tuplesDiagonal X φ).leftFibrations
    (isPullback_spreadDiagonal X B hφ)
  have e : sheafPullback (β ≫ spreadDiagonal X B fun _ : J' => default) =
      sheafPullback (spreadDiagonal X B φ) ⋙
        sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) := by
    rw [← sheafPullback_comp, Category.assoc, ← spreadDiagonal_comp]
    rfl
  rw [e, Functor.assoc] at h
  have h' := h.map (hθ _) (hθ _)
  have hr (K : qcohHo.obj (op (ranSpread X B))) :
      (sheafPullback (spreadDiagonal X B φ)).obj ((sheafPullback (spreadRange X B J')).obj K) =
        (sheafPullback (spreadRange X B J)).obj K := by
    rw [← spreadDiagonal_spreadRange X B hφ, sheafPullback_comp]
    rfl
  rw [hr, hr, pullbackClass_spreadDiagonal_spreadClass] at h'
  exact h'

/-- A surjection from a set of labels with given numbers of elements over each label. -/
theorem exists_labels_card {J : Type u} [Fintype J] [Nonempty J] [DecidableEq J] {m : J → ℕ}
    (hm : ∀ j, 0 < m j) : ∃ (b : ℕ) (φ : Labels.{u} b → J), Function.Surjective φ ∧
      ∀ j, ({i | φ i = j} : Finset (Labels.{u} b)).card = m j := by
  have : Nonempty (Σ j, Fin (m j)) := ‹Nonempty J›.map fun j => ⟨j, ⟨0, hm j⟩⟩
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Σ j, Fin (m j)))
  let e : Labels.{u} b ≃ Σ j, Fin (m j) := Equiv.ulift.trans (Fintype.equivFinOfCardEq hb).symm
  refine ⟨b, fun i => (e i).1, fun j => ⟨e.symm ⟨j, ⟨0, hm j⟩⟩, by simp⟩, fun j => ?_⟩
  rw [← Fintype.card_subtype, ← Fintype.card_fin (m j)]
  exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype j))

section Module

variable [IsAlgClosed k] [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  (hL : IsPerfectArtinStack (localSystems X B)) {f : S ⟶ localSystems X B}
  {M : qcohHo.obj (op (localSystems X B))} {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  (u : (sheafPullback f).obj M ⟶ N)
  (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)
  {x : point k ⟶ tuplesDeRham X κ} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)

include hψ hw hL hN hu hβ

/-- **Common parts pass to summands**, for the pushforward of a module in one degree. -/
theorem HaveCommonPart.of_isSummand {J : Type u} [Fintype J] [Nonempty J]
    {c d : J → SheafClasses B} (hcd : ∀ j, IsSummand (c j) (d j))
    (hd : ∀ j, d j ∈ bundleClasses B) {V G : qcohHo.obj (op (spreadPrestack X B J))}
    (v : (sheafPullback (restrictToTuple X B J)).obj V ⟶ (sheafPullback (forgetTuple X B J)).obj M)
    (hv : ∀ Z, Function.Bijective
      fun g : Z ⟶ V => (sheafPullback (restrictToTuple X B J)).map g ≫ v) {T : Prestack k}
    {s : T ⟶ B₀} {q q' : Arrow (qcohHo.obj (op T))}
    (hq : ∀ {Q} (p : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B
      fun _ : J => default)).obj V) ⟶ Q), Arrow.mk p = q →
        ∀ Z, Function.Injective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ p)
    (h : HaveCommonPart (spreadFunctor X d) V G
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ⋙ sheafPullback s) q q') :
    HaveCommonPart (spreadFunctor X c) V G
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ⋙ sheafPullback s) q q' := by
  obtain ⟨r⟩ := (isSummand_spreadClass X hcd).nonempty_retract_tensorClass
  obtain ⟨θ, hθ⟩ := exists_keepsCouniversal_of_adjointable
    (spreadClass_mem_dualisableClasses X fun j => bundleClasses_le _ (hd j))
    (isUniversallyLeftAdjointable_toTuples X (x ≫ tuplesDiagonal X fun _ : J => default))
    (leftFibrations_toTuples X _) (isPullback_constantTuple hβ J)
  have : IsIdempotentComplete (qcohHo.obj (op (tuplesDeRham X J))) :=
    Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
  refine .of_retract (r.map ((Functor.whiskeringLeft _ _ _).obj (sheafPullback (spreadProj X B J))))
    (hθ V) (fun {E} a ha e e' he => ?_) hq h
  obtain ⟨e₁, he₁⟩ := exists_couniversal_restrictToTuple X v hv _ a ha
  have h₁ := (endomorphisms_bundle hψ hw hN u hu hL.1.2.1 (pullbackClass_mem_bundleClasses _
    (spreadClass_mem_bundleClasses X hd)) e₁ he₁ (s := 𝟙 _)
      (MorphismProperty.rlp_of_isIso _ (𝟙 (tuplesDeRham X J).points))
        (x ≫ tuplesDiagonal X fun _ : J => default)).2
  have key (F : _ ⥤ qcohHo.obj (op (tuplesDeRham X J))) (hF : F = 𝟭 _)
      (h : ∀ g g' : F.obj E ⟶ F.obj E,
        (sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default)).map g =
          (sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default)).map g' → g = g') :
      e = e' := by
    subst hF
    exact h e e' he
  exact key _ (sheafPullback_id _) h₁

/-- **Parts for all families** of summands of powers of one representation, from the constant
families. -/
theorem haveCommonPart_of_constant {J : Type u} [Fintype J] [Nonempty J] {c₀ : SheafClasses B}
    (hc₀ : c₀ ∈ bundleClasses B) {c : J → SheafClasses B}
    (hc : ∀ j, ∃ n, 0 < n ∧ IsSummand (c j) (c₀ ^ n)) {K G : qcohHo.obj (op (ranSpread X B))}
    (v : (sheafPullback (restrictToTuple X B J)).obj ((sheafPullback (spreadRange X B J)).obj K) ⟶
      (sheafPullback (forgetTuple X B J)).obj M)
    (hv : ∀ Z, Function.Bijective fun g : Z ⟶ (sheafPullback (spreadRange X B J)).obj K =>
      (sheafPullback (restrictToTuple X B J)).map g ≫ v) {T : Prestack k}
    {s : T ⟶ B₀} {q q' : Arrow (qcohHo.obj (op T))}
    (hq : ∀ {Q} (p : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B
      fun _ : J => default)).obj ((sheafPullback (spreadRange X B J)).obj K)) ⟶ Q), Arrow.mk p = q →
        ∀ Z, Function.Injective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ p)
    (h : ∀ b : ℕ, HaveCommonPart (spreadFunctor X fun _ : Labels.{u} b => c₀)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ⋙ sheafPullback s)
      q q') :
    HaveCommonPart (spreadFunctor X c) ((sheafPullback (spreadRange X B J)).obj K)
      ((sheafPullback (spreadRange X B J)).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ⋙ sheafPullback s) q q' := by
  classical
  choose n hn hcn using hc
  obtain ⟨b, p, hp, hp'⟩ := exists_labels_card hn
  have h₁ := (h b).of_diagonal hp fun _ => bundleClasses_le _ hc₀
  refine HaveCommonPart.of_isSummand hψ hw hL hN u hu hβ (fun j => ?_)
    (fun j => prod_mem fun i _ => hc₀) v hv hq h₁
  rw [Finset.prod_const, hp']
  exact hcn j

end Module

omit [IsProper X.hom] in
/-- Maps to a restriction to the tuples with given labels, at the constant tuples. -/
theorem injective_of_constantTuple {β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)} (b : ℕ)
    {T : Prestack k} {s : T ⟶ B₀} {K : qcohHo.obj (op (ranSpread X B))} {Q Q' : qcohHo.obj (op T)}
    {q : (sheafPullback s).obj ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj K) ⟶ Q}
    (hq : ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q)
    {r : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B
      fun _ : Labels.{u} b => default)).obj
        ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K)) ⟶ Q'}
    (hr : Arrow.mk r = Arrow.mk q) (Z) :
    Function.Injective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ r := by
  obtain ⟨_, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 hr
  have key {F F' : qcohHo.obj (op (ranSpread X B)) ⥤ qcohHo.obj (op B₀)} (i : F ≅ F')
      {r : (sheafPullback s).obj (F.obj K) ⟶ Q'} {q : (sheafPullback s).obj (F'.obj K) ⟶ Q'}
      (h : r = (sheafPullback s).map (i.hom.app K) ≫ q)
      (hq : ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q) (Z) :
      Function.Injective fun g : Z ⟶ F.obj K => (sheafPullback s).map g ≫ r := fun g g' hg => by
    subst h
    exact (cancel_mono (i.hom.app K)).1 ((hq Z).1 (by simpa using hg))
  exact key _ (eq_map_eqToIso_comp (sheafPullback s) (sheafPullback_constantTuple β b) hr) hq Z

section Labels

variable [IsAlgClosed k] [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) (hP : IsPerfectArtinStack B)
  (hL : IsPerfectArtinStack (localSystems X B)) {L : Type u} {c : L → SheafClasses B}
  (hc : HasWeights B c) (hd : ∀ l, c l ∈ bundleClasses B) {l₀ : L} (h₀ : c l₀ = 1)
  {c₀ : SheafClasses B} (hc₀ : c₀ ∈ bundleClasses B)
  (hs : ∀ l, ∃ n, 0 < n ∧ IsSummand (c l) (c₀ ^ n))
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)}
  {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B (Labels.{u} 0)).hom.left x.hom.left)

include hψ hw hη hP hL hc hd h₀ hc₀ hs hN hβ

/-- **Sheaves over the Ran space with the crystals of a pushforward of a module** for one faithful
representation are isomorphic. -/
theorem nonempty_iso_of_constantCrystals {f : S ⟶ localSystems X B}
    {M : qcohHo.obj (op (localSystems X B))} (u : (sheafPullback f).obj M ⟶ N)
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)
    {K G : qcohHo.obj (op (ranSpread X B))}
    (v : ∀ b, (sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K) ⟶
        (sheafPullback (forgetTuple X B (Labels.{u} b))).obj M)
    (hv : ∀ b Z, Function.Bijective
      fun g : Z ⟶ _ => (sheafPullback (restrictToTuple X B (Labels.{u} b))).map g ≫ v b)
    {T : Prestack k} {s : T ⟶ B₀} {Q : qcohHo.obj (op T)}
    (q : (sheafPullback s).obj
      ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj K) ⟶ Q)
    (hq : ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q)
    (q' : (sheafPullback s).obj
      ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj G) ⟶ Q)
    (h : ∀ b : ℕ, HaveCommonPart (spreadFunctor X fun _ : Labels.{u} b => c₀)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ⋙ sheafPullback s)
      (Arrow.mk q) (Arrow.mk q')) : Nonempty (K ≅ G) := by
  refine nonempty_iso_of_crystals hψ hw hN hη hP hL hc hd h₀ hβ u hu v hv q hq q' fun b l => ?_
  obtain ⟨E, a, a', Q', r, r', ha, ha', hr, hr', haa⟩ := haveCommonPart_of_constant hψ hw hL hN u hu
    hβ hc₀ (c := c ∘ l) (fun j => hs (l j)) (v b) (hv b)
      (fun _ hr => injective_of_constantTuple b hq hr) h
  obtain ⟨_, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 hr
  exact ⟨E, a, a', r, r', ha, ha', hr, hr', haa⟩

end Labels

end SatakeTheory.CoarseFunctor

end
