import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ModuleParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.DetectedCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.EqualArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.RanSheaves

/-!
# Sheaves over the Ran space with the crystals of a pushforward

Let `X` be a smooth proper connected curve and `B` the classifying stack of a reductive group.  Let
`K` be the sheaf on `B` spread over the Ran space that is pushed forward from the local systems and
comes from a module in one degree on an affine `S`.  A sheaf `G` there is isomorphic to `K` as soon
as, for each finite set of labels and each choice of irreducible representations, both have the same
crystal of maps from these representations, compatibly at one constant tuple.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_iso_of_crystals`: the isomorphism.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The labels with index `0` consist of one element. -/
abbrev uniqueLabels : Unique (Labels.{u} 0) where
  uniq _ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)

attribute [local instance] uniqueLabels

/-- The restriction to the tuples with given labels, at the constant tuples. -/
theorem sheafPullback_constantTuple {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))} {B B₀ : Prestack k}
    (β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)) (b : ℕ) :
    sheafPullback (spreadRange X B (Labels.{u} b)) ⋙
      sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) =
        sheafPullback (β ≫ spreadRange X B (Labels.{u} 0)) := by
  rw [← sheafPullback_comp, Category.assoc]
  exact congrArg (fun f => sheafPullback (β ≫ f))
    (spreadDiagonal_spreadRange X B fun _ => ⟨default, Subsingleton.elim _ _⟩)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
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
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  (hw : IsStronglyInitial w) {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hP : IsPerfectArtinStack B) (hL : IsPerfectArtinStack (localSystems X B))
  {L : Type u} {c : L → SheafClasses B} (hc : HasWeights B c) (hd : ∀ l, c l ∈ bundleClasses B)
  {l₀ : L} (h₀ : c l₀ = 1)
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B (Labels.{u} 0)).hom.left x.hom.left)
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

include hψ hη hP hL hc hd h₀ hw hN hβ in
/-- **Sheaves with the crystals of a pushforward of a module** in one degree. -/
theorem nonempty_iso_of_crystals {f : S ⟶ localSystems X B}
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
    (h : ∀ (b : ℕ) (l : Labels.{u} b → L), ∃ (E : qcohHo.obj (op (tuplesDeRham X (Labels.{u} b))))
      (a : (spreadFunctor X (c ∘ l)).obj E ⟶ (sheafPullback (spreadRange X B (Labels.{u} b))).obj K)
      (a' : (spreadFunctor X (c ∘ l)).obj E ⟶
        (sheafPullback (spreadRange X B (Labels.{u} b))).obj G)
      (p : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b =>
        default)).obj ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K)) ⟶ Q)
      (p' : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b =>
        default)).obj ((sheafPullback (spreadRange X B (Labels.{u} b))).obj G)) ⟶ Q),
      (∀ Z, Function.Bijective fun g : Z ⟶ E => (spreadFunctor X (c ∘ l)).map g ≫ a) ∧
        (∀ Z, Function.Bijective fun g : Z ⟶ E => (spreadFunctor X (c ∘ l)).map g ≫ a') ∧
          Arrow.mk p = Arrow.mk q ∧ Arrow.mk p' = Arrow.mk q' ∧
            (sheafPullback s).map ((sheafPullback
              (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a) ≫ p =
            (sheafPullback s).map ((sheafPullback
              (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a') ≫ p') :
    Nonempty (K ≅ G) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ∀ b : ℕ, sheafPullback (spreadRange X B (Labels.{u} b)) ⋙
      sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ≅
        sheafPullback (β ≫ spreadRange X B (Labels.{u} 0)),
    ∀ b, κ b = eqToIso (sheafPullback_constantTuple β b) := ⟨_, fun _ => rfl⟩
  choose E a a' p p' ha ha' hp hp' haa using h
  replace haa (b : ℕ) (l : Labels.{u} b → L) :
      (sheafPullback s).map ((sheafPullback
        (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map (a b l) ≫
          (κ b).hom.app K) ≫ q =
      (sheafPullback s).map ((sheafPullback
        (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map (a' b l) ≫
          (κ b).hom.app G) ≫ q' := by
    have h₁ := eq_map_eqToIso_comp (sheafPullback s) (sheafPullback_constantTuple β b) (hp b l)
    have h₂ := eq_map_eqToIso_comp (sheafPullback s) (sheafPullback_constantTuple β b) (hp' b l)
    rw [← hκ b] at h₁ h₂
    have := haa b l
    rw [h₁, h₂] at this
    simpa using this
  -- the sheaf `G` has the same universal property at the point
  have hq' : ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q' := by
    have sq := isPullback_constantTuple hβ (Labels.{u} 0)
    have hs : leftFibrations (x ≫ tuplesDiagonal X fun _ : Labels.{u} 0 => default).hom.left :=
      (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp
        (Hom.points_proj _) (point k).property
    have hp : HasPerfectFibres (spreadProj X B (Labels.{u} 0)) :=
      hasPerfectFibres_of_isPointwiseEquivalence hP (isDiscreteLeftFibration_nerveElements _ _)
        (isPointwiseEquivalence_entryValue X hη.2.1)
    choose θ hθ using fun l : Labels.{u} 0 → L => exists_keepsCouniversal_of_perfect
      (spreadClass_mem_dualisableClasses X fun i => bundleClasses_le _ (hd (l i))) hs sq.flip
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w.symm)) hp
    exact couniversal_of_detects (F := sheafPullback s)
      (fun f hf => isIso_of_weights hη.2.1 sq hc f hf) hq
      (fun l => couniversal_comp_iso (hθ l _ _ (ha 0 l)) ((κ 0).app K))
      (fun l => couniversal_comp_iso (hθ l _ _ (ha' 0 l)) ((κ 0).app G))
      fun l => map_comp_comp_congr _ (haa 0 l)
  obtain ⟨φ₀, hφ₀⟩ := (hq' _).2 q
  let ψ (b : ℕ) : (sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K) ⟶
        (sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
          ((sheafPullback (spreadRange X B (Labels.{u} b))).obj G) :=
    (κ b).hom.app K ≫ φ₀ ≫ (κ b).inv.app G
  refine nonempty_iso_of_constantTuple (fun T => ⟨(hψ T).choose⟩) β (Arrow.mk φ₀) fun b =>
    ⟨ψ b, ?_, liftsUniquely_of_module hψ hw hN hη hP hL hc hd h₀ hβ u hu (v b) (hv b) (a b) (ha b)
      (a' b) (ha' b) (ψ b) fun l => comp_conjugate (j := (κ b).app G) ((hq' _).1 ?_)⟩
  · rw [← mk_conjugate_eqToIso (sheafPullback_constantTuple β b) φ₀, ← hκ b]
  · simpa [hφ₀] using haa b l

end SatakeTheory.CoarseFunctor

end
