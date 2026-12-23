import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleEndomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PartMaps

/-!
# Sheaves with the parts of a pushforward of a module

Let `X` be a smooth proper connected curve, `B` the classifying stack of a reductive group, and `M`
the pushforward to the local systems of a module in one degree on an affine `S`.  Let `V` be the
pushforward of `M` to the spread prestack `B_{X^J}`, and `G` a sheaf there with the same parts at
the representations.  Then a map of the values of `V` and `G` at one constant tuple that is
compatible with these parts comes from exactly one map, an isomorphism.

## Main results

* `SatakeTheory.CoarseFunctor.liftsUniquely_of_module`: the isomorphism.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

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
  (hw : IsStronglyInitial w) {Y : Prestack k} {f : S ⟶ Y} {M : qcohHo.obj (op Y)}
  {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  (u : (sheafPullback f).obj M ⟶ N)
  (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)

include hψ hw hN hu in
/-- **Endomorphisms of the maps from a vector bundle** to a pushforward of a module in one degree,
on powers of a curve. -/
theorem endomorphisms_bundle (hY : HasAffineDiagonal Y.proj) {T : Prestack k}
    {c : SheafClasses (prod Y T)} (hc : c ∈ bundleClasses (prod Y T)) {E : qcohHo.obj (op T)}
    (e : (sheafPullback (prod.snd Y T) ⋙ tensorClass c).obj E ⟶
      (sheafPullback (prod.fst Y T)).obj M)
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ E =>
      (sheafPullback (prod.snd Y T) ⋙ tensorClass c).map g ≫ e)
    {K : Type u} [Finite K] [Nonempty K] {s : tuplesDeRham X K ⟶ T}
    (hs : SSet.leftFibrations s.hom.left) (z : point k ⟶ tuplesDeRham X K) :
    (∀ m : ℤ, m < 0 → Subsingleton ((sheafPullback s).obj E ⟶ (sheafPullback s).obj (E⟦m⟧))) ∧
      ∀ g g' : (sheafPullback s).obj E ⟶ (sheafPullback s).obj E,
        (sheafPullback z).map g = (sheafPullback z).map g' → g = g' := by
  obtain ⟨c', hc', e', he'⟩ := exists_couniversal_bundle hw hY u hu hc e he hs
  obtain ⟨c'', hc'', ⟨adj⟩⟩ := exists_adjunction_bundle hc'
  obtain ⟨h₁, h₂⟩ := endomorphisms_of_dualisable hψ hw hN hc'.1 hc'' adj he' z
  refine ⟨fun m hm => ?_, h₂⟩
  have := h₁ m hm
  exact ((Iso.refl _).homCongr
    (((sheafPullback s).commShiftIso m).app E)).subsingleton_congr.2 this

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hP : IsPerfectArtinStack B) (hL : IsPerfectArtinStack (localSystems X B))
  {L : Type u} {c : L → SheafClasses B} (hc : HasWeights B c) (hd : ∀ l, c l ∈ bundleClasses B)
  {l₀ : L} (h₀ : c l₀ = 1) {J : Type u} [Fintype J] [Nonempty J] {κ : Type u} [Unique κ]
  {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k} {β : B₀ ⟶ spreadPrestack X B κ}
  {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

include hψ hη hP hL hc hd h₀ hw hN hβ in
/-- **Sheaves with the parts of a pushforward of a module** in one degree. -/
theorem liftsUniquely_of_module {f : S ⟶ localSystems X B}
    {M : qcohHo.obj (op (localSystems X B))} (u : (sheafPullback f).obj M ⟶ N)
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)
    {V G : qcohHo.obj (op (spreadPrestack X B J))}
    (v : (sheafPullback (restrictToTuple X B J)).obj V ⟶ (sheafPullback (forgetTuple X B J)).obj M)
    (hv : ∀ Z, Function.Bijective
      fun g : Z ⟶ V => (sheafPullback (restrictToTuple X B J)).map g ≫ v)
    {E : (J → L) → qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, (spreadFunctor X (c ∘ l)).obj (E l) ⟶ V)
    (ha : ∀ l Z, Function.Bijective fun g : Z ⟶ E l => (spreadFunctor X (c ∘ l)).map g ≫ a l)
    (b : ∀ l, (spreadFunctor X (c ∘ l)).obj (E l) ⟶ G)
    (hb : ∀ l Z, Function.Bijective fun g : Z ⟶ E l => (spreadFunctor X (c ∘ l)).map g ≫ b l)
    (φ₀ : (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).obj V ⟶
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).obj G)
    (hφ₀ : ∀ l, (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map (a l) ≫ φ₀ =
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map (b l)) :
    LiftsUniquely (K := V) (L := G) (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default))
      φ₀ := by
  choose e he using fun l => exists_couniversal_restrictToTuple X v hv _ (a l) (ha l)
  have (r : Setoid J) : Nonempty (Quotient r) := ‹Nonempty J›.map (Quotient.mk r)
  have hE (r : Setoid J) (l : J → L) := endomorphisms_bundle hψ hw hN u hu hL.1.2.1
    (pullbackClass_mem_bundleClasses _ (spreadClass_mem_bundleClasses X fun i => hd (l i))) (e l)
      (he l) (isDiscreteLeftFibration_tuplesDiagonal X (Quotient.mk r)).leftFibrations
        (x ≫ tuplesDiagonal X fun _ : Quotient r => default)
  exact liftsUniquely_of_parts X hψ hη.2.1 hP hc (fun l => bundleClasses_le _ (hd l)) h₀ a ha b hb
    (hasPerfectFibres_restrictToTuple X hη hL J)
    (hasPerfectFibres_restrictToTuple_spreadProj X hL J) v hv hβ (fun r l => (hE r l).1)
      (fun r l => (hE r l).2) φ₀ hφ₀

end SatakeTheory.CoarseFunctor

end
