import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Rescaling
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.TestEndomorphisms

/-!
# Sheaves over a torus at pushforwards of structure sheaves

Let `X` be a smooth proper connected curve, `B` the classifying stack of a torus with its characters
`χ l`, and `F` and `G` functors from sheaves on the local systems to sheaves on the spread prestack
`B_{X^J}` with the same parts at the characters.  Let the values of `F` be couniversal for
restriction to the local systems, as are pushforwards along it.  Then a natural isomorphism of the
values of `F` and `G` at one constant tuple comes, at the pushforward of a shifted structure sheaf
from a reduced affine of finite type, from exactly one map, an isomorphism.

## Main results

* `SatakeTheory.Tori.exists_natTrans_restrictToTuple`: the parts of `F`;
* `SatakeTheory.Tori.endomorphisms_restrict`: the endomorphisms of their restrictions;
* `SatakeTheory.Tori.exists_isIso_of_pushforward`: the isomorphism.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet AlgebraicGeometry InfinityCat
open InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

/-- Maps to powers of a curve are left fibrations on points. -/
theorem leftFibrations_tuplesDeRham {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {J : Type u} {D : Prestack k} (s : D ⟶ tuplesDeRham X J) :
    SSet.leftFibrations s.hom.left :=
  (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Hom.points_proj s) D.property

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J] {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ)

/-- The class of a family of characters with connective classes is connective. -/
theorem characterClass_mem_connectiveClasses (hc : ∀ l, (χ l).val ∈ connectiveClasses B)
    (l : J → Λ) : (characterClass X χ J (.ofAdd l)).val ∈ connectiveClasses _ := by
  rw [characterClass_apply, Units.coe_prod]
  exact Submonoid.prod_mem _ fun i _ => pullbackClass_mem_connectiveClasses _ (hc _)

variable {𝓜 : Type*} [Category* 𝓜] {F : 𝓜 ⥤ qcohHo.obj (op (spreadPrestack X B J))}
  {Q : 𝓜 ⥤ qcohHo.obj (op (localSystemsWithTuples X B J))}
  (v : F ⋙ sheafPullback (restrictToTuple X B J) ⟶ Q)
  (hv : ∀ M N, Function.Bijective fun f : N ⟶ F.obj M =>
    (sheafPullback (restrictToTuple X B J)).map f ≫ v.app M)

include hv in
/-- The parts of a pushforward along the restriction of local systems. -/
theorem exists_natTrans_restrictToTuple {E : 𝓜 ⥤ qcohHo.obj (op (tuplesDeRham X J))} {l : J → Λ}
    (a : E ⋙ characterFunctor X χ l ⟶ F) (ha : ∀ M N, Function.Bijective
      fun f : N ⟶ E.obj M => (characterFunctor X χ l).map f ≫ a.app M) :
    ∃ e : E ⋙ sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) ⋙ tensorClass
        (pullbackClass (restrictToTuple X B J)
          (characterClass X χ J (.ofAdd l) : SheafClasses (spreadPrestack X B J))) ⟶ Q,
      ∀ M N, Function.Bijective fun f : N ⟶ E.obj M =>
        (sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) ⋙ tensorClass
          (pullbackClass (restrictToTuple X B J)
            (characterClass X χ J (.ofAdd l) : SheafClasses (spreadPrestack X B J)))).map f ≫
              e.app M := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (restrictToTuple X B J)
    (characterClass X χ J (.ofAdd l) : SheafClasses (spreadPrestack X B J))
  have w : sheafPullback (spreadProj X B J) ⋙ sheafPullback (restrictToTuple X B J) =
      sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) :=
    (sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback (restrictToTuple_comp_spreadProj X B J))
  exact exists_natTrans_couniversal_comp (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso w) _) a ha v hv

section

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]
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
  {A : CommAlgCat.{u} k} [Algebra.FiniteType k A] [IsReduced A] {S : Prestack k}
  {z : S.points _⦋0⦌} (hz : IsStronglyInitial z) (hA : S.proj.app _ z =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
  {Y T : Prestack k} (hY : IsPerfectArtinStack Y) {c : (SheafClasses (prod Y T))ˣ}
  (hc : c.val ∈ connectiveClasses _) (hc' : (c⁻¹).val ∈ connectiveClasses _)
  {E : qcohHo.obj (op Y) ⥤ qcohHo.obj (op T)}
  (e : E ⋙ sheafPullback (prod.snd Y T) ⋙ tensorClass c.val ⟶ sheafPullback (prod.fst Y T))
  (he : ∀ M N, Function.Bijective fun φ : N ⟶ E.obj M =>
    (sheafPullback (prod.snd Y T) ⋙ tensorClass c.val).map φ ≫ e.app M)
  {f : S ⟶ Y} {M : qcohHo.obj (op Y)} {n : ℤ}
  (u : (sheafPullback f).obj M ⟶ (Tori.unitSheaf S)⟦n⟧)
  (hu : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ u)

include hψ hz hA hY hc hc' he hu in
/-- **Endomorphisms of the parts** of a pushforward over the powers of a curve. -/
theorem endomorphisms_restrict {K : Type u} [Finite K] [Nonempty K] {s : tuplesDeRham X K ⟶ T}
    (hs : SSet.leftFibrations s.hom.left) (x : point k ⟶ tuplesDeRham X K) :
    (∀ m : ℤ, m < 0 → Subsingleton
      ((sheafPullback s).obj (E.obj M) ⟶ (sheafPullback s).obj ((E.obj M)⟦m⟧))) ∧
        ∀ g g' : (sheafPullback s).obj (E.obj M) ⟶ (sheafPullback s).obj (E.obj M),
          (sheafPullback x).map g = (sheafPullback x).map g' → g = g' := by
  obtain ⟨e', he'⟩ := exists_natTrans_restrict hY c e he hs
  let b := Units.map (pullbackClass (prod.map (𝟙 Y) s)) c
  obtain ⟨v, hv⟩ := exists_couniversal_twist hY b e' he' hz u hu
  let i : (sheafPullback (prod.fst S (tuplesDeRham X K))).obj ((Tori.unitSheaf S)⟦n⟧) ≅
      (Tori.unitSheaf _)⟦n⟧ :=
    ((sheafPullback (prod.fst S (tuplesDeRham X K))).commShiftIso n).app (Tori.unitSheaf S) ≪≫
      (shiftFunctor _ n).mapIso (eqToIso (sheafPullback_unitSheaf _))
  obtain ⟨h₁, h₂⟩ := endomorphisms_pushforward hψ hz hA
    (c := Units.map (pullbackClass (prod.map f (𝟙 _))) b)
    (pullbackClass_mem_connectiveClasses _ (pullbackClass_mem_connectiveClasses _ hc))
    (pullbackClass_mem_connectiveClasses _ (pullbackClass_mem_connectiveClasses _ hc')) i hv x
  refine ⟨fun m hm => ?_, h₂⟩
  have := h₁ m hm
  exact ((Iso.refl _).homCongr
    (((sheafPullback s).commShiftIso m).app (E.obj M))).subsingleton_congr.2 this

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) (hP : IsPerfectArtinStack B)
  (hL : IsPerfectArtinStack (localSystems X B)) {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ) (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l)).val)
  (hχc : ∀ l, (χ l).val ∈ connectiveClasses B) {J : Type u} [Fintype J] [Nonempty J]
  {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B κ} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

include hψ hz hA hη hP hL hχ hχc hβ in
/-- **Natural isomorphisms at a constant tuple**, at the pushforward of a shifted structure sheaf,
for functors to sheaves over a power of a curve whose values are determined by restriction to the
local systems, and whose parts agree. -/
theorem exists_isIso_of_pushforward
    {F G : qcohHo.obj (op (localSystems X B)) ⥤ qcohHo.obj (op (spreadPrestack X B J))}
    (v : F ⋙ sheafPullback (restrictToTuple X B J) ⟶ sheafPullback (forgetTuple X B J))
    (hv : ∀ M N, Function.Bijective fun g : N ⟶ F.obj M =>
      (sheafPullback (restrictToTuple X B J)).map g ≫ v.app M)
    {E : (J → Λ) → qcohHo.obj (op (localSystems X B)) ⥤ qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, E l ⋙ characterFunctor X χ l ⟶ F) (ha : ∀ l M N, Function.Bijective
      fun g : N ⟶ (E l).obj M => (characterFunctor X χ l).map g ≫ (a l).app M)
    (b : ∀ l, E l ⋙ characterFunctor X χ l ⟶ G) (hb : ∀ l M N, Function.Bijective
      fun g : N ⟶ (E l).obj M => (characterFunctor X χ l).map g ≫ (b l).app M)
    (φ₀ : F ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ≅
      G ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default))
    {f : S ⟶ localSystems X B} {M : qcohHo.obj (op (localSystems X B))} {n : ℤ}
    (u : (sheafPullback f).obj M ⟶ (Tori.unitSheaf S)⟦n⟧)
    (hu : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ u) :
    (∀ m : ℤ, m < 0 → Subsingleton (F.obj M ⟶ (G.obj M)⟦m⟧)) ∧
      (∀ φ φ' : F.obj M ⟶ G.obj M,
        (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ =
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ' → φ = φ') ∧
        ∃ φ : F.obj M ⟶ G.obj M, IsIso φ ∧
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ = φ₀.hom.app M := by
  let c := fun l => Units.map (pullbackClass (restrictToTuple X B J))
    (characterClass X χ J (.ofAdd l))
  have hc : ∀ l, (c l).val ∈ connectiveClasses _ := fun l =>
    pullbackClass_mem_connectiveClasses _ (characterClass_mem_connectiveClasses X χ hχc l)
  have hc' : ∀ l, ((c l)⁻¹).val ∈ connectiveClasses _ := fun l => by
    have := hc (-l)
    rwa [show c (-l) = (c l)⁻¹ by simp only [c, ofAdd_neg, map_inv]] at this
  choose e he using fun l => exists_natTrans_restrictToTuple X χ v hv (a l) (ha l)
  have (r : Setoid J) : Nonempty (Quotient r) := ‹Nonempty J›.map (Quotient.mk r)
  exact exists_isIso_of_constantTuple X χ hβ hψ hη.2.1 hP hχ a ha b hb φ₀
    (fun l α => exists_iso_map_eq_pushforward hψ hz hA hL (hc l) (hc' l) (e l) (he l) u hu
      (leftFibrations_tuplesDeRham _) α)
    (hasPerfectFibres_restrictToTuple X hη hL J)
    (hasPerfectFibres_restrictToTuple_spreadProj X hL J) (v.app M) (hv M)
    (fun r l => (endomorphisms_restrict hψ hz hA hL (hc l) (hc' l) (e l) (he l) u hu
      (leftFibrations_tuplesDeRham _) (x ≫ tuplesDiagonal X fun _ => default)).1)
    (fun r l g g' h => (endomorphisms_restrict hψ hz hA hL (hc l) (hc' l) (e l) (he l) u hu
      (leftFibrations_tuplesDeRham _) (x ≫ tuplesDiagonal X fun _ => default)).2 g g' h)

end

end SatakeTheory.Tori

end
