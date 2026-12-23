import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DistinctSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PartRestriction
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Determined
import Canon.Lemmas.SatakeTheory.Tori.Characters.SheafMaps

/-!
# Maps out of pushforwards to the spread prestack

Let sheaves on products with a perfect stack `B` split into weights with dualisable classes, as for
the classifying stack of a reductive group, by its irreducible representations.  Let `V` be a
pushforward to the spread prestack `B_{X^J}` whose parts `E l`, the universal sheaves on the tuples
with maps `O(l) ⊗ p^* (E l) ⟶ V`, have on every diagonal no endomorphisms of negative degree and
only endomorphisms determined at one constant tuple `x`.  Then a map from `V` to a sheaf `G` with
the same parts is determined at `x`, and those at `x` that are compatible with the parts come from
isomorphisms.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_spreadFunctor`: isomorphisms seen by families.
* `SatakeTheory.CoarseFunctor.liftsUniquely_of_parts`: the isomorphisms.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
  LanglandsTheory.Kashiwara SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J] {L : Type u} {c : L → SheafClasses B}

/-- **Families detect isomorphisms** if they detect sheaves. -/
theorem isIso_of_spreadFunctor
    (h : ∀ Z : qcohHo.obj (op (spreadPrestack X B J)),
      (∀ (l : J → L) N, Subsingleton ((spreadFunctor X (c ∘ l)).obj N ⟶ Z)) → IsZero Z)
    {V G : qcohHo.obj (op (spreadPrestack X B J))} (w : V ⟶ G)
    (hw : ∀ (l : J → L) N, Function.Bijective
      fun f : (spreadFunctor X (c ∘ l)).obj N ⟶ V => f ≫ w) : IsIso w := by
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle w
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h _ fun l N => ?_)
  have := (exists_commShift_tensorClass hψ (spreadClass X (c ∘ l))).some
  exact subsingleton_hom_cone (spreadFunctor X (c ∘ l)) (hw l) hT N

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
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
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] (hB : IsDerivedStack B.obj)
  (hP : IsPerfectArtinStack B) (hc : HasWeights B c) (hd : ∀ l, c l ∈ dualisableClasses B) {l₀ : L}
  (h₀ : c l₀ = 1) {V G : qcohHo.obj (op (spreadPrestack X B J))}
  {E : (J → L) → qcohHo.obj (op (tuplesDeRham X J))}
  (a : ∀ l, (spreadFunctor X (c ∘ l)).obj (E l) ⟶ V)
  (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l => (spreadFunctor X (c ∘ l)).map f ≫ a l)
  (b : ∀ l, (spreadFunctor X (c ∘ l)).obj (E l) ⟶ G)
  (hb : ∀ l N, Function.Bijective fun f : N ⟶ E l => (spreadFunctor X (c ∘ l)).map f ≫ b l)
  {T : Prestack k} {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
  (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {M : qcohHo.obj (op T)}
  (v : (sheafPullback σ).obj V ⟶ M)
  (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v)
  {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B κ} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)

include hψ hB hP hc hd h₀ ha hb hσ hq hv hβ in
/-- **Maps out of a pushforward are those at a constant tuple** that are compatible with parts. -/
theorem liftsUniquely_of_parts [Nonempty J]
    (hdeg : ∀ (r : Setoid J) l (m : ℤ), m < 0 → Subsingleton
      ((sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj (E l) ⟶
        (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj ((E l)⟦m⟧)))
    (hend : ∀ (r : Setoid J) l
      (f f' : (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj (E l) ⟶
        (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj (E l)),
      (sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)).map f =
        (sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)).map f' → f = f')
    (φ₀ : (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).obj V ⟶
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).obj G)
    (hφ₀ : ∀ l, (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map (a l) ≫ φ₀ =
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map (b l)) :
    LiftsUniquely (K := V) (L := G) (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default))
      φ₀ := by
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Equiv.injective _)
  let _ := fun l : J → L => (exists_commShift_tensorClass hψ (spreadClass X (c ∘ l))).some
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  obtain ⟨S₀, O₀, h₁, hS₀, ⟨Q', -, hQx⟩, hU⟩ := exists_cutOut_constantTuple x fun _ : J => default
  obtain ⟨Q, hQ, hQb⟩ := hU (isPullback_constantTuple hβ J)
  obtain ⟨φ₁, hφ₁, hφ₂, hinj⟩ := exists_comp_eq_of_comp hQb φ₀ hφ₀
  have key := exists_hom_of_parts (fun l : J → L => spreadFunctor X (c ∘ l))
    (fun h l N hN => acyclicOver_twist h _ hN)
    (fun h l _ _ f hf => isIso_restrictTo_line h _ f hf) b hb h₁ hψ cutOut_constantOn constantOn_sup
    (Set.eq_univ_of_forall fun _ => (bot_le : (⊥ : Setoid J) ≤ _)) hS₀ a (leastFamilies l₀)
    (fun r s => leastFamilies_anti l₀) (fun r C g d hT => acyclicOver_exactPart_of_isIso X r hT
      (isIso_restrict_sigmaDesc X h₀ hd (fun K _ _ E a ha =>
        isIso_sigmaDesc_distinctWeights X hB hc hP hd E a ha) hσ hq v hv a ha r))
  obtain ⟨h₂, h₃, φ, hφ, hφ'⟩ := key (fun r l m hm => by
    obtain ⟨Q, hQ, hQr⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
    exact subsingleton_hom_of_comp hQr (hdeg r l m hm)) (fun r l N ν g g' hN hν h => by
    obtain ⟨Q, hQ, hQr⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
    refine (hN.bijective_map (cutOut_constantOn r) (E l)).1 (map_eq_of_determined hQr
      (d := sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)) (hQx.symm.trans ?_)
      (hend r l) ν g g' hν h)
    rw [← sheafPullback_comp, Category.assoc, ← tuplesDiagonal_comp]
    rfl) φ₁ hφ₁
  refine ⟨h₂, fun φ φ' h => h₃ φ φ' (hinj φ φ' h), φ, isIso_of_spreadFunctor X (c := c) (fun Z hZ =>
    isZero_of_distinctFunctor X h₀ (fun K _ G => isZero_of_distinctWeights X hB hc) hZ) φ
      fun l N => (Function.Bijective.of_comp_iff _ (ha l N)).1 ?_, hφ₂ φ hφ⟩
  have := hb l N
  rw [← hφ' l] at this
  simpa only [Function.comp_def, Category.assoc] using this

end SatakeTheory.CoarseFunctor

end
