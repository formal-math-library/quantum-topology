import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.LeastFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Resolution

/-!
# Pushforwards to the spread prestack are sums of their parts on strata

Let `V i` be dualisable sheaves on `B`, one of them the structure sheaf, such that over tuples of
distinct points sheaves are the sums of their parts for the families of them, as for the irreducible
representations of a reductive group.  Over the tuples in a diagonal of `X^J` whose points are
otherwise distinct, a pushforward to the spread prestack `B_{X^J}` is the sum of its parts for the
families that are trivial at all but one representative of every point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_keepsCouniversal_of_perfect`,
  `SatakeTheory.CoarseFunctor.exists_keepsCouniversal_restrict`: base change of parts.
* `SatakeTheory.CoarseFunctor.isIso_restrict_sigmaDesc`: pushforwards on strata.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Restriction

variable {Y D T Y₀ D₀ T₀ : Prestack k} {p : Y ⟶ D} {σ : T ⟶ Y} {p₀ : Y₀ ⟶ D₀} {σ₀ : T₀ ⟶ Y₀}
  {s : D₀ ⟶ D} {t : Y₀ ⟶ Y} {r : T₀ ⟶ T} {c : SheafClasses Y} (hc : c ∈ dualisableClasses Y)

include hc in
/-- A square of pullbacks, followed by tensor products with a dualisable sheaf, keeps the
couniversal arrows to a sheaf if the square of pullbacks keeps those to its tensor product with the
dual. -/
theorem exists_keepsCouniversal_twist
    (e : sheafPullback p ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback p₀) :
    ∃ (c' : SheafClasses Y) (_ : tensorClass c ⊣ tensorClass c')
      (θ : (sheafPullback p ⋙ tensorClass c) ⋙ sheafPullback t ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t c)),
      ∀ V, KeepsCounits (eqToIso e) ((tensorClass c').obj V) → KeepsCounits θ V := by
  obtain ⟨κ, hκ⟩ := exists_keepsCouniversal_tensorClass t hc
  obtain ⟨c', ⟨adj⟩⟩ := exists_adjunction_tensorClass hc
  exact ⟨c', adj, _, fun V => KeepsCounits.comp (κ := κ) (ε := adj.counit.app V)
    (fun Z => (adj.homEquiv Z V).symm.bijective) (hκ V)⟩

variable (hs : SSet.leftFibrations s.hom.left)
  (hY : IsPullback p₀.hom.left t.hom.left s.hom.left p.hom.left) (wY : p₀ ≫ s = t ≫ p)

include hc hs hY wY

/-- **Base change of parts** along a map with perfect fibres. -/
theorem exists_keepsCouniversal_of_perfect (hp : HasPerfectFibres p) :
    ∃ θ : (sheafPullback p ⋙ tensorClass c) ⋙ sheafPullback t ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t c),
      ∀ V, KeepsCounits θ V := by
  have e : sheafPullback p ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback p₀ :=
    sheafPullback_square wY.symm
  obtain ⟨c', -, θ, hθ⟩ := exists_keepsCouniversal_twist hc e
  exact ⟨θ, fun V => hθ V (keepsCouniversal_eqToIso e fun M η hη =>
    couniversal_of_isPullback hp hs hY wY rfl rfl e η hη)⟩

/-- **Base change of the parts of a pushforward.** -/
theorem exists_keepsCouniversal_restrict
    (hT : IsPullback σ₀.hom.left r.hom.left t.hom.left σ.hom.left) (wT : σ₀ ≫ t = r ≫ σ)
    (hσ : HasPerfectFibres σ) (hq : HasPerfectFibres (σ ≫ p)) :
    ∃ θ : (sheafPullback p ⋙ tensorClass c) ⋙ sheafPullback t ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t c),
      ∀ {V : qcohHo.obj (op Y)} {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L),
        (∀ Z, Function.Bijective fun φ : Z ⟶ V => (sheafPullback σ).map φ ≫ v) →
          KeepsCounits θ V := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso σ c
  obtain ⟨d, ⟨adj'⟩⟩ := exists_adjunction_tensorClass (pullbackClass_mem_dualisableClasses σ hc)
  have ht : SSet.leftFibrations t.hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hY hs
  have e : sheafPullback p ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback p₀ :=
    sheafPullback_square wY.symm
  have e' : sheafPullback σ ⋙ sheafPullback r = sheafPullback t ⋙ sheafPullback σ₀ :=
    sheafPullback_square wT.symm
  obtain ⟨c', adj, θ, hθ⟩ := exists_keepsCouniversal_twist hc e
  refine ⟨θ, fun {V L} v hv => hθ V (keepsCouniversal_eqToIso e fun M η hη => ?_)⟩
  obtain ⟨v', hv'⟩ := exists_couniversal_of_square κ (fun Z => (adj.homEquiv Z V).symm.bijective) hv
    fun Z => (adj'.homEquiv Z L).symm.bijective
  exact couniversal_of_comp e e' hv' (couniversal_of_isPullback hσ ht hT wT rfl rfl e' v' hv')
    (fun q hq' => couniversal_of_isPullback hq hs (hT.paste_horiz hY)
      (by rw [Category.assoc, wY, ← Category.assoc, wT, Category.assoc])
      (sheafPullback_comp _ _).symm (sheafPullback_comp _ _).symm
      (by rw [Functor.assoc, e', ← Functor.assoc, e, Functor.assoc]) q hq') hη

end Restriction

variable (X : Over (Spec (CommRingCat.of k))) {B : Prestack k} {J : Type u} [Fintype J]
  [LinearOrder J] [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

/-- **A pushforward is on every stratum the sum of its parts** for the families supported on
representatives of the classes, when sheaves over distinct points are sums of their parts. -/
theorem isIso_restrict_sigmaDesc {L : Type u} {c : L → SheafClasses B} {l₀ : L} (h₀ : c l₀ = 1)
    (hc : ∀ l, c l ∈ dualisableClasses B)
    (hsum : ∀ (K : Type u) [Fintype K] {V : qcohHo.obj (op (distinctSpread X B K))}
      (E : (K → L) → qcohHo.obj (op (distinctTuples X K)))
      (a : ∀ m, (distinctFunctor X (c ∘ m)).obj (E m) ⟶ V),
      (∀ m N, Function.Bijective fun f : N ⟶ E m => (distinctFunctor X (c ∘ m)).map f ≫ a m) →
        IsIso (Sigma.desc a))
    {T : Prestack k} {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
    (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {V : qcohHo.obj (op (spreadPrestack X B J))}
    {M : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ M)
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v)
    {E : (J → L) → qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, (spreadFunctor X (c ∘ l)).obj (E l) ⟶ V)
    (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l => (spreadFunctor X (c ∘ l)).map f ≫ a l)
    (r : Setoid J) :
    IsIso ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map
        (Sigma.desc fun l : leastFamilies l₀ r => a l)) := by
  classical
  let K := Quotient r
  let t := distinctSpreadInclusion X B K ≫ spreadDiagonal X B (Quotient.mk r : J → K)
  let s := distinctInclusion X K ≫ tuplesDiagonal X (Quotient.mk r : J → K)
  have hY := isPullback_distinct_diagonal (B := B) X r
  have hs : SSet.leftFibrations s.hom.left :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
      (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
  have ht : SSet.leftFibrations t.hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hY hs
  have hT := (strictPullback.isPullback_points σ t ht).flip
  have wY : distinctSpreadProj X B K ≫ s = t ≫ spreadProj X B J :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)
  obtain ⟨e, he⟩ := exists_equiv_leastFamilies l₀ r h₀
  -- restricted couniversal arrows
  have key : ∀ l : leastFamilies l₀ r, ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
      (a' : (distinctFunctor X (c ∘ e l)).obj E' ⟶ (sheafPullback t).obj V)
      (w : (distinctFunctor X (c ∘ e l)).obj E' ≅
        (sheafPullback t).obj ((spreadFunctor X (c ∘ l.1)).obj (E l))),
      (∀ N, Function.Bijective fun f : N ⟶ E' =>
        (distinctFunctor X (c ∘ e l)).map f ≫ a') ∧
        w.hom ≫ (sheafPullback t).map (a l) = a' := by
    intro l
    have hc' : pullbackClass t (spreadClass X (c ∘ l.1)) =
        pullbackClass (distinctSpreadInclusion X B K) (spreadClass X (c ∘ e l)) :=
      (pullbackClass_pullbackClass _ _ _).symm.trans (congrArg (pullbackClass _)
        ((pullbackClass_spreadDiagonal_spreadClass X (Quotient.mk r) (c ∘ l.1)).trans
          (congrArg (spreadClass X) (he l))))
    obtain ⟨θ, hθ⟩ := exists_keepsCouniversal_restrict
      (spreadClass_mem_dualisableClasses X fun i => hc (l.1 i)) hs hY wY hT
        (strictPullback.condition σ t ht).symm hσ hq
    have h : ∀ c', pullbackClass t (spreadClass X (c ∘ l.1)) = c' →
        ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
          (a' : (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').obj E' ⟶
            (sheafPullback t).obj V)
          (w : (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').obj E' ≅
            (sheafPullback t).obj ((spreadFunctor X (c ∘ l.1)).obj (E l))),
          (∀ N, Function.Bijective fun f : N ⟶ E' =>
            (sheafPullback (distinctSpreadProj X B K) ⋙ tensorClass c').map f ≫ a') ∧
            w.hom ≫ (sheafPullback t).map (a l) = a' := by
      rintro _ rfl
      exact ⟨_, _, θ.symm.app (E l), hθ v hv (a l) (ha l), rfl⟩
    exact h _ hc'
  have hm : ∀ m : K → L, ∃ (E' : qcohHo.obj (op (distinctTuples X K)))
      (a' : (distinctFunctor X (c ∘ m)).obj E' ⟶ (sheafPullback t).obj V),
      (∀ N, Function.Bijective fun f : N ⟶ E' => (distinctFunctor X (c ∘ m)).map f ≫ a') ∧
        ∀ l, e l = m → ∃ w : (distinctFunctor X (c ∘ m)).obj E' ≅
          (sheafPullback t).obj ((spreadFunctor X (c ∘ l.1)).obj (E l)),
          w.hom ≫ (sheafPullback t).map (a l) = a' := by
    intro m
    obtain ⟨l, rfl⟩ := e.surjective m
    obtain ⟨E', a', w, ha', hw⟩ := key l
    refine ⟨E', a', ha', fun l' hl' => ?_⟩
    obtain rfl := e.injective hl'
    exact ⟨w, hw⟩
  choose E' a' ha' hw using hm
  choose w hw using fun l => hw (e l) l rfl
  exact isIso_map_sigmaDesc (sheafPullback t) (fun l : leastFamilies l₀ r => a l) e w hw
    (hsum K E' a' ha')

end SatakeTheory.CoarseFunctor

end
