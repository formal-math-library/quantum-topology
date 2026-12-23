import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.BasePoint
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Resolution

/-!
# Maps out of pushforwards to the spread prestack

Let `V` be a pushforward to the spread prestack `B_{X^J}` whose parts `E l`, the universal sheaves
on the tuples with maps `O(l) ⊗ p^* (E l) ⟶ V`, have on every diagonal no endomorphisms of negative
degree and only endomorphisms determined at one constant tuple `x`.  Then maps from `V` to a sheaf
`G` with the same parts are the maps at `x` that are compatible with these parts, and they are
isomorphisms.

## Main results

* `SatakeTheory.Tori.acyclicOver_exactPart_of_isIso`: cones on strata;
* `SatakeTheory.Tori.isIso_of_characterFunctor`: isomorphisms seen by characters;
* `SatakeTheory.Tori.exists_isIso_of_characterParts`: the maps.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- Along equivalences: morphisms with equal images under one functor are equal under another when
the endomorphisms of the target are. -/
theorem map_eq_of_determined {C D D' T T' : Type*} [Category* C] [Category* D] [Category* D']
    [Category* T] [Category* T'] {R : C ⥤ D} {R' : C ⥤ D'} {P : C ⥤ T} {Q : D ⥤ T}
    [Q.IsEquivalence] (hP : P = R ⋙ Q) {Q' : D' ⥤ T'} {d : T ⥤ T'} (hd : R' ⋙ Q' = P ⋙ d) {N E : C}
    (hend : ∀ f f' : P.obj E ⟶ P.obj E, d.map f = d.map f' → f = f') (ν g g' : N ⟶ E)
    (_ : IsIso (R.map ν)) (h : R'.map g = R'.map g') : R.map g = R.map g' := by
  subst hP
  have h' : ∀ F, R' ⋙ Q' = F → F.map g = F.map g' := by
    rintro _ rfl
    exact congrArg Q'.map h
  refine Q.map_injective ((cancel_epi (inv (Q.map (R.map ν)))).1 (hend _ _ ?_))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ (h' _ hd)

/-- Along an equivalence: a morphism under given ones. -/
theorem exists_comp_eq_of_comp {C D T I : Type*} [Category* C] [Category* D] [Category* T]
    {R : C ⥤ D} {P : C ⥤ T} {Q : D ⥤ T} [Q.IsEquivalence] (hP : P = R ⋙ Q) {A : I → C} {V G : C}
    {a : ∀ i, A i ⟶ V} {b : ∀ i, A i ⟶ G} (φ : P.obj V ⟶ P.obj G)
    (h : ∀ i, P.map (a i) ≫ φ = P.map (b i)) :
    ∃ φ' : R.obj V ⟶ R.obj G, (∀ i, R.map (a i) ≫ φ' = R.map (b i)) ∧
      (∀ ψ : V ⟶ G, R.map ψ = φ' → P.map ψ = φ) ∧
        ∀ ψ ψ' : V ⟶ G, P.map ψ = P.map ψ' → R.map ψ = R.map ψ' := by
  subst hP
  exact ⟨Q.preimage φ, fun i => Q.map_injective
    ((Q.map_comp _ _).trans ((congrArg (_ ≫ ·) (Q.map_preimage φ)).trans (h i))),
    fun ψ hψ => (congrArg Q.map hψ).trans (Q.map_preimage φ), fun ψ ψ' h => Q.map_injective h⟩

/-- Along an equivalence: no morphisms. -/
theorem subsingleton_hom_of_comp {C D T : Type*} [Category* C] [Category* D] [Category* T]
    {R : C ⥤ D} {P : C ⥤ T} {Q : D ⥤ T} [Q.IsEquivalence] (hP : P = R ⋙ Q) {V G : C}
    (h : Subsingleton (P.obj V ⟶ P.obj G)) : Subsingleton (R.obj V ⟶ R.obj G) := by
  subst hP
  exact @Function.Injective.subsingleton _ _ _ Q.map_injective h

/-- There are no morphisms into the cone of `φ` out of the values of a functor, if morphisms out of
these factor uniquely through `φ`. -/
theorem subsingleton_hom_cone {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (F : D ⥤ C) [F.CommShift ℤ] {V G K : C} {φ : V ⟶ G}
    (h : ∀ N, Function.Bijective fun f : F.obj N ⟶ V => f ≫ φ) {g : G ⟶ K}
    {d : K ⟶ V⟦(1 : ℤ)⟧} (hT : Triangle.mk φ g d ∈ distTriang C) (N : D) :
    Subsingleton (F.obj N ⟶ K) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  have hf : f ≫ d = 0 := by
    let e : (F.obj (N⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ F.obj N :=
      ((F.commShiftIso (1 : ℤ)).app _).symm ≪≫
        F.mapIso ((shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).app N)
    obtain ⟨w, hw⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.hom ≫ f ≫ d)
    have hd : d ≫ φ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have : w = 0 := (h _).1 ((shiftFunctor C (1 : ℤ)).map_injective (by
      simp only [Functor.map_comp, hw, Category.assoc, hd, comp_zero, zero_comp, Functor.map_zero]))
    rw [← cancel_epi e.hom, ← hw, this, Functor.map_zero, comp_zero]
  obtain ⟨f', rfl⟩ := Triangle.coyoneda_exact₃ _ hT f hf
  obtain ⟨t, rfl⟩ := (h N).2 f'
  have hg : φ ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hg).trans comp_zero)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J]

/-- **Characters detect isomorphisms** if they detect sheaves. -/
theorem isIso_of_characterFunctor {Λ : Type u} [AddCommGroup Λ]
    (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
    (h : ∀ Z : qcohHo.obj (op (spreadPrestack X B J)),
      (∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) → IsZero Z)
    {V G : qcohHo.obj (op (spreadPrestack X B J))} (w : V ⟶ G)
    (hw : ∀ l N, Function.Bijective fun f : (characterFunctor X χ l).obj N ⟶ V => f ≫ w) :
    IsIso w := by
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle w
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h _ fun l N => ?_)
  have := (nonempty_commShift_tensorClass hψ (characterClass X χ J (.ofAdd l))).some
  exact subsingleton_hom_cone (characterFunctor X χ l) (hw l) hT N

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]

/-- The cone of a map that is invertible over the distinct points of a diagonal has no homology on
its stratum. -/
theorem acyclicOver_exactPart_of_isIso
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated] (r : Setoid J)
    {M V C : qcohHo.obj (op (spreadPrestack X B J))} {f : M ⟶ V} {g : V ⟶ C} {d : C ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g d ∈ distTriang (qcohHo.obj (op (spreadPrestack X B J))))
    (hf : IsIso ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map f)) :
    AcyclicOver (spreadProj X B J ≫ tuplesToPower X J)
      (exactPart (constantOn X) (avoidingOn X J) r) C := by
  intro y hy n
  obtain ⟨z, rfl⟩ := exists_distinctSpread_of_mem_exactPart B r hy
  refine (homologyVanishes_sheafPullback_iff _ C z n).1 ?_
  refine (isZero_iff_forall_homologyVanishes _).1 ?_ z n
  exact (Triangle.isZero₃_iff_isIso₁ _ ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
    spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map_distinguished _ hT)).2 hf

variable (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ) [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (hB : IsDerivedStack B.obj)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))
  {V G : qcohHo.obj (op (spreadPrestack X B J))}
  {E : (J → Λ) → qcohHo.obj (op (tuplesDeRham X J))}
  (a : ∀ l, (characterFunctor X χ l).obj (E l) ⟶ V)
  (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l => (characterFunctor X χ l).map f ≫ a l)
  (b : ∀ l, (characterFunctor X χ l).obj (E l) ⟶ G)
  (hb : ∀ l N, Function.Bijective fun f : N ⟶ E l => (characterFunctor X χ l).map f ≫ b l)

variable [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]
  (hP : IsPerfectArtinStack B) {T : Prestack k} {σ : T ⟶ spreadPrestack X B J}
  (hσ : HasPerfectFibres σ) (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {L : qcohHo.obj (op T)}
  (v : (sheafPullback σ).obj V ⟶ L)
  (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v)
  {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B κ} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)

include hψ hB hχ ha hb hP hσ hq hv hβ in
/-- **Maps out of a pushforward are those at a constant tuple** that are compatible with parts. -/
theorem exists_isIso_of_characterParts [Nonempty J]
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
    (∀ m : ℤ, m < 0 → Subsingleton (V ⟶ G⟦m⟧)) ∧
      (∀ φ φ' : V ⟶ G, (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ =
        (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ' → φ = φ') ∧
        ∃ φ : V ⟶ G, IsIso φ ∧ (∀ l, a l ≫ φ = b l) ∧
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ = φ₀ := by
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Equiv.injective _)
  let _ := fun l : J → Λ =>
    (nonempty_commShift_tensorClass hψ (characterClass X χ J (.ofAdd l))).some
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  obtain ⟨S₀, O₀, h₀, hS₀, ⟨Q', -, hQx⟩, hU⟩ := exists_cutOut_constantTuple x fun _ : J => default
  obtain ⟨Q, hQ, hQb⟩ := hU (isPullback_constantTuple hβ J)
  obtain ⟨φ₁, hφ₁, hφ₂, hinj⟩ := exists_comp_eq_of_comp hQb φ₀ hφ₀
  have key := exists_hom_of_parts (characterFunctor X χ) (fun h l N hN => hN.line h _)
    (fun h l _ _ f hf => isIso_restrictTo_line h _ f hf) b hb h₀ hψ cutOut_constantOn constantOn_sup
    (Set.eq_univ_of_forall fun _ => (bot_le : (⊥ : Setoid J) ≤ _)) hS₀ a leastSupported
    (fun r s => leastSupported_anti) (fun r C g d hT => acyclicOver_exactPart_of_isIso X r hT
      (isIso_restrict_sigmaDesc X χ (fun K _ _ E a ha =>
        isIso_sigmaDesc_distinctCharacters X hB χ hχ hP E a ha) hσ hq v hv a ha r))
  obtain ⟨h₁, h₂, φ, hφ, hφ'⟩ := key (fun r l m hm => by
    obtain ⟨Q, hQ, hQr⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
    exact subsingleton_hom_of_comp hQr (hdeg r l m hm)) (fun r l N ν g g' hN hν h => by
    obtain ⟨Q, hQ, hQr⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
    refine (hN.bijective_map (cutOut_constantOn r) (E l)).1 (map_eq_of_determined hQr
      (d := sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)) (hQx.symm.trans ?_)
      (hend r l) ν g g' hν h)
    rw [← sheafPullback_comp, Category.assoc, ← tuplesDiagonal_comp]
    rfl) φ₁ hφ₁
  refine ⟨h₁, fun φ φ' h => h₂ φ φ' (hinj φ φ' h), φ, isIso_of_characterFunctor X χ (fun _ =>
    isZero_of_characterFunctor X χ fun K _ G => isZero_of_distinctCharacters X hB χ hχ) φ
      fun l N => (Function.Bijective.of_comp_iff _ (ha l N)).1 ?_, hφ', hφ₂ φ hφ⟩
  have := hb l N
  rw [← hφ' l] at this
  simpa only [Function.comp_def, Category.assoc] using this

end SatakeTheory.Tori

end
