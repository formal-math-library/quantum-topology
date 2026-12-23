import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.FaithfulParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint

/-!
# Sheaves over the Ran space with the crystals of a family of local systems

Let `X` be a smooth projective curve, `B` the classifying stack of a connected reductive group with
a faithful representation `V₀`, and `f` a family of local systems on `X` over an affine `S`.  A
module `N` on `S` has a crystal of maps from `V₀` on every power of the curve.  A sheaf on `B`
spread over the Ran space comes from a sheaf on the stack of local systems as soon as it has the
same crystals, compatibly with a map to `N` from its value at one point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_localSystems_of_crystals`: the general case.
* `SatakeTheory.CoarseFunctor.exists_localSystems_of_values`: families that are trivial at the point.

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

/-- Pullbacks along composites, on arrows. -/
theorem mk_sheafPullback_comp {k : Type u} [CommRing k] [Algebra ℚ k] {S T W : Prestack k}
    (f : S ⟶ T) (g : T ⟶ W) {h : S ⟶ W} (e : f ≫ g = h) {M N : qcohHo.obj (op W)} (a : M ⟶ N) :
    Arrow.mk ((sheafPullback f).map ((sheafPullback g).map a)) =
      Arrow.mk ((sheafPullback h).map a) :=
  mk_map_congr (F := sheafPullback g ⋙ sheafPullback f)
    ((sheafPullback_comp f g).symm.trans (congrArg sheafPullback e)) rfl

/-- Maps from the pullback of a sheaf along one way around a commutative square. -/
theorem exists_arrow_of_square {k : Type u} [CommRing k] [Algebra ℚ k] {S T Y Z : Prestack k}
    {s : S ⟶ Y} {g : Y ⟶ Z} {t : S ⟶ T} {h : T ⟶ Z} (w : s ≫ g = t ≫ h) {M : qcohHo.obj (op Z)}
    {N₀ : qcohHo.obj (op T)} {N : qcohHo.obj (op S)} (κ : (sheafPullback h).obj M ⟶ N₀)
    (ε : (sheafPullback t).obj N₀ ⟶ N) :
    ∃ m : (sheafPullback s).obj ((sheafPullback g).obj M) ⟶ N,
      Arrow.mk m = Arrow.mk ((sheafPullback t).map κ ≫ ε) ∧ ∀ {A} (a : A ⟶ M),
        Arrow.mk ((sheafPullback t).map ((sheafPullback h).map a ≫ κ) ≫ ε) =
          Arrow.mk ((sheafPullback s).map ((sheafPullback g).map a) ≫ m) := by
  have key {F : qcohHo.obj (op Z) ⥤ qcohHo.obj (op S)}
      (e : F = sheafPullback h ⋙ sheafPullback t) : ∃ m : F.obj M ⟶ N,
      Arrow.mk m = Arrow.mk ((sheafPullback t).map κ ≫ ε) ∧ ∀ {A} (a : A ⟶ M),
        Arrow.mk ((sheafPullback t).map ((sheafPullback h).map a ≫ κ) ≫ ε) =
          Arrow.mk (F.map a ≫ m) := by
    subst e
    exact ⟨_, rfl, fun a => by simp⟩
  exact key (sheafPullback_square w)

/-- Changes of labels on the local systems with a given tuple. -/
theorem atPoint_tupleChange {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))} (B : Prestack k) {J J' : Type u}
    (x : point k ⟶ tuplesDeRham X J) (φ : J' → J) :
    atPoint (localSystems X B) x ≫ tupleChange X B φ =
      atPoint (localSystems X B) (x ≫ tuplesDiagonal X φ) := by
  have h : tupleChange X B φ ≫ prod.snd (localSystems X B) (tuplesDeRham X J') =
      prod.snd _ _ ≫ tuplesDiagonal X φ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  refine Prestack.prod.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tupleChange_forgetTuple X B φ)).trans
      ((Prestack.prod.lift_fst _ _).trans (Prestack.prod.lift_fst _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
        (Prestack.prod.lift_snd _ _)) ?_)))
    exact (Category.assoc _ _ _).trans (Prestack.prod.lift_snd _ _).symm

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushforwards from an affine, with a parameter.** -/
theorem exists_couniversal_prodMap {S Y : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) (hY : HasAffineDiagonal Y.proj) {f : S ⟶ Y} {M : qcohHo.obj (op Y)}
    {N : qcohHo.obj (op S)} {u : (sheafPullback f).obj M ⟶ N}
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u) (T : Prestack k) :
    ∃ c : (sheafPullback (prod.map f (𝟙 T))).obj ((sheafPullback (prod.fst Y T)).obj M) ⟶
        (sheafPullback (prod.fst S T)).obj N,
      Arrow.mk c = Arrow.mk ((sheafPullback (prod.fst S T)).map u) ∧
        ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback (prod.map f (𝟙 T))).map g ≫ c :=
  exists_couniversal_of_isPullback (hasPerfectFibres_of_isStronglyInitial hY
    ((isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_app hw) f)
      (leftFibrations_points_prodFst Y T) (isPullback_prodMap_fst f T) (Prestack.prod.map_fst _ _)
        hu rfl

variable [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {B : Prestack k}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hH : HopfAlgebra.IsReductive k H)
  (hη : IsClassifyingStack k H η) (hL : IsPerfectArtinStack (localSystems X B))
  {V₀ : FDComod.{u, u} k H} [Nontrivial V₀]
  (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤) {c₀ : SheafClasses B}
  (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀) {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)}

section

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
  {B₀ : Prestack k} {β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B (Labels.{u} 0)).hom.left x.hom.left)

include hψ hH hη hL hV₀ hc₀ hw hN hβ

/-- **Sheaves over the Ran space with the crystals of a module** on an affine family of local
systems come from the local systems. -/
theorem exists_localSystems_of_crystals {f : S ⟶ localSystems X B}
    {M : qcohHo.obj (op (ranSpread X B))} {s : S ⟶ B₀}
    (hs : s ≫ β = f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0))
    (m : (sheafPullback s).obj
      ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj M) ⟶ N)
    (h : ∀ b : ℕ, ∃ (E : qcohHo.obj (op (tuplesDeRham X (Labels.{u} b))))
      (e : (sheafPullback (prod.map f (𝟙 _))).obj ((sheafPullback (restrictToTuple X B
        (Labels.{u} b))).obj ((spreadFunctor X fun _ : Labels.{u} b => c₀).obj E)) ⟶
          (sheafPullback (prod.fst S _)).obj N)
      (a : (spreadFunctor X fun _ : Labels.{u} b => c₀).obj E ⟶
        (sheafPullback (spreadRange X B (Labels.{u} b))).obj M)
      (m' : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B
        fun _ : Labels.{u} b => default)).obj
          ((sheafPullback (spreadRange X B (Labels.{u} b))).obj M)) ⟶ N),
      (∀ Z, Function.Bijective fun g : Z ⟶ E => (sheafPullback (prod.map f (𝟙 _))).map
        ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
          ((spreadFunctor X fun _ : Labels.{u} b => c₀).map g)) ≫ e) ∧
      (∀ Z, Function.Bijective
        fun g : Z ⟶ E => (spreadFunctor X fun _ : Labels.{u} b => c₀).map g ≫ a) ∧
      Arrow.mk m' = Arrow.mk m ∧ Arrow.mk ((sheafPullback
        (atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
          Arrow.mk ((sheafPullback s).map ((sheafPullback (β ≫ spreadDiagonal X B
            fun _ : Labels.{u} b => default)).map a) ≫ m')) :
    ∃ (K : qcohHo.obj (op (localSystems X B))) (θ : (sheafPullback (ranEvaluation X B)).obj M ⟶
        (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj K),
      ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback (ranEvaluation X B)).map g ≫ θ := by
  have : Algebra.Smooth k H := hH.1
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  obtain ⟨d, u, hu⟩ := exists_couniversal_of_perfect (isPerfectArtinStack_of_isStronglyInitial hw)
    hL f N
  obtain ⟨K, θ, hθ, hK⟩ := exists_evaluationPushforward hη hL d
  suffices i : Nonempty (K ≅ M) by
    obtain ⟨i⟩ := i
    refine ⟨d, (sheafPullback _).map i.inv ≫ θ, fun Z => ?_⟩
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      ((hθ Z).comp i.symm.homToEquiv.bijective)
    simp
  choose v hv hv' using fun b : ℕ => hK (Labels.{u} b)
  -- the value at the point
  obtain ⟨q₀, hq₀, hq₀'⟩ := exists_couniversal_evaluateAt hβ hη hL hu hs (hv' 0)
  obtain ⟨q, hq, hq'⟩ : ∃ q : (sheafPullback s).obj ((sheafPullback
      (β ≫ spreadRange X B (Labels.{u} 0))).obj K) ⟶ N, Arrow.mk q = Arrow.mk (q₀ ≫ u) ∧
      ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q := by
    rw [sheafPullback_comp]
    exact ⟨q₀ ≫ u, rfl, hq₀'⟩
  refine nonempty_iso_of_faithfulCrystals hψ hH hη hL hV₀ hc₀ hw hN hβ u hu v hv' q hq' m
    fun b => ?_
  obtain ⟨E, e, a, m', he, ha, hm', hea⟩ := h b
  obtain ⟨uT, huT, huT'⟩ := exists_couniversal_prodMap hw hL.1.2.1 hu
    (tuplesDeRham X (Labels.{u} b))
  have h₂ := (bijective_map_comp_iff (sheafPullback (restrictToTuple X B (Labels.{u} b))) huT'
    (v b)).2 (hv' b)
  obtain ⟨aK, rfl⟩ := (h₂ _).2 e
  obtain ⟨p, hp⟩ : ∃ p : (sheafPullback s).obj ((sheafPullback (β ≫ spreadDiagonal X B
      fun _ : Labels.{u} b => default)).obj ((sheafPullback (spreadRange X B
        (Labels.{u} b))).obj K)) ⟶ N, Arrow.mk p = Arrow.mk q :=
    ⟨_, mk_eqToHom_comp (congrArg (sheafPullback s).obj
      (Functor.congr_obj (sheafPullback_constantTuple β b) K)) q⟩
  refine ⟨E, aK, a, N, p, m', (bijective_map_comp_iff (S := sheafPullback (restrictToTuple X B
    (Labels.{u} b)) ⋙ sheafPullback (prod.map f (𝟙 _))) _ h₂ aK).1 he, ha, hp, hm', ?_⟩
  refine Arrow.mk_injective _ _ (Eq.trans ?_ hea)
  -- the two restrictions to the constant tuple
  have ht {T : Prestack k} (g : localSystemsWithTuples X B (Labels.{u} b) ⟶ T) :
      atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default) ≫ prod.map f (𝟙 _) ≫ g =
        (f ≫ atPoint _ x) ≫ tupleChange X B (fun _ : Labels.{u} b => default) ≫ g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) ((atPoint_map _ _ f).trans
      ((congrArg (f ≫ ·) (atPoint_tupleChange B x _).symm).trans
        (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))
  have ht₁ := (ht (restrictToTuple X B (Labels.{u} b))).trans
    ((congrArg (_ ≫ ·) (restrictToTuple_spreadDiagonal X B _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans
        hs.symm)).trans (Category.assoc _ _ _))))
  have ht₂ := (ht (withTuplesRange X B (Labels.{u} b))).trans (congrArg (_ ≫ ·)
    (tupleChange_withTuplesRange X B fun _ => ⟨default, Subsingleton.elim _ _⟩))
  dsimp only
  rw [Functor.map_comp, Functor.map_comp]
  refine Eq.symm (NerveChain.arrow_comp_congr ?_
    (Eq.trans (NerveChain.arrow_comp_congr ?_ ?_) (hp.trans hq).symm))
  · exact ((mk_map_congr rfl (mk_sheafPullback_comp _ _ rfl aK)).trans
      (mk_sheafPullback_comp _ _ ht₁ aK)).trans (mk_sheafPullback_comp s _ rfl aK).symm
  · exact ((mk_map_congr rfl ((mk_map_congr rfl (hv b)).trans
      (mk_sheafPullback_comp _ _ rfl θ))).trans (mk_sheafPullback_comp _ _ ht₂ θ)).trans
        (hq₀.trans ((mk_map_congr rfl (hv 0)).trans (mk_sheafPullback_comp _ _ rfl θ))).symm
  · have h₁ := mk_map_congr (f := u) (sheafPullback_id S) rfl
    exact (mk_map_congr rfl huT).trans
      ((mk_sheafPullback_comp _ _ (Prestack.prod.lift_fst _ _) u).trans h₁)

end

include hH hη hL hV₀ hc₀ hw hN

/-- **Sheaves over the Ran space with the crystals of a module** on an affine family of local
systems that is trivial at one point come from the local systems. -/
theorem exists_localSystems_of_values {f : S ⟶ localSystems X B}
    {o : point k ⟶ spreadPrestack X B (Labels.{u} 0)}
    (hf : f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ o)
    {N₀ : qcohHo.obj (op (point k))} (ε : (sheafPullback (toPoint S)).obj N₀ ⟶ N)
    {M : qcohHo.obj (op (ranSpread X B))}
    (κ : (sheafPullback (o ≫ spreadRange X B (Labels.{u} 0))).obj M ⟶ N₀)
    (h : ∀ b : ℕ, ∃ (E : qcohHo.obj (op (tuplesDeRham X (Labels.{u} b))))
      (e : (sheafPullback (prod.map f (𝟙 _))).obj ((sheafPullback (restrictToTuple X B
        (Labels.{u} b))).obj ((spreadFunctor X fun _ : Labels.{u} b => c₀).obj E)) ⟶
          (sheafPullback (prod.fst S _)).obj N)
      (a : (spreadFunctor X fun _ : Labels.{u} b => c₀).obj E ⟶
        (sheafPullback (spreadRange X B (Labels.{u} b))).obj M)
      (κ' : (sheafPullback (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
        ((sheafPullback (spreadRange X B (Labels.{u} b))).obj M) ⟶ N₀),
      (∀ Z, Function.Bijective fun g : Z ⟶ E => (sheafPullback (prod.map f (𝟙 _))).map
        ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
          ((spreadFunctor X fun _ : Labels.{u} b => c₀).map g)) ≫ e) ∧
      (∀ Z, Function.Bijective
        fun g : Z ⟶ E => (spreadFunctor X fun _ : Labels.{u} b => c₀).map g ≫ a) ∧
      Arrow.mk κ' = Arrow.mk κ ∧ Arrow.mk ((sheafPullback
        (atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
          Arrow.mk ((sheafPullback (toPoint S)).map ((sheafPullback (o ≫ spreadDiagonal X B
            fun _ : Labels.{u} b => default)).map a ≫ κ') ≫ ε)) :
    ∃ (K : qcohHo.obj (op (localSystems X B))) (θ : (sheafPullback (ranEvaluation X B)).obj M ⟶
        (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj K),
      ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback (ranEvaluation X B)).map g ≫ θ := by
  obtain ⟨iH, iP, iZ, iA, iT, _, -, _, _, _, hψ⟩ := exists_triangulated_qcohHo (k := k)
  let hx := leftFibrations_toTuples X x
  have hβ := strictPullback.isPullback_points (spreadProj X B (Labels.{u} 0)) x hx
  obtain ⟨ρ, hρ, -⟩ := exists_evaluateAt hβ
  have hs : (f ≫ ρ) ≫ strictPullback.fst _ x hx =
      f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0) :=
    (Category.assoc _ _ _).trans (congrArg (f ≫ ·) hρ.symm)
  have e {T : Prestack k} (g : spreadPrestack X B (Labels.{u} 0) ⟶ T) :
      (f ≫ ρ) ≫ strictPullback.fst _ x hx ≫ g = toPoint S ≫ o ≫ g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hs.trans hf)).trans
      (Category.assoc _ _ _))
  obtain ⟨m, hm, -⟩ := exists_arrow_of_square (e _) κ ε
  refine exists_localSystems_of_crystals hH hη hL hV₀ hc₀ hw hN hψ hβ hs m fun b => ?_
  obtain ⟨E, p, a, κ', hp, ha, hκ, h⟩ := h b
  obtain ⟨m', hm', hm''⟩ := exists_arrow_of_square (e _) κ' ε
  exact ⟨E, p, a, m', hp, ha, hm'.trans ((NerveChain.arrow_comp_congr (mk_map_congr rfl hκ)
    rfl).trans hm.symm), h.trans (hm'' a)⟩

end SatakeTheory.CoarseFunctor

end
