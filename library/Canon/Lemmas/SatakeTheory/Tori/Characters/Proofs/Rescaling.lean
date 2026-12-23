import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Determined
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LocusBaseChange

/-!
# Natural maps with given value at a constant tuple

Let `F` and `G` be functors to sheaves on the spread prestack `B_{X^J}` with the same parts `E l`,
naturally.  A natural isomorphism of their values at one constant tuple `x` gives natural
automorphisms of the values of the `E l`.  If at an object `M` these come from automorphisms of `M`
and `F M` is a pushforward as in `exists_isIso_of_characterParts`, then the isomorphism at `M` is
the value of exactly one map `F M ⟶ G M`, an isomorphism.

## Main results

* `SatakeTheory.Tori.exists_iso_of_couniversal`: parts of isomorphic functors;
* `SatakeTheory.Tori.exists_isIso_of_constantTuple`: the isomorphism.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- **Isomorphic functors have isomorphic parts.** -/
theorem exists_iso_of_couniversal {𝓜 C D : Type*} [Category* 𝓜] [Category* C] [Category* D]
    {F₀ : D ⥤ C} {E E' : 𝓜 ⥤ D} {F G : 𝓜 ⥤ C} {a : E ⋙ F₀ ⟶ F} {b : E' ⋙ F₀ ⟶ G}
    (ha : ∀ M N, Function.Bijective fun f : N ⟶ E.obj M => F₀.map f ≫ a.app M)
    (hb : ∀ M N, Function.Bijective fun f : N ⟶ E'.obj M => F₀.map f ≫ b.app M) (φ : F ≅ G) :
    ∃ α : E ≅ E', ∀ M, F₀.map (α.hom.app M) ≫ b.app M = a.app M ≫ φ.hom.app M := by
  choose α hα using fun M => (hb M (E.obj M)).2 (a.app M ≫ φ.hom.app M)
  choose β hβ using fun M => (ha M (E'.obj M)).2 (b.app M ≫ φ.inv.app M)
  simp only at hα hβ
  refine ⟨NatIso.ofComponents (fun M => ⟨α M, β M, (ha M _).1 ?_, (hb M _).1 ?_⟩)
    fun {M M'} m => (hb M' _).1 ?_, hα⟩
  · simp [hβ, reassoc_of% (hα M)]
  · simp [hα, reassoc_of% (hβ M)]
  · have h₁ := a.naturality m
    have h₂ := b.naturality m
    have h₃ := φ.hom.naturality m
    simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
    simp only [Functor.map_comp, Category.assoc, hα]
    rw [reassoc_of% h₁, h₃, h₂, reassoc_of% (hα M)]

/-- The parts over a locus, for functors whose values there are isomorphic. -/
theorem exists_iso_restrict {𝓜 C C₀ D D₀ : Type*} [Category* 𝓜] [Category* C] [Category* C₀]
    [Category* D] [Category* D₀] {F₁ : D ⥤ C} {F₀ : D₀ ⥤ C₀} {s : D ⥤ D₀} {t : C ⥤ C₀}
    (θ : F₁ ⋙ t ≅ s ⋙ F₀) (hθ : ∀ {E : D} {G : C} (b : F₁.obj E ⟶ G),
      (∀ N, Function.Bijective fun f : N ⟶ E => F₁.map f ≫ b) →
        ∀ N₀, Function.Bijective fun f : N₀ ⟶ s.obj E => F₀.map f ≫ θ.inv.app E ≫ t.map b)
    {E : 𝓜 ⥤ D} {F G : 𝓜 ⥤ C} (a : E ⋙ F₁ ⟶ F)
    (ha : ∀ M N, Function.Bijective fun f : N ⟶ E.obj M => F₁.map f ≫ a.app M) (b : E ⋙ F₁ ⟶ G)
    (hb : ∀ M N, Function.Bijective fun f : N ⟶ E.obj M => F₁.map f ≫ b.app M)
    (φ₀ : F ⋙ t ≅ G ⋙ t) :
    ∃ α : E ⋙ s ≅ E ⋙ s, ∀ M (g : E.obj M ⟶ E.obj M), s.map g = α.hom.app M →
      t.map (a.app M) ≫ φ₀.hom.app M = t.map (F₁.map g ≫ b.app M) := by
  let res : ∀ {F : 𝓜 ⥤ C}, (E ⋙ F₁ ⟶ F) → ((E ⋙ s) ⋙ F₀ ⟶ F ⋙ t) := fun a =>
    Functor.whiskerLeft E θ.inv ≫ Functor.whiskerRight a t
  obtain ⟨α, hα⟩ := exists_iso_of_couniversal (a := res a) (b := res b)
    (fun M => hθ (a.app M) (ha M)) (fun M => hθ (b.app M) (hb M)) φ₀
  refine ⟨α, fun M g hg => ?_⟩
  have h₁ := hα M
  have h₂ := θ.inv.naturality g
  simp only [res, ← hg, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc, Functor.comp_map] at h₁ h₂
  rw [← cancel_epi (θ.inv.app (E.obj M)), Functor.map_comp, ← reassoc_of% h₂, h₁]

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J] [Nonempty J] {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ) [IsProper X.hom] {𝓜 : Type*} [Category* 𝓜]
  {F G : 𝓜 ⥤ qcohHo.obj (op (spreadPrestack X B J))}
  {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B κ} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left)

include hβ in
/-- A natural isomorphism of the values at a constant tuple changes the parts by natural
automorphisms. -/
theorem exists_iso_constantTuple {l : J → Λ} {E : 𝓜 ⥤ qcohHo.obj (op (tuplesDeRham X J))}
    (a : E ⋙ characterFunctor X χ l ⟶ F) (ha : ∀ M N, Function.Bijective fun f : N ⟶ E.obj M =>
      (characterFunctor X χ l).map f ≫ a.app M)
    (b : E ⋙ characterFunctor X χ l ⟶ G) (hb : ∀ M N, Function.Bijective fun f : N ⟶ E.obj M =>
      (characterFunctor X χ l).map f ≫ b.app M)
    (φ₀ : F ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ≅
      G ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)) :
    ∃ α : E ⋙ sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default) ≅
        E ⋙ sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default),
      ∀ (M : 𝓜) (g : E.obj M ⟶ E.obj M),
        (sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default)).map g = α.hom.app M →
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map (a.app M) ≫
            φ₀.hom.app M = (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map
              ((characterFunctor X χ l).map g ≫ b.app M) := by
  have sq := isPullback_constantTuple hβ J
  obtain ⟨S₀, O₀, h₀, -, hs, hU⟩ := exists_cutOut_constantTuple x fun _ : J => default
  have w : (β ≫ spreadDiagonal X B fun _ : J => default) ≫ spreadProj X B J =
      π ≫ x ≫ tuplesDiagonal X fun _ : J => default :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨θ, hθ⟩ := exists_iso_couniversal_locus h₀ w hs (hU sq) (characterClass X χ J (.ofAdd l))
  exact exists_iso_restrict θ hθ a ha b hb φ₀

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
  [SmoothOfRelativeDimension 1 X.hom] (hB : IsDerivedStack B.obj) (hP : IsPerfectArtinStack B)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))

include hβ hψ hB hP hχ in
/-- **Natural isomorphisms at a constant tuple** are the values of isomorphisms. -/
theorem exists_isIso_of_constantTuple {E : (J → Λ) → 𝓜 ⥤ qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, E l ⋙ characterFunctor X χ l ⟶ F) (ha : ∀ l M N, Function.Bijective
      fun f : N ⟶ (E l).obj M => (characterFunctor X χ l).map f ≫ (a l).app M)
    (b : ∀ l, E l ⋙ characterFunctor X χ l ⟶ G) (hb : ∀ l M N, Function.Bijective
      fun f : N ⟶ (E l).obj M => (characterFunctor X χ l).map f ≫ (b l).app M)
    (φ₀ : F ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default) ≅
      G ⋙ sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)) {M : 𝓜}
    (hM : ∀ l (α : E l ⋙ sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default) ≅
      E l ⋙ sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default)), ∃ w : M ≅ M,
        (sheafPullback (x ≫ tuplesDiagonal X fun _ : J => default)).map ((E l).map w.hom) =
          α.hom.app M)
    {T : Prestack k} {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
    (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {L : qcohHo.obj (op T)}
    (v : (sheafPullback σ).obj (F.obj M) ⟶ L)
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ F.obj M => (sheafPullback σ).map f ≫ v)
    (hdeg : ∀ (r : Setoid J) l (m : ℤ), m < 0 → Subsingleton
      ((sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj ((E l).obj M) ⟶
        (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj
          (((E l).obj M)⟦m⟧)))
    (hend : ∀ (r : Setoid J) l
      (f f' : (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj
        ((E l).obj M) ⟶
          (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj ((E l).obj M)),
      (sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)).map f =
        (sheafPullback (x ≫ tuplesDiagonal X fun _ : Quotient r => default)).map f' → f = f') :
    (∀ m : ℤ, m < 0 → Subsingleton (F.obj M ⟶ (G.obj M)⟦m⟧)) ∧
      (∀ φ φ' : F.obj M ⟶ G.obj M,
        (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ =
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ' → φ = φ') ∧
        ∃ φ : F.obj M ⟶ G.obj M, IsIso φ ∧
          (sheafPullback (β ≫ spreadDiagonal X B fun _ : J => default)).map φ = φ₀.hom.app M := by
  choose α hα using fun l => exists_iso_constantTuple X χ hβ (a l) (ha l) (b l) (hb l) φ₀
  choose w hw using fun l => hM l (α l)
  obtain ⟨h₁, h₂, φ, hφ, -, h⟩ := exists_isIso_of_characterParts X hψ χ hB hχ
    (fun l => (a l).app M) (fun l => ha l M)
    (fun l => (characterFunctor X χ l).map ((E l).map (w l).hom) ≫ (b l).app M)
    (fun l N => (congrArg Function.Bijective (funext fun f => (congrArg (· ≫ (b l).app M)
      ((characterFunctor X χ l).map_comp f _)).trans (Category.assoc _ _ _))).mp
        ((hb l M N).comp ((E l).mapIso (w l)).homToEquiv.bijective))
    hP hσ hq v hv hβ hdeg hend (φ₀.hom.app M) fun l => hα l M _ (hw l)
  exact ⟨h₁, h₂, φ, hφ, h⟩

end SatakeTheory.Tori

end
