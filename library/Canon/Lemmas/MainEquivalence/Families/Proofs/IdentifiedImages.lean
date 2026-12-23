import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentifiedChains
import Canon.Lemmas.MainEquivalence.Families.SelectedImages

/-!
# Images of chains over the operation with identified labels

The chains at points of the cover that permutations fix have images over all operations of the
action.  Over the source these can be taken to be the images of the chains over the given labels,
and over the middle those of the chains over the identified labels.

## Main results

* `SatakeTheory.MainEquivalence.Deck.exists_baseImages_of_injective`: images over given operations.
* `SatakeTheory.MainEquivalence.IdentifiedChains.exists_images`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

/-- **Images over given operations** can be prescribed. -/
theorem Deck.exists_baseImages_of_injective {G : Type} [Group G] {S O : Type u} [Category.{0} S]
    [Category.{0} O] {F : S ⥤ O} {h : Deck.Action G F} {π : O ⥤ FinPtd.{u}} {e₀ e₁ : S}
    {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card}
    {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
      positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
    {A C D : Type*} [Category* A] [Category* C] [Category* D] {p : C ⥤ Operation π × A} {q : D ⥤ A}
    {c : Deck.ActedChains he₀ he₁ hr p q} (E₀ : Deck.BaseImages c) {J : Type*}
    {B : J → Deck.BaseOperation π h} (hB : Function.Injective B) {y : J → D → C}
    (φ : ∀ j x, c.chain.obj x ⟶ y j x)
    (hφ : ∀ j x, p.IsHomLift (Prod.mkHom ((B j).map he₀ he₁ hr) (𝟙 (q.obj x))) (φ j x)) :
    ∃ I : Deck.BaseImages c, ∀ j x, ∃ e : I.obj (B j) x = y j x,
      I.hom (B j) x ≫ eqToHom e = φ j x := by
  obtain ⟨I, -, hI⟩ := Deck.exists_baseImages E₀ (fun b => ∃ j, B j = b)
    (fun _ hb => y hb.choose) (fun _ hb => φ hb.choose) fun b hb x => by
      have := hφ hb.choose x
      rwa [hb.choose_spec] at this
  refine ⟨I, fun j x => ?_⟩
  have hj : ∃ i, B i = B j := ⟨j, rfl⟩
  have h := hI (B j) hj x
  rwa [hB hj.choose_spec] at h

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)
  {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i)
  {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  [Mono (lift v p)] {D : ClassicalPrestack k}
  (x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory)

variable {hl hG χ hχ hq d hd hb hφ hz x} (c : IdentifiedChains hl hG χ hχ hq d hd hb hφ hz x)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))

/-- **Images of the chains at points that permutations fix**: over the source those of the given
chains, over the middle those of the chains over the identified labels. -/
theorem IdentifiedChains.exists_images
    (hp : ∀ (a : HeckeChain χ hχ) {d} (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
      ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ) :
    ∃ I : Deck.BaseImages c.acted,
      (∀ (σ : G) s a, ∃ e, I.hom ⟨⟨0⟩, ⟨0⟩, σ, 𝟙 _, s⟩ a ≫ eqToHom e =
        c.given.app a ≫ E.hom ⟨⟨0⟩, ⟨0⟩, σ.1, 𝟙 _, s⟩ (x.obj a)) ∧
      ∀ s a, ∃ (y : HeckeChain χ hχ) (ζ : c.chain.obj a ⟶ y), ∀ σ : G,
        ∃ e, I.hom ⟨⟨1⟩, ⟨1⟩, σ, 𝟙 _, s⟩ a ≫ eqToHom e = c.identified.app a ≫ ζ := by
  let T := HeckeChain.toBase χ hχ
  let B₀ (σ : G) (s) : Deck.BaseOperation toFinPtd (identifyAction.{u + 1} hl hG) :=
    ⟨⟨0⟩, ⟨0⟩, σ, 𝟙 _, s⟩
  let B₁ (σ : G) (s) : Deck.BaseOperation toFinPtd (identifyAction.{u + 1} hl hG) :=
    ⟨⟨1⟩, ⟨1⟩, σ, 𝟙 _, s⟩
  let m (b : Deck.BaseOperation toFinPtd (identifyAction.{u + 1} hl hG)) :=
    b.map Stages.isInitial Stages.isTerminal (positionMap_identifyAction hl hG)
  have h₀ (σ s a) : T.IsHomLift (Prod.mkHom (m (B₀ σ s)) (𝟙 (D.p.obj a)))
      (c.given.app a ≫ E.hom ⟨⟨0⟩, ⟨0⟩, σ.1, 𝟙 _, s⟩ (x.obj a)) := by
    have hE : ∀ {A : CommAlgCat.{u} k} (_ : (fiberProduct φ (pairsToBase L)).p.obj (x.obj a) = A),
        T.IsHomLift (Prod.mkHom ((⟨⟨0⟩, ⟨0⟩, σ.1, 𝟙 _, s⟩ : Deck.BaseOperation toFinPtd
          (labelsAction n)).map Ends.isInitial Ends.isTerminal positionMap_labelsAction) (𝟙 A))
            (E.hom ⟨⟨0⟩, ⟨0⟩, σ.1, 𝟙 _, s⟩ (x.obj a)) := by
      rintro _ rfl
      exact E.isHomLift _ _
    have h := isHomLift_comp (c.isHomLift_given a) (hE (CategoryTheory.Functor.congr_obj x.w a))
    refine Eq.mp (congrArg (fun f => T.IsHomLift f _) (Prod.ext
      (Operation.Hom.ext (Category.id_comp _) ?_) (Category.comp_id _))) h
    exact (Category.assoc (permuteBeside (σ.1⁻¹)⁻¹) (colourAction n id) (moduleDiagonal l)).trans
      (congrArg (permuteBeside (σ.1⁻¹)⁻¹ ≫ ·) (colourAction_comp_moduleDiagonal hl))
  have h₁ (s a) : ∃ (y : HeckeChain χ hχ) (ζ : c.chain.obj a ⟶ y), ∀ σ,
      T.IsHomLift (Prod.mkHom (m (B₁ σ s)) (𝟙 (D.p.obj a))) (c.identified.app a ≫ ζ) := by
    let o : ModuleOperation.toOperation.obj (mapOperation (colourAction r id)) ⟶ (B₁ 1 s).value :=
      { pre := 𝟙 _
        post := colourAction r id
        fac := (Category.id_comp _).trans ((congrArg (· ≫ colourAction r id)
          (Category.id_comp (𝟙 _))).trans (Category.id_comp _))
        map_root := (congrArg (positionMap toFinPtd · s) (Category.id_comp _).symm).trans
          (positionMap_identifyAction hl hG 1 ⟨1⟩ s) }
    obtain ⟨y, ζ, hζ⟩ := hp (c.chain.obj a) (eqToHom
      (CategoryTheory.Functor.congr_obj c.chain_comp a) ≫ Prod.mkHom o (𝟙 (D.p.obj a)))
    refine ⟨y, ζ, fun σ => Eq.mp (congrArg (fun f => T.IsHomLift f _) (Prod.ext
      (Operation.Hom.ext (Category.comp_id _) ((Category.comp_id _).trans
        (Category.id_comp _).symm)) (Category.comp_id _))) (isHomLift_comp
          (c.isHomLift_identified a) ((IsHomLift.lift_eqToHom_comp_iff _ _ _ _).1 hζ))⟩
  choose y ζ h₁ using h₁
  have hB : Function.Injective
      (Sum.elim (fun s : G × _ => B₀ s.1 s.2) fun s : G × _ => B₁ s.1 s.2) := by
    rintro (⟨σ, s⟩ | ⟨σ, s⟩) (⟨τ, t⟩ | ⟨τ, t⟩) h <;> cases h <;> rfl
  obtain ⟨I₀⟩ := Deck.nonempty_baseImages c.acted hp
  obtain ⟨I, hI⟩ := Deck.exists_baseImages_of_injective I₀ hB (y := Sum.elim
    (fun s a => E.obj ⟨⟨0⟩, ⟨0⟩, s.1.1, 𝟙 _, s.2⟩ (x.obj a)) fun s a => y s.2 a)
    (Sum.rec (fun s a => c.given.app a ≫ E.hom ⟨⟨0⟩, ⟨0⟩, s.1.1, 𝟙 _, s.2⟩ (x.obj a))
      fun s a => c.identified.app a ≫ ζ s.2 a)
    (Sum.rec (fun s => h₀ s.1 s.2) fun s a => h₁ s.2 a s.1)
  exact ⟨I, fun σ s => hI (.inl (σ, s)), fun s a => ⟨y s a, ζ s a, fun σ => hI (.inr (σ, s)) a⟩⟩

end SatakeTheory.MainEquivalence

end
