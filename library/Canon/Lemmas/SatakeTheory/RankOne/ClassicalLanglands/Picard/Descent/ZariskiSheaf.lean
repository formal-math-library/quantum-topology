import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiDescent

/-!
# The rigidified Picard functor is a Zariski sheaf

Let `X` be a scheme over `B` with a section `x` and `S` a scheme over `B` such that the functions
of every open `V` of `S` give all functions over the preimage of `V` in `X ×_B S`, as happens for
`X` proper with geometrically connected and reduced fibres over a field. Then the rigidified
Picard functor satisfies the sheaf condition for every open cover of `S`.

## Main results

* `AlgebraicGeometry.isSheafFor_rigidifiedPicard`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {B : Scheme.{u}} {X : Over B}

/-- What an isomorphism of rigidified line bundles is, for given modules and trivialisations. -/
theorem isomorphic_mk_iff {x : 𝟙_ (Over B) ⟶ X} {S : Over B} {M M' : (X ⊗ S).left.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (α : (Scheme.Modules.pullback (sectionAlong x S).left).obj M ≅
      SheafOfModules.unit S.left.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (sectionAlong x S).left).obj M' ≅
      SheafOfModules.unit S.left.ringCatSheaf) :
    RigidifiedLineBundle.Isomorphic (x := x) ⟨⟨M, hM⟩, α⟩ ⟨⟨M', hM'⟩, α'⟩ ↔
      ∃ e : M ≅ M', (Scheme.Modules.pullback (sectionAlong x S).left).map e.hom ≫ α'.hom =
        α.hom :=
  Iff.rfl

/-- What an isomorphism of inverse images of rigidified line bundles is. -/
theorem isomorphic_pullback_iff {x : 𝟙_ (Over B) ⟶ X} {S S' T : Over B}
    (L : RigidifiedLineBundle x S) (L' : RigidifiedLineBundle x S') (f : T ⟶ S) (g : T ⟶ S') :
    (L.pullback f).Isomorphic (L'.pullback g) ↔
      ∃ e : (Scheme.Modules.pullback (X ◁ f).left).obj L.bundle.1 ≅
          (Scheme.Modules.pullback (X ◁ g).left).obj L'.bundle.1,
        (Scheme.Modules.pullback (sectionAlong x T).left).map e.hom ≫
            (Scheme.Modules.pullbackTrivialisation (sectionAlong_naturality x g)
              L'.rigidification).hom =
          (Scheme.Modules.pullbackTrivialisation (sectionAlong_naturality x f)
            L.rigidification).hom :=
  isomorphic_mk_iff (M := (Scheme.Modules.pullback (X ◁ f).left).obj L.bundle.1)
    (M' := (Scheme.Modules.pullback (X ◁ g).left).obj L'.bundle.1)
    ((Scheme.LineBundle.pullback (X ◁ f).left).obj L.bundle).2
    ((Scheme.LineBundle.pullback (X ◁ g).left).obj L'.bundle).2
    (Scheme.Modules.pullbackTrivialisation (sectionAlong_naturality x f) L.rigidification)
    (Scheme.Modules.pullbackTrivialisation (sectionAlong_naturality x g) L'.rigidification)

section

open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

/-- Two trivialised modules become isomorphic over a member of a cover, compatibly with the
trivialisations. -/
def IsoOver {P Q S T : Scheme.{u}} {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) {L L' : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf)
    (α' : (pullback s).obj L' ≅ SheafOfModules.unit S.ringCatSheaf) : Prop :=
  ∃ e : (pullback m).obj L ≅ (pullback m).obj L',
    (pullback s').map e.hom ≫ (pullbackTrivialisation h α').hom = (pullbackTrivialisation h α).hom

variable {Z T : Scheme.{u}} {p : Z ⟶ T} {σ : T ⟶ Z} {ι : Type u} {Zi Ti : ι → Scheme.{u}}
  {m : ∀ i, Zi i ⟶ Z} {j : ∀ i, Ti i ⟶ T} {σi : ∀ i, Ti i ⟶ Zi i}
  [∀ i, IsOpenImmersion (m i)] [∀ i, IsOpenImmersion (j i)]

/-- Trivialised invertible modules isomorphic on each member of a cover are isomorphic. -/
theorem exists_iso_of_forall_isoOver (hσ : σ ≫ p = 𝟙 T)
    (hp : ∀ V : T.Opens, Function.Surjective (p.app V))
    (h : ∀ i, σi i ≫ m i = j i ≫ σ) (hm : ∀ i, (m i).opensRange = p ⁻¹ᵁ (j i).opensRange)
    (hcov : ⨆ i, (j i).opensRange = ⊤) {L L' : Z.Modules} (hL : IsInvertible L)
    (hL' : IsInvertible L')
    (α : (pullback σ).obj L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (pullback σ).obj L' ≅ SheafOfModules.unit T.ringCatSheaf)
    (he : ∀ i, IsoOver (h i) α α') :
    ∃ e : L ≅ L', (pullback σ).map e.hom ≫ α'.hom = α.hom :=
  exists_iso_trivialised hσ hp h hm hcov hL hL' α α' he

end

/-- Isomorphic inverse images of rigidified line bundles are isomorphic over the member. -/
theorem isoOver_of_isomorphic {x : 𝟙_ (Over B) ⟶ X} {S T : Over B} (L L' : RigidifiedLineBundle x S)
    (f : T ⟶ S) (h : (L.pullback f).Isomorphic (L'.pullback f)) :
    IsoOver (sectionAlong_naturality x f) L.rigidification L'.rigidification :=
  (isomorphic_pullback_iff L L' f f).1 h

open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
    Limits in
/-- The rigidified Picard functor satisfies the sheaf condition for open covers. -/
theorem isSheafFor_rigidifiedPicard (x : 𝟙_ (Over B) ⟶ X) {S : Over B}
    (hS : ∀ V : S.left.Opens, Function.Surjective ((snd X S).left.app V))
    {ι : Type u} {U : ι → Over B} (j : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (j i).left]
    (hcov : ⨆ i, (j i).left.opensRange = ⊤) :
    Presieve.IsSheafFor (rigidifiedPicard x) (Presieve.ofArrows U j) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro c hc
  have hex : ∀ i, ∃ L : RigidifiedLineBundle x (U i),
      (Quotient.mk (RigidifiedLineBundle.setoid x (U i)) L) = c i :=
      fun i ↦ Quotient.exists_rep (c i)
  choose L hL using hex
  have hσ := sectionAlong_snd x S
  have hm := fun i ↦ opensRange_whiskerLeft_left X (j i)
  have sq := fun i ↦ sectionAlong_naturality x (j i)
  have ht : ∀ i l, ∃ t : ∀ W : (X ⊗ S).left.Opens,
      W ≤ (snd X S).left ⁻¹ᵁ ((j i).left.opensRange ⊓ (j l).left.opensRange) →
        (Γ((pushforward (X ◁ j i).left).obj (L i).bundle.1, W) →ₗ[Γ((X ⊗ S).left, W)]
          Γ((pushforward (X ◁ j l).left).obj (L l).bundle.1, W)),
      (∀ {W W'} (hW : W ≤ (snd X S).left ⁻¹ᵁ ((j i).left.opensRange ⊓ (j l).left.opensRange))
        (e : W' ≤ W) y, ((pushforward (X ◁ j l).left).obj (L l).bundle.1).res e (t W hW y) =
          t W' (e.trans hW) (((pushforward (X ◁ j i).left).obj (L i).bundle.1).res e y)) ∧
      ∀ W hW y, valueFamily (sq l) hσ (L l).rigidification inf_le_right W hW (t W hW y) =
        valueFamily (sq i) hσ (L i).rigidification inf_le_left W hW y := by
    intro i l
    let R : Over B := Over.mk (pullback.fst (j i).left (j l).left ≫ (U i).hom)
    let a : R ⟶ U i := Over.homMk (pullback.fst (j i).left (j l).left)
    let b : R ⟶ U l := Over.homMk (pullback.snd (j i).left (j l).left) (by
      change pullback.snd _ _ ≫ (U l).hom = pullback.fst _ _ ≫ (U i).hom
      rw [← Over.w (j l), ← Over.w (j i), pullback.condition_assoc])
    have hab : b ≫ j l = a ≫ j i := Over.OverMorphism.ext pullback.condition.symm
    have : IsOpenImmersion a.left :=
      inferInstanceAs (IsOpenImmersion (pullback.fst (j i).left (j l).left))
    have : IsOpenImmersion b.left :=
      inferInstanceAs (IsOpenImmersion (pullback.snd (j i).left (j l).left))
    have hm' : (X ◁ b).left ≫ (X ◁ j l).left = (X ◁ a).left ≫ (X ◁ j i).left := by
      rw [← Over.comp_left, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, hab]
    obtain ⟨e, he⟩ := (isomorphic_pullback_iff (L i) (L l) a b).1 (by
      refine Quotient.exact (s := RigidifiedLineBundle.setoid x R) ?_
      have h0 := hc i l R a b hab.symm
      rw [← hL i, ← hL l] at h0
      exact h0)
    have hk : (a.left ≫ (j i).left).opensRange = (j i).left.opensRange ⊓ (j l).left.opensRange :=
      Opens.ext (IsOpenImmersion.range_pullback_to_base_of_left (j i).left (j l).left)
    have : IsOpenImmersion (a ≫ j i).left := by rw [Over.comp_left]; infer_instance
    have hrange : ((X ◁ a).left ≫ (X ◁ j i).left).opensRange =
        (snd X S).left ⁻¹ᵁ ((j i).left.opensRange ⊓ (j l).left.opensRange) := by
      have h0 := opensRange_whiskerLeft_left X (a ≫ j i)
      simp only [MonoidalCategory.whiskerLeft_comp, Over.comp_left] at h0
      exact h0.trans (congrArg _ hk)
    obtain ⟨t, ht, htv⟩ := exists_transition (sq i) (sq l) (sectionAlong_naturality x a)
      (sectionAlong_naturality x b) hm' (congrArg CommaMorphism.left hab) (L i).rigidification
      (L l).rigidification e he
      (by rw [hk]; exact preimage_le_of_le hσ hrange.le)
    exact ⟨fun W hW ↦ t W (hW.trans hrange.ge), fun hW e y ↦ ht (hW.trans hrange.ge) e y,
      fun W hW y ↦ htv W (hW.trans hrange.ge) _ _ y⟩
  obtain ⟨G, hG, a, e, he⟩ := exists_glued_trivialised hσ hS sq hm hcov (fun i ↦ (L i).bundle.1)
    (fun i ↦ (L i).bundle.2) (fun i ↦ (L i).rigidification) ht
  let G' : RigidifiedLineBundle x S := ⟨⟨G, hG⟩, a⟩
  let g : (rigidifiedPicard x).obj (op S) := Quotient.mk'' G'
  have hG' : ∀ i, (rigidifiedPicard x).map (j i).op g = c i := fun i ↦
    (Quotient.sound (s := RigidifiedLineBundle.setoid x (U i))
      (show (G'.pullback (j i)).Isomorphic (L i) from ⟨e i, he i⟩)).trans (hL i)
  refine ⟨g, hG', fun q hq ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M : RigidifiedLineBundle x S,
      (Quotient.mk (RigidifiedLineBundle.setoid x S) M) = q := Quotient.exists_rep q
  refine Quotient.sound (s := RigidifiedLineBundle.setoid x S)
    (exists_iso_of_forall_isoOver hσ hS sq hm hcov M.bundle.2 hG M.rigidification a fun i ↦ ?_)
  exact isoOver_of_isomorphic M G' (j i)
    (Quotient.exact (s := RigidifiedLineBundle.setoid x (U i)) ((hq i).trans (hG' i).symm))

end SatakeTheory.RankOne.AlgebraicGeometry
