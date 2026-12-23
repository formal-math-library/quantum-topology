import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalArrows
import Canon.Lemmas.CategoryTheory.Monoidal.PushProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedHom

/-!
# Lifts of internal homomorphisms from couniversal arrows

Let `D` have the convolution product of the objects over a commutative monoid object.  Let an object
`c` with a pushforward and an adjoint pair of endofunctors of the source of a functor `N` to `D` be
given, and couniversal arrows to the values of `N` from the exterior products of `c` with the values
of `N` on the right adjoint, over some bases.  Then internal homomorphisms from the pushforward of
`c` to the values of `N` lift for the maps from all pushforwards from these bases.  The lifts are
natural along maps of the bases and of `c` if the couniversal arrows are.

## Main definitions and results

* `CategoryTheory.HasPush.homLift`: the lifts.
* `CategoryTheory.HasPush.naturalAlong_homLift`: maps of the bases.
* `CategoryTheory.HasPush.homEquiv_homLift_comp`: maps of `c`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory GradedSystem

noncomputable section

namespace CategoryTheory.HasPush

open TensorPullback SatakeTheory.CoarseFunctor

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  [CartesianMonoidalCategory S] {U A : S} [MonObj U] {d : A ⟶ U} {c : 𝒜 A} {D : Type*} [Category* D]
  {E : D ⥤ 𝒜 U}

theorem pushMap_id [E.Full] [E.Faithful] (h : HasPush F d c E) :
    h.pushMap h (𝟙 A) (Category.id_comp d) (F.idIso c).hom = 𝟙 _ := by
  refine h.hom_ext ?_
  rw [arrow_comp_pushMap, E.map_id, (F.map d).map_id, Category.comp_id, ← Category.assoc,
    F.idIso_naturality, Category.assoc, F.idIso_comp, Category.comp_id]

attribute [local instance] Hom.monoid Hom.commMonoid

variable [BraidedCategory S] [IsCommMonObj U] [E.IsEquivalence] [HasConvolution F U]
  (h : HasPush F d c E) {κ : Type*} {B : κ → S} {b : ∀ j, B j ⟶ U}
  (hB : ∀ j (a : 𝒜 (B j)), HasPush F (b j) a E) {V : κ → S} {t : ∀ j, V j ⟶ A}
  {t₁ : ∀ j, V j ⟶ B j} (hV : ∀ j, IsLimit (BinaryFan.mk (t j) (t₁ j))) {m : ∀ j, V j ⟶ U}
  (hm : ∀ j, (t j ≫ d) * (t₁ j ≫ b j) = m j) {C : Type*} [Category* C] {N : C ⥤ D} {L R : C ⥤ C}
  (adj : L ⊣ R) (θ : CouniversalArrows F t t₁ b m (N ⋙ E) c R)

/-- **Internal homomorphisms lift** if there are couniversal arrows. -/
def homLift :
    letI := convolution F E
    HomLift (fun i : Σ j, 𝒜 (B j) => (hB i.1 i.2).push) N h.push :=
  letI := convolution F E
  { left := L
    right := R
    adj := adj
    homEquiv i X := h.couniversalEquiv (hB i.1 i.2) (hV i.1) (hm i.1) (θ.arrow i.1 X)
      (θ.bijective i.1 X i.2)
    homEquiv_comp i _ _ f g := (h.couniversalEquiv_comp (hB i.1 i.2) (hV i.1) (hm i.1) _ _
      (θ.natural i.1 f) g) }

variable {θ}

/-- The lifts are natural along the maps of pushforwards over an automorphism of a base if the
couniversal arrows are. -/
theorem naturalAlong_homLift {j : κ} {r : B j ⟶ B j} {s : V j ⟶ V j} {ht : s ≫ t j = t j ≫ 𝟙 A}
    {ht₁ : s ≫ t₁ j = t₁ j ≫ r} {w : r ≫ b j = b j} {hs : s ≫ m j = m j}
    (hθ : θ.IsNaturalAlong ht ht₁ w hs) {a : 𝒜 (B j)} (f : a ⟶ (F.map r).obj a) :
    letI := convolution F E
    (h.homLift hB hV hm adj θ).NaturalAlong ⟨j, a⟩ ((hB j a).pushMap (hB j a) r w f) := by
  let := convolution F E
  intro X (g : (hB j a).push ⟶ N.obj (R.obj X))
  have e := h.couniversalEquiv_pushMap_comp (hB j a) (hV j) (hm j) h (hB j a) (hV j) (hm j)
    (Category.id_comp d) (F.idIso c).hom w f ht ht₁ (θ.bijective j X a) (θ.bijective j X a)
    (ρ := 𝟙 _) (by simpa [pullExterior] using (hθ X).symm) g
  rwa [Category.comp_id, pushMap_id, id_tensorHom] at e

variable {c' : 𝒜 A} (h' : HasPush F d c' E) {L' R' : C ⥤ C} (adj' : L' ⊣ R')
  {θ' : CouniversalArrows F t t₁ b m (N ⋙ E) c' R'}

/-- **An edge of objects gives a map of the lifts.** -/
theorem homEquiv_homLift_comp {r : A ⟶ A} (w : r ≫ d = d) {f : c ⟶ (F.map r).obj c'}
    {s : ∀ j, V j ⟶ V j} {ht : ∀ j, s j ≫ t j = t j ≫ r} {ht₁ : ∀ j, s j ≫ t₁ j = t₁ j ≫ 𝟙 (B j)}
    {hs : ∀ j, s j ≫ m j = m j} {X : C} {ρ : R'.obj X ⟶ R.obj X}
    (hρ : θ.IsCompatible θ' f ht ht₁ hs ρ) (i : Σ j, 𝒜 (B j))
    (g : (hB i.1 i.2).push ⟶ N.obj (R'.obj X)) :
    letI := convolution F E
    (h.homLift hB hV hm adj θ).homEquiv i X (g ≫ N.map ρ) =
      h.pushMap h' r w f ▷ _ ≫ (h'.homLift hB hV hm adj' θ').homEquiv i X g := by
  let := convolution F E
  have e := h.couniversalEquiv_pushMap_comp (hB i.1 i.2) (hV i.1) (hm i.1) h' (hB i.1 i.2)
    (hV i.1) (hm i.1) w f (Category.id_comp (b i.1)) (F.idIso i.2).hom (ht i.1) (ht₁ i.1)
    (θ.bijective i.1 X i.2) (θ'.bijective i.1 X i.2) (hρ i.1) g
  rwa [pushMap_id, Category.id_comp, tensorHom_id] at e

end CategoryTheory.HasPush

end
