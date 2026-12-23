import Canon.Lemmas.CategoryTheory.Monoidal.PulledExterior
import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PowerTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PushPowers

/-!
# Tensor powers of pushforwards of pulled back objects

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let an
object over `T` that is pulled back from an object `a` over `Y₁` have a pushforward in `D`.  If a
power of `T` maps to `Y` and the projections come from maps `Y ⟶ Y₁`, then the exterior powers are
pulled back from the tensor products of the pullbacks of `a` to `Y`, and so are the arrows of which
the permutations of the factors of the tensor powers and the tensor powers of maps are pushforwards.

## Main definitions and results

* `CategoryTheory.GradedSystem.pulledPower`: exterior powers of pullbacks.
* `CategoryTheory.HasPush.exists_pushMap_pulled`: permutations of the factors.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep CategoryTheory.GradedSystem

noncomputable section

namespace CategoryTheory

open SatakeTheory.CoarseFunctor TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}

namespace GradedSystem

section Along

attribute [local instance] Hom.monoid Hom.commMonoid

variable {J : Type*} [Category* J] {G : J ⥤ S} {T A U : J} {d : T ⟶ U} {c : 𝒜 (G.obj T)}
  [CartesianMonoidalCategory J] [MonObj U] {n : ℕ} {p : Fin n → (A ⟶ T)} {Y Y₁ : S}
  {q : G.obj A ⟶ Y} {q₁ : G.obj T ⟶ Y₁} {π : Fin n → (Y ⟶ Y₁)}
  (hπ : ∀ j, q ≫ π j = G.map (p j) ≫ q₁) {a : 𝒜 Y₁} (k : c ⟶ (F.map q₁).obj a)

variable (d) in
/-- The exterior power of a pullback, as a pullback. -/
abbrev pulledPower : (tensorPow (placed (F.along G) d c) n).obj (powIndex (F.along G) d c n p) ⟶
    (F.map q).obj (tensorTuple fun j => (F.map (π j)).obj a) :=
  powImage (F := F.along G) d (F.map q) fun j => squareArrow (hπ j) k

instance [IsIso k] : IsIso (pulledPower d hπ k) :=
  isIso_powImage (F := F.along G) (F.map q) _ fun j => by
    change IsIso ((F.map (G.map (p j))).map k ≫ (F.comp rfl).hom.app a ≫
      (F.comp (hπ j)).inv.app a)
    infer_instance

end Along

end GradedSystem

namespace HasPush

attribute [local instance] Hom.monoid Hom.commMonoid

section

variable {U T A : S} {d : T ⟶ U} {c : 𝒜 T} [CartesianMonoidalCategory S] [BraidedCategory S]
  [MonObj U] [IsCommMonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 U} [E.IsEquivalence]
  [HasConvolution F U] (h : HasPush F d c E) {n : ℕ} {p : Fin n → (A ⟶ T)}
  (hp : ∀ {B : S} (q : Fin n → (B ⟶ T)), ∃! f : B ⟶ A, ∀ j, f ≫ p j = q j)
  {σ : Equiv.Perm (Fin n)} {s : A ⟶ A} (hs : ∀ j, s ≫ p j = p (σ.symm j))

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] [BraidedCategory C] {Φ : C ⥤ 𝒜 A}
  [Φ.Braided] {X : Fin n → C} (k : ∀ j, (F.map (p j)).obj c ⟶ Φ.obj (X j))

/-- If the exterior power maps to the image of a tensor product, the arrow comes from this tensor
product. -/
theorem exists_pushMap_comp_powImage {Ψ : C ⥤ C} [Ψ.LaxMonoidal]
    (e : ∀ j, X (σ.symm j) ⟶ Ψ.obj (X j)) (τ : Φ ⋙ F.map s ⟶ Ψ ⋙ Φ) [NatTrans.IsMonoidal τ]
    (hk : ∀ j, (F.comp (hs j)).inv.app c ≫ (F.map s).map (k j) ≫ τ.app (X j) =
      k (σ.symm j) ≫ Φ.map (e j)) :
    letI := convolution F E
    letI := symmetricConvolution F E
    ∃ (w : s ≫ _ = _) (f : _ ⟶ (F.map s).obj _) (g : tensorTuple X ⟶ Ψ.obj (tensorTuple X)),
      (h.pow hp).pushMap (h.pow hp) s w f ≫ (h.powIso hp).hom =
          (h.powIso hp).hom ≫ (permPow h.push n σ).hom ∧
        f ≫ (F.map s).map (powImage d Φ k) ≫ τ.app (tensorTuple X) =
          powImage d Φ k ≫ Φ.map g := by
  have hs' : (tensorPow (placed F d c) n).restrict s (powIndex F d c n p) =
      powIndex F d c n fun j => p (σ.symm j) :=
    (restrict_powIndex s n p).trans (congrArg _ (funext hs))
  obtain ⟨w, f, hf, hf'⟩ := h.exists_pushMap_permPow hp hs'
  obtain ⟨_, g, hg⟩ := comesFromTuple_permPow (F := F) (d := d) (Φ := Φ) (P := p) (k := k) σ id
  refine ⟨w, f, g ≫ tupleMap Ψ e, hf', ?_⟩
  have h₁ : (powImage d (Ψ ⋙ Φ) fun j => k (σ.symm j) ≫ Φ.map (e j)) =
      powImage d Φ (fun j => k (σ.symm j)) ≫ Φ.map (tupleMap Ψ e) :=
    (congrArg (_ ≫ ·) (tupleMap_map _ _ _ _).symm).trans (Category.assoc _ _ _).symm
  rw [map_powImage Φ k s hs hs' τ, reassoc_of% hf, funext hk, h₁, Functor.map_comp]
  exact (reassoc_of% hg) _

end

section Along

variable {J : Type*} [Category* J] {G : J ⥤ S} {T A U : J} {d : T ⟶ U} {c : 𝒜 (G.obj T)}
  [CartesianMonoidalCategory J] [MonObj U] {n : ℕ} {p : Fin n → (A ⟶ T)} {Y Y₁ : S}
  {q : G.obj A ⟶ Y} {q₁ : G.obj T ⟶ Y₁} {π : Fin n → (Y ⟶ Y₁)}
  (hπ : ∀ j, q ≫ π j = G.map (p j) ≫ q₁) {a : 𝒜 Y₁} (k : c ⟶ (F.map q₁).obj a)

variable [BraidedCategory J] [IsCommMonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 (G.obj U)}
  [E.IsEquivalence] [HasConvolution (F.along G) U] (h : HasPush (F.along G) d c E)
  (hp : ∀ {B : J} (q : Fin n → (B ⟶ T)), ∃! f : B ⟶ A, ∀ j, f ≫ p j = q j)

/-- **Permutations of the factors** of a tensor power are pushforwards of pullbacks. -/
theorem exists_pushMap_pulled {σ : Equiv.Perm (Fin n)} {s : A ⟶ A}
    (hs : ∀ j, s ≫ p j = p (σ.symm j)) {r : Y ⟶ Y} (hr : ∀ j, r ≫ π j = π (σ.symm j))
    {x : G.obj A ⟶ Y} (hx : G.map s ≫ q = x) (hx' : q ≫ r = x) :
    letI := convolution (F.along G) E
    letI := symmetricConvolution (F.along G) E
    ∃ (w : s ≫ _ = _) (f : _ ⟶ (F.map (G.map s)).obj _)
      (g : (tensorTuple fun j => (F.map (π j)).obj a) ⟶ (F.map r).obj (tensorTuple _)),
      (h.pow hp).pushMap (h.pow hp) s w f ≫ (h.powIso hp).hom =
          (h.powIso hp).hom ≫ (permPow h.push n σ).hom ∧
        f ≫ (F.map (G.map s)).map (pulledPower d hπ k) ≫ (F.comp hx).hom.app _ =
          pulledPower d hπ k ≫ (F.map q).map g ≫ (F.comp hx').hom.app _ := by
  let τ : F.map q ⋙ (F.along G).map s ⟶ F.map r ⋙ F.map q := (F.comp hx).hom ≫ (F.comp hx').inv
  have hτ : NatTrans.IsMonoidal τ :=
    inferInstanceAs (NatTrans.IsMonoidal ((F.comp hx).hom ≫ (F.comp hx').inv))
  have hk (j : Fin n) : (F.comp ((G.map_comp _ _).symm.trans (congrArg G.map (hs j)))).inv.app c ≫
      (F.map (G.map s)).map (squareArrow (hπ j) k) ≫ (F.comp hx).hom.app _ ≫
        (F.comp hx').inv.app _ =
      squareArrow (hπ (σ.symm j)) k ≫ (F.map q).map ((F.comp (hr j)).inv.app a) := by
    have h₁ : G.map s ≫ G.map (p j) = G.map (p (σ.symm j)) := by rw [← G.map_comp, hs]
    have h₂ : x ≫ π j = G.map (p (σ.symm j)) ≫ q₁ := by rw [← hx', Category.assoc, hr, hπ]
    have h₃ := map_squareArrow (hπ j) k h₁ hx h₂ rfl
    have h₄ := F.comp_assoc hx' (hr j) (hπ (σ.symm j)) h₂ a
    have h₅ : (F.map q).map ((F.comp (hr j)).inv.app a) ≫
        (F.map q).map ((F.comp (hr j)).hom.app a) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
    rw [← cancel_mono ((F.map q).map ((F.comp (hr j)).hom.app a) ≫
      (F.comp (hπ (σ.symm j))).hom.app a)]
    simp only [Category.assoc]
    rw [reassoc_of% h₅, h₄, Iso.inv_hom_id_app_assoc, h₃, Iso.inv_hom_id_app_assoc,
      squareArrow_comp_hom]
  obtain ⟨w, f, g, hf, hg⟩ := h.exists_pushMap_comp_powImage hp hs
    (fun j => squareArrow (hπ j) k) (Φ := F.map q) (Ψ := F.map r)
    (fun j => (F.comp (hr j)).inv.app a) τ hk
  refine ⟨w, f, g, hf, ?_⟩
  have h₁ {X X' Y Z Z' : 𝒜 (G.obj A)} {f : X ⟶ Y} {f' : Y ⟶ Z} {b : Z ⟶ Z'} {i : X' ≅ Z'}
      {m : X ⟶ X'} (h : f ≫ f' ≫ b ≫ i.inv = m) : f ≫ f' ≫ b = m ≫ i.hom := by
    rw [← h]
    simp
  exact (h₁ (i := (F.comp hx').app _) hg).trans (Category.assoc _ _ _)

end Along

end HasPush

end CategoryTheory

end
