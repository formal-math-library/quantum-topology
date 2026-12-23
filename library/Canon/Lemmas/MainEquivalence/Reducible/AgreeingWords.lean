import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.TwistedValues

/-!
# Functors that agree on products

Two functors agree on the products of labels with the powers of an object when they agree on
families of objects that these products come from, with the maps of labels, the neighbouring factors
that change places and the labels that move.

## Main results

* `SatakeTheory.MainEquivalence.AgreeOnProducts.of_iso`: isomorphic functors.
* `SatakeTheory.MainEquivalence.agreeOnProducts_of_words`: products that come from words.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidRep SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒞 𝒞' 𝒰 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒞] [MonoidalCategory 𝒞]
  [SymmetricCategory 𝒞] [Category* 𝒞'] [Category* 𝒰] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.OplaxMonoidal] {J : 𝒟} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C}

/-- Agreement on products does not depend on isomorphisms of the functors. -/
theorem AgreeOnProducts.of_iso {F F' G G' : 𝒞 ⥤ 𝒰} (h : AgreeOnProducts ι F F') (e : F ≅ G)
    (e' : F' ≅ G') : AgreeOnProducts ι G G' := by
  obtain ⟨Φ, h₁, h₂⟩ := h
  have key {A A' : 𝒞} (g : A ⟶ A') {a : F.obj A ⟶ F'.obj A} {a' : F.obj A' ⟶ F'.obj A'}
      (hg : F.map g ≫ a' = a ≫ F'.map g) : G.map g ≫ e.inv.app A' ≫ a' ≫ e'.hom.app A' =
        (e.inv.app A ≫ a ≫ e'.hom.app A) ≫ G'.map g := by
    rw [e.inv.naturality_assoc, reassoc_of% hg, e'.hom.naturality, Category.assoc, Category.assoc]
  exact ⟨fun n => Functor.isoWhiskerLeft _ e.symm ≪≫ Φ n ≪≫ Functor.isoWhiskerLeft _ e',
    fun n K σ => key _ (h₁ n K σ), fun n K => key _ (h₂ n K)⟩

/-- Functors agree on products if they agree with neighbouring factors that change places. -/
theorem agreeOnProducts_of_gen {F F' : 𝒞 ⥤ 𝒰}
    (Φ : ∀ n K, F.obj ((labelProducts Ψ C n).obj K) ≅ F'.obj ((labelProducts Ψ C n).obj K))
    (h₁ : ∀ n {K K'} (f : K ⟶ K'), F.map (Ψ.map f ▷ tensorPow C n) ≫ (Φ n K').hom =
      (Φ n K).hom ≫ F'.map (Ψ.map f ▷ tensorPow C n))
    (h₂ : ∀ n K (i : Fin n), F.map (Ψ.obj K ◁ (gen C n i).hom) ≫ (Φ (n + 1) K).hom =
      (Φ (n + 1) K).hom ≫ F'.map (Ψ.obj K ◁ (gen C n i).hom))
    (h₃ : ∀ n K, F.map (moveLabel ι n K) ≫ (Φ (n + 1) K).hom =
      (Φ n (K ⊗ J)).hom ≫ F'.map (moveLabel ι n K)) : AgreeOnProducts ι F F' := by
  refine ⟨fun n => NatIso.ofComponents (Φ n) fun f => h₁ n f, fun n K σ => ?_, h₃⟩
  have one (n : ℕ) : F.map (Ψ.obj K ◁ (permPow C n 1).hom) ≫ (Φ n K).hom =
      (Φ n K).hom ≫ F'.map (Ψ.obj K ◁ (permPow C n 1).hom) := by
    rw [map_one]
    change F.map (Ψ.obj K ◁ 𝟙 _) ≫ _ = _ ≫ F'.map (Ψ.obj K ◁ 𝟙 _)
    simp
  cases n with
  | zero => exact Subsingleton.elim 1 σ ▸ one 0
  | succ n =>
    induction σ using perm_induction with
    | swap i => exact (permPow_swap_castSucc C n i).symm ▸ h₂ n K i
    | one => exact one _
    | mul σ τ hσ hτ =>
      rw [map_mul]
      change F.map (Ψ.obj K ◁ ((permPow C (n + 1) τ).hom ≫ (permPow C (n + 1) σ).hom)) ≫ _ =
        _ ≫ F'.map (Ψ.obj K ◁ ((permPow C (n + 1) τ).hom ≫ (permPow C (n + 1) σ).hom))
      rw [MonoidalCategory.whiskerLeft_comp, F.map_comp, F'.map_comp, Category.assoc, hσ,
        reassoc_of% hτ]

omit [MonoidalCategory 𝒟] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] in
/-- Maps of words followed by a map. -/
theorem map_comp_of_natIso {L : 𝒟 ⥤ 𝒞} {F F' : 𝒞 ⥤ 𝒰} (Φ : L ⋙ F ≅ L ⋙ F') {a b : 𝒟} (t : a ⟶ b)
    {Y : 𝒞} {g : L.obj b ⟶ Y} {v : F.obj Y ⟶ F'.obj Y}
    (h : F.map g ≫ v = Φ.hom.app b ≫ F'.map g) :
    F.map (L.map t ≫ g) ≫ v = Φ.hom.app a ≫ F'.map (L.map t ≫ g) := by
  have h' : F.map (L.map t) ≫ Φ.hom.app b = Φ.hom.app a ≫ F'.map (L.map t) := Φ.hom.naturality t
  rw [F.map_comp, F'.map_comp, Category.assoc, h, reassoc_of% h']

/-- **Functors that agree on words agree on products**, if the products are words. -/
theorem agreeOnProducts_of_words {R : 𝒞 ⥤ 𝒞'} {F F' : 𝒞' ⥤ 𝒰} {𝒜 : ℕ → Type*}
    [∀ n, Category* (𝒜 n)] {L : ∀ n, 𝒜 n ⥤ 𝒞'} (Φ : ∀ n, L n ⋙ F ≅ L n ⋙ F') {w : ∀ n, 𝒟 → 𝒜 n}
    (A : ∀ n K, (L n).obj (w n K) ⟶ R.obj (Ψ.obj K ⊗ tensorPow C n))
    (hA : ∀ n K, IsIso (A n K))
    (h₁ : ∀ n {K K'} (f : K ⟶ K'), ∃ g : w n K ⟶ w n K',
      (L n).map g ≫ A n K' = A n K ≫ R.map (Ψ.map f ▷ tensorPow C n))
    (h₂ : ∀ n K (i : Fin n), ∃ g : (L (n + 1)).obj (w (n + 1) K) ⟶ (L (n + 1)).obj (w (n + 1) K),
      g ≫ A (n + 1) K = A (n + 1) K ≫ R.map (Ψ.obj K ◁ (gen C n i).hom) ∧
        F.map g ≫ (Φ (n + 1)).hom.app _ = (Φ (n + 1)).hom.app _ ≫ F'.map g)
    (h₃ : ∀ n K, ∃ g : (L n).obj (w n (K ⊗ J)) ⟶ (L (n + 1)).obj (w (n + 1) K),
      g ≫ A (n + 1) K = A n (K ⊗ J) ≫ R.map (moveLabel ι n K) ∧
        F.map g ≫ (Φ (n + 1)).hom.app _ = (Φ n).hom.app _ ≫ F'.map g) :
    AgreeOnProducts ι (R ⋙ F) (R ⋙ F') := by
  refine agreeOnProducts_of_gen (F := R ⋙ F) (F' := R ⋙ F') (fun n K =>
    transportValue (F := F) (F' := F') (asIso (A n K)) ((Φ n).app (w n K))) ?_ ?_ ?_
  · intro n K K' f
    obtain ⟨g, hg⟩ := h₁ n f
    exact transportValue_naturality (F := F) (F' := F') hg ((Φ n).hom.naturality g)
  · intro n K i
    obtain ⟨g, hg, hg'⟩ := h₂ n K i
    exact transportValue_naturality (F := F) (F' := F') hg hg'
  · intro n K
    obtain ⟨g, hg, hg'⟩ := h₃ n K
    exact transportValue_naturality (F := F) (F' := F') hg hg'

end SatakeTheory.MainEquivalence

end
