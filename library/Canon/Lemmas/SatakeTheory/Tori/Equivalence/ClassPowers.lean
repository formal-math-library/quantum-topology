import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.KeptArrows
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.PrimitiveClasses

/-!
# Powers of a class on a square

Let a class be pulled back along the two projections of a square.  If the Künneth formula holds and
a power of the sum of the two pullbacks vanishes together with the same power of the class, then
already the power before vanishes.

## Main results

* `SatakeTheory.Tori.classPower_eq_zero_of_kept_universal`: the vanishing.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral

namespace SatakeTheory.Tori

variable {P A B : Type*} [Category* P] [Category* A] [Category* B] [MonoidalCategory P]
  [MonoidalCategory A] [MonoidalCategory B]

/-- The comparison of tensor products along a composite of monoidal functors. -/
theorem comp_δ_comp_tensorHom (t : P ⥤ A) (p : A ⥤ B) [t.Monoidal] [p.Monoidal] {L M : P} {N : A}
    {T U : B} (σ : p.obj (t.obj L) ⟶ T) (a : t.obj M ⟶ N) (b : p.obj N ⟶ U) :
    δ (t ⋙ p) M L ≫ ((p.map a ≫ b) ⊗ₘ σ) =
      p.map (δ t M L ≫ (a ⊗ₘ 𝟙 (t.obj L))) ≫ δ p N (t.obj L) ≫ (b ⊗ₘ σ) := by
  have h : p.map (a ⊗ₘ 𝟙 (t.obj L)) ≫ δ p N (t.obj L) ≫ (b ⊗ₘ σ) =
      δ p (t.obj M) (t.obj L) ≫ ((p.map a ≫ b) ⊗ₘ σ) := by
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      p.map_id, Category.id_comp]
  rw [p.map_comp, Category.assoc, h, Functor.OplaxMonoidal.comp_δ, Category.assoc]

/-- Powers along a composite of monoidal functors. -/
theorem mapRightPower_comp (t : P ⥤ A) (p : A ⥤ B) [t.Monoidal] [p.Monoidal] {L : P} {T : B}
    (σ : p.obj (t.obj L) ≅ T) : ∀ n, (mapRightPower (t ⋙ p) σ n).hom =
      p.map (mapRightPower t (Iso.refl (t.obj L)) n).hom ≫ (mapRightPower p σ n).hom
  | 0 => by simp [mapRightPower, rightPower]
  | n + 1 => by
    refine (congrArg (fun f => δ (t ⋙ p) _ L ≫ (f ⊗ₘ σ.hom)) (mapRightPower_comp t p σ n)).trans ?_
    exact comp_δ_comp_tensorHom t p _ _ _

/-- Powers along isomorphic monoidal functors. -/
theorem mapRightPower_iso {F G : P ⥤ A} [F.Monoidal] [G.Monoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] {L : P} {T : A} (σ : G.obj L ≅ T) : ∀ n,
    (mapRightPower F (e.app L ≪≫ σ) n).hom = e.hom.app _ ≫ (mapRightPower G σ n).hom
  | 0 => by
    change η F = e.hom.app (𝟙_ P) ≫ η G
    rw [← cancel_epi (ε F), ← Category.assoc (ε F), NatTrans.IsMonoidal.unit]
    simp
  | n + 1 => by
    have key : ∀ {M : P} {U : A} (g : G.obj M ⟶ U),
        δ F M L ≫ ((e.hom.app M ≫ g) ⊗ₘ (e.hom.app L ≫ σ.hom)) =
          e.hom.app (M ⊗ L) ≫ δ G M L ≫ (g ⊗ₘ σ.hom) := fun {M U} g => by
      rw [← cancel_epi (μ F M L), ← Category.assoc (μ F M L) (e.hom.app _),
        NatTrans.IsMonoidal.tensor]
      simp
    exact (congrArg (fun f => δ F _ L ≫ (f ⊗ₘ (e.hom.app L ≫ σ.hom)))
      (mapRightPower_iso e σ n)).trans (key _)

variable [Preadditive P] [Preadditive A] [Preadditive B] [MonoidalPreadditive A]
  [MonoidalPreadditive B] [BraidedCategory B] {t : P ⥤ A} {s : P ⥤ B} {p q : A ⥤ B} [t.Monoidal]
  [s.Monoidal] [p.Monoidal] [q.Monoidal] [t.Additive] [p.Additive] [q.Additive]

/-- **Powers of a class on a square.** -/
theorem classPower_eq_zero_of_kept_universal (e₁ : s ≅ t ⋙ p) (e₂ : s ≅ t ⋙ q)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom] {L : P}
    [(tensorLeft (t.obj L)).Faithful] {v : P} {η : 𝟙_ A ⟶ t.obj v} (hη : t.IsUniversalArrowTo η)
    (hkept : q.IsUniversalArrowTo (p.map η ≫ e₁.inv.app v ≫ e₂.hom.app v))
    (hsplit : ∀ (n : ℕ) (y : v ⟶ rightPower L n), y ≠ 0 → IsSplitEpi y)
    (hbr : (β_ (s.obj L) (s.obj L)).hom = 𝟙 _)
    (htors : ∀ (n N : ℕ) (x : 𝟙_ B ⟶ rightPower (s.obj L) n), N ≠ 0 → N • x = 0 → x = 0)
    {x : 𝟙_ A ⟶ t.obj L} {n : ℕ} (hx : classPower x (n + 2) = 0)
    (hadd : classPower (ε p ≫ p.map x ≫ e₁.inv.app L + ε q ≫ q.map x ≫ e₂.inv.app L) (n + 2) = 0) :
    classPower x (n + 1) = 0 := by
  by_contra hne
  let σ₁ : p.obj (t.obj L) ≅ s.obj L := (e₁.app L).symm
  let σ₂ : q.obj (t.obj L) ≅ s.obj L := (e₂.app L).symm
  have hzero : ∀ (G : A ⥤ B) [G.Monoidal] [G.Additive] (τ : G.obj (t.obj L) ≅ s.obj L),
      classPower (ε G ≫ G.map x ≫ τ.hom) (n + 2) = 0 := fun G _ _ τ => by
    rw [classPower_map, hx]; simp
  have h := classPower_tensor_eq_zero (comp_whiskerLeft_comm hbr _ _) htors hadd (hzero p σ₁)
    (hzero q σ₂)
  let μ₀ : t.obj (rightPower L (n + 1)) ≅ rightPower (t.obj L) (n + 1) :=
    mapRightPower t (Iso.refl _) (n + 1)
  let m₁ := mapRightPower p σ₁ (n + 1)
  let m₂ := mapRightPower q σ₂ (n + 1)
  have hm₁ : e₁.hom.app _ ≫ p.map μ₀.hom ≫ m₁.hom = (mapRightPower s (Iso.refl _) (n + 1)).hom := by
    rw [← mapRightPower_comp t p σ₁ (n + 1), ← mapRightPower_iso e₁ σ₁ (n + 1)]
    simp [σ₁]
  have hm₂ : e₂.hom.app _ ≫ q.map μ₀.hom ≫ m₂.hom = (mapRightPower s (Iso.refl _) (n + 1)).hom := by
    rw [← mapRightPower_comp t q σ₂ (n + 1), ← mapRightPower_iso e₂ σ₂ (n + 1)]
    simp [σ₂]
  have hm : p.map μ₀.inv ≫ e₁.inv.app _ ≫ e₂.hom.app _ ≫ q.map μ₀.hom = m₁.hom ≫ m₂.inv := by
    rw [← cancel_mono m₂.hom, Category.assoc, Category.assoc, Category.assoc, hm₂, ← hm₁]
    simp [← Functor.map_comp_assoc]
  let g := (ρ_ (rightPower (t.obj L) (n + 1))).inv ≫
    rightPower (t.obj L) (n + 1) ◁ classPower x (n + 1)
  have hg : μ₀.hom ≫ g = 0 := by
    refine eq_zero_of_kept_universal (e₁.symm ≪≫ e₂) hη hkept (classPower x (n + 1) ≫ μ₀.inv)
      (fun y hy => hsplit _ y fun h0 => hne ?_) ?_
    · rw [h0, t.map_zero, Limits.comp_zero] at hy
      exact (cancel_mono μ₀.inv).1 (hy.symm.trans Limits.zero_comp.symm)
    · have h₁ : classPower (ε p ≫ p.map x ≫ e₁.inv.app L) (n + 1) =
          (ε p ≫ p.map (classPower x (n + 1)) ≫ m₁.hom ≫ m₂.inv) ≫ m₂.hom :=
        (classPower_map p x σ₁ (n + 1)).trans (by simp [m₁])
      have h₂ : classPower (ε q ≫ q.map x ≫ e₂.inv.app L) (n + 1) =
          ε q ≫ q.map (classPower x (n + 1)) ≫ m₂.hom := classPower_map q x σ₂ (n + 1)
      rw [h₁, h₂, map_comp_classMul q m₂ m₂ (classPower x (n + 1))] at h
      rw [← cancel_epi (ε p), ← cancel_mono (δ q _ _ ≫ (m₂.hom ⊗ₘ m₂.hom))]
      simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
      rw [reassoc_of% hm]
      simpa [g] using h
  have := faithful_tensorLeft_rightPower (T := t.obj L) (n + 1)
  exact hne ((tensorLeft (rightPower (t.obj L) (n + 1))).map_injective
    (show rightPower (t.obj L) (n + 1) ◁ classPower x (n + 1) = rightPower (t.obj L) (n + 1) ◁ 0 by
      rw [MonoidalPreadditive.whiskerLeft_zero]
      exact (cancel_epi (ρ_ _).inv).1 (((cancel_epi μ₀.hom).1
        (hg.trans Limits.comp_zero.symm)).trans Limits.comp_zero.symm)))

end SatakeTheory.Tori
