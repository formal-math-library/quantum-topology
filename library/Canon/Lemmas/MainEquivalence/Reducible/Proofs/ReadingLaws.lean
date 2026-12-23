import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection

/-!
# Laws of readings of products

Let monoidal functors read the factors of products. Then they read the products. This file shows
that such readings agree with maps of products, and with a further factor on either side.

## Main results

* `MainEquivalence.map_reading_obj`: readings of products agree with maps of products.
* `MainEquivalence.step_reading`: readings of products agree with a further factor.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal (μ μ_natural_assoc)
open CategoryTheory.Functor.OplaxMonoidal (δ δ_natural_assoc δ_natural_left_assoc
  δ_natural_right_assoc)

namespace MainEquivalence

/-- Readings of products agree with maps of products. -/
private theorem map_reading {𝒢 𝒢' ℒ ℒ' : Type*} [Category* 𝒢] [MonoidalCategory 𝒢] [Category* 𝒢']
    [MonoidalCategory 𝒢'] [Category* ℒ] [MonoidalCategory ℒ] [Category* ℒ'] [MonoidalCategory ℒ']
    {A : 𝒢 ⥤ ℒ} {A' : 𝒢' ⥤ ℒ'} {R : 𝒢' ⥤ 𝒢} {F : ℒ' ⥤ ℒ} [A.Monoidal] [A'.Monoidal] [R.Monoidal]
    [F.Monoidal] (t : A' ⋙ F ⟶ R ⋙ A) [NatTrans.IsMonoidal t]
    {h₀ : ∀ M, F.obj (A'.obj M) = A.obj (R.obj M)} (ht : ∀ M, t.app M = eqToHom (h₀ M))
    {v s D : 𝒢} {v' s' D' : 𝒢'} (n : v ⊗ s ≅ D) (n' : v' ⊗ s' ≅ D') {u : R.obj D' ⟶ D}
    {c : R.obj v' ⟶ v} {i : R.obj s' ⟶ s}
    (h : μ R v' s' ≫ R.map n'.hom ≫ u = (c ⊗ₘ i) ≫ n.hom) {a b : ℒ} {a' b' : ℒ'}
    {q : A.obj v ⟶ a} {e : A.obj s ⟶ b} {q' : A'.obj v' ⟶ a'} {e' : A'.obj s' ⟶ b'}
    {f : F.obj a' ⟶ a} {g : F.obj b' ⟶ b} (hq : F.map q' ≫ f = eqToHom (h₀ v') ≫ A.map c ≫ q)
    (he : F.map e' ≫ g = eqToHom (h₀ s') ≫ A.map i ≫ e) :
    (eqToHom (h₀ D') ≫ A.map u) ≫ A.map n.inv ≫ δ A v s ≫ (q ⊗ₘ e) =
      F.map (A'.map n'.inv ≫ δ A' v' s' ≫ (q' ⊗ₘ e')) ≫ δ F a' b' ≫ (f ⊗ₘ g) := by
  have h₁ : u ≫ n.inv = R.map n'.inv ≫ δ R v' s' ≫ (c ⊗ₘ i) := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← h, Functor.Monoidal.δ_μ_assoc,
      ← R.map_comp_assoc, n'.inv_hom_id, R.map_id, Category.id_comp]
  have h₂ : eqToHom (h₀ D') ≫ A.map (R.map n'.inv) =
      F.map (A'.map n'.inv) ≫ eqToHom (h₀ (v' ⊗ s')) := by
    rw [← ht, ← ht]
    exact (t.naturality n'.inv).symm
  have h₃ : eqToHom (h₀ (v' ⊗ s')) ≫ A.map (δ R v' s') ≫ δ A _ _ =
      F.map (δ A' v' s') ≫ δ F _ _ ≫ (eqToHom (h₀ v') ⊗ₘ eqToHom (h₀ s')) := by
    simpa [ht] using NatTrans.IsMonoidal.app_tensor_comp_δ t v' s'
  have h₄ : (eqToHom (h₀ v') ⊗ₘ eqToHom (h₀ s')) ≫ (A.map c ⊗ₘ A.map i) ≫ (q ⊗ₘ e) =
      (F.map q' ⊗ₘ F.map e') ≫ (f ⊗ₘ g) := by
    simp only [tensorHom_comp_tensorHom, hq, he]
  have h₅ := congrArg A.map h₁
  simp only [Functor.map_comp, Category.assoc] at h₅ ⊢
  rw [reassoc_of% h₅, reassoc_of% h₂, ← δ_natural_assoc, reassoc_of% h₃, h₄, ← δ_natural_assoc]

/-- A natural square beside equal objects. -/
private theorem map_eqToHom_comp {𝒜 ℬ ℒ ℒ' : Type*} [Category* 𝒜] [Category* ℬ] [Category* ℒ]
    [Category* ℒ'] {H : 𝒜 ⥤ ℒ} {R : 𝒜 ⥤ ℬ} {A : ℬ ⥤ ℒ} {F : ℒ' ⥤ ℒ} {v v' : 𝒜} {c : v' ⟶ v}
    {a' y : ℒ'} {a : ℒ} {q' : y ⟶ a'} {f : F.obj a' ⟶ a} {q : H.obj v ⟶ a}
    {h₁ : F.obj y = H.obj v'} (h : F.map q' ≫ f = eqToHom h₁ ≫ H.map c ≫ q)
    {h₂ : H.obj v = A.obj (R.obj v)} {h₃ : H.obj v' = A.obj (R.obj v')}
    (w : H.map c ≫ eqToHom h₂ = eqToHom h₃ ≫ A.map (R.map c)) {y' : ℒ'} (h₄ : y' = y) {z : ℬ}
    (h₅ : z = R.obj v') (h₆ : F.obj y' = A.obj z) (h₇ : A.obj (R.obj v) = H.obj v) :
    F.map (eqToHom h₄ ≫ q') ≫ f = eqToHom h₆ ≫ A.map (eqToHom h₅ ≫ R.map c) ≫ eqToHom h₇ ≫ q := by
  subst h₄ h₅
  have h₈ : A.map (R.map c) = eqToHom h₃.symm ≫ H.map c ≫ eqToHom h₂ := by simp [w]
  simp [h, h₈]

/-- A natural square beside equal objects. -/
private theorem map_eqToHom_map {𝒜 ℬ ℒ ℒ' : Type*} [Category* 𝒜] [Category* ℬ] [Category* ℒ]
    [Category* ℒ'] {H : 𝒜 ⥤ ℒ} {H' : 𝒜 ⥤ ℒ'} {A : ℬ ⥤ ℒ} {F : ℒ' ⥤ ℒ} {v v' : 𝒜} {c : v' ⟶ v}
    {h₂ : H.obj v = F.obj (H'.obj v)} {h₃ : H.obj v' = F.obj (H'.obj v')}
    (w : H.map c ≫ eqToHom h₂ = eqToHom h₃ ≫ F.map (H'.map c)) {y' : ℒ'} (h₄ : y' = H'.obj v')
    {z z' : ℬ} (h₅ : z = z') (h₆ : F.obj y' = A.obj z) (h₇ : A.obj z' = H.obj v')
    (h₈ : F.obj (H'.obj v) = H.obj v) :
    F.map (eqToHom h₄ ≫ H'.map c) ≫ eqToHom h₈ =
      eqToHom h₆ ≫ A.map (eqToHom h₅) ≫ eqToHom h₇ ≫ H.map c := by
  subst h₄ h₅
  have h₉ : F.map (H'.map c) = eqToHom h₃.symm ≫ H.map c ≫ eqToHom h₂ := by simp [w]
  simp [h₉]

/-- **Readings of products agree with maps of products.** -/
theorem map_reading_obj {𝒢 𝒢' ℒ ℒ' 𝒬 𝒮 : Type*} [Category* 𝒢] [MonoidalCategory 𝒢] [Category* 𝒢']
    [MonoidalCategory 𝒢'] [Category* ℒ] [MonoidalCategory ℒ] [Category* ℒ'] [MonoidalCategory ℒ']
    [Category* 𝒬] [Category* 𝒮] {A : 𝒢 ⥤ ℒ} {A' : 𝒢' ⥤ ℒ'} {R : 𝒢' ⥤ 𝒢} {F : ℒ' ⥤ ℒ} [A.Monoidal]
    [A'.Monoidal] [R.Monoidal] [F.Monoidal] (t : A' ⋙ F ⟶ R ⋙ A) [NatTrans.IsMonoidal t]
    {h₀ : ∀ M, F.obj (A'.obj M) = A.obj (R.obj M)} (ht : ∀ M, t.app M = eqToHom (h₀ M))
    {Q : 𝒬 ⥤ 𝒢} {H : 𝒬 ⥤ ℒ} {v v₀ : 𝒬} {c : v₀ ⟶ v} {s D : 𝒢} {v' s' D' : 𝒢'} (n : Q.obj v ⊗ s ≅ D)
    (n' : v' ⊗ s' ≅ D') {u : R.obj D' ⟶ D} {h₅ : R.obj v' = Q.obj v₀} {h₅' : R.obj s' = s}
    (h : μ R v' s' ≫ R.map n'.hom ≫ u = (eqToHom h₅ ≫ Q.map c ⊗ₘ eqToHom h₅') ≫ n.hom) {a : ℒ}
    {a' y : ℒ'} {q : H.obj v ⟶ a} {q' : y ⟶ a'} {f : F.obj a' ⟶ a} {h₁ : F.obj y = H.obj v₀}
    (hq : F.map q' ≫ f = eqToHom h₁ ≫ H.map c ≫ q) {h₂ : H.obj v = A.obj (Q.obj v)}
    {h₃ : H.obj v₀ = A.obj (Q.obj v₀)} (w : H.map c ≫ eqToHom h₂ = eqToHom h₃ ≫ A.map (Q.map c))
    (h₄ : A'.obj v' = y) {K : 𝒮 ⥤ ℒ} {K' : 𝒮 ⥤ ℒ'} {b b₀ : 𝒮} {g : b₀ ⟶ b}
    {k₂ : K.obj b = F.obj (K'.obj b)} {k₃ : K.obj b₀ = F.obj (K'.obj b₀)}
    (hg : K.map g ≫ eqToHom k₂ = eqToHom k₃ ≫ F.map (K'.map g)) (k₄ : A'.obj s' = K'.obj b₀)
    (k₅ : A.obj s = K.obj b₀) :
    (eqToHom (h₀ D') ≫ A.map u) ≫ A.map n.inv ≫ δ A (Q.obj v) s ≫
        (eqToHom h₂.symm ≫ q ⊗ₘ eqToHom k₅ ≫ K.map g) =
      F.map (A'.map n'.inv ≫ δ A' v' s' ≫ (eqToHom h₄ ≫ q' ⊗ₘ eqToHom k₄ ≫ K'.map g)) ≫
        δ F a' (K'.obj b) ≫ (f ⊗ₘ eqToHom k₂.symm) :=
  map_reading t ht n n' h (map_eqToHom_comp hq w h₄ h₅ _ _) (map_eqToHom_map hg k₄ h₅' _ _ _)

section Steps

variable {𝒪 𝒮 𝒢 ℒ 𝒬 : Type*} [Category* 𝒪] [MonoidalCategory 𝒪] [Category* 𝒮] [MonoidalCategory 𝒮]
  [Category* 𝒢] [MonoidalCategory 𝒢] [Category* ℒ] [MonoidalCategory ℒ] [Category* 𝒬]
  [MonoidalCategory 𝒬]

/-- A further factor that goes from one side of a product to the other. -/
private theorem step_values (A : 𝒢 ⥤ ℒ) [A.Monoidal] {v v' w p r r' D D' : 𝒢} {m : w ⟶ v'} [IsIso m]
    {d : w ⟶ v ⊗ p} (n : v' ⊗ r ≅ D) {t : D ⟶ D'} (i : v ⊗ r' ≅ D') {l : p ⊗ r ⟶ r'}
    (h₁ : m ▷ r ≫ n.hom ≫ t = d ▷ r ≫ (α_ _ _ _).hom ≫ v ◁ l ≫ i.hom) {a b c y y' : ℒ}
    {q : A.obj v ⟶ a} {q' : A.obj v' ⟶ b} {f : b ⟶ a ⊗ c} {e : A.obj r ⟶ y} {e' : A.obj r' ⟶ y'}
    {g : A.obj p ⟶ c} {s : c ⊗ y ⟶ y'}
    (h₂ : A.map m ≫ q' ≫ f = A.map d ≫ δ A v p ≫ (q ⊗ₘ g))
    (h₃ : A.map l ≫ e' = δ A p r ≫ (g ⊗ₘ e) ≫ s) :
    A.map t ≫ A.map i.inv ≫ δ A v r' ≫ (q ⊗ₘ e') =
      (A.map n.inv ≫ δ A v' r ≫ (q' ⊗ₘ e)) ≫ f ▷ y ≫ (α_ _ _ _).hom ≫ a ◁ s := by
  have h₄ : A.map (m ▷ r) ≫ A.map n.hom ≫ A.map t =
      A.map (d ▷ r) ≫ A.map (α_ _ _ _).hom ≫ A.map (v ◁ l) ≫ A.map i.hom := by
    rw [← A.map_comp, ← A.map_comp, h₁]
    simp
  have h₇ : A.obj v ◁ A.map l ≫ (q ⊗ₘ e') = A.obj v ◁ δ A p r ≫ (q ⊗ₘ (g ⊗ₘ e)) ≫ a ◁ s := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, h₃, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have h₈ : A.map m ▷ A.obj r ≫ (q' ⊗ₘ e) ≫ f ▷ y =
      A.map d ▷ A.obj r ≫ δ A v p ▷ A.obj r ≫ ((q ⊗ₘ g) ⊗ₘ e) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₂,
      ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [← cancel_epi (A.map (m ▷ r) ≫ A.map n.hom)]
  simp only [Category.assoc]
  rw [reassoc_of% h₄, i.map_hom_inv_id_assoc, n.map_hom_inv_id_assoc, ← δ_natural_right_assoc,
    ← δ_natural_left_assoc, h₇, reassoc_of% h₈, δ_natural_left_assoc]
  simp

/-- Maps of products under a composite of monoidal functors. -/
private theorem map_map_comp_of_isMonoidal {R : 𝒪 ⥤ 𝒢} {A : 𝒢 ⥤ ℒ} {H : 𝒪 ⥤ ℒ} [R.Monoidal]
    [A.Monoidal] [H.Monoidal] (e : H ⟶ R ⋙ A) [NatTrans.IsMonoidal e] {x y z : 𝒪} {m : x ⊗ y ⟶ z}
    {a b : ℒ} {q : H.obj z ⟶ a ⊗ b} {i : H.obj x ⟶ a} {j : H.obj y ⟶ b}
    (h : H.map m ≫ q = δ H x y ≫ (i ⊗ₘ j)) {ex : A.obj (R.obj x) ⟶ H.obj x}
    (hx : ex ≫ e.app x = 𝟙 _) {ey : A.obj (R.obj y) ⟶ H.obj y} (hy : ey ≫ e.app y = 𝟙 _)
    {ez : A.obj (R.obj z) ⟶ H.obj z} (hz : e.app z ≫ ez = 𝟙 _) :
    A.map (R.map m) ≫ ez ≫ q = A.map (δ R x y) ≫ δ A _ _ ≫ (ex ≫ i ⊗ₘ ey ≫ j) := by
  have h₁ : (ex ⊗ₘ ey) ≫ μ H x y ≫ e.app (x ⊗ y) = μ A _ _ ≫ A.map (μ R x y) := by
    rw [NatTrans.IsMonoidal.tensor, tensorHom_comp_tensorHom_assoc, hx, hy]
    simp
  have h₂ : e.app (x ⊗ y) ≫ A.map (R.map m) = H.map m ≫ e.app z := (e.naturality m).symm
  rw [← cancel_epi (μ A (R.obj x) (R.obj y) ≫ A.map (μ R x y)), ← h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% hz, h, Functor.Monoidal.μ_δ_assoc]
  have h₃ : (ex ⊗ₘ ey) ≫ μ H x y ≫ e.app (x ⊗ y) ≫ A.map (δ R x y) ≫ δ A _ _ = 𝟙 _ := by
    rw [reassoc_of% h₁, ← A.map_comp_assoc, Functor.Monoidal.μ_δ, A.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ]
  rw [reassoc_of% h₃, tensorHom_comp_tensorHom]

/-- An action under two composites of monoidal functors. -/
private theorem map_action_comp_of_isMonoidal {R : 𝒪 ⥤ 𝒢} {A : 𝒢 ⥤ ℒ} {σ : 𝒪 ⥤ 𝒮} {F : 𝒮 ⥤ ℒ}
    [R.Monoidal] [A.Monoidal] [σ.Monoidal] [F.Monoidal] (e : R ⋙ A ⟶ σ ⋙ F) [NatTrans.IsMonoidal e]
    {x y z : 𝒪} {l : x ⊗ y ⟶ z} {c s t : 𝒮} {j : c ⟶ σ.obj x} {j' : σ.obj x ⟶ c}
    (hj : j' ≫ j = 𝟙 _) {g : s ⟶ σ.obj y} {g' : σ.obj y ⟶ s} (hg : g' ≫ g = 𝟙 _)
    {h : t ⟶ σ.obj z} {h' : σ.obj z ⟶ t} (hh : h ≫ h' = 𝟙 _) {w : c ⊗ s ⟶ t}
    (hw : (j ⊗ₘ g) ≫ μ σ x y ≫ σ.map l = w ≫ h) {p : 𝒢} (i : p ⟶ R.obj x) :
    A.map ((i ⊗ₘ 𝟙 _) ≫ μ R x y ≫ R.map l) ≫ e.app z ≫ F.map h' =
      δ A p (R.obj y) ≫ ((A.map i ≫ e.app x ≫ F.map j') ⊗ₘ (e.app y ≫ F.map g')) ≫ μ F c s ≫
        F.map w := by
  have h₁ : σ.map l ≫ h' = δ σ x y ≫ (j' ⊗ₘ g') ≫ w := by
    have : (j' ⊗ₘ g') ≫ (j ⊗ₘ g) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hj, hg]; simp
    rw [← cancel_epi (μ σ x y), Functor.Monoidal.μ_δ_assoc, ← Category.id_comp (μ σ x y), ← this]
    simp only [Category.assoc]
    rw [reassoc_of% hw, hh, Category.comp_id]
  have h₂ : A.map (R.map l) ≫ e.app z = e.app (x ⊗ y) ≫ F.map (σ.map l) := e.naturality l
  have h₃ : μ A _ _ ≫ A.map (μ R x y) ≫ e.app (x ⊗ y) =
      (e.app x ⊗ₘ e.app y) ≫ μ F _ _ ≫ F.map (μ σ x y) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := e) x y
  have h₄ : A.map (μ R x y) ≫ e.app (x ⊗ y) ≫ F.map (δ σ x y) =
      δ A _ _ ≫ (e.app x ⊗ₘ e.app y) ≫ μ F _ _ := by
    rw [← cancel_epi (μ A _ _), reassoc_of% h₃, ← F.map_comp, Functor.Monoidal.μ_δ, F.map_id]
    simp
  simp only [A.map_comp, Category.assoc, tensorHom_id]
  rw [reassoc_of% h₂, ← F.map_comp, h₁, F.map_comp, F.map_comp, reassoc_of% h₄,
    ← δ_natural_left_assoc, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- **Readings of products agree with a further factor.** -/
theorem step_reading {R₀ : 𝒬 ⥤ 𝒢} {A : 𝒢 ⥤ ℒ} {H : 𝒬 ⥤ ℒ} [R₀.Monoidal] [A.Monoidal]
    [H.Monoidal] (e₀ : H ⟶ R₀ ⋙ A) [NatTrans.IsMonoidal e₀] {h₀ : ∀ M, H.obj M = A.obj (R₀.obj M)}
    (he₀ : ∀ M, e₀.app M = eqToHom (h₀ M)) {R : 𝒪 ⥤ 𝒢} {σ : 𝒪 ⥤ 𝒮} {F : 𝒮 ⥤ ℒ} [R.Monoidal]
    [σ.Monoidal] [F.Monoidal] (e : R ⋙ A ⟶ σ ⋙ F) [NatTrans.IsMonoidal e]
    {h : ∀ M, A.obj (R.obj M) = F.obj (σ.obj M)} (he : ∀ M, e.app M = eqToHom (h M)) {x p z : 𝒬}
    {m : x ⊗ p ⟶ z} (hm : IsIso m) {P S S' : 𝒪} {l : P ⊗ S ⟶ S'} {hp : R₀.obj p = R.obj P}
    {D D' : 𝒢} (n : R₀.obj z ⊗ R.obj S ≅ D) (i : R₀.obj x ⊗ R.obj S' ≅ D') {t : D ⟶ D'}
    (h₁ : R₀.map m ▷ _ ≫ n.hom ≫ t = δ R₀ x p ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ ((eqToHom hp ⊗ₘ 𝟙 _) ≫ μ R P S ≫ R.map l) ≫ i.hom) {a b : ℒ} {c y y' : 𝒮}
    {q : H.obj x ⟶ a} {q' : H.obj z ⟶ b} {f : b ⟶ a ⊗ F.obj c} {g : H.obj p = F.obj c}
    (h₂ : H.map m ≫ q' ≫ f = δ H x p ≫ (q ⊗ₘ eqToHom g)) {j : c = σ.obj P} (γ : y ≅ σ.obj S)
    (γ' : y' ≅ σ.obj S') {w : c ⊗ y ⟶ y'}
    (hw : (eqToHom j ⊗ₘ γ.hom) ≫ μ σ P S ≫ σ.map l = w ≫ γ'.hom) {r : A.obj D ⟶ b ⊗ F.obj y}
    (hr : r = A.map n.inv ≫ δ A _ _ ≫
      (eqToHom (h₀ z).symm ≫ q' ⊗ₘ eqToHom (h S) ≫ F.map γ.inv)) {r' : A.obj D' ⟶ a ⊗ F.obj y'}
    (hr' : r' = A.map i.inv ≫ δ A _ _ ≫
      (eqToHom (h₀ x).symm ≫ q ⊗ₘ eqToHom (h S') ≫ F.map γ'.inv)) :
    A.map t ≫ r' = r ≫ (f ▷ _ ≫ (α_ _ _ _).hom ≫ a ◁ μ F c y) ≫ a ◁ F.map w := by
  rw [hr, hr']
  have k₂ := map_map_comp_of_isMonoidal e₀ h₂ (ex := eqToHom (h₀ x).symm) (by simp [he₀])
    (ey := eqToHom (h₀ p).symm) (by simp [he₀]) (ez := eqToHom (h₀ z).symm) (by simp [he₀])
  have k₃ := map_action_comp_of_isMonoidal e (j' := eqToHom j.symm) (by simp) γ.inv_hom_id
    γ'.hom_inv_id hw (eqToHom hp)
  have hg : A.map (eqToHom hp) ≫ e.app P ≫ F.map (eqToHom j.symm) =
      eqToHom (h₀ p).symm ≫ eqToHom g := by
    rw [he, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rw [hg, he, he] at k₃
  refine (step_values A (m := R₀.map m) n i h₁
    ((congrArg (A.map (R₀.map m) ≫ ·) (Category.assoc _ _ _)).trans k₂) k₃).trans ?_
  simp only [whiskerLeft_comp, Category.assoc]

end Steps

end MainEquivalence

end
