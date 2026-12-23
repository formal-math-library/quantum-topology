import Canon.Lemmas.MainEquivalence.Reducible.JoinedLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PulledIntegrals

/-!
# Lifts of integrals of labels

Let `d` be a section of `q : BM ⟶ BG`, and let `N` be a representation over `BG` whose inverse image
maps to a product of a label and a power of a label `J`, such that the value for a function of `J`
is the identity.  The integral over the curve of the value of the universal local system in `N`,
with a crystal, lifts to products of labels: the factors of the power come together with the label.

Maps out of an integral are determined by their values on the curve, and this is stable under base
change.  So the values of integrals are computed on the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelIntegrals_values`: base change for integrals, with values.
* `SatakeTheory.MainEquivalence.map_comp_eq_app`: values that compose to the identity.
* `SatakeTheory.MainEquivalence.exists_hasLift_integral`: integrals of labels lift to products of
  labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory BraidRep SatakeTheory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal _root_.MainEquivalence

open SatakeTheory.Tori (universalMap prodMap_localSystemsMap_universal)

namespace SatakeTheory.MainEquivalence

section Strict

variable {𝒮 𝒳 𝒴 𝒯 𝒯₀ 𝒞 𝒞₀ : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒴] [Category* 𝒯]
  [Category* 𝒯₀] [Category* 𝒞] [Category* 𝒞₀] {q : 𝒞₀ ⥤ 𝒞} {d : 𝒞 ⥤ 𝒞₀} {q₁ : 𝒯₀ ⥤ 𝒯} {d₁ : 𝒯 ⥤ 𝒯₀}
  {P : 𝒞 ⥤ 𝒯} {P₀ : 𝒞₀ ⥤ 𝒯₀}

/-- Maps that are determined by their values, after base change. -/
private theorem hom_ext_of_isIso {A : 𝒯} {A₀ : 𝒯₀} {B : 𝒞} {B₀ M : 𝒞₀} {T : A ⟶ P.obj B}
    {h₁ : (P ⋙ d₁).obj B = (d ⋙ P₀).obj B} {κ : d.obj B ⟶ B₀} [IsIso κ] {l : d₁.obj A ⟶ A₀} [Epi l]
    {T₀ : A₀ ⟶ P₀.obj B₀} (hκ : d₁.map T ≫ eqToHom h₁ ≫ P₀.map κ = l ≫ T₀)
    (hT₀ : ∀ ⦃x y : B₀ ⟶ M⦄, T₀ ≫ P₀.map x = T₀ ≫ P₀.map y → x = y) ⦃x y : d.obj B ⟶ M⦄
    (h : d₁.map T ≫ eqToHom h₁ ≫ P₀.map x = d₁.map T ≫ eqToHom h₁ ≫ P₀.map y) : x = y := by
  have h' (x : d.obj B ⟶ M) : l ≫ T₀ ≫ P₀.map (inv κ ≫ x) =
      d₁.map T ≫ eqToHom h₁ ≫ P₀.map x := by
    rw [← Category.assoc, ← hκ, Category.assoc, Category.assoc, ← P₀.map_comp,
      IsIso.hom_inv_id_assoc]
  exact (cancel_epi (inv κ)).mp (hT₀ ((cancel_epi l).mp ((h' x).trans (h.trans (h' y).symm))))

/-- Two values that compose to the identity. -/
private theorem map_comp_eq_app_of_unit {i : q ⋙ d ≅ 𝟭 𝒞₀}
    (hi : ∀ A, ∃ h, i.hom.app A = eqToHom h) {i₁ : q₁ ⋙ d₁ ⟶ 𝟭 𝒯₀}
    (hi₁ : ∀ A, ∃ h, i₁.app A = eqToHom h) {e : P ⋙ d₁ ⟶ d ⋙ P₀}
    (he : ∀ A, ∃ h, e.app A = eqToHom h) {A : 𝒞₀} {t : 𝒯₀} {T₀ : t ⟶ P₀.obj A}
    (hT₀ : ∀ ⦃x y : A ⟶ A⦄, T₀ ≫ P₀.map x = T₀ ≫ P₀.map y → x = y) {B : 𝒞} {t' : 𝒯}
    {T : t' ⟶ P.obj B} {κ : q.obj A ⟶ B} {κ' : d.obj B ⟶ A} {l : q₁.obj t ⟶ t'} {l' : d₁.obj t' ⟶ t}
    {h₁ : (q₁ ⋙ d₁).obj t = t} (hl : d₁.map l ≫ l' = eqToHom h₁)
    {h₂ : (P₀ ⋙ q₁).obj A = (q ⋙ P).obj A}
    (hκ : q₁.map T₀ ≫ eqToHom h₂ ≫ P.map κ = l ≫ T) {h₃ : (P ⋙ d₁).obj B = (d ⋙ P₀).obj B}
    (hκ' : d₁.map T ≫ eqToHom h₃ ≫ P₀.map κ' = l' ≫ T₀) : d.map κ ≫ κ' = i.hom.app A := by
  obtain ⟨h₄, h₅⟩ := hi A
  have h₆ : i.inv.app A = eqToHom h₄.symm := by
    rw [← cancel_mono (i.hom.app A), Iso.inv_hom_id_app, h₅, eqToHom_trans, eqToHom_refl]
  obtain ⟨h₇, h₈⟩ := hi₁ t
  obtain ⟨h₉, k₁⟩ := hi₁ (P₀.obj A)
  obtain ⟨_, k₂⟩ := he B
  obtain ⟨k₃, k₄⟩ := he (q.obj A)
  have n₁ := i₁.naturality T₀
  have n₂ := e.naturality κ
  have n₃ := congrArg d₁.map hκ
  rw [h₈, k₁] at n₁
  rw [k₂, k₄] at n₂
  simp only [Functor.map_comp, eqToHom_map, Functor.comp_map, Functor.id_map] at n₁ n₂ n₃
  rw [← cancel_epi (i.inv.app A), Iso.inv_hom_id_app]
  refine hT₀ (y := 𝟙 A) ?_
  rw [h₆, ← cancel_epi (eqToHom h₇)]
  simp only [Functor.map_comp, eqToHom_map]
  have n₄ : eqToHom h₇ ≫ T₀ ≫ eqToHom (congrArg P₀.obj h₄.symm) ≫ P₀.map (d.map κ) =
      d₁.map l ≫ d₁.map T ≫ eqToHom h₃ := by
    rw [← reassoc_of% n₃, n₂, eqToHom_trans_assoc, ← reassoc_of% n₁, eqToHom_trans_assoc]
  rw [reassoc_of% n₄, hκ', reassoc_of% hl, P₀.map_id, Category.comp_id]

/-- Values of labels, from the values of their identities. -/
private theorem comp_map_labelValue {C : 𝒳 × 𝒮 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒴} {G : 𝒴 × 𝒮 ⥤ 𝒞₀}
    {c : C ⋙ d ⟶ F.prod (𝟭 𝒮) ⋙ G} {A : 𝒯} {W : 𝒳} {N : 𝒴} {Q : 𝒮} {T : A ⟶ P.obj (C.obj (W, Q))}
    {h₁ : (P ⋙ d₁).obj (C.obj (W, Q)) = (d ⋙ P₀).obj (C.obj (W, Q))}
    {t : d₁.obj A ⟶ P₀.obj (G.obj (F.obj W, Q))}
    (h : d₁.map T ≫ eqToHom h₁ ≫ P₀.map (c.app (W, Q)) = t) {b : F.obj W ⟶ N}
    {z : d₁.obj A ⟶ P₀.obj (G.obj (N, Q))} (h' : t ≫ P₀.map (G.map (Prod.mkHom b (𝟙 Q))) = z) :
    d₁.map T ≫ eqToHom h₁ ≫ P₀.map (labelValue c b Q) = z := by
  have h₂ : P₀.map (labelValue c b Q) =
      P₀.map (c.app (W, Q)) ≫ P₀.map (G.map (Prod.mkHom b (𝟙 Q))) := P₀.map_comp _ _
  rw [h₂, ← h', ← h]
  simp only [Category.assoc]

variable [MonoidalCategory 𝒯] [MonoidalCategory 𝒯₀] [q₁.Monoidal] [d₁.Monoidal]

/-- Two products of values that compose to the identity. -/
private theorem map_tensorHom_comp_tensorHom {r : 𝒳 ⥤ 𝒴} {s : 𝒴 ⥤ 𝒳} {u : 𝒴 ⥤ 𝒯} {u₀ : 𝒳 ⥤ 𝒯₀}
    {S : 𝒮 ⥤ 𝒯} {S₀ : 𝒮 ⥤ 𝒯₀} {N : 𝒳} {M : 𝒴} {a : r.obj N ⟶ M} {b : s.obj M ⟶ N} {Q : 𝒮}
    {i : q₁ ⋙ d₁ ⟶ 𝟭 𝒯₀} [NatTrans.IsMonoidal i] (hi : ∀ A, ∃ h, i.app A = eqToHom h)
    {e : u ⋙ d₁ ⟶ s ⋙ u₀} (he : ∀ A, ∃ h, e.app A = eqToHom h) {w : N = (r ⋙ s).obj N}
    (h : eqToHom w ≫ s.map a ≫ b = 𝟙 N) (h₁ : (u₀ ⋙ q₁).obj N = (r ⋙ u).obj N)
    (h₂ : (u ⋙ d₁).obj M = (s ⋙ u₀).obj M) (h₃ : q₁.obj (S₀.obj Q) = S.obj Q)
    (h₄ : d₁.obj (S.obj Q) = S₀.obj Q)
    (h₅ : (q₁ ⋙ d₁).obj (u₀.obj N ⊗ S₀.obj Q) = u₀.obj N ⊗ S₀.obj Q) :
    d₁.map (δ q₁ _ _ ≫ ((eqToHom h₁ ≫ u.map a) ⊗ₘ eqToHom h₃)) ≫
      δ d₁ _ _ ≫ ((eqToHom h₂ ≫ u₀.map b) ⊗ₘ eqToHom h₄) = eqToHom h₅ := by
  have k₁ {A : 𝒯} (hA : A = u.obj (r.obj N)) (h₁ : d₁.obj (u.obj M) = u₀.obj (s.obj M))
      (h₂ : d₁.obj A = u₀.obj N) :
      d₁.map (eqToHom hA ≫ u.map a) ≫ eqToHom h₁ ≫ u₀.map b = eqToHom h₂ := by
    subst hA
    obtain ⟨_, h₃⟩ := he M
    obtain ⟨_, h₄⟩ := he (r.obj N)
    have h₅ := e.naturality a
    rw [h₃, h₄] at h₅
    have h₆ := congrArg u₀.map h
    simp only [Functor.map_comp, eqToHom_map, Functor.comp_map] at h₅ h₆
    rw [eqToHom_refl, Category.id_comp, reassoc_of% h₅, ← cancel_epi (eqToHom h₂.symm)]
    simpa using h₆
  have k₂ {A B : 𝒯₀} {A' B' : 𝒯} {x : q₁.obj A ⟶ A'} {y : q₁.obj B ⟶ B'} {x' : d₁.obj A' ⟶ A}
      {y' : d₁.obj B' ⟶ B} (hx : d₁.map x ≫ x' = i.app A) (hy : d₁.map y ≫ y' = i.app B) :
      d₁.map (δ q₁ A B ≫ (x ⊗ₘ y)) ≫ δ d₁ A' B' ≫ (x' ⊗ₘ y') = i.app (A ⊗ B) := by
    have h : μ (q₁ ⋙ d₁) A B ≫ i.app (A ⊗ B) = (i.app A ⊗ₘ i.app B) ≫ μ (𝟭 𝒯₀) A B :=
      NatTrans.IsMonoidal.tensor A B
    rw [← cancel_epi (μ (q₁ ⋙ d₁) A B), h, ← hx, ← hy, d₁.map_comp, Category.assoc,
      ← δ_natural_assoc, tensorHom_comp_tensorHom]
    simp
  obtain ⟨_, h₆⟩ := hi (u₀.obj N ⊗ S₀.obj Q)
  rw [← h₆]
  refine k₂ ?_ ?_
  · obtain ⟨h₇, h₈⟩ := hi (u₀.obj N)
    rw [h₈]
    exact k₁ _ _ _
  · obtain ⟨h₇, h₈⟩ := hi (S₀.obj Q)
    rw [h₈, eqToHom_map, eqToHom_trans]

private theorem isIso_δ_comp_tensorHom {r : 𝒳 ⥤ 𝒴} {u : 𝒳 ⥤ 𝒯} {u₀ : 𝒴 ⥤ 𝒯₀} {B : 𝒯} {Y : 𝒯₀}
    {N : 𝒳} {M : 𝒴} (b : r.obj N ⟶ M) [IsIso b] (h₁ : (u ⋙ d₁).obj N = (r ⋙ u₀).obj N)
    (h₂ : d₁.obj B = Y) : IsIso (δ d₁ _ _ ≫ ((eqToHom h₁ ≫ u₀.map b) ⊗ₘ eqToHom h₂)) :=
  inferInstance

variable [MonoidalCategory 𝒮] [MonoidalCategory 𝒞₀] [P₀.Monoidal]

/-- A function on an integral is determined by its values. -/
private theorem eq_comp_of_unit {R : 𝒮 ⥤ 𝒯} [R.Monoidal] {R₀ : 𝒮 ⥤ 𝒯₀} [R₀.Monoidal]
    {σ : R ⋙ d₁ ⟶ R₀} [NatTrans.IsMonoidal σ] (hσ : ∀ A, ∃ h, σ.app A = eqToHom h) {A : 𝒯} {A₀ : 𝒯₀}
    {φ : d₁.obj A ⟶ A₀} {B : 𝒞} {B₀ : 𝒞₀} {T : A ⊗ R.obj (𝟙_ 𝒮) ⟶ P.obj B}
    {T₀ : A₀ ⊗ R₀.obj (𝟙_ 𝒮) ⟶ P₀.obj B₀} {v : d.obj B ⟶ B₀}
    {h₁ : (P ⋙ d₁).obj B = (d ⋙ P₀).obj B} {h₂ : d₁.obj (R.obj (𝟙_ 𝒮)) = R₀.obj (𝟙_ 𝒮)}
    (hT : ∀ ⦃x y : d.obj B ⟶ 𝟙_ 𝒞₀⦄, d₁.map T ≫ eqToHom h₁ ≫ P₀.map x =
      d₁.map T ≫ eqToHom h₁ ≫ P₀.map y → x = y)
    (hv : d₁.map T ≫ eqToHom h₁ ≫ P₀.map v = (δ d₁ _ _ ≫ (φ ⊗ₘ eqToHom h₂)) ≫ T₀)
    {z : B₀ ⟶ 𝟙_ 𝒞₀} {ψ : A₀ ⟶ 𝟙_ 𝒯₀}
    (hz : T₀ ≫ P₀.map z ≫ η P₀ = (ψ ⊗ₘ η R₀) ≫ (λ_ _).hom) {γ : d.obj B ⟶ 𝟙_ 𝒞₀}
    (hγ : d₁.map ((ρ_ A).inv ≫ A ◁ ε R ≫ T) ≫ eqToHom h₁ ≫ P₀.map γ ≫ η P₀ = φ ≫ ψ) :
    γ = v ≫ z := by
  have h : d₁.map ((ρ_ A).inv ≫ A ◁ ε R) ≫ (δ d₁ _ _ ≫ (φ ⊗ₘ eqToHom h₂)) ≫
      (ψ ⊗ₘ η R₀) ≫ (λ_ _).hom = φ ≫ ψ := by
    obtain ⟨_, h₃⟩ := hσ (𝟙_ 𝒮)
    have h₄ : d₁.map (ε R) ≫ eqToHom h₂ ≫ η R₀ = η d₁ := by
      have h : ε (R ⋙ d₁) ≫ σ.app (𝟙_ 𝒮) = ε R₀ := NatTrans.IsMonoidal.unit
      rw [comp_ε, Category.assoc, h₃] at h
      rw [← cancel_epi (ε d₁), reassoc_of% h, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
    have h₅ := map_whiskerLeft_comp_functionMul (F := d₁) (X := A) (a := φ ≫ ψ)
      (b := eqToHom h₂ ≫ η R₀) (ε R)
    rw [h₄, functionMul_η_right, functionMul, ← tensorHom_comp_tensorHom] at h₅
    simp only [d₁.map_comp, Category.assoc] at h₅ ⊢
    rw [h₅, ← d₁.map_comp_assoc, Iso.inv_hom_id, d₁.map_id, Category.id_comp]
  refine hT ((cancel_mono (η P₀)).mp ((cancel_epi (d₁.map ((ρ_ A).inv ≫ A ◁ ε R))).mp ?_))
  simp only [Functor.map_comp, Category.assoc] at hγ hv h ⊢
  rw [hγ, reassoc_of% hv, hz, h]

/-- The unit of a monoidal adjunction at the image of the unit. -/
private theorem unit_comp_map_η_comp_η {A : 𝒮 ⥤ 𝒯} [A.OplaxMonoidal] {T : 𝒯 ⥤ 𝒯₀}
    [T.OplaxMonoidal] {L : 𝒯₀ ⥤ 𝒞₀} [L.OplaxMonoidal] (a : L ⊣ P₀) [a.IsMonoidal] :
    a.unit.app (T.obj (A.obj (𝟙_ 𝒮))) ≫ P₀.map (η (A ⋙ T ⋙ L)) ≫ η P₀ = T.map (η A) ≫ η T := by
  have h : a.unit.app (𝟙_ 𝒯₀) ≫ P₀.map (η L) ≫ η P₀ = 𝟙 _ := by
    rw [reassoc_of% a.unit_app_unit_comp_map_η, Functor.Monoidal.ε_η]
    rfl
  have h₁ : η (A ⋙ T ⋙ L) = L.map (T.map (η A) ≫ η T) ≫ η L := by simp
  rw [h₁, P₀.map_comp, Category.assoc]
  exact ((Category.assoc _ _ _).symm.trans (a.unit_naturality _ =≫ _)).trans
    ((Category.assoc _ _ _).trans ((_ ≫= h).trans (Category.comp_id _)))

private theorem δ_prod_comp_tensor [MonoidalCategory 𝒳] [MonoidalCategory 𝒴] [BraidedCategory 𝒯₀]
    (F : 𝒳 ⥤ 𝒴) [F.Monoidal] (H : 𝒴 ⥤ 𝒯₀) [H.Monoidal] (R : 𝒮 ⥤ 𝒯₀) [R.Monoidal] (L : 𝒯₀ ⥤ 𝒞₀)
    [L.OplaxMonoidal] (w w' : 𝒳 × 𝒮) :
    δ ((F ⋙ 𝟭 𝒴 ⋙ H).prod R ⋙ tensor 𝒯₀ ⋙ L) w w' =
      δ (F.prod (𝟭 𝒮) ⋙ (𝟭 𝒴 ⋙ 𝟭 𝒴 ⋙ H).prod R ⋙ tensor 𝒯₀ ⋙ L) w w' := by
  have h : δ ((F ⋙ 𝟭 𝒴 ⋙ H).prod R) w w' =
      ((𝟭 𝒴 ⋙ 𝟭 𝒴 ⋙ H).prod R).map (δ (F.prod (𝟭 𝒮)) w w') ≫
        δ ((𝟭 𝒴 ⋙ 𝟭 𝒴 ⋙ H).prod R) ((F.prod (𝟭 𝒮)).obj w) ((F.prod (𝟭 𝒮)).obj w') := by
    ext <;> simp
  rw [comp_δ, comp_δ (F.prod (𝟭 𝒮)), comp_δ ((𝟭 𝒴 ⋙ 𝟭 𝒴 ⋙ H).prod R), h, Functor.map_comp,
    Category.assoc]
  rfl

end Strict

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A section gives a section of the local systems, in families over the curve. -/
theorem prodMap_localSystemsMap_comp {BG BM : Prestack k} {d : BG ⟶ BM} {q : BM ⟶ BG}
    (hq : d ≫ q = 𝟙 BG) : prod.map (localSystemsMap X d) (𝟙 (schemeDeRham X)) ≫
      prod.map (localSystemsMap X q) (𝟙 _) = 𝟙 _ := by
  rw [prod.map_map, ← localSystemsMap_comp, hq, localSystemsMap_id, Category.comp_id]
  exact prod.hom_ext
    ((prod.map_fst _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((prod.map_snd _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

section PulledLabels

variable {B B' : Prestack k} {r : B' ⟶ B} {N : sheafColours B} {N' N'' : sheafColours B'}
  (a : (colourPullback r).obj N ⟶ N') (Q : sheafColours (schemeDeRham X))

theorem isIso_pulledLabel [IsIso a] : IsIso (pulledLabel r a Q) :=
  isIso_δ_comp_tensorHom a _ _

/-- Inverse images of values are natural. -/
theorem pulledLabel_comp (y : N' ⟶ N'') :
    pulledLabel r a Q ≫
        (colourPullback (universalMap X B')).map y ▷ (colourPullback (prod.snd _ _)).obj Q =
      pulledLabel r (a ≫ y) Q := by
  rw [pulledLabel, pulledLabel, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.assoc, ← Functor.map_comp, Category.comp_id]

end PulledLabels

variable [IsProper X.hom]

section Integrals

variable {B : Prestack k}

/-- Values of integrals are natural. -/
theorem toIntegral_comp_map {M M' : sheafColours B} (y : M ⟶ M')
    (Q : sheafColours (schemeDeRham X)) :
    toIntegral (𝟭 (sheafColours B)) (𝟭 _) M Q ≫ (colourPullback (prod.fst _ _)).map
        ((labelIntegrals (𝟭 (sheafColours B)) (𝟭 _)).map (Prod.mkHom y (𝟙 Q))) =
      (colourPullback (universalMap X B)).map y ▷ (colourPullback (prod.snd _ _)).obj Q ≫
        toIntegral (𝟭 (sheafColours B)) (𝟭 _) M' Q := by
  have h : (colourPullback (universalMap X B)).map y ⊗ₘ (colourPullback (prod.snd _ _)).map (𝟙 Q) =
      (colourPullback (universalMap X B)).map y ▷ (colourPullback (prod.snd _ _)).obj Q := by
    rw [CategoryTheory.Functor.map_id, tensorHom_id]
  exact (congrArg (fun f => toIntegral (𝟭 (sheafColours B)) (𝟭 _) M Q ≫
    (colourPullback (prod.fst _ _)).map ((integrateCurve X _).map f)) h).trans
      ((integrateCurveAdjunction X (localSystems X B)).unit.naturality
        ((colourPullback (universalMap X B)).map y ▷ (colourPullback (prod.snd _ _)).obj Q)).symm

variable (X B) in
/-- The integral of the unit maps to the unit. -/
theorem toIntegral_comp_map_η :
    toIntegral (X := X) (𝟭 (sheafColours B)) (𝟭 _) (𝟙_ _) (𝟙_ _) ≫
      (colourPullback (prod.fst _ _)).map (η (labelIntegrals (𝟭 (sheafColours B)) (𝟭 _))) ≫
        η (colourPullback (prod.fst _ _)) =
    (η (colourPullback (universalMap X B)) ⊗ₘ η (colourPullback (prod.snd _ _))) ≫ (λ_ _).hom := by
  refine (unit_comp_map_η_comp_η (A := (𝟭 (sheafColours B) ⋙ 𝟭 _ ⋙
    colourPullback (universalMap X B)).prod (colourPullback (prod.snd _ _)))
      (T := MonoidalCategory.tensor _) (integrateCurveAdjunction X (localSystems X B))).trans ?_
  refine congrArg (fun f => (f ⊗ₘ η (colourPullback (prod.snd _ _))) ≫ (λ_ _).hom) ?_
  simp

/-- Maps out of integrals are determined by their values. -/
theorem toIntegral_hom_ext {M : sheafColours B} {Q : sheafColours (schemeDeRham X)}
    {C : sheafColours (localSystems X B)}
    ⦃x y : (labelIntegrals (𝟭 (sheafColours B)) (𝟭 _)).obj (M, Q) ⟶ C⦄
    (h : toIntegral (𝟭 (sheafColours B)) (𝟭 _) M Q ≫ (colourPullback (prod.fst _ _)).map x =
      toIntegral (𝟭 (sheafColours B)) (𝟭 _) M Q ≫ (colourPullback (prod.fst _ _)).map y) :
    x = y := by
  refine ((integrateCurveAdjunction X (localSystems X B)).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

end Integrals

section Composite

variable {BG BM : Prestack k} {d : BG ⟶ BM} {q : BM ⟶ BG} (hq : d ≫ q = 𝟙 BG) {N : sheafColours BG}
  {M : sheafColours BM} {a : (colourPullback q).obj N ⟶ M} {b : (colourPullback d).obj M ⟶ N}
  (hab : eqToHom (colourPullback_obj_eq_self hq N).symm ≫ (colourPullback d).map a ≫ b = 𝟙 N)
  (Q : sheafColours (schemeDeRham X))

include hab

/-- **Values that compose to the identity** have integrals that compose to the identity. -/
theorem map_comp_eq_app {i : colourPullback (localSystemsMap X q) ⋙
      colourPullback (localSystemsMap X d) ≅ 𝟭 _} (hi : ∀ N, ∃ h, i.hom.app N = eqToHom h)
    {B : sheafColours (localSystems X BM)} {T : (colourPullback (universalMap X BM)).obj M ⊗
      (colourPullback (prod.snd _ _)).obj Q ⟶ (colourPullback (prod.fst _ _)).obj B}
    {κ : (colourPullback (localSystemsMap X q)).obj
      ((labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)).obj (N, Q)) ⟶ B}
    (hκ : (colourPullback (prod.map (localSystemsMap X q) (𝟙 _))).map
        (toIntegral (𝟭 (sheafColours BG)) (𝟭 _) N Q) ≫
      eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X q) (𝟙 (schemeDeRham X)))
        ((labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)).obj (N, Q))) ≫
          (colourPullback (prod.fst (localSystems X BM) (schemeDeRham X))).map κ =
        pulledLabel q a Q ≫ T)
    {κ' : (colourPullback (localSystemsMap X d)).obj B ⟶
      (labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)).obj (N, Q)}
    (hκ' : (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map T ≫
      eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X))) B) ≫
        (colourPullback (prod.fst (localSystems X BG) (schemeDeRham X))).map κ' =
          pulledLabel d b Q ≫ toIntegral (𝟭 (sheafColours BG)) (𝟭 _) N Q) :
    (colourPullback (localSystemsMap X d)).map κ ≫ κ' =
      i.hom.app ((labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)).obj (N, Q)) := by
  obtain ⟨i₁, _, hi₁⟩ := exists_colourPullback_id (prodMap_localSystemsMap_comp (X := X) hq)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X)))
  obtain ⟨e₁, -, he₁⟩ := exists_colourPullback_square (prodMap_localSystemsMap_universal X d)
  have h : (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map (pulledLabel q a Q) ≫
      pulledLabel d b Q = eqToHom (colourPullback_obj_eq_self (prodMap_localSystemsMap_comp hq)
        ((colourPullback (universalMap X BG)).obj N ⊗ (colourPullback (prod.snd _ _)).obj Q)) :=
    map_tensorHom_comp_tensorHom (i := i₁.hom) (e := e₁.hom) (fun A => ⟨_, hi₁ A⟩)
      (fun A => ⟨_, he₁ A⟩) hab _ _ _ _ _
  exact map_comp_eq_app_of_unit (e := e.hom) (i₁ := i₁.hom) hi (fun A => ⟨_, hi₁ A⟩)
    (fun A => ⟨_, he A⟩) toIntegral_hom_ext h hκ hκ'

end Composite

section Values

variable (x : point k ⟶ schemeDeRham X) {B B' : Prestack k} (r : B' ⟶ B) {𝒱 𝒲 : Type*}
  [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲] [MonoidalCategory 𝒲] (V : 𝒱 ⥤ sheafColours B)
  [V.Monoidal] (E : 𝒲 ⥤ 𝒱) [E.Monoidal]

include x

/-- **Base change for integrals of labels, with values**: a vector in a label over `B'` gives a
value of its integral. -/
theorem exists_labelIntegrals_values :
    ∃ c : labelIntegrals (X := X) V E ⋙ colourPullback (localSystemsMap X r) ≅
        (E ⋙ V ⋙ colourPullback r).prod (𝟭 (sheafColours (schemeDeRham X))) ⋙
          labelIntegrals (𝟭 (sheafColours B')) (𝟭 _),
      (∀ w w', δ (labelIntegrals V E ⋙ colourPullback (localSystemsMap X r)) w w' ≫
        (c.hom.app w ⊗ₘ c.hom.app w') = c.hom.app (w ⊗ w') ≫
          δ ((E ⋙ V ⋙ colourPullback r).prod (𝟭 (sheafColours (schemeDeRham X))) ⋙
            labelIntegrals (𝟭 (sheafColours B')) (𝟭 _)) w w') ∧
      ∀ W Q {N : sheafColours B'} (y : (E ⋙ V ⋙ colourPullback r).obj W ⟶ N),
        (colourPullback (prod.map (localSystemsMap X r) (𝟙 _))).map (toIntegral V E W Q) ≫
          eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X r) (𝟙 (schemeDeRham X)))
            ((labelIntegrals V E).obj (W, Q))) ≫
            (colourPullback (prod.fst (localSystems X B') (schemeDeRham X))).map
              (labelValue c.hom y Q) =
        pulledLabel r y Q ≫ toIntegral (𝟭 (sheafColours B')) (𝟭 _) N Q := by
  let F := E ⋙ V ⋙ colourPullback r
  obtain ⟨c, hc, h⟩ : ∃ c : labelIntegrals (X := X) V E ⋙ colourPullback (localSystemsMap X r) ≅
      F.prod (𝟭 (sheafColours (schemeDeRham X))) ⋙ labelIntegrals (𝟭 (sheafColours B')) (𝟭 _),
      (∀ w w', δ (labelIntegrals V E ⋙ colourPullback (localSystemsMap X r)) w w' ≫
        (c.hom.app w ⊗ₘ c.hom.app w') = c.hom.app (w ⊗ w') ≫
          δ (F.prod (𝟭 (sheafColours (schemeDeRham X))) ⋙
            labelIntegrals (𝟭 (sheafColours B')) (𝟭 _)) w w') ∧
      ∀ W Q, (colourPullback (prod.map (localSystemsMap X r) (𝟙 _))).map (toIntegral V E W Q) ≫
        eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X r) (𝟙 (schemeDeRham X)))
          ((labelIntegrals V E).obj (W, Q))) ≫
          (colourPullback (prod.fst (localSystems X B') (schemeDeRham X))).map (c.hom.app (W, Q)) =
        pulledLabel r (𝟙 (F.obj W)) Q ≫
          toIntegral (𝟭 (sheafColours B')) (𝟭 _) (F.obj W) Q := by
    have : NatTrans.IsMonoidal F.rightUnitor.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal F.rightUnitor.inv)
    obtain ⟨c, hc, -, hc'⟩ := exists_labelIntegrals_iso (x := x) (V := V) (E := E) (V' := 𝟭 _)
      (E' := F) r F.rightUnitor.symm
    exact ⟨c, fun w w' => (hc w w').trans (_ ≫= δ_prod_comp_tensor F _ _ _ w w'), hc'⟩
  refine ⟨c, hc, fun W Q N y => comp_map_labelValue (h W Q) ?_⟩
  rw [Category.assoc, toIntegral_comp_map, ← Category.assoc, pulledLabel_comp]
  exact congrArg (fun z => pulledLabel r z Q ≫ _) (Category.id_comp y)

end Values

section Lifts

variable {x : point k ⟶ schemeDeRham X} {BG BM : Prestack k} {d : BG ⟶ BM} {𝒱₀ 𝒱 𝒲 𝒥 : Type*}
  [Category* 𝒱₀] [Category* 𝒱] [Category* 𝒲] [Category* 𝒥]

/-- **A function on an integral** is the value of the function on the curve. -/
theorem eq_labelValue_comp_η {V : 𝒱 ⥤ sheafColours BM} {E : 𝒲 ⥤ 𝒱}
    {c : labelIntegrals (X := X) V E ⋙ colourPullback (localSystemsMap X d) ≅
      (E ⋙ V ⋙ colourPullback d).prod (𝟭 (sheafColours (schemeDeRham X))) ⋙
        labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)}
    (hc : ∀ W Q {N : sheafColours BG} (y : (E ⋙ V ⋙ colourPullback d).obj W ⟶ N),
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map (toIntegral V E W Q) ≫
        eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X)))
          ((labelIntegrals V E).obj (W, Q))) ≫
          (colourPullback (prod.fst (localSystems X BG) (schemeDeRham X))).map
            (labelValue c.hom y Q) =
      pulledLabel d y Q ≫ toIntegral (𝟭 (sheafColours BG)) (𝟭 _) N Q)
    {J : 𝒲} {g : (E ⋙ V ⋙ colourPullback d).obj J ⟶ 𝟙_ _}
    {γ : (colourPullback (localSystemsMap X d)).obj ((labelIntegrals V E).obj (J, 𝟙_ _)) ⟶ 𝟙_ _}
    (hγ : (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map ((integralUnit X V E).app J) ≫
      restrictFunctions (prod.map_fst _ _).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X d).symm g) :
    γ = labelValue c.hom g (𝟙_ _) ≫ η (labelIntegrals (𝟭 (sheafColours BG)) (𝟭 _)) := by
  obtain ⟨σ, _, hσ⟩ : ∃ σ : colourPullback (prod.snd (localSystems X BM) (schemeDeRham X)) ⋙
      colourPullback (prod.map (localSystemsMap X d) (𝟙 _)) ≅ colourPullback (prod.snd _ _),
        NatTrans.IsMonoidal σ.hom ∧ ∀ A, ∃ h, σ.hom.app A = eqToHom h := by
    rw [← (prod.map_snd (localSystemsMap X d) (𝟙 (schemeDeRham X))).trans (Category.comp_id _)]
    exact exists_colourPullback_comp _ _
  have : IsIso (pulledLabel (X := X) d (𝟙 ((E ⋙ V ⋙ colourPullback d).obj J)) (𝟙_ _)) :=
    isIso_pulledLabel (𝟙 ((colourPullback d).obj (V.obj (E.obj J)))) _
  exact eq_comp_of_unit (σ := σ.hom) hσ (hom_ext_of_isIso (hc J (𝟙_ _) (𝟙 _)) toIntegral_hom_ext)
    (hc J (𝟙_ _) g) (toIntegral_comp_map_η X BG) (hγ.trans (Category.assoc _ _ _).symm)

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒲] (V₀ : 𝒱₀ ⥤ sheafColours BG)
  {V : 𝒱 ⥤ sheafColours BM} [V.Monoidal] {E : 𝒲 ⥤ 𝒱} [E.Monoidal] {e : 𝒥 ⥤ 𝒱}
  {j : 𝒥 ⥤ 𝒲 × sheafColours (schemeDeRham X)}
  (ι : e ⋙ V ⋙ colourPullback (evaluationAt x BM) ⟶ j ⋙ labelIntegrals V E)

/-- **Integrals of labels lift** to products of labels. -/
theorem exists_hasLift_integral {J : 𝒲} {g : (E ⋙ V ⋙ colourPullback d).obj J ⟶ 𝟙_ _}
    {γ : (colourPullback (localSystemsMap X d)).obj ((labelIntegrals V E).obj (J, 𝟙_ _)) ⟶ 𝟙_ _}
    (hγ : (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map ((integralUnit X V E).app J) ≫
      restrictFunctions (prod.map_fst _ _).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X d).symm g)
    {U : 𝒱₀} {w' : 𝒲} (b : (E ⋙ V ⋙ colourPullback d).obj w' ≅ V₀.obj U)
    (Q : sheafColours (schemeDeRham X)) :
    ∃ h : (colourPullback (localSystemsMap X d)).obj ((labelIntegrals V E).obj (w', Q)) ≅
        (labelIntegrals V₀ (𝟭 _)).obj (U, Q),
      ∀ {q : BM ⟶ BG} (hq : d ≫ q = 𝟙 BG) {i : colourPullback (localSystemsMap X q) ⋙
          colourPullback (localSystemsMap X d) ≅ 𝟭 _}
        (_ : ∀ N, ∃ h, i.hom.app N = eqToHom h) {w : 𝒲}
        (a : (colourPullback q).obj (V₀.obj U) ≅ V.obj (E.obj w)) {s : ℕ}
        (f : w ⟶ w' ⊗ tensorPow J s),
        eqToHom (colourPullback_obj_eq_self hq (V₀.obj U)).symm ≫
          (colourPullback d).map (a.hom ≫ V.map (E.map f)) ≫ vectorMul (E ⋙ V ⋙ colourPullback d)
            b.hom (functionPower (E ⋙ V ⋙ colourPullback d) g s) = 𝟙 (V₀.obj U) →
        HasLift ι i γ (t := movingLabel (w', Q)) h.hom := by
  obtain ⟨c, hc, hc'⟩ := exists_labelIntegrals_values x d V E
  refine ⟨asIso (labelValue c.hom b.hom Q), fun {q} hq {i} hi {w} a {s} f h => ?_⟩
  obtain ⟨c', -, h'⟩ := exists_labelIntegrals_values x q (𝟭 (sheafColours BG)) (𝟭 _)
  rw [Functor.map_comp, Category.assoc] at h
  rw [eq_labelValue_comp_η hc' hγ]
  exact HasLift.of_labelValue hc ι f (asIso (labelValue c'.hom a.hom Q))
    (map_comp_eq_app hq h Q hi (h' _ Q a.hom) (hc' w Q _))

end Lifts

end SatakeTheory.MainEquivalence

end
