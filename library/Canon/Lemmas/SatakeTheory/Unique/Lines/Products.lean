import Canon.Lemmas.SatakeTheory.Unique.Lines.KindOperations
import Canon.Lemmas.SatakeTheory.Unique.Lines.TupleImages
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations

/-!
# Products over one label

Objects over colours with one label, of base kind or of Hecke kind, have a product in the order of
their positions.  It is associative: a product may be taken in two parts, each of them in order, as
long as no object of Hecke kind of the second part stands before one of the first.

## Main definitions and results

* `SatakeTheory.IsProduct P ε κ A y`: the object `y` of kind `κ` is the product of the objects `A`.
* `SatakeTheory.isProduct_pair_iff`: products in two parts.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {m n : ℕ} {ε : Fin m → Bool}

/-- The member at a position, as a map of positions. -/
theorem kindsMap_positionMap {δ : Fin n → Bool} {u : Fin m → Option (Fin n)}
    (hu : IsKindsMap ε δ u) (b : Fin n) {v : Fin m → Option (Fin 1)}
    (hv : IsKindsMap ε (fun _ => δ b) v) (h : ∀ a, v a = some 0 ↔ u a = some b) :
    kindsMap.{w} u hu ≫ positionMap (kinds δ) b = kindsMap (δ := fun _ => δ b) v hv := by
  have key : ∀ (a : Fin m) (c : Fin 1),
      (kindsMap.{w} u hu ≫ positionMap (kinds δ) b).index a = some c ↔ u a = some b :=
    fun a c => index_comp_positionMap
  refine hom_ext_of_meets (fun a => Option.ext fun c => (key a c).trans ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    ((isOrderedBy_kindsMap u hu).before_comp_iff (isOrderedBy_of_injective (fun a a' c h h' =>
      (index_positionMap.1 h).trans (index_positionMap.1 h').symm) fun _ => 0))
    (isOrderedBy_kindsMap v hv) fun a a' c hc hc' => ?_
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (h a).symm
  · have hb := (key a c).1 hc
    have hb' := (key a' c).1 hc'
    refine ⟨?_, fun e => ⟨b, b, hb, hb', Or.inr ⟨rfl, e⟩⟩⟩
    rintro ⟨_, _, _, _, e | ⟨-, e⟩⟩
    · exact absurd e (lt_irrefl _)
    · exact e

/-- The selection of some positions. -/
theorem isKindsMap_select {σ : Fin n → Fin m} (hσ : σ.Injective) :
    IsKindsMap ε (ε ∘ σ) σ.partialInv where
  isBase a b h hb := by
    rwa [← (hσ.isPartialInv b a).1 h]
  exists_hecke b hb := ⟨σ b, (hσ.isPartialInv b _).2 rfl, hb⟩

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- The members of a tuple are its images. -/
theorem isImage_positionMap {S : FactorisationOperad.{w}} (hP : HasTuples P)
    {A : Fin S.index.card → 𝒳} (hA : ∀ a, P.obj (A a) = single (S.colour a))
    (a : Fin S.index.card) : IsImage P (positionMap S a) A (A a) := by
  obtain ⟨x, π, -, hπ⟩ := hP.exists_tuple S A hA
  exact ⟨x, π, π a, hπ, hπ a⟩

/-- **Images that forget members** are images of the others. -/
theorem isImage_select_iff (hP : HasTuples P) {σ : Fin n → Fin m} (hσ : σ.Injective)
    {T : FactorisationOperad.{w}} {g : kinds (ε ∘ σ) ⟶ T} {A : Fin m → 𝒳}
    (hA : ∀ a, P.obj (A a) = single (FactorisationColour.whole 0 (ε a))) {y : 𝒳} :
    IsImage P (kindsMap _ (isKindsMap_select hσ) ≫ g) A y ↔ IsImage P g (A ∘ σ) y := by
  have key : ∀ b : Fin n, kindsMap.{w} _ (isKindsMap_select (ε := ε) hσ) ≫
      positionMap (kinds (ε ∘ σ)) b = positionMap (kinds ε) (σ b) := fun b => by
    have h : ∀ (a : Fin m) (c : Fin 1), (kindsMap.{w} _ (isKindsMap_select (ε := ε) hσ) ≫
        positionMap (kinds (ε ∘ σ)) b).index a = some c ↔ σ b = a :=
      fun a c => index_comp_positionMap.trans (hσ.isPartialInv b a)
    exact hom_ext_of_injective (fun a a' c h₁ h₂ => ((h a c).1 h₁).symm.trans ((h a' c).1 h₂))
      (fun a c => (h a c).trans (eq_comm.trans index_positionMap.symm))
      fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  have h : ∀ b, IsImage P (kindsMap.{w} _ (isKindsMap_select (ε := ε) hσ) ≫
      positionMap (kinds (ε ∘ σ)) b) A (A (σ b)) := fun b => by
    rw [key b]
    exact isImage_positionMap (S := kinds ε) hP hA (σ b)
  exact ⟨IsImage.of_comp hP h, IsImage.comp hP hA h⟩

variable (P) in
/-- An object over a colour with one label is the product of objects over such colours, in the order
of their positions. -/
def IsProduct (ε : Fin m → Bool) (κ : Bool) (A : Fin m → 𝒳) (y : 𝒳) : Prop :=
  ∃ h : IsKindsMap ε (fun _ : Fin 1 => κ) fun _ => some 0, IsImage P (kindsMap _ h) A y

/-- The factors lie over their colours. -/
theorem IsProduct.obj_eq {κ : Bool} {A : Fin m → 𝒳} {y : 𝒳} (h : IsProduct P ε κ A y) (a : Fin m) :
    P.obj (A a) = single (FactorisationColour.whole 0 (ε a)) :=
  h.2.obj_eq a

/-- An object is the product of itself alone. -/
theorem isProduct_one (hP : HasTuples P) {κ : Bool} {y : 𝒳}
    (hy : P.obj y = single (FactorisationColour.whole 0 κ)) :
    IsProduct P (fun _ : Fin 1 => κ) κ (fun _ => y) y := by
  have h : IsKindsMap (fun _ : Fin 1 => κ) (fun _ : Fin 1 => κ) fun _ => some 0 :=
    ⟨fun _ _ _ h => h, fun b hb => ⟨b, congrArg some (Subsingleton.elim _ _), hb⟩⟩
  have key : kindsMap.{w} _ h = positionMap (kinds fun _ : Fin 1 => κ) (0 : Fin 1) :=
    hom_ext_of_injective (fun a a' c _ _ => Subsingleton.elim (α := Fin 1) _ _)
      (fun a c => iff_of_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
        (index_positionMap.2 (Subsingleton.elim (α := Fin 1) _ _)))
      fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  refine ⟨h, ?_⟩
  rw [key]
  exact isImage_positionMap (S := kinds fun _ : Fin 1 => κ) hP (fun _ => hy) (0 : Fin 1)

/-- The first part of a map of positions. -/
theorem kindsMap_positionMap_eq_select {δ : Fin n → Bool} {u : Fin m → Fin n}
    (hu : IsKindsMap ε δ fun a => some (u a)) {p : ℕ} {σ : Fin p → Fin m} (hσ : StrictMono σ)
    {b : Fin n} (hb : ∀ a, u a = b ↔ ∃ i, σ i = a)
    (h : IsKindsMap (ε ∘ σ) (fun _ : Fin 1 => δ b) fun _ => some 0) :
    kindsMap.{w} _ hu ≫ positionMap (kinds δ) b =
      kindsMap _ (isKindsMap_select hσ.injective) ≫ kindsMap _ h := by
  have key : ∀ a, (σ.partialInv a).bind (fun _ => some (0 : Fin 1)) = some 0 ↔ u a = b :=
      fun a => by
    rw [hb, Option.bind_eq_some_iff]
    exact ⟨fun ⟨i, hi, _⟩ => ⟨i, (hσ.injective.isPartialInv i a).1 hi⟩,
      fun ⟨i, hi⟩ => ⟨i, (hσ.injective.isPartialInv i a).2 hi, rfl⟩⟩
  have hv : IsKindsMap ε (fun _ : Fin 1 => δ b)
      fun a => (σ.partialInv a).bind fun _ => some 0 := by
    refine ⟨fun a c h' hδ => hu.isBase a b (congrArg some ((key a).1 ?_)) hδ, fun c hδ => ?_⟩
    · rwa [Subsingleton.elim c 0] at h'
    · obtain ⟨a, ha, hε⟩ := hu.exists_hecke b hδ
      exact ⟨a, Subsingleton.elim (0 : Fin 1) c ▸ (key a).2 (Option.some_injective _ ha), hε⟩
  refine (kindsMap_positionMap hu b hv fun a => (key a).trans
    (Option.some_injective _).eq_iff.symm).trans
    (kindsMap_comp (isKindsMap_select hσ.injective) h hv (fun a => rfl) ?_).symm
  intro a a' i i' _ _ hi hi' h'
  obtain rfl := (hσ.injective.isPartialInv i a).1 hi
  obtain rfl := (hσ.injective.isPartialInv i' a').1 hi'
  exact (hσ.lt_iff_lt.1 h').le

variable {p q : ℕ} {ε₀ : Fin p → Bool} {ε₁ : Fin q → Bool} {κ δ₀ δ₁ : Bool} {A : Fin m → 𝒳}
  {A₀ : Fin p → 𝒳} {A₁ : Fin q → 𝒳} {B₀ B₁ y : 𝒳}

/-- **Products may be taken in two parts.** -/
theorem isProduct_pair_iff (hP : HasTuples P) (h₀ : IsProduct P ε₀ δ₀ A₀ B₀)
    (h₁ : IsProduct P ε₁ δ₁ A₁ B₁) (σ : Fin p → Fin m) (τ : Fin q → Fin m) (u : Fin m → Fin 2)
    (hσ : StrictMono σ) (hτ : StrictMono τ) (hε₀ : ∀ i, ε₀ i = ε (σ i)) (hε₁ : ∀ i, ε₁ i = ε (τ i))
    (hA₀ : ∀ i, A₀ i = A (σ i)) (hA₁ : ∀ i, A₁ i = A (τ i))
    (hu₀ : ∀ a, u a = 0 ↔ ∃ i, σ i = a) (hu₁ : ∀ a, u a = 1 ↔ ∃ i, τ i = a)
    (hm : ∀ a a', ε a = true → ε a' = true → a < a' → u a ≤ u a') :
    IsProduct P ![δ₀, δ₁] κ ![B₀, B₁] y ↔ IsProduct P ε κ A y := by
  obtain rfl : ε₀ = ε ∘ σ := funext hε₀
  obtain rfl : ε₁ = ε ∘ τ := funext hε₁
  obtain rfl : A₀ = A ∘ σ := funext hA₀
  obtain rfl : A₁ = A ∘ τ := funext hA₁
  obtain ⟨k₀, h₀⟩ := h₀
  obtain ⟨k₁, h₁⟩ := h₁
  have hu : ∀ a, (u a = 0 ∧ ∃ i, σ i = a) ∨ u a = 1 ∧ ∃ i, τ i = a := fun a =>
    (show u a = 0 ∨ u a = 1 by lia).imp (fun h => ⟨h, (hu₀ a).1 h⟩) fun h => ⟨h, (hu₁ a).1 h⟩
  have hA : ∀ a, P.obj (A a) = single (FactorisationColour.whole 0 (ε a)) := fun a => by
    obtain ⟨-, i, rfl⟩ | ⟨-, i, rfl⟩ := hu a
    exacts [h₀.obj_eq i, h₁.obj_eq i]
  have hf : IsKindsMap ε ![δ₀, δ₁] fun a => some (u a) := by
    refine ⟨fun a b e hb => ?_, Fin.forall_fin_two.2 ⟨fun hb => ?_, fun hb => ?_⟩⟩
    · obtain rfl := Option.some_injective _ e
      obtain ⟨e, i, rfl⟩ | ⟨e, i, rfl⟩ := hu a <;> rw [e] at hb
      exacts [k₀.isBase i 0 rfl hb, k₁.isBase i 0 rfl hb]
    · obtain ⟨i, -, hi⟩ := k₀.exists_hecke 0 hb
      exact ⟨σ i, congrArg some ((hu₀ _).2 ⟨i, rfl⟩), hi⟩
    · obtain ⟨i, -, hi⟩ := k₁.exists_hecke 0 hb
      exact ⟨τ i, congrArg some ((hu₁ _).2 ⟨i, rfl⟩), hi⟩
  have key : ∀ b : Fin 2, IsImage P (kindsMap.{w} _ hf ≫ positionMap (kinds ![δ₀, δ₁]) b) A
      ((![B₀, B₁] : Fin 2 → 𝒳) b) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [kindsMap_positionMap_eq_select hf hσ hu₀ k₀]
      exact (isImage_select_iff hP hσ.injective hA).2 h₀
    · rw [kindsMap_positionMap_eq_select hf hτ hu₁ k₁]
      exact (isImage_select_iff hP hτ.injective hA).2 h₁
  have hk : ∀ (h : IsKindsMap ![δ₀, δ₁] (fun _ : Fin 1 => κ) fun _ => some 0)
      (h' : IsKindsMap ε (fun _ : Fin 1 => κ) fun _ => some 0),
      kindsMap.{w} _ hf ≫ kindsMap _ h = kindsMap _ h' := fun h h' =>
    kindsMap_comp hf h h' (fun a => rfl) fun a a' b b' ha ha' e e' l => by
      obtain rfl := Option.some_injective _ e
      obtain rfl := Option.some_injective _ e'
      exact hm a a' ha ha' l
  constructor
  · rintro ⟨h, hy⟩
    have h' : IsKindsMap ε (fun _ : Fin 1 => κ) fun _ => some 0 :=
      ⟨fun a b _ hb => hf.isBase a _ rfl (h.isBase _ b (by rw [Subsingleton.elim b 0]) hb),
        fun b hb => by
          obtain ⟨c, -, hc⟩ := h.exists_hecke b hb
          obtain ⟨a, -, ha⟩ := hf.exists_hecke c hc
          exact ⟨a, by rw [Subsingleton.elim b 0], ha⟩⟩
    exact ⟨h', hk h h' ▸ IsImage.comp hP hA key hy⟩
  · rintro ⟨h', hy⟩
    have h : IsKindsMap ![δ₀, δ₁] (fun _ : Fin 1 => κ) fun _ => some 0 := by
      refine ⟨fun c b _ hb => ?_, fun b hb => ?_⟩
      · refine Bool.eq_false_iff.2 fun hc => ?_
        obtain ⟨a, -, ha⟩ := hf.exists_hecke c hc
        exact Bool.false_ne_true ((h'.isBase a b (by rw [Subsingleton.elim b 0]) hb).symm.trans ha)
      · obtain ⟨a, -, ha⟩ := h'.exists_hecke b hb
        exact ⟨u a, by rw [Subsingleton.elim b 0], Bool.of_not_eq_false fun hc =>
          Bool.false_ne_true ((hf.isBase a _ rfl hc).symm.trans ha)⟩
    exact ⟨h, IsImage.of_comp hP key (hk h h' ▸ hy)⟩

end SatakeTheory
