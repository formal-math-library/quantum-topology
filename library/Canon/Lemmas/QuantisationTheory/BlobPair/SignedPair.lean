/-
Injectivity of products of complexes of signed tuples.
-/
import Canon.Lemmas.QuantisationTheory.BlobPair.Straighten
import Canon.Lemmas.BlobComplex.SignedComplexZero
import Canon.Lemmas.ChainFactorization.Gluing.SignedPairing
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Injectivity of products of complexes of signed tuples

A map on the tensor product of two complexes of signed tuples that sends two generators to the
concatenated tuple with the product of the labels is injective in every degree, provided that
labelled tuples have no repeats, that the entries of the two factors stay apart, and that the
product of labels is injective on each pair of tuples.

## Main results

* `QuantisationTheory.BlobPair.injective_of_gen`: the criterion.
-/

open Function Set DirectSum CategoryTheory MonoidalCategory BlobComplex.SignedComplex TensorProduct

universe w

noncomputable section

namespace QuantisationTheory.BlobPair

open Classical

variable {k : Type w} [CommRing k] {β₁ β₂ β₃ : Type} {L₁ L₂ L₃ : Type w}
  [AddCommGroup L₁] [Module k L₁] [AddCommGroup L₂] [Module k L₂] [AddCommGroup L₃] [Module k L₃]
  {V₁ : ∀ m, (Fin m → β₁) → Submodule k L₁} {V₂ : ∀ m, (Fin m → β₂) → Submodule k L₂}
  {V₃ : ∀ m, (Fin m → β₃) → Submodule k L₃}
  (hperm₁ : ∀ {m} (B : Fin m → β₁) (σ : Equiv.Perm (Fin m)), V₁ m (B ∘ σ) = V₁ m B)
  (hperm₂ : ∀ {m} (B : Fin m → β₂) (σ : Equiv.Perm (Fin m)), V₂ m (B ∘ σ) = V₂ m B)
  (hperm₃ : ∀ {m} (B : Fin m → β₃) (σ : Equiv.Perm (Fin m)), V₃ m (B ∘ σ) = V₃ m B)
  (hdel₁ : ∀ {m} (B : Fin (m + 1) → β₁) (i : Fin (m + 1)),
    V₁ (m + 1) B ≤ V₁ m (B ∘ i.succAbove))
  (hdel₂ : ∀ {m} (B : Fin (m + 1) → β₂) (i : Fin (m + 1)),
    V₂ (m + 1) B ≤ V₂ m (B ∘ i.succAbove))

/-- The inclusion of a bidegree in a degree of the tensor product. -/
def incl {n i j : ℕ} (h : i + j = n) :
    Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j →ₗ[k]
      (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n :=
  (HomologicalComplex.ιTensorObj (complex V₁ hperm₁ hdel₁) (complex V₂ hperm₂ hdel₂) i j n h).hom

/-- Two generators in a degree of the tensor product. -/
abbrev pairGen {n i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (x : L₁) (D : Fin j → β₂) (y : L₂) :
    (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n :=
  incl hperm₁ hperm₂ hdel₁ hdel₂ h (gen V₁ hperm₁ B x ⊗ₜ gen V₂ hperm₂ D y)

/-- Linear maps out of a degree of the tensor product are determined by pairs of generators. -/
theorem tensor_ext {n : ℕ} {A : Type w} [AddCommGroup A] [Module k A]
    {φ ψ : (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n →ₗ[k] A}
    (H : ∀ {i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (x : L₁) (D : Fin j → β₂) (y : L₂),
      x ∈ V₁ i B → y ∈ V₂ j D → φ (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h B x D y) =
        ψ (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h B x D y)) : φ = ψ := by
  refine congrArg ModuleCat.Hom.hom (a₁ := ModuleCat.ofHom φ) (a₂ := ModuleCat.ofHom ψ)
    (HomologicalComplex.mapBifunctor.hom_ext fun i j (h : i + j = n) => ?_)
  refine ModuleCat.hom_ext (TensorProduct.ext ?_)
  exact chains_ext hperm₁ fun B x hx => chains_ext hperm₂ fun D y hy => H h B x D y hx hy

/-- The component of a degree of the tensor product in bidegree `(i, j)`. -/
def bidegree {n i j : ℕ} (h : i + j = n) :
    (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n →ₗ[k]
      Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j :=
  (HomologicalComplex.mapBifunctorDesc (K₁ := complex V₁ hperm₁ hdel₁)
    (K₂ := complex V₂ hperm₂ hdel₂) (F := curriedTensor (ModuleCat.{w} k))
    (c := ComplexShape.down ℕ)
    (A := ModuleCat.of k (Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j)) fun i' j' h' =>
      if e : i' = i then
        eqToHom (by
          obtain rfl : j' = j := by
            have h'' : i' + j' = n := h'
            omega
          rw [e]; rfl)
      else 0).hom

theorem bidegree_pairGen {n i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (x : L₁) (D : Fin j → β₂)
    (y : L₂) :
    bidegree hperm₁ hperm₂ hdel₁ hdel₂ h (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h B x D y) =
      gen V₁ hperm₁ B x ⊗ₜ gen V₂ hperm₂ D y := by
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.ι_mapBifunctorDesc (F := curriedTensor (ModuleCat.{w} k))
      (K₁ := complex V₁ hperm₁ hdel₁) (K₂ := complex V₂ hperm₂ hdel₂) (c := ComplexShape.down ℕ)
      (A := ModuleCat.of k (Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j)) _ i j h)) _).trans ?_
  rw [dif_pos rfl]
  rfl

theorem bidegree_pairGen_of_ne {n i j i' j' : ℕ} (h : i + j = n) (h' : i' + j' = n) (hne : i' ≠ i)
    (B : Fin i' → β₁) (x : L₁) (D : Fin j' → β₂) (y : L₂) :
    bidegree hperm₁ hperm₂ hdel₁ hdel₂ h (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h' B x D y) = 0 := by
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.ι_mapBifunctorDesc (F := curriedTensor (ModuleCat.{w} k))
      (K₁ := complex V₁ hperm₁ hdel₁) (K₂ := complex V₂ hperm₂ hdel₂) (c := ComplexShape.down ℕ)
      (A := ModuleCat.of k (Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j)) _ i' j' h')) _).trans ?_
  rw [dif_neg hne]
  rfl

/-- An element of a degree of the tensor product with no component is zero. -/
theorem eq_zero_of_bidegree {n : ℕ} (z : (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n)
    (hz : ∀ i j (h : i + j = n), bidegree hperm₁ hperm₂ hdel₁ hdel₂ h z = 0) : z = 0 := by
  have key : LinearMap.id = ∑ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
      incl hperm₁ hperm₂ hdel₁ hdel₂ (Finset.mem_antidiagonal.1 p.2) ∘ₗ
        bidegree hperm₁ hperm₂ hdel₁ hdel₂ (Finset.mem_antidiagonal.1 p.2) := by
    refine tensor_ext hperm₁ hperm₂ hdel₁ hdel₂ fun {i j} h B x D y _ _ => ?_
    rw [LinearMap.id_apply, LinearMap.sum_apply,
      Finset.sum_eq_single ⟨(i, j), Finset.mem_antidiagonal.2 h⟩]
    · rw [LinearMap.comp_apply, bidegree_pairGen]
    · intro p _ hp
      rw [LinearMap.comp_apply, bidegree_pairGen_of_ne hperm₁ hperm₂ hdel₁ hdel₂ _ h (fun e => hp
        (Subtype.ext (Prod.ext e.symm
          (show p.1.2 = j by have := Finset.mem_antidiagonal.1 p.2; omega)))), map_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  refine (LinearMap.congr_fun key z).trans ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [LinearMap.comp_apply, hz, map_zero]

/-- An element of a tensor product of direct sums with no component is zero. -/
theorem eq_zero_of_component {ι κ : Type} {M : ι → Type w} {N : κ → Type w}
    [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] [∀ b, AddCommGroup (N b)]
    [∀ b, Module k (N b)] (y : (⨁ a, M a) ⊗[k] (⨁ b, N b))
    (hy : ∀ a b,
      TensorProduct.map (DirectSum.component k ι M a) (DirectSum.component k κ N b) y = 0) :
    y = 0 := by
  refine (TensorProduct.directSum k k M N).injective ?_
  rw [map_zero]
  refine DirectSum.ext_component k fun p => ?_
  rw [map_zero]
  refine Eq.trans ?_ (hy p.1 p.2)
  suffices h : DirectSum.component k (ι × κ) (fun p => M p.1 ⊗[k] N p.2) p ∘ₗ
      (TensorProduct.directSum k k M N).toLinearMap =
        TensorProduct.map (DirectSum.component k ι M p.1) (DirectSum.component k κ N p.2) from
    LinearMap.congr_fun h y
  refine TensorProduct.ext (DirectSum.linearMap_ext k fun a => LinearMap.ext fun x =>
    DirectSum.linearMap_ext k fun b => LinearMap.ext fun z => ?_)
  simp only [LinearMap.comp_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, TensorProduct.directSum_lof_tmul_lof, TensorProduct.map_tmul]
  obtain ⟨c, d⟩ := p
  by_cases ha : a = c
  · subst ha
    by_cases hb : b = d
    · subst hb
      simp [DirectSum.component.lof_self]
    · simp [DirectSum.component.of, hb]
  · simp [DirectSum.component.of, ha]

/-- The component of a single labelled tuple at its own index. -/
theorem component_single {β : Type} {L : Type w} [AddCommGroup L] [Module k L]
    (V : ∀ m, (Fin m → β) → Submodule k L) {m : ℕ} {B C : Fin m → β} (h : B = C) {x : L}
    (hx : x ∈ V m B) :
    ((DirectSum.component k _ (fun B => ↥(V m B)) C) (single V B ⟨x, hx⟩) : L) = x := by
  subst h
  rw [single, DirectSum.component.lof_self]

variable (f : β₁ → β₃) (g : β₂ → β₃) (Φ : L₁ →ₗ[k] L₂ →ₗ[k] L₃)

/-- The images of two tuples determine the sets of their entries, if the entries stay apart. -/
theorem range_eq_of_range_appendTuple_eq {G₁ : Set β₁} {G₂ : Set β₂} (hf : InjOn f G₁)
    (hg : InjOn g G₂) (hfg : ∀ a ∈ G₁, ∀ b ∈ G₂, f a ≠ g b) {i j i' j' n : ℕ} (h : i + j = n)
    (h' : i' + j' = n) {B : Fin i → β₁} {D : Fin j → β₂} {B' : Fin i' → β₁} {D' : Fin j' → β₂}
    (hB : range B ⊆ G₁) (hD : range D ⊆ G₂) (hB' : range B' ⊆ G₁) (hD' : range D' ⊆ G₂)
    (he : range (appendTuple f g h B D) = range (appendTuple f g h' B' D')) :
    range B = range B' ∧ range D = range D' := by
  have hr : ∀ {i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (D : Fin j → β₂),
      range (appendTuple f g h B D) = f '' range B ∪ g '' range D := fun {i j} h B D => by
    rw [appendTuple, ← range_comp, ← range_comp,
      show (Fin.cast h.symm : Fin n → Fin (i + j)) = finCongr h.symm from rfl, EquivLike.range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun l => ?_) (union_subset ?_ ?_)
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) l <;> simp
    · exact range_subset_iff.2 fun a => ⟨Fin.castAdd j a, Fin.append_left _ _ a⟩
    · exact range_subset_iff.2 fun b => ⟨Fin.natAdd i b, Fin.append_right _ _ b⟩
  rw [hr h B D, hr h' B' D'] at he
  have hl : ∀ {s s' : Set β₁} {t t' : Set β₂}, s ⊆ G₁ → s' ⊆ G₁ → t' ⊆ G₂ →
      f '' s ∪ g '' t = f '' s' ∪ g '' t' → s ⊆ s' := fun hs hs' ht' he a ha => by
    rcases he.subset (Or.inl (mem_image_of_mem f ha)) with ⟨a', ha', e⟩ | ⟨b, hb, e⟩
    · exact hf (hs' ha') (hs ha) e ▸ ha'
    · exact absurd e.symm (hfg a (hs ha) b (ht' hb))
  have hr' : ∀ {s s' : Set β₁} {t t' : Set β₂}, s' ⊆ G₁ → t ⊆ G₂ → t' ⊆ G₂ →
      f '' s ∪ g '' t = f '' s' ∪ g '' t' → t ⊆ t' := fun hs' ht ht' he b hb => by
    rcases he.subset (Or.inr (mem_image_of_mem g hb)) with ⟨a, ha, e⟩ | ⟨b', hb', e⟩
    · exact absurd e (hfg a (hs' ha) b (ht hb))
    · exact hg (ht' hb') (ht hb) e ▸ hb'
  exact ⟨(hl hB hB' hD' he).antisymm (hl hB' hB hD he.symm),
    (hr' hB' hD hD' he).antisymm (hr' hB hD' hD he.symm)⟩

/-- The images of two tuples without repeats have no repeats, if the entries stay apart. -/
theorem injective_appendTuple {G₁ : Set β₁} {G₂ : Set β₂} (hf : InjOn f G₁)
    (hg : InjOn g G₂) (hfg : ∀ a ∈ G₁, ∀ b ∈ G₂, f a ≠ g b) {i j n : ℕ} (h : i + j = n)
    {B : Fin i → β₁} {D : Fin j → β₂} (hB : Injective B) (hD : Injective D)
    (hB' : range B ⊆ G₁) (hD' : range D ⊆ G₂) : Injective (appendTuple f g h B D) :=
  (Fin.append_injective_iff.2 ⟨fun a b e => hB (hf (hB' ⟨a, rfl⟩) (hB' ⟨b, rfl⟩) e),
    fun a b e => hD (hg (hD' ⟨a, rfl⟩) (hD' ⟨b, rfl⟩) e),
    fun a b => hfg _ (hB' ⟨a, rfl⟩) _ (hD' ⟨b, rfl⟩)⟩).comp (finCongr h.symm).injective

theorem eq_of_range_eq {α : Type*} {i j : ℕ} {B : Fin i → α} {C : Fin j → α} (hB : Injective B)
    (hC : Injective C) (h : range B = range C) : i = j := by
  have := congrArg Set.ncard h
  simpa [Set.ncard_range_of_injective, hB, hC] using this

/-- A product on generators is injective in every degree: the labelled tuples have no repeats,
their entries stay apart, and the product of labels is injective on each pair of tuples. -/
theorem injective_of_gen {n : ℕ}
    (F : (complex V₁ hperm₁ hdel₁ ⊗ complex V₂ hperm₂ hdel₂).X n →ₗ[k] Chains V₃ hperm₃ n)
    (hΦ : ∀ {i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (D : Fin j → β₂) (x : L₁) (z : L₂),
      x ∈ V₁ i B → z ∈ V₂ j D → Φ x z ∈ V₃ n (appendTuple f g h B D))
    (hF : ∀ {i j : ℕ} (h : i + j = n) (B : Fin i → β₁) (D : Fin j → β₂) (x : L₁) (z : L₂),
      x ∈ V₁ i B → z ∈ V₂ j D →
        F ((HomologicalComplex.ιTensorObj (complex V₁ hperm₁ hdel₁) (complex V₂ hperm₂ hdel₂)
          i j n h).hom (gen V₁ hperm₁ B x ⊗ₜ gen V₂ hperm₂ D z)) =
          gen V₃ hperm₃ (appendTuple f g h B D) (Φ x z))
    {G₁ : Set β₁} {G₂ : Set β₂} (hf : InjOn f G₁) (hg : InjOn g G₂)
    (hfg : ∀ a ∈ G₁, ∀ b ∈ G₂, f a ≠ g b)
    (h₁ : ∀ {i} (B : Fin i → β₁), V₁ i B ≠ ⊥ → Injective B ∧ range B ⊆ G₁)
    (h₂ : ∀ {j} (D : Fin j → β₂), V₂ j D ≠ ⊥ → Injective D ∧ range D ⊆ G₂)
    (hinj : ∀ {i j} (B : Fin i → β₁) (D : Fin j → β₂),
      Injective (TensorProduct.lift (Φ.compl₁₂ (V₁ i B).subtype (V₂ j D).subtype))) :
    Injective F := by
  refine (injective_iff_map_eq_zero F).2 fun z hz =>
    eq_zero_of_bidegree hperm₁ hperm₂ hdel₁ hdel₂ z fun i j h => ?_
  have hs : (TensorProduct.map (straighten V₁ hperm₁ i) (straighten V₂ hperm₂ j))
      (bidegree hperm₁ hperm₂ hdel₁ hdel₂ h z) = 0 := by
    refine eq_zero_of_component _ fun r s => ?_
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    let P : Chains V₁ hperm₁ i ⊗[k] Chains V₂ hperm₂ j →ₗ[k] ↥(V₁ i r) ⊗[k] ↥(V₂ j s) :=
      TensorProduct.map
        (DirectSum.component k _ (fun B => ↥(V₁ i B)) r ∘ₗ straighten V₁ hperm₁ i)
        (DirectSum.component k _ (fun D => ↥(V₂ j D)) s ∘ₗ straighten V₂ hperm₂ j)
    show P (bidegree hperm₁ hperm₂ hdel₁ hdel₂ h z) = 0
    by_cases hr : rep r = r ∧ V₁ i r ≠ ⊥
    swap
    · suffices DirectSum.component k _ (fun B => ↥(V₁ i B)) r ∘ₗ straighten V₁ hperm₁ i = 0 by
        simp only [P, this, TensorProduct.map_zero_left, LinearMap.zero_apply]
      refine chains_ext hperm₁ fun B x hx => ?_
      rcases not_and_or.1 hr with hr | hr
      · by_cases hx0 : x = 0
        · subst hx0
          rw [show gen V₁ hperm₁ B (0 : L₁) = _ from gen_eq V₁ hperm₁ B 0]
          simp [single]
        · exact component_straighten_of_ne V₁ hperm₁
            (h₁ B fun e => hx0 ((Submodule.eq_bot_iff _).1 e x hx)).1 hx
            fun e => hr (by rw [← e, rep_rep])
      · exact Subtype.ext ((Submodule.eq_bot_iff _).1 (not_ne_iff.1 hr) _ (Subtype.prop _))
    by_cases hs : rep s = s ∧ V₂ j s ≠ ⊥
    swap
    · suffices DirectSum.component k _ (fun D => ↥(V₂ j D)) s ∘ₗ straighten V₂ hperm₂ j = 0 by
        simp only [P, this, TensorProduct.map_zero_right, LinearMap.zero_apply]
      refine chains_ext hperm₂ fun D x hx => ?_
      rcases not_and_or.1 hs with hs | hs
      · by_cases hx0 : x = 0
        · subst hx0
          rw [show gen V₂ hperm₂ D (0 : L₂) = _ from gen_eq V₂ hperm₂ D 0]
          simp [single]
        · exact component_straighten_of_ne V₂ hperm₂
            (h₂ D fun e => hx0 ((Submodule.eq_bot_iff _).1 e x hx)).1 hx
            fun e => hs (by rw [← e, rep_rep])
      · exact Subtype.ext ((Submodule.eq_bot_iff _).1 (not_ne_iff.1 hs) _ (Subtype.prop _))
    obtain ⟨hrinj, hrG⟩ := h₁ r hr.2
    obtain ⟨hsinj, hsG⟩ := h₂ s hs.2
    let C := appendTuple f g h r s
    have hC : Injective C := injective_appendTuple f g hf hg hfg h hrinj hsinj hrG hsG
    let ε : ℤ := (Equiv.Perm.sign (order C) : ℤ)
    have key : (TensorProduct.lift (Φ.compl₁₂ (V₁ i r).subtype (V₂ j s).subtype) ∘ₗ P) ∘ₗ
        bidegree hperm₁ hperm₂ hdel₁ hdel₂ h =
        ε • ((V₃ n (rep C)).subtype ∘ₗ DirectSum.component k _ (fun B => ↥(V₃ n B)) (rep C) ∘ₗ
          straighten V₃ hperm₃ n ∘ₗ F) := by
      refine tensor_ext hperm₁ hperm₂ hdel₁ hdel₂ fun {i' j'} h' B x D y hx hy => ?_
      show TensorProduct.lift _ (P (bidegree hperm₁ hperm₂ hdel₁ hdel₂ h
          (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h' B x D y))) =
        ε • ((DirectSum.component k _ (fun B => ↥(V₃ n B)) (rep C) (straighten V₃ hperm₃ n
          (F (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h' B x D y)))).1)
      rw [show F (pairGen hperm₁ hperm₂ hdel₁ hdel₂ h' B x D y) = _ from hF h' B D x y hx hy]
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, LinearMap.zero_apply, gen_zero, show pairGen hperm₁ hperm₂ hdel₁ hdel₂ h'
          B 0 D y = 0 by rw [pairGen, gen_zero, TensorProduct.zero_tmul, map_zero]]
        simp
      by_cases hy0 : y = 0
      · rw [hy0, map_zero, gen_zero, show pairGen hperm₁ hperm₂ hdel₁ hdel₂ h' B x D 0 = 0 by
          rw [pairGen, gen_zero, TensorProduct.tmul_zero, map_zero]]
        simp
      obtain ⟨hB, hBG⟩ := h₁ B fun e => hx0 ((Submodule.eq_bot_iff _).1 e x hx)
      obtain ⟨hD, hDG⟩ := h₂ D fun e => hy0 ((Submodule.eq_bot_iff _).1 e y hy)
      by_cases he : range (appendTuple f g h' B D) = range C
      · obtain ⟨eB, eD⟩ := range_eq_of_range_appendTuple_eq f g hf hg hfg h' h hBG hDG hrG hsG he
        obtain rfl := eq_of_range_eq hB hrinj eB
        obtain rfl := eq_of_range_eq hD hsinj eD
        obtain ⟨σ, rfl⟩ := exists_perm hB eB
        obtain ⟨τ, rfl⟩ := exists_perm hD eD
        rw [hperm₁] at hx
        rw [hperm₂] at hy
        rw [bidegree_pairGen, gen_comp_perm,
          gen_comp_perm, appendTuple_comp_left, appendTuple_comp_right, gen_comp_perm,
          gen_comp_perm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
          Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr]
        simp only [map_one, mul_one, one_mul]
        simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_zsmul,
          Submodule.coe_smul_of_tower]
        simp only [P, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.comp_apply, Submodule.subtype_apply, map_zsmul, LinearMap.smul_apply]
        rw [straighten_gen V₁ hperm₁ hrinj hx, straighten_gen V₂ hperm₂ hsinj hy,
          straighten_gen V₃ hperm₃ hC (hΦ h r s x y hx hy),
          order_eq hrinj (σ := 1) hr.1, order_eq hsinj (σ := 1) hs.1]
        simp only [map_one, Units.val_one, one_smul, map_zsmul, Submodule.coe_smul_of_tower]
        rw [component_single V₁ hr.1, component_single V₂ hs.1, component_single V₃ rfl]
        simp only [smul_smul]
        congr 1
        simp only [ε]
        have key : ∀ a b c : ℤ, c * c = 1 → b * a = c * (a * (b * c)) := fun a b c hc => by
          rw [show c * (a * (b * c)) = c * c * (b * a) by ring, hc, one_mul]
        exact key _ _ _ (by rw [← Units.val_mul, Int.units_mul_self, Units.val_one])
      · rw [component_straighten_of_ne V₃ hperm₃
          (injective_appendTuple f g hf hg hfg h' hB hD hBG hDG) (hΦ h' B D x y hx hy)
          fun e => he (by rw [← range_rep (appendTuple f g h' B D), e, range_rep]),
          ZeroMemClass.coe_zero, smul_zero]
        by_cases e : i' = i
        · obtain rfl := e
          obtain rfl : j' = j := by omega
          simp only [bidegree_pairGen, P, TensorProduct.map_tmul]
          by_cases eB : rep B = r
          · have hD' : rep D ≠ s := fun eD => he (by
              have eB' : range B = range r := by rw [← eB, range_rep]
              have eD' : range D = range s := by rw [← eD, range_rep]
              obtain ⟨σ, rfl⟩ := exists_perm hB eB'
              obtain ⟨τ, rfl⟩ := exists_perm hD eD'
              rw [appendTuple_comp_left, appendTuple_comp_right, EquivLike.range_comp,
                EquivLike.range_comp])
            simp [component_straighten_of_ne V₂ hperm₂ hD hy hD']
          · simp [component_straighten_of_ne V₁ hperm₁ hB hx eB]
        · simp [bidegree_pairGen_of_ne hperm₁ hperm₂ hdel₁ hdel₂ h h' e]
    refine hinj r s ((LinearMap.congr_fun key z).trans ?_)
    simp [hz]
  refine Eq.trans ?_ ((congrArg (TensorProduct.map (orderRelations V₁ hperm₁ i).mkQ
    (orderRelations V₂ hperm₂ j).mkQ) hs).trans (map_zero _))
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp,
    mkQ_comp_straighten V₁ hperm₁ i fun B hB => by_contra fun e => hB (h₁ B e).1,
    mkQ_comp_straighten V₂ hperm₂ j fun D hD => by_contra fun e => hD (h₂ D e).1,
    TensorProduct.map_id, LinearMap.id_apply]

end QuantisationTheory.BlobPair

end
