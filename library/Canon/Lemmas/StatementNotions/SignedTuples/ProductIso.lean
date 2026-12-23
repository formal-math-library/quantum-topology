import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries
import Canon.Lemmas.FurtherProofs.BlobGluing.SignedSets
import Canon.Lemmas.StatementNotions.SignedTuples.Maps

/-!
# The complex of signed tuples of a disjoint union

If the set of entries is a disjoint union and the labels over `S ∪ T` are the tensor products of
labels over `S` and over `T`, then the complex of signed tuples is a tensor product.

## Main results

* `PLBlob.SignedTuples.isIso_product`
-/

open Function CategoryTheory MonoidalCategory Opposite FieldTheoryResults.BlobAction
open FurtherProofs.BlobAction (entries_reorder)
open FurtherProofs.BlobGluing (listing entries_listing)

universe u v

noncomputable section

namespace PLBlob.SignedTuples

/-- Two tuples with the same entries differ by a permutation. -/
theorem exists_reorder {β : Type*} {m : ℕ} {B B' : Fin m ↪ β} (h : entries B = entries B') :
    ∃ σ, reorder B σ = B' := by
  have hB (i) : ∃ j, B j = B' i := by
    simpa using h.ge (Finset.mem_map_of_mem B' (Finset.mem_univ i))
  choose f hf using hB
  refine ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun i j hij =>
    B'.injective ((hf i).symm.trans ((congrArg B hij).trans (hf j)))), DFunLike.ext _ _ hf⟩

variable {k : Type u} [CommRing k] {α β γ : Type} {V : (Finset α)ᵒᵖ ⥤ ModuleCat.{u} k}
  {W : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {Z : (Finset γ)ᵒᵖ ⥤ ModuleCat.{u} k} {e : α ⊕ β ↪ γ}
  {τ : ∀ (S : Finset α) (T : Finset β),
    V.obj (op S) →ₗ[k] W.obj (op T) →ₗ[k] Z.obj (op (join e S T))}
  (hτ : ∀ {S S' : Finset α} {T T' : Finset β} (h : S' ⊆ S) (h' : T' ⊆ T) x y,
    τ S' T' (res V h x) (res W h' y) = res Z (join_mono e h h') (τ S T x y))
  (he : Surjective e) (hτ' : ∀ S T, Bijective (TensorProduct.lift (τ S T)))

variable (e) in
/-- A tuple with the entries of `A` followed by those of `B`. -/
def joined {m : ℕ} (A : Finset α) (B : Finset β) (hm : A.card + B.card = m) : Fin m ↪ γ :=
  append e hm (listing ⟨A, rfl⟩) (listing ⟨B, rfl⟩)

theorem entries_joined {m : ℕ} (A : Finset α) (B : Finset β) (hm : A.card + B.card = m) :
    entries (joined e A B hm) = join e A B := by
  rw [joined, entries_append, entries_listing, entries_listing]

include he in
theorem exists_joined {m : ℕ} (D : Fin m ↪ γ) :
    ∃ A B hm σ, reorder (joined e A B hm) σ = D := by
  let E : γ ≃ α ⊕ β := (Equiv.ofBijective e ⟨e.injective, he⟩).symm
  let T := (entries D).map E.toEmbedding
  have hT : join e T.toLeft T.toRight = entries D := by
    rw [join, Finset.toLeft_disjSum_toRight, Finset.map_map]
    convert Finset.map_refl
    exact DFunLike.ext _ _ fun c => E.symm_apply_apply c
  have hm : T.toLeft.card + T.toRight.card = m := by
    rw [Finset.card_toLeft_add_card_toRight]
    simp [T]
  exact ⟨T.toLeft, T.toRight, hm, exists_reorder ((entries_joined ..).trans hT)⟩

/-- The inverse of the product, on labels over a joined tuple. -/
def splitLabels {m : ℕ} (A : Finset α) (B : Finset β) (hm : A.card + B.card = m) :
    Z.obj (op (join e A B)) →ₗ[k] (complex V ⊗ complex W).X m :=
  TensorProduct.lift ((pairing (𝟙 (complex V ⊗ complex W)) hm).compl₁₂
    (gen V (listing ⟨A, rfl⟩) (entries_listing _).subset)
    (gen W (listing ⟨B, rfl⟩) (entries_listing _).subset)) ∘ₗ
      (LinearEquiv.ofBijective _ (hτ' A B)).symm.toLinearMap

theorem splitLabels_apply {m : ℕ} (A : Finset α) (B : Finset β) (hm : A.card + B.card = m) (x y) :
    splitLabels hτ' A B hm (τ A B x y) = pairing (𝟙 (complex V ⊗ complex W)) hm
      (gen V (listing ⟨A, rfl⟩) (entries_listing _).subset x)
      (gen W (listing ⟨B, rfl⟩) (entries_listing _).subset y) := by
  have : (LinearEquiv.ofBijective _ (hτ' A B)).symm (τ A B x y) = x ⊗ₜ y :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [splitLabels, LinearMap.comp_apply]
  exact congrArg _ this

theorem join_eq {m : ℕ} {A : Finset α} {B : Finset β} {hm : A.card + B.card = m}
    {σ : Equiv.Perm (Fin m)} {D : Fin m ↪ γ} (h : reorder (joined e A B hm) σ = D) :
    join e A B = entries D := by
  rw [← h, entries_reorder, entries_joined]

include he in
/-- The inverse of the product. -/
theorem exists_split (m : ℕ) : ∃ g : Chains Z m →ₗ[k] (complex V ⊗ complex W).X m,
    ∀ A B hm {S : Finset γ} (h : entries (joined e A B hm) ⊆ S) (z : Z.obj (op S)),
      g (gen Z (joined e A B hm) h z) =
        splitLabels hτ' A B hm (res Z ((entries_joined ..).ge.trans h) z) := by
  choose A B hm σ hσ using exists_joined (m := m) he
  let f (D : Fin m ↪ γ) : Z.obj (op (entries D)) →ₗ[k] (complex V ⊗ complex W).X m :=
    (Equiv.Perm.sign (σ D) : ℤ) • splitLabels hτ' (A D) (B D) (hm D) ∘ₗ
      res Z (join_eq (hσ D)).le
  have hf {D : Fin m ↪ γ} {A' B' hm' σ'} (h : reorder (joined e A' B' hm') σ' = D) :
      f D = (Equiv.Perm.sign σ' : ℤ) • splitLabels hτ' A' B' hm' ∘ₗ res Z (join_eq h).le := by
    have key {A B hm σ} (h' : reorder (joined e A B hm) σ = D) :
        (Equiv.Perm.sign σ : ℤ) • splitLabels hτ' A B hm ∘ₗ res Z (join_eq h').le =
          (Equiv.Perm.sign σ' : ℤ) • splitLabels hτ' A' B' hm' ∘ₗ res Z (join_eq h).le := by
      have hAB := Finset.map_injective e ((join_eq h').trans (join_eq h).symm)
      obtain ⟨rfl, rfl⟩ : A = A' ∧ B = B' := by
        rw [Finset.disjSum_eq_iff] at hAB
        simpa using hAB
      obtain rfl : σ = σ' := Equiv.ext fun i =>
        (joined e A B hm).injective (DFunLike.congr_fun (h'.trans h.symm) i)
      rfl
    exact key (hσ D)
  refine ⟨lift f fun D ρ z => ?_, fun A B hm S h z => ?_⟩
  · have h : reorder (joined e (A D) (B D) (hm D)) (σ D * ρ) = reorder D ρ := by
      conv_rhs => rw [← hσ D]
      rfl
    rw [hf h, hf (hσ D), LinearMap.smul_apply, LinearMap.comp_apply, res_res, map_mul,
      Units.val_mul, mul_comm, mul_smul]
    rfl
  · have h1 : reorder (joined e A B hm) 1 = joined e A B hm := rfl
    rw [lift_gen, hf h1, map_one, Units.val_one, one_smul, LinearMap.comp_apply, res_res]

/-- The chains are sums over the finite sets, each in one order. -/
theorem hom_ext_listing {β : Type} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {m : ℕ} {A : Type*}
    [AddCommGroup A] [Module k A] {f g : Chains V m →ₗ[k] A}
    (h : ∀ S (hS : S.card = m) v, f (gen V (listing ⟨S, hS⟩) (entries_listing _).subset v) =
      g (gen V (listing ⟨S, hS⟩) (entries_listing _).subset v)) : f = g := by
  refine hom_ext fun B x => ?_
  have hB : (entries B).card = m := by simp
  obtain ⟨σ, hσ⟩ := exists_reorder (entries_listing ⟨entries B, hB⟩)
  have h1 := gen_reorder V (listing ⟨entries B, hB⟩) σ (entries_listing _).subset x
  rw [gen_congr V hσ _ subset_rfl] at h1
  rw [h1, map_zsmul, map_zsmul, h]

theorem product_splitLabels {m : ℕ} {A : Finset α} {B : Finset β} (hm : A.card + B.card = m)
    (z : Z.obj (op (join e A B))) : ((product hτ).f m).hom (splitLabels hτ' A B hm z) =
      gen Z (joined e A B hm) (entries_joined ..).le z := by
  obtain ⟨t, rfl⟩ := (hτ' A B).2 z
  suffices h : ((product hτ).f m).hom ∘ₗ splitLabels hτ' A B hm ∘ₗ TensorProduct.lift (τ A B) =
      gen Z (joined e A B hm) (entries_joined ..).le ∘ₗ TensorProduct.lift (τ A B) from congr($h t)
  refine TensorProduct.ext' fun x y => ?_
  refine (congrArg _ (splitLabels_apply hτ' A B hm x y)).trans ?_
  exact pairing_product hτ hm (listing ⟨A, rfl⟩) (entries_listing _).subset x (listing ⟨B, rfl⟩)
    (entries_listing _).subset y

include he hτ' in
/-- **The complex of signed tuples of a disjoint union** is the tensor product. -/
theorem isIso_product : IsIso (product hτ) := by
  have (m : ℕ) : IsIso ((product hτ).f m) := by
    obtain ⟨g, hg⟩ := exists_split he hτ' m
    refine ⟨ModuleCat.ofHom g, ?_, ModuleCat.hom_ext (hom_ext fun D z => ?_)⟩
    · apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      suffices key : (pairing (product hτ) h).compr₂ g = pairing (𝟙 _) h from
        ModuleCat.hom_ext (TensorProduct.ext' fun x y => congr($key x y))
      refine hom_ext_listing fun A hA x => hom_ext_listing fun B hB y => ?_
      subst hA hB
      refine (congrArg g (pairing_product hτ h _ (entries_listing _).subset x _
        (entries_listing _).subset y)).trans ((hg A B h _ _).trans ?_)
      rw [res_refl]
      exact splitLabels_apply hτ' A B h x y
    · obtain ⟨A, B, hm, σ, rfl⟩ := exists_joined he D
      have hD := entries_reorder (joined e A B hm) σ
      obtain ⟨z, rfl⟩ : ∃ z', res Z hD.le z' = z := ⟨res Z hD.ge z, by rw [res_res, res_refl]⟩
      have h1 := gen_reorder Z (joined e A B hm) σ subset_rfl z
      rw [← gen_res Z _ subset_rfl hD.le] at h1
      rw [h1]
      refine (map_zsmul _ _ _).trans (congrArg ((Equiv.Perm.sign σ : ℤ) • ·) ?_)
      exact (congrArg ((product hτ).f m).hom (hg A B hm _ z)).trans
        ((product_splitLabels hτ hτ' hm _).trans (gen_res ..))
  exact HomologicalComplex.Hom.isIso_of_components _

end PLBlob.SignedTuples

end
