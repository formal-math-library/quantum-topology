/-
Maps and products of chain complexes of signed tuples.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing
import Canon.StatementNotions.SignedTuples
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Maps and products of chain complexes of signed tuples

An injective map of the entries with a natural map of the labels gives a chain map.  Two disjoint
sets of entries with a natural product of labels give a chain map out of the tensor product: the
entries of the first tuple are put before those of the second one.

## Main definitions

* `PLBlob.SignedTuples.map hτ`: the chain map.
* `PLBlob.SignedTuples.product hτ`: the chain map out of a tensor product.
-/

open Function CategoryTheory MonoidalCategory Opposite

universe u v w

noncomputable section

namespace PLBlob.SignedTuples

/-! ### Maps -/

section Map

variable {k : Type w} [CommRing k] {α β : Type v} {V : (Finset α)ᵒᵖ ⥤ ModuleCat.{u} k}
  {W : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k}

/-- An inclusion of finite sets is a composite of inclusions that forget one element. -/
theorem subset_induction {P : Finset α → Finset α → Prop} (hrefl : ∀ S, P S S)
    (hstep : ∀ {S T T' : Finset α} {a : α}, a ∉ T' → (∀ b, b ∈ T ↔ b = a ∨ b ∈ T') → T ⊆ S →
      P S T → P S T') {S T : Finset α} (h : T ⊆ S) : P S T := by
  classical
  suffices key : ∀ E T : Finset α, Disjoint E T → E ∪ T = S → P S T from
    key (S \ T) T Finset.sdiff_disjoint (Finset.sdiff_union_of_subset h)
  intro E
  induction E using Finset.induction_on with
  | empty =>
    rintro T - rfl
    rw [Finset.empty_union]
    exact hrefl T
  | insert a E ha ih =>
    intro T hT hS
    rw [Finset.disjoint_insert_left] at hT
    refine hstep hT.1 (fun b => Finset.mem_insert) ?_ (ih (insert a T) ?_ ?_)
    · rw [← hS]
      grind
    · rw [Finset.disjoint_insert_right]
      exact ⟨ha, hT.2⟩
    · rw [← hS]
      grind

/-- A family of maps is natural if it is compatible with forgetting one element. -/
theorem res_comm_of_forget {J : Finset α → Finset β} (hJ : ∀ {S T}, T ⊆ S → J T ⊆ J S)
    {τ : ∀ S, V.obj (op S) → W.obj (op (J S))}
    (h : ∀ {S T : Finset α} {a : α}, a ∉ T → (∀ b, b ∈ S ↔ b = a ∨ b ∈ T) → ∀ (hTS : T ⊆ S) x,
      τ T (res V hTS x) = res W (hJ hTS) (τ S x)) {S T : Finset α} (hTS : T ⊆ S) (x) :
    τ T (res V hTS x) = res W (hJ hTS) (τ S x) := by
  refine subset_induction (P := fun S T => ∀ (hTS : T ⊆ S) x,
    τ T (res V hTS x) = res W (hJ hTS) (τ S x)) (fun S _ x => ?_)
      (fun {S T T' a} ha hT hTS ih _ x => ?_) hTS hTS x
  · rw [res_refl, res_refl]
  · have hT' : T' ⊆ T := fun b hb => (hT b).2 (.inr hb)
    rw [← res_res V hTS hT', ← res_res W (hJ hTS) (hJ hT'), ← ih hTS, h ha hT]

variable {φ : α ↪ β} {τ : ∀ S : Finset α, V.obj (op S) →ₗ[k] W.obj (op (S.map φ))}
  (hτ : ∀ {S T : Finset α} (h : T ⊆ S) x,
    τ T (res V h x) = res W (Finset.map_subset_map.2 h) (τ S x))

theorem entries_trans_subset {m : ℕ} {B : Fin m ↪ α} {S : Finset α} (h : entries B ⊆ S) :
    entries (B.trans φ) ⊆ S.map φ := by
  rw [entries, ← Finset.map_map]
  exact Finset.map_subset_map.2 h

include hτ

/-- The map of the chains. -/
def mapChains (m : ℕ) : Chains V m →ₗ[k] Chains W m :=
  lift (fun B => gen W (B.trans φ) (entries_trans_subset subset_rfl) ∘ₗ τ (entries B))
    fun B σ x => by
  rw [LinearMap.comp_apply, hτ, gen_res]
  exact gen_reorder W (B.trans φ) σ _ _

theorem mapChains_gen {m : ℕ} (B : Fin m ↪ α) {S : Finset α} (h : entries B ⊆ S)
    (x : V.obj (op S)) : mapChains hτ m (gen V B h x) =
      gen W (B.trans φ) (entries_trans_subset h) (τ S x) := by
  rw [mapChains, lift_gen, LinearMap.comp_apply, hτ, gen_res]

theorem boundary_comp_mapChains (m : ℕ) :
    boundary W m ∘ₗ mapChains hτ (m + 1) = mapChains hτ m ∘ₗ boundary V m := by
  refine hom_ext fun B x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapChains_gen, boundary_gen, boundary_gen,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mapChains_gen]
  rfl

/-- The chain map given by an injective map of the entries and a natural map of the labels. -/
def map : complex V ⟶ complex W :=
  ChainComplex.ofHom (fun m => ModuleCat.ofHom (mapChains hτ m)) fun m => by
    rw [complex_d, complex_d]
    exact ModuleCat.hom_ext (boundary_comp_mapChains hτ m)

theorem map_gen {m : ℕ} (B : Fin m ↪ α) {S : Finset α} (h : entries B ⊆ S)
    (x : V.obj (op S)) : ((map hτ).f m).hom (gen V B h x) =
      gen W (B.trans φ) (entries_trans_subset h) (τ S x) :=
  mapChains_gen hτ B h x

end Map

/-! ### Products -/

section Product

variable {k : Type u} [CommRing k] {α β γ : Type} {V : (Finset α)ᵒᵖ ⥤ ModuleCat.{u} k}
  {W : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {Z : (Finset γ)ᵒᵖ ⥤ ModuleCat.{u} k}

/-- The places of two tuples, one after the other. -/
abbrev places {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

variable (e : α ⊕ β ↪ γ)

/-- The union of two disjoint finite sets. -/
abbrev join (S : Finset α) (T : Finset β) : Finset γ := (S.disjSum T).map e

theorem join_mono {S S' : Finset α} {T T' : Finset β} (h : S' ⊆ S) (h' : T' ⊆ T) :
    join e S' T' ⊆ join e S T :=
  Finset.map_subset_map.2 (Finset.disjSum_mono h h')

/-- The entries of the tuple `B` before those of `B'`. -/
def append {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) (B' : Fin q ↪ β) : Fin n ↪ γ :=
  (places h).symm.toEmbedding.trans ((B.sumMap B').trans e)

theorem append_places {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) (B' : Fin q ↪ β)
    (i : Fin p ⊕ Fin q) : append e h B B' (places h i) = e (Sum.map B B' i) := by
  rw [append, Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rfl

theorem entries_append {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) (B' : Fin q ↪ β) :
    entries (append e h B B') = join e (entries B) (entries B') := by
  have : entries (append e h B B') = (Finset.univ.map (B.sumMap B')).map e := by
    rw [Finset.map_map, entries, append, ← Finset.map_map, Finset.map_univ_equiv]
  rw [this, join, ← Finset.univ_disjSum_univ]
  congr 1
  ext (i | i) <;> simp

theorem entries_append_subset {p q n : ℕ} (h : p + q = n) {B : Fin p ↪ α} {B' : Fin q ↪ β}
    {S : Finset α} {T : Finset β} (hB : entries B ⊆ S) (hB' : entries B' ⊆ T) :
    entries (append e h B B') ⊆ join e S T :=
  (entries_append e h B B').le.trans (join_mono e hB hB')

/-- Reordering both tuples multiplies by the product of the signs. -/
theorem gen_append_reorder {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) (B' : Fin q ↪ β)
    (σ : Equiv.Perm (Fin p)) (σ' : Equiv.Perm (Fin q)) {S : Finset γ} (hS) (hS')
    (z : Z.obj (op S)) :
    gen Z (append e h (reorder B σ) (reorder B' σ')) hS z =
      ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : ℤ) • gen Z (append e h B B') hS' z := by
  rw [← Equiv.Perm.sign_sumCongr, ← Equiv.Perm.sign_permCongr (places h)]
  refine (gen_congr Z (DFunLike.ext _ _ fun i => ?_) _ _ z).trans (gen_reorder Z _ _ hS' z)
  obtain ⟨i, rfl⟩ := (places h).surjective i
  rw [append_places, Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, append_places]
  rcases i with i | i <;> rfl

theorem forget_append_inl {p q m : ℕ} (h : p + 1 + q = m + 1) (h' : p + q = m) (B : Fin (p + 1) ↪ α)
    (B' : Fin q ↪ β) (a : Fin (p + 1)) :
    forget (append e h B B') (places h (.inl a)) = append e h' (forget B a) B' := by
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨i, rfl⟩ := (places h').surjective i
  rw [append_places, Embedding.trans_apply, Fin.succAboveEmb_apply]
  have : (places h (.inl a)).succAbove (places h' i) = places h (i.map a.succAbove id) := by
    ext
    rcases i with i | i
    · simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
    · simp [Fin.succAbove, Fin.lt_def]
      grind
  rw [this, append_places]
  rcases i with i | i <;> rfl

theorem forget_append_inr {p q m : ℕ} (h : p + (q + 1) = m + 1) (h' : p + q = m) (B : Fin p ↪ α)
    (B' : Fin (q + 1) ↪ β) (b : Fin (q + 1)) :
    forget (append e h B B') (places h (.inr b)) = append e h' B (forget B' b) := by
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨i, rfl⟩ := (places h').surjective i
  rw [append_places, Embedding.trans_apply, Fin.succAboveEmb_apply]
  have : (places h (.inr b)).succAbove (places h' i) = places h (i.map id b.succAbove) := by
    ext
    rcases i with i | i <;> simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val] <;> grind
  rw [this, append_places]
  rcases i with i | i <;> rfl

/-- The boundary of one tuple put after another one. -/
theorem boundary_gen_append {p q m : ℕ} (h : p + q = m + 1) (B : Fin p ↪ α) (B' : Fin q ↪ β)
    {S : Finset γ} (hS : entries (append e h B B') ⊆ S) (z : Z.obj (op S)) :
    boundary Z m (gen Z (append e h B B') hS z) =
      (∑ a : Fin p, (-1 : k) ^ (a : ℕ) • gen Z (forget (append e h B B') (places h (.inl a)))
        ((entries_subset _ _).trans hS) z) +
      (-1 : k) ^ p • ∑ b : Fin q, (-1 : k) ^ (b : ℕ) •
        gen Z (forget (append e h B B') (places h (.inr b))) ((entries_subset _ _).trans hS) z := by
  rw [boundary_gen, ← (places h).sum_comp, Fintype.sum_sum_type, Finset.smul_sum]
  simp only [smul_smul, ← pow_add]
  simp

variable (V) in
/-- The boundary in every degree. -/
def delta : ∀ p : ℕ, Chains V p →ₗ[k] Chains V (p - 1)
  | 0 => 0
  | p + 1 => boundary V p

theorem complex_d_sub_one (p : ℕ) : (complex V).d p (p - 1) = ModuleCat.ofHom (delta V p) := by
  rcases p with _ | p
  · exact (complex V).shape 0 0 (by simp)
  · exact complex_d V p

variable {e}
  {τ : ∀ (S : Finset α) (T : Finset β),
    V.obj (op S) →ₗ[k] W.obj (op T) →ₗ[k] Z.obj (op (join e S T))}
  (hτ : ∀ {S S' : Finset α} {T T' : Finset β} (h : S' ⊆ S) (h' : T' ⊆ T) x y,
    τ S' T' (res V h x) (res W h' y) = res Z (join_mono e h h') (τ S T x y))
include hτ

/-- The product of a tuple and a chain. -/
def productSingle {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) :
    V.obj (op (entries B)) →ₗ[k] Chains W q →ₗ[k] Chains Z n :=
  (lift (fun B' => ((τ (entries B) (entries B')).compr₂
    (gen Z (append e h B B') (entries_append_subset e h subset_rfl subset_rfl))).flip)
      fun B' σ' y => LinearMap.ext fun x => by
        have := hτ subset_rfl (entries_subset σ'.toEmbedding B') x y
        rw [res_refl] at this
        simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.smul_apply]
        rw [this, gen_res]
        refine (gen_append_reorder e h B B' 1 σ' _
          (entries_append_subset e h subset_rfl subset_rfl) _).trans ?_
        rw [map_one, one_mul]).flip

theorem productSingle_gen {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) (x : V.obj (op (entries B)))
    (B' : Fin q ↪ β) {T : Finset β} (hB' : entries B' ⊆ T) (y : W.obj (op T)) :
    productSingle hτ h B x (gen W B' hB' y) =
      gen Z (append e h B B') (entries_append_subset e h subset_rfl hB') (τ (entries B) T x y) := by
  have := hτ subset_rfl hB' x y
  rw [res_refl] at this
  rw [productSingle, LinearMap.flip_apply, lift_gen, LinearMap.flip_apply, LinearMap.compr₂_apply,
    this, gen_res]

/-- The product of two chains: the entries of the first tuple are put before those of the second
one. -/
def productChains {p q n : ℕ} (h : p + q = n) : Chains V p →ₗ[k] Chains W q →ₗ[k] Chains Z n :=
  lift (productSingle hτ h) fun B σ x => hom_ext fun B' y => by
    have := hτ (entries_subset σ.toEmbedding B) subset_rfl x y
    rw [res_refl] at this
    rw [productSingle_gen, LinearMap.smul_apply, productSingle_gen, this, gen_res]
    refine (gen_append_reorder e h B B' σ 1 _
      (entries_append_subset e h subset_rfl subset_rfl) _).trans ?_
    rw [map_one, mul_one]

theorem productChains_gen {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) {S : Finset α}
    (hB : entries B ⊆ S) (x : V.obj (op S)) (B' : Fin q ↪ β) {T : Finset β} (hB' : entries B' ⊆ T)
    (y : W.obj (op T)) : productChains hτ h (gen V B hB x) (gen W B' hB' y) =
      gen Z (append e h B B') (entries_append_subset e h hB hB') (τ S T x y) := by
  have := hτ hB subset_rfl x y
  rw [res_refl] at this
  rw [productChains, lift_gen, productSingle_gen, this, gen_res]

/-- The Leibniz rule. -/
theorem boundary_productChains {p q m : ℕ} (h : p + q = m + 1) :
    (productChains hτ h).compr₂ (boundary Z m) =
      (if hp : p - 1 + q = m then productChains hτ hp ∘ₗ delta V p else 0) +
        (-1 : k) ^ p •
          (if hq : p + (q - 1) = m then (productChains hτ hq).compl₂ (delta W q) else 0) := by
  refine hom_ext fun B x => hom_ext fun B' y => ?_
  rw [LinearMap.compr₂_apply, productChains_gen, boundary_gen_append, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  · rcases p with _ | p
    · rw [dif_neg (by omega)]
      simp
    · rw [dif_pos (show p + 1 - 1 + q = m by omega)]
      refine Eq.trans ?_ congr(productChains hτ (by omega : p + q = m)
        $(boundary_gen V B subset_rfl x) (gen W B' subset_rfl y)).symm
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, LinearMap.smul_apply, productChains_gen]
      exact congrArg _ (gen_congr Z (forget_append_inl e h _ B B' a) _ _ _)
  · congr 1
    rcases q with _ | q
    · rw [dif_neg (by omega)]
      simp
    · rw [dif_pos (show p + (q + 1 - 1) = m by omega)]
      refine Eq.trans ?_ congr(productChains hτ (by omega : p + q = m) (gen V B subset_rfl x)
        $(boundary_gen W B' subset_rfl y)).symm
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, productChains_gen]
      exact congrArg _ (gen_congr Z (forget_append_inr e h _ B B' b) _ _ _)

/-- The Leibniz rule, on elements. -/
theorem boundary_productChains_apply {p q m : ℕ} (h : p + q = m + 1) (c : Chains V p)
    (c' : Chains W q) : boundary Z m (productChains hτ h c c') =
      (if hp : p - 1 + q = m then productChains hτ hp (delta V p c) c' else 0) +
        (-1 : k) ^ p •
          (if hq : p + (q - 1) = m then productChains hτ hq c (delta W q c') else 0) := by
  refine congr($(boundary_productChains hτ h) c c').trans ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- The chain map out of the tensor product given by a natural product of labels. -/
def product : complex V ⊗ complex W ⟶ complex Z :=
  FieldTheoryResults.BlobAction.pairingHom (fun h => productChains hτ h) fun {p q n m} h hm x y => by
    subst hm
    rw [complex_d_sub_one, complex_d_sub_one]
    exact congr(ModuleCat.Hom.hom $(complex_d Z m) (productChains hτ h x y)).trans
      (boundary_productChains_apply hτ h x y)

theorem pairing_product {p q n : ℕ} (h : p + q = n) (B : Fin p ↪ α) {S : Finset α}
    (hB : entries B ⊆ S) (x : V.obj (op S)) (B' : Fin q ↪ β) {T : Finset β} (hB' : entries B' ⊆ T)
    (y : W.obj (op T)) :
    FieldTheoryResults.BlobAction.pairing (product hτ) h (gen V B hB x) (gen W B' hB' y) =
      gen Z (append e h B B') (entries_append_subset e h hB hB') (τ S T x y) :=
  (FieldTheoryResults.BlobAction.pairing_pairingHom _ _ h _ _).trans (productChains_gen hτ h B hB x B' hB' y)

end Product

end PLBlob.SignedTuples
