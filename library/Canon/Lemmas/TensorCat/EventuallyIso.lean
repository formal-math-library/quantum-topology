import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Subobject.ArtinianObject

/-!
# Sequences of vector spaces whose maps are eventually isomorphisms

Let `k` be a field. A sequence `V₀ ⟶ V₁ ⟶ V₂ ⟶ ⋯` of finite-dimensional vector spaces is a
functor `ℕ ⥤ FGModuleCat k`, and a morphism of sequences is a commuting ladder. The sequences
whose maps are isomorphisms from some index on (they are the finitely generated graded modules
over the polynomial ring in one variable, with the maps of degree zero) form a full
subcategory which is abelian and has finite-dimensional morphism spaces, but in which the
constant sequence `k ⟶ k ⟶ ⋯` has infinite length. Everything is stated over Mathlib alone.

* `TensorCat.Sequences.eventuallyIso`: the property of sequences.
* It passes to subsequences, quotients and products of two sequences; so the full
  subcategory is abelian (`eventuallyIso_abelian`).
* `eventuallyIso_finite_hom`: the morphism spaces are finite dimensional.
* `tail k n`: the sequence `0 ⟶ ⋯ ⟶ 0 ⟶ k ⟶ k ⟶ ⋯` with `k` from the index `n` on; these
  are a strictly decreasing chain of subobjects of the constant sequence `tail k 0`, which
  therefore is not an Artinian object (`not_isArtinianObject_tail`).
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace TensorCat.Sequences

/-- A sequence of natural numbers that is bounded and non-decreasing from some index on is
constant from some index on. -/
theorem exists_forall_succ_eq_of_le_succ (d : ℕ → ℕ) (N B : ℕ)
    (hmono : ∀ n, N ≤ n → d n ≤ d (n + 1)) (hB : ∀ n, N ≤ n → d n ≤ B) :
    ∃ M, N ≤ M ∧ ∀ n, M ≤ n → d (n + 1) = d n := by
  suffices h : ∀ c N, B - d N ≤ c → (∀ n, N ≤ n → d n ≤ d (n + 1)) → (∀ n, N ≤ n → d n ≤ B) →
      ∃ M, N ≤ M ∧ ∀ n, M ≤ n → d (n + 1) = d n from h _ N le_rfl hmono hB
  intro c
  induction c with
  | zero =>
    intro N hc hmono hB
    refine ⟨N, le_rfl, fun n hn => ?_⟩
    have h1 : d N ≤ d n := Nat.le_induction le_rfl (fun m hm ih => ih.trans (hmono m hm)) n hn
    have h2 := hB (n + 1) (by omega)
    have h3 := hmono n hn
    have h4 := hB N le_rfl
    omega
  | succ c ih =>
    intro N hc hmono hB
    by_cases hconst : ∃ n, N ≤ n ∧ d (n + 1) ≠ d n
    · obtain ⟨n, hn, hne⟩ := hconst
      have h1 : d N ≤ d n := Nat.le_induction le_rfl (fun m hm ih => ih.trans (hmono m hm)) n hn
      have h2 := hmono n hn
      have h3 := hB (n + 1) (by omega)
      obtain ⟨M, hM, hMc⟩ := ih (n + 1) (by omega) (fun m hm => hmono m (by omega))
        (fun m hm => hB m (by omega))
      exact ⟨M, by omega, hMc⟩
    · exact ⟨N, le_rfl, fun n hn => not_not.1 fun h => hconst ⟨n, hn, h⟩⟩

/-- A sequence of natural numbers that is non-increasing from some index on is constant from
some index on. -/
theorem exists_forall_succ_eq_of_succ_le (d : ℕ → ℕ) (N : ℕ)
    (hanti : ∀ n, N ≤ n → d (n + 1) ≤ d n) :
    ∃ M, N ≤ M ∧ ∀ n, M ≤ n → d (n + 1) = d n := by
  suffices h : ∀ c N, d N ≤ c → (∀ n, N ≤ n → d (n + 1) ≤ d n) →
      ∃ M, N ≤ M ∧ ∀ n, M ≤ n → d (n + 1) = d n from h _ N le_rfl hanti
  intro c
  induction c with
  | zero =>
    intro N hc hanti
    refine ⟨N, le_rfl, fun n hn => ?_⟩
    have h1 : d n ≤ d N := Nat.le_induction le_rfl (fun m hm ih => (hanti m hm).trans ih) n hn
    have h3 := hanti n hn
    omega
  | succ c ih =>
    intro N hc hanti
    by_cases hconst : ∃ n, N ≤ n ∧ d (n + 1) ≠ d n
    · obtain ⟨n, hn, hne⟩ := hconst
      have h1 : d n ≤ d N := Nat.le_induction le_rfl (fun m hm ih => (hanti m hm).trans ih) n hn
      have h2 := hanti n hn
      obtain ⟨M, hM, hMc⟩ := ih (n + 1) (by omega) (fun m hm => hanti m (by omega))
      exact ⟨M, by omega, hMc⟩
    · exact ⟨N, le_rfl, fun n hn => not_not.1 fun h => hconst ⟨n, hn, h⟩⟩

variable (k : Type u) [Field k]

/-- The property of a sequence `V₀ ⟶ V₁ ⟶ V₂ ⟶ ⋯` of finite-dimensional vector spaces that
its maps are isomorphisms from some index on. -/
def eventuallyIso : ObjectProperty (ℕ ⥤ FGModuleCat.{u} k) :=
  fun F => ∃ N : ℕ, ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)))

variable {k}

/-- The linear map `Vₙ → Vₙ₊₁` of a sequence. -/
abbrev step (F : ℕ ⥤ FGModuleCat.{u} k) (n : ℕ) : F.obj n →ₗ[k] F.obj (n + 1) :=
  (F.map (homOfLE (Nat.le_succ n))).hom.hom

/-- The property, in terms of the linear maps of the sequence. -/
theorem eventuallyIso_iff (F : ℕ ⥤ FGModuleCat.{u} k) :
    eventuallyIso k F ↔ ∃ N : ℕ, ∀ n, N ≤ n → Function.Bijective (step F n) := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => by
      have := hN n hn
      exact FiniteModules.bijective_of_isIso _⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => FiniteModules.isIso_of_bijective _ (hN n hn)⟩

/-- Naturality of a morphism of sequences, for the linear maps. -/
theorem step_naturality {F G : ℕ ⥤ FGModuleCat.{u} k} (φ : F ⟶ G) (n : ℕ) (x : F.obj n) :
    (φ.app (n + 1)).hom.hom (step F n x) = step G n ((φ.app n).hom.hom x) := by
  have h := φ.naturality (homOfLE (Nat.le_succ n))
  exact congrArg (fun t => t.hom.hom x) h

/-- The dimensions of the spaces of a sequence whose maps are isomorphisms from the index `N`
on are constant from `N` on. -/
theorem finrank_eq_of_bijective (F : ℕ ⥤ FGModuleCat.{u} k) (N : ℕ)
    (hN : ∀ n, N ≤ n → Function.Bijective (step F n)) (n : ℕ) (hn : N ≤ n) :
    Module.finrank k (F.obj n) = Module.finrank k (F.obj N) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    exact (LinearEquiv.ofBijective (step F n) (hN n hn)).finrank_eq.symm

/-- A subsequence of a sequence whose maps are eventually isomorphisms has the same
property: its maps are eventually injective, so its dimensions grow, and they are bounded. -/
instance eventuallyIso_isClosedUnderSubobjects : (eventuallyIso k).IsClosedUnderSubobjects where
  prop_of_mono {G F} i _ hF := by
    rw [eventuallyIso_iff] at hF ⊢
    obtain ⟨N, hN⟩ := hF
    have hi : ∀ n, Function.Injective (i.app n).hom.hom := fun n => by
      have := (NatTrans.mono_iff_mono_app i).1 inferInstance n
      exact FiniteModules.injective_of_mono (i.app n)
    have hinj : ∀ n, N ≤ n → Function.Injective (step G n) := fun n hn x y hxy => by
      apply hi n
      apply (hN n hn).1
      rw [← step_naturality, ← step_naturality, hxy]
    obtain ⟨M, hM, hMc⟩ := exists_forall_succ_eq_of_le_succ
      (fun n => Module.finrank k (G.obj n)) N (Module.finrank k (F.obj N))
      (fun n hn => LinearMap.finrank_le_finrank_of_injective (hinj n hn))
      (fun n hn => (LinearMap.finrank_le_finrank_of_injective (hi n)).trans
        (finrank_eq_of_bijective F N hN n hn).le)
    refine ⟨M, fun n hn => ⟨hinj n (hM.trans hn), ?_⟩⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hMc n hn).symm).1
      (hinj n (hM.trans hn))

/-- A quotient of a sequence whose maps are eventually isomorphisms has the same property:
its maps are eventually surjective, so its dimensions decrease. -/
instance eventuallyIso_isClosedUnderQuotients : (eventuallyIso k).IsClosedUnderQuotients where
  prop_of_epi {F Q} p _ hF := by
    rw [eventuallyIso_iff] at hF ⊢
    obtain ⟨N, hN⟩ := hF
    have hp : ∀ n, Function.Surjective (p.app n).hom.hom := fun n => by
      have := (NatTrans.epi_iff_epi_app p).1 inferInstance n
      exact FiniteModules.surjective_of_epi (p.app n)
    have hsurj : ∀ n, N ≤ n → Function.Surjective (step Q n) := fun n hn y => by
      obtain ⟨x, rfl⟩ := hp (n + 1) y
      obtain ⟨x', rfl⟩ := (hN n hn).2 x
      exact ⟨(p.app n).hom.hom x', (step_naturality p n x').symm⟩
    obtain ⟨M, hM, hMc⟩ := exists_forall_succ_eq_of_succ_le
      (fun n => Module.finrank k (Q.obj n)) N
      (fun n hn => LinearMap.finrank_le_finrank_of_surjective (hsurj n hn))
    refine ⟨M, fun n hn => ⟨?_, hsurj n (hM.trans hn)⟩⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hMc n hn).symm).2
      (hsurj n (hM.trans hn))

open ZeroObject in
/-- The zero sequence has the property. -/
instance eventuallyIso_containsZero : (eventuallyIso k).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, (eventuallyIso_iff _).2 ⟨0, fun n _ => ?_⟩⟩
    have h0 : ∀ m, Subsingleton ((0 : ℕ ⥤ FGModuleCat.{u} k).obj m) := fun m =>
      (FiniteModules.isZero_iff_subsingleton _).1
        ((Functor.isZero_iff _).1 (isZero_zero _) m)
    have := h0 n
    have := h0 (n + 1)
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩


/-- The product of two sequences whose maps are eventually isomorphisms has the same
property: it is computed index by index. -/
instance eventuallyIso_isClosedUnderBinaryProducts :
    (eventuallyIso k).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro Y ⟨h⟩
    obtain ⟨N₁, hN₁⟩ := h.prop_diag_obj ⟨WalkingPair.left⟩
    obtain ⟨N₂, hN₂⟩ := h.prop_diag_obj ⟨WalkingPair.right⟩
    have hlim : eventuallyIso k (limit h.diag) := by
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hα : IsIso (h.diag.whiskerLeft
          ((evaluation ℕ (FGModuleCat.{u} k)).map (homOfLE (Nat.le_succ n)))) := by
        have : ∀ j, IsIso ((h.diag.whiskerLeft
            ((evaluation ℕ (FGModuleCat.{u} k)).map (homOfLE (Nat.le_succ n)))).app j) := by
          rintro ⟨_ | _⟩
          · exact hN₁ n (le_of_max_le_left hn)
          · exact hN₂ n (le_of_max_le_right hn)
        exact NatIso.isIso_of_isIso_app _
      have hmap := limit_map_limitObjIsoLimitCompEvaluation_hom h.diag (homOfLE (Nat.le_succ n))
      have h2 : (limit h.diag).map (homOfLE (Nat.le_succ n)) =
          (limitObjIsoLimitCompEvaluation h.diag n).hom ≫
            limMap (h.diag.whiskerLeft
              ((evaluation ℕ (FGModuleCat.{u} k)).map (homOfLE (Nat.le_succ n)))) ≫
            (limitObjIsoLimitCompEvaluation h.diag (n + 1)).inv := by
        rw [← Category.assoc, ← hmap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h2]
      infer_instance
    exact (eventuallyIso k).prop_of_iso
      ((limit.isLimit h.diag).conePointUniqueUpToIso h.isLimit) hlim

/-- The property passes to finite products of sequences. -/
instance eventuallyIso_isClosedUnderFiniteProducts :
    (eventuallyIso k).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

variable (k) in
/-- The sequences of finite-dimensional vector spaces whose maps are eventually isomorphisms
form an abelian category, with the additive structure that they have as a full subcategory of
all sequences. -/
theorem eventuallyIso_abelian :
    ∃ a : Abelian (eventuallyIso k).FullSubcategory,
      a.toPreadditive = (inferInstance : Preadditive (eventuallyIso k).FullSubcategory) :=
  ⟨inferInstance, rfl⟩

/-- In a sequence whose maps are isomorphisms from the index `N` on, the map from `V_N` to
every later space is an isomorphism. -/
theorem isIso_map_of_le (F : ℕ ⥤ FGModuleCat.{u} k) (N : ℕ)
    (hN : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)))) (n : ℕ) (hn : N ≤ n) :
    IsIso (F.map (homOfLE hn)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : homOfLE (le_refl N) = 𝟙 N := rfl
    rw [this, F.map_id]
    infer_instance
  | succ n hn ih =>
    have : homOfLE (hn.trans (Nat.le_succ n)) = homOfLE hn ≫ homOfLE (Nat.le_succ n) := rfl
    rw [this, F.map_comp]
    have := hN n hn
    infer_instance

/-- Morphism spaces between sequences whose maps are eventually isomorphisms are finite
dimensional: a morphism is determined by its components up to the index from which the maps
of its source are isomorphisms. -/
theorem eventuallyIso_finite_hom (X Y : (eventuallyIso k).FullSubcategory) :
    Module.Finite k (X ⟶ Y) := by
  obtain ⟨N, hN⟩ := X.property
  let Φ : (X.obj ⟶ Y.obj) →ₗ[k] (∀ i : Fin (N + 1), (X.obj.obj i ⟶ Y.obj.obj i)) :=
    LinearMap.pi fun i => NatTrans.appLinearMap (R := k) (i : ℕ)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    ext n : 2
    by_cases hn : n ≤ N
    · exact congrFun hφ ⟨n, by omega⟩
    · have hNn : N ≤ n := by omega
      have := isIso_map_of_le X.obj N hN n hNn
      rw [← cancel_epi (X.obj.map (homOfLE hNn)), φ.naturality]
      have h0 : φ.app N = 0 := congrFun hφ ⟨N, by omega⟩
      rw [h0]
      simp
  have h1 : Module.Finite k (X.obj ⟶ Y.obj) := Module.Finite.of_injective Φ hΦ
  exact h1.equiv InducedCategory.homLinearEquiv.symm

variable (k)

/-- The subspaces `0, …, 0, k, k, …` of the line `k`, with `k` from the index `n` on. -/
def tailSubmodule (n : ℕ) : ℕ →o Submodule k k where
  toFun m :=
    { carrier := {x | m < n → x = 0}
      add_mem' := fun {x y} hx hy h => by rw [hx h, hy h, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c x hx h => by rw [hx h, smul_zero] }
  monotone' := fun _ _ hab _ hx h => hx (lt_of_le_of_lt hab h)

/-- The sequence `0 ⟶ ⋯ ⟶ 0 ⟶ k ⟶ k ⟶ ⋯` with the line `k` from the index `n` on and
identity maps between the lines. -/
def tailFunctor (n : ℕ) : ℕ ⥤ FGModuleCat.{u} k where
  obj m := FGModuleCat.of k (tailSubmodule k n m)
  map f := FGModuleCat.ofHom (Submodule.inclusion ((tailSubmodule k n).monotone (leOfHom f)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps of the sequence `0 ⟶ ⋯ ⟶ 0 ⟶ k ⟶ k ⟶ ⋯` are isomorphisms from the index `n`
on. -/
theorem eventuallyIso_tailFunctor (n : ℕ) : eventuallyIso k (tailFunctor k n) := by
  refine (eventuallyIso_iff _).2 ⟨n, fun m hm => ⟨?_, ?_⟩⟩
  · exact Submodule.inclusion_injective ((tailSubmodule k n).monotone (Nat.le_succ m))
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, fun h => absurd h (by omega)⟩, rfl⟩

/-- The sequence `0 ⟶ ⋯ ⟶ 0 ⟶ k ⟶ k ⟶ ⋯`, as an object of the category of sequences whose
maps are eventually isomorphisms. -/
def tail (n : ℕ) : (eventuallyIso k).FullSubcategory :=
  ⟨tailFunctor k n, eventuallyIso_tailFunctor k n⟩

/-- The subspaces that start later are smaller. -/
theorem tailSubmodule_le {m n : ℕ} (h : m ≤ n) (a : ℕ) :
    tailSubmodule k n a ≤ tailSubmodule k m a :=
  fun _ hx hlt => hx (lt_of_lt_of_le hlt h)

/-- The inclusion of the sequence that starts at `n` into the sequence that starts at `m`,
for `m ≤ n`. -/
def tailHom {m n : ℕ} (h : m ≤ n) : tail k n ⟶ tail k m :=
  ObjectProperty.homMk
    { app := fun a => FGModuleCat.ofHom (Submodule.inclusion (tailSubmodule_le k h a))
      naturality := fun _ _ _ => rfl }

/-- The inclusion of a later sequence into an earlier one is a monomorphism. -/
instance mono_tailHom {m n : ℕ} (h : m ≤ n) : Mono (tailHom k h) := by
  have h1 : Mono ((eventuallyIso k).ι.map (tailHom k h)) := by
    have : ∀ a, Mono (((eventuallyIso k).ι.map (tailHom k h)).app a) := fun a =>
      FiniteModules.mono_of_injective _
        (Submodule.inclusion_injective (tailSubmodule_le k h a))
    exact NatTrans.mono_of_mono_app _
  exact (eventuallyIso k).ι.mono_of_mono_map h1

/-- The sequence that starts at `n + 1` is a proper subobject of the sequence that starts at
`n`: they differ at the index `n`. -/
theorem not_isIso_tailHom (n : ℕ) : ¬ IsIso (tailHom k (Nat.le_succ n)) := by
  intro h
  have h1 : IsIso ((eventuallyIso k).ι.map (tailHom k (Nat.le_succ n))) := inferInstance
  have h2 : IsIso (((eventuallyIso k).ι.map (tailHom k (Nat.le_succ n))).app n) := inferInstance
  obtain ⟨⟨y, hy⟩, hy1⟩ := (FiniteModules.bijective_of_isIso
    (((eventuallyIso k).ι.map (tailHom k (Nat.le_succ n))).app n)).2
    (⟨1, fun hlt => absurd hlt (lt_irrefl n)⟩ : tailSubmodule k n n)
  have hy0 : y = 0 := hy (Nat.lt_succ_self n)
  have hy2 : y = 1 := congrArg Subtype.val hy1
  exact one_ne_zero (hy2.symm.trans hy0)

/-- The constant sequence `k ⟶ k ⟶ ⋯` is not an Artinian object of the category of
sequences whose maps are eventually isomorphisms: the sequences that start at `n` are a
strictly decreasing chain of subobjects. -/
theorem not_isArtinianObject_tail : ¬ IsArtinianObject (tail k 0) := by
  intro h
  refine not_strictAnti_of_isArtinianObject
    (fun n => Subobject.mk (tailHom k (Nat.zero_le n))) (strictAnti_nat_of_succ_lt fun n => ?_)
  exact Subobject.mk_lt_mk_of_comm (tailHom k (Nat.le_succ n)) rfl (not_isIso_tailHom k n)

end TensorCat.Sequences
