/-
The algebra of stable Temperley–Lieb tangles by generators and relations.
-/
import Canon.Export.Skein.StableTangle.Sanity
import Canon.Lemmas.Export.Skein.StableTangleAlgebra
import Canon.TemperleyLieb.Presented.Sanity
import Mathlib.RingTheory.Congruence.Basic

/-!
# Stable tangles by generators and relations

The algebra `Export.StableTangle` of stable Temperley–Lieb tangles has the generators
`e₀, e₁, e₂, …`, and their relations are those of the presented algebras
`TemperleyLiebB.PresentedTL`, without a bound on the indices.  It is the union of these algebras:
they are embedded in it, and every stable tangle lies in one of them.

## Main results

* `SharedLemmasB.StablePresentation.existsUnique_algHom`: elements of an algebra that satisfy the
  relations are the images of the generators under exactly one homomorphism.
* `SharedLemmasB.StablePresentation.ofHom_injective`: the Temperley–Lieb algebras are embedded.
* `SharedLemmasB.StablePresentation.exists_embeddings`: the union of the presented algebras.
-/

open TemperleyLiebB Export Filter

noncomputable section

namespace SharedLemmasB.StablePresentation

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The generator of stable tangles with the number `i`. -/
def gen (i : ℕ) : StableTangle k δ :=
  StableTangle.of k δ (i + 2) (TL.gen k δ i (Nat.lt_succ_self (i + 1)))

/-- The Temperley–Lieb algebra on `n` strands is mapped to stable tangles by a homomorphism. -/
def ofHom (n : ℕ) : TL k δ n →ₐ[k] StableTangle k δ :=
  AlgHom.ofLinearMap (StableTangle.of k δ n) (stableTangle_of_one n) stableTangle_of_mul

variable {k δ}

/-- The stable tangle of a generator does not depend on the number of strands. -/
theorem ofHom_gen {n i : ℕ} (h : i + 1 < n) : ofHom k δ n (TL.gen k δ i h) = gen k δ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [← TL.addStrand_gen i h', ← ih h']
      exact stableTangle_of_addStrand _
    · rfl

/-- A homomorphism from a Temperley–Lieb algebra is determined by its values on the generators. -/
theorem hom_ext {n : ℕ} {A : Type*} [Semiring A] [Algebra k A] {f g : TL k δ n →ₐ[k] A}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen k δ i hi) = g (TL.gen k δ i hi)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top (by
    rintro x ⟨i, hi, rfl⟩
    exact h i hi)

/-- **Stable tangles are presented by the Temperley–Lieb relations**: elements `a 0, a 1, …` of an
algebra that satisfy them are the images of the generators under exactly one homomorphism. -/
theorem existsUnique_algHom {A : Type u} [Ring A] [Algebra k A] (a : ℕ → A)
    (hsq : ∀ i, a i * a i = δ • a i)
    (hbraid : ∀ i j, i = j + 1 ∨ j = i + 1 → a i * a j * a i = a i)
    (hcomm : ∀ i j, i + 1 < j → a i * a j = a j * a i) :
    ∃! f : StableTangle k δ →ₐ[k] A, ∀ i, f (gen k δ i) = a i := by
  choose g hg using fun n => TL.exists_algHom_of_relations (n := n) (δ := δ) a (fun i _ => hsq i)
    (fun i j _ _ => hbraid i j) fun i j _ _ => hcomm i j
  obtain ⟨F, hF, hF'⟩ := StableTangleSanity.existsUnique_lift A g fun n => AlgHom.congr_fun <|
    hom_ext (f := (g (n + 1)).comp (TL.addStrandHom k δ n)) fun i hi => by
      rw [AlgHom.comp_apply, TL.addStrandHom_apply, TL.addStrand_gen, hg, hg]
  refine ⟨F, fun i => (hF _ _).trans (hg _ _ _), fun f hf => hF' f fun n => AlgHom.congr_fun <|
    hom_ext (f := f.comp (ofHom k δ n)) fun i hi => ?_⟩
  rw [AlgHom.comp_apply, ofHom_gen, hf, hg]

/-! ### The Temperley–Lieb algebras are embedded -/

variable (k δ) in
/-- Strands are added on the right until there are `m` strands. -/
def addStrands {n m : ℕ} (h : n ≤ m) : TL k δ n →ₐ[k] TL k δ m :=
  Nat.leRecOn (C := fun m => TL k δ n →ₐ[k] TL k δ m) h
    (fun {m} f => (TL.addStrandHom k δ m).comp f) (AlgHom.id k _)

/-- No strand is added when there are `n` strands already. -/
theorem addStrands_self {n : ℕ} (x : TL k δ n) : addStrands k δ le_rfl x = x :=
  AlgHom.congr_fun (Nat.leRecOn_self (C := fun m => TL k δ n →ₐ[k] TL k δ m) _) x

/-- The last strand is added after the others. -/
theorem addStrands_succ {n m : ℕ} (h : n ≤ m) (x : TL k δ n) :
    addStrands k δ (h.trans m.le_succ) x = TL.addStrand k δ m (addStrands k δ h x) :=
  AlgHom.congr_fun (Nat.leRecOn_succ (C := fun m => TL k δ n →ₐ[k] TL k δ m) h _) x

/-- Adding strands on the right is injective. -/
theorem addStrands_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (addStrands k δ h) := by
  induction m, h using Nat.le_induction with
  | base => exact fun x y e => by rwa [addStrands_self, addStrands_self] at e
  | succ m h ih =>
    intro x y e
    rw [addStrands_succ h, addStrands_succ h] at e
    exact ih (AlgebraSanity.addStrand_injective e)

/-- Added strands do not change a generator. -/
theorem addStrands_gen {n m : ℕ} (h : n ≤ m) {i : ℕ} (hi : i + 1 < n) :
    addStrands k δ h (TL.gen k δ i hi) = TL.gen k δ i (hi.trans_le h) := by
  induction m, h using Nat.le_induction with
  | base => exact addStrands_self _
  | succ m h ih => rw [addStrands_succ h, ih, TL.addStrand_gen]

variable (k δ) in
/-- Two families of elements, one for every number of strands, are identified when they agree from
some number of strands on. -/
def eventualEq : RingCon (∀ n, TL k δ n) where
  r x y := ∀ᶠ n in atTop, x n = y n
  iseqv := ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
    fun h h' => (h.and h').mono fun _ e => e.1.trans e.2⟩
  add' h h' := (h.and h').mono fun _ e => congrArg₂ (· + ·) e.1 e.2
  mul' h h' := (h.and h').mono fun _ e => congrArg₂ (· * ·) e.1 e.2

/-- Two families have the same class exactly when they agree from some number of strands on. -/
theorem mk_eq_mk_iff {x y : ∀ n, TL k δ n} :
    (x : (eventualEq k δ).Quotient) = y ↔ ∀ᶠ n in atTop, x n = y n :=
  (eventualEq k δ).eq

/-- **The Temperley–Lieb algebras are embedded** in the algebra of stable tangles. -/
theorem ofHom_injective (n : ℕ) : Function.Injective (ofHom k δ n) := by
  classical
  let a (i n : ℕ) : TL k δ n := if h : i + 1 < n then TL.gen k δ i h else 0
  have ha {i n : ℕ} (h : i + 1 < n) : a i n = TL.gen k δ i h := dif_pos h
  obtain ⟨f, hf, -⟩ := existsUnique_algHom (δ := δ)
    (fun i => (a i : (eventualEq k δ).Quotient))
    (fun i => mk_eq_mk_iff.2 ((eventually_gt_atTop (i + 1)).mono fun n hn => by
      simpa only [Pi.mul_apply, Pi.smul_apply, ha hn] using
        TL.gen_mul_self (k := k) (δ := δ) i hn))
    (fun i j hij => mk_eq_mk_iff.2 (((eventually_gt_atTop (i + 1)).and
      (eventually_gt_atTop (j + 1))).mono fun n hn => by
        simpa only [Pi.mul_apply, ha hn.1, ha hn.2] using
          TL.gen_mul_gen_mul_gen (k := k) (δ := δ) i j hn.1 hn.2 hij.symm))
    (fun i j hij => mk_eq_mk_iff.2 ((eventually_gt_atTop (j + 1)).mono fun n hn => by
      simpa only [Pi.mul_apply, ha hn, ha (show i + 1 < n by omega)] using
        TL.gen_mul_gen_comm (k := k) (δ := δ) i j hn hij))
  have key (x : TL k δ n) : f (ofHom k δ n x) =
      ((fun m => if h : n ≤ m then addStrands k δ h x else 0 : ∀ n, TL k δ n) :
        (eventualEq k δ).Quotient) := by
    have hx : x ∈ Algebra.adjoin k
        {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n), x = TL.gen k δ i hi} := by
      rw [TL.adjoin_gen_eq_top]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [ofHom_gen, hf]
      exact mk_eq_mk_iff.2 ((eventually_ge_atTop n).mono fun m hm => by
        simp only [dif_pos hm, ha (hi.trans_le hm), addStrands_gen])
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact mk_eq_mk_iff.2 ((eventually_ge_atTop n).mono fun m hm => by
        simp only [dif_pos hm, AlgHom.commutes]
        rfl)
    | add x y _ _ hx hy =>
      rw [map_add, map_add, hx, hy]
      exact mk_eq_mk_iff.2 ((eventually_ge_atTop n).mono fun m hm => by
        simp only [Pi.add_apply, dif_pos hm, map_add])
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, hx, hy]
      exact mk_eq_mk_iff.2 ((eventually_ge_atTop n).mono fun m hm => by
        simp only [Pi.mul_apply, dif_pos hm, map_mul])
  intro x y e
  have h1 := mk_eq_mk_iff.1 ((key x).symm.trans ((congrArg f e).trans (key y)))
  obtain ⟨m, hm, hm'⟩ := (h1.and (eventually_ge_atTop n)).exists
  simp only [dif_pos hm'] at hm
  exact addStrands_injective hm' hm

/-! ### The presented algebras -/

/-- **The algebra of stable tangles is the union of the presented Temperley–Lieb algebras**: they
are embedded in it, with the same generators for all numbers of strands, and every stable tangle
lies in one of them. -/
theorem exists_embeddings (k : Type u) [CommRing k] (δ : k) :
    ∃ φ : ∀ n, PresentedTL k δ n →ₐ[k] StableTangle k δ, (∀ n, Function.Injective (φ n)) ∧
      (∀ n (i : Fin (n - 1)), φ n (PresentedTL.gen k δ n i) = gen k δ i) ∧
        ∀ x, ∃ n y, φ n y = x := by
  choose e he using PresentedSanity.exists_algEquiv_diagram k δ
  refine ⟨fun n => (ofHom k δ n).comp (e n).toAlgHom,
    fun n => (ofHom_injective n).comp (e n).injective, fun n i => ?_, fun x => ?_⟩
  · exact (congrArg (ofHom k δ n) (he n i)).trans (ofHom_gen _)
  · obtain ⟨n, y, rfl⟩ := StableTangleSanity.exists_of_eq x
    exact ⟨n, (e n).symm y, congrArg (ofHom k δ n) ((e n).apply_symm_apply y)⟩

end SharedLemmasB.StablePresentation
