/-
The invariant of a closed braid coloured by lines of a pointed braided category.
-/
import Canon.Lemmas.Braid.ColourCocycle
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.BraidRep.Generator
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.ReshetikhinTuraev.Invariant

/-!
# Closed braids coloured by lines

Let `V` be a family of objects of a braided category with twist `θ`, indexed by a finite abelian
group `G`, with `V x ⊗ V y ≅ V (x + y)`, `V 0 ≅ 𝟙`, scalar endomorphisms, dimensions `1` and
twists `q x`.  A weight `φ` on pairs of colours and a scalar `ζ` with `ζ ^ φ x x = q x` and
`ζ ^ (φ x y + φ y x) = q (x + y) / (q x q y)` compute the invariant of every coloured closed braid:
it is `ζ` to the weighted exponent sum of the word.

The braid group acts on the summands of the tensor power of `⨁ V` that are given by a colouring
of the strands by scalars.  Divided by the powers of `ζ` these scalars form a cocycle on the
colourings that is trivial on stabilisers (`Braid.colourCocycle_eq_one`).

## Main results

* `ReshetikhinTuraev.colourProjection_comp_rep`: a braid carries the projection on a colouring
  to the projection on the permuted colouring.
* `ReshetikhinTuraev.endScalar_colouredTrace_eq_zpow`: the invariant of a coloured closed braid.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat BraidRep Braid braidClosureValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {J : Type*} (V : J → C)
  [HasBiproduct V]

/-- The projection of the `n`-th tensor power of `⨁ V` on the summand given by the colours `s`
of the factors. -/
noncomputable abbrev colourProjection {n : ℕ} (s : Fin n → J) :
    BraidRep.tensorPow (⨁ V) n ⟶ BraidRep.tensorPow (⨁ V) n :=
  braidClosureValue.tensorPowMap n fun a => biproduct.π V (s a) ≫ biproduct.ι V (s a)

/-- The projection on colours of one more factor. -/
theorem colourProjection_succ {n : ℕ} (s : Fin (n + 1) → J) :
    colourProjection V s =
      (biproduct.π V (s 0) ≫ biproduct.ι V (s 0)) ⊗ₘ colourProjection V (fun j => s j.succ) :=
  rfl

section Head

variable {X T A B S : C}

omit [Preadditive C] in
/-- Two split inclusions and an isomorphism give a split inclusion into a tensor product. -/
private theorem exists_split_tensor (e : A ⊗ B ≅ S) (i : A ⟶ X) (p : X ⟶ A) (i' : B ⟶ T)
    (p' : T ⟶ B) (h : i ≫ p = 𝟙 A) (h' : i' ≫ p' = 𝟙 B) :
    ∃ (ι' : S ⟶ X ⊗ T) (π' : X ⊗ T ⟶ S),
      ι' ≫ π' = 𝟙 S ∧ π' ≫ ι' = (p ≫ i) ⊗ₘ (p' ≫ i') := by
  refine ⟨e.inv ≫ (i ⊗ₘ i'), (p ⊗ₘ p') ≫ e.hom, ?_, ?_⟩
  · rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h, h', id_tensorHom_id, Category.id_comp,
      e.inv_hom_id]
  · rw [Category.assoc, e.hom_inv_id_assoc, tensorHom_comp_tensorHom]

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- A tensor product of morphisms is linear in the second one. -/
private theorem tensorHom_smul {A' B' : C} (a : k) (f : A ⟶ A') (g : B ⟶ B') :
    f ⊗ₘ (a • g) = a • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

variable [BraidedCategory C]

/-- The braiding of the first two factors, cut down to two equal colours. -/
private theorem cut_comp_braidFirst (i : A ⟶ X) (p : X ⟶ A) (f : T ⟶ T) (q : k)
    (h : (β_ A A).hom = q • 𝟙 (A ⊗ A)) :
    ((p ≫ i) ⊗ₘ ((p ≫ i) ⊗ₘ f)) ≫ (braidFirst X T).hom =
      q • ((p ≫ i) ⊗ₘ ((p ≫ i) ⊗ₘ f)) := by
  have h2 : (braidHead A A T).hom = q • 𝟙 (A ⊗ (A ⊗ T)) := by
    rw [braidHead_hom, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  have e : (p ≫ i) ⊗ₘ ((p ≫ i) ⊗ₘ f) = (p ⊗ₘ (p ⊗ₘ f)) ≫ (i ⊗ₘ (i ⊗ₘ 𝟙 T)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e, Category.assoc, braidFirst_eq_braidHead, ← braidHead_naturality, h2, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul]

/-- The square of the braiding of the first two factors, cut down to two colours. -/
private theorem cut_comp_braidFirst_sq (i : A ⟶ X) (p : X ⟶ A) (i' : B ⟶ X) (p' : X ⟶ B)
    (f : T ⟶ T) (m : k) (h : (β_ A B).hom ≫ (β_ B A).hom = m • 𝟙 (A ⊗ B)) :
    ((p ≫ i) ⊗ₘ ((p' ≫ i') ⊗ₘ f)) ≫ (braidFirst X T).hom ≫ (braidFirst X T).hom =
      m • ((p ≫ i) ⊗ₘ ((p' ≫ i') ⊗ₘ f)) := by
  have h2 : (braidHead A B T).hom ≫ (braidHead B A T).hom = m • 𝟙 (A ⊗ (B ⊗ T)) := by
    rw [braidHead_hom, braidHead_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have e : (p ≫ i) ⊗ₘ ((p' ≫ i') ⊗ₘ f) = (p ⊗ₘ (p' ⊗ₘ f)) ≫ (i ⊗ₘ (i' ⊗ₘ 𝟙 T)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e, Category.assoc, braidFirst_eq_braidHead, ← braidHead_naturality_assoc,
    ← braidHead_naturality, reassoc_of% h2, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

end Head

variable [BraidedCategory C]

/-- A generator carries the projection on a colouring to the projection on the colouring with
two neighbours exchanged. -/
theorem colourProjection_comp_gen : ∀ (n : ℕ) (i : Fin n) (s : Fin (n + 1) → J),
    colourProjection V s ≫ (gen (⨁ V) n i).hom =
      (gen (⨁ V) n i).hom ≫ colourProjection V (s ∘ ⇑(Equiv.swap i.castSucc i.succ))
  | 0, i, _ => i.elim0
  | n + 1, i, s => by
    induction i using Fin.cases with
    | zero =>
      have h0 : (s ∘ ⇑(Equiv.swap (0 : Fin (n + 2)) 1)) 0 = s 1 := by simp
      have h1 : (s ∘ ⇑(Equiv.swap (0 : Fin (n + 2)) 1)) 1 = s 0 := by simp
      have hr : (fun j : Fin n => (s ∘ ⇑(Equiv.swap (0 : Fin (n + 2)) 1)) j.succ.succ) =
          fun j => s j.succ.succ := by
        funext j
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by simp [Fin.ext_iff])]
      rw [colourProjection_succ, colourProjection_succ, colourProjection_succ V
        (s ∘ ⇑(Equiv.swap (Fin.castSucc 0) (Fin.succ (0 : Fin (n + 1))))), colourProjection_succ]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hr]
      exact (braidHead_naturality _ _ _).symm
    | succ i =>
      have h0 : (s ∘ ⇑(Equiv.swap i.succ.castSucc i.succ.succ)) 0 = s 0 := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
        · rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm
        · exact (Fin.succ_ne_zero _).symm
      have hr : (fun j : Fin (n + 1) => (s ∘ ⇑(Equiv.swap i.succ.castSucc i.succ.succ)) j.succ) =
          (fun j => s j.succ) ∘ ⇑(Equiv.swap i.castSucc i.succ) := by
        funext j
        rw [Function.comp_apply, Function.comp_apply, Fin.castSucc_succ,
          (Fin.succ_injective (n + 1)).swap_apply]
      rw [colourProjection_succ, colourProjection_succ V (s ∘ _), h0, hr]
      change (_ ⊗ₘ _) ≫ (⨁ V) ◁ (gen (⨁ V) n i).hom = (⨁ V) ◁ (gen (⨁ V) n i).hom ≫ (_ ⊗ₘ _)
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id, colourProjection_comp_gen n i]

/-- A generator on a colouring with two equal neighbours, the braiding of a colour with itself
being a scalar. -/
theorem colourProjection_comp_gen_of_eq {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (q : J → k)
    (hβ : ∀ x, (β_ (V x) (V x)).hom = q x • 𝟙 (V x ⊗ V x)) :
    ∀ (n : ℕ) (i : Fin n) (s : Fin (n + 1) → J), s i.castSucc = s i.succ →
      colourProjection V s ≫ (gen (⨁ V) n i).hom = q (s i.succ) • colourProjection V s
  | 0, i, _, _ => i.elim0
  | n + 1, i, s, hs => by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs
      rw [colourProjection_succ, colourProjection_succ, hs]
      exact cut_comp_braidFirst _ _ _ _ (hβ _)
    | succ i =>
      have hs' : (fun j : Fin (n + 1) => s j.succ) i.castSucc = (fun j => s j.succ) i.succ := by
        simpa only [Fin.castSucc_succ] using hs
      rw [colourProjection_succ]
      change (_ ⊗ₘ _) ≫ (⨁ V) ◁ (gen (⨁ V) n i).hom = _
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        colourProjection_comp_gen_of_eq q hβ n i _ hs', tensorHom_smul]
      rfl

/-- The square of a generator on a colouring, the double braiding of two colours being a
scalar. -/
theorem colourProjection_comp_gen_gen {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (m : J → J → k)
    (hm : ∀ x y, (β_ (V x) (V y)).hom ≫ (β_ (V y) (V x)).hom = m x y • 𝟙 (V x ⊗ V y)) :
    ∀ (n : ℕ) (i : Fin n) (s : Fin (n + 1) → J),
      colourProjection V s ≫ (gen (⨁ V) n i).hom ≫ (gen (⨁ V) n i).hom =
        m (s i.castSucc) (s i.succ) • colourProjection V s
  | 0, i, _ => i.elim0
  | n + 1, i, s => by
    induction i using Fin.cases with
    | zero =>
      rw [colourProjection_succ, colourProjection_succ]
      exact cut_comp_braidFirst_sq _ _ _ _ _ _ (hm _ _)
    | succ i =>
      rw [colourProjection_succ]
      change (_ ⊗ₘ _) ≫ (⨁ V) ◁ (gen (⨁ V) n i).hom ≫ (⨁ V) ◁ (gen (⨁ V) n i).hom = _
      rw [← MonoidalCategory.whiskerLeft_comp, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, colourProjection_comp_gen_gen m hm n i, tensorHom_smul,
        Fin.castSucc_succ]
      rfl

/-- A braid carries the projection on a colouring to the projection on the permuted
colouring. -/
theorem colourProjection_comp_rep {n : ℕ} (b : BraidGroup n) :
    ∀ s : Fin n → J, colourProjection V s ≫ (rep (⨁ V) n b).hom =
      (rep (⨁ V) n b).hom ≫ colourProjection V (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹) := by
  have h1 : ∀ s : Fin n → J, colourProjection V s ≫ (rep (⨁ V) n 1).hom =
      (rep (⨁ V) n 1).hom ≫ colourProjection V (s ∘ ⇑(BraidGroup.toPerm n 1)⁻¹) := fun s => by
    rw [map_one, map_one, inv_one, Equiv.Perm.coe_one, Function.comp_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rcases n with _ | m
  · intro s
    have := BraidGroup.subsingleton_of_le_one (n := 0) (by omega)
    rw [Subsingleton.elim b 1]
    exact h1 s
  have hb : b ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (m + 1 - 1) → BraidGroup (m + 1))) := by
    rw [BraidGroup.closure_range_σ (m + 1)]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro s
    rw [rep_σ, BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv]
    exact colourProjection_comp_gen V m i s
  | one => exact h1
  | mul x y _ _ hx hy =>
    intro s
    rw [map_mul, map_mul, mul_inv_rev]
    change _ ≫ (rep (⨁ V) _ y).hom ≫ (rep (⨁ V) _ x).hom =
      ((rep (⨁ V) _ y).hom ≫ (rep (⨁ V) _ x).hom) ≫ _
    rw [← Category.assoc, hy s, Category.assoc, hx, Category.assoc]
    rfl
  | inv x _ hx =>
    intro s
    have e : (s ∘ ⇑(BraidGroup.toPerm (m + 1) x)) ∘ ⇑(BraidGroup.toPerm (m + 1) x)⁻¹ = s := by
      funext a
      simp
    have h := hx (s ∘ ⇑(BraidGroup.toPerm (m + 1) x))
    rw [e] at h
    rw [map_inv, map_inv, inv_inv]
    change _ ≫ (rep (⨁ V) _ x).inv = (rep (⨁ V) _ x).inv ≫ _
    have h' := congrArg (fun f => (rep (⨁ V) (m + 1) x).inv ≫ f ≫ (rep (⨁ V) (m + 1) x).inv) h
    have k1 : (rep (⨁ V) (m + 1) x).inv ≫ (rep (⨁ V) (m + 1) x).hom = 𝟙 _ :=
      Iso.inv_hom_id _
    have k2 : (rep (⨁ V) (m + 1) x).hom ≫ (rep (⨁ V) (m + 1) x).inv = 𝟙 _ :=
      Iso.hom_inv_id _
    simp only [Category.assoc, k2, Category.comp_id, reassoc_of% k1] at h'
    exact h'.symm

section Group

variable {G : Type*} [AddCommGroup G] (U : G → C) [HasBiproduct U]

omit [BraidedCategory C] in
/-- For a family closed under tensor products the projection on a colouring splits through the
member of the sum of the colours. -/
theorem exists_split_colourProjection (h0 : Nonempty (U 0 ≅ 𝟙_ C))
    (hadd : ∀ x y, Nonempty (U x ⊗ U y ≅ U (x + y))) :
    ∀ (n : ℕ) (g : G) (s : Fin n → G), ∑ a, s a = g →
      ∃ (ι' : U g ⟶ BraidRep.tensorPow (⨁ U) n) (π' : BraidRep.tensorPow (⨁ U) n ⟶ U g),
        ι' ≫ π' = 𝟙 (U g) ∧ π' ≫ ι' = colourProjection U s
  | 0, g, s, hg => by
    obtain rfl : g = 0 := by rw [← hg]; rfl
    obtain ⟨e⟩ := h0
    exact ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  | n + 1, g, s, hg => by
    obtain ⟨ι', π', h1, h2⟩ :=
      exists_split_colourProjection h0 hadd n (∑ a, s (Fin.succ a)) (fun j => s j.succ) rfl
    obtain rfl : g = s 0 + ∑ a, s (Fin.succ a) := by rw [← hg, Fin.sum_univ_succ]
    obtain ⟨e⟩ := hadd (s 0) (∑ a, s (Fin.succ a))
    obtain ⟨u, v, huv, hvu⟩ := exists_split_tensor e (biproduct.ι U (s 0)) (biproduct.π U (s 0))
      ι' π' (biproduct.ι_π_self U (s 0)) h1
    exact ⟨u, v, huv, hvu.trans (by rw [h2]; rfl)⟩

variable [MonoidalPreadditive C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The braid group acts on the summands given by colourings through a scalar cocycle, which
computes the invariants of the coloured closed braids. -/
private theorem exists_colourScalar (h0 : Nonempty (U 0 ≅ 𝟙_ C))
    (hadd : ∀ x y, Nonempty (U x ⊗ U y ≅ U (x + y)))
    (hend : ∀ x (f : U x ⟶ U x), ∃ a : k, f = a • 𝟙 (U x)) (hU : ∀ x, 𝟙 (U x) ≠ 0)
    (q : G → k) (hβ : ∀ x, (β_ (U x) (U x)).hom = q x • 𝟙 (U x ⊗ U x)) (m : G → G → k)
    (hm : ∀ x y, (β_ (U x) (U y)).hom ≫ (β_ (U y) (U x)).hom = m x y • 𝟙 (U x ⊗ U y))
    (hdim : ∀ x, ribbonDim θ (U x) = 𝟙 (𝟙_ C)) (n : ℕ) :
    ∃ c : BraidGroup n → (Fin n → G) → k,
      (∀ s, c 1 s = 1) ∧
      (∀ b b' s, c (b * b') s = c b' s * c b (s ∘ ⇑(BraidGroup.toPerm n b')⁻¹)) ∧
      (∀ (i : Fin (n - 1)) (s : Fin n → G), s ⟨i.val, by omega⟩ = s ⟨i.val + 1, by omega⟩ →
        c (BraidGroup.σ i) s = q (s ⟨i.val + 1, by omega⟩)) ∧
      (∀ (i : Fin (n - 1)) (s : Fin n → G),
        c (BraidGroup.σ i) s * c (BraidGroup.σ i) (s ∘ ⇑(BraidGroup.adjSwap n i)) =
          m (s ⟨i.val, by omega⟩) (s ⟨i.val + 1, by omega⟩)) ∧
      ∀ b s, s ∘ ⇑(BraidGroup.toPerm n b)⁻¹ = s →
        ribbonTrace θ (colourProjection U s ≫ (rep (⨁ U) n b).hom) = c b s • 𝟙 (𝟙_ C) := by
  choose j r hjr hrj using fun g (s : Fin n → G) (h : ∑ a, s a = g) =>
    exists_split_colourProjection U h0 hadd n g s h
  have jcongr : ∀ g (s t : Fin n → G) (hs : ∑ a, s a = g) (ht : ∑ a, t a = g), s = t →
      j g s hs = j g t ht := fun g s t hs ht hst => by subst hst; rfl
  have hperm : ∀ (p : Equiv.Perm (Fin n)) (s : Fin n → G),
      ∑ a, (s ∘ ⇑p) a = ∑ a, s a := fun p s => Equiv.sum_comp p s
  have juniq : ∀ g s (hs : ∑ a, s a = g) (a a' : k), a • j g s hs = a' • j g s hs → a = a' := by
    intro g s hs a a' h
    have h' := congrArg (fun f => f ≫ r g s hs) h
    simp only [Linear.smul_comp, hjr] at h'
    exact smul_id_injective k (hU g) h'
  have jproj : ∀ g s hs, j g s hs ≫ colourProjection U s = j g s hs := fun g s hs => by
    rw [← hrj g s hs, ← Category.assoc, hjr, Category.id_comp]
  let c : BraidGroup n → (Fin n → G) → k := fun b s =>
    endScalar k (j _ s rfl ≫ (rep (⨁ U) n b).hom ≫
      r _ (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹) (hperm _ s))
  have hc : ∀ b g s t (hs : ∑ a, s a = g) (ht : ∑ a, t a = g),
      s ∘ ⇑(BraidGroup.toPerm n b)⁻¹ = t →
      j g s hs ≫ (rep (⨁ U) n b).hom = c b s • j g t ht := by
    intro b g s t hs ht hst
    subst hs hst
    obtain ⟨a, ha⟩ := hend _ (j _ s rfl ≫ (rep (⨁ U) n b).hom ≫
      r _ (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹) (hperm _ s))
    have hca : c b s = a := by
      simp only [c]
      rw [ha, endScalar_smul_id k (hU _)]
    calc j _ s rfl ≫ (rep (⨁ U) n b).hom
        = (j _ s rfl ≫ colourProjection U s) ≫ (rep (⨁ U) n b).hom := by rw [jproj]
      _ = j _ s rfl ≫ (rep (⨁ U) n b).hom ≫
            colourProjection U (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹) := by
          rw [Category.assoc, colourProjection_comp_rep]
      _ = (j _ s rfl ≫ (rep (⨁ U) n b).hom ≫
            r _ (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹) (hperm _ s)) ≫ j _ _ ht := by
          rw [← hrj _ _ (hperm _ s)]
          simp only [Category.assoc]
      _ = _ := by rw [ha, hca, Linear.smul_comp, Category.id_comp]
  refine ⟨c, fun s => ?_, fun b b' s => ?_, fun i s hs => ?_, fun i s => ?_, fun b s hs => ?_⟩
  · refine juniq _ s rfl _ _ ?_
    rw [one_smul, ← hc 1 _ s s rfl rfl (by rw [map_one, inv_one]; rfl), map_one]
    exact Category.comp_id _
  · have e1 := hc (b * b') _ s _ rfl (hperm _ s) rfl
    have e2 := hc b' _ s _ rfl (hperm _ s) rfl
    have e3 := hc b (∑ a, s a) (s ∘ ⇑(BraidGroup.toPerm n b')⁻¹)
      (s ∘ ⇑(BraidGroup.toPerm n (b * b'))⁻¹) (hperm _ s) (hperm _ s)
      (by rw [map_mul, mul_inv_rev]; rfl)
    refine juniq _ _ (hperm (BraidGroup.toPerm n (b * b'))⁻¹ s) _ _ ?_
    rw [← e1, map_mul]
    change _ ≫ (rep (⨁ U) n b').hom ≫ (rep (⨁ U) n b).hom = _
    rw [← Category.assoc, e2, Linear.smul_comp, e3, smul_smul]
  · rcases n with _ | p
    · exact i.elim0
    have hts : s ∘ ⇑(BraidGroup.toPerm (p + 1) (BraidGroup.σ i))⁻¹ = s := by
      funext a
      rw [BraidGroup.toPerm_σ, BraidGroup.adjSwap, Equiv.swap_inv, Function.comp_apply,
        Equiv.swap_apply_def]
      split_ifs with h h' <;> simp_all
    refine juniq _ s rfl _ _ ?_
    rw [← hc (BraidGroup.σ i) _ s s rfl rfl hts, rep_σ]
    conv_lhs => rw [← jproj _ s rfl, Category.assoc]
    rw [colourProjection_comp_gen_of_eq U q hβ p i s hs, Linear.comp_smul, jproj]
    rfl
  · rcases n with _ | p
    · exact i.elim0
    have hsw : (BraidGroup.toPerm (p + 1) (BraidGroup.σ i))⁻¹ =
        BraidGroup.adjSwap (p + 1) i := by
      rw [BraidGroup.toPerm_σ, BraidGroup.adjSwap, Equiv.swap_inv]
    have e : (s ∘ ⇑(BraidGroup.toPerm (p + 1) (BraidGroup.σ i))⁻¹) ∘
        ⇑(BraidGroup.toPerm (p + 1) (BraidGroup.σ i))⁻¹ = s := by
      funext a
      rw [hsw]
      simp [BraidGroup.adjSwap]
    rw [← hsw]
    refine juniq _ s rfl _ _ ?_
    have e1 := hc (BraidGroup.σ i) _ s _ rfl (hperm _ s) rfl
    have e2 := hc (BraidGroup.σ i) _ _ s (hperm _ s) rfl e
    rw [mul_smul, ← e2, ← Linear.smul_comp, ← e1, rep_σ, Category.assoc]
    conv_lhs => rw [← jproj _ s rfl, Category.assoc]
    rw [colourProjection_comp_gen_gen U m hm p i s, Linear.comp_smul, jproj]
    rfl
  · rw [← hrj _ s rfl, Category.assoc, ribbonTrace_comm, hc b _ s s rfl rfl hs, Linear.smul_comp,
      hjr, ribbonTrace_smul]
    exact congrArg _ (hdim _)

omit [RightRigidCategory C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [AddCommGroup G] in
/-- The weighted exponent sum as a cocycle on colourings read at the source of a braid. -/
private theorem exists_weightCocycle (φ : G → G → ℤ) (n : ℕ) :
    ∃ W : BraidGroup n → (Fin n → G) → ℤ,
      (∀ s, W 1 s = 0) ∧
      (∀ b b' s, W (b * b') s = W b' s + W b (s ∘ ⇑(BraidGroup.toPerm n b')⁻¹)) ∧
      (∀ (i : Fin (n - 1)) (s : Fin n → G), W (BraidGroup.σ i) s =
        φ (s ⟨i.val + 1, by omega⟩) (s ⟨i.val, by omega⟩)) ∧
      ∀ (w : List (Fin (n - 1) × Bool)) (s : Fin n → G),
        s ∘ ⇑(BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ = s →
          W (BraidGroup.mk n (FreeGroup.mk w)) s = weightedExponent φ w s := by
  let W : BraidGroup n → (Fin n → G) → ℤ := fun b s =>
    (MulOpposite.unop (weightHom φ n b) (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹, 0)).2
  have hact : ∀ (b : BraidGroup n) (s : Fin n → G) (z : ℤ),
      MulOpposite.unop (weightHom φ n b) (s ∘ ⇑(BraidGroup.toPerm n b)⁻¹, z) =
        (s, z + W b s) := by
    intro b s z
    obtain ⟨x, hx⟩ := BraidGroup.mk_surjective n b
    have hx' : b = BraidGroup.mk n (FreeGroup.mk x.toWord) := by rw [FreeGroup.mk_toWord, hx]
    simp only [W]
    rw [hx', unop_weightHom_mk, unop_weightHom_mk, strandPerm_eq_toPerm_inv, inv_inv]
    refine Prod.ext (funext fun a => ?_) (by simp)
    simp
  refine ⟨W, fun s => ?_, fun b b' s => ?_, fun i s => ?_, fun w s hs => ?_⟩
  · simp only [W, map_one, MulOpposite.unop_one, Equiv.Perm.one_apply]
  · have h := hact (b * b') s 0
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, map_mul, mul_inv_rev] at h
    have e : s ∘ ⇑((BraidGroup.toPerm n b')⁻¹ * (BraidGroup.toPerm n b)⁻¹) =
        (s ∘ ⇑(BraidGroup.toPerm n b')⁻¹) ∘ ⇑(BraidGroup.toPerm n b)⁻¹ := rfl
    rw [e, hact b _ 0, hact b' s] at h
    have h' := congrArg Prod.snd h
    simp only [zero_add] at h'
    omega
  · simp only [W, weightHom, BraidGroup.lift_σ, MulOpposite.unop_op, weightStep_apply,
      BraidGroup.toPerm_σ, BraidGroup.adjSwap, Equiv.swap_inv, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, zero_add]
  · simp only [W, hs, unop_weightHom_mk, zero_add]

/-- **The invariant of a closed braid coloured by lines**: it is `ζ` to the weighted exponent
sum of the word, for a weight `φ` that gives the twist on the diagonal and whose symmetrisation
gives the double braiding. -/
theorem endScalar_colouredTrace_eq_zpow (hθ : IsTwist θ) (h0 : Nonempty (U 0 ≅ 𝟙_ C))
    (hadd : ∀ x y, Nonempty (U x ⊗ U y ≅ U (x + y)))
    (hend : ∀ x (f : U x ⟶ U x), ∃ a : k, f = a • 𝟙 (U x))
    (hdim : ∀ x, ribbonDim θ (U x) = 𝟙 (𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0) (q : G → k)
    (htw : ∀ x, θ.hom.app (U x) = q x • 𝟙 (U x)) {ζ : k} (hζ : ζ ≠ 0) (φ : G → G → ℤ)
    (hdiag : ∀ x, ζ ^ φ x x = q x)
    (hsum : ∀ x y, ζ ^ (φ x y + φ y x) * (q x * q y) = q (x + y))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → G) :
    endScalar k (colouredTrace θ U w col) =
      ζ ^ weightedExponent φ w (col ∘ Component.mk w) := by
  classical
  have hU : ∀ x, 𝟙 (U x) ≠ 0 := fun x h => h1 (by
    rw [← hdim x, ribbonDim, h, ribbonTrace_zero])
  have hqne : ∀ x, q x ≠ 0 := fun x h => hU x (by
    have h2 := (θ.app (U x)).hom_inv_id
    change θ.hom.app (U x) ≫ θ.inv.app (U x) = 𝟙 (U x) at h2
    rw [htw, h, zero_smul, zero_comp] at h2
    exact h2.symm)
  -- endomorphisms of a product of two colours are scalars
  have hend2 : ∀ x y (f : U x ⊗ U y ⟶ U x ⊗ U y), ∃ a : k, f = a • 𝟙 _ := fun x y f => by
    obtain ⟨e⟩ := hadd x y
    obtain ⟨a, ha⟩ := hend _ (e.inv ≫ f ≫ e.hom)
    refine ⟨a, ?_⟩
    have := congrArg (fun g => e.hom ≫ g ≫ e.inv) ha
    simpa using this
  have hdim2 : ∀ x y, ribbonDim θ (U x ⊗ U y) = 𝟙 (𝟙_ C) := fun x y => by
    rw [ribbonDim_tensor hθ, hdim, hdim]
    exact Category.comp_id _
  have hβ : ∀ x, (β_ (U x) (U x)).hom = q x • 𝟙 (U x ⊗ U x) := fun x => by
    obtain ⟨a, ha⟩ := hend2 x x (β_ (U x) (U x)).hom
    have h := ribbonTrace_braiding_self (θ := θ) hθ (U x)
    rw [ha, htw, ribbonTrace_smul, ribbonTrace_smul] at h
    change a • ribbonDim θ (U x ⊗ U x) = q x • ribbonDim θ (U x) at h
    rw [hdim2, hdim] at h
    rw [ha, smul_id_injective k h1 h]
  have hm : ∀ x y, (β_ (U x) (U y)).hom ≫ (β_ (U y) (U x)).hom =
      ζ ^ (φ x y + φ y x) • 𝟙 (U x ⊗ U y) := fun x y => by
    obtain ⟨e⟩ := hadd x y
    have h : θ.hom.app (U x ⊗ U y) = q (x + y) • 𝟙 (U x ⊗ U y) := by
      have hn : e.hom ≫ θ.hom.app (U (x + y)) = θ.hom.app (U x ⊗ U y) ≫ e.hom :=
        θ.hom.naturality e.hom
      refine (cancel_mono e.hom).1 ?_
      refine hn.symm.trans ?_
      rw [htw]
      simp [Linear.comp_smul, Linear.smul_comp]
    have ht : θ.hom.app (U x) ⊗ₘ θ.hom.app (U y) = (q x * q y) • 𝟙 (U x ⊗ U y) := by
      rw [htw, htw]
      simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
    obtain ⟨a, ha⟩ := hend2 x y ((β_ (U x) (U y)).hom ≫ (β_ (U y) (U x)).hom)
    have h' := hθ (U x) (U y)
    rw [h, ht, ← Category.assoc, ha, Linear.smul_comp, Category.id_comp, smul_smul] at h'
    have hne : 𝟙 (U x ⊗ U y) ≠ 0 := fun hz => h1 (by
      rw [← hdim2 x y, ribbonDim, hz, ribbonTrace_zero])
    have ha' := smul_id_injective k hne h'
    rw [ha, ← hsum x y] at *
    rw [mul_right_cancel₀ (mul_ne_zero (hqne x) (hqne y)) ha']
  obtain ⟨c, c1, cmul, cdiag, cinv, ctr⟩ := exists_colourScalar U h0 hadd hend hU q hβ
    (fun x y => ζ ^ (φ x y + φ y x)) hm hdim n
  obtain ⟨W, W1, Wmul, Wσ, Ww⟩ := exists_weightCocycle φ n
  set s := col ∘ Component.mk w with hsdef
  set b := BraidGroup.mk n (FreeGroup.mk w) with hbdef
  have hb : BraidGroup.toPerm n b = (strandPerm w)⁻¹ := by
    rw [strandPerm_eq_toPerm_inv, inv_inv]
  have hfix : ∀ a, s (BraidGroup.toPerm n b a) = s a := fun a => by
    rw [hb, hsdef, Function.comp_apply, Function.comp_apply]
    conv_rhs => rw [show a = strandPerm w ((strandPerm w)⁻¹ a) by simp, Component.mk_strandPerm]
  have hts : s ∘ ⇑(BraidGroup.toPerm n b)⁻¹ = s := funext fun a => by
    have := hfix ((BraidGroup.toPerm n b)⁻¹ a)
    simpa using this.symm
  have hd : c b s * ζ ^ (-W b s) = 1 := by
    refine colourCocycle_eq_one (fun b s => c b s * ζ ^ (-W b s))
      (fun t => by rw [c1, W1, neg_zero, zpow_zero, mul_one]) (fun b b' t => ?_)
      (fun i t ht => ?_) (fun i t => ?_) b s hfix
    · rw [cmul, Wmul, neg_add, zpow_add₀ hζ]
      ring
    · rw [cdiag i t ht, Wσ, ht, ← hdiag, ← zpow_add₀ hζ, add_neg_cancel, zpow_zero]
    · rw [mul_mul_mul_comm, cinv i t, Wσ, Wσ, ← zpow_add₀ hζ, ← zpow_add₀ hζ]
      simp only [BraidGroup.adjSwap, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      rw [show ∀ a a' : ℤ, a + a' + (-a' + -a) = 0 from fun a a' => by ring, zpow_zero]
  have hcw : c b s = ζ ^ weightedExponent φ w s := by
    have := congrArg (· * ζ ^ W b s) hd
    simp only [mul_assoc, ← zpow_add₀ hζ, neg_add_cancel, zpow_zero, mul_one, one_mul] at this
    rw [this, Ww w s hts]
  have htr : colouredTrace θ U w col = c b s • 𝟙 (𝟙_ C) := ctr b s hts
  rw [htr, endScalar_smul_id k h1, hcw]

end Group

end ReshetikhinTuraev
