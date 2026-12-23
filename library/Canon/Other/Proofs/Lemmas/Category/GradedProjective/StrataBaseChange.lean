import Canon.Other.Proofs.Lemmas.Category.GradedProjective.ChangeRing
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Strata
import Mathlib.Algebra.DirectSum.Module

/-!
# Stratified families under a change of coefficients

Along a graded ring map `ψ : A → A'` over `f : Λ → κ` that makes `A'` the base change of `A`, a
stratified family stays stratified, and a layer survives exactly when the scalars that kill it
lie in the kernel of `f`.

## Main definitions

* `Canon.GradedProjective.IsGradedBaseChange`: the property of `ψ` that is used.

## Main statements

* `Canon.GradedProjective.IsStratified.baseChange`.
* `Canon.GradedProjective.layerAnnihilator_baseChange_eq_bot_iff`.
* `Canon.GradedProjective.layerAnnihilator_eq_bot_or_eq_top`: the dichotomy over a domain.
-/

noncomputable section

namespace Canon.GradedProjective

open scoped Classical

variable {Λ κ A A' : Type*} [CommRing Λ] [CommRing κ] [Ring A] [Algebra Λ A] [Ring A']
  [Algebra κ A'] {f : Λ →+* κ} {𝒜 : ℤ → Submodule Λ A} {𝒜' : ℤ → Submodule κ A'}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒜']

variable (f 𝒜 𝒜') in
/-- `ψ` presents the graded algebra `A'` as the base change of `A` along `f`. -/
structure IsGradedBaseChange (ψ : A →+* A') : Prop where
  map_smul : ∀ (a : Λ) (x : A), ψ (a • x) = f a • ψ x
  map_mem : ∀ ⦃d : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 d → ψ x ∈ 𝒜' d
  span_range : Submodule.span κ (Set.range ψ) = ⊤
  exists_extension : ∀ g : A →ₛₗ[f] κ, ∃ G : A' →ₗ[κ] κ, ∀ x, G (ψ x) = g x

variable {ψ : A →+* A'} (h : IsGradedBaseChange f 𝒜 𝒜' ψ)

include h in
omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒜'] in
/-- Homogeneous elements are combinations of images of homogeneous elements. -/
lemma IsGradedBaseChange.mem_span_image (htop : ⨆ n, 𝒜 n = ⊤) (hind' : iSupIndep 𝒜') {d : ℤ}
    {y : A'} (hy : y ∈ 𝒜' d) : y ∈ Submodule.span κ (ψ '' (𝒜 d : Set A)) := by
  refine mem_of_mem_iSup hind' (T := fun d => Submodule.span κ (ψ '' (𝒜 d : Set A)))
    (fun d => Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h.map_mem hx)) hy ?_
  have hle : Submodule.span κ (Set.range ψ) ≤ ⨆ d, Submodule.span κ (ψ '' (𝒜 d : Set A)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⨆ n, 𝒜 n := htop ▸ Submodule.mem_top
    exact Submodule.iSup_induction _
      (motive := fun x => ψ x ∈ ⨆ d, Submodule.span κ (ψ '' (𝒜 d : Set A))) hx
      (fun d x hx => Submodule.mem_iSup_of_mem d (Submodule.subset_span ⟨x, hx, rfl⟩))
      (by simp) fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  exact hle (h.span_range ▸ Submodule.mem_top)

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒜'] in
/-- The ideal of a set of modules maps into that of their images. -/
lemma map_mem_entryIdeal {S : Set (GradedProjective 𝒜)} {x : A} (hx : x ∈ entryIdeal S) :
    ψ x ∈ entryIdeal (changeRingObj ψ h.map_mem '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, p, q, a, b, rfl⟩ := hx
    rw [map_mul, map_mul]
    exact mul_mul_mem_entryIdeal (idem_mem_entryIdeal (S := changeRingObj ψ h.map_mem '' S)
      (X := changeRingObj ψ h.map_mem X) (Set.mem_image_of_mem _ hX) p q) _ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [h.map_smul]; exact Submodule.smul_mem _ _ hx

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒜'] in
lemma entryIdeal_baseChange_le (S : Set (GradedProjective 𝒜)) :
    entryIdeal (changeRingObj ψ h.map_mem '' S) ≤
      Submodule.span κ (ψ '' (entryIdeal S : Set A)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨X, hX, rfl⟩, p, q, a, b, rfl⟩
  have ha : a ∈ Submodule.span κ (Set.range ψ) := h.span_range ▸ Submodule.mem_top
  have hb : b ∈ Submodule.span κ (Set.range ψ) := h.span_range ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨b, rfl⟩ := hb
      refine Submodule.subset_span ⟨_, mul_mul_mem_entryIdeal (idem_mem_entryIdeal hX p q) a b, ?_⟩
      rw [map_mul, map_mul]
      rfl
    | zero => simp
    | add b b' _ _ hb hb' => rw [mul_add]; exact add_mem hb hb'
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => simp
  | add a a' _ _ ha ha' => rw [add_mul, add_mul]; exact add_mem ha ha'
  | smul c a _ ha => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c ha

omit [Algebra κ A'] [SetLike.GradedMonoid 𝒜'] in
/-- A sandwiched matrix unit is an endomorphism of the expected degree. -/
lemma sandwich_mem_endPiece (L : GradedProjective 𝒜) {d : ℤ} {p q : L.index} {x : A}
    (hx : x ∈ 𝒜 (L.deg p - L.deg q + d)) :
    L.idem * Matrix.single p q x * L.idem ∈ endPiece L d := by
  refine ⟨fun i j => ?_, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, L.idem_mul_idem],
    by rw [Matrix.mul_assoc, L.idem_mul_idem]⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [Matrix.mul_single_apply_same]
    have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (L.idem_mem i p) hx)
      (L.idem_mem q j)
    convert this using 2
    ring
  · intro r _ hr
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hr, zero_mul]
  · simp

include h in
omit [SetLike.GradedMonoid 𝒜'] in
/-- A change of coefficients keeps a module scalar modulo an ideal. -/
theorem IsScalarModulo.baseChange (htop : ⨆ n, 𝒜 n = ⊤) (hind' : iSupIndep 𝒜')
    {S : Set (GradedProjective 𝒜)} {L : GradedProjective 𝒜}
    (hL : IsScalarModulo (entryIdeal S) L) :
    IsScalarModulo (entryIdeal (changeRingObj ψ h.map_mem '' S)) (changeRingObj ψ h.map_mem L) := by
  intro d hd M hM
  set J := entryIdeal (changeRingObj ψ h.map_mem '' S)
  let E : Matrix L.index L.index A' := L.idem.map ψ
  let M' : Matrix L.index L.index A' := M
  let C : Submodule κ (Matrix L.index L.index A') :=
    { carrier := {N | ∃ a : κ, (d ≠ 0 → a = 0) ∧ ∀ p q, N p q - a • E p q ∈ J}
      add_mem' := fun ⟨a, ha, hN⟩ ⟨a', ha', hN'⟩ =>
        ⟨a + a', fun hd => by rw [ha hd, ha' hd, add_zero], fun p q => by
          rw [Matrix.add_apply, add_smul, add_sub_add_comm]
          exact add_mem (hN p q) (hN' p q)⟩
      zero_mem' := ⟨0, fun _ => rfl, fun p q => by simp⟩
      smul_mem' := fun c _ ⟨a, ha, hN⟩ => ⟨c * a, fun hd => by rw [ha hd, mul_zero], fun p q => by
        rw [Matrix.smul_apply, mul_smul, ← smul_sub]
        exact Submodule.smul_mem _ c (hN p q)⟩ }
  have hE1 : E * M' = M' := hM.2.1
  have hE2 : M' * E = M' := hM.2.2
  suffices h' : M' ∈ C from h'
  rw [show M' = E * M' * E by rw [hE1, hE2]]
  conv in (occs := 1) M' => rw [Matrix.matrix_eq_sum_single M']
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  have hy : M' p q ∈ Submodule.span κ (ψ '' (𝒜 (L.deg p - L.deg q + d) : Set A)) :=
    h.mem_span_image htop hind' (hM.1 p q)
  revert hy
  generalize M' p q = y
  intro hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨a, ha, hN⟩ := hL d hd _ (sandwich_mem_endPiece L (p := p) (q := q) hx)
    refine ⟨f a, fun hd => by rw [ha hd, map_zero], fun r s => ?_⟩
    have := map_mem_entryIdeal h (hN r s)
    rw [map_sub, h.map_smul] at this
    have e : E * Matrix.single p q (ψ x) * E = (L.idem * Matrix.single p q x * L.idem).map ψ := by
      rw [Matrix.map_mul, Matrix.map_mul]
      congr 2
      exact (Matrix.map_single p q x ψ).symm
    rw [e]
    exact this
  | zero => simp
  | add y z _ _ hy hz =>
    rw [Matrix.single_add, Matrix.mul_add, Matrix.add_mul]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [← Matrix.smul_single, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c hy

include h in
omit [SetLike.GradedMonoid 𝒜'] in
/-- A change of coefficients keeps a family stratified. -/
theorem IsStratified.baseChange (htop : ⨆ n, 𝒜 n = ⊤) (hind' : iSupIndep 𝒜') {N : ℕ}
    {M : Fin N → GradedProjective 𝒜} (hM : IsStratified M) :
    IsStratified fun c => changeRingObj ψ h.map_mem (M c) where
  one_mem := by
    have := map_mem_entryIdeal h hM.one_mem
    rw [map_one] at this
    exact entryIdeal_mono (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩) this
  scalar c := by
    have := (hM.scalar c).baseChange h htop hind'
    rwa [Set.image_image] at this

include h in
omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒜'] in
/-- A scalar that kills a layer kills its image. -/
lemma map_mem_layerAnnihilator {N : ℕ} {M : Fin N → GradedProjective 𝒜} {c : Fin N} {a : Λ}
    (ha : a ∈ layerAnnihilator M c) :
    f a ∈ layerAnnihilator (fun c => changeRingObj ψ h.map_mem (M c)) c := fun p q => by
  have := map_mem_entryIdeal h (ha p q)
  rw [h.map_smul, Set.image_image] at this
  exact this

section homogeneous

variable (hint : DirectSum.IsInternal 𝒜)

/-- The component of degree `d`. -/
def homogeneousPart (d : ℤ) : A →ₗ[Λ] A :=
  (𝒜 d).subtype ∘ₗ DirectSum.component Λ ℤ (fun n => 𝒜 n) d ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hint).symm.toLinearMap

omit [SetLike.GradedMonoid 𝒜] in
lemma homogeneousPart_mem (d : ℤ) (x : A) : homogeneousPart hint d x ∈ 𝒜 d := Subtype.coe_prop _

omit [SetLike.GradedMonoid 𝒜] in
lemma homogeneousPart_of_mem {d j : ℤ} {x : A} (hx : x ∈ 𝒜 j) :
    homogeneousPart hint d x = if j = d then x else 0 := by
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hint).symm x =
      DirectSum.lof Λ ℤ (fun n => 𝒜 n) j ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of 𝒜 j ⟨x, hx⟩).symm
  simp only [homogeneousPart, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.component.of]
  split_ifs with hj
  · subst hj; rfl
  · rfl

include hint in
/-- The ideal of a set of modules holds the components of its elements. -/
lemma homogeneousPart_mem_entryIdeal {S : Set (GradedProjective 𝒜)} {x : A} (hx : x ∈ entryIdeal S)
    (d : ℤ) : homogeneousPart hint d x ∈ entryIdeal S := by
  have htop := hint.submodule_iSup_eq_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, p, q, a, b, rfl⟩ := hx
    have ha : a ∈ ⨆ n, 𝒜 n := htop ▸ Submodule.mem_top
    have hb : b ∈ ⨆ n, 𝒜 n := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun a => homogeneousPart hint d (a * X.idem p q * b) ∈ entryIdeal S) ha
      (fun i a ha => ?_) (by simp)
      fun y z hy hz => by rw [add_mul, add_mul, map_add]; exact add_mem hy hz
    refine Submodule.iSup_induction _
      (motive := fun b => homogeneousPart hint d (a * X.idem p q * b) ∈ entryIdeal S) hb
      (fun j b hb => ?_) (by simp) fun y z hy hz => by rw [mul_add, map_add]; exact add_mem hy hz
    rw [homogeneousPart_of_mem hint
      (SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem ha (X.idem_mem p q)) hb)]
    split_ifs
    · exact mul_mul_mem_entryIdeal (idem_mem_entryIdeal hX p q) a b
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

include h hint in
omit [SetLike.GradedMonoid 𝒜'] in
/-- A layer survives when the scalars that kill it go to zero. -/
theorem layerAnnihilator_baseChange_eq_bot {N : ℕ} {M : Fin N → GradedProjective 𝒜}
    (hM : IsStratified M) {c : Fin N} (hc : layerAnnihilator M c ≤ RingHom.ker f) :
    layerAnnihilator (fun c => changeRingObj ψ h.map_mem (M c)) c = ⊥ := by
  set J := entryIdeal (M '' Set.Iio c)
  set E := (M c).idem
  let R (x : Matrix (M c).index (M c).index A) (a : Λ) : Prop :=
    ∀ r s, x r s - a • E r s ∈ J
  have huniq : ∀ {x a a'}, R x a → R x a' → f a = f a' := fun {x a a'} h1 h2 => by
    have hmem : a - a' ∈ layerAnnihilator M c := fun r s => by
      have := sub_mem (h2 r s) (h1 r s)
      rwa [sub_sub_sub_cancel_left, ← sub_smul] at this
    have := hc hmem
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  let T (p q : (M c).index) : A →ₗ[Λ] Matrix (M c).index (M c).index A :=
    { toFun := fun x => E * Matrix.single p q
        (homogeneousPart hint ((M c).deg p - (M c).deg q) x) * E
      map_add' := fun x y => by rw [map_add, Matrix.single_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a x => by
        rw [map_smul, RingHom.id_apply, ← Matrix.smul_single, Matrix.mul_smul, Matrix.smul_mul] }
  have hex : ∀ p q x, ∃ a, R (T p q x) a := fun p q x => by
    obtain ⟨a, -, ha⟩ := hM.scalar c 0 le_rfl (T p q x)
      (sandwich_mem_endPiece (M c) (by rw [add_zero]; exact homogeneousPart_mem hint _ _))
    exact ⟨a, ha⟩
  choose coeff hcoeff using hex
  let g (p q : (M c).index) : A →ₛₗ[f] κ :=
    { toFun := fun x => f (coeff p q x)
      map_add' := fun x y => by
        rw [← map_add]
        refine huniq (hcoeff p q (x + y)) fun r s => ?_
        rw [map_add, Matrix.add_apply, add_smul, add_sub_add_comm]
        exact add_mem (hcoeff p q x r s) (hcoeff p q y r s)
      map_smul' := fun a x => by
        rw [smul_eq_mul, ← map_mul]
        refine huniq (hcoeff p q (a • x)) fun r s => ?_
        rw [map_smul, Matrix.smul_apply, mul_smul, ← smul_sub]
        exact Submodule.smul_mem _ a (hcoeff p q x r s) }
  choose G hG using fun p q => h.exists_extension (g p q)
  have hone : ∑ p, ∑ q, g p q (E p q) = 1 := by
    show ∑ p, ∑ q, f (coeff p q (E p q)) = 1
    simp only [← map_sum]
    rw [← f.map_one]
    refine huniq (x := ∑ p, ∑ q, T p q (E p q)) (fun r s => ?_) fun r s => ?_
    · simp only [Matrix.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact sum_mem fun p _ => sum_mem fun q _ => hcoeff p q _ r s
    · have e : ∑ p, ∑ q, T p q (E p q) = E := by
        have e' : ∀ p q, T p q (E p q) = E * Matrix.single p q (E p q) * E := fun p q => by
          show E * Matrix.single p q _ * E = _
          rw [homogeneousPart_of_mem hint ((M c).idem_mem p q), if_pos rfl]
        simp only [e', ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.matrix_eq_sum_single]
        rw [(M c).idem_mul_idem, (M c).idem_mul_idem]
      rw [e, one_smul, sub_self]
      exact zero_mem _
  refine eq_bot_iff.2 fun b hb => (Submodule.mem_bot κ).2 ?_
  have hJ : ∀ p q, ∀ y ∈ Submodule.span κ (ψ '' (J : Set A)), G p q y = 0 := by
    intro p q y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hG]
      show f (coeff p q x) = 0
      rw [← map_zero f]
      refine huniq (hcoeff p q x) fun r s => ?_
      rw [zero_smul, sub_zero]
      refine mul_matrix_mul_mem_entryIdeal (fun i j => ?_) _ _ r s
      by_cases hij : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := hij
        rw [Matrix.single_apply_same]
        exact homogeneousPart_mem_entryIdeal hint hx _
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ hij]
        exact zero_mem _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  have hterm : ∀ p q, b * g p q (E p q) = 0 := fun p q => by
    rw [← hG, ← smul_eq_mul, ← map_smul]
    refine hJ p q _ (entryIdeal_baseChange_le h _ ?_)
    rw [Set.image_image]
    exact hb p q
  rw [← mul_one b, ← hone, Finset.mul_sum]
  exact Finset.sum_eq_zero fun p _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun q _ => hterm p q

include h hint in
omit [SetLike.GradedMonoid 𝒜'] in
/-- Over a field, the layers that survive are those whose killing scalars go to zero. -/
theorem layerAnnihilator_baseChange_eq_bot_iff {N : ℕ} {M : Fin N → GradedProjective 𝒜}
    (hM : IsStratified M) {c : Fin N} :
    layerAnnihilator (fun c => changeRingObj ψ h.map_mem (M c)) c = ⊥ ↔
      layerAnnihilator M c ≤ RingHom.ker f :=
  ⟨fun hb _ ha => (Submodule.mem_bot κ).1 (hb ▸ map_mem_layerAnnihilator h ha),
    layerAnnihilator_baseChange_eq_bot h hint hM⟩

end homogeneous

omit [SetLike.GradedMonoid 𝒜] in
/-- Over a domain, if at every prime the same number of layers survives, then each layer is killed
by no scalar or by all. -/
theorem layerAnnihilator_eq_bot_or_eq_top [IsDomain Λ] {N : ℕ} {M : Fin N → GradedProjective 𝒜}
    {n : ℕ} (hcard : ∀ p : Ideal Λ, p.IsPrime →
      (Finset.univ.filter fun c => layerAnnihilator M c ≤ p).card = n) (c : Fin N) :
    layerAnnihilator M c = ⊥ ∨ layerAnnihilator M c = ⊤ := by
  refine or_iff_not_imp_right.2 fun hc => ?_
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal _ hc
  have e : (Finset.univ.filter fun c => layerAnnihilator M c ≤ (⊥ : Ideal Λ)) =
      Finset.univ.filter fun c => layerAnnihilator M c ≤ m :=
    Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ fun _ _ h => h.trans bot_le)
      (by rw [hcard m hm.isPrime, hcard ⊥ Ideal.isPrime_bot])
  have hmem : c ∈ Finset.univ.filter fun c => layerAnnihilator M c ≤ (⊥ : Ideal Λ) :=
    e ▸ Finset.mem_filter.2 ⟨Finset.mem_univ c, hcm⟩
  exact le_bot_iff.1 (Finset.mem_filter.1 hmem).2

end Canon.GradedProjective

end
