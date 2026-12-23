import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tensors of matchings

Let the finite set `L` of legs be coloured by `c : L → G` and let every colour `g` have a
dimension `n g`. A matching of the legs gives the tensor in `⊗ l, ℂ ^ n (c l)` which is the
product of the standard pairings, an invariant of the orthogonal groups. The span of these
tensors carries a non-degenerate pairing, and the contraction of a matching tensor along disjoint
pairs of legs is a multiple of a matching tensor.

## Main results

* `TensorReconstruction.eq_zero_of_mem_matchSpan`: the pairing is non-degenerate on the span.
* `TensorReconstruction.exists_mem_matchSpan_pairing_eq`: numbers on the matchings that respect
  the linear relations of their tensors are the pairings with an element of the span.
* `TensorReconstruction.exists_contract_matchTensor_eq`: the contraction of a matching tensor.
-/

noncomputable section

open scoped ComplexConjugate

namespace TensorReconstruction

variable {G : Type*} (n : G → ℕ) {L : Type*}

/-- The positions of the coordinates of `⊗ l, ℂ ^ n (c l)`. -/
abbrev Index (c : L → G) : Type _ := (l : L) → Fin (n (c l))

/-- A perfect matching of the legs that respects the colours. -/
structure IsMatching (c : L → G) (p : L → L) : Prop where
  involutive : Function.Involutive p
  apply_ne : ∀ l, p l ≠ l
  colour : ∀ l, c (p l) = c l

variable {n} {c : L → G}

open Classical in
/-- The tensor of a matching. -/
def matchTensor (n : G → ℕ) (c : L → G) (p : L → L) : Index n c → ℂ :=
  fun J => if ∀ l, (J (p l)).val = (J l).val then 1 else 0

/-- The tensor of a matching is real. -/
theorem conj_matchTensor (p : L → L) (J : Index n c) :
    conj (matchTensor n c p J) = matchTensor n c p J := by
  unfold matchTensor
  split_ifs <;> simp

/-- The span of the tensors of the matchings. -/
def matchSpan (n : G → ℕ) (c : L → G) : Submodule ℂ (Index n c → ℂ) :=
  Submodule.span ℂ (Set.range fun p : {p // IsMatching c p} => matchTensor n c p)

/-- The tensor of a matching lies in their span. -/
theorem matchTensor_mem_matchSpan {p : L → L} (hp : IsMatching c p) :
    matchTensor n c p ∈ matchSpan n c :=
  Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩

/-- The span of the tensors of matchings is closed under conjugation. -/
theorem conj_mem_matchSpan {y : Index n c → ℂ} (hy : y ∈ matchSpan n c) :
    (fun J => conj (y J)) ∈ matchSpan n c := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    simpa only [conj_matchTensor] using matchTensor_mem_matchSpan p.2
  | zero =>
    rw [show (fun J : Index n c => conj ((0 : Index n c → ℂ) J)) = 0 from funext fun _ =>
        map_zero _]
    exact zero_mem _
  | add x z _ _ hx hz =>
    rw [show (fun J : Index n c => conj ((x + z) J)) = (fun J => conj (x J)) + fun J => conj (z J)
      from funext fun _ => map_add _ _ _]
    exact add_mem hx hz
  | smul r x _ hx =>
    rw [show (fun J : Index n c => conj ((r • x) J)) = conj r • fun J => conj (x J)
      from funext fun _ => map_mul _ _ _]
    exact Submodule.smul_mem _ _ hx

variable [Fintype L] [DecidableEq L]

/-- The pairing of two tensors, bilinear over `ℂ`. -/
def pairing (n : G → ℕ) (c : L → G) :
    (Index n c → ℂ) →ₗ[ℂ] (Index n c → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ∑ J, x J * y J)
    (fun _ _ _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- The pairing of two tensors is the sum of the products of their coordinates. -/
theorem pairing_apply (x y : Index n c → ℂ) : pairing n c x y = ∑ J, x J * y J := rfl

/-- An element of the span whose pairings with the matchings vanish is zero. -/
theorem eq_zero_of_mem_matchSpan {y : Index n c → ℂ} (hy : y ∈ matchSpan n c)
    (h : ∀ p, IsMatching c p → pairing n c (matchTensor n c p) y = 0) : y = 0 := by
  have hle : matchSpan n c ≤ LinearMap.ker ((pairing n c).flip y) :=
    Submodule.span_le.2 fun x ⟨p, hp⟩ => hp ▸ h p p.2
  have h0 : pairing n c (fun J => conj (y J)) y = 0 := hle (conj_mem_matchSpan hy)
  rw [pairing_apply] at h0
  have h1 : ∑ J, Complex.normSq (y J) = 0 := by
    have := congrArg Complex.re h0
    simpa [← Complex.normSq_eq_conj_mul_self] using this
  funext J
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun J _ => Complex.normSq_nonneg _).1 h1 J
      (Finset.mem_univ J))

/-- Two elements of the span with the same pairings with the matchings are equal. -/
theorem eq_of_mem_matchSpan {x y : Index n c → ℂ} (hx : x ∈ matchSpan n c)
    (hy : y ∈ matchSpan n c) (h : ∀ p, IsMatching c p →
      pairing n c (matchTensor n c p) x = pairing n c (matchTensor n c p) y) : x = y :=
  sub_eq_zero.1 <| eq_zero_of_mem_matchSpan (sub_mem hx hy) fun p hp => by
    rw [map_sub, h p hp, sub_self]

/-- Numbers on the matchings that respect the relations of their tensors are the pairings with an
element of the span. -/
theorem exists_mem_matchSpan_pairing_eq [Fintype {p // IsMatching c p}]
    (φ : {p // IsMatching c p} → ℂ)
    (hφ : ∀ a : {p // IsMatching c p} → ℂ,
      ∑ p, a p • matchTensor n c p.1 = 0 → ∑ p, a p * φ p = 0) :
    ∃ u ∈ matchSpan n c, ∀ p, pairing n c (matchTensor n c p.1) u = φ p := by
  classical
  let e : {p // IsMatching c p} → matchSpan n c := fun p => ⟨_, matchTensor_mem_matchSpan p.2⟩
  let M : ({p // IsMatching c p} → ℂ) →ₗ[ℂ] matchSpan n c := Fintype.linearCombination ℂ e
  let F : ({p // IsMatching c p} → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ φ
  have hsurj : LinearMap.range M = ⊤ := by
    rw [Fintype.range_linearCombination]
    refine eq_top_iff.2 ?_
    rintro ⟨y, hy⟩ -
    have hmap : (Submodule.span ℂ (Set.range e)).map (matchSpan n c).subtype = matchSpan n c := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    obtain ⟨z, hz, hzy⟩ := hmap.ge hy
    rwa [show (⟨y, hy⟩ : matchSpan n c) = z from Subtype.ext hzy.symm]
  have hker : LinearMap.ker M ≤ LinearMap.ker F := fun a ha => by
    have h1 := congrArg (matchSpan n c).subtype (LinearMap.mem_ker.1 ha)
    simp only [M, Fintype.linearCombination_apply, map_sum, map_smul, map_zero] at h1
    simpa [F, Fintype.linearCombination_apply] using hφ a h1
  obtain ⟨f, hf⟩ : ∃ f : matchSpan n c →ₗ[ℂ] ℂ, f ∘ₗ M = F :=
    ⟨(LinearMap.ker M).liftQ F hker ∘ₗ (LinearMap.quotKerEquivOfSurjective M
      (LinearMap.range_eq_top.1 hsurj)).symm.toLinearMap, LinearMap.ext fun a => by
      have : (LinearMap.quotKerEquivOfSurjective M (LinearMap.range_eq_top.1 hsurj)).symm (M a) =
          Submodule.Quotient.mk a := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp [this]⟩
  let Ψ : matchSpan n c →ₗ[ℂ] Module.Dual ℂ (matchSpan n c) :=
    ((pairing n c).flip.compl₁₂ (matchSpan n c).subtype (matchSpan n c).subtype)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact Subtype.ext (eq_zero_of_mem_matchSpan y.2 fun p hp =>
      LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨_, matchTensor_mem_matchSpan hp⟩)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj f
  refine ⟨u, u.2, fun p => ?_⟩
  have hp := LinearMap.congr_fun hf (Pi.single p 1)
  simp only [LinearMap.comp_apply, M, F, Fintype.linearCombination_apply_single, one_smul,
    smul_eq_mul, one_mul] at hp
  rw [← hp, ← hu]
  rfl

variable {K : Type*}

open Classical in
/-- The contraction along the pairs of the involution `p`; the legs `o k` stay. -/
def contract (n : G → ℕ) (c : L → G) (k : K → G) (o : K → L) (p : L → L) :
    (Index n c → ℂ) →ₗ[ℂ] (Index n k → ℂ) where
  toFun x I :=
    ∑ J, if (∀ l, (J (p l)).val = (J l).val) ∧ (∀ i, (J (o i)).val = (I i).val) then x J else 0
  map_add' x y := funext fun I => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J _ => by split_ifs <;> simp
  map_smul' r x := funext fun I => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]

/-- The positions that are constant on the pairs of `p` and of `π` with given values at the legs
that stay. -/
abbrev Compatible (n : G → ℕ) (c : L → G) {k : K → G} (o : K → L) (p π : L → L) (I : Index n k) :
    Type _ :=
  {J : Index n c // (∀ l, (J (p l)).val = (J l).val) ∧ (∀ i, (J (o i)).val = (I i).val) ∧
    ∀ l, (J (π l)).val = (J l).val}

open Classical in
/-- The contraction of the tensor of a matching counts the compatible indices. -/
theorem contract_matchTensor {κ : K → G} (o : K → L) (p π : L → L) (I : Index n κ) :
    contract n c κ o p (matchTensor n c π) I = Fintype.card (Compatible n c o p π I) := by
  show (∑ J, if (∀ l, (J (p l)).val = (J l).val) ∧ (∀ k, (J (o k)).val = (I k).val) then
    matchTensor n c π J else 0) = _
  rw [Fintype.card_subtype, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold matchTensor
  split_ifs <;> first | rfl | tauto

open Classical in
/-- **The contraction of a matching tensor is a multiple of a matching tensor.** -/
theorem exists_contract_matchTensor_eq {κ : K → G} {o : K → L} (ho : Function.Injective o)
    (hκ : ∀ i, c (o i) = κ i) {p : L → L} (hp : Function.Involutive p) (hpc : ∀ l, c (p l) = c l)
    (hfix : ∀ l, p l = l ↔ l ∈ Set.range o) {π : L → L} (hπ : IsMatching c π) :
    ∃ (ρ : K → K) (s : ℂ), IsMatching κ ρ ∧
      contract n c κ o p (matchTensor n c π) = s • matchTensor n κ ρ := by
  induction hm : Fintype.card L using Nat.strong_induction_on generalizing L with
  | h m ih => ?_
  subst hm
  by_cases hall : ∀ l, p l = l
  · let e : K ≃ L := Equiv.ofBijective o ⟨ho, fun l => (hfix l).1 (hall l)⟩
    have he : ∀ k, o k = e k := fun _ => rfl
    refine ⟨e.symm ∘ π ∘ e, 1, ⟨fun k => by simp [hπ.involutive (e k)], fun k h => ?_,
      fun k => ?_⟩, funext fun I => ?_⟩
    · exact hπ.apply_ne (e k) ((Equiv.symm_apply_eq e).1 h)
    · rw [← hκ, ← hκ, he, he, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        hπ.colour]
    · rw [contract_matchTensor, one_smul]
      unfold matchTensor
      have hsub : Subsingleton (Compatible n c o p π I) := ⟨fun J J' => Subtype.ext <| funext
        fun l => by
          obtain ⟨k, rfl⟩ := (hfix l).1 (hall l)
          exact Fin.ext ((J.2.2.1 k).trans (J'.2.2.1 k).symm)⟩
      split_ifs with hI
      · let J₀ : Index n c := fun l =>
          Fin.cast (congrArg n ((hκ _).symm.trans (congrArg c (e.apply_symm_apply l)))) (I (e.symm
              l))
        have hJ₀ : ∀ k, (J₀ (o k)).val = (I k).val := fun k => by
          show (I (e.symm (e k))).val = (I k).val
          rw [e.symm_apply_apply]
        have : Nonempty (Compatible n c o p π I) := ⟨⟨J₀, fun l => by rw [hall l], hJ₀, fun l => by
          have h1 := hI (e.symm l)
          exact (congrArg (fun x => (I (e.symm (π x))).val) (e.apply_symm_apply l)).symm.trans h1⟩⟩
        have := uniqueOfSubsingleton (Classical.arbitrary (Compatible n c o p π I))
        rw [Fintype.card_unique, Nat.cast_one]
      · have : IsEmpty (Compatible n c o p π I) := ⟨fun ⟨J, _, hJo, hJπ⟩ => hI fun k => by
          rw [← hJo, ← hJo]
          exact (congrArg (fun x => (J x).val) (e.apply_symm_apply (π (e k)))).trans (hJπ (e k))⟩
        rw [Fintype.card_eq_zero, Nat.cast_zero]
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  set b := p a with hb
  have hpb : p b = a := hp a
  have hP : ∀ l, l ≠ a ∧ l ≠ b → p l ≠ a ∧ p l ≠ b := fun l h =>
    ⟨fun e => h.2 (by rw [hb, ← e, hp]), fun e => h.1 (hp.injective e)⟩
  let π' : L → L := fun l => if π l = a then π b else if π l = b then π a else π l
  have hab : π a = b ↔ π b = a := ⟨fun e => by rw [← e, hπ.involutive],
    fun e => by rw [← e, hπ.involutive]⟩
  have hπ'mem : ∀ l, l ≠ a ∧ l ≠ b → π' l ≠ a ∧ π' l ≠ b := fun l h => by
    simp only [π']
    split_ifs with h1 h2
    · refine ⟨fun e => ?_, hπ.apply_ne b⟩
      exact h.2 (by rw [← hπ.involutive l, h1, hab.2 e])
    · refine ⟨hπ.apply_ne a, fun e => ?_⟩
      exact h.1 (by rw [← hπ.involutive l, h2, hab.1 e])
    · exact ⟨h1, h2⟩
  have hπ'c : ∀ l, c (π' l) = c l := fun l => by
    simp only [π']
    split_ifs with h1 h2
    · rw [hπ.colour, ← hπ.colour l, h1, hb, hpc]
    · rw [hπ.colour, ← hπ.colour l, h2, hb, hpc]
    · exact hπ.colour l
  have hoL : ∀ k, o k ≠ a ∧ o k ≠ b := fun k => by
    have h := (hfix (o k)).2 ⟨k, rfl⟩
    exact ⟨fun e => ha (by rw [e] at h; exact h), fun e => ha (by rw [e, hpb] at h; exact h.symm)⟩
  let L' := {l : L // l ≠ a ∧ l ≠ b}
  let c' : L' → G := fun l => c l.1
  let o' : K → L' := fun k => ⟨o k, hoL k⟩
  let p' : L' → L' := fun l => ⟨p l.1, hP l.1 l.2⟩
  let q : L' → L' := fun l => ⟨π' l.1, hπ'mem l.1 l.2⟩
  have hq : IsMatching c' q := by
    refine ⟨fun l => Subtype.ext ?_, fun l e => ?_, fun l => hπ'c l.1⟩
    · show π' (π' l.1) = l.1
      obtain ⟨l, hla, hlb⟩ := l
      have hI := hπ.involutive
      simp only [π']
      by_cases h1 : π l = a
      · have hba : π b ≠ a := fun e => hlb (by rw [← hI l, h1, hab.2 e])
        rw [if_pos h1, hI b, if_neg fun e : b = a => ha e, if_pos rfl, ← h1, hI]
      · by_cases h2 : π l = b
        · rw [if_neg h1, if_pos h2, hI a, if_pos rfl, ← h2, hI]
        · rw [if_neg h1, if_neg h2, hI l, if_neg hla, if_neg hlb]
    · obtain ⟨l, hla, hlb⟩ := l
      have e' : π' l = l := congrArg Subtype.val e
      simp only [π'] at e'
      have hne : a ≠ b := fun h => ha h.symm
      split_ifs at e' with h1 h2
      · rw [← e', hπ.involutive] at h1
        exact hne h1.symm
      · rw [← e', hπ.involutive] at h2
        exact hne h2
      · exact hπ.apply_ne _ e'
  have hcard : Fintype.card L' < Fintype.card L :=
    Fintype.card_subtype_lt (x := a) (by simp)
  obtain ⟨ρ, s, hρ, heq⟩ := ih _ hcard (c := c') (o := o')
    (fun k k' e => ho (congrArg Subtype.val e)) (fun i => hκ i) (p := p') (fun l =>
        Subtype.ext (hp l.1))
    (fun l => hpc l.1)
    (fun l => ⟨fun e => (hfix l.1).1 (congrArg Subtype.val e) |>.imp fun k hk => Subtype.ext hk,
      fun ⟨k, hk⟩ => Subtype.ext ((hfix l.1).2 ⟨k, congrArg Subtype.val hk⟩)⟩) hq rfl
  refine ⟨ρ, (if π a = b then (n (c a) : ℂ) else 1) * s, hρ, funext fun I => ?_⟩
  have hrec := congrFun heq I
  rw [contract_matchTensor] at hrec
  have hcab : c b = c a := hpc a
  have key : ∀ (J : Index n c) (l : L), (∀ l, (J (p l)).val = (J l).val) →
      (∀ l, (J (π l)).val = (J l).val) → (J (π' l)).val = (J l).val := fun J l hJp hJπ => by
    by_cases h1 : π l = a
    · rw [show π' l = π b from if_pos h1, hJπ, hb, hJp, ← hJπ l, h1]
    · by_cases h2 : π l = b
      · rw [show π' l = π a from (if_neg h1).trans (if_pos h2), hJπ, ← hJp a, ← hb, ← hJπ l, h2]
      · rw [show π' l = π l from (if_neg h1).trans (if_neg h2)]
        exact hJπ l
  let res : Compatible n c o p π I → Compatible n c' o' p' q I := fun J =>
    ⟨fun l => J.1 l.1, fun l => J.2.1 l.1, J.2.2.1, fun l => key J.1 l.1 J.2.1 J.2.2.2⟩
  let ext : Index n c' → Fin (n (c a)) → Index n c := fun J x l =>
    if h : l ≠ a ∧ l ≠ b then J ⟨l, h⟩
    else Fin.cast (congrArg n (by rcases not_and_or.1 h with e | e <;> simp at e <;> simp [e,
        hcab]))
      x
  have hext : ∀ J x l (h : l ≠ a ∧ l ≠ b), (ext J x l).val = (J ⟨l, h⟩).val := fun J x l h => by
    simp [ext, h]
  have hexta : ∀ J x l, ¬(l ≠ a ∧ l ≠ b) → (ext J x l).val = x.val := fun J x l h => by
    simp [ext, h]
  have hextp : ∀ J x, (∀ l, (J (p' l)).val = (J l).val) →
      ∀ l, (ext J x (p l)).val = (ext J x l).val := fun J x hJp l => by
    by_cases h : l ≠ a ∧ l ≠ b
    · rw [hext J x l h, hext J x _ (hP l h)]
      exact hJp ⟨l, h⟩
    · rw [hexta J x l h, hexta J x]
      rcases not_and_or.1 h with e | e <;> simp only [ne_eq, not_not] at e <;> subst e
      · simp [hb]
      · simp [hpb]
  rw [contract_matchTensor, Pi.smul_apply, smul_eq_mul, mul_assoc,
    show s * matchTensor n κ ρ I = (Fintype.card (Compatible n c' o' p' q I) : ℂ) from
      hrec.symm ▸ rfl]
  by_cases hc : π a = b
  · rw [if_pos hc, ← Fintype.card_fin (n (c a)), ← Nat.cast_mul, ← Fintype.card_prod]
    have hcb := hab.1 hc
    refine congrArg Nat.cast (Fintype.card_congr ⟨fun J => (J.1 a, res J), fun xJ =>
      ⟨ext xJ.2.1 xJ.1, hextp _ _ xJ.2.2.1, fun k => ?_, fun l => ?_⟩,
      fun J => ?_, fun xJ => ?_⟩)
    · rw [hext _ _ _ (hoL k)]
      exact xJ.2.2.2.1 k
    · by_cases h : l ≠ a ∧ l ≠ b
      · have h' : π l ≠ a ∧ π l ≠ b :=
          ⟨fun e => h.2 (by rw [← hπ.involutive l, e, hc]),
            fun e => h.1 (by rw [← hπ.involutive l, e, hcb])⟩
        rw [hext _ _ l h, hext _ _ _ h']
        have := xJ.2.2.2.2 ⟨l, h⟩
        have e : q ⟨l, h⟩ = ⟨π l, h'⟩ :=
          Subtype.ext ((if_neg h'.1).trans (if_neg h'.2))
        rwa [e] at this
      · rw [hexta _ _ l h, hexta]
        rcases not_and_or.1 h with e | e <;> simp only [ne_eq, not_not] at e <;> subst e
        · simp [hc]
        · simp [hcb]
    · refine Subtype.ext (funext fun l => Fin.ext ?_)
      by_cases h : l ≠ a ∧ l ≠ b
      · exact hext _ _ l h
      · show (ext _ (J.1 a) l).val = _
        rw [hexta _ _ l h]
        rcases not_and_or.1 h with e | e <;> simp only [ne_eq, not_not] at e <;> subst e
        · rfl
        · exact (J.2.1 a).symm
    · refine Prod.ext (Fin.ext ?_) (Subtype.ext (funext fun l => Fin.ext (hext _ _ l.1 l.2)))
      exact hexta _ _ a (by simp)
  · rw [if_neg hc, one_mul]
    have hcb : π b ≠ a := fun e => hc (hab.2 e)
    have hA : π a ≠ a ∧ π a ≠ b := ⟨hπ.apply_ne a, hc⟩
    have hB : π b ≠ a ∧ π b ≠ b := ⟨hcb, hπ.apply_ne b⟩
    let x : Index n c' → Fin (n (c a)) := fun J =>
      Fin.cast (congrArg n (hπ.colour a)) (J ⟨π a, hA⟩)
    refine congrArg Nat.cast (Fintype.card_congr ⟨res, fun J =>
      ⟨ext J.1 (x J.1), hextp _ _ J.2.1, fun k => ?_, fun l => ?_⟩,
      fun J => ?_, fun J => Subtype.ext (funext fun l => Fin.ext (hext _ _ l.1 l.2))⟩)
    · rw [hext _ _ _ (hoL k)]
      exact J.2.2.1 k
    · have hq' := fun (l : L') => J.2.2.2 l
      have hBA : (J.1 ⟨π b, hB⟩).val = (J.1 ⟨π a, hA⟩).val := by
        have := hq' ⟨π a, hA⟩
        have e : q ⟨π a, hA⟩ = ⟨π b, hB⟩ := Subtype.ext (by simp [q, π', hπ.involutive a])
        rwa [e] at this
      by_cases h : l ≠ a ∧ l ≠ b
      · by_cases h1 : π l = a
        · rw [hext _ _ l h, h1, hexta _ _ a (by simp)]
          have e : l = π a := by rw [← h1, hπ.involutive]
          subst e
          rfl
        · by_cases h2 : π l = b
          · rw [hext _ _ l h, h2, hexta _ _ b (by simp)]
            have e : l = π b := by rw [← h2, hπ.involutive]
            subst e
            exact hBA.symm
          · rw [hext _ _ l h, hext _ _ _ ⟨h1, h2⟩]
            have := hq' ⟨l, h⟩
            have e : q ⟨l, h⟩ = ⟨π l, h1, h2⟩ := Subtype.ext ((if_neg h1).trans (if_neg h2))
            rwa [e] at this
      · rw [hexta _ _ l h]
        rcases not_and_or.1 h with e | e <;> simp only [ne_eq, not_not] at e <;> subst e
        · rw [hext _ _ _ hA]
          rfl
        · rw [hext _ _ _ hB, hBA]
          rfl
    · refine Subtype.ext (funext fun l => Fin.ext ?_)
      by_cases h : l ≠ a ∧ l ≠ b
      · exact hext _ _ l h
      · show (ext _ _ l).val = _
        rw [hexta _ _ l h]
        rcases not_and_or.1 h with e | e <;> simp only [ne_eq, not_not] at e <;> subst e
        · exact J.2.2.2 _
        · exact (J.2.2.2 a).trans (J.2.1 a).symm

/-- The contraction maps the span of the matchings into the span of the matchings. -/
theorem contract_mem_matchSpan {κ : K → G} {o : K → L} (ho : Function.Injective o)
    (hκ : ∀ i, c (o i) = κ i) {p : L → L} (hp : Function.Involutive p) (hpc : ∀ l, c (p l) = c l)
    (hfix : ∀ l, p l = l ↔ l ∈ Set.range o) {x : Index n c → ℂ} (hx : x ∈ matchSpan n c) :
    contract n c κ o p x ∈ matchSpan n κ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    obtain ⟨ρ, s, hρ, h⟩ := exists_contract_matchTensor_eq (n := n) ho hκ hp hpc hfix π.2
    show contract n c κ o p (matchTensor n c π.1) ∈ _
    rw [h]
    exact Submodule.smul_mem _ _ (matchTensor_mem_matchSpan hρ)
  | zero => rw [map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

open Classical in
/-- The adjoint of the contraction glues a matching of the legs that stay to the pairs. -/
theorem pairing_matchTensor_contract {κ : K → G} [Fintype K] [DecidableEq K] {o : K → L}
    (hκ : ∀ i, c (o i) = κ i) {p π : L → L} {ρ : K → K}
    (ho : ∀ i, π (o i) = o (ρ i)) (hoff : ∀ l, l ∉ Set.range o → π l = p l)
    (hfix : ∀ i, p (o i) = o i) (x : Index n c → ℂ) :
    pairing n κ (matchTensor n κ ρ) (contract n c κ o p x) =
      pairing n c (matchTensor n c π) x := by
  rw [pairing_apply, pairing_apply]
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  let I₀ : Index n κ := fun i => Fin.cast (congrArg n (hκ i)) (J (o i))
  have hI₀ : ∀ i, (J (o i)).val = (I₀ i).val := fun _ => rfl
  rw [Finset.sum_eq_single I₀ (fun I _ hI => by
    rw [if_neg fun h => hI (funext fun i => Fin.ext ((h.2 i).symm.trans (hI₀ i))), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  unfold matchTensor
  by_cases h : ∀ l, (J (π l)).val = (J l).val
  · have hp : ∀ l, (J (p l)).val = (J l).val := fun l => by
      by_cases hl : l ∈ Set.range o
      · obtain ⟨i, rfl⟩ := hl
        rw [hfix]
      · rw [← hoff l hl]
        exact h l
    have hρ : ∀ i, (I₀ (ρ i)).val = (I₀ i).val := fun i => by rw [← hI₀, ← hI₀, ← ho, h]
    rw [if_pos h, if_pos hρ, if_pos ⟨hp, hI₀⟩]
  · rw [if_neg h, zero_mul]
    by_cases hp : ∀ l, (J (p l)).val = (J l).val
    · rw [if_neg (fun hρ => h fun l => ?_), zero_mul]
      by_cases hl : l ∈ Set.range o
      · obtain ⟨i, rfl⟩ := hl
        rw [ho, hI₀, hI₀]
        exact hρ i
      · rw [hoff l hl]
        exact hp l
    · rw [if_neg fun h' : (∀ l, (J (p l)).val = (J l).val) ∧ _ => hp h'.1, mul_zero]

end TensorReconstruction

end
