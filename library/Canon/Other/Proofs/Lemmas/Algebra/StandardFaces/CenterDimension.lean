import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.ExponentCenter
import Canon.Other.Proofs.Lemmas.Algebra.Center.PrimeRing
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.FaceExponent
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Leading

/-!
# The centre and the rank over it of an algebra over a threaded domain

Let an algebra with data of a shape be threaded with factor `N` over a central commutative domain.
Suppose given central members `∂ⱼ` that add to every standard element and are independent modulo
`N`, and commuting members `γᵢ` with standard sum, each in the cubic relation with parameter of
order at least `nᵢ` with a partner that commutes with the others, where
`N ^ dim = N ^ p * (∏ nᵢ) ^ 2`. Then the rank over the centre is `(∏ nᵢ) ^ 2`. When the monoid is
saturated at the `∂ⱼ`, the centre is generated
by the domain and the `∂ⱼ`.

## Main results

* `Canon.StandardFaces.Data.rankOverCenter_eq_prod`
* `Canon.StandardFaces.Data.center_eq_adjoin`
-/

noncomputable section

open Finset

namespace Canon.StandardFaces.Data

variable {ι : Type*} {S : Shape ι} {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : Data S k A)

/-- The only member of largest weight in the expansion of `x` is at `s`. -/
def TopAt (x : A) (s : ι → ℕ) : Prop :=
  D.deg x = (S.weight s : WithBot ℕ) ∧ (∃ h : s ∈ S.L, D.basis.repr x ⟨s, h⟩ ≠ 0) ∧
    ∀ z : S.L, S.weight z = S.weight s → D.basis.repr x z ≠ 0 → (z : ι → ℕ) = s

variable {D}

/-- A basis element has its own exponent as top. -/
lemma topAt_basis (s : S.L) : D.TopAt (D.basis s) s :=
  ⟨D.deg_basis s, ⟨s.2, by simp⟩, fun z _ hz => by
    rw [D.basis.repr_self, Finsupp.single_apply_ne_zero] at hz
    rw [hz.1]⟩

/-- Tops add when the sum is standard. -/
theorem TopAt.mul {x y : A} {s t : ι → ℕ} (hx : D.TopAt x s) (hy : D.TopAt y t)
    (hst : s + t ∈ S.L) : D.TopAt (x * y) (s + t) := by
  classical
  obtain ⟨hxd, ⟨hs, hxs⟩, hxu⟩ := hx
  obtain ⟨hyd, ⟨ht, hyt⟩, hyu⟩ := hy
  have hval : D.basis.repr (x * y) ⟨s + t, hst⟩ ≠ 0 := by
    have hsm : (⟨s, hs⟩ : S.L) ∈
        (D.basis.repr x).support.filter fun z : S.L => S.weight z = S.weight s :=
      mem_filter.2 ⟨Finsupp.mem_support_iff.2 hxs, rfl⟩
    have htm : (⟨t, ht⟩ : S.L) ∈
        (D.basis.repr y).support.filter fun z : S.L => S.weight z = S.weight t :=
      mem_filter.2 ⟨Finsupp.mem_support_iff.2 hyt, rfl⟩
    rw [D.repr_mul_eq_top hxd.le hyd.le ⟨s + t, hst⟩ (map_add ..),
      sum_eq_single_of_mem _ hsm, sum_eq_single_of_mem _ htm, if_pos rfl]
    · exact mul_ne_zero (mul_ne_zero hxs hyt) (D.twist_ne_zero _ _)
    · exact fun z hz hne => absurd (Subtype.ext (hyu z (mem_filter.1 hz).2
        (Finsupp.mem_support_iff.1 (mem_filter.1 hz).1))) hne
    · exact fun z hz hne => absurd (Subtype.ext (hxu z (mem_filter.1 hz).2
        (Finsupp.mem_support_iff.1 (mem_filter.1 hz).1))) hne
  refine ⟨le_antisymm ?_ (D.le_deg hval), ⟨hst, hval⟩, fun z hz hz' => ?_⟩
  · rw [map_add, Nat.cast_add, ← hxd, ← hyd]
    exact D.deg_mul_le x y
  · obtain ⟨a, b, ha, hb, ha', hb', e⟩ := D.exists_add_eq_of_repr_mul_ne_zero hxd.le hyd.le
      (hz.trans (map_add ..)) hz'
    rw [← e, hxu a ha ha', hyu b hb hb']

/-- A central product of powers has the sum of the multiples as top, inside a standard monoid. -/
theorem topAt_center_prod_pow {F : Finset (ι → ℕ)} (hF : S.IsStandard F) {σ : Type*}
    (d : σ → S.L) (hdF : ∀ j, (d j : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hd : ∀ j, D.basis (d j) ∈ Subring.center A) (r : σ → ℕ) (T : Finset σ) :
    D.TopAt ((∏ j ∈ T, (⟨D.basis (d j), hd j⟩ : Subring.center A) ^ r j : Subring.center A) : A)
      (∑ j ∈ T, r j • (d j : ι → ℕ)) := by
  classical
  have h1 : D.TopAt (1 : A) 0 := D.basis_zero ▸ topAt_basis ⟨0, S.zero_std⟩
  induction T using Finset.induction_on with
  | empty => simpa using h1
  | insert j T hj ih =>
    rw [prod_insert hj, sum_insert hj, Subring.coe_mul, SubmonoidClass.coe_pow]
    refine TopAt.mul ?_ ih (hF.mem (add_mem (nsmul_mem (hdF j) _)
      (sum_mem fun i _ => nsmul_mem (hdF i) _)))
    induction r j with
    | zero => simpa using h1
    | succ m ihm =>
      rw [pow_succ, succ_nsmul]
      exact TopAt.mul ihm (topAt_basis (d j)) (hF.mem (add_mem (nsmul_mem (hdF j) _) (hdF j)))

/-- An element that is a non-zero multiple of a basis member up to lower weight has the exponent of
that member as top. -/
theorem topAt_of_deg_sub_lt {x : A} {u : k} (hu : u ≠ 0) {s : S.L}
    (h : D.deg (x - u • D.basis s) < (S.weight s : WithBot ℕ)) : D.TopAt x s := by
  classical
  have hsub : ∀ z : S.L, S.weight s ≤ S.weight z →
      D.basis.repr x z = if s = z then u else 0 := fun z hz => by
    have h0 : D.basis.repr (x - u • D.basis s) z = 0 := by
      by_contra hne
      exact (not_lt.2 hz) ((D.deg_lt_iff).1 h z hne)
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, D.basis.repr_self,
      Finsupp.single_apply, sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
    exact h0
  refine ⟨le_antisymm (D.deg_le_of_leading h) (D.le_deg (by rwa [hsub s le_rfl, if_pos rfl])),
    ⟨s.2, by rwa [hsub s le_rfl, if_pos rfl]⟩, fun z hz hzx => ?_⟩
  rw [hsub z hz.ge] at hzx
  by_contra hne
  exact hzx (if_neg fun e => hne (by rw [e]))

/-- **Induction on tops.** A subspace `Z` lies in a subspace `P` of it when each non-zero member of
`Z` has, at some exponent of its largest weight, a non-zero coefficient at the top of a member of
`P`. -/
theorem le_of_forall_topAt {Z P : Submodule k A} (hPZ : P ≤ Z)
    (h : ∀ z ∈ Z, z ≠ 0 → ∃ s : S.L, D.deg z = (S.weight s : WithBot ℕ) ∧
      D.basis.repr z s ≠ 0 ∧ ∃ y ∈ P, D.TopAt y s) : Z ≤ P := by
  classical
  suffices ∀ (w : ℕ) (T : Finset S.L), ∀ z ∈ Z, D.deg z ≤ w →
      (∀ s : S.L, S.weight s = w → D.basis.repr z s ≠ 0 → s ∈ T) → z ∈ P by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem P
    obtain ⟨s, hs, -⟩ := h z hz hz0
    exact this (S.weight s) _ z hz hs.le fun t _ ht => Finsupp.mem_support_iff.2 ht
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ihw =>
  intro T
  induction T using Finset.strongInduction with
  | H T ihT =>
  intro z hz hzw hT
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem P
  obtain ⟨s, hzd, hs, y, hyP, hyd, ⟨hsL, hys⟩, hyu⟩ := h z hz hz0
  rw [hzd, Nat.cast_le] at hzw
  rcases hzw.lt_or_eq with hlt | heq
  · exact ihw _ hlt _ z hz hzd.le fun t _ ht => Finsupp.mem_support_iff.2 ht
  set c := D.basis.repr z s / D.basis.repr y s
  have hsT : s ∈ T := hT s heq hs
  have key : z - c • y ∈ P := by
    refine ihT _ (erase_ssubset hsT) _ (sub_mem hz (Submodule.smul_mem _ _ (hPZ hyP)))
      (D.deg_le_iff.2 fun t ht => ?_) fun t htw ht => ?_
    · rw [map_sub, map_smul, Finsupp.sub_apply] at ht
      rcases ne_or_eq (D.basis.repr z t) 0 with h | h
      · exact (D.le_deg h).trans (hzd.le.trans (by exact_mod_cast hzw))
      · exact (D.le_deg (x := y) fun h' => ht (by simp [h, h'])).trans
          (hyd.le.trans (by rw [heq]))
    · rw [map_sub, map_smul, Finsupp.sub_apply] at ht
      have hne : t ≠ s := fun e' => ht (by
        rw [e']
        simp [c, div_mul_cancel₀ _ hys])
      refine mem_erase.2 ⟨hne, hT t htw fun h => ht ?_⟩
      by_cases hy0 : D.basis.repr y t = 0
      · simp [h, hy0]
      · exact absurd (Subtype.ext (hyu t (htw.trans heq.symm) hy0)) hne
  simpa using add_mem key (Submodule.smul_mem P c hyP)

variable [Finite ι]

/-- The exponent on a face of an element with top in the face. -/
theorem TopAt.faceExponent_eq_key {F : Finset (ι → ℕ)} (hF : S.IsFace F)
    (hd : Shape.rank F = S.dim) {x : A} {s : ι → ℕ} (hx : D.TopAt x s)
    (hs : s ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) :
    D.faceExponent hF x = (S.key s : WithBot (Exponent ι)) := by
  obtain ⟨hxd, ⟨hsL, hxs⟩, hxu⟩ := hx
  rw [InFace.faceExponent hF hd ⟨⟨s, hsL⟩, hs, hxs, hxd⟩]
  refine le_antisymm (faceTop_le_iff.2 fun z _ hz => WithBot.coe_le_coe.2 ?_)
    (le_faceTop (s := ⟨s, hsL⟩) hs hxs)
  rcases (show S.weight z ≤ S.weight s by exact_mod_cast (D.le_deg hz).trans hxd.le).lt_or_eq with
    h | h
  · exact (Shape.key_lt_of_weight_lt h).le
  · rw [hxu z h hz]

variable {C : Type*} [CommRing C] [IsDomain C] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
  {DC : Data S k C} {DA : Data S k A} {N : ℕ} [NeZero N] (hthr : IsThreading DC DA N)
  {p : ℕ} (d : Fin p → S.L) (hd : ∀ j, DA.basis (d j) ∈ Subring.center A)
  (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
  (hmod : ∀ r r' : Fin p → Fin N, ∀ a ∈ S.L, ∀ b ∈ S.L,
    ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • a = ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + N • b → r = r')

/-- The product of powers of the central members. -/
def centralMonomial (r : Fin p → Fin N) : A :=
  ((∏ j, (⟨DA.basis (d j), hd j⟩ : Subring.center A) ^ (r j : ℕ) : Subring.center A) : A)

omit [IsDomain C] [IsScalarTower k C A] [NeZero N] [Finite ι] [Algebra k C] in
/-- The products of powers of the central members lie in the algebra they generate. -/
theorem centralMonomial_mem_adjoin (r : Fin p → Fin N) :
    centralMonomial d hd r ∈
      Algebra.adjoin k (Set.range (algebraMap C A) ∪ Set.range fun j => DA.basis (d j)) := by
  classical
  unfold centralMonomial
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp [one_mem]
  | insert j T hj ih =>
    rw [prod_insert hj, Subring.coe_mul, SubmonoidClass.coe_pow]
    exact mul_mem (pow_mem (show DA.basis (d j) ∈ _ from
      Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _) ih

include hadd in
/-- The central members lie in every face of full rank. -/
theorem central_mem_face {F : Finset (ι → ℕ)} (hF : S.IsFace F) (hFd : Shape.rank F = S.dim)
    (j : Fin p) : (d j : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) :=
  hF.mem_of_add_mem hFd (S.subset_closure (d j).2) (add_comm (d j : ι → ℕ) _ ▸ hadd _ hF.1.2 j)

include hadd in
omit [IsDomain C] [Algebra k C] [Algebra C A] [IsScalarTower k C A] [NeZero N] in
/-- The top of a product of powers of the central members. -/
theorem topAt_centralMonomial {F : Finset (ι → ℕ)} (hF : S.IsFace F) (hFd : Shape.rank F = S.dim)
    (r : Fin p → Fin N) :
    DA.TopAt (centralMonomial d hd r) (∑ j, (r j : ℕ) • (d j : ι → ℕ)) :=
  topAt_center_prod_pow hF.1 d (central_mem_face d hadd hF hFd) hd _ univ

include hthr hadd hmod

/-- The products of powers of the central members are independent over the domain. -/
theorem linearIndependent_centralMonomial :
    LinearIndependent C (centralMonomial d hd (N := N)) := by
  obtain ⟨F, hF, hFd⟩ := Shape.exists_isFace_rank_eq_dim (S := S)
  have hneg : ∀ x, DA.Negligible hF x → x = 0 := fun x => eq_zero_of_negligible hF hFd hthr
  refine (isLeadingExponent_faceExponent hF hFd hneg).linearIndependent_of_sub_notMem
    (H := (S.faceGroup F).map (nsmulAddMonoidHom N))
    (fun c hc => exists_faceExponent_algebraMap hF hFd hthr hneg hc) _
    (fun r => S.key (∑ j, (r j : ℕ) • (d j : ι → ℕ)))
    (fun r => (topAt_centralMonomial d hd hadd hF hFd r).faceExponent_eq_key hF hFd
      (sum_mem fun j _ => nsmul_mem (central_mem_face d hadd hF hFd j) _))
    fun r r' ⟨_, ⟨a, ha, b, hb, rfl⟩, e⟩ => ?_
  refine hmod r r' b (hF.1.mem hb) a (hF.1.mem ha)
    (Shape.key_injective (S := S) ?_)
  simp only [nsmulAddMonoidHom_apply, nsmul_sub, sub_eq_sub_iff_add_eq_add] at e
  simp only [map_add, map_nsmul] at e ⊢
  rw [← e, add_comm]

variable {K : ℕ} (γ : Fin K → S.L) (hγ : ∀ i, (γ i : ι → ℕ) ≠ 0)
  (hγsum : ∑ i, (γ i : ι → ℕ) ∈ S.L) (e : Fin K → A) (he : ∀ i, e i ≠ 0) (q a : Fin K → k)
  (hq : ∀ i, q i ≠ 0) (n : Fin K → ℕ) (hn : ∀ i, n i ≤ orderOf (q i))
  (hrel : ∀ i, DA.basis (γ i) * DA.basis (γ i) * e i -
    (q i + (q i)⁻¹) • (DA.basis (γ i) * e i * DA.basis (γ i)) +
      e i * DA.basis (γ i) * DA.basis (γ i) = a i • e i)
  (hcomm : ∀ i j, i ≠ j → DA.basis (γ i) * e j = e j * DA.basis (γ i))
  (hcc : ∀ i j, DA.basis (γ i) * DA.basis (γ j) = DA.basis (γ j) * DA.basis (γ i))
  (hdim : N ^ S.dim = N ^ p * (∏ i, n i) ^ 2)

include hγ he hq hn hrel hcomm hcc in
omit hadd hmod hthr [IsDomain C] [Algebra k C] [Algebra C A] [IsScalarTower k C A] [NeZero N] in
/-- Monomials in the members `γᵢ` and their partners are independent over the centre when nothing
non-zero is negligible on a face of full rank that contains the sum of the `γᵢ`. -/
theorem exists_linearIndependent_center_of_face (hγsum : ∑ i, (γ i : ι → ℕ) ∈ S.L)
    {F : Finset (ι → ℕ)} (hF : S.IsFace F) (hFd : Shape.rank F = S.dim)
    (hmem : ∑ i, (γ i : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)))
    (hneg : ∀ x, DA.Negligible hF x → x = 0) :
    ∃ x : (∀ i, Fin (n i)) × (∀ i, Fin (n i)) → A, LinearIndependent (Subring.center A) x := by
  classical
  have hγF : ∀ i, (γ i : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) := fun i => by
    have hsplit := add_sum_erase univ (fun j => (γ j : ι → ℕ)) (mem_univ i)
    have hrest : ∑ j ∈ univ.erase i, (γ j : ι → ℕ) ∈ S.L :=
      S.right_mem (S.subset_closure (γ i).2) (sum_mem fun j _ => S.subset_closure (γ j).2)
        (hsplit.symm ▸ hγsum)
    exact hF.mem_of_add_mem_closure hFd (γ i).2 hrest (hsplit.symm ▸ hmem)
  have : Nontrivial A := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  refine ⟨_, (isLeadingExponent_faceExponent hF hFd hneg).linearIndependent_center_powers
      (fun i => DA.basis (γ i)) e q a n (fun i => ?_) he hq hn hrel hcomm hcc⟩
  rw [faceExponent_basis hF hFd (hγF i), WithBot.coe_lt_coe, ← map_zero S.key]
  exact Shape.key_lt_of_weight_lt (by
    rw [map_zero]
    exact Shape.weight_pos_of_ne_zero (S.subset_closure (γ i).2) (hγ i))

include hγ hγsum he hq hn hrel hcomm hcc in
omit hadd hmod in
/-- Monomials in the members `γᵢ` and their partners are independent over the centre. -/
theorem exists_linearIndependent_center :
    ∃ x : (∀ i, Fin (n i)) × (∀ i, Fin (n i)) → A, LinearIndependent (Subring.center A) x := by
  obtain ⟨F, hF, hFd, hmem⟩ := DC.exists_isFace_rank_eq_dim_mem hγsum
  exact exists_linearIndependent_center_of_face γ hγ e he q a hq n hn hrel hcomm hcc hγsum hF hFd
    hmem fun x => eq_zero_of_negligible hF hFd hthr

include hd hγ hγsum he hq hn hrel hcomm hcc hdim in
/-- **The rank over the centre.** -/
theorem rankOverCenter_eq_prod : rankOverCenter A = (((∏ i, n i) ^ 2 : ℕ) : Cardinal) := by
  obtain ⟨x, hx⟩ := exists_linearIndependent_center hthr γ hγ hγsum e he q a hq n hn hrel hcomm
    hcc
  have : Nontrivial A := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  have hr : Module.rank C A ≤
      (Fintype.card (Fin p → Fin N) *
        Fintype.card ((∀ i, Fin (n i)) × (∀ i, Fin (n i))) : ℕ) := by
    rw [rank_of_threading hthr]
    rw [hdim]
    exact le_of_eq (by simp [pow_two])
  rw [rankOverCenter_eq_rank, rank_center_eq_card (fun r => SetLike.coe_mem _)
    (linearIndependent_centralMonomial hthr d hd hadd hmod) hx hr]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, pow_two]

include hd hγ hγsum he hq hn hrel hcomm hcc hdim in
/-- **The centre.** When the monoid is saturated at the central members, the centre is generated
by the domain and these members. -/
theorem center_eq_adjoin
    (hsat : ∀ s ∈ S.L, ∀ r : Fin p → Fin N, ∀ u ∈ S.monoid, ∀ v ∈ S.monoid,
      s + N • v = ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • u →
        ∃ w ∈ S.monoid, s = ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • w)
    (hpos : 0 < ∏ i, n i) :
    Subalgebra.center k A =
      Algebra.adjoin k (Set.range (algebraMap C A) ∪ Set.range fun j => DA.basis (d j)) := by
  classical
  set P := Algebra.adjoin k (Set.range (algebraMap C A) ∪ Set.range fun j => DA.basis (d j))
  have hPle : P ≤ Subalgebra.center k A := Algebra.adjoin_le <| by
    rintro y (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact Subalgebra.mem_center_iff.2 fun b => (Algebra.commutes c b).symm
    · exact Subalgebra.mem_center_iff.2 (Subring.mem_center_iff.1 (hd j))
  refine le_antisymm (fun z hz => ?_) hPle
  obtain ⟨x, hx⟩ := exists_linearIndependent_center hthr γ hγ hγsum e he q a hq n hn hrel hcomm
    hcc
  have : Nontrivial A := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  refine le_of_forall_topAt (D := DA) (Z := Subalgebra.toSubmodule (Subalgebra.center k A))
    (P := Subalgebra.toSubmodule P) hPle (fun z hz hz0 => ?_) hz
  replace hz : z ∈ Subalgebra.center k A := hz
  obtain ⟨s₀, hs₀, hzd⟩ := DA.exists_weight_eq_deg hz0
  obtain ⟨F, hF, hFd, hsF⟩ := DC.exists_isFace_rank_eq_dim_mem s₀.2
  obtain ⟨s, hsF', hs, hzs, hst⟩ :=
    (show DA.InFace F z from ⟨s₀, hsF, hs₀, hzd⟩).exists_faceTop
  have hneg : ∀ x, DA.Negligible hF x → x = 0 := fun x => eq_zero_of_negligible hF hFd hthr
  have hνz : DA.faceExponent hF z = (S.key s : WithBot (Exponent ι)) := by
    rw [InFace.faceExponent hF hFd ⟨s₀, hsF, hs₀, hzd⟩, hst]
  have hsum : ∀ r : Fin p → Fin N,
      ∑ j, (r j : ℕ) • (d j : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) := fun r =>
    sum_mem fun j _ => nsmul_mem (central_mem_face d hadd hF hFd j) _
  -- the exponent is congruent to that of a product of powers of the central members
  obtain ⟨r, hr⟩ : ∃ r : Fin p → Fin N, S.key s - S.key (∑ j, (r j : ℕ) • (d j : ι → ℕ)) ∈
      (S.faceGroup F).map (nsmulAddMonoidHom N) := by
    by_contra hno
    push Not at hno
    let v : Option (Fin p → Fin N) → A := fun o => o.elim z (centralMonomial d hd)
    let g : Option (Fin p → Fin N) → Exponent ι :=
      fun o => o.elim (S.key s) fun r => S.key (∑ j, (r j : ℕ) • (d j : ι → ℕ))
    have hli : LinearIndependent C v := by
      refine (isLeadingExponent_faceExponent hF hFd hneg).linearIndependent_of_sub_notMem
        (fun c hc => exists_faceExponent_algebraMap hF hFd hthr hneg hc) v g (fun o => ?_)
        fun o o' ho => ?_
      · cases o with
        | none => exact hνz
        | some r =>
          exact (topAt_centralMonomial d hd hadd hF hFd r).faceExponent_eq_key hF hFd (hsum r)
      · cases o with
        | none =>
          cases o' with
          | none => rfl
          | some r => exact absurd ho (hno r)
        | some r =>
          cases o' with
          | none => exact absurd (by simpa [g] using neg_mem ho) (hno r)
          | some r' =>
            obtain ⟨_, ⟨u, hu, v', hv', rfl⟩, e'⟩ := ho
            refine congrArg some (hmod r r' v' (hF.1.mem hv') u (hF.1.mem hu)
              (Shape.key_injective (S := S) ?_))
            simp only [g, Option.elim, nsmulAddMonoidHom_apply, nsmul_sub,
              sub_eq_sub_iff_add_eq_add] at e'
            simp only [map_add, map_nsmul] at e' ⊢
            rw [← e', add_comm]
    have hvc : ∀ o, v o ∈ Subring.center A := fun o => by
      cases o with
      | none => exact Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz)
      | some r => exact SetLike.coe_mem _
    have hcard := card_mul_card_le_of_center hvc hli hx (r := N ^ p * (∏ i, n i) ^ 2)
      (le_of_eq (by rw [rank_of_threading hthr, hdim]))
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_pi, ← sq] at hcard
    simp only [Fintype.card_fin] at hcard
    have := Nat.le_of_mul_le_mul_right hcard (pow_pos hpos 2)
    omega
  obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, hr⟩ := hr
  obtain ⟨γ', hγ', hsγ⟩ := hsat s s.2 r u (Shape.closure_le_monoid hF.1.1 hu) v
    (Shape.closure_le_monoid hF.1.1 hv) (Shape.key_injective (S := S) (by
      simp only [nsmulAddMonoidHom_apply, nsmul_sub, sub_eq_sub_iff_add_eq_add] at hr
      simp only [map_add, map_nsmul] at hr ⊢
      rw [← hr, add_comm]))
  have hNγ : N • γ' ∈ S.L := S.right_mem (sum_mem fun j _ => nsmul_mem (S.subset_closure (d j).2) _)
    (nsmul_mem hγ' _) (hsγ ▸ s.2)
  have hγL : γ' ∈ S.L := by
    refine S.left_mem hγ' (nsmul_mem hγ' (N - 1)) ?_
    rwa [← succ_nsmul', Nat.sub_add_cancel (NeZero.pos N)]
  -- the product with the same top
  obtain ⟨u, hu, hlt⟩ := hthr ⟨γ', hγL⟩
  rw [RingHom.smulOneHom_eq_algebraMap, ← smul_eq_mul N, ← map_nsmul] at hlt
  refine ⟨s, hzs, hs, _, (Subalgebra.mem_toSubmodule P).2 (mul_mem
    (centralMonomial_mem_adjoin (C := C) d hd r)
    (Algebra.subset_adjoin (Or.inl ⟨DC.basis ⟨γ', hγL⟩, rfl⟩))), ?_⟩
  rw [hsγ]
  exact TopAt.mul (topAt_centralMonomial d hd hadd hF hFd r)
    (topAt_of_deg_sub_lt hu (s := ⟨N • γ', hNγ⟩) hlt) (hsγ ▸ s.2)

end Canon.StandardFaces.Data
